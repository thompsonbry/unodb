// Copyright 2026 UnoDB contributors
/// \file test_art_heap.cpp
/// \brief Tests for the TupleHeap secondary index variant of olc_db.
///
/// Uses a trivial TestHeap that stores pre-encoded keys in a flat vector.
/// This exercises the full heap-mode code path: insert with divergence,
/// get with key verification, remove with key verification, and scan.

#include "global.hpp"  // NOLINT(misc-include-cleaner)

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#include <gtest/gtest.h>

#include "art.hpp"
#include "art_common.hpp"
#include "gtest_utils.hpp"
#include "olc_art.hpp"
#include "qsbr.hpp"
#include "qsbr_test_utils.hpp"
#include "test_tuple_heap.hpp"

namespace unodb::test {

/// Heap whose extract_key() may throw: get_key() must not be noexcept.
struct throwing_key_heap {
  /// Satisfy the TupleHeap concept with a potentially throwing extract_key.
  // NOLINTNEXTLINE(readability-convert-member-functions-to-static)
  [[nodiscard]] unodb::key_view extract_key(std::uint64_t /*id*/,
                                            unodb::key_encoder& /*buf*/) const;
};

/// Result of throwing_conversion_heap::extract_key(): converting it to
/// key_view may throw.
struct throwing_key_proxy {
  /// Convert to key_view; may throw.
  // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
  operator unodb::key_view() const;
};

/// Result of copying_proxy_heap::extract_key(): converts to key_view without
/// throwing and cannot be copied, so a get_key() that copied it would not
/// compile.
struct uncopyable_key_proxy {
  /// Construct a proxy for \a key.
  explicit constexpr uncopyable_key_proxy(unodb::key_view key) noexcept
      : key_{key} {}
  /// Not copyable.
  uncopyable_key_proxy(const uncopyable_key_proxy&) = delete;
  /// Not copyable.
  uncopyable_key_proxy& operator=(const uncopyable_key_proxy&) = delete;
  /// Not movable.
  uncopyable_key_proxy(uncopyable_key_proxy&&) = delete;
  /// Not movable.
  uncopyable_key_proxy& operator=(uncopyable_key_proxy&&) = delete;
  /// Destroy.
  ~uncopyable_key_proxy() = default;
  /// Convert to key_view without throwing.
  // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
  operator unodb::key_view() const noexcept { return key_; }

 private:
  /// The key this proxy converts to.
  unodb::key_view key_;
};

/// One-tuple heap whose noexcept extract_key() returns a reference to an
/// uncopyable proxy: get_key() must convert it in place, without a copy.
struct copying_proxy_heap {
  /// Construct a heap whose only tuple has key \a key.
  explicit constexpr copying_proxy_heap(unodb::key_view key) noexcept
      : proxy_{key} {}

  /// Satisfy the TupleHeap concept, returning a reference to a stored proxy.
  [[nodiscard]] const uncopyable_key_proxy& extract_key(
      std::uint64_t /*id*/, unodb::key_encoder& /*buf*/) const noexcept {
    return proxy_;
  }

 private:
  /// The proxy extract_key() returns.
  uncopyable_key_proxy proxy_;
};

/// Heap whose extract_key() is noexcept but returns a proxy whose conversion
/// to key_view may throw: get_key() must not be noexcept.
struct throwing_conversion_heap {
  /// Satisfy the TupleHeap concept with a nothrow call and a throwing
  /// conversion.
  // NOLINTNEXTLINE(readability-convert-member-functions-to-static)
  [[nodiscard]] throwing_key_proxy extract_key(
      std::uint64_t /*id*/, unodb::key_encoder& /*buf*/) const noexcept;
};

}  // namespace unodb::test

namespace {

using unodb::test::copying_proxy_heap;
using unodb::test::encode_u64;
using unodb::test::TestHeap;
using unodb::test::throwing_conversion_heap;
using unodb::test::throwing_key_heap;

/// Alias for the heap-backed tree type.
using heap_db = unodb::olc_db<unodb::key_view, std::uint64_t, TestHeap>;

/// get_key() is noexcept exactly when the heap's extract_key() is, and the
/// same on db and olc_db.
template <template <typename, typename, typename> class Db>
constexpr bool get_key_noexcept_matches_heap() noexcept {
  using nothrow_it =
      typename Db<unodb::key_view, std::uint64_t, TestHeap>::iterator;
  using throwing_it =
      typename Db<unodb::key_view, std::uint64_t, throwing_key_heap>::iterator;
  using throwing_conversion_it =
      typename Db<unodb::key_view, std::uint64_t,
                  throwing_conversion_heap>::iterator;
  using copying_proxy_it =
      typename Db<unodb::key_view, std::uint64_t, copying_proxy_heap>::iterator;
  return noexcept(std::declval<const nothrow_it&>().get_key()) &&
         !noexcept(std::declval<const throwing_it&>().get_key()) &&
         !noexcept(std::declval<const throwing_conversion_it&>().get_key()) &&
         noexcept(std::declval<const copying_proxy_it&>().get_key());
}

static_assert(get_key_noexcept_matches_heap<unodb::db>());
static_assert(get_key_noexcept_matches_heap<unodb::olc_db>());

/// With a heap, both db flavours return the heap's key_view from get_key().
static_assert(std::is_same_v<unodb::db<unodb::key_view, std::uint64_t,
                                       TestHeap>::iterator::get_key_result,
                             unodb::key_view>);
static_assert(std::is_same_v<unodb::olc_db<unodb::key_view, std::uint64_t,
                                           TestHeap>::iterator::get_key_result,
                             unodb::key_view>);

/// Test fixture providing QSBR context.
UNODB_DETAIL_DISABLE_MSVC_WARNING(26432)
UNODB_DETAIL_DISABLE_MSVC_WARNING(26436)
UNODB_DETAIL_DISABLE_MSVC_WARNING(26447)
// NOLINTNEXTLINE(cppcoreguidelines-virtual-class-destructor)
class HeapArtTest : public ::testing::Test {
 protected:
  HeapArtTest() noexcept { unodb::test::expect_idle_qsbr(); }

  ~HeapArtTest() noexcept override {
    unodb::this_thread().quiescent();
    unodb::test::expect_idle_qsbr();
  }
};
UNODB_DETAIL_RESTORE_MSVC_WARNINGS()
UNODB_DETAIL_RESTORE_MSVC_WARNINGS()
UNODB_DETAIL_RESTORE_MSVC_WARNINGS()

UNODB_TEST_F(HeapArtTest, ConstructDestruct) {
  const TestHeap heap;
  const heap_db db{heap};
  UNODB_EXPECT_TRUE(db.empty());
}

UNODB_TEST_F(HeapArtTest, InsertGetSingle) {
  TestHeap heap;
  const auto key_bytes = encode_u64(42);
  const unodb::key_view key{key_bytes.data(), key_bytes.size()};
  heap.add_tuple(1, key);

  heap_db db{heap};
  UNODB_ASSERT_TRUE(db.insert(key, 1));
  UNODB_EXPECT_FALSE(db.empty());

  const auto result = db.get(key);
  UNODB_ASSERT_TRUE(result.has_value());
  // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
  UNODB_EXPECT_EQ(result.value(), 1U);
}

UNODB_TEST_F(HeapArtTest, InsertDuplicate) {
  TestHeap heap;
  const auto key_bytes = encode_u64(100);
  const unodb::key_view key{key_bytes.data(), key_bytes.size()};
  heap.add_tuple(1, key);
  heap.add_tuple(2, key);

  heap_db db{heap};
  UNODB_ASSERT_TRUE(db.insert(key, 1));
  UNODB_EXPECT_FALSE(db.insert(key, 2));
}

UNODB_TEST_F(HeapArtTest, InsertRemove) {
  TestHeap heap;
  const auto key_bytes = encode_u64(7);
  const unodb::key_view key{key_bytes.data(), key_bytes.size()};
  heap.add_tuple(1, key);

  heap_db db{heap};
  UNODB_ASSERT_TRUE(db.insert(key, 1));
  UNODB_ASSERT_TRUE(db.remove(key));
  UNODB_EXPECT_TRUE(db.empty());
  UNODB_EXPECT_FALSE(db.get(key).has_value());
}

UNODB_TEST_F(HeapArtTest, InsertDivergence) {
  // Two keys that share a 6-byte prefix but diverge at byte 7.
  TestHeap heap;
  std::array<std::byte, 8> key_a{};
  std::array<std::byte, 8> key_b{};
  // prefix: 0x01 0x02 0x03 0x04 0x05 0x06, then diverge
  for (unsigned i = 0; i < 6; ++i) {
    key_a[i] = static_cast<std::byte>(i + 1U);
    key_b[i] = static_cast<std::byte>(i + 1U);
  }
  key_a[6] = std::byte{0xAA};
  key_a[7] = std::byte{0x01};
  key_b[6] = std::byte{0xBB};
  key_b[7] = std::byte{0x02};

  heap.add_tuple(10, key_a);
  heap.add_tuple(20, key_b);

  heap_db db{heap};
  const unodb::key_view kv_a{key_a.data(), key_a.size()};
  const unodb::key_view kv_b{key_b.data(), key_b.size()};

  UNODB_ASSERT_TRUE(db.insert(kv_a, 10));
  UNODB_ASSERT_TRUE(db.insert(kv_b, 20));

  const auto r_a = db.get(kv_a);
  UNODB_ASSERT_TRUE(r_a.has_value());
  // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
  UNODB_EXPECT_EQ(r_a.value(), 10U);

  const auto r_b = db.get(kv_b);
  UNODB_ASSERT_TRUE(r_b.has_value());
  // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
  UNODB_EXPECT_EQ(r_b.value(), 20U);
}

UNODB_TEST_F(HeapArtTest, ScanOrder) {
  TestHeap heap;
  // Insert keys in random order, scan should yield them in sorted order.
  const std::vector<std::uint64_t> values{5, 2, 8, 1, 9, 3, 7, 4, 6, 0};
  std::vector<std::array<std::byte, 8>> key_store;
  key_store.reserve(values.size());

  heap_db db{heap};
  for (auto v : values) {
    key_store.push_back(encode_u64(v));
    const unodb::key_view kv{key_store.back().data(), key_store.back().size()};
    heap.add_tuple(v, kv);
    UNODB_ASSERT_TRUE(db.insert(kv, v));
  }

  // Scan and collect results.
  std::vector<std::uint64_t> scan_results;
  db.scan([&scan_results](auto visitor) {
    scan_results.push_back(visitor.get_value());
    return false;  // continue
  });

  // Should be in ascending key order (big-endian encoding preserves order).
  const std::vector<std::uint64_t> expected{0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
  UNODB_EXPECT_EQ(scan_results, expected);
}

UNODB_TEST_F(HeapArtTest, ManyInserts) {
  TestHeap heap;
  heap_db db{heap};

  constexpr std::uint64_t count = 1000;
  std::vector<std::array<std::byte, 8>> key_store;
  key_store.reserve(count);

  for (std::uint64_t i = 0; i < count; ++i) {
    key_store.push_back(encode_u64(i));
    const unodb::key_view kv{key_store.back().data(), key_store.back().size()};
    heap.add_tuple(i, kv);
    UNODB_ASSERT_TRUE(db.insert(kv, i));
  }

  // Verify all retrievable.
  for (std::uint64_t i = 0; i < count; ++i) {
    const unodb::key_view kv{key_store[i].data(), key_store[i].size()};
    const auto result = db.get(kv);
    UNODB_ASSERT_TRUE(result.has_value());
    // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
    UNODB_EXPECT_EQ(result.value(), i);
  }

  // Remove all.
  for (std::uint64_t i = 0; i < count; ++i) {
    const unodb::key_view kv{key_store[i].data(), key_store[i].size()};
    UNODB_ASSERT_TRUE(db.remove(kv));
  }
  UNODB_EXPECT_TRUE(db.empty());
}

UNODB_TEST_F(HeapArtTest, ConcurrentInsertGet) {
  // Multiple threads insert and get concurrently on a heap-backed tree.
  TestHeap heap;
  heap_db db{heap};

  constexpr std::uint64_t keys_per_thread = 200;
  constexpr unsigned num_threads = 4;
  constexpr std::uint64_t total_keys = keys_per_thread * num_threads;

  // Pre-populate the heap with all keys (heap must be thread-safe for reads).
  std::vector<std::array<std::byte, 8>> key_store;
  key_store.reserve(total_keys);
  for (std::uint64_t i = 0; i < total_keys; ++i) {
    key_store.push_back(encode_u64(i));
    heap.add_tuple(i, key_store.back());
  }

  // Each thread inserts its range, then verifies all inserted keys.
  auto worker = [&](unsigned thread_id) {
    const auto start = thread_id * keys_per_thread;
    const auto end = start + keys_per_thread;

    // Insert phase.
    for (std::uint64_t i = start; i < end; ++i) {
      const unodb::key_view kv{key_store[i].data(), key_store[i].size()};
      std::ignore = db.insert(kv, i);  // May race; ignore result.
      unodb::this_thread().quiescent();
    }

    // Get phase — verify own keys are present.
    for (std::uint64_t i = start; i < end; ++i) {
      const unodb::key_view kv{key_store[i].data(), key_store[i].size()};
      const auto result = db.get(kv);
      UNODB_ASSERT_TRUE(result.has_value());
      // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
      UNODB_EXPECT_EQ(result.value(), i);
      unodb::this_thread().quiescent();
    }
  };

  // Launch threads.
  std::vector<unodb::qsbr_thread> threads;
  threads.reserve(num_threads);
  for (unsigned t = 0; t < num_threads; ++t) {
    threads.emplace_back(worker, t);
  }
  for (auto& t : threads) {
    t.join();
  }

  // Final verification: all keys should be present.
  for (std::uint64_t i = 0; i < total_keys; ++i) {
    const unodb::key_view kv{key_store[i].data(), key_store[i].size()};
    const auto result = db.get(kv);
    UNODB_ASSERT_TRUE(result.has_value());
    // NOLINTNEXTLINE(bugprone-unchecked-optional-access)
    UNODB_EXPECT_EQ(result.value(), i);
  }
}

/// get_key() converts the heap's result to key_view in place: with a heap
/// whose proxy cannot be copied this compiles, is noexcept and returns the
/// key, on db and olc_db.
template <class Db>
void get_key_converts_heap_result_in_place() {
  const auto key_bytes = encode_u64(42);
  const unodb::key_view key{key_bytes.data(), key_bytes.size()};
  const copying_proxy_heap heap{key};
  Db db{heap};
  UNODB_ASSERT_TRUE(db.insert(key, 0));
  bool seen = false;
  db.scan([&seen, key](const auto& visitor) noexcept {
    static_assert(noexcept(visitor.get_key()));
    const unodb::key_view found = visitor.get_key();
    seen = std::ranges::equal(found, key);
    return true;
  });
  UNODB_EXPECT_TRUE(seen);
}

UNODB_TEST_F(HeapArtTest, GetKeyConvertsHeapResultInPlaceDb) {
  get_key_converts_heap_result_in_place<
      unodb::db<unodb::key_view, std::uint64_t, copying_proxy_heap>>();
}

UNODB_TEST_F(HeapArtTest, GetKeyConvertsHeapResultInPlaceOlcDb) {
  get_key_converts_heap_result_in_place<
      unodb::olc_db<unodb::key_view, std::uint64_t, copying_proxy_heap>>();
}

}  // namespace
