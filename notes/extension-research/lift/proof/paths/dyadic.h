#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>

#ifdef NDEBUG
#error Assertions must be enabled for verification.
#endif

using U = std::uint64_t;
using Wide = __uint128_t;

// Mantissa times two to the power e. Arithmetic rounds down or up explicitly.
struct Dyadic {
    U v = 0;
    int e = 0;
};

template <bool up> Dyadic shift(Wide v, int e, int bits) {
    // The shift is bounded by 64. There is no need to add a rounding bias to v.
    assert(0 <= bits && bits <= 64);
    Wide w = v >> bits;
    if (up && (w << bits) != v)
        ++w;
    assert(w < (Wide(1) << 62));
    return {U(w), e + bits};
}

template <bool up> Dyadic add(Dyadic a, Dyadic b) {
    if (!a.v)
        return b;
    if (!b.v)
        return a;
    if (a.e < b.e)
        std::swap(a, b);
    U tail = shift<up>(b.v, b.e, std::min(64, a.e - b.e)).v;
    // At differences above 64, a nonzero aligned tail rounds to 0 or 1.
    U sum = a.v + tail;
    return shift<up>(sum, a.e, sum >= (U(1) << 60));
}

template <bool up> Dyadic mul(Dyadic a, Dyadic b) {
    if (!a.v || !b.v)
        return {};
    Wide v = Wide(a.v) * b.v;
    U hi = U(v >> 64);
    int s = hi ? 68 - __builtin_clzll(hi) : std::max(0, 4 - __builtin_clzll(U(v)));
    return shift<up>(v, a.e + b.e, s);
}
