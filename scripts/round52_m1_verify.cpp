// Multi-threaded C++17 numerical verification (>= 10^8 samples) for Round 52 M1 smooth-ramp
// white bridge (delta = 1/80, epsStar = 37037/10^6):
//   1. 0 <= phi_delta(x) <= 1, phi_delta(x) = 1 for dist_Z(x) <= epsStar,
//      phi_delta(x) = 0 for dist_Z(x) >= epsStar + delta
//   2. |phi_delta(x) - phi_delta(y)| <= 80 * |x - y|
//   3. phi_delta(z / 2^k) <= phiInt(k, z) / 10^8 <= 1 for all k in 1..14 and z odd
//   4. Convex combination bound: |R(p1, g1) - R(p2, g2)| <= |p1 - p2| + |g1 - g2|
//      and R(p1, g1) <= R_int(p_up, g_up) / 10^8 <= 1
//   5. Row (5,5) partial white-bridge cell distance: for odd m with m % 32 not in {1, 31}
//      and |X - m| <= 10^-6, dist_Z(X / 32) >= 3/32 - 10^-6 > epsStar.
// Compile: g++ -O3 -std=c++17 -pthread round52_m1_verify.cpp -o round52_m1_verify

#include <atomic>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

static constexpr uint64_t EPS_NUM = 37037ULL;
static constexpr uint64_t EPD_NUM = 49537ULL;  // 37037 + 12500 (1/80)
static constexpr uint64_t EPS_DEN = 1000000ULL;
static constexpr uint64_t S10_8   = 100000000ULL;
static constexpr uint64_t DELTA_INV = 80ULL;

static inline double dist_Z(double x) {
    double f = x - std::floor(x);
    return f < 0.5 ? f : 1.0 - f;
}

static inline double phi_delta(double x) {
    double d = dist_Z(x);
    double v = (49537e-6 - d) * 80.0;
    if (v <= 0.0) return 0.0;
    if (v >= 1.0) return 1.0;
    return v;
}

static inline uint64_t phi_int(int k, uint64_t z) {
    uint64_t mod = 1ULL << k;
    uint64_t r = z & (mod - 1ULL);
    uint64_t dist = (r * 2ULL <= mod) ? r : (mod - r);
    if (EPS_DEN * dist <= EPS_NUM * mod) return S10_8;
    if (EPS_DEN * dist >= EPD_NUM * mod) return 0;
    __uint128_t num = (__uint128_t)S10_8 * ((__uint128_t)EPD_NUM * mod - (__uint128_t)EPS_DEN * dist) * DELTA_INV;
    __uint128_t den = (__uint128_t)EPS_DEN * mod;
    uint64_t v = (uint64_t)((num + den - 1) / den);
    return v > S10_8 ? S10_8 : v;
}

static inline uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int main() {
    const uint64_t TOTAL = 120000000ULL;  // 1.2e8 samples > 1e8 requirement
    const int T = 24;
    std::atomic<uint64_t> fails{0};
    std::atomic<uint64_t> checked{0};

    std::vector<std::thread> pool;
    pool.reserve(T);
    for (int tid = 0; tid < T; ++tid) {
        pool.emplace_back([&, tid]() {
            uint64_t rng = 0x123456789abcdefULL + (uint64_t)tid * 0x9e3779b97f4a7c15ULL;
            uint64_t n = TOTAL / T;
            uint64_t local_fail = 0;
            for (uint64_t i = 0; i < n; ++i) {
                uint64_t r1 = splitmix64(rng);
                uint64_t r2 = splitmix64(rng);
                int k = 1 + (int)(r1 % 14);
                uint64_t z = (r1 >> 8) | 1ULL;
                uint64_t pi = phi_int(k, z);
                double x = std::ldexp((double)(z & ((1ULL << k) - 1ULL)), -k);
                double px = phi_delta(x);
                double p_up = (double)pi / 1e8;

                // 1 & 3: bounds and upper envelope
                if (pi > S10_8 || px < 0.0 || px > 1.0 || px > p_up + 1e-13) ++local_fail;
                double d = dist_Z(x);
                if (d <= 0.037037 && std::abs(px - 1.0) > 1e-14) ++local_fail;
                if (d >= 0.049537 && px > 1e-14) ++local_fail;

                // 2: Lipschitz check
                double y = x + ((double)((int64_t)(r2 % 2000001ULL) - 1000000LL)) * 1e-7;
                double py = phi_delta(y);
                if (std::abs(px - py) > 80.0 * std::abs(x - y) + 1e-12) ++local_fail;

                // 4: Convex combination monotonicity & Lipschitz & rounding
                double g1 = (double)(r2 & 0xFFFFULL) / 65535.0;
                double g2 = (double)((r2 >> 16) & 0xFFFFULL) / 65535.0;
                uint64_t gi = (uint64_t)std::ceil(g1 * 1e8);
                if (gi > S10_8) gi = S10_8;
                uint64_t r_int = (S10_8 * pi + (S10_8 - pi) * gi + S10_8 - 1) / S10_8;
                double R1 = px + (1.0 - px) * g1;
                double R2 = py + (1.0 - py) * g2;
                if (r_int > S10_8 || R1 > (double)r_int / 1e8 + 1e-12) ++local_fail;
                if (std::abs(R1 - R2) > std::abs(px - py) + std::abs(g1 - g2) + 1e-12) ++local_fail;

                // 5: Row (5,5) partial white-bridge check
                uint64_t m = ((r1 >> 20) << 1) | 1ULL;
                uint64_t m32 = m & 31ULL;
                if (m32 != 1ULL && m32 != 31ULL) {
                    double off = ((double)((int64_t)(r2 % 201ULL) - 100LL)) * 1e-8;
                    double X = (double)m + off;
                    if (dist_Z(X / 32.0) <= 0.037037) ++local_fail;
                }
            }
            fails += local_fail;
            checked += n;
        });
    }
    for (auto& th : pool) th.join();
    std::cout << "checked=" << checked.load() << " fails=" << fails.load() << "\n";
    return fails.load() == 0 ? 0 : 1;
}
