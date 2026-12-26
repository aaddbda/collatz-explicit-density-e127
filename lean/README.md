[![](logo.svg)](https://axiommath.ai/)

# Explicit Positive-Density Collatz Convergence in Logarithmic Time

This is a Lean formalization of an explicit positive-density theorem for Collatz convergence in logarithmic time, refining [Lech Mazur's Theorem 1.1](https://x.com/LechMazur/status/2096464472973975782).

## Main Results

On branch `improve-tower-e127`, we prove the sharpened `E_tow = 127` bounds (strictly dominating the upstream `E_tow = 163` density constant, proved via `collatzDensity_lt_e127`, as well as `E_tow = 135`) and derive the untouched upstream `Challenge/Basic.lean` bounds (`E_tow = 163`) directly by monotonicity:

* For every `N`, at least `⌊N/2^2^2^127⌋` (hence `⌊N/2^2^2^163⌋`) of the `n < N` reach `1` within `⌊10.46 log n⌋` Collatz steps.
* For every `N`, at least `⌊N/2^2^2^127⌋` (hence `⌊N/2^2^2^163⌋`) of the `n < N` are odd and reach `1` within `⌊10.46 log n⌋` Collatz steps and within `⌊3.4881 log n⌋` accelerated Collatz steps.
* For every `s` coprime to `6` and every `N`, at least `⌊N/(s^(25/11) · 2^2^2^127)⌋` (hence `⌊N/(s^(25/11) · 2^2^2^163)⌋`) of the `n < N` are odd and reach `s` within `⌊10.46 log(n/s)⌋` Collatz steps and within `⌊3.4881 log(n/s)⌋` accelerated Collatz steps.
* For every `t` not divisible by `3` and every `N`, at least `⌊N/(t^(25/11) · 2^2^2^127)⌋` (hence `⌊N/(t^(25/11) · 2^2^2^163)⌋`) of the `n < N` are odd and reach `t` within `⌊10.46 log(n/t)⌋` Collatz steps and reach the odd part of `t` within `⌊3.4881 log(n/t)⌋` accelerated Collatz steps.

An M1 recursive smooth-ramp white bridge (`δ = 1/80`, `G_gap = 16384`, `stage_d = 7`, `Aexp .b = 5/2`, `amix .b = 9/4`) with verified kernel tables (`CollatzPosDens/Case3/C3M1*`) lowers the histogram constant to `199`, the cap-sum denominator to `75`, and the generation threshold to `7353`, yielding `E_tow = 127`.

See [§Formal Challenge](#formal-challenge) for formal certificates.

## Dependencies

This depends on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Formal Challenge

The original human-written formal challenge file at [Challenge/Basic.lean](Challenge/Basic.lean) (`E_tow = 163`) is kept untouched relative to upstream. A companion standalone challenge file at [Challenge/E127.lean](Challenge/E127.lean) (`E_tow = 127` + strict dominance `collatzDensity_lt_e127`) certifies the sharpened bounds. Both files depend only on Mathlib and contain the formal statements with `sorry` as placeholders.

To verify both formal challenges, run Lean `comparator` on a Linux machine (ensure `bwrap` and the Lean toolchain `bin/` directory containing `nanoda_bin` are on `PATH`):
```bash
lake comparator --config=Comparator/comparator.json
lake comparator --config=Comparator/comparator_e127.json
```
