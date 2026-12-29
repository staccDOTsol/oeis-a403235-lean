> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A403235 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12794` (OEIS A403235: prime-power exclusion for sums of squares of `k` consecutive Fibonacci numbers).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA403235.lean` (`475` lines, `22,149` bytes, SHA256 `ccf690eeade443f0d6e64c3c1d5fce64c85a61dfd826011ad04313ed18a132e1`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

All `8/8` headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:

1. `OeisA403235.fibSqSum_eq_telescope`: Exact telescoping identity `fibSqSum i k + fib (i - 1) * fib i = fib (i + k - 1) * fib (i + k)` for all `i >= 1, k : Nat`.
2. `OeisA403235.fibSqSum_reduce_mod`: Master periodic reduction modulo `m` when `(fib j)^2 % m` has period `per` and `fibSqSum 0 per % m = 0`.
3. `OeisA403235.no_prime_pow_of_period`: General exclusion theorem for any prime `p` whose Fibonacci-square sequence mod `p^2` satisfies the periodic non-vanishing check on `r ∈ {p^2 % per, p % per}`.
4. `OeisA403235.no_pow2`: `∀ n, 2 <= n -> ¬ IsA403235 (2 ^ n)` (complete infinite family via `m = 4`, period `6`).
5. `OeisA403235.no_pow3`: `∀ n, 2 <= n -> ¬ IsA403235 (3 ^ n)` (complete infinite family via `m = 9`, period `12`).
6. `OeisA403235.no_pow7`: `∀ n, 2 <= n -> ¬ IsA403235 (7 ^ n)` (complete infinite family via `m = 49`, period `56`).
7. `OeisA403235.no_pow11`: `∀ n, 2 <= n -> ¬ IsA403235 (11 ^ n)` (complete infinite family via `m = 121`, period `110`).
8. `OeisA403235.member_two`: `IsA403235 2` (`F_1^2 + F_2^2 = 2`).

## Docstring Notes

The `.lean` file is kept byte-for-byte identical to the audited build:

- Lines 26-28 and 470 mention `0` axioms next to `member_two`; its actual axiom list is `[propext, Classical.choice, Quot.sound]`.
- Line 17 mentions an earlier draft name `fib_sq_period_of_neg`; the actual proved lemmas are `add_mod_zero_of_neg`, `fib_antiperiod`, `fib_period`, and `fibSqSum_reduce_mod`.

## Honest Scope

This formalization proves the exact telescoping identity, the general Fibonacci-square periodic reduction modulo `p^2`, and complete unconditional exclusion of all prime powers `2^n`, `3^n`, `7^n`, and `11^n` for every `n >= 2`. Exclusion of `p^n` for all primes `p ≠ 5` and `n >= 2` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA403235.lean
shasum -a 256 -c SHA256SUMS.txt
```
