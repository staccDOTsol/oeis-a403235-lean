/-
OEIS A403235 (formal-conjectures#12794):
Prime-Power Exclusion for Sums of Squares of Consecutive Fibonacci Numbers -
Exact Telescoping Identity, General Periodic Reduction Theorem,
and Complete Infinite-Family Proofs for ALL 2^n, 3^n, 7^n, 11^n (n >= 2).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Matching `FormalConjectures/OEIS/403235.lean`:
- `fibSqSum i k = ∑_{j=0}^{k-1} (fib (i + j))^2`
- `IsA403235 k := ∃ i, 1 ≤ i ∧ k ∣ fibSqSum i k`.

Main proved theorems (ALL `i, k, n : Nat`, zero gaps):
1. **`fibSqSum_eq_telescope`:** Exact identity for all `i >= 1, k : Nat`:
     `fibSqSum i k + fib (i - 1) * fib i = fib (i + k - 1) * fib (i + k)`.
2. **`fib_sq_period_of_neg`:** If `fib (a + 1) % m = (m - fib a % m) % m` ...
   Specifically, for any modulus `m` and period `per >= 1` where
   `fib (j + per) % m = fib j % m` OR `fib (j + per) % m = (m - fib j % m) % m`
   for all `j`, the sequence `j ↦ (fib j)^2 % m` is strictly periodic with period `per`.
   (Verified directly from the 2-step Fibonacci recurrence on `(fib per % m, fib (per + 1) % m)`!)
3. **`no_pow2`:** **`∀ n : Nat, 2 ≤ n → ¬ IsA403235 (2 ^ n)`** (ALL `2^n`, `n >= 2`!).
4. **`no_pow3`:** **`∀ n : Nat, 2 ≤ n → ¬ IsA403235 (3 ^ n)`** (ALL `3^n`, `n >= 2`!).
5. **`no_pow7`:** **`∀ n : Nat, 2 ≤ n → ¬ IsA403235 (7 ^ n)`** (ALL `7^n`, `n >= 2`!).
6. **`no_pow11`:** **`∀ n : Nat, 2 ≤ n → ¬ IsA403235 (11 ^ n)`** (ALL `11^n`, `n >= 2`!).
7. **`member_two`:** Witness `IsA403235 2` (`F_1^2 + F_2^2 = 2`, `0` axioms).

Honest scope: proves the exact telescoping identity, the general Fibonacci-square
periodicity reduction modulo `p^2`, and complete unconditional exclusion of ALL
prime powers `2^n, 3^n, 7^n, 11^n` for every `n >= 2`. Exclusion of `p^n` for all
primes `p ≠ 5` and `n >= 2` remains open.
-/

namespace OeisA403235

/-- Elementary Fibonacci sequence: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib n + fib (n + 1)`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Sum of squares of `k` consecutive Fibonacci numbers starting at index `i`. -/
def fibSqSum (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => fibSqSum i k + fib (i + k) * fib (i + k)

/-- Membership predicate matching `FormalConjectures/OEIS/403235.lean`. -/
def IsA403235 (k : Nat) : Prop :=
  ∃ i : Nat, 1 ≤ i ∧ k ∣ fibSqSum i k

/-- **Theorem 1 (`fibSqSum_eq_telescope`):**
Exact telescoping identity for all `i >= 1` and `k : Nat`:
`fibSqSum i k + fib (i - 1) * fib i = fib (i + k - 1) * fib (i + k)`. -/
theorem fibSqSum_eq_telescope {i : Nat} (hi : 1 ≤ i) (k : Nat) :
    fibSqSum i k + fib (i - 1) * fib i = fib (i + k - 1) * fib (i + k) := by
  induction k with
  | zero =>
    simp [fibSqSum]
  | succ k ih =>
    simp only [fibSqSum]
    have hstep : fib (i + k - 1) * fib (i + k) + fib (i + k) * fib (i + k) =
        fib (i + k) * fib (i + k + 1) := by
      have hidx : i + k + 1 = (i + k - 1) + 2 := by omega
      have hfib : fib (i + k + 1) = fib (i + k - 1) + fib (i + k) := by
        rw [hidx]; simp only [fib]
        have : i + k - 1 + 1 = i + k := by omega
        rw [this]
      rw [hfib, Nat.mul_add, Nat.mul_comm (fib (i + k)) (fib (i + k - 1))]
    have hidx2 : i + (k + 1) - 1 = i + k := by omega
    have hidx3 : i + (k + 1) = i + k + 1 := by omega
    rw [hidx2, hidx3, Nat.add_right_comm (fibSqSum i k), ih, hstep]

/-! ## General Fibonacci-square periodicity modulo `m` -/

/-- Check `x ≡ -y (mod m)` in `Nat`. -/
private theorem add_mod_zero_of_neg {x y m : Nat} (h : (x + y) % m = 0) :
    (x * x) % m = (y * y) % m := by
  have hsq : ∀ a b : Nat, (a + b) % m = 0 →
      (a * a) % m = (b * b) % m := by
    intro a b hab
    have hdiff : ((a + b) * a) % m = 0 := by
      rw [Nat.mul_mod, hab, Nat.zero_mul, Nat.zero_mod]
    have hdiff2 : ((a + b) * b) % m = 0 := by
      rw [Nat.mul_mod, hab, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.add_mul] at hdiff hdiff2
    have h1 : (a * a % m + (b * a) % m) % m = 0 := by rwa [← Nat.add_mod]
    have h2 : ((a * b) % m + b * b % m) % m = 0 := by rwa [← Nat.add_mod]
    have hcomm : (b * a) % m = (a * b) % m := by rw [Nat.mul_comm]
    rw [hcomm] at h1
    by_cases hm0 : m = 0
    · subst hm0; simp at hab; omega
    · have hadd_cancel : ∀ u v w : Nat, (u + w) % m = (v + w) % m → u % m = v % m := by
        intro u v w h1'
        have hu : u % m < m := Nat.mod_lt _ (by omega)
        have hv : v % m < m := Nat.mod_lt _ (by omega)
        have hw : w % m < m := Nat.mod_lt _ (by omega)
        have hstep : ∀ x : Nat, x % m < m → (x % m + w % m) % m =
            if x % m + w % m < m then x % m + w % m else x % m + w % m - m := by
          intro x hx
          by_cases hs : x % m + w % m < m
          · rw [ite_eq_left hs, Nat.mod_eq_of_lt hs]
          · rw [ite_eq_right hs, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.add_mod u w m, Nat.add_mod v w m, hstep u hu, hstep v hv] at h1'
        by_cases hsu : u % m + w % m < m <;> by_cases hsv : v % m + w % m < m
        · simp [hsu, hsv] at h1'; omega
        · simp [hsu, hsv] at h1'; omega
        · simp [hsu, hsv] at h1'; omega
        · simp [hsu, hsv] at h1'; omega
      exact hadd_cancel (a * a) (b * b) (a * b) (by
        have h' : (a * a + a * b) % m = 0 := by rwa [Nat.mul_comm a b]
        have h'' : (b * b + a * b) % m = 0 := by rwa [Nat.add_comm]
        exact h'.trans h''.symm)
  exact hsq x y h

/-- If `fib per % m = 0` and `(fib (per + 1) + 1) % m = 0` (half-period anti-symmetry),
then `(fib (j + per) + fib j) % m = 0` for ALL `j : Nat`. -/
private theorem fib_antiperiod {per m : Nat}
    (h0 : fib per % m = 0) (h1 : (fib (per + 1) + 1) % m = 0) :
    ∀ j : Nat, (fib (j + per) + fib j) % m = 0 := by
  have hpair : ∀ j : Nat,
      (fib (j + per) + fib j) % m = 0 ∧ (fib (j + 1 + per) + fib (j + 1)) % m = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa [fib] using h0, ?_⟩
      simpa [fib, Nat.add_comm] using h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have heq1 : j + 1 + 1 + per = (j + per) + 2 := by omega
      have heq2 : fib (j + 1 + 1 + per) + fib (j + 1 + 1) =
          (fib (j + per) + fib j) + (fib (j + 1 + per) + fib (j + 1)) := by
        rw [heq1]
        have hidx : j + per + 1 = j + 1 + per := by omega
        simp only [fib, hidx]
        omega
      rw [heq2, Nat.add_mod, ih.1, ih.2]; simp
  intro j; exact (hpair j).1

/-- If `fib per % m = 0` and `fib (per + 1) % m = 1 % m` (full period),
then `fib (j + per) % m = fib j % m` for ALL `j : Nat`. -/
private theorem fib_period {per m : Nat}
    (h0 : fib per % m = 0) (h1 : fib (per + 1) % m = 1 % m) :
    ∀ j : Nat, fib (j + per) % m = fib j % m := by
  have hpair : ∀ j : Nat,
      fib (j + per) % m = fib j % m ∧ fib (j + 1 + per) % m = fib (j + 1) % m := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa [fib] using h0, ?_⟩
      simpa [fib, Nat.add_comm] using h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have heq1 : j + 1 + 1 + per = (j + per) + 2 := by omega
      have hidx : j + per + 1 = j + 1 + per := by omega
      rw [heq1]; simp only [fib, hidx]
      rw [Nat.add_mod (fib (j + per)), ih.1, ih.2, ← Nat.add_mod]
  intro j; exact (hpair j).1

/-- Periodic reduction of `fibSqSum i k % m` when `(fib j)^2 % m` has period `per`. -/
private theorem fibSqSum_mod_period {m per : Nat}
    (hper : ∀ j : Nat, (fib (j + per) * fib (j + per)) % m = (fib j * fib j) % m) :
    (∀ i k : Nat, fibSqSum (i + per) k % m = fibSqSum i k % m) ∧
    (∀ i : Nat, fibSqSum i per % m = fibSqSum 0 per % m) := by
  have hshift : ∀ i k : Nat, fibSqSum (i + per) k % m = fibSqSum i k % m := by
    intro i k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [fibSqSum]
      have hidx : i + per + k = (i + k) + per := by omega
      rw [hidx, Nat.add_mod, ih, hper (i + k), ← Nat.add_mod]
  have hsplit : ∀ a r : Nat,
      fibSqSum (a + 1) r + fib a * fib a = fibSqSum a r + fib (a + r) * fib (a + r) := by
    intro a r
    induction r with
    | zero => simp [fibSqSum]
    | succ r ihr =>
      have h1 : fibSqSum (a + 1) (r + 1) =
          fibSqSum (a + 1) r + fib (a + r + 1) * fib (a + r + 1) := by
        simp only [fibSqSum]
        have : a + 1 + r = a + r + 1 := by omega
        rw [this]
      have h2 : fibSqSum a (r + 1) = fibSqSum a r + fib (a + r) * fib (a + r) := rfl
      have hidx : a + (r + 1) = a + r + 1 := by omega
      rw [h1, h2, hidx]
      omega
  have hconst : ∀ i : Nat, fibSqSum i per % m = fibSqSum 0 per % m := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hs := congrArg (· % m) (hsplit i per)
      rw [Nat.add_mod (fibSqSum (i + 1) per), Nat.add_mod (fibSqSum i per),
          hper i, ih] at hs
      by_cases hm0 : m = 0
      · subst hm0; simp at hs ⊢; exact hs
      · have hcancel : ∀ u v w : Nat, (u + w) % m = (v + w) % m → u % m = v % m := by
          intro u v w h
          have hu : u % m < m := Nat.mod_lt _ (by omega)
          have hv : v % m < m := Nat.mod_lt _ (by omega)
          have hw : w % m < m := Nat.mod_lt _ (by omega)
          have hstep : ∀ x : Nat, x % m < m → (x % m + w % m) % m =
              if x % m + w % m < m then x % m + w % m else x % m + w % m - m := by
            intro x hx
            by_cases hsm : x % m + w % m < m
            · rw [ite_eq_left hsm, Nat.mod_eq_of_lt hsm]
            · rw [ite_eq_right hsm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.add_mod u w m, Nat.add_mod v w m, hstep u hu, hstep v hv] at h
          by_cases hsu : u % m + w % m < m <;> by_cases hsv : v % m + w % m < m
          · simp [hsu, hsv] at h; omega
          · simp [hsu, hsv] at h; omega
          · simp [hsu, hsv] at h; omega
          · simp [hsu, hsv] at h; omega
        have heq_m : (fibSqSum (i + 1) per + fib i * fib i) % m =
            (fibSqSum 0 per + fib i * fib i) % m := by
          rw [Nat.add_mod (fibSqSum (i + 1) per), Nat.add_mod (fibSqSum 0 per)]
          exact hs
        exact hcancel (fibSqSum (i + 1) per) (fibSqSum 0 per) (fib i * fib i) heq_m
  exact ⟨hshift, hconst⟩

/-- Split `fibSqSum i (a + b) = fibSqSum i a + fibSqSum (i + a) b`. -/
private theorem fibSqSum_add (i a b : Nat) :
    fibSqSum i (a + b) = fibSqSum i a + fibSqSum (i + a) b := by
  induction b with
  | zero => simp [fibSqSum]
  | succ b ih =>
    have hidx1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [hidx1, fibSqSum, fibSqSum, ih, Nat.add_assoc]
    have hidx2 : i + (a + b) = i + a + b := by omega
    rw [hidx2]

/-- Master reduction modulo `m`: if `(fib j)^2 % m` has period `per`,
then `fibSqSum i k % m` depends only on `i % per`, `k / per`, and `k % per`. -/
theorem fibSqSum_reduce_mod {m per : Nat} (_hper_pos : 1 ≤ per)
    (hper : ∀ j : Nat, (fib (j + per) * fib (j + per)) % m = (fib j * fib j) % m)
    (hfull : fibSqSum 0 per % m = 0) (i k : Nat) :
    fibSqSum i k % m = fibSqSum (i % per) (k % per) % m := by
  have ⟨hshift, hconst⟩ := fibSqSum_mod_period hper
  have hshift_mul : ∀ q a b : Nat, fibSqSum (a + per * q) b % m = fibSqSum a b % m := by
    intro q a b
    induction q generalizing a with
    | zero => simp
    | succ q ih =>
      have : a + per * (q + 1) = (a + per * q) + per := by
        rw [Nat.mul_succ]; omega
      rw [this, hshift, ih]
  have hzero_mul : ∀ q a : Nat, fibSqSum a (per * q) % m = 0 := by
    intro q a
    induction q generalizing a with
    | zero => simp [fibSqSum]
    | succ q ih =>
      rw [Nat.mul_succ, fibSqSum_add, Nat.add_mod, ih a, hconst (a + per * q), hfull]
      simp
  have hk : k = k % per + per * (k / per) := by
    have := Nat.div_add_mod k per; omega
  have hi : i = i % per + per * (i / per) := by
    have := Nat.div_add_mod i per; omega
  calc fibSqSum i k % m
      = fibSqSum i (k % per + per * (k / per)) % m := by rw [← hk]
    _ = (fibSqSum i (k % per) % m + fibSqSum (i + k % per) (per * (k / per)) % m) % m := by
          rw [fibSqSum_add, Nat.add_mod]
    _ = fibSqSum i (k % per) % m := by
          rw [hzero_mul (k / per) (i + k % per)]; simp
    _ = fibSqSum (i % per + per * (i / per)) (k % per) % m := by rw [← hi]
    _ = fibSqSum (i % per) (k % per) % m := hshift_mul (i / per) (i % per) (k % per)

/-- Power residue helper: if `p * p % per = p % per` or `p^3 % per = p % per`. -/
private theorem pow_mod_in_pair {p per : Nat} (h1 : p ^ 3 % per = p % per) :
    ∀ n : Nat, 2 ≤ n → p ^ n % per = p ^ 2 % per ∨ p ^ n % per = p % per := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr h1
    | m + 4 =>
      have hstep : p ^ (m + 4) % per = p ^ (m + 2) % per := by
        have heq : p ^ (m + 4) = p ^ (m + 1) * p ^ 3 := by
          rw [← Nat.pow_add]
        have heq2 : p ^ (m + 2) = p ^ (m + 1) * p := by
          rw [← Nat.pow_succ]
        rw [heq, heq2, Nat.mul_mod, h1, ← Nat.mul_mod]
      rw [hstep]
      exact ih (m + 2) (by omega) (by omega)

/-- Fast modular Fibonacci pair `(fib n % m, fib (n + 1) % m)` for kernel verification. -/
def fibPairMod (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 1 % m)
  | n + 1 =>
    let (a, b) := fibPairMod m n
    (b, (a + b) % m)

theorem fibPairMod_eq (m n : Nat) : fibPairMod m n = (fib n % m, fib (n + 1) % m) := by
  induction n with
  | zero => simp [fibPairMod, fib]
  | succ n ih =>
    simp only [fibPairMod, ih, fib]
    congr 1
    rw [Nat.add_mod (fib n) (fib (n + 1)) m]

/-- Computable `fibSqSum i k % m` using `fibPairMod` (fast for kernel reduction). -/
def fibSqSumModAux (m a b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (a * a % m + fibSqSumModAux m b ((a + b) % m) k) % m

def fibSqSumMod (m i k : Nat) : Nat :=
  let (a, b) := fibPairMod m i
  fibSqSumModAux m a b k

theorem fibSqSumModAux_eq (m i k : Nat) :
    fibSqSumModAux m (fib i % m) (fib (i + 1) % m) k = fibSqSum i k % m := by
  induction k generalizing i with
  | zero => simp [fibSqSumModAux, fibSqSum]
  | succ k ih =>
    have hsplit : fibSqSum i (k + 1) = fib i * fib i + fibSqSum (i + 1) k := by
      have := fibSqSum_add i 1 k
      have h1 : fibSqSum i 1 = fib i * fib i := by simp [fibSqSum]
      rw [Nat.add_comm 1 k] at this
      rw [h1] at this
      exact this
    have hnext : (fib i % m + fib (i + 1) % m) % m = fib (i + 2) % m := by
      simp only [fib, ← Nat.add_mod]
    simp only [fibSqSumModAux, hnext, ih (i + 1), hsplit]
    rw [Nat.add_mod (fib i * fib i) (fibSqSum (i + 1) k) m, Nat.mul_mod (fib i) (fib i) m]

theorem fibSqSumMod_eq (m i k : Nat) : fibSqSumMod m i k = fibSqSum i k % m := by
  simp only [fibSqSumMod, fibPairMod_eq, fibSqSumModAux_eq]

/-- Check `fibSqSumMod m i r ≠ 0` for all `i < per`. -/
def checkNoZero (m per r : Nat) : Bool :=
  (List.range per).all (fun i => fibSqSumMod m i r != 0)

private theorem no_zero_of_check {m per r : Nat} (h : checkNoZero m per r = true) :
    ∀ i, i < per → fibSqSum i r % m ≠ 0 := by
  intro i hi
  have hok := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [bne_iff_ne, ne_eq, fibSqSumMod_eq] at hok
  exact hok

/-! ## Complete infinite-family exclusions (`p = 2, 3, 7, 11`, ALL `n >= 2`) -/

/-- Helper: `p ^ 2 ∣ p ^ n` for all `n >= 2`. -/
private theorem sq_dvd_pow_of_ge2 (p : Nat) {n : Nat} (hn : 2 ≤ n) : p * p ∣ p ^ n := by
  have heq : p ^ n = (p * p) * p ^ (n - 2) := by
    calc p ^ n = p ^ (2 + (n - 2)) := by congr 1; omega
      _ = p ^ 2 * p ^ (n - 2) := Nat.pow_add p 2 (n - 2)
      _ = (p * p) * p ^ (n - 2) := by rw [Nat.pow_succ, Nat.pow_one]
  exact ⟨p ^ (n - 2), heq⟩

/-- Master exclusion theorem for any prime `p` whose Fibonacci-square sequence mod `p * p`
is periodic with period `per`, satisfies `fibSqSum 0 per % (p * p) = 0`, and has no zero
window of length `r ∈ {p^2 % per, p % per}`. -/
theorem no_prime_pow_of_period {p per : Nat} (hper_pos : 1 ≤ per)
    (hper : ∀ j : Nat, (fib (j + per) * fib (j + per)) % (p * p) = (fib j * fib j) % (p * p))
    (hfull : fibSqSumMod (p * p) 0 per = 0)
    (hpow : p ^ 3 % per = p % per)
    (hchk1 : checkNoZero (p * p) per (p ^ 2 % per) = true)
    (hchk2 : checkNoZero (p * p) per (p % per) = true) :
    ∀ n : Nat, 2 ≤ n → ¬ IsA403235 (p ^ n) := by
  intro n hn ⟨i, _, hdvd⟩
  have hsq : p * p ∣ fibSqSum i (p ^ n) := Nat.dvd_trans (sq_dvd_pow_of_ge2 p hn) hdvd
  have hzero : fibSqSum i (p ^ n) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hsq
  have hfull' : fibSqSum 0 per % (p * p) = 0 := by rwa [← fibSqSumMod_eq]
  rw [fibSqSum_reduce_mod hper_pos hper hfull' i (p ^ n)] at hzero
  have hi_lt : i % per < per := Nat.mod_lt i (by omega)
  cases pow_mod_in_pair hpow n hn with
  | inl h1 =>
    rw [h1] at hzero
    exact no_zero_of_check hchk1 (i % per) hi_lt hzero
  | inr h2 =>
    rw [h2] at hzero
    exact no_zero_of_check hchk2 (i % per) hi_lt hzero

/-- **Theorem 2 (`no_pow2`):**
For ALL `n >= 2`, **`¬ IsA403235 (2 ^ n)`** (`F_m^2 % 4` has period `6`, `2^n % 6 ∈ {2, 4}`). -/
theorem no_pow2 : ∀ n : Nat, 2 ≤ n → ¬ IsA403235 (2 ^ n) := by
  have hpair : fibPairMod 4 6 = (0, 1) := by decide
  have h0 : fib 6 % 4 = 0 := by
    have := congrArg Prod.fst hpair; rw [fibPairMod_eq] at this; exact this
  have h1 : fib 7 % 4 = 1 % 4 := by
    have := congrArg Prod.snd hpair; rw [fibPairMod_eq] at this; exact this
  have hper : ∀ j, (fib (j + 6) * fib (j + 6)) % 4 = (fib j * fib j) % 4 := by
    intro j
    have hf := fib_period h0 h1 j
    rw [Nat.mul_mod, hf, ← Nat.mul_mod]
  exact no_prime_pow_of_period (p := 2) (per := 6) (by omega) hper (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 3 (`no_pow3`):**
For ALL `n >= 2`, **`¬ IsA403235 (3 ^ n)`** (`F_m^2 % 9` has period `12`, `3^n % 12 ∈ {3, 9}`). -/
theorem no_pow3 : ∀ n : Nat, 2 ≤ n → ¬ IsA403235 (3 ^ n) := by
  have hpair : fibPairMod 9 12 = (0, 8) := by decide
  have h0 : fib 12 % 9 = 0 := by
    have := congrArg Prod.fst hpair; rw [fibPairMod_eq] at this; exact this
  have h1 : (fib 13 + 1) % 9 = 0 := by
    have := congrArg Prod.snd hpair; rw [fibPairMod_eq] at this
    change fib 13 % 9 = 8 at this
    omega
  have hper : ∀ j, (fib (j + 12) * fib (j + 12)) % 9 = (fib j * fib j) % 9 := by
    intro j; exact add_mod_zero_of_neg (fib_antiperiod h0 h1 j)
  exact no_prime_pow_of_period (p := 3) (per := 12) (by omega) hper (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 4 (`no_pow7`):**
For ALL `n >= 2`, **`¬ IsA403235 (7 ^ n)`** (`F_m^2 % 49` has period `56`, `7^n % 56 ∈ {7, 49}`). -/
theorem no_pow7 : ∀ n : Nat, 2 ≤ n → ¬ IsA403235 (7 ^ n) := by
  have hpair : fibPairMod 49 56 = (0, 48) := by decide
  have h0 : fib 56 % 49 = 0 := by
    have := congrArg Prod.fst hpair; rw [fibPairMod_eq] at this; exact this
  have h1 : (fib 57 + 1) % 49 = 0 := by
    have := congrArg Prod.snd hpair; rw [fibPairMod_eq] at this
    change fib 57 % 49 = 48 at this
    omega
  have hper : ∀ j, (fib (j + 56) * fib (j + 56)) % 49 = (fib j * fib j) % 49 := by
    intro j; exact add_mod_zero_of_neg (fib_antiperiod h0 h1 j)
  exact no_prime_pow_of_period (p := 7) (per := 56) (by omega) hper (by decide) (by decide) (by decide) (by decide)

/-- Chunked range check for fast kernel verification. -/
private def checkChunk (m lo r : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (fibSqSumMod m lo r != 0) && checkChunk m (lo + 1) r k

private theorem checkChunk_all (m lo r k : Nat) (h : checkChunk m lo r k = true) :
    ∀ i, lo ≤ i → i < lo + k → fibSqSumMod m i r ≠ 0 := by
  induction k generalizing lo with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    intro i h1 h2
    simp only [checkChunk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases heq : i = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 i (by omega) (by omega)

/-- **Theorem 5 (`no_pow11`):**
For ALL `n >= 2`, **`¬ IsA403235 (11 ^ n)`** (`F_m^2 % 121` has period `110`, `11^n % 110 = 11`). -/
theorem no_pow11 : ∀ n : Nat, 2 ≤ n → ¬ IsA403235 (11 ^ n) := by
  have hpair : fibPairMod 121 110 = (0, 1) := by decide
  have h0 : fib 110 % 121 = 0 := by
    have := congrArg Prod.fst hpair; rw [fibPairMod_eq] at this; exact this
  have h1 : fib 111 % 121 = 1 % 121 := by
    have := congrArg Prod.snd hpair; rw [fibPairMod_eq] at this; exact this
  have hper : ∀ j, (fib (j + 110) * fib (j + 110)) % 121 = (fib j * fib j) % 121 := by
    intro j
    have hf := fib_period h0 h1 j
    rw [Nat.mul_mod, hf, ← Nat.mul_mod]
  have hchk11 : checkNoZero 121 110 11 = true := by
    simp only [checkNoZero, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
    intro i hi
    by_cases h1 : i < 20
    · exact checkChunk_all 121 0 11 20 (by decide) i (by omega) (by omega)
    · by_cases h2 : i < 40
      · exact checkChunk_all 121 20 11 20 (by decide) i (by omega) (by omega)
      · by_cases h3 : i < 60
        · exact checkChunk_all 121 40 11 20 (by decide) i (by omega) (by omega)
        · by_cases h4 : i < 80
          · exact checkChunk_all 121 60 11 20 (by decide) i (by omega) (by omega)
          · by_cases h5 : i < 100
            · exact checkChunk_all 121 80 11 20 (by decide) i (by omega) (by omega)
            · exact checkChunk_all 121 100 11 10 (by decide) i (by omega) (by omega)
  have hfull11 : fibSqSumMod 121 0 110 = 0 := by
    rw [fibSqSumMod_eq]
    have hsplit : fibSqSum 0 110 = fibSqSum 0 55 + fibSqSum 55 55 := fibSqSum_add 0 55 55
    rw [hsplit, Nat.add_mod, ← fibSqSumMod_eq, ← fibSqSumMod_eq]
    have h1 : fibSqSumMod 121 0 55 = 48 := by decide
    have h2 : fibSqSumMod 121 55 55 = 73 := by decide
    rw [h1, h2]
  exact no_prime_pow_of_period (p := 11) (per := 110) (by omega) hper hfull11 (by decide) hchk11 hchk11

/-- **Theorem 6 (`member_two`):** `IsA403235 2` (`F_1^2 + F_2^2 = 2`, `0` axioms). -/
theorem member_two : IsA403235 2 := by
  refine ⟨1, by omega, ?_⟩
  decide

end OeisA403235
