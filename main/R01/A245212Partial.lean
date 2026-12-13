/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# OEIS A245212 — structural partial results, not a solution of the conjecture

The definition `a` below is copied verbatim from the Google Formal Conjectures
file FormalConjectures/OEIS/245212.lean, commit
e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322. The imports, notation, and results
below are standalone Mathlib code. No dependency on the upstream open theorem.
The OEIS all-divisor formula is proved in `all_divisors`.
Data source for `first_twenty`: https://oeis.org/A245212/b245212.txt (1–20).
-/

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- $a(n) = n \tau(n) - \sum_{d \mid n, d < n} d \tau(d)$, where $\tau(n)$
is the number of divisors of $n$. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (n.divisors.card : ℤ) - ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)

set_option maxHeartbeats 1800000

/-- A kernel check of the first twenty OEIS entries, not a floating-point or VM test. -/
theorem first_twenty :
    (List.range 20).map (fun i => a (i+1)) =
    [1, 3, 5, 7, 9, 13, 13, 15, 20, 25, 21, 25, 25, 37, 43, 31, 33, 46, 37, 53] := by
  rfl

def P (n : ℕ) : ℤ := (n : ℤ) * (n.divisors.card : ℤ)
def F (n : ℕ) : ℤ := ∑ d ∈ n.divisors, P d
abbrev S (n : ℕ) : ℤ := (σ 1 n : ℤ)
def H (n : ℕ) : ℤ := F n - P n
def L (n : ℕ) : ℤ := F n - S n
def D (n : ℕ) : ℤ := a n - S n

theorem F_decompose {n : ℕ} (hn : 0 < n) :
    F n = P n + ∑ d ∈ n.properDivisors, P d := by
  unfold F
  rw [← Nat.cons_self_properDivisors hn.ne', sum_cons]

theorem all_divisors {n : ℕ} (hn : 0 < n) :
    a n = 2 * (n : ℤ) * (n.divisors.card : ℤ) -
          ∑ d ∈ n.divisors, (d : ℤ) * (d.divisors.card : ℤ) := by
  change P n - (∑ d ∈ n.properDivisors, P d) = _ - F n
  rw [F_decompose hn]
  unfold P
  ring

theorem D_eq {n : ℕ} (hn : 0 < n) :
    D n = 2 * P n - F n - S n := by
  unfold D
  rw [all_divisors hn, mul_assoc]
  rfl

theorem H_pos {n : ℕ} (hn : 1 < n) : 0 < H n := by
  unfold H
  rw [F_decompose (by omega), add_sub_cancel_left]
  apply Finset.sum_pos'
  · intro i _
    unfold P
    positivity
  · exact ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd _, hn⟩, by simp [P]⟩

theorem P_mul {m n : ℕ} (h : m.Coprime n) : P (m*n) = P m * P n := by
  simp only [P, h.card_divisors_mul, Nat.cast_mul]
  ring

theorem S_mul {m n : ℕ} (h : m.Coprime n) : S (m*n) = S m * S n := by
  simp only [S, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

open scoped ArithmeticFunction.zeta in
theorem F_mul {m n : ℕ} (h : m.Coprime n) : F (m*n) = F m * F n := by
  have hf := (ArithmeticFunction.isMultiplicative_zeta.mul
      (ArithmeticFunction.isMultiplicative_id.pmul
        (ArithmeticFunction.isMultiplicative_sigma (k := 0)))).map_mul_of_coprime h
  simpa only [ArithmeticFunction.zeta_mul_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.id_apply, ArithmeticFunction.sigma_zero_apply, Nat.cast_sum,
    Nat.cast_mul, F, P] using congrArg (fun t : ℕ => (t : ℤ)) hf

theorem P_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) = (p : ℤ)^e * (e+1 : ℤ) := by
  simp only [P, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem S_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^(e+1)) = S (p^e) + (p : ℤ)^(e+1) := by
  simp only [S, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow]

theorem F_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p^(e+1)) = F (p^e) + P (p^(e+1)) := by
  simp only [F, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ]

/-- A prime-power identity that does not require division or a geometric-series limit. -/
theorem L_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    L (p^e) = (p : ℤ) * H (p^e) := by
  induction e with
  | zero => simp [L, H, F, P, S]
  | succ e ih =>
    unfold L H at *
    rw [F_step hp, S_step hp, P_pp hp]
    rw [P_pp hp] at ih
    push_cast
    rw [pow_succ]
    linarith only [ih]

theorem S_two (k : ℕ) : S (2^k) = 2^(k+1) - 1 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_step prime_two, ih]
    norm_num
    ring

theorem F_two (k : ℕ) : F (2^k) = (k+1 : ℤ)*2^(k+1) - (2^(k+1) - 1) := by
  have h := L_pp prime_two k
  unfold L H at h
  rw [S_two, P_pp prime_two] at h
  norm_num at h
  simp only [pow_succ] at h ⊢
  linarith only [h]

/-- Exact signed defect on a full 2-adic ray. -/
theorem ray (k : ℕ) {m : ℕ} (hm : Odd m) :
    D (2^k*m) = (2^(k+1)-1) * L m - (k+1 : ℤ)*2^(k+1) * H m := by
  have h := (Nat.coprime_two_left.mpr hm).pow_left k
  have mp : 0 < m := by rw [Nat.odd_iff] at hm; omega
  rw [D_eq (by positivity), P_mul h, F_mul h, S_mul h, S_two, F_two, P_pp prime_two]
  norm_num
  unfold L H
  ring

theorem power_of_two (k : ℕ) : a (2^k) = (σ 1 (2^k) : ℤ) := by
  have h := ray k (m := 1) (by decide)
  simpa [D, L, H, F, P, S, sub_eq_zero] using h

/-- The entire right-to-left implication of the Google problem. -/
theorem sufficiency {n : ℕ} (h : ∃ k : ℕ, n = 2^k) :
    a n = (σ 1 n : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  exact power_of_two k

/-- An integral parametrization. Both equalities involve the same integer q. -/
theorem solution_iff (k : ℕ) {m : ℕ} (hm : Odd m) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔
    ∃ q : ℤ, L m = 2^(k+1)*q ∧ ((k : ℤ)+1)*H m = (2^(k+1)-1)*q := by
  change a (2^k*m) = S (2^k*m) ↔ _
  rw [← sub_eq_zero]
  change D (2^k*m) = 0 ↔ _
  rw [ray k hm]
  constructor
  · intro h
    refine ⟨L m - (k+1 : ℤ)*H m, ?_, ?_⟩ <;> linarith only [h]
  · rintro ⟨q, hq, ht⟩
    rw [hq, mul_right_comm ((k : ℤ)+1), ht]
    ring

/-- In particular every solution passes a 2-adic divisibility test on its odd part. -/
theorem dyadic_obstruction (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    (2:ℤ)^(k+1) ∣ F m - S m := by
  obtain ⟨q, hq, _⟩ := (solution_iff k hm).mp ha
  exact ⟨q, hq⟩

/-- Exact signed formula for one odd prime in the support. -/
theorem pp_defect (k : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    D (2^k * p^e) =
      ((2^(k+1)-1) * (p : ℤ) - (k+1 : ℤ)*2^(k+1)) * H (p^e) := by
  rw [ray k (ho.pow : Odd (p ^ e)), L_pp hp]
  ring

/-- In particular the defect never vanishes at 2^k times a nontrivial odd prime power. -/
theorem exclude_one_odd_prime (k : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {e : ℕ} (he : 0 < e) :
    a (2^k*p^e) ≠ (σ 1 (2^k*p^e) : ℤ) := by
  intro ha
  have hd : D (2^k*p^e) = 0 := sub_eq_zero.mpr ha
  rw [pp_defect k hp ho] at hd
  have hh := H_pos (Nat.one_lt_pow he.ne' hp.one_lt)
  have hc := (mul_eq_zero.mp hd).resolve_right hh.ne'
  have hpe : (2:ℤ) ∣ (p:ℤ) := by
    refine ⟨2^k*((p:ℤ) - ((k:ℤ)+1)), ?_⟩
    rw [pow_succ] at hc
    linarith only [hc]
  have hpe' : 2 ∣ p := by exact_mod_cast hpe
  rw [Nat.odd_iff] at ho
  omega

/-- For odd prime powers the sign is strictly positive. -/
theorem odd_prime_power_strict {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {e : ℕ} (he : 0 < e) : (σ 1 (p^e) : ℤ) < a (p^e) := by
  have h := pp_defect 0 hp ho e
  norm_num at h
  have hp3 : (2:ℤ) < (p:ℤ) := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hh := H_pos (Nat.one_lt_pow he.ne' hp.one_lt)
  apply sub_pos.mp
  change 0 < D (p^e)
  rw [h]
  exact mul_pos (sub_pos.mpr hp3) hh

/-- The stated equivalence for every number with at most one odd prime in its support. -/
theorem conjecture_two_times_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (2^k*p^e) = (σ 1 (2^k*p^e) : ℤ) ↔ ∃ j : ℕ, 2^k*p^e = 2^j := by
  refine ⟨fun ha => ?_, sufficiency⟩
  by_cases ht : p = 2
  · subst p
    exact ⟨k+e, (pow_add 2 k e).symm⟩
  by_cases he : e = 0
  · exact ⟨k, by simp [he]⟩
  exact (exclude_one_odd_prime k hp (hp.odd_of_ne_two ht) (by omega : 0 < e) ha).elim

/-- The two divisor sums have opposite parity on any nontrivial odd squarefree number. -/
theorem squarefree_parity (m : ℕ) (hm : Odd m) (hm1 : 1 < m) (hs : Squarefree m) :
    Odd (F m) ∧ Even (S m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p n hp hn =>
    obtain ⟨_, rfl⟩ := (Nat.squarefree_pow_iff hp.ne_one hn.ne').mp hs
    rw [pow_one] at hm ⊢
    have hs1 := S_step hp 0
    have hf1 := F_step hp 0
    rw [P_pp hp] at hf1
    have hf0 : F 1 = 1 := by simp [F, P]
    have hs0 : S 1 = 1 := by simp [S]
    norm_num [hf0, hs0] at hs1 hf1
    obtain ⟨u, hu⟩ := hm
    constructor
    · refine ⟨p, ?_⟩
      linarith only [hf1]
    · refine ⟨(u:ℤ)+1, ?_⟩
      rw [hs1, hu]
      push_cast
      ring
  | coprime a b ha hb hc ia ib =>
    obtain ⟨oa, ob⟩ := Nat.odd_mul.mp hm
    obtain ⟨sa, sb⟩ := (Nat.squarefree_mul hc).mp hs
    rw [F_mul hc, S_mul hc]
    exact ⟨(ia oa ha sa).1.mul (ib ob hb sb).1, (ia oa ha sa).2.mul_right _⟩

/-- Excludes arbitrarily many distinct odd primes if their exponents are all one. -/
theorem exclude_odd_squarefree (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (hs : Squarefree m) : a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ) := by
  intro h
  obtain ⟨q, hq⟩ := dyadic_obstruction k hm h
  rw [pow_succ, mul_comm (2^k : ℤ), mul_assoc] at hq
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := squarefree_parity m hm hm1 hs
  omega

/-- The equivalence when the odd part is squarefree. -/
theorem conjecture_squarefree_odd_part (k : ℕ) {m : ℕ} (hm : Odd m)
    (hs : Squarefree m) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔ ∃ j : ℕ, 2^k*m = 2^j := by
  refine ⟨fun ha => ?_, sufficiency⟩
  by_cases h1 : m = 1
  · exact ⟨k, by simp [h1]⟩
  have m1 : 1 < m := by rw [Nat.odd_iff] at hm; omega
  exact (exclude_odd_squarefree k hm m1 hs ha).elim

/-- For fixed m > 1, D ≤ 0 at k forces L/H ≤ k+2.
    All quantities here are integers; the inequality is cross multiplied. -/
theorem upper_of_nonpos (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (hd : D (2^k*m) ≤ 0) : L m ≤ (k+2 : ℤ)*H m := by
  have hh := H_pos hm1
  rw [ray k hm] at hd
  have hB : (k : ℤ) + 2 ≤ 2^(k+1) := by
    have ht : k + 2 ≤ 2^(k+1) := Nat.lt_two_pow_self (n := k+1)
    exact_mod_cast ht
  have hA : (0:ℤ) < 2^(k+1) - 1 := by omega
  apply le_of_mul_le_mul_left _ hA
  linarith only [hd, mul_le_mul_of_nonneg_right hB hh.le]

/-- For fixed m > 1, D ≥ 0 at k forces k+1 < L/H. -/
theorem lower_of_nonneg (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (hd : 0 ≤ D (2^k*m)) : (k+1 : ℤ)*H m < L m := by
  have hh := H_pos hm1
  rw [ray k hm] at hd
  have hA : (0:ℤ) < 2^(k+1) - 1 := by
    exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  apply lt_of_mul_lt_mul_left _ hA.le
  have hpos : 0 < (k+1 : ℤ)*H m := by positivity
  linarith only [hd, hpos]

/-- Along a fixed nontrivial odd part the sign can cross zero only once.
    The proof does not assert that the defect itself is monotone. -/
theorem negative_after {m k j : ℕ} (hm : Odd m) (hm1 : 1 < m) (hkj : k < j)
    (hd : a (2^k*m) ≤ (σ 1 (2^k*m) : ℤ)) :
    a (2^j*m) < (σ 1 (2^j*m) : ℤ) := by
  by_contra! hj
  have hu := upper_of_nonpos k hm hm1 (sub_nonpos.mpr hd)
  have hl := lower_of_nonneg j hm hm1 (sub_nonneg.mpr hj)
  have ht : (k : ℤ)+2 ≤ j+1 := by omega
  exact hl.not_ge (hu.trans (mul_le_mul_of_nonneg_right ht (H_pos hm1).le))

/-- Uniformly in m, the only possible k is ceil(L/H)−2. No search limit. -/
theorem unique_exponent {m k j : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (hk : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hj : a (2^j*m) = (σ 1 (2^j*m) : ℤ)) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · exact ((negative_after hm hm1 h hk.le).ne hj).elim
  · exact h
  · exact ((negative_after hm hm1 h hj.le).ne hk).elim

/-- The unweighted sum is at most the number of divisors times n. -/
theorem S_le_P (n : ℕ) : S n ≤ P n := by
  unfold S P
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (n:ℤ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.mem_divisors.mp hd).1
    _ = _ := by simp [mul_comm]

theorem L_pos {m : ℕ} (hm : 1 < m) : 0 < L m := by
  have hh := H_pos hm
  unfold H at hh
  unfold L
  linarith only [hh, S_le_P m]

/-- Slack in the Euler-totient bound. -/
def E (m : ℕ) : ℤ := (m:ℤ)*(P m-S m) - (m.totient:ℤ)*L m

theorem E_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : E (p^e) = 0 := by
  cases e with
  | zero => simp [E, L, F, P, S]
  | succ e =>
    have h := L_pp hp (e+1)
    unfold L H at h
    unfold E L
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one, Nat.cast_pow, Nat.cast_pow, pow_succ]
    linarith only [congrArg (fun t : ℤ => (p:ℤ)^e*t) h]

theorem E_coprime_pos {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hc : x.Coprime y)
    (ex : 0 ≤ E x) (ey : 0 ≤ E y) : 0 < E (x*y) := by
  have sx : 0 < S x := by
    unfold S
    exact_mod_cast ArithmeticFunction.sigma_pos 1 x (by omega)
  have sy : 0 < S y := by
    unfold S
    exact_mod_cast ArithmeticFunction.sigma_pos 1 y (by omega)
  have py : 0 < P y := sy.trans_le (S_le_P y)
  have fx : (0:ℤ) < x.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < x))
  have fy : (0:ℤ) < y.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < y))
  have dx : 0 < (x:ℤ) - x.totient := sub_pos.mpr (by exact_mod_cast Nat.totient_lt x hx)
  have dy : 0 < (y:ℤ) - y.totient := sub_pos.mpr (by exact_mod_cast Nat.totient_lt y hy)
  have lx := L_pos hx
  have ly := L_pos hy
  have balance : E (x*y) =
      E x * y * P y + (x.totient:ℤ)*L x * (E y + ((y:ℤ)-y.totient)*S y) +
      (x:ℤ)*S x*E y + ((x:ℤ)-x.totient)*y.totient*S x*L y := by
    unfold E L
    rw [P_mul hc, S_mul hc, F_mul hc, Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [balance]
  positivity

/-- Equivalent to m(F−P) ≤ (m−φ(m))(F−S). Sharp for prime powers. -/
theorem E_nonneg (m : ℕ) : 0 ≤ E m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [E]
  | one => simp [E, L, F, P, S]
  | prime_pow p e hp _ => exact (E_prime_pow hp e).ge
  | coprime a b ha hb hc ia ib => exact (E_coprime_pos ha hb hc ia ib).le

/-- An unconditional sufficient criterion for strict positivity on a dyadic ray. -/
theorem positive_of_totient (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (h : ((k:ℤ)+1)*2^(k+1)*((m:ℤ)-m.totient) < (2^(k+1)-1)*(m:ℤ)) :
    (σ 1 (2^k*m) : ℤ) < a (2^k*m) := by
  have hL := L_pos hm1
  have hE := E_nonneg m
  have hb : 0 < ((k:ℤ)+1) * 2^(k+1) := by positivity
  have balance : (m:ℤ) * D (2^k*m) =
      ((2^(k+1)-1)*(m:ℤ) - ((k:ℤ)+1)*2^(k+1)*((m:ℤ)-m.totient))*L m +
      ((k:ℤ)+1)*2^(k+1)*E m := by
    rw [ray k hm]
    unfold E L H
    ring
  have hpos : 0 < (m:ℤ)*D (2^k*m) := by
    rw [balance]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hL) (mul_nonneg hb.le hE)
  apply sub_pos.mp
  change 0 < D (2^k*m)
  exact pos_of_mul_pos_right hpos (by positivity)

/-- For example, all odd n > 1 with 2φ(n) > n have a(n) > σ(n). -/
theorem odd_totient_strict {n : ℕ} (hn : Odd n) (hn1 : 1 < n) (ht : n < 2*n.totient) :
    (σ 1 n : ℤ) < a n := by
  have h := positive_of_totient 0 hn hn1 (by norm_num; omega)
  simpa using h

/-- In particular, two different odd primes occurring to any positive powers
    still give strict positivity. Their names are ordered to avoid duplication. -/
theorem odd_two_prime_strict {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (e f : ℕ) :
    (σ 1 (p^(e+1)*q^(f+1)) : ℤ) < a (p^(e+1)*q^(f+1)) := by
  apply odd_totient_strict (op.pow.mul oq.pow)
  · exact one_lt_mul_of_lt_of_le (Nat.one_lt_pow (by omega) hp.one_lt)
      (Nat.one_lt_pow (by omega) hq.one_lt).le
  · have hc := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow (e+1) (f+1)
    rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq]
    have hsmall : p*q < 2*((p-1)*(q-1)) := by
      have h3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at op; omega
      have h5 : 5 ≤ q := by rw [Nat.odd_iff] at oq; omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h3
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h5
      rw [show 3+u-1 = 2+u by omega, show 5+v-1 = 4+v by omega]
      nlinarith
    calc
      _ = (p^e*q^f)*(p*q) := by ring
      _ < (p^e*q^f)*(2*((p-1)*(q-1))) :=
        Nat.mul_lt_mul_of_pos_left hsmall (mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
      _ = _ := by ring

/-- Complementary upper bound on L/H in terms of a bound for the prime support. -/
theorem L_le_of_primes (N m : ℕ) (hm : 0 < m)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ N) : L m ≤ (N:ℤ)*H m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [L, H, S, F, P]
  | prime_pow p e hp he =>
    rw [L_pp hp]
    have h := hb p hp (dvd_pow_self p he.ne')
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (H_pos (Nat.one_lt_pow he.ne' hp.one_lt)).le
  | coprime x y hx hy hc ix iy =>
    have lx := ix (by omega) (fun p hp hd => hb p hp (dvd_mul_of_dvd_left hd y))
    have ly := iy (by omega) (fun p hp hd => hb p hp (dvd_mul_of_dvd_right hd x))
    have fy : 0 ≤ F y := by
      have h := H_pos hy
      unfold H P at h
      exact le_trans (by positivity) (sub_pos.mp h).le
    have sx : 0 ≤ S x := by unfold S; positivity
    have h1 := mul_le_mul_of_nonneg_right lx fy
    have h2 := mul_le_mul_of_nonneg_left ly sx
    have h3 := mul_le_mul_of_nonneg_right (S_le_P x)
      (mul_nonneg (Int.natCast_nonneg N) (H_pos hy).le)
    unfold L H at *
    rw [F_mul hc, S_mul hc, P_mul hc]
    linarith only [h1, h2, h3]

/-- All sufficiently far-out members of a nontrivial dyadic ray are strictly negative. -/
theorem negative_small_primes (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ k+1) :
    a (2^k*m) < (σ 1 (2^k*m) : ℤ) := by
  by_contra! hc
  have hu := L_le_of_primes (k+1) m (by omega) h
  push_cast at hu
  exact (lower_of_nonneg k hm hm1 (sub_nonneg.mpr hc)).not_ge hu

theorem large_prime_of_solution (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ k+1 < p := by
  by_contra! h
  exact (negative_small_primes k hm hm1 h).ne ha

/-! ## Every prime direction, not only p = 2 -/

/-- Coefficient of the prime-direction correction term; independent of the exponent. -/
def C (p b : ℕ) : ℤ := F b - ((p:ℤ)-1)*S b

theorem prime_ray {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : p.Coprime b) (e : ℕ) :
    D (p^e*b) = P (p^e)*D b - H (p^e)*C p b := by
  have cop := hc.pow_left e
  have h := L_pp hp e
  unfold L H at h
  rw [D_eq (mul_pos (Nat.pow_pos hp.pos) hb), D_eq hb, P_mul cop, F_mul cop, S_mul cop]
  unfold C H
  linarith only [congrArg (fun t : ℤ => t * S b) h]

theorem S_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem H_coeff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*H (p^e) = P (p^e) - S (p^e) := by
  have h := L_pp hp e
  unfold L H at *
  linarith only [h]

/-- If p^e || n and n is a solution, the entire exact prime power, not just p,
    divides the integer F(n/p^e) − (p−1)σ(n/p^e). -/
theorem prime_power_obstruction {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (e : ℕ) (ha : a (p^e*b) = (σ 1 (p^e*b) : ℤ)) :
    (p:ℤ)^e ∣ F b - ((p:ℤ)-1)*S b := by
  have hd : D (p^e*b) = 0 := sub_eq_zero.mpr ha
  rw [prime_ray hp hb hc, P_pp hp] at hd
  have h := H_coeff hp e
  rw [P_pp hp] at h
  have hg := S_geom hp e
  rw [pow_succ] at hg
  have hh : ((p:ℤ)-1)^2 * H (p^e) =
      (p:ℤ)^e * (((p:ℤ)-1)*(e+1:ℤ) - p) + 1 := by
    linarith only [hg, congrArg (fun t : ℤ => ((p:ℤ)-1)*t) h]
  change (p:ℤ)^e ∣ C p b
  refine ⟨((p:ℤ)-1)^2 * (e+1:ℤ) * D b - (((p:ℤ)-1)*(e+1:ℤ)-p)*C p b, ?_⟩
  linarith only [congrArg (fun t : ℤ => ((p:ℤ)-1)^2*t) hd,
    congrArg (fun t : ℤ => t * C p b) hh]

theorem P_pp_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < P (p^e) := by
  rw [P_pp hp]
  have := hp.pos
  positivity

theorem S_pp_lower {p : ℕ} (hp : p.Prime) (e : ℕ) : (e:ℤ)+1 ≤ S (p^e) := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp]
    have hp' : 1 ≤ (p:ℤ) := by exact_mod_cast hp.one_le
    have h1 := one_le_pow₀ hp' (n := e+1)
    push_cast
    linarith only [ih, h1]

/-- Positivity of the consecutive determinant means that H(p^e)/P(p^e)
    strictly increases with e. -/
theorem det_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^(e+1))*H (p^e) < P (p^e)*H (p^(e+1)) := by
  have hp1 : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hS := S_pp_lower hp e
  have hS' : S (p^(e+1)) = 1 + (p:ℤ)*S (p^e) := by
    rw [S_step hp]
    linarith only [S_geom hp e]
  have base : 0 < (p:ℤ)*S (p^e) - ((e:ℤ)+1) :=
    sub_pos.mpr (hS.trans_lt (lt_mul_of_one_lt_left (by omega) hp1))
  have hdet : P (p^e)*S (p^(e+1)) < P (p^(e+1))*S (p^e) := by
    rw [hS', P_pp hp, P_pp hp, pow_succ]
    push_cast
    have hpos : 0 < (p:ℤ)^e := by positivity
    linarith only [mul_pos hpos base]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hp1.le)
  linarith only [hdet, congrArg (fun t : ℤ => P (p^e)*t) (H_coeff hp (e+1)),
    congrArg (fun t : ℤ => P (p^(e+1))*t) (H_coeff hp e)]

theorem det_pos {p i j : ℕ} (hp : p.Prime) (h : i < j) :
    P (p^j)*H (p^i) < P (p^i)*H (p^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hl
    · subst j
      exact det_step hp i
    · apply lt_of_mul_lt_mul_left _ (P_pp_pos hp j).le
      linarith only [mul_lt_mul_of_pos_left (det_step hp j) (P_pp_pos hp i),
        mul_lt_mul_of_pos_left (ih hl) (P_pp_pos hp (j+1))]

/-- If two exponents solve the equation on one prime ray, then all do,
    including the base exponent zero. The two necessary vanishing conditions
    are recorded explicitly. -/
theorem two_implies_all {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    C p b = 0 ∧ a b = (σ 1 b : ℤ) ∧ ∀ e : ℕ, a (p^e*b) = (σ 1 (p^e*b) : ℤ) := by
  have di : D (p^i*b) = 0 := sub_eq_zero.mpr hi
  have dj : D (p^j*b) = 0 := sub_eq_zero.mpr hj
  rw [prime_ray hp hb hc] at di dj
  have hz : (P (p^i)*H (p^j) - P (p^j)*H (p^i))*C p b = 0 := by
    linarith only [congrArg (fun t : ℤ => t*P (p^j)) di, congrArg (fun t : ℤ => t*P (p^i)) dj]
  have hC := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr (det_pos hp hij)).ne'
  rw [hC, mul_zero, sub_zero] at di
  have hD := (mul_eq_zero.mp di).resolve_left (P_pp_pos hp i).ne'
  refine ⟨hC, sub_eq_zero.mp hD, fun e => ?_⟩
  apply sub_eq_zero.mp
  change D (p^e*b) = 0
  rw [prime_ray hp hb hc, hC, hD]
  ring

/-! ## A bound from the smallest prime of the odd part -/

theorem P_le_F {n : ℕ} (hn : 0 < n) : P n ≤ F n := by
  rw [F_decompose hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by unfold P; positivity))

theorem P_le_two_p_H_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^(e+1)) ≤ 2*(p:ℤ)*H (p^(e+1)) := by
  have h : H (p^(e+1)) = F (p^e) := by
    unfold H
    rw [F_step hp, add_sub_cancel_right]
  rw [h]
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (P_le_F (Nat.pow_pos hp.pos)) (by positivity))
  rw [P_pp hp, P_pp hp, pow_succ]
  push_cast
  have hpos : 0 ≤ (p:ℤ)^e * p * e := by positivity
  linarith only [hpos]

/-- Each prime factor separately controls the ratio. -/
theorem P_le_two_p_H {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    P n ≤ 2*(p:ℤ)*H n := by
  obtain ⟨e,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at hd
    exact (hb hd).elim
  | succ e =>
    have cop := (hp.coprime_iff_not_dvd.mpr hb).pow_left (e+1)
    have bp : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    have hbF : 0 ≤ F b := le_trans (by unfold P; positivity) (P_le_F bp)
    have h0 := mul_le_mul_of_nonneg_left (P_le_F bp) (P_pp_pos hp (e+1)).le
    have h1 := mul_le_mul_of_nonneg_right (P_le_two_p_H_pp hp e) hbF
    have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2*(p:ℤ) by positivity)
    unfold H at *
    rw [P_mul cop, F_mul cop]
    linarith only [h0,h1,h2]

/-- For any solution with m > 1, k < 2p for every p dividing m. -/
theorem exponent_bound {k m p : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hp : p.Prime) (hd : p ∣ m) :
    k < 2*p := by
  have hs : 0 < S m := by
    unfold S
    exact_mod_cast ArithmeticFunction.sigma_pos 1 m (by omega)
  have hL : L m < (2*(p:ℤ)+1)*H m := by
    have h := P_le_two_p_H hp (by omega) hd
    unfold L H at *
    linarith only [h,hs]
  have hl := (lower_of_nonneg k hm hm1 (sub_nonneg.mpr ha.ge)).trans hL
  have hc := lt_of_mul_lt_mul_right hl (H_pos hm1).le
  omega

/-- All the restrictions below are consequences, not extra premises imposed on the
    original conjecture. A non-power-of-two solution would have to pass all of them. -/
theorem counterexample_reduction {n : ℕ} (hn : 0 < n)
    (ha : a n = (σ 1 n : ℤ)) (hpow : ¬ ∃ k : ℕ, n = 2^k) :
    ∃ k m : ℕ, n = 2^k*m ∧ Odd m ∧ 1 < m ∧ ¬Squarefree m ∧
      (∀ p e : ℕ, p.Prime → m ≠ p^e) ∧
      ((k:ℤ)+1)*H m < L m ∧ L m ≤ ((k:ℤ)+2)*H m ∧
      (2:ℤ)^(k+1) ∣ L m ∧
      (2^(k+1)-1)*(m:ℤ) ≤ ((k:ℤ)+1)*2^(k+1)*((m:ℤ)-m.totient) ∧
      (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ k+1 < p) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → k < 2*p) := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hn1 : m ≠ 1 := fun h => hpow ⟨k, by rw [h, mul_one]⟩
  have hm1 : 1 < m := by rw [Nat.odd_iff] at hm; omega
  refine ⟨k,m,rfl,hm,hm1,fun hs => exclude_odd_squarefree k hm hm1 hs ha, ?_,
    lower_of_nonneg k hm hm1 (sub_nonneg.mpr ha.ge),
    upper_of_nonpos k hm hm1 (sub_nonpos.mpr ha.le),
    dyadic_obstruction k hm ha, ?_, large_prime_of_solution k hm hm1 ha,
    fun _ hp hd => exponent_bound hm hm1 ha hp hd⟩
  · rintro p e hp rfl
    exact hpow ((conjecture_two_times_prime_pow k hp e).mp ha)
  · exact le_of_not_gt (fun h => (positive_of_totient k hm hm1 h).ne ha.symm)

/- Dependency audit of every theorem proved above. -/
#print axioms first_twenty
#print axioms F_decompose
#print axioms all_divisors
#print axioms D_eq
#print axioms H_pos
#print axioms P_mul
#print axioms S_mul
#print axioms F_mul
#print axioms P_pp
#print axioms S_step
#print axioms F_step
#print axioms L_pp
#print axioms S_two
#print axioms F_two
#print axioms ray
#print axioms power_of_two
#print axioms sufficiency
#print axioms solution_iff
#print axioms dyadic_obstruction
#print axioms pp_defect
#print axioms exclude_one_odd_prime
#print axioms odd_prime_power_strict
#print axioms conjecture_two_times_prime_pow
#print axioms squarefree_parity
#print axioms exclude_odd_squarefree
#print axioms conjecture_squarefree_odd_part
#print axioms upper_of_nonpos
#print axioms lower_of_nonneg
#print axioms negative_after
#print axioms unique_exponent
#print axioms S_le_P
#print axioms L_pos
#print axioms E_prime_pow
#print axioms E_coprime_pos
#print axioms E_nonneg
#print axioms positive_of_totient
#print axioms odd_totient_strict
#print axioms odd_two_prime_strict
#print axioms L_le_of_primes
#print axioms negative_small_primes
#print axioms large_prime_of_solution
#print axioms prime_ray
#print axioms S_geom
#print axioms H_coeff
#print axioms prime_power_obstruction
#print axioms P_pp_pos
#print axioms S_pp_lower
#print axioms det_step
#print axioms det_pos
#print axioms two_implies_all
#print axioms P_le_F
#print axioms P_le_two_p_H_pp
#print axioms P_le_two_p_H
#print axioms exponent_bound
#print axioms counterexample_reduction

end OeisA245212
