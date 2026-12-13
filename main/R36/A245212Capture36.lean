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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 1800000

/-! ## Round 2: exact 2-adic information for every exponent distribution -/

/-- Exact order, expressed using a signed odd cofactor. -/
def Exact2 (x : ℤ) (i : ℕ) : Prop := ∃ u : ℤ, Odd u ∧ x = 2^i * u

def v (t : ℕ) := t.factorization 2

theorem v_zero_iff {t : ℕ} (ht : 0 < t) : v t = 0 ↔ Odd t := by
  rw [v, Nat.factorization_eq_zero_iff]
  simp only [Nat.prime_two, not_true_eq_false, false_or, ht.ne', or_false, Nat.dvd_iff_mod_eq_zero]
  rw [Nat.odd_iff]
  omega

theorem v_twice {t : ℕ} (ht : 0 < t) : v (2*t) = v t + 1 := by
  simp only [v, Nat.factorization_mul (by decide : 2 ≠ 0) ht.ne',
    Finsupp.add_apply, Nat.prime_two.factorization_self, add_comm]

theorem Exact2.ofOdd {x : ℤ} (ho : Odd x) : Exact2 x 0 :=
  ⟨x, ho, by simp⟩

theorem Exact2.nat {t : ℕ} (ht : 0 < t) : Exact2 t (v t) := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
  have hm0 : 0 < m := by rw [Nat.odd_iff] at hm; omega
  have hv := (v_zero_iff hm0).mpr hm
  unfold v at *
  rw [he, Nat.factorization_mul (by positivity) hm0.ne', Nat.prime_two.factorization_pow,
      Finsupp.add_apply, Finsupp.single_eq_same, hv, add_zero]
  refine ⟨m, ?_, by push_cast; rfl⟩
  rw [Int.odd_iff]
  rw [Nat.odd_iff] at hm
  omega

theorem Exact2.mul {x y : ℤ} {i j : ℕ} (hx : Exact2 x i) (hy : Exact2 y j) :
    Exact2 (x*y) (i+j) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨u*w, hu.mul hw, by rw [pow_add]; ring⟩

theorem Exact2.neg {x : ℤ} {i : ℕ} (hx : Exact2 x i) : Exact2 (-x) i := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨-u, by rw [Int.odd_iff] at *; omega, by ring⟩

theorem Exact2.addEven {x y : ℤ} {i : ℕ} (hx : Exact2 x i) (hy : Even y) :
    Exact2 (x + 2^i*y) i := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨u+y, hu.add_even hy, by ring⟩

theorem Exact2.addHigher {x y : ℤ} {i j : ℕ} (hx : Exact2 x i) (hy : Exact2 y j)
    (hij : i < j) : Exact2 (x+y) i := by
  obtain ⟨w,_,rfl⟩ := hy
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hij
  rw [hd, show i+1+d=i+(1+d) by omega, pow_add, mul_assoc]
  apply hx.addEven
  rw [pow_add, pow_one]
  exact ((even_two : Even (2:ℤ)).mul_right _).mul_right _

theorem Exact2.notHigher {x : ℤ} {i j : ℕ} (hx : Exact2 x i) (hy : Exact2 x j) :
    ¬i < j := by
  intro hij
  obtain ⟨u,hu,h⟩ := hx.addHigher hy.neg hij
  rw [add_neg_cancel] at h
  have h0 := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  rw [Int.odd_iff] at hu
  omega

theorem Exact2.unique {x : ℤ} {i j : ℕ} (hx : Exact2 x i) (hy : Exact2 x j) :
    i = j := le_antisymm (not_lt.mp (hy.notHigher hx)) (not_lt.mp (hx.notHigher hy))

theorem Exact2.sum_balance {x y : ℤ} {i j k : ℕ}
    (hx : Exact2 x i) (hy : Exact2 y j) (hz : Exact2 (x+y) k) :
    (i = j ∧ i < k) ∨ (i = k ∧ i < j) ∨ (j = k ∧ j < i) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr (Or.inl ⟨(hx.addHigher hy h).unique hz,h⟩)
  · left
    refine ⟨rfl, ?_⟩
    by_contra! h
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨z,hzz⟩ := hu.add_odd hw
    rw [← mul_add, hzz, ← two_mul, ← mul_assoc, ← pow_succ] at hz
    obtain ⟨a,ha,he⟩ := hz
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, show k+d+1=k+(d+1) by omega, pow_add, mul_assoc] at he
    have ha' := mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) he
    rw [← ha', pow_succ, Int.odd_iff] at ha
    rw [mul_comm _ (2:ℤ), mul_assoc] at ha
    omega
  · rw [add_comm] at hz
    exact Or.inr (Or.inr ⟨(hy.addHigher hx h).unique hz,h⟩)

theorem S_block {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    S (p^(x+y+1)) = S (p^x) + (p:ℤ)^(x+1)*S (p^y) := by
  induction y with
  | zero => simp [S_step hp, show S 1 = 1 by simp [S]]
  | succ y ih =>
    rw [show x+y.succ+1=(x+y+1)+1 by omega, S_step hp (x+y+1), ih, S_step hp y,
      show x+y+1+1=(x+1)+(y+1) by omega, pow_add]
    ring

theorem F_block {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    F (p^(x+y+1)) = F (p^x) + (p:ℤ)^(x+1)*(F (p^y) + ((x:ℤ)+1)*S (p^y)) := by
  induction y with
  | zero =>
    rw [add_zero, F_step hp, P_pp hp, pow_zero, show S 1 = 1 by simp [S],
      show F 1 = 1 by simp [F,P]]
    push_cast
    ring
  | succ y ih =>
    rw [show x+y.succ+1=(x+y+1)+1 by omega, F_step hp (x+y+1), ih, F_step hp y,
      S_step hp y, P_pp hp, P_pp hp, show x+y+1+1=(x+1)+(y+1) by omega, pow_add]
    push_cast
    ring

theorem S_double {p : ℕ} (hp : p.Prime) (t : ℕ) :
    S (p^(2*(2*t+1)+1)) = (1+(p:ℤ)^(2*t+2))*S (p^(2*t+1)) := by
  rw [show 2*(2*t+1)+1=2*t+1+(2*t+1)+1 by omega, S_block hp (2*t+1) (2*t+1)]
  ring

theorem F_double_even {p : ℕ} (hp : p.Prime) (t : ℕ) :
    F (p^(2*(2*t+1))) = (1+(p:ℤ)^(2*t+2))*F (p^(2*t)) +
      (2*((t:ℤ)+1))*(p:ℤ)^(2*t+1)*S (p^(2*t+1)) := by
  have h : S (p^(2*t+1)) = 1 + (p:ℤ)*S (p^(2*t)) := by
    rw [S_step hp]
    linarith only [S_geom hp (2*t)]
  rw [show 2*(2*t+1)=2*t+1+2*t+1 by omega, F_block hp (2*t+1) (2*t),
      F_step hp (2*t), P_pp hp, h, pow_succ (p:ℤ) (2*t+1)]
  push_cast
  ring

theorem F_double_odd {p : ℕ} (hp : p.Prime) (t : ℕ) :
    F (p^(2*(2*t+1)+1)) = (1+(p:ℤ)^(2*t+2))*F (p^(2*t+1)) +
      (2*((t:ℤ)+1))*(p:ℤ)^(2*t+2)*S (p^(2*t+1)) := by
  rw [show 2*(2*t+1)+1=2*t+1+(2*t+1)+1 by omega, F_block hp (2*t+1) (2*t+1)]
  push_cast
  ring


theorem S_even_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Odd (S (p^(2*t))) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega, S_step hp, S_step hp, add_assoc]
    exact ih.add_even (op.pow.add_odd op.pow)

theorem S_odd_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Even (S (p^(2*t+1))) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  rw [S_step hp]
  exact (S_even_power hp ho t).add_odd op.pow

theorem F_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    F (p^(2*t)) % 2 = ((t:ℤ)+1)%2 ∧ F (p^(2*t+1)) % 2 = ((t:ℤ)+1)%2 := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  have step (u : ℕ) : F (p^(u+1)) % 2 = (F (p^u) % 2 + (((u:ℤ)+2)%2)) % 2 := by
    rw [F_step hp, P_pp hp, Int.add_emod, Int.mul_emod,
      Int.odd_iff.mp (op.pow : Odd ((p:ℤ)^(u+1))), one_mul]
    push_cast
    omega
  induction t with
  | zero => rw [mul_zero, step 0]; norm_num [F, P]
  | succ t ih =>
    have h : F (p^(2*(t+1))) % 2 = ((t:ℤ)+2)%2 := by
      rw [show 2*(t+1)=2*t+1+1 by omega, step, ih.2]
      omega
    rw [step (2*(t+1)), h]
    omega

theorem S_base {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Exact2 (S (p^(4*t+1))) (v (p+1)) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  have s1 : S (p^1) = ((p+1 : ℕ):ℤ) := by
    have h := S_step hp 0
    norm_num [show S 1 = 1 by simp [S]] at h
    norm_num
    linarith only [h]
  have he := Exact2.nat (show 0 < p+1 by omega)
  induction t with
  | zero => rw [mul_zero, zero_add, s1]; exact he
  | succ t ih =>
    have h3 : S (p^3) = (1+(p:ℤ)^2)*((p+1 : ℕ):ℤ) := by
      have h := S_double hp 0
      norm_num only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd] at h
      simpa only [s1] using h
    rw [show 4*(t+1)+1=4*t+1+3+1 by omega, S_block hp (4*t+1) 3, h3]
    obtain ⟨u,hu,h⟩ := he
    rw [h, show (p:ℤ)^(4*t+1+1)*((1+(p:ℤ)^2)*(2^v (p+1)*u)) =
      2^v (p+1)*((p:ℤ)^(4*t+1+1)*(1+(p:ℤ)^2)*u) by ring]
    apply ih.addEven
    exact (((show Odd (1:ℤ) by decide).add_odd op.pow).mul_left _).mul_right _

theorem one_plus_square {p : ℕ} (ho : Odd p) (t : ℕ) :
    Exact2 (1+(p:ℤ)^(2*t+2)) 1 := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  rw [show 2*t+2=(t+1)*2 by omega, pow_mul]
  obtain ⟨u, hu⟩ := (op.pow : Odd ((p:ℤ)^(t+1)))
  exact ⟨2*(u^2+u)+1, ⟨u^2+u, rfl⟩, by rw [hu]; ring⟩

theorem Exact2.shift {x y a : ℤ} {t : ℕ} (hx : Exact2 x (v (t+1)))
    (ha : Exact2 a 1) (hy : Even y) :
    Exact2 (a*x + (2*((t:ℤ)+1))*y) (v (t+1)+1) := by
  obtain ⟨u,hu,h⟩ := Exact2.nat (show 0 < t+1 by omega)
  push_cast at h
  have hax := ha.mul hx
  rw [add_comm] at hax
  rw [h, show 2*(2^v (t+1)*u)*y = 2^(v (t+1)+1)*(u*y) by rw [pow_succ]; ring]
  exact hax.addEven (hy.mul_left _)

/-- On every odd prime power, the exact power of two in F is the one in
    floor(e/2)+1. S has order zero at even exponents and a lifting term at odd ones. -/
theorem local_orders {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Exact2 (F (p^(2*t))) (v (t+1)) ∧
    Exact2 (F (p^(2*t+1))) (v (t+1)) ∧
    Exact2 (S (p^(2*t+1))) (v (t+1) + v (p+1)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases Nat.even_or_odd t with ht|ht
    · obtain ⟨u,hu⟩ := ht
      have ho' : Odd (t+1) := by rw [Nat.odd_iff]; omega
      rw [(v_zero_iff (by omega : 0 < t+1)).mpr ho', zero_add]
      have h := F_mod_two hp ho t
      refine ⟨Exact2.ofOdd ?_, Exact2.ofOdd ?_, ?_⟩
      · rw [Int.odd_iff, h.1]; omega
      · rw [Int.odd_iff, h.2]; omega
      · rw [show 2*t+1=4*u+1 by omega]; exact S_base hp ho u
    · obtain ⟨u,hu⟩ := ht
      subst t
      obtain ⟨h0,h1,hs⟩ := ih u (by omega)
      have a := one_plus_square ho u
      have s := S_odd_power hp ho u
      rw [show 2*u+1+1=2*(u+1) by omega, v_twice (by omega), F_double_even hp,
          F_double_odd hp, S_double hp]
      refine ⟨?_,?_,?_⟩
      · rw [mul_assoc (2*((u:ℤ)+1))]
        exact h0.shift a (s.mul_left _)
      · rw [mul_assoc (2*((u:ℤ)+1))]
        exact h1.shift a (s.mul_left _)
      · rw [show v (u+1)+1+v (p+1) = 1+(v (u+1)+v (p+1)) by omega]
        exact a.mul hs

/-- A sum over exact prime powers. -/
def SupportSum (g : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportSum.mul (g : ℕ → ℕ → ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportSum g (x*y) = SupportSum g x + SupportSum g y := by
  unfold SupportSum
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem SupportSum.pp (g : ℕ → ℕ → ℕ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportSum g (p^e) = g p e := by
  simp only [SupportSum, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]

/-- Number of primes in the odd part with odd exponent. -/
def R := SupportSum (fun _ e => e%2)
/-- Common order from odd exponents. -/
def U := SupportSum (fun _ e => if e%2=1 then v (e/2+1) else 0)
/-- Order contributed by even exponents. -/
def W := SupportSum (fun _ e => if e%2=0 then v (e/2+1) else 0)
/-- Additional order in sigma from the primes at odd exponents. -/
def B := SupportSum (fun p e => if e%2=1 then v (p+1)-1 else 0)

theorem prime_orders {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) :
    Exact2 (P (p^e)) (U (p^e) + R (p^e)) ∧
    Exact2 (F (p^e)) (U (p^e) + W (p^e)) ∧
    Exact2 (S (p^e)) (U (p^e) + R (p^e) + B (p^e)) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  have hoP := Exact2.ofOdd (op.pow : Odd ((p:ℤ)^e))
  simp only [U, R, W, B, SupportSum.pp _ hp he, P_pp hp]
  let t := e/2
  obtain ⟨fe,fo,so⟩ := local_orders hp ho t
  rcases Nat.mod_two_eq_zero_or_one e with h|h
  · have het : e = 2*t := by unfold t; omega
    simp only [h, zero_ne_one, ↓reduceIte, add_zero, zero_add]
    refine ⟨?_,?_,?_⟩
    · exact hoP.mul (Exact2.ofOdd (by rw [Int.odd_iff]; omega))
    · rw [← het] at fe
      exact fe
    · rw [het]
      exact Exact2.ofOdd (S_even_power hp ho t)
  · have het : e = 2*t+1 := by unfold t; omega
    have hv : 0 < v (p+1) := by
      by_contra! h0
      have h1 := (v_zero_iff (by omega : 0 < p+1)).mp (by omega)
      rw [Nat.odd_iff] at h1 ho
      omega
    simp only [h, one_ne_zero, ↓reduceIte, add_zero]
    refine ⟨?_,?_,?_⟩
    · have hn := Exact2.nat (by omega : 0 < e+1)
      push_cast at hn
      have hv' : v (e+1) = v (t+1)+1 := by
        rw [show e+1=2*(t+1) by omega, v_twice (by omega)]
      rw [hv'] at hn
      simpa only [zero_add] using hoP.mul hn
    · rw [← het] at fo
      exact fo
    · rw [← het] at so
      rw [show v (e/2+1)+1+(v (p+1)-1)=v (e/2+1)+v (p+1) by omega]
      exact so

theorem odd_orders {m : ℕ} (hm : Odd m) :
    Exact2 (P m) (U m + R m) ∧
    Exact2 (F m) (U m + W m) ∧
    Exact2 (S m) (U m + R m + B m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm; omega
  | one =>
    have h1 : Exact2 1 0 := Exact2.ofOdd (by decide)
    simpa [U,R,W,B,SupportSum,F,P,S] using And.intro h1 (And.intro h1 h1)
  | prime_pow p e hp he =>
    have ho : Odd p := by
      by_contra! h
      have h2 := (Nat.not_odd_iff_even.mp h).pow_of_ne_zero he.ne'
      exact Nat.not_even_iff_odd.mpr hm h2
    exact prime_orders hp ho he
  | coprime a b ha hb hc ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp hm
    obtain ⟨pa,fa,sa⟩ := ia oa
    obtain ⟨pb,fb,sb⟩ := ib ob
    have h0 : 0 < a := by omega
    have h1 : 0 < b := by omega
    rw [P_mul hc, F_mul hc, S_mul hc]
    unfold U R W B at *
    simp only [SupportSum.mul _ h0 h1 hc]
    constructor
    · convert pa.mul pb using 1; omega
    constructor
    · convert fa.mul fb using 1; omega
    · convert sa.mul sb using 1; omega

/-- The residual order of 2P after the odd part's divisor count is removed. -/
def T (k : ℕ) := k+1+v (k+1)

theorem two_orders (k : ℕ) :
    Exact2 (2*P (2^k)) (T k) ∧ Exact2 (F (2^k)) 0 ∧ Exact2 (S (2^k)) 0 := by
  rw [F_two, S_two, P_pp prime_two]
  norm_num only [Nat.cast_ofNat]
  constructor
  · have hp : Exact2 ((2:ℤ)^(k+1)) (k+1) := ⟨1,by decide,by ring⟩
    have h := hp.mul (Exact2.nat (by omega : 0 < k+1))
    rw [pow_succ] at h
    push_cast at h
    unfold T
    rw [show 2*((2:ℤ)^k*(k+1:ℤ))=2^k*2*(k+1:ℤ) by ring]
    exact h
  rw [pow_succ]
  constructor
  · apply Exact2.ofOdd
    exact ⟨((k:ℤ)+1)*2^k-2^k,by ring⟩
  · apply Exact2.ofOdd
    exact ⟨2^k-1,by ring⟩

/-- Exact trichotomy, not merely a congruence modulo two. The order shared
    by the two lowest terms is strictly below the order of the third. -/
theorem order_trichotomy (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    (W m = R m + B m ∧ B m < T k) ∨
    (W m = R m + T k ∧ T k < B m) ∨
    (B m = T k ∧ R m + T k < W m) := by
  obtain ⟨pm,fm,sm⟩ := odd_orders hm
  obtain ⟨pk,fk,sk⟩ := two_orders k
  have hc := (Nat.coprime_two_left.mpr hm).pow_left k
  have mp : 0 < m := by rw [Nat.odd_iff] at hm; omega
  have hd : D (2^k*m) = 0 := sub_eq_zero.mpr ha
  rw [D_eq (by positivity), P_mul hc, F_mul hc, S_mul hc] at hd
  have eq : F (2^k)*F m + S (2^k)*S m = 2*P (2^k)*P m := by linarith only [hd]
  have h := pk.mul pm
  rw [← eq] at h
  have ht := Exact2.sum_balance (fk.mul fm) (sk.mul sm) h
  omega

theorem order_constraints (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    R m ≤ W m ∧ (W m = R m ↔ B m = 0) ∧
    (B m < T k → W m = R m+B m) ∧
    (T k < B m → W m = R m+T k) ∧
    (B m = T k → R m+T k < W m) := by
  have ht := order_trichotomy k hm ha
  have hpos : 0 < T k := by unfold T; omega
  omega

theorem no_two_mod_four_iff (m : ℕ) :
    W m = 0 ↔ ∀ p ∈ m.primeFactors, m.factorization p % 4 ≠ 2 := by
  rw [W, SupportSum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  by_cases h : m.factorization p % 2 = 0
  · rw [if_pos h, v_zero_iff (by omega), Nat.odd_iff]
    omega
  · rw [if_neg h]
    omega

theorem no_odd_iff (m : ℕ) :
    R m = 0 ↔ ∀ p ∈ m.primeFactors, m.factorization p % 2 = 0 := by
  rw [R, SupportSum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem B_zero_iff {m : ℕ} (hm : Odd m) :
    B m = 0 ↔ ∀ p ∈ m.primeFactors, m.factorization p % 2 = 1 → p%4 = 1 := by
  rw [B, SupportSum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  by_cases h : m.factorization p % 2 = 1
  · rw [if_pos h]; simp only [h, true_implies]
    have op : Odd p := by
      obtain ⟨b,hb⟩ := (Nat.mem_primeFactors.mp hp).2.1
      rw [hb] at hm
      exact (Nat.odd_mul.mp hm).1
    obtain ⟨u,hu⟩ := op
    rw [show p+1=2*(u+1) by omega, v_twice (by omega), Nat.add_sub_cancel,
      v_zero_iff (by omega), Nat.odd_iff]
    omega
  · rw [if_neg h]; simp [h]

theorem power_of_exponents {m d : ℕ} (hm : 0 < m)
    (hd : ∀ p ∈ m.primeFactors, d ∣ m.factorization p) : ∃ u : ℕ, m = u^d := by
  refine ⟨∏ p ∈ m.primeFactors, p^(m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p^(m.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hm.ne'
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (hd p hp)]

/-- No solution has an odd part which is a square but not a fourth power.
    Otherwise some exact exponent of the odd part is 2 modulo 4. -/
theorem fourth_or_two_mod_four (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    (∃ u : ℕ, m = u^4) ∨
    ((∃ p ∈ m.primeFactors, m.factorization p % 4 = 2) ∧
      (∃ q ∈ m.primeFactors, m.factorization q % 2 = 1)) := by
  have hw := (order_constraints k hm ha).1
  have hw0 : R m = 0 → W m = 0 := by
    intro hr
    have hb := (B_zero_iff hm).mpr (by
      intro p hp h
      have := (no_odd_iff m).mp hr p hp
      omega)
    exact ((order_constraints k hm ha).2.1.mpr hb).trans hr
  by_cases h : W m = 0
  · left
    have hr := (no_odd_iff m).mp (by omega)
    apply power_of_exponents (by rw [Nat.odd_iff] at hm; omega)
    intro p hp
    have ho := hr p hp
    have ht := (no_two_mod_four_iff m).mp h p hp
    omega
  · right
    have hr : ¬ R m = 0 := fun hz => h (hw0 hz)
    rw [no_two_mod_four_iff] at h
    rw [no_odd_iff] at hr
    push Not at h hr
    obtain ⟨q,hq,hq'⟩ := hr
    exact ⟨h,q,hq,by omega⟩

theorem square_must_be_fourth (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hs : ∃ t : ℕ, m=t^2) :
    ∃ u : ℕ, m = u^4 := by
  rcases fourth_or_two_mod_four k hm ha with h|⟨_,q,_,hq⟩
  · exact h
  · obtain ⟨t,rfl⟩ := hs
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hq
    omega

/-- Every odd exponent prime is 1 modulo 4 exactly when the W >= R
    inequality is tight. -/
theorem tight_balance_iff (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    W m = R m ↔ ∀ p ∈ m.primeFactors, m.factorization p % 2 = 1 → p%4 = 1 :=
  (order_constraints k hm ha).2.1.trans (B_zero_iff hm)


/-- A single nonzero contribution to W has to pay for every odd exponent:
    the necessary exponent grows at least exponentially in R. -/
theorem single_supply (k : ℕ) {m p : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hp : p ∈ m.primeFactors) (he : m.factorization p % 4 = 2)
    (hrest : ∀ q ∈ m.primeFactors, q ≠ p → m.factorization q % 4 ≠ 2) :
    2^(R m) ∣ m.factorization p/2+1 ∧
    2*2^(R m) ≤ m.factorization p+2 ∧
    (m.factorization p = 2 → R m = 1 ∧
      ∀ q ∈ m.primeFactors, m.factorization q % 2 = 1 → q%4 = 1) := by
  have hw : W m = v (m.factorization p/2+1) := by
    unfold W SupportSum
    rw [Finset.sum_eq_single p]
    · dsimp only; rw [if_pos (show m.factorization p%2 = 0 by omega)]
    · intro q hq hne
      dsimp only
      have ht := hrest q hq hne
      by_cases h : m.factorization q%2 = 0
      · rw [if_pos h, v_zero_iff (by omega), Nat.odd_iff]; omega
      · rw [if_neg h]
    · exact fun h => (h hp).elim
  have hr := (order_constraints k hm ha).1
  have hd : 2^(R m) ∣ m.factorization p/2+1 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    rwa [hw] at hr
  refine ⟨hd, ?_, ?_⟩
  · have := Nat.le_of_dvd (by omega) hd
    omega
  · intro h2
    rw [h2, show 2/2+1 = 2 by decide, v, Nat.prime_two.factorization_self] at hw
    have hr0 : R m ≠ 0 := by
      intro hz
      have hb := (B_zero_iff hm).mpr (by
        intro q hq h
        have := (no_odd_iff m).mp hz q hq
        omega)
      have := (order_constraints k hm ha).2.1.mpr hb
      omega
    exact ⟨by omega, (tight_balance_iff k hm ha).mp (by omega)⟩


/-! ## A second obstruction, uniform along all fourth-power rays -/

/-- Prime factors counted with multiplicities. -/
def Omega := SupportSum (fun _ e => e)

/-- x divided by 2^(r+1) is integral and has the parity of t. -/
def Scaled (r : ℕ) (x : ℤ) (t : ℕ) : Prop :=
  ∃ z : ℤ, x = 2^(r+1)*((t:ℤ)+2*z)

theorem Scaled.add {r t u : ℕ} {x y : ℤ} (hx : Scaled r x t) (hy : Scaled r y u) :
    Scaled r (x+y) (t+u) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by push_cast; ring⟩

theorem Scaled.mulOdd {r t : ℕ} {x y : ℤ} (hx : Scaled r x t) (hy : Odd y) :
    Scaled r (x*y) t := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*(2*b+1)+t*b,by ring⟩

theorem Scaled.ofExact {r t : ℕ} {x : ℤ} (ht : 0 < t)
    (hx : Exact2 x (v (t*2^(r+1)))) : Scaled r x t := by
  have hv : v (t*2^(r+1)) = v t + (r+1) := by
    simp only [v, Nat.factorization_mul ht.ne' (by positivity : (2:ℕ)^(r+1) ≠ 0),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  rw [hv] at hx
  obtain ⟨a,⟨u,hu⟩,ha⟩ := hx
  obtain ⟨b,⟨w,hw⟩,hb⟩ := Exact2.nat ht
  refine ⟨2^v t*(u-w), ?_⟩
  rw [ha, pow_add, hu, hb, hw]
  ring

theorem H_fourth_pp {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) (r : ℕ) :
    Scaled r (H (p^(e*2^(r+2)))) e := by
  apply Scaled.ofExact he
  have ht : 0 < e*2^(r+1) := by positivity
  obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [show e*2^(r+2)=2*t+1+1 by rw [pow_succ, ← mul_assoc, ht']; omega,
      H, F_step hp, add_sub_cancel_right, ht']
  exact (local_orders hp ho t).2.1

theorem fourth_lemma {u : ℕ} (ho : Odd u) (r : ℕ) :
    let m := u^(2^(r+2))
    Odd (F m) ∧ Odd (S m) ∧ Odd (P m) ∧
    Scaled r (H m) (Omega u) ∧ Scaled r (L m) (Omega u) := by
  induction u using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at ho; omega
  | one =>
    have hz : Scaled r 0 0 := ⟨0,by simp⟩
    simp [Omega, SupportSum, H, L, S, F, P, hz]
  | prime_pow p e hp he =>
    dsimp only
    have op : Odd p := by
      by_contra! h
      exact Nat.not_even_iff_odd.mpr ho ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero he.ne')
    have op' : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at op; omega
    have hh := H_fourth_pp hp op he r
    have h4 : e*2^(r+2)=2*(2*(e*2^r)) := by rw [pow_add]; ring
    have of' : Odd (F (p^(e*2^(r+2)))) := by
      rw [h4, Int.odd_iff, (F_mod_two hp op _).1]
      push_cast
      omega
    have os' : Odd (S (p^(e*2^(r+2)))) := by rw [h4]; exact S_even_power hp op _
    have op'' : Odd (P (p^(e*2^(r+2)))) := by
      rw [P_pp hp, h4]
      apply op'.pow.mul
      rw [Int.odd_iff]; push_cast; omega
    rw [← pow_mul, Omega, SupportSum.pp _ hp he, L_pp hp, mul_comm (p:ℤ)]
    exact ⟨of',os',op'',hh,hh.mulOdd op'⟩
  | coprime a b ha hb hc ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
    obtain ⟨fa,sa,pa,ha',la⟩ := ia oa
    obtain ⟨fb,sb,pb,hb',lb⟩ := ib ob
    have h := hc.pow (2^(r+2)) (2^(r+2))
    let x := a^(2^(r+2))
    let y := b^(2^(r+2))
    have hh : H (x*y) = H x * F y + H y * P x := by
      unfold H
      rw [P_mul h,F_mul h]
      ring
    have hl : L (x*y) = L x * F y + L y * S x := by
      unfold L
      rw [S_mul h,F_mul h]
      ring
    dsimp only
    rw [mul_pow, F_mul h,S_mul h,P_mul h,hh,hl, Omega,
      SupportSum.mul _ (by omega) (by omega) hc]
    exact ⟨fa.mul fb,sa.mul sb,pa.mul pb,
      (ha'.mulOdd fb).add (hb'.mulOdd pa), (la.mulOdd fb).add (lb.mulOdd sa)⟩

/-- If m = u^(2^(r+2)) is the odd part of a solution, then Omega(u) is even,
    for every r. In particular, taking the largest such r forces an even
    number of primes attaining the smallest 2-order among the exponents. -/
theorem fourth_ray_even (k r : ℕ) {u : ℕ} (ho : Odd u)
    (ha : a (2^k*u^(2^(r+2))) = (σ 1 (2^k*u^(2^(r+2))) : ℤ)) :
    Even (Omega u) := by
  have hd : D (2^k*u^(2^(r+2))) = 0 := sub_eq_zero.mpr ha
  rw [ray k ho.pow] at hd
  obtain ⟨_,_,_,⟨x,hx⟩,⟨y,hy⟩⟩ := fourth_lemma ho r
  rw [hx,hy] at hd
  have hp : (2:ℤ)^(r+1) ≠ 0 := by positivity
  have he : (2^(k+1)-1)*((Omega u:ℤ)+2*y) - ((k:ℤ)+1)*2^(k+1)*((Omega u:ℤ)+2*x) = 0 := by
    apply (mul_eq_zero.mp (show (2:ℤ)^(r+1) *
      ((2^(k+1)-1)*((Omega u:ℤ)+2*y) - ((k:ℤ)+1)*2^(k+1)*((Omega u:ℤ)+2*x)) = 0 by
        linarith only [hd])).resolve_left hp
  have he' : (Omega u:ℤ) =
      2*(2^k*((Omega u:ℤ)+2*y)-y-((k:ℤ)+1)*2^k*((Omega u:ℤ)+2*x)) := by
    rw [pow_succ] at he
    linarith only [he]
  rw [Nat.even_iff]
  omega

theorem square_solution_shape (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hs : ∃ t : ℕ, m=t^2) :
    ∃ u : ℕ, m = u^4 ∧ Even (Omega u) := by
  obtain ⟨u,rfl⟩ := square_must_be_fourth k hm ha hs
  have ho : Odd u := by
    by_contra! h
    exact Nat.not_even_iff_odd.mpr hm ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by decide))
  exact ⟨u,rfl,fourth_ray_even k 0 ho ha⟩

/-! ## The joint prime-power sieve can be run by a single remainder -/

theorem prime_test_iff {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (e : ℕ) :
    (p:ℤ)^e ∣ D (p^e*b) ↔ (p:ℤ)^e ∣ C p b := by
  rw [prime_ray hp hb hc, P_pp hp]
  have h := H_coeff hp e
  rw [P_pp hp] at h
  have hg := S_geom hp e
  rw [pow_succ] at hg
  have hh : ((p:ℤ)-1)^2 * H (p^e) =
      (p:ℤ)^e * (((p:ℤ)-1)*(e+1:ℤ) - p) + 1 := by
    linarith only [hg, congrArg (fun t : ℤ => ((p:ℤ)-1)*t) h]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨((p:ℤ)-1)^2 * ((e+1:ℤ)*D b-z) - (((p:ℤ)-1)*(e+1:ℤ)-p)*C p b, ?_⟩
    linarith only [congrArg (fun t : ℤ => ((p:ℤ)-1)^2*t) hz,
      congrArg (fun t : ℤ => t * C p b) hh]
  · rintro ⟨z,hz⟩
    exact ⟨((e:ℤ)+1)*D b-H (p^e)*z, by rw [hz]; ring⟩

/-- This equivalence holds even away from solutions. The last line of the
    computation checks the left side, after applying the preceding filters. -/
theorem joint_prime_sieve {n : ℕ} (hn : 0 < n) :
    (n:ℤ) ∣ D n ↔
      ∀ p e b : ℕ, p.Prime → p.Coprime b → n = p^e*b → (p:ℤ)^e ∣ C p b := by
  constructor
  · intro hd p e b hp hc he
    subst n
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    apply (prime_test_iff hp hb hc e).mp
    exact dvd_trans (by rw [Nat.cast_mul,Nat.cast_pow]; exact dvd_mul_right _ _) hd
  · intro hall
    rw [← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_natCast]
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    obtain ⟨e,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hc := hp.coprime_iff_not_dvd.mpr hb
    have hb' : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
    have h := (prime_test_iff hp hb' hc e).mpr (hall p e b hp hc he)
    rw [he] at hd ⊢
    apply dvd_trans ((hc.pow_left k).dvd_of_dvd_mul_right hd)
    rw [← Int.natAbs_dvd_natAbs] at h
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using h


/-! ## Kernel-checked evaluations at the extremal points of the separate scan -/

def Fingerprint (n : ℕ) (x y z : ℤ) := P n = x ∧ F n = y ∧ S n = z

theorem Fingerprint.mul {m n : ℕ} {x y z a b c : ℤ} (hm : Fingerprint m x y z)
    (hn : Fingerprint n a b c) (hc : m.Coprime n) :
    Fingerprint (m*n) (x*a) (y*b) (z*c) := by
  unfold Fingerprint
  rw [P_mul hc, F_mul hc, S_mul hc, hm.1, hm.2.1, hm.2.2, hn.1, hn.2.1, hn.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem Fingerprint.prime {p : ℕ} (hp : p.Prime) :
    Fingerprint p (2*p) (1+2*p) (1+p) := by
  have hP := P_pp hp 1
  have hF := F_step hp 0
  have hS := S_step hp 0
  norm_num [show F 1=1 by simp [F,P],show S 1=1 by simp [S]] at hP hF hS
  exact ⟨by linarith only [hP], by linarith only [hF,hP],hS⟩

theorem Fingerprint.next {p e : ℕ} {x y z : ℤ} (hp : p.Prime) (h : Fingerprint (p^e) x y z) :
    Fingerprint (p^(e+1)) ((p:ℤ)^(e+1)*(e+2:ℤ))
      (y + (p:ℤ)^(e+1)*(e+2:ℤ)) (z + (p:ℤ)^(e+1)) := by
  unfold Fingerprint
  rw [F_step hp, S_step hp, P_pp hp, h.2.1, h.2.2]
  push_cast
  rw [add_assoc]
  norm_num

theorem Fingerprint.defect {n : ℕ} {x y z : ℤ} (h : Fingerprint n x y z) (hn : 0 < n) :
    D n = 2*x-y-z := by rw [D_eq hn,h.1,h.2.1,h.2.2]

set_option maxRecDepth 65536 in
/-- Point values, not a formal verification of the search interval or of minimality. -/
theorem search_points :
    D 3 = 1 ∧ D 6 = 1 ∧ D 5464728 = 6 ∧ D 315 = 1326 ∧ D 1350 = 20 ∧ D 468 = -32 := by
  have h2 : Fingerprint (2^1) 4 5 3 := Fingerprint.prime Nat.prime_two
  have h3 : Fingerprint (3^1) 6 7 4 := Fingerprint.prime Nat.prime_three
  have h5 : Fingerprint (5^1) 10 11 6 := Fingerprint.prime (by decide : Nat.Prime 5)
  have h4 := Fingerprint.next Nat.prime_two h2
  have h8 := Fingerprint.next Nat.prime_two h4
  have h9 := Fingerprint.next Nat.prime_three h3
  have h27 := Fingerprint.next Nat.prime_three h9
  have h25 := Fingerprint.next (by decide : Nat.Prime 5) h5
  have h7 := Fingerprint.prime (by decide : Nat.Prime 7)
  have h13 := Fingerprint.prime (by decide : Nat.Prime 13)
  have h71 := Fingerprint.prime (by decide : Nat.Prime 71)
  have h1069 := Fingerprint.prime (by decide : Nat.Prime 1069)
  have h6 := h2.mul h3 (by decide)
  have hx := ((h8.mul h9 (by decide)).mul h71 (by decide)).mul h1069 (by decide)
  have hy := (h9.mul h5 (by decide)).mul h7 (by decide)
  have hz := (h2.mul h27 (by decide)).mul h25 (by decide)
  have hw := (h4.mul h9 (by decide)).mul h13 (by decide)
  exact ⟨h3.defect (by decide),h6.defect (by decide),hx.defect (by decide),
    hy.defect (by decide),hz.defect (by decide),hw.defect (by decide)⟩

/- Dependency audit for Round 2. -/
#print axioms v_zero_iff
#print axioms v_twice
#print axioms Exact2.ofOdd
#print axioms Exact2.nat
#print axioms Exact2.mul
#print axioms Exact2.neg
#print axioms Exact2.addEven
#print axioms Exact2.addHigher
#print axioms Exact2.notHigher
#print axioms Exact2.unique
#print axioms Exact2.sum_balance
#print axioms S_block
#print axioms F_block
#print axioms S_double
#print axioms F_double_even
#print axioms F_double_odd
#print axioms S_even_power
#print axioms S_odd_power
#print axioms F_mod_two
#print axioms S_base
#print axioms one_plus_square
#print axioms Exact2.shift
#print axioms local_orders
#print axioms SupportSum.mul
#print axioms SupportSum.pp
#print axioms prime_orders
#print axioms odd_orders
#print axioms two_orders
#print axioms order_trichotomy
#print axioms order_constraints
#print axioms no_two_mod_four_iff
#print axioms no_odd_iff
#print axioms B_zero_iff
#print axioms power_of_exponents
#print axioms fourth_or_two_mod_four
#print axioms square_must_be_fourth
#print axioms tight_balance_iff
#print axioms single_supply
#print axioms Scaled.add
#print axioms Scaled.mulOdd
#print axioms Scaled.ofExact
#print axioms H_fourth_pp
#print axioms fourth_lemma
#print axioms fourth_ray_even
#print axioms square_solution_shape
#print axioms prime_test_iff
#print axioms joint_prime_sieve
#print axioms Fingerprint.mul
#print axioms Fingerprint.prime
#print axioms Fingerprint.next
#print axioms Fingerprint.defect
#print axioms search_points

end OeisA245212

/-! ## Round 36. Uniform block capture and finite sieve dichotomy
This is not a proof of the unrestricted conjecture.
Original target quoted for comparison only:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000


/-! ### Base -/
section
set_option maxHeartbeats 3200000

theorem posPS36 {x:ℕ} (h:0<x):0<S x∧0<P x:=by
  have hs:0<S x:=by
    simp only [S,ArithmeticFunction.sigma_one_apply,Nat.cast_pos]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr h.ne',by decide⟩
  exact ⟨hs,hs.trans_le (S_le_P _)⟩

theorem posF36 {x:ℕ} (h:0<x):0<F x:=(posPS36 h).2.trans_le (P_le_F h)

theorem support_pos36 {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h
theorem fp5_average {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) + ((e:ℤ)+1)*S (p^e) ≤ 2*F (p^e) := by
  induction e with
  | zero => norm_num [S,F,P]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp]
    push_cast
    linarith only [ih,S_le_P (p^e)]

theorem abundancy_square5 {n : ℕ} (hn : 0<n) : S n * (P n)^2 ≤ (n:ℤ)*(F n)^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [S,F,P]
  | prime_pow p e hp he =>
    have hi := mul_le_mul_of_nonneg_right (fp5_average hp e) (P_pp_pos hp e).le
    have hs : ((e:ℤ)+1)*S (p^e)*P (p^e) ≤ (F (p^e))^2 := by
      linarith only [hi,sq_nonneg (F (p^e)-P (p^e))]
    have hx : (0:ℤ)<p := by exact_mod_cast hp.pos
    have hz := mul_le_mul_of_nonneg_left hs (show 0≤(p:ℤ)^e by positivity)
    rw [P_pp hp] at hz ⊢
    push_cast
    linarith only [hz]
  | coprime x y hx hy hc ix iy =>
    have s := (posPS36 (show 0<y by omega)).1
    have hi := mul_le_mul (ix (by omega)) (iy (by omega))
      (show 0 ≤ S y * P y^2 by positivity) (show 0 ≤ (x:ℤ)*F x^2 by positivity)
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi]

theorem tau_floor6 {n : ℕ} (hn : 0<n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by omega)
    (fun p hp => by have := support_pos36 hp;omega)


variable {x y:ℕ}

theorem solution36 (hx:0<x) (hy:0<y) (hxy:x.Coprime y) (ha:a (x*y)=S (x*y)) :
    F x*F y+S x*S y=2*P x*P y:=by
  have hd:=D_eq (Nat.mul_pos hx hy)
  have hd0:D (x*y)=0:=sub_eq_zero.mpr ha
  rw [hd0,F_mul hxy,S_mul hxy,P_mul hxy] at hd
  linarith only [hd]

theorem solution_abundancy5 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    S n < 4*(n:ℤ) := by
  have hd : D n = 0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at hd
  have hs := (posPS36 hn).1
  have hf := posF36 hn
  have hp := (posPS36 hn).2
  have hh : (F n)^2 < 4*(P n)^2 := by
    nlinarith only [hd,hs,hf,hp]
  have hi := (abundancy_square5 hn).trans_lt
    (mul_lt_mul_of_pos_left hh (show 0<(n:ℤ) by exact_mod_cast hn))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (P n))
  linarith only [hi]



abbrev T36 (x:ℕ):ℤ := x.divisors.card
def K36 (x:ℕ):ℤ := T36 x * S x - F x

theorem T36_mul {x y:ℕ} (hc:x.Coprime y):T36 (x*y)=T36 x*T36 y:=by
  simp only [T36,hc.card_divisors_mul,Nat.cast_mul]

theorem T36_pp {p:ℕ} (hp:p.Prime) (i:ℕ):T36 (p^i)=(i:ℤ)+1:=by
  simp only [T36,←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  push_cast; rfl

theorem T36_floor {x:ℕ} (hx:0<x):(2:ℤ)^x.primeFactors.card≤T36 x:=by
  exact_mod_cast tau_floor6 hx

theorem T36_pos {x:ℕ} (hx:0<x):0<T36 x:=
  lt_of_lt_of_le (by positivity) (T36_floor hx)

theorem S36low {x:ℕ} (hx:0<x) : (x:ℤ)≤S x:=by
  unfold S
  rw [ArithmeticFunction.sigma_one_apply]
  exact_mod_cast Finset.single_le_sum (f:=fun i:ℕ=>i) (fun _ _=>Nat.zero_le _) (Nat.mem_divisors_self x hx.ne')

theorem S36strict {x:ℕ} (hx:1<x) : (x:ℤ)<S x:=by
  have hx0:0<x:=by omega
  unfold S
  rw [ArithmeticFunction.sigma_one_apply]
  have hh:(x+1:ℕ)≤∑ a∈x.divisors,a:=by
    rw [←Nat.cons_self_properDivisors hx0.ne',Finset.sum_cons]
    exact Nat.add_le_add_left (Finset.single_le_sum (f:=fun i:ℕ=>i) (fun _ _=>Nat.zero_le _)
      (Nat.mem_properDivisors.mpr ⟨one_dvd _,hx⟩)) _
  exact_mod_cast (show x<∑ a∈x.divisors,a by omega)


end
#print axioms posPS36
#print axioms posF36
#print axioms support_pos36
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms tau_floor6
#print axioms solution36
#print axioms solution_abundancy5
#print axioms T36_mul
#print axioms T36_pp
#print axioms T36_floor
#print axioms T36_pos
#print axioms S36low
#print axioms S36strict

/-! ### Core -/
section
set_option maxHeartbeats 3200000

variable {x y p i:ℕ}

theorem K36_mul (hc:x.Coprime y):
    K36 (x*y)=K36 x*T36 y*S y+F x*K36 y:=by
  unfold K36;rw [T36_mul hc,S_mul hc,F_mul hc];ring

theorem K36_step (hp:p.Prime) (e:ℕ):K36 (p^(e+1))=K36 (p^e)+S (p^e):=by
  unfold K36;rw [S_step hp,F_step hp,T36_pp hp,T36_pp hp,P_pp hp]
  push_cast
  ring

theorem K36_pp (hp:p.Prime) (e:ℕ):((p:ℤ)-1)*K36 (p^e)=S (p^e)-T36 (p^e):=by
  have h:=H_coeff hp e
  have h1:=S_geom hp e
  rw [pow_succ] at h1
  unfold H at h
  rw [P_pp hp] at h
  unfold K36
  rw [T36_pp hp]
  linarith only [h,congrArg (fun t:ℤ=>((e:ℤ)+1)*t) h1]

theorem K36_pp_floor (hp:p.Prime) (e:ℕ):S (p^e)-(p:ℤ)^e≤K36 (p^e):=by
  induction e with
  | zero=>norm_num [K36,S,T36,F,P]
  | succ e ih=>
    rw [K36_step hp,S_step hp]
    have h:=S36low (Nat.pow_pos (n:=e) hp.pos)
    push_cast at h
    linarith only [ih,h]

theorem K36_global (hx:0<x):
    (2:ℤ)^x.primeFactors.card*(S x-x)≤2*K36 x:=by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero=>omega
  | one=>norm_num [K36,S,T36,F,P]
  | prime_pow p e hp he=>
    rw [Nat.primeFactors_prime_pow he.ne' hp,card_singleton,pow_one,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (K36_pp_floor hp e) (by decide)
  | coprime x y hx hy hc ix iy=>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    have sx:=sub_nonneg.mpr (S36low hx')
    have sy:=sub_nonneg.mpr (S36low hy')
    have kx:0≤K36 x:=by
      have h0:=mul_nonneg (show (0:ℤ)≤2^x.primeFactors.card by positivity) sx
      have h1:=ix hx';omega
    have ky:0≤K36 y:=by
      have h0:=mul_nonneg (show (0:ℤ)≤2^y.primeFactors.card by positivity) sy
      have h1:=iy hy';omega
    have h1:=mul_le_mul (ix hx') (T36_floor hy') (by positivity) (by positivity)
    have h2:=mul_le_mul_of_nonneg_right h1 (posPS36 hy').1.le
    have h3:=mul_le_mul (iy hy') (T36_floor hx') (by positivity) (by positivity)
    have h4:=mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg x)
    have h5:=mul_le_mul_of_nonneg_right (P_le_F hx') ky
    change (x:ℤ)*T36 x*K36 y≤_ at h5
    rw [Nat.primeFactors_mul hx'.ne' hy'.ne',card_union_of_disjoint hc.disjoint_primeFactors,
      pow_add,S_mul hc,Nat.cast_mul,K36_mul hc]
    linarith only [h2,h4,h5]

theorem K36_nonneg (hx:0<x) :0≤K36 x:=by
  have h1:=K36_global hx
  have h2:=mul_nonneg (show (0:ℤ)≤2^x.primeFactors.card by positivity) (sub_nonneg.mpr (S36low hx))
  omega

theorem K36_pp_upper (hp:p.Prime) (e:ℕ):(p:ℤ)*K36 (p^e)<2*S (p^e):=by
  have h:=K36_pp hp e
  have h0:=K36_nonneg (Nat.pow_pos (n:=e) hp.pos)
  have h1:=(T36_pos (Nat.pow_pos (n:=e) hp.pos))
  have h2:(2:ℤ)≤p:=by exact_mod_cast hp.two_le
  linarith only [h,h1,mul_le_mul_of_nonneg_right h2 h0]

end
#print axioms K36_mul
#print axioms K36_step
#print axioms K36_pp
#print axioms K36_pp_floor
#print axioms K36_global
#print axioms K36_nonneg
#print axioms K36_pp_upper

/-! ### Gap -/
section
set_option maxHeartbeats 3200000

structure Source36 (x z Y s:ℕ):Prop where
  hx:0<x
  hz:1<z
  hY:0<Y
  hs:0<s
  cp:x.Coprime z
  hit:a (x*z)=S (x*z)
  ratio:(s:ℤ)*S (x*z)=Y*(x*z:ℤ)

variable {x z Y s:ℕ}

def gap36 (x Y s:ℕ):ℤ:= (Y:ℤ)*F x-2*s*T36 x*S x

theorem Source36.line (u:Source36 x z Y s):
    (Y:ℤ)*F x*K36 z=gap36 x Y s*T36 z*S z+(Y:ℤ)*S x*S z:=by
  have hz':0<z:=by have:=u.hz;omega
  have hd:=solution36 u.hx hz' u.cp u.hit
  have hr:=u.ratio
  rw [S_mul u.cp] at hr
  change F x*F z+S x*S z=2*((x:ℤ)*T36 x)*((z:ℤ)*T36 z) at hd
  unfold gap36 K36
  linarith only [congrArg (fun t:ℤ=>(Y:ℤ)*t) hd,
    congrArg (fun t:ℤ=>T36 x*T36 z*t) hr]

theorem Source36.arith (u:Source36 x z Y s):
    S z≤(Y:ℤ)*x*(S z-z):=by
  have hh:=u.ratio
  rw [S_mul u.cp] at hh
  have ht:=S36strict u.hz
  have hx:(0:ℤ)<x:=by exact_mod_cast u.hx
  have hy:(0:ℤ)<Y:=by exact_mod_cast u.hY
  have hpos:0<S z:=by have:=u.hz;omega
  have hn:(s:ℤ)*S x<(Y:ℤ)*x:=by
    apply lt_of_mul_lt_mul_right _ hpos.le
    linarith only [hh,mul_lt_mul_of_pos_left ht (mul_pos hy hx)]
  have hl:(1:ℤ)≤(Y:ℤ)*x-(s:ℤ)*S x:=by omega
  linarith only [hh,mul_le_mul_of_nonneg_right hl hpos.le]

theorem Source36.away (u:Source36 x z Y s) (hw:2*Y*x<2^z.primeFactors.card):
    S z<K36 z:=by
  have h:(2:ℤ)*Y*x<2^z.primeFactors.card:=by exact_mod_cast hw
  have hz:0<z:=by have:=u.hz;omega
  linarith only [u.arith,mul_lt_mul_of_pos_right h (sub_pos.mpr (S36strict u.hz)),K36_global hz]

theorem Source36.positive (u:Source36 x z Y s) (hw:2*Y*x<2^z.primeFactors.card):
    1≤gap36 x Y s:=by
  have hz:0<z:=by have:=u.hz;omega
  have hy:(0:ℤ)<Y:=by exact_mod_cast u.hY
  have hs:0<S z:=(posPS36 hz).1
  have hf:=posF36 u.hx
  have ht:=T36_pos hz
  have hh:=mul_lt_mul_of_pos_left (u.away hw) (mul_pos hy hf)
  have hl:=mul_le_mul_of_nonneg_right ((S_le_P _).trans (P_le_F u.hx)) (mul_pos hy hs).le
  have hp:0<gap36 x Y s:=by
    apply pos_of_mul_pos_left _ (mul_pos ht hs).le
    linarith only [hh,hl,u.line]
  omega

theorem Source36.loss (u:Source36 x z Y s) (hw:2*Y*x<2^z.primeFactors.card):
    T36 z*S z<(Y:ℤ)*F x*K36 z:=by
  have hz:0<z:=by have:=u.hz;omega
  have hy:(0:ℤ)<Y:=by exact_mod_cast u.hY
  have hs:0<S z:=(posPS36 hz).1
  have hf:=posF36 u.hx
  have ht:=T36_pos hz
  have hu:=mul_le_mul_of_nonneg_right (u.positive hw) (mul_pos ht hs).le
  linarith only [u.line,hu,mul_pos hy (mul_pos (posPS36 u.hx).1 hs)]

theorem Source36.abundant (u:Source36 x z Y s):S z<4*(z:ℤ):=by
  have hz:0<z:=by have:=u.hz;omega
  have h:=solution_abundancy5 (Nat.mul_pos u.hx hz) u.hit
  rw [S_mul u.cp,Nat.cast_mul] at h
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg x)
  linarith only [h,mul_le_mul_of_nonneg_right (S36low u.hx) (posPS36 hz).1.le]

end
#print axioms Source36.line
#print axioms Source36.arith
#print axioms Source36.away
#print axioms Source36.positive
#print axioms Source36.loss
#print axioms Source36.abundant

/-! ### Mass -/
section
set_option maxHeartbeats 3200000

def Add36 (g : ℕ → ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem Add36.mul (g : ℕ → ℕ → ℚ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    Add36 g (x*y) = Add36 g x + Add36 g y := by
  unfold Add36
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem Add36.pp (g : ℕ → ℕ → ℚ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Add36 g (p^e) = g p e := by
  simp only [Add36, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]

variable {x y p i:ℕ}

def all36 (x:ℕ):ℚ:=Add36 (fun p _=>(1:ℚ)/p) x

def mass36 (H x:ℕ):ℚ:=Add36 (fun p i=>if i+1≤H then (1:ℚ)/p else 0) x

theorem all36_bound (hx:0<x) : (x:ℚ)*all36 x≤(S x:ℚ)-x:=by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero=>omega
  | one=>norm_num [S,all36,Add36]
  | prime_pow p i hp hi=>
    unfold all36
    rw [Add36.pp _ hp hi]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [S_step hp]
    push_cast
    have h0:=S36low (Nat.pow_pos (n:=i) hp.pos)
    have hh:(p:ℚ)^i≤(S (p^i):ℚ):=by exact_mod_cast h0
    have hp':(0:ℚ)<p:=by exact_mod_cast hp.pos
    rw [add_sub_cancel_right,pow_succ,mul_assoc,mul_one_div,div_self hp'.ne',mul_one]
    exact hh
  | coprime x y hx hy hc ix iy=>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    have a:(x:ℚ)≤(S x:ℚ):=by exact_mod_cast S36low hx'
    have b:(y:ℚ)≤(S y:ℚ):=by exact_mod_cast S36low hy'
    unfold all36 at *
    rw [Add36.mul _ hx' hy' hc,S_mul hc]
    simp only [Nat.cast_mul,Int.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left (ix hx') (Nat.cast_nonneg (α:=ℚ) y),
      mul_le_mul_of_nonneg_left (iy hy') (Nat.cast_nonneg (α:=ℚ) x),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem mass36_nonneg (H x:ℕ):0≤mass36 H x:=by
  unfold mass36 Add36
  apply Finset.sum_nonneg
  intro p _
  dsimp only
  split <;>positivity

def scale36 (x:ℕ):ℚ:=(T36 x:ℚ)*S x

theorem scale36_pos (hx:0<x):0<scale36 x:=by
  have h1:(0:ℚ)<T36 x:=by exact_mod_cast T36_pos hx
  have h2:(0:ℚ)<S x:=by exact_mod_cast (posPS36 hx).1
  exact mul_pos h1 h2

theorem scale36_mul (hc:x.Coprime y):scale36 (x*y)=scale36 x*scale36 y:=by
  unfold scale36
  rw [T36_mul hc,S_mul hc]
  push_cast
  ring

end
#print axioms Add36.mul
#print axioms Add36.pp
#print axioms all36_bound
#print axioms mass36_nonneg
#print axioms scale36_pos
#print axioms scale36_mul

/-! ### Cap -/
section
set_option maxHeartbeats 3200000

variable {p H i x y:ℕ}

def cap36 (H x:ℕ):ℚ := H*mass36 H x+2*all36 x

theorem cap36_mul (H:ℕ) (hx:0<x) (hy:0<y) (hc:x.Coprime y):cap36 H (x*y)=cap36 H x+cap36 H y:=by
  unfold cap36 mass36 all36
  rw [Add36.mul _ hx hy hc,Add36.mul _ hx hy hc]
  ring

theorem cap36_prime (H:ℕ) (hp:p.Prime) (hi:0< i):
    (H:ℚ)*K36 (p^i)≤cap36 H (p^i)*scale36 (p^i):=by
  have hp':(0:ℚ)<p:=by exact_mod_cast hp.pos
  have hu:(p:ℚ)*K36 (p^i)<2*S (p^i):=by exact_mod_cast K36_pp_upper hp i
  have hs:(0:ℚ)<S (p^i):=by exact_mod_cast (posPS36 (Nat.pow_pos hp.pos)).1
  unfold cap36 mass36 all36 scale36
  rw [Add36.pp _ hp hi,Add36.pp _ hp hi,T36_pp hp]
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
  push_cast at hs hu
  have hh:=mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℚ) H)
  split
  · have ht:(2:ℚ)≤(i:ℚ)+1:=by exact_mod_cast (by omega:2≤ i+1)
    have hj:=mul_le_mul_of_nonneg_right ht hs.le
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℚ) H),hs,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) i) hs.le]
  next h=>
    have hl:(H:ℚ)≤(i:ℚ)+1:=by exact_mod_cast (by omega:H≤ i+1)
    rw [mul_zero,zero_add]
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hl hs.le]

theorem K36_sub (hc:x.Coprime y) (hx:0<x) (hy:0<y):
    (K36 (x*y):ℚ)≤(K36 x:ℚ)*scale36 y+scale36 x*(K36 y:ℚ):=by
  unfold scale36
  have h:K36 (x*y)≤K36 x*(T36 y*S y)+(T36 x*S x)*K36 y:=by
    rw [K36_mul hc,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show F x≤T36 x*S x from sub_nonneg.mp (K36_nonneg hx)) (K36_nonneg hy))
  exact_mod_cast h

theorem cap36_bound (H:ℕ) (hx:0<x):(H:ℚ)*K36 x≤cap36 H x*scale36 x:=by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero=>omega
  | one=>norm_num [K36,T36,F,S,P,cap36,all36,mass36,Add36]
  | prime_pow p i hp hi=>exact cap36_prime H hp hi
  | coprime x y hx hy hc ix iy=>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    have hl:=mul_le_mul_of_nonneg_left (K36_sub hc hx' hy') (Nat.cast_nonneg (α:=ℚ) H)
    have ht:=mul_le_mul_of_nonneg_right (ix hx') (scale36_pos hy').le
    have hu:=mul_le_mul_of_nonneg_right (iy hy') (scale36_pos hx').le
    rw [cap36_mul H hx' hy' hc,scale36_mul hc]
    linarith only [hl,ht,hu]

end
#print axioms cap36_mul
#print axioms cap36_prime
#print axioms K36_sub
#print axioms cap36_bound

/-! ### Capture -/
section
set_option maxHeartbeats 3200000

variable {x z Y s C H D:ℕ}

theorem Source36.recip (u:Source36 x z Y s):all36 z<3:=by
  have hz:0<z:=by have:=u.hz;omega
  have ha:(S z:ℚ)<4*(z:ℚ):=by exact_mod_cast u.abundant
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℚ) z)
  linarith only [ha,all36_bound hz]

theorem Source36.capture (u:Source36 x z Y s) (hw:2*Y*x<2^z.primeFactors.card)
    (hC:(Y:ℤ)*F x≤C) :
    1<2*(C:ℚ)*mass36 (12*C) z:=by
  have hz:0<z:=by have:=u.hz;omega
  have ht:scale36 z<(C:ℚ)*K36 z:=by
    unfold scale36
    exact_mod_cast (u.loss hw).trans_le (mul_le_mul_of_nonneg_right hC (K36_nonneg hz))
  have hu:=cap36_bound (12*C) hz
  have hv:12<cap36 (12*C) z:=by
    apply lt_of_mul_lt_mul_right _ (scale36_pos hz).le
    rw [Nat.cast_mul,Nat.cast_ofNat] at hu
    linarith only [ht,hu]
  unfold cap36 at hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  linarith only [hv,u.recip]

theorem mass36_local (h:1<2*(C:ℚ)*mass36 H z):
    ∃ p∈z.primeFactors,z.factorization p+1≤H ∧ p<2*C*z.primeFactors.card:=by
  have hr:0<z.primeFactors.card:=by
    by_contra! hh
    have he:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    norm_num [mass36,Add36,he] at h
  have hpos:(0:ℚ)<z.primeFactors.card:=by exact_mod_cast hr
  by_contra! hn
  have hl:2*(C:ℚ)*z.primeFactors.card*mass36 H z≤z.primeFactors.card:=by
    unfold mass36 Add36
    rw [Finset.mul_sum]
    have he:(∑ _p∈z.primeFactors,(1:ℚ))=z.primeFactors.card:=by simp
    rw [←he]
    apply Finset.sum_le_sum
    intro p hp
    dsimp only
    split
    · next h1=>
        have hu:2*(C:ℚ)*z.primeFactors.card≤p:=by exact_mod_cast hn p hp h1
        rw [he,mul_one_div]
        exact (div_le_one (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)).mpr hu
    rw [mul_zero];norm_num
  linarith only [hl,mul_lt_mul_of_pos_right h hpos]

theorem Source36.atom (u:Source36 x z Y s) (hw:2*Y*x<2^z.primeFactors.card)
    (hC:(Y:ℤ)*F x≤C) :
    ∃ p∈z.primeFactors,z.factorization p+1≤12*C ∧ p<2*C*z.primeFactors.card:=by
  exact mass36_local (u.capture hw hC)

end
#print axioms Source36.recip
#print axioms Source36.capture
#print axioms mass36_local
#print axioms Source36.atom

/-! ### Uniform -/
section
set_option maxHeartbeats 3200000

variable {x z Y s:ℕ}

def margin36 (x z:ℕ):ℤ:=F x*S z-2*P x*z

theorem coarse36 (hx:0<x) (hz:0<z) (hc:x.Coprime z)
    (ha:a (x*z)=S (x*z)):F x<2*P x:=by
  have hw:=solution36 hx hz hc ha
  obtain ⟨sz,pz⟩:=posPS36 hz
  obtain ⟨sx,px⟩:=posPS36 hx
  have fx:=posF36 hx
  apply lt_of_mul_lt_mul_right _ pz.le
  linarith only [hw,mul_pos sx sz,mul_le_mul_of_nonneg_left (P_le_F hz) fx.le]

theorem balance36 (hx:0<x) (hz:0<z) (hc:x.Coprime z)
    (ha:a (x*z)=S (x*z)):
    F x*K36 z=T36 z*margin36 x z+S x*S z:=by
  have hw:=solution36 hx hz hc ha
  change F x*F z+S x*S z=2*P x*((z:ℤ)*T36 z) at hw
  unfold margin36 K36
  linarith only [hw]

theorem margin36_bound (hx:0<x) (hz:0<z) (hc:x.Coprime z)
    (ha:a (x*z)=S (x*z)):
    (2^z.primeFactors.card*(2*P x-F x)*F x-4*P x*S x)*S z≤
      (4*P x*T36 z-2^z.primeFactors.card*F x)*margin36 x z:=by
  have hf:=posF36 hx
  have hp:=(posPS36 hx).2
  have h1:=mul_le_mul_of_nonneg_left (K36_global hz) (mul_pos (mul_pos (by decide:0<(2:ℤ)) hf) hp).le
  have h2:=congrArg (fun t:ℤ=>4*P x*t) (balance36 hx hz hc ha)
  unfold margin36 at h2 ⊢
  linarith only [h1,h2]

theorem margin36_pos (hx:0<x) (hz:0<z) (hc:x.Coprime z)
    (ha:a (x*z)=S (x*z))
    (hw:4*P x*S x<2^z.primeFactors.card*(2*P x-F x)*F x) :
    0<margin36 x z:=by
  have hf:=posF36 hx
  have hp:=(posPS36 hx).2
  have h0:=mul_le_mul_of_nonneg_right (T36_floor hz) hf.le
  have h1:=mul_lt_mul_of_pos_right (coarse36 hx hz hc ha) (T36_pos hz)
  have h2:0≤4*P x*T36 z-2^z.primeFactors.card*F x:=by
    linarith only [h0,h1,mul_pos hp (T36_pos hz)]
  exact pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hw) (posPS36 hz).1).trans_le
    (margin36_bound hx hz hc ha)) h2

theorem Source36.margin (u:Source36 x z Y s):
    (Y:ℤ)*margin36 x z=gap36 x Y s*S z:=by
  have hr:=u.ratio
  rw [S_mul u.cp] at hr
  unfold gap36 margin36
  change (Y:ℤ)*(F x*S z-2*((x:ℤ)*T36 x)*z)=_
  linarith only [congrArg (fun t:ℤ=>T36 x*t) hr]

theorem Source36.universal (u:Source36 x z Y s)
    (hw:4*P x*S x<2^z.primeFactors.card*(2*P x-F x)*F x):1≤gap36 x Y s:=by
  have hz:0<z:=by have:=u.hz;omega
  have h0:=margin36_pos u.hx hz u.cp u.hit hw
  have h:=mul_pos (show (0:ℤ)<Y by exact_mod_cast u.hY) h0
  rw [u.margin] at h
  have :=pos_of_mul_pos_left h (posPS36 hz).1.le
  omega

theorem Source36.small_prefix (u:Source36 x z Y s) (hw:4*S x<2^z.primeFactors.card):
    1≤gap36 x Y s:=by
  have hz:0<z:=by have:=u.hz;omega
  have h0:=coarse36 u.hx hz u.cp u.hit
  have h1:1≤2*P x-F x:=by omega
  have h2:=mul_lt_mul_of_pos_right hw (posPS36 u.hx).2
  have h3:=mul_le_mul_of_nonneg_left (P_le_F u.hx) (show (0:ℤ)≤2^z.primeFactors.card by positivity)
  have h4:=mul_le_mul_of_nonneg_left h1 (show (0:ℤ)≤2^z.primeFactors.card*F x by
    exact (mul_pos (by positivity) (posF36 u.hx)).le)
  exact u.universal (by linarith only [h2,h3,h4])

end
#print axioms coarse36
#print axioms balance36
#print axioms margin36_bound
#print axioms margin36_pos
#print axioms Source36.margin
#print axioms Source36.universal
#print axioms Source36.small_prefix

/-! ### Bridge -/
section
set_option maxHeartbeats 3200000

variable {x z Y s C M H:ℕ}

theorem Source36.relative (u:Source36 x z Y s)
    (hC:(Y:ℤ)*F x≤(C:ℤ)*gap36 x Y s):
    1<2*(C:ℚ)*mass36 (12*C) z:=by
  have hz:0<z:=by have:=u.hz;omega
  have hY:(0:ℤ)<Y:=by exact_mod_cast u.hY
  have hg:=pos_of_mul_pos_right ((mul_pos hY (posF36 u.hx)).trans_le hC) (Int.natCast_nonneg C)
  have hh:T36 z*S z<(C:ℤ)*K36 z:=by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [mul_le_mul_of_nonneg_right hC (K36_nonneg hz),u.line,
      mul_pos hY (mul_pos (posPS36 u.hx).1 (posPS36 hz).1)]
  have ht:scale36 z<(C:ℚ)*K36 z:=by
    unfold scale36
    exact_mod_cast hh
  have hu:=cap36_bound (12*C) hz
  have hv:12<cap36 (12*C) z:=by
    apply lt_of_mul_lt_mul_right _ (scale36_pos hz).le
    rw [Nat.cast_mul,Nat.cast_ofNat] at hu
    linarith only [ht,hu]
  unfold cap36 at hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  linarith only [hv,u.recip]

theorem Source36.force (u:Source36 x z Y s)
    (hw:4*S x<2^z.primeFactors.card) (hC:(Y:ℤ)*F x≤C):
    1<2*(C:ℚ)*mass36 (12*C) z:=by
  apply u.relative
  exact hC.trans (by simpa using mul_le_mul_of_nonneg_left (u.small_prefix hw) (Int.natCast_nonneg C))

def far36 (M H z:ℕ):ℚ:=
  ∑ p∈z.primeFactors,if M≤p ∧ z.factorization p+1≤H then (1:ℚ)/p else 0

theorem finite_gate36 (hn:1<2*(C:ℚ)*mass36 H z) (hf:2*(C:ℚ)*far36 M H z≤1):
    ∃ p∈z.primeFactors,p<M ∧ z.factorization p+1≤H:=by
  by_contra! hh
  have h:mass36 H z=far36 M H z:=by
    unfold mass36 Add36 far36
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    by_cases h:z.factorization p+1≤H
    · have hm:M≤p:=by have:=hh p hp;by_contra! hh';exact h.not_gt (this hh')
      simp [hm,h]
    simp [h]
  rw [h] at hn
  exact hn.not_ge hf

theorem Source36.dichotomy (u:Source36 x z Y s)
    (hw:4*S x<2^z.primeFactors.card) (hf:2*(C:ℚ)*far36 M (12*C) z≤1):
    (C:ℤ)<(Y:ℤ)*F x ∨ (∃ p∈z.primeFactors,p<M ∧ z.factorization p+1≤12*C):=by
  rcases lt_or_ge (C:ℤ) ((Y:ℤ)*F x) with h|h
  · exact Or.inl h
  exact Or.inr (finite_gate36 (u.force hw h) hf)

theorem Source36.short_or_close (u:Source36 x z Y s)
    (hf:2*(C:ℚ)*far36 M (12*C) z≤1):
    (C:ℤ)*gap36 x Y s<(Y:ℤ)*F x ∨
      (∃ p∈z.primeFactors,p<M ∧ z.factorization p+1≤12*C):=by
  rcases lt_or_ge ((C:ℤ)*gap36 x Y s) ((Y:ℤ)*F x) with h|h
  · exact Or.inl h
  exact Or.inr (finite_gate36 (u.relative h) hf)

end
#print axioms Source36.relative
#print axioms Source36.force
#print axioms finite_gate36
#print axioms Source36.dichotomy
#print axioms Source36.short_or_close

/-! ### Atom -/
section
set_option maxHeartbeats 3200000

variable {x z Y s p M H B D j n:ℕ}

structure Mark36 (j B n:ℕ):Prop where
  marked:∃ x z:ℕ, n=x*z ∧ 0<x ∧ 0<z ∧ x.Coprime z ∧ x≤B ∧ x.primeFactors.card=j

theorem far36_mono (hx:0<x) (hz:0<z) (hc:x.Coprime z):far36 M H z≤far36 M H (x*z):=by
  let g (p i:ℕ):ℚ:=if M≤p ∧ i+1≤H then (1:ℚ)/p else 0
  change Add36 g z≤Add36 g (x*z)
  rw [Add36.mul g hx hz hc]
  apply le_add_of_nonneg_left
  unfold Add36
  apply Finset.sum_nonneg
  intro p _
  unfold g
  split <;>positivity

theorem mark36_next (hx:0<x) (hz:0<z) (hc:x.Coprime z)
    (hB:x≤B) (hj:x.primeFactors.card=j) (hp:p∈z.primeFactors)
    (hm:p<M) (he:z.factorization p+1≤H) :
    Mark36 (j+1) (B*M^H) (x*z):=by
  let u:=p^(z.factorization p)
  let v:=z/u
  have ht:=(Nat.mem_primeFactors.mp hp).1
  have hh:=support_pos36 hp
  have hu:0<u:=Nat.pow_pos ht.pos
  have h:u*v=z:=Nat.ordProj_mul_ordCompl_eq_self z p
  have hv:0<v:=Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at h;omega)
  have huv:u.Coprime v:=(Nat.coprime_ordCompl ht hz.ne').pow_left _
  have hxu:x.Coprime u:=hc.coprime_dvd_right ⟨v,h.symm⟩
  have hxv:x.Coprime v:=hc.coprime_dvd_right ⟨u,by rw [mul_comm];exact h.symm⟩
  refine ⟨x*u,v,by rw [mul_assoc,h],Nat.mul_pos hx hu,hv,hxv.mul_left huv,?_,?_⟩
  · exact Nat.mul_le_mul hB ((Nat.pow_le_pow_left hm.le _).trans
      (Nat.pow_le_pow_right (by omega:M>0) (by omega:z.factorization p≤H)))
  rw [Nat.primeFactors_mul hx.ne' hu.ne',card_union_of_disjoint hxu.disjoint_primeFactors,hj]
  unfold u
  rw [Nat.primeFactors_prime_pow hh.ne' ht,card_singleton]

def budget36 (D B:ℕ):ℕ:=
  1+∑ t∈Finset.range (B+1), (D*(F t).toNat+4*(S t).toNat)

theorem budget36_bound (hx:x≤B) (hY:Y≤D):
    (Y:ℤ)*F x≤budget36 D B ∧ 4*S x≤budget36 D B:=by
  have h1:=Finset.single_le_sum
    (s:=Finset.range (B+1)) (f:=fun t=>D*(F t).toNat+4*(S t).toNat)
    (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (show x<B+1 by omega))
  have h2:=Nat.mul_le_mul_right (F x).toNat hY
  have h3:Y*(F x).toNat≤budget36 D B:=by unfold budget36;omega
  have h4:4*(S x).toNat≤budget36 D B:=by unfold budget36;omega
  constructor
  · have h5:(Y:ℤ)*((F x).toNat:ℤ)≤(budget36 D B:ℤ):=by exact_mod_cast h3
    exact (mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Int.natCast_nonneg Y)).trans h5
  have h5:(4:ℤ)*((S x).toNat:ℤ)≤(budget36 D B:ℤ):=by exact_mod_cast h4
  omega

theorem Mark36.mono (h:Mark36 j B n) (hb:B≤D):Mark36 j D n:=by
  obtain ⟨x,z,he,hx,hz,hc,hle,hw⟩:=h.marked
  exact ⟨x,z,he,hx,hz,hc,hle.trans hb,hw⟩

end
#print axioms far36_mono
#print axioms mark36_next
#print axioms budget36_bound
#print axioms Mark36.mono

/-! ### Tree -/
section
set_option maxHeartbeats 3200000

def ceiling36 (D:ℕ) (M:ℕ→ℕ):ℕ→ℕ
  | 0=>1
  | j+1=>
    let B:=ceiling36 D M j
    let C:=budget36 D B
    B+j+C+2+B*(M C)^(12*C)

def leak36 (M:ℕ→ℕ) (B n:ℕ):Prop:=
  ∃ C:ℕ,C≤B ∧ 1<2*(C:ℚ)*far36 (M C) (12*C) n

theorem select36 {n Y s D:ℕ} (hn:0<n) (ha:a n=S n) (hy:0<Y) (hs:0<s)
    (hr:(s:ℤ)*S n=Y*(n:ℤ)) (hY:Y≤D) (M:ℕ→ℕ) (j:ℕ)
    (hw:ceiling36 D M j≤n.primeFactors.card):
    Mark36 j (ceiling36 D M j) n ∨ leak36 M (ceiling36 D M j) n:=by
  induction j with
  | zero=>
    exact Or.inl ⟨1,n,one_mul n |>.symm,by decide,hn,by simp,by simp [ceiling36],by simp⟩
  | succ j ih=>
    let B:=ceiling36 D M j
    let C:=budget36 D B
    have he:ceiling36 D M (j+1)=B+j+C+2+B*(M C)^(12*C):=by rw [ceiling36]
    have hb:B≤ceiling36 D M (j+1):=by rw [he];omega
    rcases ih (hb.trans hw) with v|⟨c,hc,h0⟩
    · obtain ⟨x,z,rfl,hx,hz,hc,hl,hj⟩:=v.marked
      have hw':=hw
      rw [Nat.primeFactors_mul hx.ne' hz.ne',card_union_of_disjoint hc.disjoint_primeFactors,hj,he] at hw'
      have hz':1<z:=by
        by_contra! h
        have h1:z=1:=by omega
        rw [h1] at hw'
        simp at hw'
        omega
      have u:Source36 x z Y s:=⟨hx,hz',hy,hs,hc,ha,by rw [Nat.cast_mul] at hr;exact hr⟩
      obtain ⟨h1,h2⟩:=budget36_bound (show x≤B from hl) hY
      have h3:C<2^z.primeFactors.card:=lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      have h4:4*S x<2^z.primeFactors.card:=h2.trans_lt (by exact_mod_cast h3)
      rcases lt_or_ge 1 (2*(C:ℚ)*far36 (M C) (12*C) (x*z)) with hsieve|hsieve
      · exact Or.inr ⟨C,by rw [he];omega,hsieve⟩
      have hf:2*(C:ℚ)*far36 (M C) (12*C) z≤1:=
        (mul_le_mul_of_nonneg_left (far36_mono hx hz hc) (by positivity)).trans hsieve
      obtain ⟨p,hp,hm,hi⟩:=finite_gate36 (u.force h4 h1) hf
      exact Or.inl ((mark36_next hx hz hc hl hj hp hm hi).mono (by rw [he];exact Nat.le_add_left _ _))
    exact Or.inr ⟨c,hc.trans hb,h0⟩

def Tail36 (D:ℕ):Prop:=
  ∀ C:ℕ,∃ M:ℕ,∀ n Y s:ℕ,0<n→a n=S n→0<Y→0<s→s≤D→(s:ℤ)*S n=Y*(n:ℤ)→
    2*(C:ℚ)*far36 M (12*C) n≤1

theorem atom_compact36 {D:ℕ} (ht:Tail36 D) (j:ℕ):
    ∃ B:ℕ,∀ n Y s:ℕ,0<n→a n=S n→0<Y→0<s→s≤D→(s:ℤ)*S n=Y*(n:ℤ)→
      B≤n.primeFactors.card→Mark36 j B n:=by
  let M (C:ℕ):ℕ:=Classical.choose (ht C)
  refine ⟨ceiling36 (4*D) M j,?_⟩
  intro n Y s hn ha hy hs hd hr hw
  have h1:(Y:ℤ)<4*s:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg n)
    linarith only [hr,mul_lt_mul_of_pos_left (solution_abundancy5 hn ha)
      (show (0:ℤ)<s by exact_mod_cast hs)]
  have hY:Y≤4*D:=(show Y≤4*s by exact_mod_cast h1.le).trans (Nat.mul_le_mul_left _ hd)
  rcases select36 hn ha hy hs hr hY M j hw with h|⟨C,_,h⟩
  · exact h
  exact (h.not_ge (Classical.choose_spec (ht C) n Y s hn ha hy hs hd hr)).elim

end
#print axioms select36
#print axioms atom_compact36

end OeisA245212
