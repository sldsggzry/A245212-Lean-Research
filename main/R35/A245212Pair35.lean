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
import Mathlib.Tactic.GCongr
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

/-! ## Round 35. Two-prime-power extensions
This is not a proof of the unrestricted conjecture.
Original target quoted for comparison only:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000


/-! ### Basis -/
section
set_option maxHeartbeats 3200000

structure Same35 (u v:ℕ):Prop where
  f:F u*P v=F v*P u
  s:S u*P v=S v*P u

structure Pair35 (p q i j:ℕ):Prop where
  hp:p.Prime
  hq:q.Prime
  po:3≤p
  qo:3≤q
  ne:p≠q
  hi:0< i
  hj:0<j

variable {p q r x y z u b i j l d:ℕ}

theorem Same35.symm (w:Same35 u b):Same35 b u:=⟨w.f.symm,w.s.symm⟩
theorem Pair35.swap (w:Pair35 p q i j):Pair35 q p j i:=
  ⟨w.hq,w.hp,w.qo,w.po,w.ne.symm,w.hj,w.hi⟩

theorem Pair35.cp (w:Pair35 p q i j):(p^i).Coprime (q^j):=
  (((Nat.coprime_primes w.hp w.hq).mpr w.ne).pow_left i).pow_right j

theorem Pair35.op (w:Pair35 p q i j):Odd p:=
  Nat.odd_iff.mpr (w.hp.eq_two_or_odd.resolve_left (Nat.ne_of_gt w.po))

theorem posPS35 {x:ℕ} (h:0<x):0<S x∧0<P x:=by
  have hs:0<S x:=by
    simp only [S,ArithmeticFunction.sigma_one_apply,Nat.cast_pos]
    exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr h.ne',by decide⟩
  exact ⟨hs,hs.trans_le (S_le_P _)⟩

theorem posF35 {x:ℕ} (h:0<x):0<F x:=(posPS35 h).2.trans_le (P_le_F h)

theorem upperS35 (hp:p.Prime) (i:ℕ):S (p^i)<2*(p:ℤ)^i:=by
  have hh:=S_geom hp i
  rw [pow_succ] at hh
  have h2:(2:ℤ)≤p:=by exact_mod_cast hp.two_le
  apply lt_of_mul_lt_mul_left _ (show 0≤(p:ℤ)-1 by omega)
  linarith only [hh,mul_le_mul_of_nonneg_right h2 (show 0≤(p:ℤ)^i by positivity)]

theorem lowerS35 (hp:p.Prime) (i:ℕ):(p:ℤ)^i≤S (p^i):=by
  cases i with
  | zero=>simp [S]
  | succ i=>rw [S_step hp];exact le_add_of_nonneg_left ((posPS35 (Nat.pow_pos hp.pos)).1.le)

theorem upperF35 (hp:p.Prime) (i:ℕ):F (p^i)<2*((i:ℤ)+1)*(p:ℤ)^i:=by
  have hh:=H_coeff hp i
  unfold H at hh
  have hs:=(posPS35 (Nat.pow_pos (n:=i) hp.pos)).1
  have ht:=P_le_F (Nat.pow_pos (n:=i) hp.pos)
  have h2:(2:ℤ)≤p:=by exact_mod_cast hp.two_le
  have h3:=(mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
  have hf:F (p^i)<2*P (p^i):=by linarith only [hh,h3,hs]
  rw [P_pp hp] at hf
  linarith only [hf]

theorem rule35 (hp:p.Prime) (i:ℕ) : ((p:ℤ)-1)*F (p^i)+S (p^i)=p*P (p^i):=by
  have hh:=H_coeff hp i
  unfold H at hh
  linarith only [hh]

theorem scoprime35 (hp:p.Prime) (i j:ℕ):IsCoprime ((p:ℤ)^j) (S (p^i)):=by
  apply IsCoprime.pow_left
  have h:=S_geom hp i
  rw [pow_succ] at h
  exact ⟨(p:ℤ)^i,1-(p:ℤ),by linarith only [h]⟩

theorem fcoprime35 (hp:p.Prime) (i j:ℕ):IsCoprime ((p:ℤ)^j) (F (p^i)):=by
  apply IsCoprime.pow_left
  have he:=rule35 hp i
  have hg:=S_geom hp i
  rw [pow_succ] at hg
  exact ⟨(p:ℤ)^i-((p:ℤ)-1)*P (p^i),((p:ℤ)-1)^2,by
    linarith only [hg,congrArg (fun z:ℤ=>((p:ℤ)-1)*z) he]⟩

theorem cost35 (hp:p.Prime) (i:ℕ) {m w:ℤ}
    (hf:m∣F (p^i)*w) (hs:m∣S (p^i)*w):m∣((i:ℤ)+1)*w:=by
  have hc:=rule35 hp i
  rw [P_pp hp] at hc
  have hg:=S_geom hp i
  rw [pow_succ] at hg
  obtain ⟨a,ha⟩:=hf
  obtain ⟨b,hb⟩:=hs
  refine ⟨((p:ℤ)-1)*a+b-((i:ℤ)+1)*((p:ℤ)-1)*b,?_⟩
  linarith only [congrArg (fun t:ℤ=>t*w) hc,congrArg (fun t:ℤ=>((i:ℤ)+1)*w*t) hg,
    congrArg (fun t:ℤ=>((p:ℤ)-1)*t) ha,hb,congrArg (fun t:ℤ=>((i:ℤ)+1)*((p:ℤ)-1)*t) hb]

theorem common35 (w:Pair35 p q i j) (hz:Same35 (p^i*q^j) z) (hc:p.Coprime z) :
    p^i∣(j+1)*z.divisors.card:=by
  have hd:(p:ℤ)^i ∣ P (p^i*q^j):=by
    rw [P_mul w.cp,P_pp w.hp]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hf:(p:ℤ)^i ∣ F (p^i*q^j)*P z:=hz.f.symm ▸ dvd_mul_of_dvd_right hd (F z)
  have hs:(p:ℤ)^i ∣ S (p^i*q^j)*P z:=hz.s.symm ▸ dvd_mul_of_dvd_right hd (S z)
  rw [F_mul w.cp,mul_assoc] at hf
  rw [S_mul w.cp,mul_assoc] at hs
  have ht:=cost35 w.hq j ((fcoprime35 w.hp i i).dvd_of_dvd_mul_left hf)
    ((scoprime35 w.hp i i).dvd_of_dvd_mul_left hs)
  rw [P,mul_left_comm] at ht
  exact (hc.pow_left i).dvd_of_dvd_mul_left (by exact_mod_cast ht)

theorem tau35 (w:Pair35 p q i j) :(p^i*q^j).divisors.card=(i+1)*(j+1):=by
  rw [w.cp.card_divisors_mul,←ArithmeticFunction.sigma_zero_apply,←ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow w.hp,ArithmeticFunction.sigma_zero_apply_prime_pow w.hq]

end
#print axioms Same35.symm
#print axioms Pair35.swap
#print axioms Pair35.cp
#print axioms Pair35.op
#print axioms posPS35
#print axioms posF35
#print axioms upperS35
#print axioms lowerS35
#print axioms upperF35
#print axioms rule35
#print axioms scoprime35
#print axioms fcoprime35
#print axioms cost35
#print axioms common35
#print axioms tau35

/-! ### Check -/
section
set_option maxHeartbeats 3200000

def box35 (f:ℕ→Bool):ℕ→Bool
  | 0 => true
  | n+1 => f (n+1) && box35 f n

def trim35 (n:ℕ):ℕ:=
  if Nat.beq (Nat.mod n 4) 0 then n/4 else if Nat.beq (Nat.mod n 2) 0 then n/2 else n

def fee35 (i a j b:ℕ):ℕ:=(i+1)*(a+1)*(j+1)*(b+1)

def cut35 (i a j b:ℕ):Bool:=
  let w:=trim35 (fee35 i a j b)
  let s:=4*(b+1)^2*w
  (Nat.ble s (3^(i+1)) || Nat.ble (w+1) (min (5^j*7^b) (7^j*5^b))) &&
  (Nat.ble s (5^(i+1)) || Nat.ble (w+1) (min (3^j*5^b) (5^j*3^b)))

def ticket35 :Bool:=box35 (fun i=>box35 (fun a=>box35 (fun j=>box35 (fun b=>cut35 i a j b) 13) 13) (i-1)) 28

theorem box35_ok {f:ℕ→Bool} {n t:ℕ} (h:box35 f n=true) (ht:0<t) (hu:t≤n):f t=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [box35,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hu with rfl|hu
    · exact h.1
    · exact ih h.2 (by omega)

theorem trim35_max {x y:ℕ} (hx:Odd x) (hy:0<y) (h:x∣y):x≤trim35 y:=by
  obtain ⟨t,ht⟩:=h
  have htt:0<t:=Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega)
  have hc:=Nat.coprime_two_right.mpr hx
  unfold trim35
  split
  · next h=>
      have hd:4∣x*t:=by rw [←ht];exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
      have h4:4∣t:=(hc.symm.pow_left 2).dvd_of_dvd_mul_left hd
      apply (Nat.le_div_iff_mul_le (by decide:0<4)).mpr
      rw [ht];exact Nat.mul_le_mul_left _ (Nat.le_of_dvd htt h4)
  split
  · next h=>
      have hd:2∣x*t:=by rw [←ht];exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
      have h2:2∣t:=hc.symm.dvd_of_dvd_mul_left hd
      apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
      rw [ht];exact Nat.mul_le_mul_left _ (Nat.le_of_dvd htt h2)
  exact Nat.le_of_dvd hy ⟨t,ht⟩

set_option maxHeartbeats 0
set_option Elab.async false
theorem checked35 :ticket35=true:=by decide +kernel

end
#print axioms box35_ok
#print axioms trim35_max
#print axioms checked35

/-! ### Reach -/
section
set_option maxHeartbeats 3200000

theorem square_growth35 (j:ℕ): (j+1)^2 ≤ 2*3^j:=by
  induction j with
  | zero=>decide
  | succ j ih=>
    by_cases h:j=0
    · subst j;decide
    rw [pow_succ (3:ℕ) j]
    nlinarith [show 1≤j by omega]

theorem height_growth35 {n:ℕ} (h:30≤n):256*n^8≤3^n:=by
  induction n, h using Nat.le_induction with
  | base=>decide +kernel
  | succ n h ih=>
    have h1:30^8*(n+1)^8 ≤31^8*n^8:=by
      rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left (by omega) _
    have h2:31^8*n^8≤3*30^8*n^8:=Nat.mul_le_mul_right _ (by decide)
    have h3:(n+1)^8≤3*n^8:=by
      apply Nat.le_of_mul_le_mul_left _ (by decide:0<30^8)
      linarith only [h1,h2]
    rw [pow_succ (3:ℕ) n]
    linarith only [h3,ih]

theorem scales35 {p q r i a j b:ℕ} (hp:3≤p) (hq:3≤q) (hr:3≤r)
    (hi:a< i) (h1:q^j*r^b≤fee35 i a j b)
    (h2:p^(i+1)<4*(b+1)^2*(q^j*r^b)):
    i≤28 ∧ j≤13 ∧ b≤13:=by
  have h0:q^j*r^b≤(i+1)^2*((j+1)*(b+1)):=by
    exact h1.trans (by unfold fee35;rw [sq,←mul_assoc];gcongr)
  have hb:(j+1)*(b+1)≤4*(i+1)^2:=by
    have h3:((j+1)*(b+1))^2≤4*(q^j*r^b):=calc
      _ = (j+1)^2*(b+1)^2:=mul_pow _ _ _
      _ ≤ (2*q^j)*(2*r^b):=Nat.mul_le_mul
        ((square_growth35 j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)))
        ((square_growth35 b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)))
      _ = _:=by ring
    apply Nat.le_of_mul_le_mul_right _ (show 0<(j+1)*(b+1) by positivity)
    linarith only [h3,h0]
  have hc:q^j*r^b≤4*(i+1)^4:=calc
    _ ≤ _:=h0
    _ ≤ (i+1)^2*(4*(i+1)^2):=Nat.mul_le_mul_left _ hb
    _ = _:=by ring
  have hd:b+1≤4*(i+1)^2:=(Nat.le_mul_of_pos_left _ (by omega:0<j+1)).trans hb
  have hi':i≤28:=by
    have he:3^(i+1)<256*(i+1)^8:=calc
      _ ≤ p^(i+1):=Nat.pow_le_pow_left hp _
      _ < _:=h2
      _ ≤ 4*(4*(i+1)^2)^2*(4*(i+1)^4):=Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)) hc
      _ = _:=by ring
    by_contra! hn
    exact he.not_ge (height_growth35 (by omega))
  have hh:3^(j+b)<3^14:=by
    rw [pow_add]
    exact lt_of_le_of_lt (((Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.pow_le_pow_left hr _)).trans hc).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega:i+1≤29) 4))) (by decide)
  have ht:j+b<14:=by
    by_contra! hn;exact hh.not_ge (Nat.pow_le_pow_right (by decide) hn)
  omega

end
#print axioms square_growth35
#print axioms height_growth35
#print axioms scales35

/-! ### Pivot -/
section
set_option maxHeartbeats 3200000

variable {p q r i j a b u t:ℕ}

def ult35 (u t:ℕ):ℤ := S u * F t - F u * S t
def drive35 (u t:ℕ):ℤ := P u * F t - F u * P t

theorem cross35 (hp:p.Prime) (hu:p.Coprime u) (ht:p.Coprime t)
    (hz:Same35 (p^i*u) (p^a*t)):
    (p:ℤ)*P (p^i)*drive35 u t*S t = S (p^i)*P t*ult35 u t:=by
  obtain ⟨hf,hs⟩:=hz
  rw [F_mul (hu.pow_left i),P_mul (ht.pow_left a),
    F_mul (ht.pow_left a),P_mul (hu.pow_left i)] at hf
  rw [S_mul (hu.pow_left i),P_mul (ht.pow_left a),
    S_mul (ht.pow_left a),P_mul (hu.pow_left i)] at hs
  apply mul_left_cancel₀ (P_pp_pos hp a).ne'
  unfold drive35 ult35
  linarith only [congrArg (fun v:ℤ=>((p:ℤ)-1)*S t*v) hf,congrArg (fun v:ℤ=>F t*v) hs,
    congrArg (fun v:ℤ=>v*P (p^i)*P u*F t*S t) (rule35 hp a),
    congrArg (fun v:ℤ=>v*P (p^a)*P t*F u*S t) (rule35 hp i)]

theorem drive_pos35 (hp:p.Prime) (hu:p.Coprime u) (ht:p.Coprime t)
    (hz:Same35 (p^i*u) (p^a*t)) (hi:a< i) (hu0:0<u) (ht0:0<t):0<drive35 u t:=by
  have hf:=hz.f
  rw [F_mul (hu.pow_left i),P_mul (ht.pow_left a),
    F_mul (ht.pow_left a),P_mul (hu.pow_left i)] at hf
  have hh:=det_pos hp hi
  unfold H at hh
  have hP:=P_pp_pos hp i
  have hF:=posF35 (Nat.pow_pos (n:=a) hp.pos)
  apply pos_of_mul_pos_left _ (mul_pos hF hP).le
  unfold drive35
  linarith only [hf,mul_lt_mul_of_pos_left hh (mul_pos (posF35 hu0) (posPS35 ht0).2)]

theorem cross_pos35 (hp:p.Prime) (hu:p.Coprime u) (ht:p.Coprime t)
    (hz:Same35 (p^i*u) (p^a*t)) (hi:a< i) (hu0:0<u) (ht0:0<t):0<ult35 u t:=by
  have ht':=drive_pos35 hp hu ht hz hi hu0 ht0
  apply pos_of_mul_pos_right _ (mul_pos (posPS35 (Nat.pow_pos (n:=i) hp.pos)).1 (posPS35 ht0).2).le
  rw [←cross35 hp hu ht hz]
  exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hp.pos) (P_pp_pos hp i)) ht') (posPS35 ht0).1

theorem cross_div35 (hp:p.Prime) (hr:r.Prime) (hu:p.Coprime u) (ht:p.Coprime r)
    (hz:Same35 (p^i*u) (p^a*r^b)):
    (p:ℤ)^(i+1) ∣ ((b:ℤ)+1)*ult35 u (r^b):=by
  have h:=cross35 hp hu (ht.pow_right b) hz
  have h1:(p:ℤ)^(i+1)∣S (p^i)*P (r^b)*ult35 u (r^b):=by
    rw [←h,P_pp hp]
    exact ⟨((i:ℤ)+1)*drive35 u (r^b)*S (r^b),by rw [pow_succ];ring⟩
  rw [mul_assoc] at h1
  have h2:=(scoprime35 hp i (i+1)).dvd_of_dvd_mul_left h1
  rw [P_pp hr,mul_assoc] at h2
  have hc:IsCoprime ((p:ℤ)^(i+1)) ((r:ℤ)^b):=ht.isCoprime.pow_left.pow_right
  exact hc.dvd_of_dvd_mul_left h2

theorem pivot35 (w:Pair35 p q i j) (v:Pair35 p r a b)
    (hz:Same35 (p^i*q^j) (p^a*r^b)) (hi:a< i):
    p^(i+1)<4*(b+1)^2*(q^j*r^b):=by
  have hq:=(Nat.coprime_primes w.hp w.hq).mpr w.ne
  have hr:=(Nat.coprime_primes v.hp v.hq).mpr v.ne
  have hd:=cross_div35 w.hp v.hq (hq.pow_right j) hr hz
  have hp:=cross_pos35 w.hp (hq.pow_right j) (hr.pow_right b) hz hi
    (Nat.pow_pos w.hq.pos) (Nat.pow_pos v.hq.pos)
  have hlow:=Int.le_of_dvd (mul_pos (by positivity) hp) hd
  have hhi:ult35 (q^j) (r^b)<(2*(q:ℤ)^j)*(2*((b:ℤ)+1)*(r:ℤ)^b):=by
    unfold ult35
    refine (sub_lt_self _ (mul_pos (posF35 (Nat.pow_pos w.hq.pos)) (posPS35 (Nat.pow_pos v.hq.pos)).1)).trans ?_
    exact mul_lt_mul_of_pos_left (upperF35 v.hq b) (posPS35 (Nat.pow_pos w.hq.pos)).1 |>.trans
      (mul_lt_mul_of_pos_right (upperS35 w.hq j) (by have:=v.hq.pos;positivity))
  have ans:(p:ℤ)^(i+1)<4*((b:ℤ)+1)^2*((q:ℤ)^j*(r:ℤ)^b):=by
    linarith only [hlow,mul_lt_mul_of_pos_left hhi (show 0<(b:ℤ)+1 by positivity)]
  exact_mod_cast ans

end
#print axioms cross35
#print axioms drive_pos35
#print axioms cross_pos35
#print axioms cross_div35
#print axioms pivot35

/-! ### Twin -/
section
set_option maxHeartbeats 3200000

variable {p q i j a b:ℕ}
theorem oppose35 (hp:p.Prime) (hq:q.Prime) (h:p≠q)
    (he:(p:ℤ)*P (p^i)*S (q^b)=(q:ℤ)*P (q^b)*S (p^i)): b< i:=by
  have hd: (q:ℤ)^(b+1)∣(p:ℤ)^(i+1)*((i:ℤ)+1)*S (q^b):=by
    rw [P_pp hp,P_pp hq] at he
    exact ⟨((b:ℤ)+1)*S (p^i),by rw [pow_succ,pow_succ];linarith only [he]⟩
  have hq':IsCoprime ((q:ℤ)^(b+1)) ((p:ℤ)^(i+1)):=
    ((Nat.coprime_primes hq hp).mpr h.symm).isCoprime.pow_left.pow_right
  have ht:=hq'.dvd_of_dvd_mul_left ((scoprime35 hq b (b+1)).dvd_of_dvd_mul_right hd)
  have hu:q^(b+1)≤ i+1:=Nat.le_of_dvd (by omega) (by exact_mod_cast ht)
  have hv:b+1<q^(b+1):=lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq.two_le _)
  omega

theorem align35 (hp:p.Prime) (hq:q.Prime) (h:p≠q)
    (hz:Same35 (p^i*q^j) (p^a*q^b)) :i≤a:=by
  by_contra! hi
  have h0:=(Nat.coprime_primes hp hq).mpr h
  have hc:=cross35 hp (h0.pow_right j) (h0.pow_right b) hz
  have ht:= drive_pos35 hp (h0.pow_right j) (h0.pow_right b) hz hi
    (Nat.pow_pos hq.pos) (Nat.pow_pos hq.pos)
  have hu:ult35 (q^j) (q^b)=q*drive35 (q^j) (q^b):=by
    unfold ult35 drive35
    linarith only [congrArg (fun t:ℤ=>t*F (q^b)) (rule35 hq j),congrArg (fun t:ℤ=>t*F (q^j)) (rule35 hq b)]
  rw [hu] at hc
  have he:(p:ℤ)*P (p^i)*S (q^b)=(q:ℤ)*P (q^b)*S (p^i):=by
    apply mul_right_cancel₀ ht.ne'
    linarith only [hc]
  exact (oppose35 hp hq h he).asymm (oppose35 hq hp h.symm he.symm)

theorem twin35 (hp:p.Prime) (hq:q.Prime) (h:p≠q)
    (hz:Same35 (p^i*q^j) (p^a*q^b)) :i=a ∧ j=b:=by
  have h1:=le_antisymm (align35 hp hq h hz) (align35 hp hq h hz.symm)
  rw [mul_comm (p^i),mul_comm (p^a)] at hz
  exact ⟨h1,le_antisymm (align35 hq hp h.symm hz) (align35 hq hp h.symm hz.symm)⟩

end
#print axioms oppose35
#print axioms align35
#print axioms twin35

/-! ### Intersect -/
section
set_option maxHeartbeats 3200000

variable {p q r i j a b x y z:ℕ}

theorem cancel35 (h:0<x) (hu:x.Coprime y) (ht:x.Coprime z)
    (hz:Same35 (x*y) (x*z)) :Same35 y z:=by
  obtain ⟨hf,hs⟩:=hz
  rw [F_mul hu,F_mul ht,P_mul ht,P_mul hu] at hf
  rw [S_mul hu,S_mul ht,P_mul ht,P_mul hu] at hs
  constructor
  · apply mul_left_cancel₀ (mul_pos (posF35 h) (posPS35 h).2).ne'
    linarith only [hf]
  · apply mul_left_cancel₀ (mul_pos (posPS35 h).1 (posPS35 h).2).ne'
    linarith only [hs]

theorem one_same35 (hp:p.Prime) (hq:q.Prime) (h:p≠q) (hz:Same35 (p^i) (q^b)):i=0:=by
  have hu:Same35 (p^i*q^0) (p^0*q^b):=by simpa using hz
  exact (twin35 hp hq h hu).1

theorem mutual35 (w:Pair35 p q i j) (v:Pair35 p r a b) (h:q≠r)
    (hz:Same35 (p^i*q^j) (p^a*r^b)):q^j*r^b∣fee35 i a j b:=by
  have hc:=(Nat.coprime_primes w.hq v.hq).mpr h
  have hq:=common35 w.swap (by rw [mul_comm (q^j)];exact hz)
    ((((Nat.coprime_primes w.hq w.hp).mpr w.ne.symm).pow_right a).mul_right (hc.pow_right b))
  have hr:=common35 v.swap (by rw [mul_comm (r^b)];exact hz.symm)
    ((((Nat.coprime_primes v.hq v.hp).mpr v.ne.symm).pow_right i).mul_right (hc.symm.pow_right j))
  rw [tau35 v] at hq
  rw [tau35 w] at hr
  apply ((hc.pow_left j).pow_right b).mul_dvd_of_dvd_of_dvd
  · unfold fee35
    convert dvd_mul_of_dvd_left hq (j+1) using 1 <;>ac_rfl
  · unfold fee35
    convert dvd_mul_of_dvd_left hr (b+1) using 1 <;>ac_rfl

theorem apart35 {m l:ℕ} (h0:m≤q) (h1:m≤r) (h2:l≤max q r) :
    min (m^j*l^b) (l^j*m^b)≤q^j*r^b:=by
  rcases le_total q r with h3|h3
  · rw [max_eq_right h3] at h2
    exact (min_le_left _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_left h0 _) (Nat.pow_le_pow_left h2 _))
  rw [max_eq_left h3] at h2
  exact (min_le_right _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_left h1 _))

theorem shared_low35 (w:Pair35 p q i j) (v:Pair35 p r a b) (h:q≠r)
    (hz:Same35 (p^i*q^j) (p^a*r^b)):i≤a:=by
  by_contra! hi
  have hd:=mutual35 w v h hz
  have hp:0<fee35 i a j b:=by unfold fee35;positivity
  have hh:=pivot35 w v hz hi
  have oq:=w.swap.op
  have or':=v.swap.op
  have op:=w.op
  have ht:=trim35_max ((oq.pow:Odd (q^j)).mul or'.pow) hp hd
  obtain ⟨hi',hj',hb'⟩:=scales35 w.po w.qo v.qo hi (Nat.le_of_dvd hp hd) hh
  have h00:=checked35
  unfold ticket35 at h00
  have h01:=box35_ok h00 w.hi hi'
  have h02:=box35_ok h01 v.hi (by omega)
  have h03:=box35_ok h02 w.hj hj'
  have hg:=box35_ok h03 v.hj hb'
  unfold cut35 at hg
  dsimp only at hg
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hg
  have ht':p^(i+1)<4*(b+1)^2*trim35 (fee35 i a j b):=hh.trans_le (Nat.mul_le_mul_left _ ht)
  have hoq:=Nat.odd_iff.mp oq
  have hor:=Nat.odd_iff.mp or'
  have hop:=Nat.odd_iff.mp op
  have hq:=w.qo
  have hr:=v.qo
  have hp':=w.po
  by_cases h3:p=3
  · have h4:=w.ne
    have h5:=v.ne
    have h6:=apart35 (j:=j) (b:=b) (q:=q) (r:=r) (by omega:5≤q) (by omega:5≤r) (by omega:7≤max q r)
    have hn:=hg.1
    rw [h3] at ht'
    omega
  have hu:=Nat.pow_le_pow_left (show 5≤p by omega) (i+1)
  have h6:=apart35 (j:=j) (b:=b) hq hr (by omega:5≤max q r)
  have hn:=hg.2
  omega

theorem shared35 (w:Pair35 p q i j) (v:Pair35 p r a b) (h:q≠r)
    (hz:Same35 (p^i*q^j) (p^a*r^b)):False:=by
  have h0:=le_antisymm (shared_low35 w v h hz) (shared_low35 v w h.symm hz.symm)
  subst a
  have ht:=cancel35 (Nat.pow_pos w.hp.pos) w.cp v.cp hz
  exact w.hj.ne' (one_same35 w.hq v.hq h ht)

end
#print axioms cancel35
#print axioms one_same35
#print axioms mutual35
#print axioms apart35
#print axioms shared_low35
#print axioms shared35

/-! ### Disjoint -/
section
set_option maxHeartbeats 3200000

variable {p q r s i j a b z:ℕ}

theorem sqtau35 (hp:3≤p) (hi:0< i):p*(i+1)^2≤4*p^i:=by
  induction i,hi using Nat.le_induction with
  | base=>rw [pow_one];ring_nf;exact le_rfl
  | succ i h ih=>
    rw [pow_succ p]
    have h1:(i+1+1)^2≤3*(i+1)^2:=by nlinarith [show 1≤ i by omega]
    calc
      _ ≤ p*(p*(i+1)^2):=Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ hp))
      _ ≤ p*(4*p^i):=by rw [←mul_assoc]; nlinarith [Nat.mul_le_mul_left p ih]
      _ = _:=by ring

theorem pair_tau35 (w:Pair35 p q i j):p*q*((p^i*q^j).divisors.card)^2≤16*(p^i*q^j):=by
  rw [tau35 w]
  calc
    _ = p*(i+1)^2*(q*(j+1)^2):=by ring
    _ ≤ 4*p^i*(4*q^j):=Nat.mul_le_mul (sqtau35 w.po w.hi) (sqtau35 w.qo w.hj)
    _ = _:=by ring

theorem base_pair35 (w:Pair35 p q i j):15≤p*q:=by
  have hp:=w.po
  have hq:=w.qo
  have h:=w.ne
  have ho:=Nat.odd_iff.mp w.op
  have ht:=Nat.odd_iff.mp w.swap.op
  rcases le_total p q with h0|h0
  · exact Nat.mul_le_mul hp (by omega:5≤q)
  exact Nat.mul_le_mul (by omega:5≤p) hq

theorem no_three35 (w:Pair35 p q i j) (h:p≠3) (h':q≠3):25≤p*q:=by
  have hp:=w.po
  have hq:=w.qo
  have ho:=Nat.odd_iff.mp w.op
  have ht:=Nat.odd_iff.mp w.swap.op
  exact Nat.mul_le_mul (by omega:5≤p) (by omega:5≤q)

theorem both_cost35 (w:Pair35 p q i j) (hz:Same35 (p^i*q^j) z)
    (hc:p.Coprime z) (hd:q.Coprime z) (h:0<z):
    p^i*q^j≤(p^i*q^j).divisors.card*z.divisors.card:=by
  rw [tau35 w]
  have ht:0<z.divisors.card:=by
    have hu:=(posPS35 h).2
    unfold P at hu
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at hu
    omega
  apply Nat.le_of_dvd (by positivity)
  apply w.cp.mul_dvd_of_dvd_of_dvd
  · rw [mul_assoc];exact dvd_mul_of_dvd_right (common35 w hz hc) _
  rw [mul_comm (i+1),mul_assoc]
  exact dvd_mul_of_dvd_right (common35 w.swap (by rw [mul_comm (q^j)];exact hz) hd) _

theorem pair_disjoint35 (w:Pair35 p q i j) (v:Pair35 r s a b)
    (hz:Same35 (p^i*q^j) (r^a*s^b)) (hpr:p≠r) (hps:p≠s) (hqr:q≠r) (hqs:q≠s):False:=by
  have h1:=(Nat.coprime_primes w.hp v.hp).mpr hpr
  have h2:=(Nat.coprime_primes w.hp v.hq).mpr hps
  have h3:=(Nat.coprime_primes w.hq v.hp).mpr hqr
  have h4:=(Nat.coprime_primes w.hq v.hq).mpr hqs
  have hy:0<p^i*q^j:=Nat.mul_pos (Nat.pow_pos w.hp.pos) (Nat.pow_pos w.hq.pos)
  have ht:0<r^a*s^b:=Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.pow_pos v.hq.pos)
  have hd:=Nat.mul_le_mul
    (both_cost35 w hz ((h1.pow_right _).mul_right (h2.pow_right _)) ((h3.pow_right _).mul_right (h4.pow_right _)) ht)
    (both_cost35 v hz.symm ((h1.symm.pow_right _).mul_right (h3.symm.pow_right _)) ((h2.symm.pow_right _).mul_right (h4.symm.pow_right _)) hy)
  have hu:p*q*(r*s)≤256:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy ht)
    exact (Nat.mul_le_mul_left _ hd).trans (by
      convert Nat.mul_le_mul (pair_tau35 w) (pair_tau35 v) using 1 <;>first | rfl | ring)
  have hu':375≤p*q*(r*s):=by
    by_cases h:p=3∨q=3
    · exact Nat.mul_le_mul (base_pair35 w) (no_three35 v (by omega) (by omega))
    exact Nat.mul_le_mul (no_three35 w (by omega) (by omega)) (base_pair35 v)
  omega

theorem one_disjoint35 (w:Pair35 p q i j) (hr:r.Prime) (hr':3≤r) (ha:0<a)
    (hz:Same35 (p^i*q^j) (r^a)) (hpr:p≠r) (hqr:q≠r):False:=by
  have h1:=(Nat.coprime_primes w.hp hr).mpr hpr
  have h2:=(Nat.coprime_primes w.hq hr).mpr hqr
  have hy:0<p^i*q^j:=Nat.mul_pos (Nat.pow_pos w.hp.pos) (Nat.pow_pos w.hq.pos)
  have ht:0<r^a:=Nat.pow_pos hr.pos
  have hd:=both_cost35 w hz (h1.pow_right _) (h2.pow_right _) ht
  rw [←ArithmeticFunction.sigma_zero_apply (r^a),ArithmeticFunction.sigma_zero_apply_prime_pow hr] at hd
  have hu:r^a∣(p^i*q^j).divisors.card:=by
    have hh:(r:ℤ)^a ∣ F (r^a)*P (p^i*q^j):=by
      rw [←hz.f,P_pp hr];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hh':=(fcoprime35 hr a a).dvd_of_dvd_mul_left hh
    unfold P at hh'
    exact (((h1.symm.pow_right i).mul_right (h2.symm.pow_right j)).pow_left a).dvd_of_dvd_mul_left
      (by exact_mod_cast hh')
  have hc:0<(p^i*q^j).divisors.card:=by rw [tau35 w];positivity
  have hv:=Nat.le_of_dvd hc hu
  have hh:p*q*r≤64:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy ht)
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (hv.trans (Nat.le_mul_of_pos_right _ (by omega:0<a+1))))).trans
      (by convert Nat.mul_le_mul (pair_tau35 w) (sqtau35 hr' ha) using 1 <;>first | rfl | ring)
  by_cases h:r=3
  · have :=Nat.mul_le_mul (no_three35 w (by omega) (by omega)) hr'
    omega
  have ho:=hr.eq_two_or_odd
  have :=Nat.mul_le_mul (base_pair35 w) (show 5≤r by omega)
  omega

end
#print axioms sqtau35
#print axioms pair_tau35
#print axioms base_pair35
#print axioms no_three35
#print axioms both_cost35
#print axioms pair_disjoint35
#print axioms one_disjoint35

/-! ### Inj -/
section
set_option maxHeartbeats 3200000

theorem support_pos35 {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h
theorem one_block35 {x : ℕ} (hx : 1<x) (hs : x.primeFactors.card ≤ 1) :
    ∃ p e : ℕ, p.Prime ∧ x=p^(e+1) := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hx
  have hcard := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show x.primeFactors.card=1 by omega)
  have hpq : p=q := by simpa [hq] using hp
  have he := support_pos35 hp
  obtain ⟨e,heq⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  refine ⟨p,e,(Nat.mem_primeFactors.mp hp).1,?_⟩
  calc
    x = ∏ r ∈ x.primeFactors, r^(x.factorization r) :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = p^(e+1) := by rw [hq, Finset.prod_singleton, ← hpq, heq]

variable {p q r s i j a b z y:ℕ}

theorem odd_base35 (hp:p.Prime) (h:Odd y) (hd:p∣y):3≤p:=by
  have hu:=hp.two_le
  by_contra! ht
  have h' :p=2:=by omega
  rw [h'] at hd
  have hf:=Nat.mod_eq_zero_of_dvd hd
  have hn:=Nat.odd_iff.mp h
  omega

theorem class35 (h:Odd y) (hw:y.primeFactors.card≤2) :
    y=1 ∨ (∃ p i:ℕ,p.Prime ∧ 3≤p ∧ 0< i ∧ y=p^i) ∨
      (∃ p q i j:ℕ, Pair35 p q i j ∧ y=p^i*q^j):=by
  induction y using Nat.recOnPosPrimePosCoprime with
  | zero=>simp at h
  | one=>exact Or.inl rfl
  | prime_pow p i hp hi=>
    exact Or.inr (Or.inl ⟨p,i,hp,odd_base35 hp h (dvd_pow_self _ hi.ne'),hi,rfl⟩)
  | coprime x y hx hy hc _ _=>
    rw [Nat.primeFactors_mul (by omega:x≠0) (by omega:y≠0),
      Finset.card_union_of_disjoint hc.disjoint_primeFactors] at hw
    have:=Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have:=Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨p,e,hp,rfl⟩:=one_block35 hx (by omega)
    obtain ⟨q,f,hq,rfl⟩:=one_block35 hy (by omega)
    have hne:p≠q:=by
      intro he
      subst q
      have hnot:=Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show p∈(p^(e+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
    have hp':=odd_base35 hp h (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
    have hq':=odd_base35 hq h (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
    exact Or.inr (Or.inr ⟨p,q,e+1,f+1,⟨hp,hq,hp',hq',hne,by omega,by omega⟩,rfl⟩)

theorem aligned35 (w:Pair35 p q i j) (v:Pair35 p r a b)
    (hz:Same35 (p^i*q^j) (p^a*r^b)):p^i*q^j=p^a*r^b:=by
  by_cases h:q=r
  · subst r
    obtain ⟨rfl,rfl⟩:=twin35 w.hp w.hq w.ne hz
    rfl
  exact (shared35 w v h hz).elim

theorem pair_inj35 (w:Pair35 p q i j) (v:Pair35 r s a b)
    (hz:Same35 (p^i*q^j) (r^a*s^b)):p^i*q^j=r^a*s^b:=by
  by_cases h:p=r
  · subst r;exact aligned35 w v hz
  by_cases h':p=s
  · subst s;rw [mul_comm (r^a)] at hz ⊢;exact aligned35 w v.swap hz
  by_cases hh:q=r
  · subst r;rw [mul_comm (p^i)] at hz ⊢;exact aligned35 w.swap v hz
  by_cases hh':q=s
  · subst s;rw [mul_comm (p^i),mul_comm (r^a)] at hz ⊢;exact aligned35 w.swap v.swap hz
  exact (pair_disjoint35 w v hz h h' hh hh').elim

theorem pair_one35 (w:Pair35 p q i j) (hr:r.Prime) (hr':3≤r) (ha:0<a)
    (hz:Same35 (p^i*q^j) (r^a)):False:=by
  by_cases h:p=r
  · subst r
    have ht:Same35 (p^i*q^j) (p^a*q^0):=by simpa using hz
    exact w.hj.ne' (twin35 w.hp w.hq w.ne ht).2
  by_cases h':q=r
  · subst r
    have ht:Same35 (p^i*q^j) (p^0*q^a):=by simpa using hz
    exact w.hi.ne' (twin35 w.hp w.hq w.ne ht).1
  exact one_disjoint35 w hr hr' ha hz h h'

theorem unit35 (h:Odd y) (hz:Same35 y 1):y=1:=by
  have hp:=h.pos
  by_contra hn
  have hf:=hz.f
  simp only [show F 1=1 by simp [F,P], show P 1=1 by simp [P],mul_one,one_mul] at hf
  have h0:=H_pos (show 1<y by omega)
  unfold H at h0
  omega

theorem injective35 (hy:Odd y) (hz:Odd z) (hw:y.primeFactors.card≤2) (hv:z.primeFactors.card≤2)
    (he:Same35 y z):y=z:=by
  rcases class35 hy hw with rfl|⟨p,i,hp,hp',hi,rfl⟩|⟨p,q,i,j,w,rfl⟩
  · exact (unit35 hz he.symm).symm
  · rcases class35 hz hv with rfl|⟨r,a,hr,hr',ha,rfl⟩|⟨r,s,a,b,v,rfl⟩
    · exact unit35 hy he
    · by_cases h:p=r
      · subst r
        have hu:Same35 (p^i*2^0) (p^a*2^0):=by simpa using he
        rw [(twin35 hp Nat.prime_two (by omega) hu).1]
      exact (hi.ne' (one_same35 hp hr h he)).elim
    exact (pair_one35 v hp hp' hi he.symm).elim
  rcases class35 hz hv with rfl|⟨r,a,hr,hr',ha,rfl⟩|⟨r,s,a,b,v,rfl⟩
  · exact unit35 hy he
  · exact (pair_one35 w hr hr' ha he).elim
  exact pair_inj35 w v he

end
#print axioms support_pos35
#print axioms one_block35
#print axioms odd_base35
#print axioms class35
#print axioms aligned35
#print axioms pair_inj35
#print axioms pair_one35
#print axioms unit35
#print axioms injective35

/-! ### Recover -/
section
set_option maxHeartbeats 3200000

variable {x y z:ℕ}

theorem solution35 (hx:0<x) (hy:0<y) (hxy:x.Coprime y) (ha:a (x*y)=S (x*y)) :
    F x*F y+S x*S y=2*P x*P y:=by
  have hd:=D_eq (Nat.mul_pos hx hy)
  have hd0:D (x*y)=0:=sub_eq_zero.mpr ha
  rw [hd0,F_mul hxy,S_mul hxy,P_mul hxy] at hd
  linarith only [hd]

theorem shift35 (hx:0<x) (hy:0<y) (hz:0<z) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z)) :
    F x*(F y*P z-F z*P y)=S x*(S z*P y-S y*P z):=by
  linarith only [congrArg (fun t:ℤ=>t*P z) (solution35 hx hy hxy ha),
    congrArg (fun t:ℤ=>t*P y) (solution35 hx hz hxz hb)]

theorem half_gap35 (hx:0<x) (hy:0<y) (hz:0<z) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z))
    (hS:S x*(P y*P z)≤F x) :F y*P z≤F z*P y:=by
  by_contra! h
  have he:=shift35 hx hy hz hxy hxz ha hb
  have hh:(1:ℤ)≤F y*P z-F z*P y:=by omega
  have hu:=mul_le_mul_of_nonneg_left hh (posF35 hx).le
  rw [mul_one,he] at hu
  have hv:S z*P y-S y*P z<P y*P z:=by
    refine (sub_lt_self _ (mul_pos (posPS35 hy).1 (posPS35 hz).2)).trans_le ?_
    rw [mul_comm (S z)]
    exact mul_le_mul_of_nonneg_left (S_le_P _) (posPS35 hy).2.le
  exact (mul_lt_mul_of_pos_left hv (posPS35 hx).1).not_ge (hS.trans hu)

theorem identify35 (hx:0<x) (hy:0<y) (hz:0<z) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z))
    (hS:S x*(P y*P z)≤F x) :Same35 y z:=by
  have hf:=le_antisymm (half_gap35 hx hy hz hxy hxz ha hb hS)
    (half_gap35 hx hz hy hxz hxy hb ha (by rw [mul_comm (P z)];exact hS))
  refine ⟨hf,?_⟩
  have he:=shift35 hx hy hz hxy hxz ha hb
  rw [hf,sub_self,mul_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (posPS35 hx).1.ne')).symm

theorem recover_pair35 (hx:0<x) (hy:Odd y) (hz:Odd z)
    (hw:y.primeFactors.card≤2) (hv:z.primeFactors.card≤2) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z))
    (hS:S x*(P y*P z)≤F x) : y=z:=
  injective35 hy hz hw hv (identify35 hx hy.pos hz.pos hxy hxz ha hb hS)

theorem unique_pair35 (hx:0<x) (hy:Odd y) (hz:Odd z)
    (hw:y.primeFactors.card≤2) (hv:z.primeFactors.card≤2) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z))
    (hS:S x*(P y)^2≤F x) (hT:S x*(P z)^2≤F x) : y=z:=by
  apply recover_pair35 hx hy hz hw hv hxy hxz ha hb
  rcases le_total (P y) (P z) with h|h
  · rw [sq] at hT
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (posPS35 hz.pos).2.le) (posPS35 hx).1.le).trans hT
  rw [sq] at hS
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (posPS35 hy.pos).2.le) (posPS35 hx).1.le).trans hS

end
#print axioms solution35
#print axioms shift35
#print axioms half_gap35
#print axioms identify35
#print axioms recover_pair35
#print axioms unique_pair35

/-! ### Height -/
section
set_option maxHeartbeats 3200000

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
    have s := (posPS35 (show 0<y by omega)).1
    have hi := mul_le_mul (ix (by omega)) (iy (by omega))
      (show 0 ≤ S y * P y^2 by positivity) (show 0 ≤ (x:ℤ)*F x^2 by positivity)
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi]

theorem tau_floor6 {n : ℕ} (hn : 0<n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by omega)
    (fun p hp => by have := support_pos35 hp;omega)


variable {x y z:ℕ}

theorem base_ratio35 (hx:0<x) (hy:0<y) (hxy:x.Coprime y)
    (ha:a (x*y)=S (x*y)) :S x*x.divisors.card<2*F x:=by
  have hw:=solution35 hx hy hxy ha
  obtain ⟨sy,py⟩:=posPS35 hy
  obtain ⟨sx,px⟩:=posPS35 hx
  have fx:=posF35 hx
  have hf:F x<2*P x:=by
    apply lt_of_mul_lt_mul_right _ py.le
    linarith only [hw,mul_pos sx sy,mul_le_mul_of_nonneg_left (P_le_F hy) fx.le]
  have hs:=(abundancy_square5 hx).trans_lt
    (mul_lt_mul_of_pos_left (show F x^2<2*P x*F x by rw [sq];exact mul_lt_mul_of_pos_right hf fx)
      (show (0:ℤ)<x by exact_mod_cast hx))
  apply lt_of_mul_lt_mul_right _ (mul_pos (by exact_mod_cast hx : (0:ℤ)<x) px).le
  unfold P at hs ⊢
  linarith only [hs]

theorem sharp_gap35 (hx:0<x) (hy:Odd y) (hz:Odd z) (h0:y≠z)
    (hw:y.primeFactors.card≤2) (hv:z.primeFactors.card≤2) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z)) :
    (x.divisors.card:ℤ)<2*|S z*P y-S y*P z|:=by
  have he:=shift35 hx hy.pos hz.pos hxy hxz ha hb
  have hs:=(posPS35 hx).1
  have hn:F y*P z-F z*P y≠0:=by
    intro h
    rw [h,mul_zero] at he
    exact h0 (injective35 hy hz hw hv ⟨sub_eq_zero.mp h,
      (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hs.ne')).symm⟩)
  have ht:=(posF35 hx)
  have h1:(1:ℤ)≤|F y*P z-F z*P y|:=by have hh:=abs_pos.mpr hn;omega
  have h2:=mul_le_mul_of_nonneg_left h1 ht.le
  rw [mul_one,←abs_of_pos ht,←abs_mul,he,abs_mul,abs_of_pos hs,abs_of_pos ht] at h2
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [h2,base_ratio35 hx hy.pos hxy ha]

theorem collision35 (hx:0<x) (hy:Odd y) (hz:Odd z) (h0:y≠z)
    (hw:y.primeFactors.card≤2) (hv:z.primeFactors.card≤2) (hxy:x.Coprime y) (hxz:x.Coprime z)
    (ha:a (x*y)=S (x*y)) (hb:a (x*z)=S (x*z)) :
    (2:ℤ)^x.primeFactors.card≤(x.divisors.card:ℤ) ∧ (x.divisors.card:ℤ)<2*(P y*P z):=by
  have h1:F x<S x*(P y*P z):=by
    exact lt_of_not_ge (fun h=>h0 (recover_pair35 hx hy hz hw hv hxy hxz ha hb h))
  constructor
  · exact_mod_cast tau_floor6 hx
  apply lt_of_mul_lt_mul_left _ (posPS35 hx).1.le
  linarith only [h1,base_ratio35 hx hy.pos hxy ha]

end
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms tau_floor6
#print axioms base_ratio35
#print axioms sharp_gap35
#print axioms collision35

end OeisA245212
