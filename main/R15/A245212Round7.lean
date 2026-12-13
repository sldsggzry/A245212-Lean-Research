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

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 2200000


/-! ## Round 3. Keeping three binary digits of the odd units

For each p^e, write t = floor(e/2) and G = 1 + p² + ... + p^(2t).
The unit calculation below does not lose precision when t+1 is even.
The modulus in each local congruence includes the full power of 2 in t+1.
-/

/-- The geometric sum on even exponents. -/
def G (p t : ℕ) : ℤ := ∑ j ∈ Finset.range (t+1), (p:ℤ)^(2*j)

theorem G_step (p t : ℕ) : G p (t+1) = G p t + (p:ℤ)^(2*t+2) := by
  unfold G
  rw [Finset.sum_range_succ, show 2*(t+1) = 2*t+2 by omega]

theorem G_odd {p : ℕ} (hp : p.Prime) (t : ℕ) :
    S (p^(2*t+1)) = ((p:ℤ)+1)*G p t := by
  induction t with
  | zero =>
    have h := S_step hp 0
    norm_num [show S 1 = 1 by simp [S]] at h
    simp [G, h, add_comm]
  | succ t ih =>
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega, S_step hp, S_step hp, ih,
      G_step, show 2*t+1+1=2*t+2 by omega, pow_succ (p:ℤ) (2*t+2)]
    ring

theorem G_double {p : ℕ} (hp : p.Prime) (t : ℕ) :
    G p (2*t+1) = (1+(p:ℤ)^(2*t+2))*G p t := by
  apply mul_left_cancel₀ (show (p:ℤ)+1 ≠ 0 by positivity)
  rw [← G_odd hp, S_double hp, G_odd hp]
  ring

theorem odd_sq_eight {x : ℤ} (hx : Odd x) : ∃ z : ℤ, x^2 = 1 + 8*z := by
  obtain ⟨a,rfl⟩ := hx
  rcases Int.even_or_odd a with ⟨b,hb⟩|⟨b,hb⟩
  · exact ⟨b*(2*b+1),by rw [hb]; ring⟩
  · exact ⟨(b+1)*(2*b+1),by rw [hb]; ring⟩

theorem even_pow_eight {p : ℕ} (ho : Odd p) (t : ℕ) :
    ∃ z : ℤ, (p:ℤ)^(2*t) = 1 + 8*z := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  rw [mul_comm, pow_mul]
  exact odd_sq_eight op.pow

/-- The base residues, without cancellation of any common power of two. -/
theorem local_raw {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (∃ z : ℤ, G p t = (t:ℤ)+1 + 8*z) ∧
    (∃ z : ℤ, F (p^(2*t+1)) = G p t * (((p:ℤ)+1)*((t:ℤ)+1)+p) + 8*z) := by
  induction t with
  | zero =>
    have h := F_step hp 0
    rw [P_pp hp] at h
    norm_num [show F 1 = 1 by simp [F,P]] at h
    constructor
    · exact ⟨0, by simp [G]⟩
    · exact ⟨0, by simp [G,h]; ring⟩
  | succ t ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    obtain ⟨c,hc⟩ := even_pow_eight ho (t+1)
    rw [show 2*(t+1)=2*t+2 by omega] at hc
    constructor
    · exact ⟨a+c,by rw [G_step,ha,hc]; push_cast; ring⟩
    refine ⟨b+((p:ℤ)+1)*(((t:ℤ)+1)*c-a),?_⟩
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega, F_step hp, F_step hp,
      hb, P_pp hp, P_pp hp, G_step, ha, show 2*t+1+1=2*t+2 by omega,
      pow_succ (p:ℤ) (2*t+2), hc]
    push_cast
    ring

/-- Doubling the block length gains a bit of absolute precision too. -/
theorem local_lift {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (∃ z : ℤ, G p t = (t:ℤ)+1 + 4*2^v (t+1)*z) ∧
    (∃ z : ℤ, F (p^(2*t+1)) = G p t * (((p:ℤ)+1)*((t:ℤ)+1)+p) +
      8*2^v (t+1)*z) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases Nat.even_or_odd t with ht|ht
    · have hx : Odd (t+1) := by obtain ⟨u,rfl⟩ := ht; rw [Nat.odd_iff]; omega
      rw [(v_zero_iff (by omega : 0 < t+1)).mpr hx]
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := local_raw hp ho t
      exact ⟨⟨2*a,by rw [ha];ring⟩,⟨b,by rw [hb];ring⟩⟩
    obtain ⟨u,rfl⟩ := ht
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih u (by omega)
    obtain ⟨c,hc⟩ := even_pow_eight ho (u+1)
    rw [show 2*(u+1)=2*u+2 by omega] at hc
    obtain ⟨d,_,hd⟩ := Exact2.nat (by omega : 0 < u+1)
    push_cast at hd
    obtain ⟨j,hj⟩ := (show Even ((p:ℤ)+1) by rw [Int.even_iff]; rw [Nat.odd_iff] at ho;omega)
    rw [show 2*u+1+1=2*(u+1) by omega, v_twice (by omega), pow_succ (2:ℤ) (v (u+1)),
        G_double hp, F_double_odd hp, G_odd hp, hb, hc]
    constructor
    · refine ⟨(1+4*c)*a+c*d,?_⟩
      push_cast
      rw [ha]
      linarith only [congrArg (fun z : ℤ => c*z) hd]
    · refine ⟨(1+4*c)*b + c*d*j*G p u,?_⟩
      push_cast
      rw [hj]
      linarith only [congrArg (fun z : ℤ => c*G p u*j*z) hd]

/-- Even exponents have the particularly simple ratio F/S = G modulo
    eight after removal of the common dyadic scale on the two sides. -/
theorem local_even_lift {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    ∃ z : ℤ, F (p^(2*t)) = S (p^(2*t)) * G p t + 8*2^v (t+1)*z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := local_lift hp ho t
  obtain ⟨c,hc⟩ := even_pow_eight ho t
  obtain ⟨d,_,hd⟩ := Exact2.nat (by omega : 0 < t+1)
  push_cast at hd
  obtain ⟨j,hj⟩ := (show Even ((p:ℤ)+1) by rw [Int.even_iff]; rw [Nat.odd_iff] at ho;omega)
  have hs := G_odd hp t
  rw [S_step hp, pow_succ, hc] at hs
  rw [F_step hp, P_pp hp, pow_succ, hc] at hb
  push_cast at hb
  refine ⟨b-j*G p t*a - (d+4*a)*(p:ℤ)*c + a*(1+8*c)*p, ?_⟩
  have hg : G p t = 2^v (t+1)*(d+4*a) := by rw [ha,hd]; ring
  linarith only [hb, congrArg (fun z : ℤ => z*G p t) hs,
     congrArg (fun z : ℤ => z*((p:ℤ)+1)*G p t) ha,
     congrArg (fun z : ℤ => z*2*(1+8*c)*(p:ℤ)) ha,
     congrArg (fun z : ℤ => z*8*c*(p:ℤ)) hg,
     congrArg (fun z : ℤ => z*G p t*(4*2^v (t+1)*a)) hj]

def SupportProd (g : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∏ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportProd.mul (g : ℕ → ℕ → ℤ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportProd g (x*y) = SupportProd g x * SupportProd g y := by
  unfold SupportProd
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem SupportProd.pp (g : ℕ → ℕ → ℤ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportProd g (p^e) = g p e := by
  simp only [SupportProd, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.prod_singleton, Finsupp.single_eq_same]

/-- F/S is represented by X/Y, to three bits of *relative* precision.
    The formulas keep all odd-exponent factors of the denominator. -/
def X := SupportProd (fun p e =>
  if e%2 = 0 then G p (e/2) else ((p:ℤ)+1)*((↑(e/2):ℤ)+1)+p)
def Y := SupportProd (fun p e => if e%2 = 0 then 1 else (p:ℤ)+1)

def Close8 (x y : ℤ) (i : ℕ) : Prop :=
  Exact2 x i ∧ ∃ z : ℤ, x = y + 8*2^i*z

theorem Close8.mul {x y a b : ℤ} {i j : ℕ} (h : Close8 x y i) (g : Close8 a b j) :
    Close8 (x*a) (y*b) (i+j) := by
  obtain ⟨hx,z,hz⟩ := h
  obtain ⟨ha,w,hw⟩ := g
  refine ⟨hx.mul ha,?_⟩
  obtain ⟨u,_,hu⟩ := hx
  obtain ⟨v',_,hv⟩ := ha
  refine ⟨u*w+v'*z-8*z*w,?_⟩
  rw [show y = x-8*2^i*z by omega, show b = a-8*2^j*w by omega,hu,hv,pow_add]
  ring

theorem prime_ratio {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) :
    Exact2 (Y (p^e)) (R (p^e)+B (p^e)) ∧
    Close8 (F (p^e)*Y (p^e)) (S (p^e)*X (p^e)) (U (p^e)+W (p^e)+(R (p^e)+B (p^e))) := by
  have fy := (prime_orders hp ho he).2.1
  suffices h : Exact2 (Y (p^e)) (R (p^e)+B (p^e)) ∧
      ∃ z : ℤ, F (p^e)*Y (p^e) = S (p^e)*X (p^e) + 8*2^(U (p^e)+W (p^e)+(R (p^e)+B (p^e)))*z
    from ⟨h.1, fy.mul h.1, h.2⟩
  simp only [U,R,B,W,Y,X,SupportSum.pp _ hp he,SupportProd.pp _ hp he]
  let t := e/2
  rcases Nat.mod_two_eq_zero_or_one e with h|h
  · have ht : e=2*t := by unfold t; omega
    simp only [h, zero_ne_one, ↓reduceIte, add_zero, zero_add, mul_one]
    refine ⟨Exact2.ofOdd (by decide),?_⟩
    change ∃ z : ℤ, F (p^e) = S (p^e)*G p t + 8*2^v (t+1)*z
    rw [ht]
    exact local_even_lift hp ho t
  · have ht : e=2*t+1 := by unfold t; omega
    have hpos : 0 < v (p+1) := by
      by_contra! hz
      have h' := (v_zero_iff (by omega : 0 < p+1)).mp (show v (p+1)=0 by omega)
      rw [Nat.odd_iff] at h' ho
      omega
    have op := Exact2.nat (show 0 < p+1 by omega)
    push_cast at op
    simp only [h, one_ne_zero, ↓reduceIte, add_zero,
      show 1+(v (p+1)-1)=v (p+1) by omega]
    refine ⟨op, ?_⟩
    obtain ⟨z,hz⟩ := (local_lift hp ho t).2
    obtain ⟨u,_,hu⟩ := op
    refine ⟨z*u,?_⟩
    change F (p^e)*((p:ℤ)+1)= S (p^e)*(((p:ℤ)+1)*((t:ℤ)+1)+p)+
      8*2^(v (t+1)+v (p+1))*(z*u)
    rw [ht,hz,G_odd hp,hu,pow_add]
    ring

theorem odd_ratio {m : ℕ} (hm : Odd m) :
    Exact2 (Y m) (R m+B m) ∧ Close8 (F m*Y m) (S m*X m) (U m+W m+(R m+B m)) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm; omega
  | one =>
    have h1 : Exact2 1 0 := Exact2.ofOdd (by decide)
    have hc : Close8 1 1 0 := ⟨h1,0,by ring⟩
    simp [U,W,R,B,SupportSum,X,Y,SupportProd,F,P,S,h1,hc]
  | prime_pow p e hp he =>
    have ho : Odd p := by
      by_contra! h
      exact Nat.not_even_iff_odd.mpr hm ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero he.ne')
    exact prime_ratio hp ho he
  | coprime a b ha hb hc ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp hm
    obtain ⟨ya,ca⟩ := ia oa
    obtain ⟨yb,cb⟩ := ib ob
    have h0 : 0 < a := by omega
    have h1 : 0 < b := by omega
    rw [F_mul hc, S_mul hc]
    unfold U R W B X Y at *
    simp only [SupportSum.mul _ h0 h1 hc, SupportProd.mul _ h0 h1 hc]
    constructor
    · convert ya.mul yb using 1; omega
    · convert ca.mul cb using 1 <;> ring

theorem odd_cancel_pow {s x q : ℤ} (os : Odd s) (i : ℕ) (h : s*x = 2^i*q) :
    ∃ u : ℤ, x=2^i*u ∧ s*u=q := by
  induction i generalizing x with
  | zero => exact ⟨x, by ring, by simpa using h⟩
  | succ i ih =>
    rw [pow_succ] at h
    have he : Even x := by
      by_contra! hh
      have h1 := os.mul (Int.not_even_iff_odd.mp hh)
      rw [h,show (2:ℤ)^i*2*q=2*(2^i*q) by ring, Int.odd_iff] at h1
      omega
    obtain ⟨b,hb⟩ := he
    rw [hb] at h
    obtain ⟨u,hu,hsu⟩ := ih (x:=b) (by linarith only [h])
    exact ⟨u, by rw [hb,hu,pow_succ];ring, hsu⟩

/-- The simpler product X has the exact expected order as well. -/
theorem ratio_units {m : ℕ} (hm : Odd m) :
    ∃ f s x y : ℤ, Odd f ∧ Odd s ∧ Odd x ∧ Odd y ∧
      F m = 2^(U m+W m)*f ∧ S m = 2^(U m+R m+B m)*s ∧
      X m = 2^W m*x ∧ Y m = 2^(R m+B m)*y ∧ ∃ z : ℤ, f*y = s*x + 8*z := by
  obtain ⟨_,⟨f,of',hf⟩,⟨s,os,hs⟩⟩ := odd_orders hm
  obtain ⟨⟨y,oy,hy⟩,_,z,hz⟩ := odd_ratio hm
  have hxy : s*X m = 2^W m*(f*y-8*z) := by
    apply mul_left_cancel₀ (show (2:ℤ)^(U m+R m+B m) ≠ 0 by positivity)
    rw [hf,hs,hy] at hz
    simp only [pow_add] at hz ⊢
    linarith only [hz]
  obtain ⟨x,hx,hsx⟩ := odd_cancel_pow os (W m) hxy
  have ox : Odd x := by
    by_contra! h
    have h1 := (Int.not_odd_iff_even.mp h).mul_left s
    have h2 := of'.mul oy
    rw [hsx, Int.even_iff] at h1
    rw [Int.odd_iff] at h2
    omega
  exact ⟨f,s,x,y,of',os,ox,oy,hf,hs,hx,hy,z,by omega⟩


/-! ## From the unique candidate equation to congruences on exponent patterns -/

/-- Unlike the minimum-of-three test, the identity here keeps the odd
    coefficients. It covers all three ties, including either tie with T. -/
theorem signed_units (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    ∃ x y f s p u z : ℤ, Odd x ∧ Odd y ∧ Odd f ∧ Odd s ∧ Odd p ∧ Odd u ∧
      X m = 2^W m*x ∧ Y m = 2^(R m+B m)*y ∧ ((k:ℤ)+1) = 2^v (k+1)*u ∧
      F m = 2^(U m+W m)*f ∧ S m = 2^(U m+R m+B m)*s ∧ P m = 2^(U m+R m)*p ∧
      f*y = s*x + 8*z ∧
      (2^(k+1)-1)*(2^(W m-R m)*f-2^B m*s) =
        2^T k*u*(2^(W m-R m)*f-p) := by
  obtain ⟨f,s,x,y,of',os,ox,oy,hf,hs,hx,hy,z,hz⟩ := ratio_units hm
  obtain ⟨p,op,hp⟩ := (odd_orders hm).1
  obtain ⟨u,ou,hu⟩ := Exact2.nat (by omega : 0 < k+1)
  push_cast at hu
  refine ⟨x,y,f,s,p,u,z,ox,oy,of',os,op,ou,hx,hy,hu,hf,hs,hp,hz,?_⟩
  have hd : D (2^k*m) = 0 := sub_eq_zero.mpr ha
  have hr := (order_constraints k hm ha).1
  rw [ray k hm, L, H, hf, hs, hp, hu, show U m+W m = U m+R m+(W m-R m) by omega,
      pow_add (2:ℤ) (U m+R m) (W m-R m), pow_add (2:ℤ) (U m+R m) (B m)] at hd
  apply mul_left_cancel₀ (show (2:ℤ)^(U m+R m) ≠ 0 by positivity)
  rw [T, pow_add (2:ℤ) (k+1)]
  linarith only [hd]

/-- For a tie of F and S (B<T), x,y are the odd units of the two products.
    Their difference is congruent to 2^(T-B)*c modulo eight. The coefficient
    c is odd exactly when B is positive. No division by an even residue. -/
theorem first_tie_lift (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (ht : B m < T k) :
    ∃ x y c z : ℤ, Odd x ∧ Odd y ∧ X m = 2^W m*x ∧ Y m = 2^W m*y ∧
      x-y = 2^(T k-B m)*c + 8*z ∧ (Odd c ↔ 0 < B m) := by
  have hw := (order_constraints k hm ha).2.2.1 ht
  obtain ⟨x,y,f,s,p,u,z,ox,oy,of',os,op,ou,hx,hy,_,_,_,_,hz,hd⟩ := signed_units k hm ha
  rw [show W m-R m=B m by omega, show T k=B m+(T k-B m) by omega,
      pow_add (2:ℤ) (B m) (T k-B m)] at hd
  have he : (2^(k+1)-1)*(f-s)=2^(T k-B m)*u*(2^B m*f-p) := by
    apply mul_left_cancel₀ (show (2:ℤ)^B m ≠ 0 by positivity)
    linarith only [hd]
  let a' : ℤ := 2^(k+1)-1
  have oa : Odd a' := ⟨2^k-1, by unfold a'; rw [pow_succ]; ring⟩
  have he' : (a'*s)*(x-y) = 2^(T k-B m)*u*(2^B m*f-p)*y - 8*z*a' := by
    change a'*(f-s)=_ at he
    linarith only [congrArg (fun i : ℤ => i*y) he, congrArg (fun i : ℤ => i*a') hz]
  obtain ⟨b,hb⟩ := odd_sq_eight (oa.mul os)
  refine ⟨x,y,(a'*s*u*y)*(2^B m*f-p),-z*a'*(a'*s)-b*(x-y),ox,oy,hx,by rwa [hw],?_,?_⟩
  · linarith only [congrArg (fun i : ℤ => i*(a'*s)) he',
      congrArg (fun i : ℤ => i*(x-y)) hb]
  · have om := ((oa.mul os).mul ou).mul oy
    by_cases h : B m=0
    · rw [h,pow_zero,one_mul]
      have ev : Even (f-p) := by
        rw [Int.even_iff]; rw [Int.odd_iff] at of' op;omega
      have h' := ev.mul_left (a'*s*u*y)
      rw [Int.even_iff] at h'
      rw [Int.odd_iff]
      omega
    · have ev := ((even_two : Even (2:ℤ)).pow_of_ne_zero h).mul_right f
      have od : Odd (2^B m*f-p) := by
        rw [Int.even_iff] at ev
        rw [Int.odd_iff] at op ⊢
        omega
      exact iff_of_true (om.mul od) (by omega)

/-- In the balanced case W=R, every exponent candidate passes this extra
    factor of four, including k=0. For k>0 the modulus gains another bit. -/
theorem tight_residue (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hw : W m=R m) :
    4*2^W m ∣ X m-Y m ∧ (0 < k → 8*2^W m ∣ X m-Y m) := by
  have hb := (order_constraints k hm ha).2.1.mp hw
  obtain ⟨x,y,c,z,_,_,hx,hy,he,hc⟩ := first_tie_lift k hm ha
    (show B m < T k by unfold T; omega)
  rw [hb,Nat.sub_zero] at he
  have ev := Int.not_odd_iff_even.mp (show ¬Odd c by rw [hc]; omega)
  obtain ⟨a,ha'⟩ := ev
  have h1 : 1 ≤ T k := by unfold T; omega
  constructor
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h1
    rw [hj,pow_add,ha'] at he
    refine ⟨2^j*a+2*z,?_⟩
    rw [hx,hy]
    linarith only [congrArg (fun q : ℤ => q*2^W m) he]
  · intro hk
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ T k by unfold T; omega)
    rw [hj,pow_add,ha'] at he
    refine ⟨2^j*a+z,?_⟩
    rw [hx,hy]
    linarith only [congrArg (fun q : ℤ => q*2^W m) he]


/-! ### Fourth powers: a second independent exponent restriction -/

/-- An odd part u⁴ has F-S divisible by eight at a solution, including k=0.
    The k=0 case needs the parity of the fourth root from Round 2. -/
theorem fourth_L_eight (k : ℕ) {u : ℕ} (ho : Odd u)
    (ha : a (2^k*u^4) = (σ 1 (2^k*u^4) : ℤ)) : (8:ℤ) ∣ L (u^4) := by
  have hd : D (2^k*u^4) = 0 := sub_eq_zero.mpr ha
  rw [ray k ho.pow] at hd
  obtain ⟨j,hj⟩ := fourth_ray_even k 0 ho ha
  obtain ⟨_,_,_,⟨x,hx⟩,⟨y,hy⟩⟩ := fourth_lemma ho 0
  change H (u^4) = 2^1*((Omega u:ℤ)+2*x) at hx
  change L (u^4) = 2^1*((Omega u:ℤ)+2*y) at hy
  rw [hj] at hx hy
  push_cast at hx hy
  refine ⟨2^k*((j:ℤ)+y-((k:ℤ)+1)*(j+x)),?_⟩
  rw [pow_succ] at hd
  linarith only [hd,congrArg (fun q : ℤ => q*2^k) hy,
    congrArg (fun q : ℤ => q*2^k*((k:ℤ)+1)) hx]

theorem product_mod_eight (s : Finset ℕ) (f g : ℕ → ℤ)
    (h : ∀ p ∈ s, (f p) ≡ (g p) [ZMOD 8]) :
    (∏ p ∈ s, f p) ≡ (∏ p ∈ s, g p) [ZMOD 8] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp,Finset.prod_insert hp]
    exact (h p (by simp)).mul (ih (fun q hq => h q (by simp [hq])))

/-- A purely exponent-based invariant for all fourth roots.
    Modulo eight the prime bases themselves disappear. -/
def fourthProduct (u : ℕ) : ℤ :=
  ∏ p ∈ u.primeFactors, (1+2*(u.factorization p:ℤ))

theorem fourth_X {u : ℕ} (ho : Odd u) :
    X (u^4) ≡ fourthProduct u [ZMOD 8] ∧ Y (u^4) = 1 := by
  unfold X Y SupportProd fourthProduct
  rw [Nat.primeFactors_pow _ (by decide : 4≠0)]
  constructor
  · apply product_mod_eight
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have op : Odd p := by
      obtain ⟨a,ha⟩ := dv
      rw [ha] at ho
      exact (Nat.odd_mul.mp ho).1
    dsimp only
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,if_pos (by omega),
       show 4*u.factorization p/2=2*u.factorization p by omega]
    obtain ⟨b,hb⟩ := (local_raw pr op (2*u.factorization p)).1
    push_cast at hb
    rw [Int.modEq_iff_dvd]
    exact ⟨-b,by omega⟩
  · apply Finset.prod_eq_one
    intro p _
    dsimp only
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,if_pos (by omega)]

/-- If u⁴ is the odd part of a solution, ∏(1+2v_p(u)) must be 1 mod 8.
    Thus in addition to the evenness of Ω(u), the number of exponents
    v_p(u) congruent to 2 or 3 mod 4 must be even. -/
theorem fourth_product_test (k : ℕ) {u : ℕ} (ho : Odd u)
    (ha : a (2^k*u^4) = (σ 1 (2^k*u^4) : ℤ)) :
    fourthProduct u % 8 = 1 := by
  obtain ⟨hX,hY⟩ := fourth_X ho
  have os : Odd (S (u^4)) := (fourth_lemma ho 0).2.1
  obtain ⟨j,hj⟩ := fourth_L_eight k ho ha
  unfold L at hj
  obtain ⟨_,_,z,hz⟩ := odd_ratio (m:=u^4) ho.pow
  rw [hY,mul_one] at hz
  obtain ⟨b,hb⟩ := odd_sq_eight os
  have h8 : (8:ℤ) ∣ S (u^4)*(X (u^4)-1) := by
    exact ⟨j-2^(U (u^4)+W (u^4)+(R (u^4)+B (u^4)))*z,by linarith only [hz,hj]⟩
  obtain ⟨t,ht⟩ := h8
  have h1 : X (u^4)-1 = 8*(S (u^4)*t-b*(X (u^4)-1)) := by
    linarith only [congrArg (fun q : ℤ => q*S (u^4)) ht,
      congrArg (fun q : ℤ => q*(X (u^4)-1)) hb]
  change X (u^4)%8=fourthProduct u%8 at hX
  omega


/-! ## Finite certificate for the entire p²q branch, not a cutoff in n

Here h=k+1, A=2^h. In this branch n=2^k p²q with p,q distinct odd primes.
For a fixed h and p there is just one possible q: numerator/denominator
below, with positive denominator. Testing the remainder avoids any loop on q.
-/
def denom (h p : ℕ) : ℕ :=
  5*(2^h-1)*p^2 - (((4*h-3)*2^h+3)*p+((2*h-1)*2^h+1))
def numer (h p : ℕ) : ℕ :=
  ((3*h-2)*2^h+2)*p^2 + ((2*h-1)*2^h+1)*p+h*2^h

def ruledOut (h p : ℕ) : Bool :=
  decide (numer h p < 3 * denom h p ∨ numer h p % denom h p ≠ 0)

def checkRow (h : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => ruledOut h (2*i+3) && checkRow h i

def checkRows : ℕ → Bool
  | 0 => true
  | i+1 => checkRow (i+2) (4*(i+2)^2) && checkRows i

/- Exact computation by reduction in the Lean kernel. -/
set_option maxHeartbeats 48000000 in
theorem finite_certificate : checkRows 35 = true := by decide +kernel

theorem checked_point {h i n : ℕ} (hc : checkRow h n = true) (hi : i<n) :
    ruledOut h (2*i+3) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkRow, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|he
    · exact hc.1
    · exact ih hc.2 he

theorem checked_row {h n : ℕ} (hc : checkRows n = true) (lo : 2≤h) (hi : h<n+2) :
    checkRow h (4*h^2) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkRows, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le (show h≤n+2 by omega) with rfl|he
    · exact hc.1
    · exact ih hc.2 he

theorem no_integral_ratio {h p q : ℕ} (lo : 2≤h) (hi : h<37)
    (hp : 3≤p) (op : Odd p) (bp : p<8*h^2) (hq : 3≤q)
    (he : numer h p = denom h p * q) : False := by
  obtain ⟨j,hj⟩ := op
  obtain ⟨i,hi'⟩ := Nat.exists_eq_add_of_le (show 1≤j by omega)
  have hrow := checked_row finite_certificate lo hi
  have point := checked_point hrow (i:=i) (by omega)
  rw [show 2*i+3=p by omega, ruledOut, decide_eq_true_eq] at point
  rcases point with hl|hr
  · have ht := Nat.mul_le_mul_left (denom h p) hq
    rw [he] at hl
    rw [mul_comm 3] at hl
    omega
  · apply hr
    exact Nat.mod_eq_zero_of_dvd ⟨q,he⟩


/-! ### Bounds reducing p²q to the finite certificate -/

/-- Elementary growth starts well before we need it. -/
theorem exp_small (h : ℕ) (hh : 6 ≤ h) : 6*(h:ℤ)+2 ≤ (2:ℤ)^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ (2:ℤ) h]
    push_cast
    omega

theorem exp_large (h : ℕ) (hh : 37 ≤ h) : 1792*(h:ℤ)^5 < (2:ℤ)^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ (2:ℤ) h]
    push_cast
    have h' : ((h:ℤ)+1)^5 ≤ 2*(h:ℤ)^5 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
      push_cast
      linarith only [show 0 ≤ (t:ℤ) by positivity,show 0 ≤ (t:ℤ)^2 by positivity,
        show 0 ≤ (t:ℤ)^3 by positivity,show 0 ≤ (t:ℤ)^4 by positivity,
        show 0 ≤ (t:ℤ)^5 by positivity]
    linarith only [h',ih]

/-- w is an integer; once positive it is at least one. Small h require
    the extra inequality w≥17−3h coming from q≥3. -/
theorem leading_gap (h : ℕ) (hh : 2≤h) {w : ℤ} (hw : 1≤w)
    (hq : 17-3*(h:ℤ)≤w) :
    (2:ℤ)^h*w ≤ 2*((2^h-1)*w-3*(h:ℤ)) := by
  by_cases h6 : 6 ≤ h
  · have he := exp_small h h6
    have := mul_le_mul_of_nonneg_right he (by omega : 0≤w)
    have h' := mul_le_mul_of_nonneg_left hw (show 0≤(h:ℤ) by positivity)
    linarith only [this,h']
  · have hh' : h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
    rcases hh' with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

/-- The quadratic leading coefficient is positive and bounded below
    by Aw/2. This bounds p without any bound on q. -/
theorem quadratic_bound (h : ℕ) (hh : 2≤h) (p q : ℤ) (hp : 3≤p) (hq : 3≤q)
    (he : let A := (2:ℤ)^h
          let w := 5*q-3*h+2
          ((A-1)*w-3*h)*p^2 =
            A*h*(2*q+1)*(2*p+1) - (A-1)*((3*q+1)*p+q)) :
    p < 8*(h:ℤ)^2 := by
  let A := (2:ℤ)^h
  let w : ℤ := 5*q-3*h+2
  let C' : ℤ := (A-1)*w-3*h
  change C'*p^2 = A*h*(2*q+1)*(2*p+1)-(A-1)*((3*q+1)*p+q) at he
  have ha : 1 ≤ A := by unfold A; exact one_le_pow₀ (by norm_num)
  have ah : 2 ≤ (h:ℤ) := by omega
  have hc : 0 < C' := by
    have h1 : 0 < 4*(h:ℤ)-3 := by omega
    have h2 : 0 < 2*(h:ℤ)-1 := by omega
    have h3 : 0 < A*((4*(h:ℤ)-3)*q+2*h-1)*p + A*((2*(h:ℤ)-1)*q+h) + (3*q+1)*p+q := by
      rw [show (4*(h:ℤ)-3)*q+2*h-1=(4*(h:ℤ)-3)*q+(2*h-1) by ring]
      positivity
    apply pos_of_mul_pos_left (b:=p^2) _ (by positivity)
    linarith only [he,h3]
  have hw : 1 ≤ w := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (show w≤0 by omega)
    unfold C' at hc
    omega
  have hg : A*w ≤ 2*C' := leading_gap h hh hw (by unfold w;omega)
  have pub : 9*C'*p^2 ≤ 49*A*h*q*p := by
    have hl := mul_nonneg (sub_nonneg.mpr ha) (show 0≤(3*q+1)*p+q by positivity)
    have h1 : 9*((2*q+1)*(2*p+1)) ≤ 49*q*p := by
      nlinarith only [mul_le_mul (show 3*(2*q+1) ≤ 7*q by omega)
        (show 3*(2*p+1) ≤ 7*p by omega) (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤A*h by positivity),hl,he]
  have hwp : 9*w*p ≤ 98*(h:ℤ)*q := by
    apply le_of_mul_le_mul_left _ (show 0<A*p by positivity)
    linarith only [pub,mul_le_mul_of_nonneg_right hg (show 0≤p^2 by positivity)]
  have hwq : 5*q ≤ 3*(h:ℤ)*w := by
    have hw' : 5*q = w+3*(h:ℤ)-2 := by unfold w;ring
    nlinarith only [hw',hw,ah,mul_nonneg (show 0≤w-1 by omega) (show 0≤3*(h:ℤ)-1 by omega)]
  apply lt_of_mul_lt_mul_left _ (show 0≤w by omega)
  have hsq : 0 < w*(h:ℤ)^2 := by positivity
  linarith only [hsq,hwp,mul_le_mul_of_nonneg_left hwq (show 0≤(h:ℤ) by positivity)]

/-- A solution forces h<37. For p≥2h the coefficient of q in L-hH is
    already at least 2p². For p<2h we only use that it is a positive integer.
    Neither case assumes an a priori cutoff on n. -/
theorem height_bound (h : ℕ) (p q : ℤ) (hp : 3≤p) (hq : 3≤q)
    (bp : p < 8*(h:ℤ)^2)
    (he : let E' := 5*p^2-(4*(h:ℤ)-3)*p-(2*(h:ℤ)-1)
          let N := (3*(h:ℤ)-2)*p^2+(2*(h:ℤ)-1)*p+h
          (2:ℤ)^h*(E'*q-N)=(5*p^2+3*p+1)*q+2*p^2+p) :
    h < 37 := by
  by_contra! hh
  let E' := 5*p^2-(4*(h:ℤ)-3)*p-(2*(h:ℤ)-1)
  let N := (3*(h:ℤ)-2)*p^2+(2*(h:ℤ)-1)*p+h
  let z := E'*q-N
  let l := (5*p^2+3*p+1)*q+2*p^2+p
  let A := (2:ℤ)^h
  change A*z=l at he
  have gh : 37 ≤ (h:ℤ) := by omega
  have big : 1792*(h:ℤ)^5 < A := exp_large h hh
  have h5 : (h:ℤ)^2 ≤ (h:ℤ)^5 := by
    exact pow_le_pow_right₀ (by omega) (by decide)
  have h2 : 1 ≤ (h:ℤ)^2 := one_le_pow₀ (by omega)
  have ha : 7 ≤ A := by linarith only [h2,h5,big]
  have ha' : 56*(h:ℤ)^2 ≤ A := by linarith only [h2,h5,big]
  have hl : 0<l := by unfold l; positivity
  have hz : 1 ≤ z := by
    have hb := pos_of_mul_pos_right (show 0<A*z by omega) (show 0≤A by omega)
    omega
  have hl' : A≤l := by
    rw [←he]
    exact le_mul_of_one_le_right (by omega) hz
  have ub : l ≤ 7*p^2*q := by
    have h1 : 0 ≤ 2*p^2-3*p-1 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right hq h1
    unfold l
    nlinarith only [h3,hp,mul_nonneg (show 0≤p-3 by omega) (show 0≤4*p+2 by omega)]
  have bn : N ≤ 4*(h:ℤ)*p^2 := by
    have h0 : 2*p+1 ≤ p^2 := by nlinarith
    unfold N
    linarith only [mul_le_mul_of_nonneg_left h0 (show 0≤(h:ℤ) by positivity),hp,
      show 0≤p^2 by positivity]
  have npos : 0 < N := by
    have h1 : 0<3*(h:ℤ)-2 := by omega
    have h2' : 0<2*(h:ℤ)-1 := by omega
    unfold N
    positivity
  have he' : 1 ≤ E' := by
    have hep : 0<E' := pos_of_mul_pos_left (b:=q) (by unfold z at hz;omega) (by omega)
    omega
  suffices l ≤ 1792*(h:ℤ)^5 by omega
  rcases le_or_gt (2*(h:ℤ)) p with hlarge|hsmall
  · have e2 : 2*p^2 ≤ E' := by
      unfold E'
      nlinarith only [hlarge,hp,mul_le_mul_of_nonneg_right hlarge (show 0≤p by omega),
        show 0≤p^2 by positivity]
    have zub : z≤p^2*q := by linarith only [mul_le_mul_of_nonneg_right ha (show 0≤z by omega),he,ub]
    have bq : q≤4*(h:ℤ) := by
      apply le_of_mul_le_mul_left _ (show 0<p^2 by positivity)
      unfold z at zub
      linarith only [mul_le_mul_of_nonneg_right e2 (show 0≤q by omega),zub,bn]
    have hbb := mul_le_mul (pow_le_pow_left₀ (by omega : 0≤p) bp.le 2) bq
      (by omega) (by positivity)
    linarith only [hbb,ub]
  · have bp2 := pow_le_pow_left₀ (by omega : 0≤p) hsmall.le 2
    have zub : 2*z≤q := by
      apply le_of_mul_le_mul_left _ (show 0<A by omega)
      linarith only [he,ub,mul_le_mul_of_nonneg_right ha' (show 0≤q by omega),
        mul_le_mul_of_nonneg_right bp2 (show 0≤q by omega)]
    have bq : q≤32*(h:ℤ)^3 := by
      unfold z at zub
      linarith only [mul_le_mul_of_nonneg_right he' (show 0≤q by omega),zub,bn,
        mul_le_mul_of_nonneg_left bp2 (show 0≤(h:ℤ) by positivity)]
    have hbb := mul_le_mul bp2 bq (by omega) (by positivity)
    linarith only [hbb,ub,show 0≤(h:ℤ)^5 by positivity]


/-- Exact coefficient extraction from the old signed ray. No inequality and
    no rounding enter this identity. -/
theorem square_prime_ray {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q) (k : ℕ) :
    let h := (k:ℤ)+1
    D (2^k*(p^2*q)) =
      2^(k+1)*((5*(p:ℤ)^2-(4*h-3)*p-(2*h-1))*q-
        ((3*h-2)*(p:ℤ)^2+(2*h-1)*p+h)) -
      ((5*(p:ℤ)^2+3*p+1)*q+2*(p:ℤ)^2+p) := by
  have hp1 : Fingerprint (p^1) (2*p) (1+2*p) (1+p) := by simpa using Fingerprint.prime hp
  have hh := (Fingerprint.next hp hp1).mul (Fingerprint.prime hq)
    (((Nat.coprime_primes hp hq).mpr hne).pow_left 2)
  obtain ⟨ha,hb,hc⟩ := hh
  dsimp only
  rw [ray k (op.pow.mul oq), L, H, ha,hb,hc]
  push_cast
  ring

theorem ratio_of_zero {h p q : ℕ} (hh : 2≤h) (hq : 3≤q)
    (he : (2:ℤ)^h*((5*(p:ℤ)^2-(4*(h:ℤ)-3)*p-(2*(h:ℤ)-1))*q-
      ((3*(h:ℤ)-2)*(p:ℤ)^2+(2*(h:ℤ)-1)*p+h)) =
      (5*(p:ℤ)^2+3*p+1)*q+2*(p:ℤ)^2+p) :
    numer h p = denom h p * q := by
  let g := ((4*h-3)*2^h+3)*p+((2*h-1)*2^h+1)
  let f := 5*(2^h-1)*p^2
  have h0 : 1≤(2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
  have h1 : 3≤4*h := by omega
  have h2 : 1≤2*h := by omega
  have h3 : 2≤3*h := by omega
  have haux : numer h p + g*q = f*q := by
    apply Int.ofNat_inj.mp
    unfold numer f g
    push_cast [Nat.cast_sub h0,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_sub h3]
    linarith only [he]
  have hle : g≤f := le_of_mul_le_mul_right (by omega : g*q≤f*q) (by omega)
  change numer h p = (f-g)*q
  rw [Nat.sub_mul]
  omega

/-- A complete elimination of the first nonsquare pattern that passed
    the old 2-adic sieve: the exponents of the odd part are 2 and 1.
    The bound on h and p is proved, not imposed as a hypothesis. -/
theorem exclude_square_prime (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q) :
    a (2^k*(p^2*q)) ≠ (σ 1 (2^k*(p^2*q)) : ℤ) := by
  intro ha
  have hp3 : 3≤p := by have := hp.two_le;rw [Nat.odd_iff] at op;omega
  have hq3 : 3≤q := by have := hq.two_le;rw [Nat.odd_iff] at oq;omega
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at ha
    rcases lt_or_gt_of_ne hne with ht|ht
    · have hh := odd_two_prime_strict hp hq op oq ht 1 0
      rw [pow_one] at hh
      exact (ne_of_gt hh) ha
    · have hh := odd_two_prime_strict hq hp oq op ht 0 1
      rw [pow_one,mul_comm q] at hh
      exact (ne_of_gt hh) ha
  have hd : D (2^k*(p^2*q)) = 0 := sub_eq_zero.mpr ha
  rw [square_prime_ray hp hq op oq hne] at hd
  let h := k+1
  have he : (2:ℤ)^h*((5*(p:ℤ)^2-(4*(h:ℤ)-3)*p-(2*(h:ℤ)-1))*q-
      ((3*(h:ℤ)-2)*(p:ℤ)^2+(2*(h:ℤ)-1)*p+h)) =
      (5*(p:ℤ)^2+3*p+1)*q+2*(p:ℤ)^2+p := by
    unfold h
    push_cast
    exact sub_eq_zero.mp hd
  have hh : 2≤h := by unfold h;omega
  have bp := quadratic_bound h hh p q (by omega) (by omega) (by
    dsimp only
    linarith only [he])
  have bh := height_bound h p q (by omega) (by omega) bp he
  exact no_integral_ratio hh bh hp3 op (by exact_mod_cast bp) hq3 (ratio_of_zero hh hq3 he)


/-! ### Global consequences for every nontrivial odd part -/

theorem support_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h

theorem omega_power {j : ℕ} (hj : 0 < j) (u : ℕ) : Omega (u^j) = j*Omega u := by
  simp only [Omega, SupportSum, Nat.primeFactors_pow _ hj.ne', Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem omega_fourth (k : ℕ) {u : ℕ} (ho : Odd u) (hu : 1<u^4)
    (ha : a (2^k*u^4) = (σ 1 (2^k*u^4) : ℤ)) :
    8 ≤ Omega (u^4) := by
  have he := fourth_ray_even k 0 ho ha
  have hu1 : u ≠ 1 := by intro h; simp [h] at hu
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu1
  have pm : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hd,by rw [Nat.odd_iff] at ho;omega⟩
  have hpos : 0 < Omega u := (support_pos pm).trans_le
    (Finset.single_le_sum (f:=fun q => u.factorization q) (fun _ _ => Nat.zero_le _) pm)
  rw [omega_power (by decide)]
  rw [Nat.even_iff] at he
  omega

theorem two_support_sum {m a b : ℕ} (ha : a ∈ m.primeFactors) (hb : b ∈ m.primeFactors)
    (hne : a ≠ b) (g : ℕ → ℕ → ℕ) :
    g a (m.factorization a) + g b (m.factorization b) ≤ SupportSum g m := by
  have hs : ({a,b}:Finset ℕ) ⊆ m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  have ht := Finset.sum_le_sum_of_subset (f:=fun p => g p (m.factorization p)) hs
  simpa [hne,SupportSum] using ht

theorem three_support_sum {m p q r : ℕ} (hp : p ∈ m.primeFactors)
    (hq : q ∈ m.primeFactors) (hr : r ∈ m.primeFactors) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    m.factorization r + (m.factorization p + m.factorization q) ≤ Omega m := by
  have hs : ({r,p,q}:Finset ℕ) ⊆ m.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> assumption
  have ht := Finset.sum_le_sum_of_subset (f:=fun s => m.factorization s) hs
  simpa [hrp,hrq,hpq,Omega,SupportSum] using ht

/-- Every solution other than a power of two has at least five odd prime
    factors with multiplicity. A square odd part would require at least eight. -/
theorem omega_at_least_five (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    5 ≤ Omega m := by
  rcases fourth_or_two_mod_four k hm ha with ⟨u,rfl⟩|⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
  · have ho : Odd u := by
      by_contra! h
      exact Nat.not_even_iff_odd.mpr hm ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by decide))
    exact le_trans (by decide) (omega_fourth k ho hm1 ha)
  by_contra! ht
  have hpq : p ≠ q := by intro h;subst q;omega
  have hl : m.factorization p + m.factorization q ≤ Omega m :=
    two_support_sum hp hq hpq (fun _ e => e)
  have ep' : m.factorization p = 2 := by omega
  have eq' : m.factorization q = 1 := by omega
  have hr : ∀ r ∈ m.primeFactors, r≠p → r≠q → m.factorization r = 1 := by
    intro r hr hrp hrq
    have := three_support_sum hp hq hr hpq hrp hrq
    have hp' := support_pos hr
    omega
  have alone : ∀ r ∈ m.primeFactors, r≠p → m.factorization r %4 ≠ 2 := by
    intro r hr' hrp
    by_cases hrq : r=q
    · subst r;omega
    · have := hr r hr' hrp hrq;omega
  have hR := ((single_supply k hm ha hp ep alone).2.2 ep').1
  have hset : m.primeFactors = {p,q} := by
    ext r
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hr'
      by_contra! hs
      have hr1 := hr r hr' hs.1 hs.2
      have h2 : m.factorization r % 2 + m.factorization q % 2 ≤ R m :=
        two_support_sum hr' hq hs.2 (fun _ e => e%2)
      omega
    · rintro (rfl|rfl) <;> assumption
  have he : m=p^2*q := by
    calc
      m = ∏ r ∈ m.primeFactors, r^(m.factorization r) :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = p^2*q := by rw [hset]; simp [hpq,ep',eq']
  have oddp : Odd p := by rw [he] at hm; exact
    (by
      by_contra! h
      exact Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp hm).1
        ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by decide)))
  have oddq : Odd q := by rw [he] at hm; exact (Nat.odd_mul.mp hm).2
  rw [he] at ha
  exact exclude_square_prime k (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1 oddp oddq hpq ha


/-- An explicit residue for the wider two-prime family p²q^(2t+1).
    It is independent of the size of the two primes. -/
theorem square_odd_residue (k t : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q)
    (ha : a (2^k*(p^2*q^(2*t+1))) = (σ 1 (2^k*(p^2*q^(2*t+1))) : ℤ)) :
    (16:ℤ) ∣ (1+(p:ℤ)^2)*(((q:ℤ)+1)*((t:ℤ)+1)+q)-(q+1) ∧ q%8 = (4*t+5)%8 := by
  let m := p^2*q^(2*t+1)
  have hm : Odd m := op.pow.mul oq.pow
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow 2 (2*t+1)
  have hp2 := Nat.pow_pos hp.pos (n:=2)
  have hq' := Nat.pow_pos hq.pos (n:=2*t+1)
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at ha
    rcases lt_or_gt_of_ne hne with ht|ht
    · exact (ne_of_gt (odd_two_prime_strict hp hq op oq ht 1 (2*t))) ha
    · rw [mul_comm (p^2)] at ha
      exact (ne_of_gt (odd_two_prime_strict hq hp oq op ht (2*t) 1)) ha
  have hr : R m = 1 := by
    rw [R, show m = p^2*q^(2*t+1) from rfl, SupportSum.mul _ hp2 hq' hc,
      SupportSum.pp _ hp (by decide), SupportSum.pp _ hq (by omega)]
    omega
  have hw : W m = 1 := by
    rw [W, show m = p^2*q^(2*t+1) from rfl, SupportSum.mul _ hp2 hq' hc,
      SupportSum.pp _ hp (by decide), SupportSum.pp _ hq (by omega)]
    norm_num [show (2*t+1)%2=1 by omega, v, Nat.prime_two.factorization_self]
  have hb := (tight_balance_iff k hm ha).mp (hw.trans hr.symm)
  have hq4 : q%4=1 := by
    have hm' : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq,dvd_mul_of_dvd_right (dvd_pow_self q (by omega : 2*t+1≠0)) _,
        (mul_pos hp2 hq').ne'⟩
    apply hb q hm'
    unfold m
    rw [Nat.factorization_mul hp2.ne' hq'.ne', Finsupp.add_apply,hp.factorization_pow,
      hq.factorization_pow,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne.symm]
    omega
  have h16 := (tight_residue k hm ha (hw.trans hr.symm)).2 hk
  rw [hw, X,Y,show m = p^2*q^(2*t+1) from rfl,
      SupportProd.mul _ hp2 hq' hc,SupportProd.mul _ hp2 hq' hc,
      SupportProd.pp _ hp (by decide), SupportProd.pp _ hp (by decide),
      SupportProd.pp _ hq (by omega), SupportProd.pp _ hq (by omega)] at h16
  have hG : G p 1 = 1+(p:ℤ)^2 := by simp [G,Finset.sum_range_succ]
  norm_num [show (2*t+1)%2=1 by omega,show (2*t+1)/2=t by omega,hG] at h16
  refine ⟨h16,?_⟩
  obtain ⟨j,hj⟩ := h16
  obtain ⟨b,hb'⟩ := odd_sq_eight (show Odd (p:ℤ) by
    rw [Int.odd_iff];rw [Nat.odd_iff] at op; omega)
  obtain ⟨c,hc'⟩ := (show (4:ℤ) ∣ (q:ℤ)-1 by omega)
  rw [hb'] at hj
  have h8 : (8:ℤ) ∣ (q:ℤ)-(4*t+5) := by
    refine ⟨b*(((q:ℤ)+1)*((t:ℤ)+1)+q)+c*((t:ℤ)+2)-2*j,?_⟩
    linarith only [hj,congrArg (fun a : ℤ => a*((t:ℤ)+2)) hc']
  omega

/- Dependency audit for Round 3. -/
#print axioms G_step
#print axioms G_odd
#print axioms G_double
#print axioms odd_sq_eight
#print axioms even_pow_eight
#print axioms local_raw
#print axioms local_lift
#print axioms local_even_lift
#print axioms SupportProd.mul
#print axioms SupportProd.pp
#print axioms Close8.mul
#print axioms prime_ratio
#print axioms odd_ratio
#print axioms odd_cancel_pow
#print axioms ratio_units
#print axioms signed_units
#print axioms first_tie_lift
#print axioms tight_residue
#print axioms fourth_L_eight
#print axioms product_mod_eight
#print axioms fourth_X
#print axioms fourth_product_test
#print axioms finite_certificate
#print axioms checked_point
#print axioms checked_row
#print axioms no_integral_ratio
#print axioms exp_small
#print axioms exp_large
#print axioms leading_gap
#print axioms quadratic_bound
#print axioms height_bound
#print axioms square_prime_ray
#print axioms ratio_of_zero
#print axioms exclude_square_prime
#print axioms support_pos
#print axioms omega_power
#print axioms omega_fourth
#print axioms two_support_sum
#print axioms three_support_sum
#print axioms omega_at_least_five
#print axioms square_odd_residue

end OeisA245212

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-! ## Round 4. Descending through an ordered list of prime powers

All numerical tests below use natural arithmetic. In particular the
subtraction in `rGap` is only used on a branch where it is nonnegative.
rf, rs are respectively the two ordinary prime-power polynomials.
The variables h=k+1, u, v, w, t have the following interpretation:
u is the full divisor count times the product of powers already fixed;
v, w are F and S on those fixed powers; t is the remaining divisor count.
-/
def rf : ℕ → ℕ → ℕ
  | 0, _ => 1
  | e+1, x => (e+2)*x^(e+1) + rf e x
def rs : ℕ → ℕ → ℕ
  | 0, _ => 1
  | e+1, x => x^(e+1) + rs e x

theorem prime_polys {x : ℕ} (hx : x.Prime) (e : ℕ) :
    Fingerprint (x^e) (↑((e+1)*x^e)) (rf e x) (rs e x) := by
  induction e with
  | zero => simp [Fingerprint, rf, rs, F, P, S]
  | succ e ih =>
    have f := Fingerprint.next hx ih
    rw [rf,rs]
    push_cast at f ⊢
    simpa only [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm, mul_assoc,
      show (1:ℤ)+1 = 2 by decide] using f

theorem rp_order (e : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    0 < rs e x ∧ rs e x ≤ rf e x ∧ (0<e → rs e x < rf e x) := by
  induction e with
  | zero => simp [rf,rs]
  | succ e ih =>
    rw [rf,rs]
    have hh : 0 < x^(e+1) := by positivity
    have : 2*x^(e+1) ≤ (e+2)*x^(e+1) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem rp_geometric (e : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    (x-1)*rs e x + 1 = x^(e+1) ∧ rf e x ≤ (e+1)*rs e x ∧
    (e+1)*x^e ≤ rf e x ∧ x^e ≤ rs e x := by
  induction e with
  | zero => simp [rf,rs,hx]
  | succ e ih =>
    rw [rf,rs]
    refine ⟨?_,?_,Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · rw [Nat.mul_add, add_assoc, ih.1]
      calc
        _ = (x-1+1)*x^(e+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hx,pow_succ x (e+1),mul_comm]
    · rw [Nat.mul_add (e+1+1)]
      exact Nat.add_le_add_left (le_trans ih.2.1 (Nat.mul_le_mul_right _ (by omega))) _

def rAlpha (h : ℕ) := (h-1)*2^h + 1
def rBeta (h : ℕ) := 2^h - 1
def rLeft (h u : ℕ) := h*2^h*u
def rRight (h t v w : ℕ) := rAlpha h * v * t + rBeta h * w
def rGap (h t u v w : ℕ) := rLeft h u - rRight h t v w
def NearPrefix (h t u v w x n : ℕ) : Prop :=
  rRight h t v w < rLeft h u ∧ rGap h t u v w * (x-1) ≤ n * rLeft h u

theorem ray_nat {k m u v w : ℕ} (hm : Odd m)
    (hf : Fingerprint m u v w) (he : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    rRight (k+1) 1 v w = rLeft (k+1) u := by
  have hd : D (2^k*m) = 0 := sub_eq_zero.mpr he
  rw [ray k hm, L,H,hf.1,hf.2.1,hf.2.2] at hd
  have hp : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_pow _ _ (by decide)
  apply Int.ofNat_inj.mp
  unfold rRight rLeft rAlpha rBeta
  rw [Nat.add_sub_cancel]
  push_cast [Nat.cast_sub hp]
  linarith only [hd]

theorem rRight_step (h t v w e x : ℕ) :
    rRight h t (v*rf (e+1) x) (w*rs (e+1) x) =
      rRight h ((e+2)*t) v w * x^(e+1) + rRight h t (v*rf e x) (w*rs e x) := by
  unfold rRight
  rw [rf,rs]
  ring

theorem rLeft_step (h u e x : ℕ) : rLeft h (u*x^e) = rLeft h u * x^e := by
  simp [rLeft,mul_assoc]

/-- The dropped lower terms are positive. Multiplication by (x−1)
    bounds them by the leading term, using only a finite geometric sum. -/
theorem rTail (h t v w e x : ℕ) (ht : 0<t) (hv : 0<v) (hw : 0<w) (hx : 1≤x) :
    0 < rRight h t (v*rf e x) (w*rs e x) ∧
    rRight h t (v*rf e x) (w*rs e x) * (x-1) <
      rRight h ((e+1)*t) v w * x^(e+1) := by
  have ho := rp_order e hx
  have hf := lt_of_lt_of_le ho.1 ho.2.1
  have hg := rp_geometric e hx
  have ha : 0<rAlpha h := Nat.succ_pos _
  have hr : 0 < rRight h ((e+1)*t) v w := by unfold rRight; positivity
  refine ⟨by unfold rRight; positivity,?_⟩
  have hle : rRight h t (v*rf e x) (w*rs e x) ≤ rRight h ((e+1)*t) v w * rs e x := by
    unfold rRight
    calc
      _ ≤ rAlpha h * (v*((e+1)*rs e x)) * t + rBeta h*(w*rs e x) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hg.2.1))) _
      _ = _ := by ring
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hle)
  rw [mul_assoc,mul_comm (rs e x)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hr

theorem near_step {h t u v w e x n : ℕ} (ht : 0<t) (hv : 0<v) (hw : 0<w)
    (hx : 1≤x) (hs : rRight h t (v*rf (e+1) x) (w*rs (e+1) x) ≤ rLeft h (u*x^(e+1)))
    (hb : rGap h t (u*x^(e+1)) (v*rf (e+1) x) (w*rs (e+1) x) * (x-1) ≤
      n * rLeft h (u*x^(e+1))) :
    NearPrefix h ((e+2)*t) u v w x (n+1) := by
  have hx0 : 0 < x^(e+1) := by positivity
  have ht' := rTail h t v w e x ht hv hw hx
  rw [rRight_step, rLeft_step] at hs
  have hl : rRight h ((e+2)*t) v w < rLeft h u :=
    (Nat.mul_lt_mul_right hx0).mp (by omega)
  refine ⟨hl,?_⟩
  have ht'' := lt_of_lt_of_le ht'.2 (Nat.mul_le_mul_right _ (show
      rRight h ((e+1)*t) v w ≤ rLeft h u from le_trans (by
        unfold rRight
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) _)
      hl.le))
  unfold rGap at hb ⊢
  rw [rRight_step,rLeft_step] at hb
  apply Nat.le_of_mul_le_mul_right _ hx0
  rw [mul_right_comm, Nat.sub_mul, mul_assoc (n+1),add_mul n 1,one_mul]
  rw [show rLeft h u * x^(e+1) - rRight h ((e+2)*t) v w * x^(e+1) =
       (rLeft h u * x^(e+1) - (rRight h ((e+2)*t) v w * x^(e+1) +
        rRight h t (v*rf e x) (w*rs e x))) + rRight h t (v*rf e x) (w*rs e x)
        by omega,add_mul (_ - _) (rRight _ _ _ _)]
  exact Nat.add_le_add hb ht''.le

theorem near_last {h u v w e x : ℕ} (hv : 0<v) (hw : 0<w) (hx : 1≤x)
    (he : rRight h 1 (v*rf (e+1) x) (w*rs (e+1) x) = rLeft h (u*x^(e+1))) :
    NearPrefix h (e+2) u v w x 1 := by
  simpa only [mul_one] using near_step (n:=0) (by decide : 0<1) hv hw hx he.le
    (by rw [rGap,he,Nat.sub_self, zero_mul,zero_mul])

theorem near_prev {h t u v w e x y n : ℕ} (ht : 0<t) (hv : 0<v) (hw : 0<w)
    (hx : 1≤x) (ho : x ≤ y)
    (hn : NearPrefix h t (u*x^(e+1)) (v*rf (e+1) x) (w*rs (e+1) x) y n) :
    NearPrefix h ((e+2)*t) u v w x (n+1) :=
  near_step ht hv hw hx hn.1.le
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ho 1)) hn.2)


/-- Exact elimination of the last variable at *every* positive exponent.
The solution, if any, is the ceiling of the ratio of the first two
coefficients. This avoids a polynomial-root search or a floating point test. -/
def rChoice (h e u v w : ℕ) :=
  (rRight h (e+1) v w - 1) / rGap h (e+2) u v w + 1

theorem rChoice_eq {h u v w e x : ℕ} (hv : 0<v) (hw : 0<w) (hx : 1≤x)
    (he : rRight h 1 (v*rf (e+1) x) (w*rs (e+1) x) = rLeft h (u*x^(e+1))) :
    rChoice h e u v w = x := by
  have hne := near_last hv hw hx he
  have hg : 0 < rGap h (e+2) u v w := Nat.sub_pos_of_lt hne.1
  rw [rRight_step, mul_one, rLeft_step] at he
  have htail : rRight h 1 (v*rf e x) (w*rs e x) = rGap h (e+2) u v w * x^(e+1) := by
    rw [rGap,Nat.sub_mul]
    omega
  have lt := (rTail h 1 v w e x (by decide) hv hw hx).2
  rw [mul_one,htail,mul_right_comm] at lt
  have lo := (Nat.mul_lt_mul_right (show 0<x^(e+1) by positivity)).mp lt
  have he' := rp_geometric e hx
  have le : rRight h (e+1) v w * x^e ≤ rRight h 1 (v*rf e x) (w*rs e x) := by
    unfold rRight
    calc
      _ = rAlpha h * (v*((e+1)*x^e)) * 1 + rBeta h * (w*x^e) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ he'.2.2.1))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he'.2.2.2))
  rw [htail,pow_succ,mul_comm (x^e),← mul_assoc] at le
  have hi := Nat.le_of_mul_le_mul_right le (show 0<x^e by positivity)
  unfold rChoice
  have hh : (rRight h (e+1) v w - 1) / rGap h (e+2) u v w = x-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [Nat.sub_add_cancel hx, mul_comm]; omega
  omega

theorem near_bound {h t u v w x n : ℕ} (hn : NearPrefix h t u v w x n) :
    x ≤ n * rLeft h u / rGap h t u v w + 1 := by
  have h := hn.2
  rw [mul_comm] at h
  have hh := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn.1)).mpr h
  unfold rGap at *
  omega

/-- A positive multiple of A=2^h is gap + tv − w. The cost bound also
implies tv ≤ 2u. This is the uniform lower bound on a nonterminal gap. -/
theorem dyadic_gap {h t u v w : ℕ} (hh : 2≤h) (hs : w<v*t)
    (hcost : rRight h t v w ≤ rLeft h u) :
    2^h ≤ rGap h t u v w + 2*u := by
  have ha : 0 < (2:ℕ)^h := by positivity
  have hal : h*2^h ≤ 2*rAlpha h := by
    unfold rAlpha
    have := Nat.mul_le_mul_right ((2:ℕ)^h) (show h≤2*(h-1) by omega)
    rw [mul_assoc] at this
    omega
  have hb : v*t ≤ 2*u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<h*2^h by positivity)
    unfold rRight rLeft at hcost
    calc
      _ ≤ 2*rAlpha h * (v*t) := Nat.mul_le_mul_right _ hal
      _ = 2*(rAlpha h*v*t) := by ring
      _ ≤ 2*(h*2^h*u) := by omega
      _ = _ := by ring
  have he : rGap h t u v w + v*t + 2^h*((h-1)*v*t+w) = 2^h*(h*u) + w := by
    have h₁ := Nat.sub_add_cancel hcost
    unfold rGap
    unfold rRight rAlpha rBeta rLeft at h₁ ⊢
    rw [Nat.sub_mul (2^h) 1,one_mul] at h₁ ⊢
    have mw : w≤2^h*w := by simpa using Nat.mul_le_mul_right w (show 1≤2^h from ha)
    have eq := Nat.sub_add_cancel mw
    linarith only [h₁,eq]
  have hv : 0 < rGap h t u v w + v*t - w := by omega
  have hd : 2^h ∣ (rGap h t u v w + v*t - w) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right (2^h) ((h-1)*v*t+w))).mpr
    rw [show rGap h t u v w + v*t - w + 2^h*((h-1)*v*t+w) = 2^h*(h*u) by omega]
    exact dvd_mul_right _ _
  have hm := Nat.le_of_dvd hv hd
  omega

theorem finish_bound {h u v w : ℕ} (hh : 2≤h) (hs : w<v)
    (he : rRight h 1 v w = rLeft h u) : 2^h ≤ 2*u := by
  have ht := dyadic_gap hh (by simpa only [mul_one] using hs) he.le
  rw [rGap,he,Nat.sub_self,zero_add] at ht
  exact ht

theorem gap_step_bound {h t u v w x n : ℕ} (hh : 2≤h) (hs : w<v*t)
    (hn : NearPrefix h t u v w x n) (ha : 4*u < 2^h) :
    x ≤ 2*n*h*u+1 := by
  have hu := dyadic_gap hh hs hn.1.le
  have hg : 2^h ≤ 2*rGap h t u v w := by omega
  have hx : x-1 ≤ 2*n*h*u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^h by positivity)
    calc
      _ ≤ (2*rGap h t u v w)*(x-1) := Nat.mul_le_mul_right _ hg
      _ = 2*(rGap h t u v w*(x-1)) := by ring
      _ ≤ 2*(n*rLeft h u) := Nat.mul_le_mul_left _ hn.2
      _ = _ := by unfold rLeft; ring
  omega

theorem exp_clamp {h H t : ℕ} (hH : 2≤H) (hlo : H≤h)
    (hb : 4*t*(128*H)^(t-1) < 2^H) (hg : (H+1)^(t-1) ≤ 2*H^(t-1)) :
    4*t*(128*h)^(t-1) < 2^h := by
  induction h, hlo using Nat.le_induction with
  | base => exact hb
  | succ h hh ih =>
    have hu : (128*(h+1))^(t-1) ≤ 2*(128*h)^(t-1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H^(t-1) by positivity)
      calc
        _ = (128*(h+1)*H)^(t-1) := (mul_pow _ _ _).symm
        _ ≤ (128*h*(H+1))^(t-1) := Nat.pow_le_pow_left (by nlinarith only [hh]) _
        _ = (128*h)^(t-1) * (H+1)^(t-1) := mul_pow _ _ _
        _ ≤ (128*h)^(t-1) * (2*H^(t-1)) := Nat.mul_le_mul_left _ hg
        _ = _ := by ring
    rw [pow_succ]
    calc
      _ ≤ 4*t*(2*(128*h)^(t-1)) := Nat.mul_le_mul_left _ hu
      _ = 4*t*(128*h)^(t-1)*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- Recursive bound for fixed exponent lists. For t total divisors,
a prefix with d = product of (exponent + 1) minus one has u ≤ t B^d,
assuming 2^h > 4 t B^(t−1), B=128h and 2 n t <128. -/
theorem prefix_growth {h t d r u v w x n e : ℕ} (hh : 2≤h) (hs : w<v*r)
    (hn : NearPrefix h r u v w x n) (ht : 2*n*t<128) (hd : d≤t-1)
    (hprev : u ≤ t*(128*h)^d) (hexp : 4*t*(128*h)^(t-1) < 2^h) :
    u*x^e ≤ t*(128*h)^(d+(d+1)*e) := by
  have hp : 0 < 128*h := by positivity
  have ha : 4*u < 2^h := by
    apply lt_of_le_of_lt _ hexp
    rw [mul_assoc 4]
    exact Nat.mul_le_mul_left _ (le_trans hprev (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hd)))
  have hx : x ≤ (128*h)^(d+1) := by
    have h1 := gap_step_bound hh hs hn ha
    have he : 2*n*h*u < (128*h)^(d+1) := by
      calc
        _ ≤ 2*n*h*(t*(128*h)^d) := Nat.mul_le_mul_left _ hprev
        _ = 2*n*t*(h*(128*h)^d) := by ring
        _ < 128*(h*(128*h)^d) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
        _ = _ := by rw [pow_succ];ring
    omega
  rw [pow_add,pow_mul,← mul_assoc]
  exact Nat.mul_le_mul hprev (Nat.pow_le_pow_left hx _)


/-! ### Kernel certificates: reusable ranges and the two-prime case -/
def rAll (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => test i && rAll test i

theorem rAll_point {test : ℕ → Bool} {n i : ℕ} (hc : rAll test n = true)
    (hi : i<n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rAll,Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|ht
    · exact hc.1
    · exact ih hc.2 ht

/-- A fast necessary condition, not a primality oracle. -/
def rGood (x : ℕ) : Bool :=
  if x ≤ 31 then x != 9 && x != 15 && x != 21 && x != 25 && x != 27
  else x.gcd 100280245065 == 1

theorem rGood_prime {x : ℕ} (hx : x.Prime) : rGood x = true := by
  unfold rGood
  split
  · simp only [Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩ <;> intro h <;> subst x <;> revert hx <;> decide
  · rename_i h
    apply beq_iff_eq.mpr
    apply hx.coprime_iff_not_dvd.mpr
    rw [show 100280245065 = 3*5*7*11*13*17*19*23*29*31 by decide]
    simp only [hx.dvd_mul]
    intro hh
    rcases hh with ((((((((h₁|h₁)|h₁)|h₁)|h₁)|h₁)|h₁)|h₁)|h₁)|h₁ <;>
      have hh := Nat.le_of_dvd (by decide) h₁ <;> omega

def lastReject (h e u v w : ℕ) : Bool :=
  let d := rGap h (e+2) u v w
  let z := rChoice h e u v w
  d == 0 || d * z^(e+1) != rRight h 1 (v*rf e z) (w*rs e z)

theorem lastReject_false {h e u v w z : ℕ} (hv : 0<v) (hw : 0<w) (hz : 1≤z)
    (he : rRight h 1 (v*rf (e+1) z) (w*rs (e+1) z) = rLeft h (u*z^(e+1))) :
    lastReject h e u v w = false := by
  have hg : 0 < rGap h (e+2) u v w := Nat.sub_pos_of_lt (near_last hv hw hz he).1
  have hq := rChoice_eq hv hw hz he
  rw [rRight_step,mul_one,rLeft_step] at he
  have ht : rGap h (e+2) u v w * z^(e+1) = rRight h 1 (v*rf e z) (w*rs e z) := by
    rw [rGap,Nat.sub_mul]
    omega
  simp [lastReject,hq,ht,show rGap h (e+2) u v w ≠ 0 by omega]

def rXCount (h n t : ℕ) := n * rLeft h t / rGap h t t 1 1 / 2

def twoRow (a b h : ℕ) : Bool :=
  let t := (a+2)*(b+2)
  rAll (fun i =>
    let x := 2*i+3;
    !rGood x || lastReject h b (t*x^(a+1)) (rf (a+1) x) (rs (a+1) x))
    (rXCount h 2 t)

theorem reduced_first {h t x n : ℕ} (hx : 3≤x) (ho : Odd x)
    (hn : NearPrefix h t t 1 1 x n) : ∃ i, i<rXCount h n t ∧ 2*i+3=x := by
  obtain ⟨a,ha⟩ := ho
  have hb := near_bound hn
  unfold rXCount
  exact ⟨a-1,by omega,by omega⟩

theorem two_complete {a b H h x y : ℕ} (hH : 2≤H)
    (ht : 4*((a+2)*(b+2))<128)
    (hb : 4*((a+2)*(b+2))*(128*H)^((a+2)*(b+2)-1) < 2^H)
    (hg : (H+1)^((a+2)*(b+2)-1) ≤ 2*H^((a+2)*(b+2)-1))
    (hc : rAll (fun k => twoRow a b (k+1)) (H-1) = true)
    (hh : 1≤h) (hx : x.Prime) (hxo : Odd x) (hxy : x≤y)
    (he : rRight h 1 (rf (a+1) x * rf (b+1) y) (rs (a+1) x * rs (b+1) y) =
      rLeft h ((a+2)*(b+2)*x^(a+1)*y^(b+1))) : False := by
  let t := (a+2)*(b+2)
  have hx3 : 3≤x := by have := hx.two_le; rw [Nat.odd_iff] at hxo;omega
  have hx1 : 1≤x := by omega
  have hy1 : 1≤y := by omega
  have ho := rp_order (a+1) hx1
  have hf := ho.2.2 (by omega)
  have hv := lt_trans ho.1 hf
  have hn2 := near_last hv ho.1 hy1 he
  have hn : NearPrefix h t t 1 1 x 2 := by
    apply near_prev (e:=a) (by omega : 0<b+2) (by decide) (by decide) hx1 hxy
    simpa only [one_mul] using hn2
  have hlim : h<H := by
    by_contra! hge
    have hp : 2≤h := by omega
    have hexp := exp_clamp (t:=t) hH hge hb hg
    have ht2 : 2≤t := by unfold t;nlinarith
    have h1 : t*x^(a+1) ≤ t*(128*h)^(a+1) := by
      have hi := prefix_growth (e:=a+1) (d:=0) hp (by omega) hn ht (by omega)
        (by simp [t]) hexp
      simpa using hi
    have hpow : a+1+(a+1+1)*(b+1) = t-1 := by
      have eq : a+1+(a+1+1)*(b+1)+1=t := by unfold t;ring
      omega
    have h2 := prefix_growth (e:=b+1) hp
      (lt_of_lt_of_le hf (by simpa using Nat.mul_le_mul_left (rf (a+1) x) (by omega : 1≤b+2)))
      hn2 (show 2*1*t<128 by change 4*t<128 at ht;omega) (by omega) h1 hexp
    rw [hpow] at h2
    have ho' := rp_order (b+1) hy1
    have h3 := finish_bound hp
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf ho'.1) (Nat.mul_le_mul_left _ ho'.2.1)) he
    rw [mul_assoc 4] at hexp
    omega
  obtain ⟨i,hi,hxi⟩ := reduced_first hx3 hxo hn
  have row := rAll_point hc (i:=h-1) (by omega)
  rw [Nat.sub_add_cancel hh,twoRow] at row
  have entry := rAll_point row hi
  dsimp only at entry
  rw [hxi,rGood_prime hx,lastReject_false hv ho.1 hy1 he] at entry
  contradiction


set_option maxHeartbeats 250000000 in
theorem cert23 : rAll (fun k => twoRow 1 2 (k+1)) 163 = true := by decide +kernel
set_option maxHeartbeats 250000000 in
theorem cert32 : rAll (fun k => twoRow 2 1 (k+1)) 163 = true := by decide +kernel
set_option maxHeartbeats 250000000 in
theorem cert44 : rAll (fun k => twoRow 3 3 (k+1)) 380 = true := by decide +kernel


theorem pair_no_hit {a b H x y : ℕ} (hH : 2≤H)
    (ht : 4*((a+2)*(b+2))<128)
    (hb : 4*((a+2)*(b+2))*(128*H)^((a+2)*(b+2)-1) < 2^H)
    (hg : (H+1)^((a+2)*(b+2)-1) ≤ 2*H^((a+2)*(b+2)-1))
    (hc : rAll (fun k => twoRow a b (k+1)) (H-1) = true)
    (k : ℕ) (hx : x.Prime) (hy : y.Prime) (ox : Odd x) (oy : Odd y)
    (hxy : x<y) :
    OeisA245212.a (2^k*(x^(a+1)*y^(b+1))) ≠ (σ 1 (2^k*(x^(a+1)*y^(b+1))) : ℤ) := by
  intro he
  have hcp := (((Nat.coprime_primes hx hy).mpr hxy.ne).pow_left (a+1)).pow_right (b+1)
  have hf := (prime_polys hx (a+1)).mul (prime_polys hy (b+1)) hcp
  have hfi : Fingerprint (x^(a+1)*y^(b+1)) (↑((a+2)*(b+2)*x^(a+1)*y^(b+1) : ℕ))
      (↑(rf (a+1) x * rf (b+1) y : ℕ)) (↑(rs (a+1) x * rs (b+1) y : ℕ)) := by
    rw [show (a+2)*(b+2)*x^(a+1)*y^(b+1) =
        ((a+1+1)*x^(a+1))*((b+1+1)*y^(b+1)) by ring]
    simpa only [Nat.cast_mul] using hf
  exact two_complete hH ht hb hg hc (Nat.succ_pos k) hx ox hxy.le
    (ray_nat (ox.pow.mul oy.pow) hfi he)

/-- All odd parts of shape p² q³, with no upper cutoff on n. -/
theorem exclude_square_cube (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q) :
    a (2^k*(p^2*q^3)) ≠ (σ 1 (2^k*(p^2*q^3)) : ℤ) := by
  rcases lt_or_gt_of_ne hne with ho|ho
  · exact pair_no_hit (H:=164) (a:=1) (b:=2) (by decide) (by decide) (by decide)
      (by decide) cert23 k hp hq op oq ho
  · rw [mul_comm (p^2) (q^3)]
    exact pair_no_hit (H:=164) (a:=2) (b:=1) (by decide) (by decide) (by decide)
      (by decide) cert32 k hq hp oq op ho

/-- All odd parts of shape p⁴ q⁴, with no upper cutoff on n. -/
theorem exclude_four_four (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q) :
    a (2^k*(p^4*q^4)) ≠ (σ 1 (2^k*(p^4*q^4)) : ℤ) := by
  rcases lt_or_gt_of_ne hne with ho|ho
  · exact pair_no_hit (H:=381) (a:=3) (b:=3) (by decide) (by decide) (by decide)
      (by decide) cert44 k hp hq op oq ho
  · rw [mul_comm (p^4) (q^4)]
    exact pair_no_hit (H:=381) (a:=3) (b:=3) (by decide) (by decide) (by decide)
      (by decide) cert44 k hq hp oq op ho


/-! ### Three-prime certificate

There are two remaining powers y^(b+1) and z^(c+1), y≤z. The initial
cutoff Y bounds y by the prefix inequality. From 2^h ≤ 2 u y^(b+1) z^(c+1)
we also have a computable dyadic lower bound Z on z. The middle variable
is then in a (usually much shorter) interval found by geometric estimates.
-/
def midY (h b c u v w : ℕ) :=
  2*rLeft h u / rGap h ((b+2)*(c+2)) u v w + 1

def lowZ (h b c u Y : ℕ) :=
  max 2 (2^((2^h/(2*u*Y^(b+1))).log2 / (c+1)))

def midLower (h b c u v w : ℕ) :=
  rRight h ((b+1)*(c+2)) v w / rGap h ((b+2)*(c+2)) u v w

def midUpper (h b c u v w : ℕ) :=
  let Y := midY h b c u v w
  let Z := lowZ h b c u Y
  let d := rRight h ((b+1)*(c+2)) v w
  let g := rGap h ((b+2)*(c+2)) u v w
  min Y ((rLeft h u * Y + d*(Z-1)) / (g*(Z-1)) + 1)

theorem lowZ_bound {h b c u Y y z : ℕ} (hz : 2≤z) (hy : y≤Y)
    (hb : 2^h ≤ 2*(u*y^(b+1)*z^(c+1))) : lowZ h b c u Y ≤ z := by
  unfold lowZ
  apply max_le hz
  let m := 2^h/(2*u*Y^(b+1))
  have hm : m ≤ z^(c+1) := by
    apply Nat.div_le_of_le_mul
    apply le_trans hb
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))
  by_cases hm0 : m=0
  · change 2^(m.log2 / (c+1)) ≤ z
    simp [hm0,show 1≤z by omega]
  apply (Nat.pow_le_pow_iff_left (show c+1≠0 by omega)).mp
  rw [← pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self m.log2 (c+1)))
    (le_trans (Nat.log2_self_le hm0) hm)

/-- Isolate the middle digit of a solution between rigorous bounds. -/
theorem mid_bounds {h b c u v w y z : ℕ} (hv : 0<v) (hw : 0<w)
    (hy : 1≤y) (hz : 2≤z)
    (hfin : 2^h ≤ 2*(u*y^(b+1)*z^(c+1)))
    (hn : NearPrefix h ((b+2)*(c+2)) u v w y 2)
    (hn' : NearPrefix h (c+2) (u*y^(b+1)) (v*rf (b+1) y) (w*rs (b+1) y) z 1) :
    midLower h b c u v w < y ∧ y ≤ midUpper h b c u v w := by
  let Y := midY h b c u v w
  let Z := lowZ h b c u Y
  let g := rGap h ((b+2)*(c+2)) u v w
  let d := rRight h ((b+1)*(c+2)) v w
  let g' := rGap h (c+2) (u*y^(b+1)) (v*rf (b+1) y) (w*rs (b+1) y)
  let s := rRight h (c+2) (v*rf b y) (w*rs b y)
  have hY : y≤Y := near_bound hn
  have hZ : Z≤z := lowZ_bound hz hY hfin
  have hZ1 : 0 < Z-1 := by unfold Z lowZ;omega
  have hg : 0 < g := Nat.sub_pos_of_lt hn.1
  have hg' : 0 < g' := Nat.sub_pos_of_lt hn'.1
  have he : g*y^(b+1) = g' + s := by
    have hi := hn'.1
    rw [rRight_step,rLeft_step] at hi
    unfold g g' s rGap
    rw [Nat.sub_mul,rRight_step,rLeft_step]
    omega
  have hy0 : 0<y^(b+1) := by positivity
  constructor
  · have hl := rp_geometric b hy
    have hh : d*y^b ≤ s := by
      unfold s d rRight
      calc
        _ = rAlpha h*(v*((b+1)*y^b))*(c+2)+rBeta h*(w*y^b) := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ hl.2.2.1))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl.2.2.2))
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    apply Nat.lt_of_mul_lt_mul_right (a:=y^b)
    change d*y^b < y*g*y^b
    rw [show y*g*y^b=g*y^(b+1) by ring]
    omega
  · have hs : s * (y-1) < d * y^(b+1) :=
      (rTail h (c+2) v w b y (by omega) hv hw hy).2
    have ht : g' * (Z-1) ≤ rLeft h u * y^(b+1) := by
      have hq := hn'.2
      rw [one_mul,rLeft_step] at hq
      exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hZ 1)) hq
    have hi : (y-1)*(g*(Z-1)) ≤ rLeft h u * Y + d*(Z-1) := by
      apply Nat.le_of_mul_le_mul_right _ hy0
      calc
        _ = (g*y^(b+1))*(y-1)*(Z-1) := by ring
        _ = (g'*(Z-1))*(y-1) + (s*(y-1))*(Z-1) := by rw [he];ring
        _ ≤ (rLeft h u*y^(b+1))*Y + (d*y^(b+1))*(Z-1) :=
          Nat.add_le_add (Nat.mul_le_mul ht (by omega)) (Nat.mul_le_mul_right _ hs.le)
        _ = _ := by ring
    have hr := (Nat.le_div_iff_mul_le (show 0<g*(Z-1) by positivity)).mpr hi
    exact le_min hY (show y ≤ (rLeft h u*Y + d*(Z-1))/(g*(Z-1))+1 by omega)

def threePoint (h b c u v w y : ℕ) : Bool :=
  !rGood y || lastReject h c (u*y^(b+1)) (v*rf (b+1) y) (w*rs (b+1) y)

def threeInner (h b c u v w x : ℕ) : Bool :=
  let g := rGap h ((b+2)*(c+2)) u v w
  let lo := max x (midLower h b c u v w)
  let hi := midUpper h b c u v w
  let start := (lo+1)/2
  g == 0 || rAll (fun i => threePoint h b c u v w (2*(start+i)+1)) ((hi+1)/2-start)

def threeRow (a b c h : ℕ) : Bool :=
  let t := (a+2)*((b+2)*(c+2))
  rAll (fun i =>
    let x := 2*i+3;
    !rGood x || threeInner h b c (t*x^(a+1)) (rf (a+1) x) (rs (a+1) x) x)
      (rXCount h 3 t)

theorem threeInner_false {h b c u v w x y z : ℕ} (hv : 0<v) (hw : 0<w)
    (hy : y.Prime) (oy : Odd y) (hxy : x<y) (hyz : y≤z)
    (hfin : 2^h ≤ 2*(u*y^(b+1)*z^(c+1)))
    (hn : NearPrefix h ((b+2)*(c+2)) u v w y 2)
    (he : rRight h 1 (v*rf (b+1) y * rf (c+1) z) (w*rs (b+1) y * rs (c+1) z) =
      rLeft h (u*y^(b+1)*z^(c+1))) : threeInner h b c u v w x = false := by
  have hyy := hy.two_le
  have ht := rp_order (b+1) (by omega : 1≤y)
  have hv' := Nat.mul_pos hv (lt_of_lt_of_le ht.1 ht.2.1)
  have hw' := Nat.mul_pos hw ht.1
  have hn' := near_last hv' hw' (by omega : 1≤z) he
  obtain ⟨lo,hi⟩ := mid_bounds hv hw (by omega : 1≤y) (by omega : 2≤z) hfin hn hn'
  have hg : rGap h ((b+2)*(c+2)) u v w ≠ 0 := (Nat.sub_pos_of_lt hn.1).ne'
  obtain ⟨j,hj⟩ := oy
  let i := j - (max x (midLower h b c u v w)+1)/2
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [threeInner,hg,beq_iff_eq,Bool.or_eq_true,false_or] at hc
  have hp := rAll_point hc (i:=i) (by unfold i;omega)
  rw [show 2*((max x (midLower h b c u v w)+1)/2+i)+1 = y by unfold i;omega,
    threePoint,rGood_prime hy,lastReject_false hv' hw' (by omega : 1≤z) he] at hp
  contradiction


/-- Splitting at block boundaries only reduces the peak memory required
for kernel conversion, and does not alter the tested set. -/
theorem rAll_append (test : ℕ → Bool) (n m : ℕ)
    (ha : rAll test n = true) (hb : rAll (fun i => test (n+i)) m = true) :
    rAll test (n+m) = true := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [rAll,Bool.and_eq_true] at hb
    rw [Nat.add_succ,rAll,Bool.and_eq_true]
    exact ⟨hb.1,ih hb.2⟩

section
set_option Elab.async true
set_option maxHeartbeats 400000000

theorem block122_35 : rAll (fun k => threeRow 0 1 1 (0+k+1)) 35 = true := by decide +kernel

theorem block122_43 : rAll (fun k => threeRow 0 1 1 (35+k+1)) 8 = true := by decide +kernel

theorem block122_51 : rAll (fun k => threeRow 0 1 1 (43+k+1)) 8 = true := by decide +kernel

theorem block122_57 : rAll (fun k => threeRow 0 1 1 (51+k+1)) 6 = true := by decide +kernel

theorem block122_60 : rAll (fun k => threeRow 0 1 1 (57+k+1)) 3 = true := by decide +kernel

theorem block122_61 : rAll (fun k => threeRow 0 1 1 (60+k+1)) 1 = true := by decide +kernel

theorem block122_80 : rAll (fun k => threeRow 0 1 1 (61+k+1)) 19 = true := by decide +kernel

theorem block122_99 : rAll (fun k => threeRow 0 1 1 (80+k+1)) 19 = true := by decide +kernel

theorem block122_149 : rAll (fun k => threeRow 0 1 1 (99+k+1)) 50 = true := by decide +kernel

theorem block122_189 : rAll (fun k => threeRow 0 1 1 (149+k+1)) 40 = true := by decide +kernel

theorem block122_229 : rAll (fun k => threeRow 0 1 1 (189+k+1)) 40 = true := by decide +kernel

theorem block122_261 : rAll (fun k => threeRow 0 1 1 (229+k+1)) 32 = true := by decide +kernel

theorem cert122 : rAll (fun k => threeRow 0 1 1 (k+1)) 261 = true := by
  have h0 : rAll (fun k => threeRow 0 1 1 (k+1)) 0 = true := rfl
  have h35 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 0 35 h0 block122_35
  have h43 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 35 8 h35 block122_43
  have h51 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 43 8 h43 block122_51
  have h57 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 51 6 h51 block122_57
  have h60 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 57 3 h57 block122_60
  have h61 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 60 1 h60 block122_61
  have h80 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 61 19 h61 block122_80
  have h99 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 80 19 h80 block122_99
  have h149 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 99 50 h99 block122_149
  have h189 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 149 40 h149 block122_189
  have h229 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 189 40 h189 block122_229
  have h261 := rAll_append (fun k => threeRow 0 1 1 (k+1)) 229 32 h229 block122_261
  exact h261

theorem block212_35 : rAll (fun k => threeRow 1 0 1 (0+k+1)) 35 = true := by decide +kernel

theorem block212_43 : rAll (fun k => threeRow 1 0 1 (35+k+1)) 8 = true := by decide +kernel

theorem block212_51 : rAll (fun k => threeRow 1 0 1 (43+k+1)) 8 = true := by decide +kernel

theorem block212_57 : rAll (fun k => threeRow 1 0 1 (51+k+1)) 6 = true := by decide +kernel

theorem block212_60 : rAll (fun k => threeRow 1 0 1 (57+k+1)) 3 = true := by decide +kernel

theorem block212_61 : rAll (fun k => threeRow 1 0 1 (60+k+1)) 1 = true := by decide +kernel

theorem block212_80 : rAll (fun k => threeRow 1 0 1 (61+k+1)) 19 = true := by decide +kernel

theorem block212_99 : rAll (fun k => threeRow 1 0 1 (80+k+1)) 19 = true := by decide +kernel

theorem block212_149 : rAll (fun k => threeRow 1 0 1 (99+k+1)) 50 = true := by decide +kernel

theorem block212_189 : rAll (fun k => threeRow 1 0 1 (149+k+1)) 40 = true := by decide +kernel

theorem block212_229 : rAll (fun k => threeRow 1 0 1 (189+k+1)) 40 = true := by decide +kernel

theorem block212_261 : rAll (fun k => threeRow 1 0 1 (229+k+1)) 32 = true := by decide +kernel

theorem cert212 : rAll (fun k => threeRow 1 0 1 (k+1)) 261 = true := by
  have h0 : rAll (fun k => threeRow 1 0 1 (k+1)) 0 = true := rfl
  have h35 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 0 35 h0 block212_35
  have h43 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 35 8 h35 block212_43
  have h51 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 43 8 h43 block212_51
  have h57 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 51 6 h51 block212_57
  have h60 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 57 3 h57 block212_60
  have h61 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 60 1 h60 block212_61
  have h80 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 61 19 h61 block212_80
  have h99 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 80 19 h80 block212_99
  have h149 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 99 50 h99 block212_149
  have h189 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 149 40 h149 block212_189
  have h229 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 189 40 h189 block212_229
  have h261 := rAll_append (fun k => threeRow 1 0 1 (k+1)) 229 32 h229 block212_261
  exact h261

theorem block221_35 : rAll (fun k => threeRow 1 1 0 (0+k+1)) 35 = true := by decide +kernel

theorem block221_43 : rAll (fun k => threeRow 1 1 0 (35+k+1)) 8 = true := by decide +kernel

theorem block221_51 : rAll (fun k => threeRow 1 1 0 (43+k+1)) 8 = true := by decide +kernel

theorem block221_57 : rAll (fun k => threeRow 1 1 0 (51+k+1)) 6 = true := by decide +kernel

theorem block221_60 : rAll (fun k => threeRow 1 1 0 (57+k+1)) 3 = true := by decide +kernel

theorem block221_61 : rAll (fun k => threeRow 1 1 0 (60+k+1)) 1 = true := by decide +kernel

theorem block221_80 : rAll (fun k => threeRow 1 1 0 (61+k+1)) 19 = true := by decide +kernel

theorem block221_99 : rAll (fun k => threeRow 1 1 0 (80+k+1)) 19 = true := by decide +kernel

theorem block221_149 : rAll (fun k => threeRow 1 1 0 (99+k+1)) 50 = true := by decide +kernel

theorem block221_189 : rAll (fun k => threeRow 1 1 0 (149+k+1)) 40 = true := by decide +kernel

theorem block221_229 : rAll (fun k => threeRow 1 1 0 (189+k+1)) 40 = true := by decide +kernel

theorem block221_261 : rAll (fun k => threeRow 1 1 0 (229+k+1)) 32 = true := by decide +kernel

theorem cert221 : rAll (fun k => threeRow 1 1 0 (k+1)) 261 = true := by
  have h0 : rAll (fun k => threeRow 1 1 0 (k+1)) 0 = true := rfl
  have h35 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 0 35 h0 block221_35
  have h43 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 35 8 h35 block221_43
  have h51 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 43 8 h43 block221_51
  have h57 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 51 6 h51 block221_57
  have h60 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 57 3 h57 block221_60
  have h61 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 60 1 h60 block221_61
  have h80 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 61 19 h61 block221_80
  have h99 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 80 19 h80 block221_99
  have h149 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 99 50 h99 block221_149
  have h189 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 149 40 h149 block221_189
  have h229 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 189 40 h189 block221_229
  have h261 := rAll_append (fun k => threeRow 1 1 0 (k+1)) 229 32 h229 block221_261
  exact h261

end


theorem three_complete {a b c h x y z : ℕ} (ht : (a+2)*((b+2)*(c+2))=18)
    (hc : rAll (fun k => threeRow a b c (k+1)) 261 = true)
    (hh : 1≤h) (hx : x.Prime) (hy : y.Prime) (ox : Odd x) (oy : Odd y)
    (hxy : x<y) (hyz : y<z)
    (he : rRight h 1 (rf (a+1) x * rf (b+1) y * rf (c+1) z)
      (rs (a+1) x * rs (b+1) y * rs (c+1) z) =
      rLeft h (18*x^(a+1)*y^(b+1)*z^(c+1))) : False := by
  have hx3 : 3≤x := by have := hx.two_le;rw [Nat.odd_iff] at ox;omega
  have hx1 : 1≤x := by omega
  have hy1 : 1≤y := by omega
  have hz1 : 1≤z := by omega
  have hxo := rp_order (a+1) hx1
  have hyo := rp_order (b+1) hy1
  have hzo := rp_order (c+1) hz1
  have hf := hxo.2.2 (by omega)
  have hv := lt_trans hxo.1 hf
  have hv' := Nat.mul_pos hv (lt_of_lt_of_le hyo.1 hyo.2.1)
  have hw' := Nat.mul_pos hxo.1 hyo.1
  have hs' := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf hyo.1) (Nat.mul_le_mul_left _ hyo.2.1)
  have hs'' := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs' hzo.1) (Nat.mul_le_mul_left _ hzo.2.1)
  have hn3 := near_last hv' hw' hz1 he
  have hn2 := near_prev (e:=b) (by omega : 0<c+2) hv hxo.1 hy1 hyz.le hn3
  have hn : NearPrefix h 18 18 1 1 x 3 := by
    have hn2' : NearPrefix h ((b+2)*(c+2)) (18*x^(a+1))
        (1*rf (a+1) x) (1*rs (a+1) x) y 2 := by simpa only [one_mul] using hn2
    have hr := near_prev (e:=a) (by positivity) (by decide) (by decide) hx1 hxy.le hn2'
    rwa [ht] at hr
  have hfin : 2^h ≤ 2*(18*x^(a+1)*y^(b+1)*z^(c+1)) := by
    by_cases hp : 2≤h
    · exact finish_bound hp hs'' he
    · rw [show h=1 by omega, pow_one]
      exact Nat.le_mul_of_pos_right _ (by positivity)
  have hlim : h<262 := by
    by_contra! hge
    have hp : 2≤h := by omega
    have hexp := exp_clamp (t:=18) (by decide : 2≤262) hge (by decide) (by decide)
    have h1 : 18*x^(a+1) ≤ 18*(128*h)^(a+1) := by
      have hi := prefix_growth (e:=a+1) (d:=0) hp (by decide) hn (by decide) (by decide)
        (by simp) hexp
      simpa using hi
    let d := a+1+(a+1+1)*(b+1)
    have heq : d+(d+1)*(c+1)+1=18 := by
      unfold d
      rw [← ht];ring
    have hd : d≤18-1 := by omega
    have ha : a+1≤18-1 := by unfold d at hd;omega
    have h2 : 18*x^(a+1)*y^(b+1) ≤ 18*(128*h)^d :=
      prefix_growth (e:=b+1) hp (lt_of_lt_of_le hf (Nat.le_mul_of_pos_right _ (by positivity)))
        hn2 (by decide) ha h1 hexp
    have h3 := prefix_growth (e:=c+1) hp (lt_of_lt_of_le hs'
      (Nat.le_mul_of_pos_right _ (by positivity))) hn3 (by decide) hd h2 hexp
    rw [show d+(d+1)*(c+1)=18-1 by omega] at h3
    rw [mul_assoc 4] at hexp
    omega
  obtain ⟨i,hi,hxi⟩ := reduced_first hx3 ox hn
  have row := rAll_point hc (i:=h-1) (by omega)
  rw [Nat.sub_add_cancel hh,threeRow] at row
  rw [ht] at row
  have entry := rAll_point row hi
  dsimp only at entry
  rw [hxi,rGood_prime hx,threeInner_false hv hxo.1 hy oy hxy hyz.le hfin hn2 he] at entry
  contradiction

theorem triple_no_hit {a b c x y z : ℕ} (ht : (a+2)*((b+2)*(c+2))=18)
    (hc : rAll (fun k => threeRow a b c (k+1)) 261 = true)
    (k : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (hxy : x<y) (hyz : y<z) :
    OeisA245212.a (2^k*(x^(a+1)*y^(b+1)*z^(c+1))) ≠
      (σ 1 (2^k*(x^(a+1)*y^(b+1)*z^(c+1))) : ℤ) := by
  intro he
  have cp := (((Nat.coprime_primes hx hy).mpr hxy.ne).pow_left (a+1)).pow_right (b+1)
  have cp' := ((((Nat.coprime_primes hx hz).mpr (hxy.trans hyz).ne).pow_left (a+1)).mul_left
    (((Nat.coprime_primes hy hz).mpr hyz.ne).pow_left (b+1))).pow_right (c+1)
  have hf := ((prime_polys hx (a+1)).mul (prime_polys hy (b+1)) cp).mul
    (prime_polys hz (c+1)) cp'
  have hfi : Fingerprint (x^(a+1)*y^(b+1)*z^(c+1))
      (↑(18*x^(a+1)*y^(b+1)*z^(c+1) : ℕ))
      (↑(rf (a+1) x * rf (b+1) y * rf (c+1) z : ℕ))
      (↑(rs (a+1) x * rs (b+1) y * rs (c+1) z : ℕ)) := by
    rw [show 18*x^(a+1)*y^(b+1)*z^(c+1) =
        ((a+1+1)*x^(a+1))*((b+1+1)*y^(b+1))*((c+1+1)*z^(c+1)) by rw [← ht];ring]
    simpa only [Nat.cast_mul] using hf
  exact three_complete ht hc (Nat.succ_pos k) hx hy ox oy hxy hyz
    (ray_nat ((ox.pow.mul oy.pow).mul oz.pow) hfi he)


theorem ordered_square_square_prime (k : ℕ) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (hpq : p<q) (hpr : p≠r) (hqr : q≠r) :
    a (2^k*(p^2*q^2*r)) ≠ (σ 1 (2^k*(p^2*q^2*r)) : ℤ) := by
  rcases lt_or_gt_of_ne hpr with h|h
  · rcases lt_or_gt_of_ne hqr with g|g
    · simpa only [show (0:ℕ)+1=1 by rfl,pow_one] using triple_no_hit (a:=1) (b:=1) (c:=0) (by decide) cert221 k hp hq hr op oq orr hpq g
    · rw [mul_right_comm (p^2) (q^2) r]
      simpa only [show (0:ℕ)+1=1 by rfl,pow_one] using triple_no_hit (a:=1) (b:=0) (c:=1) (by decide) cert212 k hp hr hq op orr oq h g
  · rw [mul_comm (p^2*q^2) r, ← mul_assoc r (p^2) (q^2)]
    simpa only [show (0:ℕ)+1=1 by rfl,pow_one] using triple_no_hit (a:=0) (b:=1) (c:=1) (by decide) cert122 k hr hp hq orr op oq h hpq

/-- All odd parts p² q² r, including each placement of the first power. -/
theorem exclude_square_square_prime (k : ℕ) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    a (2^k*(p^2*q^2*r)) ≠ (σ 1 (2^k*(p^2*q^2*r)) : ℤ) := by
  rcases lt_or_gt_of_ne hpq with h|h
  · exact ordered_square_square_prime k hp hq hr op oq orr h hpr hqr
  · rw [mul_comm (p^2) (q^2)]
    exact ordered_square_square_prime k hq hp hr oq op orr h hqr hpr


/-! ### Consequences for the multiplicity of the odd part -/
theorem odd_mem_support {m p : ℕ} (hm : Odd m) (hp : p∈m.primeFactors) : Odd p := by
  obtain ⟨d,hd⟩ := (Nat.mem_primeFactors.mp hp).2.1
  rw [hd] at hm
  exact (Nat.odd_mul.mp hm).1

theorem four_support_sum {m p q r s : ℕ} (hp : p ∈ m.primeFactors)
    (hq : q ∈ m.primeFactors) (hr : r ∈ m.primeFactors) (hs : s ∈ m.primeFactors)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hsp : s ≠ p) (hsq : s ≠ q) (hsr : s ≠ r) :
    m.factorization s + (m.factorization r + (m.factorization p + m.factorization q)) ≤
      Omega m := by
  have hsub : ({s,r,p,q}:Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have ht := Finset.sum_le_sum_of_subset (f:=fun x => m.factorization x) hsub
  simpa [hrp,hrq,hpq,hsp,hsq,hsr,Omega,SupportSum] using ht

theorem square_omega_sixteen (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hs : ∃ t : ℕ, m=t^2) :
    16 ≤ Omega m := by
  obtain ⟨u,rfl,hu⟩ := square_solution_shape k hm ha hs
  have ou : Odd u := by
    by_contra! h
    exact Nat.not_even_iff_odd.mpr hm ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by decide))
  have hb := omega_fourth k ou hm1 ha
  rw [omega_power (by decide)] at hb ⊢
  rw [Nat.even_iff] at hu
  by_contra! h
  have hu2 : Omega u = 2 := by omega
  have hu1 : u ≠ 1 := by intro e; simp [e] at hm1
  have hu0 : u ≠ 0 := by intro e; simp [e] at hm1
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu1
  have pm : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hu0⟩
  have op := odd_mem_support ou pm
  by_cases hq : ∃ q ∈ u.primeFactors, q≠p
  · obtain ⟨q,qm,hqp⟩ := hq
    have hl : u.factorization p + u.factorization q ≤ Omega u :=
      two_support_sum pm qm hqp.symm (fun _ e => e)
    have hp' := support_pos pm
    have hq' := support_pos qm
    have ef : u.factorization p=1 := by omega
    have eg : u.factorization q=1 := by omega
    have hset : u.primeFactors = {p,q} := by
      ext r
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hr
        by_contra! hne
        have := three_support_sum pm qm hr hqp.symm hne.1 hne.2
        have := support_pos hr
        omega
      · rintro (rfl|rfl) <;> assumption
    have he : u=p*q := by
      calc
        u = ∏ r ∈ u.primeFactors, r^(u.factorization r) :=
          Nat.prod_primeFactors_pow_factorization hu0
        _ = p*q := by rw [hset];simp [hqp.symm,ef,eg]
    rw [he,mul_pow p q] at ha
    exact exclude_four_four k hp (Nat.mem_primeFactors.mp qm).1 op
      (odd_mem_support ou qm) hqp.symm ha
  · push Not at hq
    have hset : u.primeFactors = {p} := by
      ext r
      rw [Finset.mem_singleton]
      exact ⟨hq r,by rintro rfl;exact pm⟩
    have he : u=p^2 := by
      unfold Omega SupportSum at hu2
      rw [hset, Finset.sum_singleton] at hu2
      change u.factorization p = 2 at hu2
      calc
        u = ∏ r ∈ u.primeFactors, r^(u.factorization r) :=
          Nat.prod_primeFactors_pow_factorization hu0
        _ = p^2 := by rw [hset, Finset.prod_singleton, hu2]
    rw [he,← pow_mul] at ha
    exact exclude_one_odd_prime k hp op (by decide : 0<2*4) ha


/-- Any counterexample has at least six odd prime factors counted with
multiplicity. This is not an assertion that such a counterexample exists. -/
theorem omega_at_least_six (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    6 ≤ Omega m := by
  have hf := omega_at_least_five k hm hm1 ha
  rcases fourth_or_two_mod_four k hm ha with ⟨u,rfl⟩|⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
  · exact le_trans (by decide) (square_omega_sixteen k hm hm1 ha
      ⟨u^2,by rw [← pow_mul]⟩)
  by_contra! ht
  have hpq : p ≠ q := by intro h;subst q;omega
  have hl : m.factorization p + m.factorization q ≤ Omega m :=
    two_support_sum hp hq hpq (fun _ e => e)
  have ep' : m.factorization p = 2 := by omega
  have op := odd_mem_support hm hp
  have oq := odd_mem_support hm hq
  by_cases hthird : ∃ r ∈ m.primeFactors, r ≠ p ∧ m.factorization r % 4 = 2
  · obtain ⟨r,hr,hrp,er⟩ := hthird
    have hrq : r≠q := by intro e;subst r;omega
    have h3 := three_support_sum hp hq hr hpq hrp hrq
    have er' : m.factorization r = 2 := by omega
    have eq' : m.factorization q = 1 := by omega
    have hset : m.primeFactors = {r,p,q} := by
      ext s
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hs
        by_contra! hne
        have := four_support_sum hp hq hr hs hpq hrp hrq hne.2.1 hne.2.2 hne.1
        have := support_pos hs
        omega
      · rintro (rfl|rfl|rfl) <;> assumption
    have he : m=r^2*p^2*q := by
      calc
        m = ∏ s ∈ m.primeFactors, s^(m.factorization s) :=
          Nat.prod_primeFactors_pow_factorization (by omega)
        _ = r^2*p^2*q := by rw [hset];simp [hrp,hrq,hpq,er',ep',eq',mul_assoc]
    rw [he] at ha
    exact exclude_square_square_prime k (Nat.mem_primeFactors.mp hr).1
      (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1
      (odd_mem_support hm hr) op oq hrp hrq hpq ha
  · push Not at hthird
    have hR := ((single_supply k hm ha hp ep hthird).2.2 ep').1
    have hset : m.primeFactors = {p,q} := by
      ext r
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hr
        by_contra! hne
        have h2 : m.factorization r % 2 + m.factorization q % 2 ≤ R m :=
          two_support_sum hr hq hne.2 (fun _ e => e%2)
        have := three_support_sum hp hq hr hpq hne.1 hne.2
        have := support_pos hr
        have := hthird r hr hne.1
        omega
      · rintro (rfl|rfl) <;> assumption
    have eq' : m.factorization q = 3 := by
      unfold Omega SupportSum at hf
      simp [hset,hpq,ep'] at hf
      omega
    have he : m=p^2*q^3 := by
      calc
        m = ∏ s ∈ m.primeFactors, s^(m.factorization s) :=
          Nat.prod_primeFactors_pow_factorization (by omega)
        _ = p^2*q^3 := by rw [hset];simp [hpq,ep',eq']
    rw [he] at ha
    exact exclude_square_cube k (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1 op oq hpq ha


/-! ### Effective bound for arbitrary nonempty fixed exponent patterns

A list entry (p,e) represents the positive prime power p^(e+1).
The primes are strictly increasing. No finite search is claimed for
the general pattern; our bound on h depends on its divisor count. -/
def signatureOK (lower : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_)::tail => lower≤p ∧ p.Prime ∧ Odd p ∧ signatureOK (p+1) tail

def sigT : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,e)::tail => (e+2) * sigT tail
def sigM : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::tail => p^(e+1) * sigM tail
def sigF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::tail => rf (e+1) p * sigF tail
def sigS : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::tail => rs (e+1) p * sigS tail

theorem sigT_pos (l : List (ℕ × ℕ)) : 0 < sigT l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    rw [sigT];positivity

theorem sig_coprime {p lower : ℕ} (hp : p.Prime) (hlo : p<lower)
    {l : List (ℕ × ℕ)} (hok : signatureOK lower l) : p.Coprime (sigM l) := by
  induction l generalizing lower with
  | nil => simp [sigM]
  | cons pe tail ih =>
    obtain ⟨x,e⟩ := pe
    rw [signatureOK] at hok
    rw [sigM]
    exact (((Nat.coprime_primes hp hok.2.1).mpr (by omega)).pow_right (e+1)).mul_right
      (ih (by omega : p<x+1) hok.2.2.2)

theorem sig_fp {lower : ℕ} {l : List (ℕ × ℕ)} (hok : signatureOK lower l) :
    Odd (sigM l) ∧ Fingerprint (sigM l) (↑(sigT l * sigM l) : ℤ) (sigF l) (sigS l) := by
  induction l generalizing lower with
  | nil => simp [sigT,sigM,sigF,sigS,Fingerprint,P,F,S]
  | cons pe tail ih =>
    obtain ⟨x,e⟩ := pe
    rw [signatureOK] at hok
    obtain ⟨ho,hf⟩ := ih hok.2.2.2
    have hcp := (sig_coprime hok.2.1 (by omega : x<x+1) hok.2.2.2).pow_left (e+1)
    have hh := (prime_polys hok.2.1 (e+1)).mul hf hcp
    rw [sigM,sigT,sigF,sigS]
    refine ⟨hok.2.2.1.pow.mul ho,?_⟩
    rw [show (e+2)*sigT tail*(x^(e+1)*sigM tail) =
      ((e+1+1)*x^(e+1))*(sigT tail*sigM tail) by ring]
    simpa only [Nat.cast_mul] using hh

def sigHit (h u v w : ℕ) (l : List (ℕ × ℕ)) :=
  rRight h 1 (v*sigF l) (w*sigS l) = rLeft h (u*sigM l)

theorem sig_peel {h u v w x e : ℕ} {l : List (ℕ × ℕ)}
    (he : sigHit h u v w ((x,e)::l)) :
    sigHit h (u*x^(e+1)) (v*rf (e+1) x) (w*rs (e+1) x) l := by
  simpa only [sigHit,sigM,sigF,sigS,mul_assoc] using he

theorem sig_near {h u v w x e : ℕ} {l : List (ℕ × ℕ)}
    (hv : 0<v) (hw : 0<w) (hx : x.Prime) (ho : signatureOK (x+1) l)
    (he : sigHit h u v w ((x,e)::l)) :
    NearPrefix h (sigT ((x,e)::l)) u v w x (l.length+1) := by
  induction l generalizing u v w x e with
  | nil =>
    rw [sigT,sigT,mul_one]
    have hh := sig_peel he
    simp only [sigHit,sigM,sigF,sigS,mul_one] at hh
    exact near_last hv hw hx.pos hh
  | cons pe tail ih =>
    obtain ⟨y,b⟩ := pe
    rw [signatureOK] at ho
    have hh := rp_order (e+1) hx.pos
    have hv' := Nat.mul_pos hv (lt_of_lt_of_le hh.1 hh.2.1)
    have nh := ih hv' (Nat.mul_pos hw hh.1) ho.2.1 ho.2.2.2 (sig_peel he)
    rw [sigT,List.length_cons]
    exact near_prev (sigT_pos _) hv hw hx.pos (by omega) nh

theorem variable_prefix_growth {h K t d r u v w x n e : ℕ} (hh : 2≤h) (hs : w<v*r)
    (hn : NearPrefix h r u v w x n) (ht : 2*n*t < K) (hd : d≤t-1)
    (hprev : u ≤ t*(K*h)^d) (hexp : 4*t*(K*h)^(t-1) < 2^h) :
    u*x^e ≤ t*(K*h)^(d+(d+1)*e) := by
  have hK : 0<K := by omega
  have hp : 0 < K*h := by positivity
  have ha : 4*u < 2^h := by
    apply lt_of_le_of_lt _ hexp
    rw [mul_assoc 4]
    exact Nat.mul_le_mul_left _ (le_trans hprev (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hd)))
  have hx : x ≤ (K*h)^(d+1) := by
    have h1 := gap_step_bound hh hs hn ha
    have he : 2*n*h*u < (K*h)^(d+1) := by
      calc
        _ ≤ 2*n*h*(t*(K*h)^d) := Nat.mul_le_mul_left _ hprev
        _ = 2*n*t*(h*(K*h)^d) := by ring
        _ < K*(h*(K*h)^d) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
        _ = _ := by rw [pow_succ];ring
    omega
  rw [pow_add,pow_mul,← mul_assoc]
  exact Nat.mul_le_mul hprev (Nat.pow_le_pow_left hx _)

theorem variable_exp_clamp {h H K t : ℕ} (hH : 2≤H) (hlo : H≤h)
    (hb : 4*t*(K*H)^(t-1) < 2^H) (hg : (H+1)^(t-1) ≤ 2*H^(t-1)) :
    4*t*(K*h)^(t-1) < 2^h := by
  induction h, hlo using Nat.le_induction with
  | base => exact hb
  | succ h hh ih =>
    have hu : (K*(h+1))^(t-1) ≤ 2*(K*h)^(t-1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H^(t-1) by positivity)
      calc
        _ = (K*(h+1)*H)^(t-1) := (mul_pow _ _ _).symm
        _ ≤ (K*h*(H+1))^(t-1) := Nat.pow_le_pow_left (by rw [mul_assoc K,mul_assoc K]; exact Nat.mul_le_mul_left K (by nlinarith only [hh])) _
        _ = (K*h)^(t-1) * (H+1)^(t-1) := mul_pow _ _ _
        _ ≤ (K*h)^(t-1) * (2*H^(t-1)) := Nat.mul_le_mul_left _ hg
        _ = _ := by ring
    rw [pow_succ]
    calc
      _ ≤ 4*t*(2*(K*h)^(t-1)) := Nat.mul_le_mul_left _ hu
      _ = 4*t*(K*h)^(t-1)*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)


theorem signature_contradiction {h u v w i t K lower : ℕ} {l : List (ℕ × ℕ)}
    (hh : 2≤h) (hi : 1 ≤ i) (ht : t = i*sigT l) (hK : 2*l.length*t < K)
    (hu : u≤t*(K*h)^(i-1)) (hw : 0<w) (hv : w≤v) (hs : w<v*sigT l)
    (ho : signatureOK lower l) (he : sigHit h u v w l)
    (hexp : 4*t*(K*h)^(t-1)<2^h) : False := by
  induction l generalizing i u v w lower with
  | nil =>
    simp only [sigHit,sigM,sigF,sigS,mul_one] at he
    simp only [sigT,mul_one] at hs ht
    have hfin := finish_bound hh hs he
    rw [← ht] at hu
    rw [mul_assoc 4] at hexp
    omega
  | cons pe tail ih =>
    obtain ⟨x,e⟩ := pe
    rw [signatureOK] at ho
    have hv0 := lt_of_lt_of_le hw hv
    have hn := sig_near hv0 hw ho.2.1 ho.2.2.2 he
    have hi' : i ≤ t := by rw [ht];exact Nat.le_mul_of_pos_right _ (sigT_pos _)
    rw [List.length_cons] at hK
    have hu' := variable_prefix_growth (e:=e+1) hh hs hn hK (Nat.sub_le_sub_right hi' 1) hu hexp
    have hid : i-1+(i-1+1)*(e+1) = i*(e+2)-1 := by
      rw [Nat.sub_add_cancel hi]
      have hEq : i*(e+2) = i+i*(e+1) := by ring
      omega
    rw [hid] at hu'
    have hrf := rp_order (e+1) ho.2.1.pos
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right _ hv)
      (Nat.mul_lt_mul_of_pos_left (hrf.2.2 (by omega)) hv0)
    have hs' := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ (sigT_pos tail))
    have hK' : 2*tail.length*t < K :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))) hK
    rw [sigT,← mul_assoc] at ht
    exact ih (Nat.mul_pos hi (Nat.succ_pos _)) ht hK' hu' (Nat.mul_pos hw hrf.1)
      hlt.le hs' ho.2.2.2 (sig_peel he)

/-- A general effective height estimate. This works for every nonempty
ordered odd-prime factorization, not just the three families certified here.
It does not bound the number or the exponents of distinct primes. -/
theorem fixed_pattern_bound (k : ℕ) {l : List (ℕ × ℕ)}
    (hne : l≠[]) (ho : signatureOK 3 l)
    (ha : a (2^k*sigM l) = (σ 1 (2^k*sigM l) : ℤ)) :
    2^(k+1) ≤ 4*sigT l*((2*l.length*sigT l+1)*(k+1))^(sigT l-1) := by
  have hp := sigT_pos l
  by_cases hh : 2≤k+1
  · have hv : 1<sigT l := by
      cases l with
      | nil => contradiction
      | cons pe tail =>
        obtain ⟨x,e⟩ := pe
        rw [sigT]
        have := Nat.le_mul_of_pos_right (e+2) (sigT_pos tail)
        omega
    obtain ⟨hm,hf⟩ := sig_fp ho
    have he : sigHit (k+1) (sigT l) 1 1 l := by
      simpa only [sigHit,one_mul] using ray_nat hm hf ha
    by_contra! h
    exact signature_contradiction (i:=1) hh (by decide) (by simp) (by omega) (by simp)
      (by decide) (by decide) (by simpa using hv) ho he h
  · rw [show k+1=1 by omega,pow_one]
    apply le_trans (b:=4*sigT l) (by omega)
    exact Nat.le_mul_of_pos_right _ (by positivity)

/-- A purely integral way of turning the bound into a finite cutoff H. -/
theorem fixed_pattern_cutoff (k : ℕ) {l : List (ℕ × ℕ)} {H : ℕ}
    (hne : l≠[]) (ho : signatureOK 3 l)
    (ha : a (2^k*sigM l) = (σ 1 (2^k*sigM l) : ℤ))
    (hH : 2≤H) (hb : 4*sigT l*((2*l.length*sigT l+1)*H)^(sigT l-1)<2^H)
    (hg : (H+1)^(sigT l-1) ≤ 2*H^(sigT l-1)) : k+1<H := by
  by_contra! h
  exact (not_lt_of_ge (fixed_pattern_bound k hne ho ha))
    (variable_exp_clamp hH h hb hg)

/- Dependency audit for Round 4. -/
#print axioms prime_polys
#print axioms rp_order
#print axioms rp_geometric
#print axioms ray_nat
#print axioms rRight_step
#print axioms rLeft_step
#print axioms rTail
#print axioms near_step
#print axioms near_last
#print axioms near_prev
#print axioms rChoice_eq
#print axioms near_bound
#print axioms dyadic_gap
#print axioms finish_bound
#print axioms gap_step_bound
#print axioms exp_clamp
#print axioms prefix_growth
#print axioms rAll_point
#print axioms rGood_prime
#print axioms lastReject_false
#print axioms reduced_first
#print axioms two_complete
#print axioms cert23
#print axioms cert32
#print axioms cert44
#print axioms pair_no_hit
#print axioms exclude_square_cube
#print axioms exclude_four_four
#print axioms lowZ_bound
#print axioms mid_bounds
#print axioms threeInner_false
#print axioms rAll_append
#print axioms block122_35
#print axioms block122_43
#print axioms block122_51
#print axioms block122_57
#print axioms block122_60
#print axioms block122_61
#print axioms block122_80
#print axioms block122_99
#print axioms block122_149
#print axioms block122_189
#print axioms block122_229
#print axioms block122_261
#print axioms cert122
#print axioms block212_35
#print axioms block212_43
#print axioms block212_51
#print axioms block212_57
#print axioms block212_60
#print axioms block212_61
#print axioms block212_80
#print axioms block212_99
#print axioms block212_149
#print axioms block212_189
#print axioms block212_229
#print axioms block212_261
#print axioms cert212
#print axioms block221_35
#print axioms block221_43
#print axioms block221_51
#print axioms block221_57
#print axioms block221_60
#print axioms block221_61
#print axioms block221_80
#print axioms block221_99
#print axioms block221_149
#print axioms block221_189
#print axioms block221_229
#print axioms block221_261
#print axioms cert221
#print axioms three_complete
#print axioms triple_no_hit
#print axioms ordered_square_square_prime
#print axioms exclude_square_square_prime
#print axioms odd_mem_support
#print axioms four_support_sum
#print axioms square_omega_sixteen
#print axioms omega_at_least_six
#print axioms sigT_pos
#print axioms sig_coprime
#print axioms sig_fp
#print axioms sig_peel
#print axioms sig_near
#print axioms variable_prefix_growth
#print axioms variable_exp_clamp
#print axioms signature_contradiction
#print axioms fixed_pattern_bound
#print axioms fixed_pattern_cutoff

end OeisA245212

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-! ## Round 5. All prime directions, and the complementary height problem.

We keep the preceding file intact. All bounds below are uniform in the
exponents. They do not give an absolute bound on the prime support.
-/

theorem s5_pos {b : ℕ} (hb : 0<b) : 0<S b := by
  unfold S
  exact_mod_cast ArithmeticFunction.sigma_pos 1 b hb.ne'

theorem fs5 {b : ℕ} (hb : 0<b) : S b ≤ F b :=
  (S_le_P b).trans (P_le_F hb)

theorem f5_pos {b : ℕ} (hb : 0<b) : 0<F b :=
  lt_of_lt_of_le (s5_pos hb) (fs5 hb)

theorem fp5_exponent {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (e:ℤ) * S (q^e) < F (q^e) := by
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    have hs := s5_pos (Nat.pow_pos hq.pos (n:=e))
    have hg : S (q^e) < (q:ℤ)^(e+1) := by
      have hq2 : 2≤(q:ℤ) := by exact_mod_cast hq.two_le
      nlinarith only [hs,hq2,S_geom hq e]
    rw [S_step hq, F_step hq, P_pp hq]
    push_cast
    linarith only [ih,hg]

/-- If a prime divides the number of divisors, a prime-power block has
exponent at least p-1. The weighted mean F/S detects that block. -/
theorem tau_prime_forces_ratio {p b : ℕ} (hp : p.Prime) (hb : 0<b)
    (ht : p ∣ b.divisors.card) :
    ((p:ℤ)-1)*S b < F b := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have : p ∣ 1 := by simpa using ht
    exact (hp.not_dvd_one this).elim
  | prime_pow q e hq he =>
    rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hq] at ht
    have hle : p ≤ e+1 := Nat.le_of_dvd (by omega) ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : (p:ℤ)-1 ≤ e)
      (s5_pos hb).le) (fp5_exponent hq e)
  | coprime x y hx hy hxy ix iy =>
    have hxp : 0<x := by omega
    have hyp : 0<y := by omega
    rw [hxy.card_divisors_mul,hp.dvd_mul] at ht
    rw [S_mul hxy,F_mul hxy]
    rcases ht with hx'|hy'
    · rw [← mul_assoc]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (ix hxp hx') (s5_pos hyp))
        (mul_le_mul_of_nonneg_left (fs5 hyp) (f5_pos hxp).le)
    · rw [← mul_assoc, mul_right_comm]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (iy hyp hy') (s5_pos hxp))
        (by rw [mul_comm (F y)];exact mul_le_mul_of_nonneg_right (fs5 hxp) (f5_pos hyp).le)

theorem tau5_extract {p b t r : ℕ} {x : ℤ} (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime b)
    (hd : p ∣ r) (hnt : ¬ p ∣ t)
    (he : (r:ℤ) * x = 2 * (t:ℤ) * P b) : p ∣ b.divisors.card := by
  have hi : (p:ℤ) ∣ 2 * (t:ℤ) * (b * (b.divisors.card:ℤ)) := by
    rw [← show P b=(b:ℤ)*b.divisors.card by rfl,← he]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  have hn : p ∣ 2 * t * (b * b.divisors.card) := by exact_mod_cast hi
  have hn2 : ¬ p ∣ 2 := by
    intro hh
    exact h2 (Nat.dvd_prime prime_two |>.mp hh |>.resolve_left hp.ne_one)
  exact hc.dvd_of_dvd_mul_left ((hp.dvd_mul.mp hn).resolve_left
    (fun hh => hnt ((hp.dvd_mul.mp hh).resolve_left hn2)))

/-- Two different solutions on one prime direction occur only on the
trivial family 2^k. In particular every odd direction is injective at zero. -/
theorem two_solutions_only_dyadic {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    p = 2 ∧ b = 1 := by
  obtain ⟨hz,ha,_⟩ := two_implies_all hp hb hc hij hi hj
  unfold C at hz
  by_cases he : p=2
  · subst p
    norm_num at hz
    refine ⟨rfl,?_⟩
    by_contra hn
    exact (L_pos (by omega : 1<b)).ne' hz
  · have hd : D b=0 := sub_eq_zero.mpr ha
    rw [D_eq hb] at hd
    have ht : p ∣ b.divisors.card :=
      tau5_extract (r:=p) (t:=1) (x:=S b) hp he hc (dvd_refl _) hp.not_dvd_one
        (by push_cast; linarith only [hd,hz])
    linarith only [tau_prime_forces_ratio hp hb ht,hz]

theorem nonzero_prime_obstruction {p b e : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hnon : ¬(p=2 ∧ b=1))
    (ha : a (p^e*b) = (σ 1 (p^e*b) : ℤ)) :
    (p:ℤ)^e ≤ |C p b| := by
  have hne : C p b ≠ 0 := by
    intro hz
    have he : D (p^e*b)=0 := sub_eq_zero.mpr ha
    rw [prime_ray hp hb hc,hz,mul_zero,sub_zero] at he
    have hd := (mul_eq_zero.mp he).resolve_left (P_pp_pos hp e).ne'
    apply hnon
    apply two_solutions_only_dyadic (i:=0) (j:=1) hp hb hc (by decide)
    all_goals apply sub_eq_zero.mp; change D _ = 0; rw [prime_ray hp hb hc,hz,hd];ring
  apply Int.le_of_dvd (abs_pos.mpr hne)
  have hh : (p:ℤ)^e ∣ C p b := prime_power_obstruction hp hb hc e ha
  rcases le_total 0 (C p b) with hn|hn
  · rwa [abs_of_nonneg hn]
  · rwa [abs_of_nonpos hn, dvd_neg]


/-! ### A nonzero integral gap even at the limiting Euler product -/

def rad5 (b : ℕ) := ∏ p ∈ b.primeFactors, p
def co5 (b : ℕ) := ∏ p ∈ b.primeFactors, (p-1)
def rem5 (b : ℕ) : ℤ := (rad5 b : ℤ)*P b - (co5 b : ℤ)*F b

theorem rad5_pos (b : ℕ) : 0 < rad5 b :=
  Finset.prod_pos (fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)

theorem co5_pos (b : ℕ) : 0 < co5 b :=
  Finset.prod_pos (fun _ hp => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt)

theorem co5_le (b : ℕ) : co5 b ≤ rad5 b :=
  Finset.prod_le_prod (fun _ _ => by omega) (fun _ _ => Nat.sub_le _ _)

theorem rad5_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) :
    rad5 (x*y) = rad5 x * rad5 y ∧ co5 (x*y) = co5 x * co5 y := by
  simp only [rad5,co5,Nat.primeFactors_mul hx.ne' hy.ne',
    Finset.prod_union hc.disjoint_primeFactors,and_self]

theorem rem5_lower {b : ℕ} (hb : 0<b) :
    ((rad5 b:ℤ)-co5 b)*S b ≤ rem5 b := by
  have ht : (b.totient:ℤ)*rad5 b = (b:ℤ)*co5 b := by
    exact_mod_cast Nat.totient_mul_prod_primeFactors b
  have he := mul_nonneg (E_nonneg b) (Int.natCast_nonneg (rad5 b))
  unfold E L at he
  unfold rem5
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : 0<(b:ℤ))
  linarith only [he,congrArg (fun z : ℤ => z * (F b-S b)) ht]

theorem rem5_nonneg {b : ℕ} (hb : 0<b) : 0 ≤ rem5 b :=
  le_trans (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast co5_le b)) (s5_pos hb).le)
    (rem5_lower hb)

theorem rad5_prime {b p : ℕ} (hp : p ∈ b.primeFactors) :
    (co5 b : ℤ) ≤ ((p:ℤ)-1)*((rad5 b:ℤ)-co5 b) := by
  have hp1 := (Nat.mem_primeFactors.mp hp).1.one_le
  have hc : (∏ q ∈ b.primeFactors.erase p, (q-1)) ≤ ∏ q ∈ b.primeFactors.erase p, q :=
    Finset.prod_le_prod (fun _ _ => by omega) (fun _ _ => Nat.sub_le _ _)
  have hh : p * co5 b ≤ (p-1) * rad5 b := by
    unfold co5 rad5
    rw [← Finset.mul_prod_erase _ (fun q : ℕ => q-1) hp,
        ← Finset.mul_prod_erase _ (fun q : ℕ => q) hp]
    rw [← mul_assoc,← mul_assoc,mul_comm p]
    exact Nat.mul_le_mul_left _ hc
  have hz := Int.ofNat_le.mpr hh
  push_cast [Nat.cast_sub hp1] at hz
  linarith only [hz]

theorem rem5_large {x b p : ℕ} (hx : 0<x) (hb : 0<b)
    (hp : p ∈ b.primeFactors) (hr : ((p:ℤ)-1)*S x < F x) :
    (co5 b:ℤ)*S x*S b < F x*rem5 b := by
  have ht : 0 < (co5 b:ℤ) := by exact_mod_cast co5_pos b
  have hu := rad5_prime hp
  have hd : 0 < (rad5 b:ℤ)-co5 b := by
    have hi := (Nat.mem_primeFactors.mp hp).1.one_lt
    exact pos_of_mul_pos_right (ht.trans_le hu) (by omega)
  calc
    _ ≤ ((p:ℤ)-1)*((rad5 b:ℤ)-co5 b) * S x * S b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (s5_pos hx).le) (s5_pos hb).le
    _ = ((p:ℤ)-1)*S x * (((rad5 b:ℤ)-co5 b)*S b) := by ring
    _ < F x * (((rad5 b:ℤ)-co5 b)*S b) :=
      mul_lt_mul_of_pos_right hr (mul_pos hd (s5_pos hb))
    _ ≤ _ := mul_le_mul_of_nonneg_left (rem5_lower hb) (f5_pos hx).le

theorem rem5_identity {x b : ℕ} (hx : 0<x) (hb : 0<b) (hc : x.Coprime b)
    (ha : a (x*b) = (σ 1 (x*b) : ℤ)) :
    ((rad5 b:ℤ)*F x - 2*(co5 b:ℤ)*P x)*P b =
      F x*rem5 b - (co5 b:ℤ)*S x*S b := by
  have hd : D (x*b)=0 := sub_eq_zero.mpr ha
  rw [D_eq (Nat.mul_pos hx hb),P_mul hc,F_mul hc,S_mul hc] at hd
  unfold rem5
  linarith only [congrArg (fun z : ℤ => (co5 b:ℤ)*z) hd]

/-- Split a solution at ANY set of prime-power blocks b. Even if all
exponents in b are allowed to tend to infinity together, the limiting
rational target is never attained, except on the pure dyadic family. -/
theorem no_resonance {x b : ℕ} (hx : 0<x) (hb : 0<b) (hc : x.Coprime b)
    (hs : b.primeFactors.Nonempty) (hn : ¬∃ j : ℕ, x*b=2^j)
    (ha : a (x*b) = (σ 1 (x*b) : ℤ)) :
    (rad5 b:ℤ)*F x ≠ 2*(co5 b:ℤ)*P x := by
  intro he
  let p := b.primeFactors.max' hs
  have hp : p ∈ b.primeFactors := Finset.max'_mem _ hs
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hmax : ∀ q ∈ b.primeFactors, q ≤ p := fun _ hq => Finset.le_max' _ _ hq
  have hr : ((p:ℤ)-1)*S x < F x := by
    by_cases h2 : p = 2
    · have hx1 : 1<x := by
        by_contra! hl
        have hu : b=2^b.primeFactorsList.length := by
          apply Nat.eq_prime_pow_of_unique_prime_dvd hb.ne'
          intro d hd hdb
          have hd2 := hd.two_le
          have hle := hmax d (Nat.mem_primeFactors.mpr ⟨hd,hdb,hb.ne'⟩)
          omega
        exact hn ⟨b.primeFactorsList.length,by rw [show x=1 by omega,one_mul];exact hu⟩
      rw [h2]
      have hl := L_pos hx1
      unfold L at hl
      norm_num
      omega
    · have hcp : p.Coprime x := hc.symm.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1
      have hdr : p ∣ rad5 b := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
      have hnt : ¬p ∣ co5 b := by
        intro hd
        obtain ⟨q,hq,hq'⟩ := (hpp.prime.dvd_finsetProd_iff (fun q : ℕ => q-1)).mp hd
        have hq1 := (Nat.mem_primeFactors.mp hq).1.one_lt
        have hle := hmax q hq
        have := Nat.le_of_dvd (by omega : 0<q-1) hq'
        omega
      exact tau_prime_forces_ratio hpp hx (tau5_extract hpp h2 hcp hdr hnt he)
  have hd := rem5_identity hx hb hc ha
  rw [he,sub_self,zero_mul] at hd
  exact (sub_pos.mpr (rem5_large hx hb hp hr)).ne hd


/-! ### Effective reduction of exponents for arbitrary prime support -/

/-- The minimum shifted exponent is at least d. -/
def Thick5 (d b : ℕ) : Prop := ∀ p ∈ b.primeFactors, d ≤ b.factorization p+1

theorem thick5_left {d x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (hd : Thick5 d (x*y)) : Thick5 d x := by
  intro p hp
  have hn : ¬p ∣ y := by
    intro hv
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hv,hy.ne'⟩)
  have hv := hd p (by rw [Nat.primeFactors_mul hx.ne' hy.ne']; exact Finset.mem_union_left _ hp)
  rw [Nat.factorization_mul_of_coprime hc,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hv
  exact hv

theorem s5_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^e) < 2*(p:ℤ)^e := by
  induction e with
  | zero => norm_num [S]
  | succ e ih =>
    rw [S_step hp,pow_succ]
    have hh : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
    linarith only [ih,mul_le_mul_of_nonneg_left hh
      (show 0≤(p:ℤ)^e by positivity)]

theorem s5_thick_power {p e d : ℕ} (hp : p.Prime) (he : 0<e)
    (hd : Thick5 d (p^e)) : (d:ℤ)*S (p^e) ≤ 2*P (p^e) := by
  have hle := hd p (by rw [Nat.primeFactors_prime_pow he.ne' hp];simp)
  rw [hp.factorization_pow,Finsupp.single_eq_same] at hle
  rw [P_pp hp]
  have hs := s5_power hp e
  have hm := mul_le_mul_of_nonneg_left hs.le (Int.natCast_nonneg d)
  have hq : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hb := mul_le_mul_of_nonneg_right (by omega : (d:ℤ)≤(e:ℤ)+1)
    (show 0≤(p:ℤ)^e by positivity)
  linarith only [hm,hb]

theorem rem5_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) :
    rem5 (x*y) = rem5 x * ((rad5 y:ℤ)*P y) + ((co5 x:ℤ)*F x) * rem5 y := by
  unfold rem5
  rw [(rad5_mul hx hy hc).1,(rad5_mul hx hy hc).2,P_mul hc,F_mul hc]
  push_cast
  ring

theorem p5_pos {b : ℕ} (hb : 0<b) : 0 < P b := (s5_pos hb).trans_le (S_le_P b)

/-- The multiplicative error of the finite Euler factors is small if
every exponent is large. All comparisons are over integers. -/
theorem thick5_bounds {b d : ℕ} (hb : 1<b) (hd : Thick5 d b) :
    (d:ℤ)*S b ≤ 2*P b ∧
    (d:ℤ)*rem5 b ≤ (b.primeFactors.card:ℤ)*(rad5 b:ℤ)*P b := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hs := s5_thick_power hp he hd
    have hrem : rem5 (p^e) = S (p^e) := by
      have hh := L_pp hp e
      unfold L H at hh
      simp only [rem5,rad5,co5,Nat.primeFactors_prime_pow he.ne' hp,
        Finset.prod_singleton,Nat.cast_sub hp.one_le,Nat.cast_one]
      linarith only [hh]
    refine ⟨hs,?_⟩
    rw [hrem,rad5,Nat.primeFactors_prime_pow he.ne' hp,Finset.prod_singleton,
       Finset.card_singleton,Nat.cast_one,one_mul]
    exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.two_le) (P_pp_pos hp e).le)
  | coprime x y hx hy hc ix iy =>
    have hxp : 0<x := by omega
    have hyp : 0<y := by omega
    obtain ⟨sx,rx⟩ := ix hx (thick5_left hxp hyp hc hd)
    obtain ⟨_,ry⟩ := iy hy (thick5_left hyp hxp hc.symm (by rw [mul_comm];exact hd))
    have hpx := p5_pos hxp
    have hpy := p5_pos hyp
    have hx0 := rem5_nonneg hxp
    have hy0 := rem5_nonneg hyp
    refine ⟨?_,?_⟩
    · rw [S_mul hc,P_mul hc,← mul_assoc,← mul_assoc]
      exact mul_le_mul sx (S_le_P y) (s5_pos hyp).le (by positivity)
    · rw [rem5_mul hxp hyp hc, P_mul hc,(rad5_mul hxp hyp hc).1,
          Nat.primeFactors_mul hxp.ne' hyp.ne', Finset.card_union_of_disjoint hc.disjoint_primeFactors]
      push_cast
      have hrx : 0≤(rad5 x:ℤ)*P x := by positivity
      have hry : 0≤(rad5 y:ℤ)*P y := by positivity
      have hle : (co5 x:ℤ)*F x ≤ (rad5 x:ℤ)*P x := sub_nonneg.mp hx0
      have h1 := mul_le_mul_of_nonneg_right rx hry
      have h2 := mul_le_mul_of_nonneg_left ry hrx
      have h3 := mul_le_mul_of_nonneg_right hle (mul_nonneg (Int.natCast_nonneg d) hy0)
      linarith only [h1,h2,h3]

/-- A solution cannot live at large exponents in every remaining direction.
Here x is any fixed already-extracted coprime cofactor, not a fixed signature. -/
theorem thick5_ceiling {x b d : ℕ} (hx : 0<x) (hb : 1<b) (hc : x.Coprime b)
    (hs : b.primeFactors.Nonempty) (hn : ¬∃ j : ℕ, x*b=2^j)
    (ha : a (x*b) = (σ 1 (x*b) : ℤ)) (hd : Thick5 d b) :
    (d:ℤ) ≤ ((b.primeFactors.card:ℤ)+2)*(rad5 b:ℤ)*F x := by
  have hb0 : 0<b := by omega
  have hgap := no_resonance hx hb0 hc hs hn ha
  have hid := rem5_identity hx hb0 hc ha
  have hbd := thick5_bounds hb hd
  have hfp := f5_pos hx
  have hpb := p5_pos hb0
  have hsb := s5_pos hb0
  have hsx := s5_pos hx
  have hpos := rem5_nonneg hb0
  have hl : 0 ≤ (co5 b:ℤ)*S x*S b := by positivity
  have hr : 0 ≤ F x*rem5 b := by positivity
  have hh : (d:ℤ)*P b ≤ (d:ℤ)*(F x*rem5 b + (co5 b:ℤ)*S x*S b) := by
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg d)
    rcases lt_or_gt_of_ne hgap with h|h
    · have h0 : (rad5 b:ℤ)*F x - 2*(co5 b:ℤ)*P x ≤ -1 := by omega
      linarith only [hr,hid,mul_le_mul_of_nonneg_right h0 hpb.le]
    · have h0 : (1:ℤ) ≤ (rad5 b:ℤ)*F x - 2*(co5 b:ℤ)*P x := by omega
      linarith only [hl,hid,mul_le_mul_of_nonneg_right h0 hpb.le]
  have h1 := mul_le_mul_of_nonneg_left hbd.2 hfp.le
  have h2 := mul_le_mul_of_nonneg_left hbd.1 (show 0≤(rad5 b:ℤ)*F x by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast co5_le b : (co5 b:ℤ)≤rad5 b)
      (fs5 hx) hsx.le (Int.natCast_nonneg _)) (mul_nonneg (Int.natCast_nonneg d) hsb.le)
  apply le_of_mul_le_mul_right _ hpb
  linarith only [hh,h1,h2,h3]


theorem factor_f5 {x b : ℕ} (hx : 0<x) (hb : 0<b) (hc : x.Coprime b)
    (ha : a (x*b) = (σ 1 (x*b) : ℤ)) :
    F x < 2*(x:ℤ)^2 := by
  have hd : D (x*b) = 0 := sub_eq_zero.mpr ha
  rw [D_eq (Nat.mul_pos hx hb),P_mul hc,F_mul hc,S_mul hc] at hd
  have hp := p5_pos hb
  have hf := mul_le_mul_of_nonneg_left (P_le_F hb) (f5_pos hx).le
  have hs := mul_pos (s5_pos hx) (s5_pos hb)
  have hle : P x ≤ (x:ℤ)^2 := by
    rw [P,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.card_divisors_le_self x)
      (Int.natCast_nonneg x)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hd,hf,hs,mul_le_mul_of_nonneg_right hle hp.le]

/-- There is a small exponent among the blocks not yet extracted. -/
theorem small_exponent5 {x b : ℕ} (hx : 0<x) (hb : 1<b) (hc : x.Coprime b)
    (hn : ¬∃ j : ℕ, x*b=2^j) (ha : a (x*b) = (σ 1 (x*b) : ℤ)) :
    ∃ p ∈ b.primeFactors,
      b.factorization p + 1 < (b.primeFactors.card+2)*rad5 b*(2*x^2) := by
  by_contra! hd
  have hle := thick5_ceiling hx hb hc (Nat.nonempty_primeFactors.mpr hb) hn ha hd
  push_cast at hle
  have hr : 0<(rad5 b:ℤ) := by exact_mod_cast rad5_pos b
  have hh := factor_f5 hx (by omega) hc ha
  exact hle.not_gt (mul_lt_mul_of_pos_left hh (by positivity))

/-- Compute a cap for the complete integer from the remaining radical r,
the available number of blocks s and an upper bound z for the cofactor.
This is intentionally very crude, but it is an actual finite recursion. -/
def smoothCap5 (r : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | s+1, z => smoothCap5 r s (z * r^((s+1+2)*r*(2*z^2)))

theorem smoothCap5_ge {r : ℕ} (hr : 0<r) (s z : ℕ) : z ≤ smoothCap5 r s z := by
  induction s generalizing z with
  | zero => exact le_rfl
  | succ s ih =>
    rw [smoothCap5]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)) (ih _)

theorem smoothCap5_step {x b r s z : ℕ} (hx : 0<x) (hb : 0<b) (hc : x.Coprime b)
    (hn : ¬∃ j : ℕ, x*b=2^j) (ha : a (x*b) = (σ 1 (x*b) : ℤ))
    (hcard : b.primeFactors.card ≤ s) (hr : rad5 b≤r) (hz : x≤z) :
    x*b ≤ smoothCap5 r s z := by
  induction s generalizing x b z with
  | zero =>
    have he := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by omega : b.primeFactors.card=0))
    rw [show b=1 by omega,mul_one]
    exact hz
  | succ s ih =>
    have hrp := (rad5_pos b).trans_le hr
    by_cases hb1 : b=1
    · rw [hb1,mul_one]
      exact hz.trans (smoothCap5_ge hrp _ _)
    obtain ⟨p,hp,he⟩ := small_exponent5 hx (by omega : 1<b) hc hn ha
    have hpp := (Nat.mem_primeFactors.mp hp).1
    let e := b.factorization p
    let c := b / p^e
    have he0 : 0<e := support_pos hp
    have hpc : p.Coprime c := Nat.coprime_ordCompl hpp hb.ne'
    have hpow : 0<p^e := Nat.pow_pos hpp.pos
    have hbc : p^e*c=b := Nat.ordProj_mul_ordCompl_eq_self b p
    have hcp : 0<c := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hbc;omega)
    have hc' : (x*p^e).Coprime c := by
      rw [← hbc] at hc
      exact (Nat.coprime_mul_iff_right.mp hc).2.mul_left (hpc.pow_left e)
    have hlen : c.primeFactors.card ≤ s := by
      rw [← hbc,Nat.primeFactors_mul hpow.ne' hcp.ne',
        Finset.card_union_of_disjoint (hpc.pow_left e).disjoint_primeFactors,
        Nat.primeFactors_prime_pow he0.ne' hpp, Finset.card_singleton] at hcard
      omega
    have hrads : p * rad5 c ≤ r := by
      rw [← hbc,(rad5_mul hpow hcp (hpc.pow_left e)).1] at hr
      simpa only [rad5,Nat.primeFactors_prime_pow he0.ne' hpp,Finset.prod_singleton] using hr
    have hrc : rad5 c≤r := le_trans (Nat.le_mul_of_pos_left _ hpp.pos) hrads
    have hpr : p≤r := le_trans (Nat.le_mul_of_pos_right _ (rad5_pos c)) hrads
    have hexp : e ≤ (s+1+2)*r*(2*z^2) := by
      exact le_trans (by change b.factorization p ≤ (b.primeFactors.card+2)*rad5 b*(2*x^2);omega)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hcard _) hr)
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hz _)))
    have hz' : x*p^e ≤ z*r^((s+1+2)*r*(2*z^2)) :=
      Nat.mul_le_mul hz (le_trans (Nat.pow_le_pow_left hpr _) (Nat.pow_le_pow_right hrp hexp))
    have hid : x*p^e*c=x*b := by rw [mul_assoc,hbc]
    rw [← hid,smoothCap5]
    exact ih (Nat.mul_pos hx hpow) hcp hc' (by rw [hid];exact hn) (by rw [hid];exact ha)
      hlen hrc hz'

/-- For any fixed radical there are only finitely many possible
counterexamples, with an explicit, recursively computable height cap.
No choice of a fixed exponent pattern is made. -/
theorem radical_height5 {n : ℕ} (hn : 0<n)
    (hne : ¬∃ j : ℕ, n=2^j) (ha : a n = (σ 1 n : ℤ)) :
    n ≤ smoothCap5 (rad5 n) n.primeFactors.card 1 := by
  simpa only [one_mul] using smoothCap5_step (r:=rad5 n) (z:=1) Nat.one_pos hn
    (Nat.coprime_one_left n) (by simpa using hne) (by simpa using ha) le_rfl le_rfl le_rfl

/-- With P the largest allowed prime, this single bound covers all choices
of the prime set, all exponents, and all dyadic factors at once. -/
theorem bounded_primes_height5 {n B : ℕ} (hn : 0<n)
    (hne : ¬∃ j : ℕ, n=2^j) (ha : a n = (σ 1 n : ℤ))
    (hp : ∀ p ∈ n.primeFactors, p≤B) :
    n ≤ smoothCap5 ((B+1)^(B+1)) (B+1) 1 := by
  have hcard : n.primeFactors.card ≤ B+1 := by
    rw [← Finset.card_range (B+1)]
    exact Finset.card_le_card (fun p hmem => Finset.mem_range.mpr (Nat.lt_succ_of_le (hp p hmem)))
  have hr : rad5 n ≤ (B+1)^(B+1) := by
    unfold rad5
    calc
      _ ≤ ∏ _p ∈ n.primeFactors, (B+1) :=
        Finset.prod_le_prod (fun _ _ => by omega) (fun p hm => Nat.le_succ_of_le (hp p hm))
      _ = (B+1)^n.primeFactors.card := Finset.prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard
  simpa only [one_mul] using smoothCap5_step (z:=1) Nat.one_pos hn (Nat.coprime_one_left n)
    (by simpa using hne) (by simpa using ha) hcard hr le_rfl


/-! ### An absolute bound for the abundancy of every solution -/

theorem fp5_average {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) + ((e:ℤ)+1)*S (p^e) ≤ 2*F (p^e) := by
  induction e with
  | zero => norm_num [S,F,P]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp]
    push_cast
    linarith only [ih,S_le_P (p^e)]

/-- The weighted divisor average controls the ordinary divisor average.
The multiplicative form is valid on every positive integer, without
assuming the OEIS equality. -/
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
    have s := s5_pos (show 0<y by omega)
    have hi := mul_le_mul (ix (by omega)) (iy (by omega))
      (show 0 ≤ S y * P y^2 by positivity) (show 0 ≤ (x:ℤ)*F x^2 by positivity)
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi]

theorem solution_abundancy5 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    S n < 4*(n:ℤ) := by
  have hd : D n = 0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at hd
  have hs := s5_pos hn
  have hf := f5_pos hn
  have hp := p5_pos hn
  have hh : (F n)^2 < 4*(P n)^2 := by
    nlinarith only [hd,hs,hf,hp]
  have hi := (abundancy_square5 hn).trans_lt
    (mul_lt_mul_of_pos_left hh (show 0<(n:ℤ) by exact_mod_cast hn))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (P n))
  linarith only [hi]

/-- In particular, if a coprime cofactor b occurs in an actual
solution, then any p with p - 1 ≤ τ(b)/4 has a positive obstruction.
This is a simultaneous, pattern-independent sign test. -/
theorem cofactor_positive5 {p b u : ℕ} (hu : 0<u) (hb : 0<b) (hc : u.Coprime b)
    (hp : 2≤p) (ha : a (u*b) = (σ 1 (u*b) : ℤ))
    (ht : 4*(p-1)≤b.divisors.card) : 0<C p b := by
  have hs := solution_abundancy5 (Nat.mul_pos hu hb) ha
  rw [S_mul hc,Nat.cast_mul] at hs
  have hu' : (u:ℤ) ≤ S u := by
    unfold S
    rw [ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
    exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,hu.ne'⟩)
  have hsb : S b < 4*(b:ℤ) := by
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg u)
    linarith only [hs,mul_le_mul_of_nonneg_right hu' (s5_pos hb).le]
  have hp' : (0:ℤ) < (p:ℤ)-1 := by omega
  have htp := Int.ofNat_le.mpr ht
  push_cast [Nat.cast_sub (by omega : 1≤p)] at htp
  have hpF := P_le_F hb
  unfold P at hpF
  unfold C
  linarith only [mul_lt_mul_of_pos_left hsb hp', hpF,
    mul_le_mul_of_nonneg_left htp (Int.natCast_nonneg b)]


/-! ### Complement: six odd factors, all prime sizes, low dyadic exponents.

The next two definitions add a fourth prime to the preceding three-prime
pipeline. Only the explicitly certified rows are asserted here.
-/

def fourInner5 (h b c d x u v w : ℕ) : Bool :=
  let gap := rGap h ((b+2)*((c+2)*(d+2))) u v w
  let start := (x+1)/2
  let hi := 3 * rLeft h u / gap + 1
  gap == 0 || rAll (fun j =>
    let y := 2*(start+j)+1;
    !rGood y || threeInner h c d (u*y^(b+1)) (v*rf (b+1) y) (w*rs (b+1) y) y)
    ((hi+1)/2-start)

def fourRow5 (a b c d h : ℕ) : Bool :=
  rAll (fun i =>
    let x := 2*i+3;
    !rGood x || fourInner5 h b c d x (36*x^(a+1)) (rf (a+1) x) (rs (a+1) x))
    (rXCount h 4 36)

section
set_option Elab.async true
set_option maxHeartbeats 400000000

theorem cert2211_low5 : rAll (fun k => fourRow5 1 1 0 0 (k+1)) 12 = true := by decide +kernel
theorem cert2121_low5 : rAll (fun k => fourRow5 1 0 1 0 (k+1)) 12 = true := by decide +kernel
theorem cert2112_low5 : rAll (fun k => fourRow5 1 0 0 1 (k+1)) 12 = true := by decide +kernel
theorem cert1221_low5 : rAll (fun k => fourRow5 0 1 1 0 (k+1)) 12 = true := by decide +kernel
theorem cert1212_low5 : rAll (fun k => fourRow5 0 1 0 1 (k+1)) 12 = true := by decide +kernel
theorem cert1122_low5 : rAll (fun k => fourRow5 0 0 1 1 (k+1)) 12 = true := by decide +kernel

end


theorem fourInner5_false {h b c d x y z r u v w : ℕ}
    (hv : 0<v) (hw : 0<w)
    (hy : y.Prime) (oy : Odd y) (hz : z.Prime) (oz : Odd z)
    (hxy : x<y) (hyz : y<z) (hzr : z<r)
    (hfin : 2^h ≤ 2*(u*y^(b+1)*z^(c+1)*r^(d+1)))
    (hn : NearPrefix h ((b+2)*((c+2)*(d+2))) u v w y 3)
    (hn' : NearPrefix h ((c+2)*(d+2)) (u*y^(b+1)) (v*rf (b+1) y) (w*rs (b+1) y) z 2)
    (he : rRight h 1 (v*rf (b+1) y * rf (c+1) z * rf (d+1) r)
      (w*rs (b+1) y * rs (c+1) z * rs (d+1) r) =
      rLeft h (u*y^(b+1)*z^(c+1)*r^(d+1))) :
    fourInner5 h b c d x u v w = false := by
  have hg : rGap h ((b+2)*((c+2)*(d+2))) u v w ≠ 0 := (Nat.sub_pos_of_lt hn.1).ne'
  have hyo := rp_order (b+1) hy.pos
  have hvi := Nat.mul_pos hv (lt_of_lt_of_le hyo.1 hyo.2.1)
  have hwi := Nat.mul_pos hw hyo.1
  have hbound := near_bound hn
  obtain ⟨j,hj⟩ := oy
  let i := j-(x+1)/2
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [fourInner5,hg,beq_iff_eq,Bool.or_eq_true,false_or] at hc
  have hp := rAll_point hc (i:=i) (by unfold i;omega)
  rw [show 2*((x+1)/2+i)+1 = y by unfold i;omega,rGood_prime hy,
    threeInner_false hvi hwi hz oz hyz hzr.le hfin hn' he] at hp
  contradiction

theorem four_no_hit5 {a b c d k x y z r : ℕ}
    (ht : (a+2)*((b+2)*((c+2)*(d+2)))=36)
    (hc : rAll (fun j => fourRow5 a b c d (j+1)) 12 = true)
    (hks : k<12 ∨ 617≤k) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hr : r.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (orr : Odd r)
    (hxy : x<y) (hyz : y<z) (hzr : z<r) :
    OeisA245212.a (2^k*(x^(a+1)*y^(b+1)*z^(c+1)*r^(d+1))) ≠
      (σ 1 (2^k*(x^(a+1)*y^(b+1)*z^(c+1)*r^(d+1))) : ℤ) := by
  intro ha
  have hx3 : 3≤x := by have := hx.two_le;rw [Nat.odd_iff] at ox;omega
  have ho : signatureOK 3 [(x,a),(y,b),(z,c),(r,d)] :=
    ⟨hx3,hx,ox,hxy,hy,oy,hyz,hz,oz,hzr,hr,orr,True.intro⟩
  obtain ⟨hm,hf⟩ := sig_fp ho
  have hit : sigHit (k+1) 36 1 1 [(x,a),(y,b),(z,c),(r,d)] := by
    have ht' : sigT [(x,a),(y,b),(z,c),(r,d)] = 36 := by simp only [sigT,mul_one,ht]
    have hev : OeisA245212.a (2^k*sigM [(x,a),(y,b),(z,c),(r,d)]) =
      (σ 1 (2^k*sigM [(x,a),(y,b),(z,c),(r,d)]) : ℤ) := by
      simpa only [sigM,mul_one,mul_assoc] using ha
    simpa only [sigHit,one_mul,ht'] using ray_nat hm hf hev
  have hk : k<12 := by
    rcases hks with h|h
    · exact h
    have hev : OeisA245212.a (2^k*sigM [(x,a),(y,b),(z,c),(r,d)]) =
        (σ 1 (2^k*sigM [(x,a),(y,b),(z,c),(r,d)]) : ℤ) := by
      simpa only [sigM,mul_one,mul_assoc] using ha
    have ht' : sigT [(x,a),(y,b),(z,c),(r,d)] = 36 := by simp only [sigT,mul_one,ht]
    have hbd := fixed_pattern_cutoff (H:=618) k (by simp) ho hev
      (by decide) (by rw [ht'];change 4*36*((2*4*36+1)*618)^(36-1)<(2:ℕ)^618;decide)
      (by rw [ht'];decide)
    omega
  have hn : NearPrefix (k+1) 36 36 1 1 x 4 := by
    simpa only [sigT,mul_one,ht,List.length_cons,List.length_nil] using
      sig_near (by decide : 0<1) (by decide : 0<1) hx ho.2.2.2 hit
  have hxo := rp_order (a+1) hx.pos
  have hyo := rp_order (b+1) hy.pos
  have hv := lt_of_lt_of_le hxo.1 hxo.2.1
  have hv' := Nat.mul_pos hv (lt_of_lt_of_le hyo.1 hyo.2.1)
  have hw' := Nat.mul_pos hxo.1 hyo.1
  have hit' := sig_peel hit
  simp only [one_mul] at hit'
  have hn' : NearPrefix (k+1) ((b+2)*((c+2)*(d+2))) (36*x^(a+1))
      (rf (a+1) x) (rs (a+1) x) y 3 := by
    simpa only [sigT,mul_one,List.length_cons,List.length_nil] using
      sig_near hv hxo.1 hy ho.2.2.2.2.2.2 hit'
  have hit'' := sig_peel hit'
  have hn'' : NearPrefix (k+1) ((c+2)*(d+2)) (36*x^(a+1)*y^(b+1))
      (rf (a+1) x*rf (b+1) y) (rs (a+1) x*rs (b+1) y) z 2 := by
    simpa only [sigT,mul_one,List.length_cons,List.length_nil] using
      sig_near hv' hw' hz ho.2.2.2.2.2.2.2.2.2 hit''
  have he := sig_peel (sig_peel hit'')
  simp only [sigHit,sigF,sigS,sigM,mul_one] at he
  have hfin : 2^(k+1) ≤ 2*(36*x^(a+1)*y^(b+1)*z^(c+1)*r^(d+1)) := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤12))
    have h3 : ∀ u e : ℕ, 3≤u → 3≤u^(e+1) := by
      intro u e hu
      have hi := Nat.pow_le_pow_right (by omega : 0<u) (by omega : 1≤e+1)
      rw [pow_one] at hi
      omega
    exact le_trans (by decide : (2:ℕ)^12 ≤ 2*(36*3*3*3*3))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 36 (h3 x a hx3)) (h3 y b (by omega)))
        (h3 z c (by omega))) (h3 r d (by omega))))
  obtain ⟨i,hi,hxi⟩ := reduced_first hx3 ox hn
  have row := rAll_point hc hk
  rw [fourRow5] at row
  have hp := rAll_point row hi
  dsimp only at hp
  rw [hxi,rGood_prime hx,fourInner5_false hv hxo.1 hy oy hz oz hxy hyz hzr hfin hn' hn'' he] at hp
  contradiction


theorem ordered2211_ends5 {p q r s k : ℕ} (hk : k<12 ∨ 617≤k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hpq : p<q) (hrs : r<s) (hpr : p≠r) (hps : p≠s) (hqr : q≠r) (hqs : q≠s) :
    a (2^k*(p^2*q^2*r*s)) ≠ (σ 1 (2^k*(p^2*q^2*r*s)) : ℤ) := by
  rcases lt_or_gt_of_ne hpr with h|h
  · rcases lt_or_gt_of_ne hqr with g|g
    · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
        using four_no_hit5 (a:=1) (b:=1) (c:=0) (d:=0) (by decide) cert2211_low5 hk
          hp hq hr hs op oq orr os hpq g hrs
    · rcases lt_or_gt_of_ne hqs with j|j
      · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
          using four_no_hit5 (a:=1) (b:=0) (c:=1) (d:=0) (by decide) cert2121_low5 hk
            hp hr hq hs op orr oq os h g j
      · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
          using four_no_hit5 (a:=1) (b:=0) (c:=0) (d:=1) (by decide) cert2112_low5 hk
            hp hr hs hq op orr os oq h hrs j
  · rcases lt_or_gt_of_ne hps with g|g
    · rcases lt_or_gt_of_ne hqs with j|j
      · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
          using four_no_hit5 (a:=0) (b:=1) (c:=1) (d:=0) (by decide) cert1221_low5 hk
            hr hp hq hs orr op oq os h hpq j
      · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
          using four_no_hit5 (a:=0) (b:=1) (c:=0) (d:=1) (by decide) cert1212_low5 hk
            hr hp hs hq orr op os oq h g j
    · simpa only [show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,pow_one,mul_comm,mul_left_comm,mul_assoc]
        using four_no_hit5 (a:=0) (b:=0) (c:=1) (d:=1) (by decide) cert1122_low5 hk
          hr hs hp hq orr os op oq hrs g hpq

/-- For 0 ≤ k ≤ 11 or k ≥ 617, no bound at all is placed
on the four distinct odd primes. This is not an all-k exclusion. -/
theorem exclude2211_ends5 {p q r s k : ℕ} (hk : k<12 ∨ 617≤k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hpq : p≠q) (hrs : r≠s) (hpr : p≠r) (hps : p≠s) (hqr : q≠r) (hqs : q≠s) :
    a (2^k*(p^2*q^2*r*s)) ≠ (σ 1 (2^k*(p^2*q^2*r*s)) : ℤ) := by
  rcases lt_or_gt_of_ne hpq with h|h <;> rcases lt_or_gt_of_ne hrs with g|g
  · exact ordered2211_ends5 hk hp hq hr hs op oq orr os h g hpr hps hqr hqs
  · rw [mul_right_comm (p^2*q^2) r s]
    exact ordered2211_ends5 hk hp hq hs hr op oq os orr h g hps hpr hqs hqr
  · rw [mul_comm (p^2) (q^2)]
    exact ordered2211_ends5 hk hq hp hr hs oq op orr os h g hqr hqs hpr hps
  · rw [mul_right_comm (p^2*q^2) r s, mul_comm (p^2) (q^2)]
    exact ordered2211_ends5 hk hq hp hs hr oq op os orr h g hqs hqr hps hpr


/-- Identify the entire six-factor residue. In particular both exponent-one
primes must be 1 modulo 4. This part is independent of numerical certificates. -/
theorem six_shape5 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m = 6) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
      p≠q ∧ r≠s ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧
      r%4 = 1 ∧ s%4 = 1 ∧ m=p^2*q^2*r*s := by
  rcases fourth_or_two_mod_four k hm ha with ⟨u,rfl⟩|⟨⟨p,hp,ep⟩,⟨r,hr,er⟩⟩
  · have := square_omega_sixteen k hm hm1 ha ⟨u^2,by rw [← pow_mul]⟩
    omega
  have hpr : p≠r := by intro h;subst r;omega
  have hl : m.factorization p + m.factorization r ≤ Omega m :=
    two_support_sum hp hr hpr (fun _ e => e)
  have ep' : m.factorization p=2 := by omega
  have hq' : ∃ q ∈ m.primeFactors, q ≠ p ∧ m.factorization q % 4 = 2 := by
    by_contra! hh
    have hR := ((single_supply k hm ha hp ep hh).2.2 ep').1
    have hset : m.primeFactors = {p,r} := by
      ext q
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hq
        by_contra! hn
        have h2 : m.factorization q % 2 + m.factorization r % 2 ≤ R m :=
          two_support_sum hq hr hn.2 (fun _ e => e%2)
        have := three_support_sum hp hr hq hpr hn.1 hn.2
        have := support_pos hq
        have := hh q hq hn.1
        omega
      · rintro (rfl|rfl) <;> assumption
    unfold Omega SupportSum at h6
    simp [hset,hpr,ep'] at h6
    omega
  obtain ⟨q,hq,hqp,eq⟩ := hq'
  have hqr : q≠r := by intro h;subst r;omega
  have h3 := three_support_sum hp hr hq hpr hqp hqr
  have eq' : m.factorization q=2 := by omega
  have er' : m.factorization r=1 := by omega
  have hs' : ∃ s ∈ m.primeFactors, s≠q ∧ s≠p ∧ s≠r := by
    by_contra! hh
    have hset : m.primeFactors = {q,p,r} := by
      ext s
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hs
        by_contra! hn
        exact hn.2.2 (hh s hs hn.1 hn.2.1)
      · rintro (rfl|rfl|rfl) <;> assumption
    unfold Omega SupportSum at h6
    simp [hset,hqp,hqr,hpr,ep',eq',er'] at h6
  obtain ⟨s,hs,hsq,hsp,hsr⟩ := hs'
  have h4 := four_support_sum hp hr hq hs hpr hqp hqr hsp hsr hsq
  have es' : m.factorization s=1 := by have := support_pos hs;omega
  have hset : m.primeFactors = {s,q,p,r} := by
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! hn
      have hsub : ({t,s,q,p,r}:Finset ℕ) ⊆ m.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset (f:=fun x => m.factorization x) hsub
      have ht' := support_pos ht
      change (∑ x ∈ m.primeFactors, m.factorization x) = 6 at h6
      simp [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hsq,hsp,hsr,hqp,hqr,hpr,ep',eq',er',es'] at hsum
      omega
    · rintro (rfl|rfl|rfl|rfl) <;> assumption
  have hbal : W m=R m := by
    have hv : v 2 = 1 := by
      have h1 : v 1=0 := (v_zero_iff Nat.one_pos).mpr (by decide)
      simpa [h1] using v_twice Nat.one_pos
    simp [W,R,SupportSum,hset,hsq,hsp,hsr,hqp,hqr,hpr,ep',eq',er',es',hv]
  have hres := (tight_balance_iff k hm ha).mp hbal
  refine ⟨p,q,r,s,(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hq).1,
    (Nat.mem_primeFactors.mp hr).1,(Nat.mem_primeFactors.mp hs).1,
    odd_mem_support hm hp,odd_mem_support hm hq,odd_mem_support hm hr,odd_mem_support hm hs,
    hqp.symm,hsr.symm,hpr,hsp.symm,hqr,hsq.symm,hres r hr (by omega),hres s hs (by omega),?_⟩
  calc
    m = ∏ x ∈ m.primeFactors, x^(m.factorization x) :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = p^2*q^2*r*s := by
      rw [hset]
      simp [hsq,hsp,hsr,hqp,hqr,hpr,ep',eq',er',es',mul_assoc,mul_comm,mul_left_comm]


/-- A nontrivial solution with exactly six odd factors would have to
lie in this closed finite interval of dyadic exponents. This result does
not suggest there is any such solution. -/
theorem six_valuation5 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m = 6) :
    12 ≤ k ∧ k ≤ 616 := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,_,_,he⟩ :=
    six_shape5 k hm hm1 ha h6
  by_contra! hn
  rw [he] at ha
  exact exclude2211_ends5 (by omega) hp hq hr hs op oq orr os hpq hrs hpr hps hqr hqs ha

theorem seven_outside5 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hk : k<12 ∨ 617≤k) :
    7 ≤ Omega m := by
  have h := omega_at_least_six k hm hm1 ha
  by_contra! hn
  have := six_valuation5 k hm hm1 ha (by omega)
  omega

/- Dependency audit for Round 5. -/
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms fp5_exponent
#print axioms tau_prime_forces_ratio
#print axioms tau5_extract
#print axioms two_solutions_only_dyadic
#print axioms nonzero_prime_obstruction
#print axioms rad5_pos
#print axioms co5_pos
#print axioms co5_le
#print axioms rad5_mul
#print axioms rem5_lower
#print axioms rem5_nonneg
#print axioms rad5_prime
#print axioms rem5_large
#print axioms rem5_identity
#print axioms no_resonance
#print axioms thick5_left
#print axioms s5_power
#print axioms s5_thick_power
#print axioms rem5_mul
#print axioms p5_pos
#print axioms thick5_bounds
#print axioms thick5_ceiling
#print axioms factor_f5
#print axioms small_exponent5
#print axioms smoothCap5_ge
#print axioms smoothCap5_step
#print axioms radical_height5
#print axioms bounded_primes_height5
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms solution_abundancy5
#print axioms cofactor_positive5
#print axioms cert2211_low5
#print axioms cert2121_low5
#print axioms cert2112_low5
#print axioms cert1221_low5
#print axioms cert1212_low5
#print axioms cert1122_low5
#print axioms fourInner5_false
#print axioms four_no_hit5
#print axioms ordered2211_ends5
#print axioms exclude2211_ends5
#print axioms six_shape5
#print axioms six_valuation5
#print axioms seven_outside5

end OeisA245212


namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-! ## Round 6. The abundance obstruction and its quantitative version.

This is a continuation of the preceding partial results, not a proof
of the full converse. The proper-divisor reformulation keeps an exact
nonnegative slack rather than comparing two maximal orders of growth.
-/


theorem one_block6 {x : ℕ} (hx : 1<x) (hs : x.primeFactors.card ≤ 1) :
    ∃ p e : ℕ, p.Prime ∧ x=p^(e+1) := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hx
  have hcard := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show x.primeFactors.card=1 by omega)
  have hpq : p=q := by simpa [hq] using hp
  have he := support_pos hp
  obtain ⟨e,heq⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  refine ⟨p,e,(Nat.mem_primeFactors.mp hp).1,?_⟩
  calc
    x = ∏ r ∈ x.primeFactors, r^(x.factorization r) :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = p^(e+1) := by rw [hq, Finset.prod_singleton, ← hpq, heq]

theorem three_blocks6 {n : ℕ} (hn : 0<n)
    (hne : ¬∃ j : ℕ, n=2^j) (ha : a n = (σ 1 n : ℤ)) :
    3 ≤ n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hne ⟨0,rfl⟩).elim
  | prime_pow p e hp _ =>
    have hu := conjecture_two_times_prime_pow 0 hp e
    simp only [pow_zero,one_mul] at hu
    exact (hne (hu.mp ha)).elim
  | coprime x y hx hy hc _ _ =>
    rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : y≠0),
        Finset.card_union_of_disjoint hc.disjoint_primeFactors]
    by_contra! hle
    have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨p,e,hp,rfl⟩ := one_block6 hx (by omega)
    obtain ⟨q,f,hq,rfl⟩ := one_block6 hy (by omega)
    by_cases hp2 : p=2
    · subst p; exact hne ((conjecture_two_times_prime_pow _ hq _).mp ha)
    by_cases hq2 : q=2
    · subst q; rw [mul_comm] at ha hne
      exact hne ((conjecture_two_times_prime_pow _ hp _).mp ha)
    have hnep : p≠q := by
      intro he
      subst q
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show p ∈ (p^(e+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
    rcases lt_or_gt_of_ne hnep with h|h
    · exact (odd_two_prime_strict hp hq (hp.odd_of_ne_two hp2)
        (hq.odd_of_ne_two hq2) h e f).ne' ha
    · rw [mul_comm] at ha
      exact (odd_two_prime_strict hq hp (hq.odd_of_ne_two hq2)
        (hp.odd_of_ne_two hp2) h f e).ne' ha

theorem tau_floor6 {n : ℕ} (hn : 0<n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by omega)
    (fun p hp => by have := support_pos hp;omega)

/-- At least the whole top p-layer of the divisor lattice is lost.
The component x is coprime to p, and all its divisors occur in that layer. -/
theorem layer_loss6 {n d : ℕ} (hn : 0<n) (hd : d ∈ n.properDivisors) :
    ∃ p ∈ n.primeFactors, ∃ x : ℕ, 0<x ∧
      x.primeFactors.card+1=n.primeFactors.card ∧
      n.divisors.card=(n.factorization p+1)*x.divisors.card ∧
      d.divisors.card+x.divisors.card ≤ n.divisors.card := by
  obtain ⟨⟨u,hu⟩,hdn⟩ := Nat.mem_properDivisors.mp hd
  have hu1 : u≠1 := by intro he; rw [he,mul_one] at hu; omega
  obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd hu1
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,⟨d*v,by rw [hu,hv];ring⟩,hn.ne'⟩
  let x := n / p^(n.factorization p)
  have hex := support_pos hpn
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hex.ne'
  have hc : p.Coprime x := Nat.coprime_ordCompl hp hn.ne'
  have hnx : p^(e+1)*x=n := by
    rw [show e+1=n.factorization p by omega]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hx : 0<x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hnx;omega)
  have hpp : 0<p^(e+1) := Nat.pow_pos hp.pos
  have hcard : n.divisors.card = (e+1+1)*x.divisors.card := by
    rw [← hnx,(hc.pow_left _).card_divisors_mul,Nat.divisors_prime_pow hp,
        Finset.card_map,Finset.card_range]
  refine ⟨p,hpn,x,hx,?_,by rw [he];exact hcard,?_⟩
  · rw [← hnx,Nat.primeFactors_mul hpp.ne' hx.ne',
        Finset.card_union_of_disjoint (hc.pow_left _).disjoint_primeFactors,
        Nat.primeFactors_prime_pow (by omega) hp,Finset.card_singleton,add_comm]
  · have hd' : d ∣ p^e*x := by
      refine ⟨v, Nat.mul_left_cancel hp.pos ?_⟩
      calc
        p*(p^e*x) = p^(e+1)*x := by ring
        _ = n := hnx
        _ = p*(d*v) := by rw [hu,hv];ring
    have hle := Finset.card_le_card
      (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.pow_pos hp.pos) hx).ne' hd')
    rw [(hc.pow_left _).card_divisors_mul,Nat.divisors_prime_pow hp,
        Finset.card_map,Finset.card_range] at hle
    rw [hcard,add_mul,one_mul]
    omega

/-- An exact proper-divisor slack identity, for any integer cutoff c. -/
theorem slack_identity6 {n : ℕ} (hn : 0<n) (c : ℤ) :
    D n = ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + (c-2)*n +
      ∑ d ∈ n.properDivisors, (d:ℤ)*((n.divisors.card:ℤ)-d.divisors.card-c) := by
  have hs : S n = (∑ d ∈ n.properDivisors, (d:ℤ)) + n := by
    rw [S,ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  rw [D_eq hn,F_decompose hn,hs]
  simp only [P,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- The parameter c may be as large as τ(n)/(1+max exponent). -/
theorem abundance_cut6 {n c : ℕ} (hn : 1<n) (hc : 2≤c)
    (ht : ∀ p ∈ n.primeFactors, (n.factorization p+1)*c ≤ n.divisors.card) :
    ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n := by
  rw [slack_identity6 (by omega) (c:ℤ)]
  apply lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro d hd
    obtain ⟨p,hp,x,_,_,he,hl⟩ := layer_loss6 (by omega) hd
    have hcx : c≤x.divisors.card := Nat.le_of_mul_le_mul_left
      (by rw [← he]; exact ht p hp) (by omega : 0<n.factorization p+1)
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  · obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
    have hh := (Nat.mul_le_mul_right c (by have := support_pos hp;omega :
      2≤n.factorization p+1)).trans (ht p hp)
    exact ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩,by simp;omega⟩

theorem support_cut6 {n : ℕ} (hn : 1<n) (hw : 2≤n.primeFactors.card) :
    let c := 2^(n.primeFactors.card-1)
    ((n.divisors.card:ℤ)-(c:ℤ)+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n := by
  let c : ℕ := 2^(n.primeFactors.card-1)
  have hc : 2≤c := by
    exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : (1:ℕ) ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩
  change ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n
  rw [slack_identity6 (by omega) (c:ℤ)]
  apply lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro d hd
    obtain ⟨p,hp,x,hx,hw',_,hl⟩ := layer_loss6 (by omega) hd
    have hcx : c≤x.divisors.card := by
      rw [show c=2^x.primeFactors.card by unfold c;rw [← hw'];simp]
      exact tau_floor6 hx
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  · have hh : 2*c ≤ n.divisors.card := by
      rw [show 2*c=2^n.primeFactors.card by unfold c;rw [← pow_succ',show (n.primeFactors.card-1).succ=n.primeFactors.card by omega]]
      exact tau_floor6 (by omega)
    exact ⟨1,h1,by simp;omega⟩

theorem solution_band6 {n : ℕ} (hn : 0<n) (hne : ¬∃ j : ℕ, n=2^j)
    (ha : a n = (σ 1 n : ℤ)) :
    let c : ℕ := 2^(n.primeFactors.card-1)
    4 ≤ c ∧
    ((c:ℤ)-2)*n < ((n.divisors.card:ℤ)-c+1)*(S n - 2*(n:ℤ)) ∧
    2*(n:ℤ) < S n ∧ S n < 4*(n:ℤ) := by
  let c : ℕ := 2^(n.primeFactors.card-1)
  have hw := three_blocks6 hn hne ha
  have hn1 : 1<n := by
    by_contra! h
    exact hne ⟨0,by simp;omega⟩
  have h4 : 4≤c := (show 4 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hτ : c≤n.divisors.card :=
    (Nat.pow_le_pow_right (by omega : 0<2) (Nat.sub_le _ 1)).trans (tau_floor6 hn)
  have h := support_cut6 hn1 (by omega)
  have hd : D n=0 := sub_eq_zero.mpr ha
  change ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n)+((c:ℤ)-2)*n < D n at h
  have hi : ((c:ℤ)-2)*n < ((n.divisors.card:ℤ)-c+1)*(S n - 2*(n:ℤ)) := by
    linarith only [h,hd]
  refine ⟨h4,hi,?_,solution_abundancy5 hn ha⟩
  have hh : 0<((c:ℤ)-2)*n := mul_pos (by omega) (by omega)
  exact sub_pos.mp (pos_of_mul_pos_right (hh.trans hi) (by omega))

/-- In particular, the original equivalence holds on the entire
non-abundant region, including every perfect number. -/
theorem conjecture_nonabundant6 {n : ℕ} (hn : 0<n) (hs : S n ≤ 2*(n:ℤ)) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha => ?_,sufficiency⟩
  by_contra hne
  exact hs.not_gt (solution_band6 hn hne ha).2.2.1

/-- If the abundancy is integral at a positive solution other than 1,
it could only be 3. -/
theorem integral_ratio6 {n z : ℕ} (hn : 1<n) (ha : a n = (σ 1 n : ℤ))
    (hs : S n = (z:ℤ)*n) : z = 3 := by
  have hn0 : 0<n := by omega
  have hni : (0:ℤ)<n := by omega
  by_cases hne : ∃ j : ℕ, n=2^j
  · obtain ⟨j,rfl⟩ := hne
    rw [S_two,Nat.cast_pow,pow_succ] at hs
    norm_num at hs
    have ht : (1:ℤ)<2^j := by exact_mod_cast hn
    rcases le_or_gt z 1 with hz|hz
    · linarith only [ht,hs,mul_le_mul_of_nonneg_right (by omega : (z:ℤ)≤1)
        (show (0:ℤ)≤2^j by positivity)]
    · have hh := mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤z) (show (0:ℤ)≤2^j by positivity)
      linarith only [hh,hs]
  obtain ⟨h1,h2⟩ := (solution_band6 hn0 hne ha).2.2
  rw [hs] at h1 h2
  have hl := lt_of_mul_lt_mul_right h1 hni.le
  have hu := lt_of_mul_lt_mul_right h2 hni.le
  omega


/-! ### A stronger upper bound when the odd part is a square.

At an odd prime of exponent at least four the weighted average captures
at least 7/10 of the ordinary excess over 1. The polynomial below converts
this affine estimate to one that is multiplicative, with no real powers.
-/

theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

theorem thick_affine6 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 4≤e) :
    (3*(p:ℤ)^e+7*S (p^e))*((e:ℤ)+1) ≤ 10*F (p^e) := by
  have hp3 : (3:ℤ) ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hσ : (p:ℤ)^e ≤ S (p^e) := by exact_mod_cast sigma_base6 (Nat.pow_pos hp.pos (n:=e))
  have hg := S_geom hp e
  rw [pow_succ] at hg
  have hs : 2*S (p^e) ≤ 3*(p:ℤ)^e := by
    linarith only [hg,mul_nonneg (sub_nonneg.mpr hp3) (sub_nonneg.mpr hσ)]
  have hc := H_coeff hp e
  rw [H,P_pp hp] at hc
  have he4 : (4:ℤ)≤e := by omega
  apply le_of_mul_le_mul_left _ (by omega : (0:ℤ)<(p:ℤ)-1)
  linarith only [hc,hs,he4,mul_nonneg (sub_nonneg.mpr he4)
    (show (0:ℤ)≤(p:ℤ)^e by positivity),congrArg (fun w : ℤ => w*((e:ℤ)+1)) hg]

theorem weighted_mean6 {x y : ℤ} (hx : 0≤x) (hy : x≤y) :
    10^10*x^3*y^7 ≤ (3*x+7*y)^10 := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hy
  have h : (3*x+7*(x+d))^10 - 10^10*x^3*(x+d)^7 =
    10500000000*x^8*d^2 +
    61600000000*x^7*d^3 +
    154210000000*x^6*d^4 +
    213536400000*x^5*d^5 +
    177062900000*x^4*d^6 +
    88825160000*x^3*d^7 +
    25941604500*x^2*d^8 +
    4035360700*x^1*d^9 +
    282475249*x^0*d^10 := by ring
  exact sub_nonneg.mp (by rw [h];positivity)

theorem thick_local6 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 4≤e) :
    S (p^e)^7 * P (p^e)^10 ≤ ((p^e:ℕ):ℤ)^7 * F (p^e)^10 := by
  have hx : (0:ℤ) < (p:ℤ)^e := pow_pos (by exact_mod_cast hp.pos) _
  have hs : (p:ℤ)^e ≤ S (p^e) := by exact_mod_cast sigma_base6 (Nat.pow_pos hp.pos (n:=e))
  have h₁ := mul_le_mul_of_nonneg_right (weighted_mean6 hx.le hs)
    (show 0≤((e:ℤ)+1)^10 by positivity)
  have h₂ := pow_le_pow_left₀ (show 0≤(3*(p:ℤ)^e+7*S (p^e))*((e:ℤ)+1) by positivity)
    (thick_affine6 hp ho he) 10
  rw [P_pp hp,Nat.cast_pow]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0≤((p:ℤ)^e)^7 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0≤((p:ℤ)^e)^7 by positivity)
  linarith only [h₃,h₄]

theorem thick_product6 {m : ℕ} (ho : Odd m) (ht : Thick5 5 m) :
    S m^7 * P m^10 ≤ (m:ℤ)^7 * F m^10 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at ho;omega
  | one => norm_num [S,P,F]
  | prime_pow p e hp he =>
    have op : Odd p := by
      by_contra! h
      exact Nat.not_even_iff_odd.mpr ho ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero he.ne')
    have hle := ht p (by rw [Nat.primeFactors_prime_pow he.ne' hp];simp)
    rw [hp.factorization_pow,Finsupp.single_eq_same] at hle
    exact thick_local6 hp op (by omega)
  | coprime x y hx hy hc ix iy =>
    obtain ⟨ox,oy⟩ := Nat.odd_mul.mp ho
    have hx0 : 0<x := by omega
    have hy0 : 0<y := by omega
    have s := s5_pos hy0
    have hi := mul_le_mul (ix ox (thick5_left hx0 hy0 hc ht))
      (iy oy (thick5_left hy0 hx0 hc.symm (by rw [mul_comm];exact ht)))
      (show 0≤S y^7*P y^10 by positivity) (show 0≤(x:ℤ)^7*F x^10 by positivity)
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi]

theorem dyadic_upper6 (k : ℕ) :
    S (2^k)^7 * (2*P (2^k))^10 < (3*((2^k:ℕ):ℤ))^7 * F (2^k)^10 := by
  by_cases hk : k<4
  · rw [S_two,F_two,P_pp prime_two]
    have ht : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases ht with rfl|rfl|rfl|rfl <;> norm_num
  have hp := P_pp_pos prime_two k
  have hf := f5_pos (Nat.pow_pos Nat.prime_two.pos (n:=k))
  have hn : (0:ℤ)<((2^k:ℕ):ℤ) := by positivity
  have hs : S (2^k) ≤ 2*((2^k:ℕ):ℤ) := by
    rw [S_two,pow_succ];norm_num;omega
  have ht : 8*P (2^k) ≤ 5*F (2^k) := by
    rw [F_two,P_pp prime_two,pow_succ]
    norm_num
    linarith only [mul_nonneg (by omega : (0:ℤ)≤(k:ℤ)-4) (show (0:ℤ)≤2^k by positivity)]
  have hσ := s5_pos (Nat.pow_pos Nat.prime_two.pos (n:=k))
  have h₁ := pow_le_pow_left₀ hσ.le hs 7
  have h₂ := pow_le_pow_left₀ (by positivity : 0≤8*P (2^k)) ht 10
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ : 0 < ((2^k:ℕ):ℤ)^7*F (2^k)^10 := by positivity
  linarith only [h₃,h₄]

theorem thick_abundancy6 (k : ℕ) {m : ℕ} (ho : Odd m) (ht : Thick5 5 m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    S (2^k*m) < 3*((2^k*m:ℕ):ℤ) := by
  have hm : 0<m := by rw [Nat.odd_iff] at ho;omega
  have hn : 0<2^k*m := by positivity
  have hs := s5_pos hn
  have hf := f5_pos hn
  have hσ := s5_pos hm
  have hπ := p5_pos hm
  have h₁ : S (2^k*m)^7*(2*P (2^k*m))^10 <
      (3*((2^k*m:ℕ):ℤ))^7*F (2^k*m)^10 := by
    have hi := mul_lt_mul_of_pos_right (dyadic_upper6 k)
      (show 0<S m^7*P m^10 by positivity)
    have hj := mul_le_mul_of_nonneg_left (thick_product6 ho ht)
      (show 0≤(3*((2^k:ℕ):ℤ))^7 * F (2^k)^10 by positivity)
    have hc := (Nat.coprime_two_left.mpr ho).pow_left k
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi,hj]
  have hd : D (2^k*m) = 0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at hd
  by_contra! h
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℤ)≤3*((2^k*m:ℕ):ℤ)) h 7
  have h₃ := pow_le_pow_left₀ hf.le (by linarith only [hs,hd] :
    F (2^k*m) ≤ 2*P (2^k*m)) 10
  exact h₁.not_ge (mul_le_mul h₂ h₃ (by positivity) (by positivity))

theorem square_abundancy6 (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hs : ∃ t : ℕ, m=t^2) :
    S (2^k*m) < 3*((2^k*m:ℕ):ℤ) := by
  obtain ⟨u,rfl⟩ := square_must_be_fourth k hm ha hs
  apply thick_abundancy6 k hm _ ha
  intro p hp
  have he := support_pos hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he ⊢
  omega

/-- The square-odd-part branch cannot contain any positive integer
multiple of n as its divisor sum (apart from n=1). -/
theorem square_not_multiple6 (k : ℕ) {m : ℕ} (hm : Odd m) (hn : 1<2^k*m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hs : ∃ t : ℕ, m=t^2) :
    ¬ (2^k*m) ∣ σ 1 (2^k*m) := by
  rintro ⟨z,hz⟩
  have h : S (2^k*m) = (z:ℤ)*((2^k*m:ℕ):ℤ) := by
    unfold S
    rw [hz,mul_comm (2^k*m) z,Nat.cast_mul]
  have he := integral_ratio6 hn ha h
  rw [he] at h
  norm_num only [Nat.cast_ofNat] at h
  exact (square_abundancy6 k hm ha hs).ne h

/- Original target (quotation only; the full converse is still open here):
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

/- Dependency audit for Round 6. -/
#print axioms one_block6
#print axioms three_blocks6
#print axioms tau_floor6
#print axioms layer_loss6
#print axioms slack_identity6
#print axioms abundance_cut6
#print axioms support_cut6
#print axioms solution_band6
#print axioms conjecture_nonabundant6
#print axioms integral_ratio6
#print axioms sigma_base6
#print axioms thick_affine6
#print axioms weighted_mean6
#print axioms thick_local6
#print axioms thick_product6
#print axioms dyadic_upper6
#print axioms thick_abundancy6
#print axioms square_abundancy6
#print axioms square_not_multiple6

end OeisA245212


namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-! ## Round 7. A common period and exact, two-variable box elimination.

The search program and its run are separate from these general theorems.
In particular no output of an external search is a premise of this file.
-/


def stride7 (h : ℕ) : ℕ := h / Nat.gcd h (2^h-1)
def period7 (h : ℕ) : ℕ := 2^h * stride7 h
def supply7 (h : ℕ) : ℕ := (2^h-1) / Nat.gcd h (2^h-1)

theorem stride_pos7 {h : ℕ} (hh : 0<h) : 0<stride7 h :=
  Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hh)

theorem period_pos7 {h : ℕ} (hh : 0<h) : 0<period7 h :=
  Nat.mul_pos (by positivity) (stride_pos7 hh)

theorem reduced_ratio7 {h z q : ℕ} (hh : 0<h)
    (he : h*z=(2^h-1)*q) :
    ∃ j : ℕ, q=stride7 h*j ∧ z=supply7 h*j := by
  let g := Nat.gcd h (2^h-1)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hh
  have hc : (stride7 h).Coprime (supply7 h) := Nat.coprime_div_gcd_div_gcd hg
  have h1 : stride7 h*g=h := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : supply7 h*g=2^h-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h3 : stride7 h*z=supply7 h*q := by
    apply Nat.mul_right_cancel hg
    rw [mul_right_comm, h1, mul_right_comm _ q, h2, he]
  obtain ⟨j,hj⟩ := hc.dvd_of_dvd_mul_left (show stride7 h ∣ supply7 h*q by
    rw [← h3]; exact Nat.dvd_mul_right _ _)
  refine ⟨j,hj,Nat.mul_left_cancel (stride_pos7 hh) ?_⟩
  rw [h3,hj]
  ring

/-- A primitive lattice point, not just divisibility by the dyadic part.
For a solution both L and H are fixed multiples of the very same j. -/
theorem primitive_ray7 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    ∃ j : ℕ, 0<j ∧
      L m = (period7 (k+1):ℤ)*(j:ℤ) ∧ H m = (supply7 (k+1):ℤ)*(j:ℤ) := by
  obtain ⟨q,hq,he⟩ := (solution_iff k hm).mp ha
  have hL := L_pos hm1
  have hH := H_pos hm1
  have hq0 : 0<q := pos_of_mul_pos_right (by rw [← hq];exact hL :
    0<(2:ℤ)^(k+1)*q) (by positivity)
  have hq' : (q.toNat:ℤ)=q := Int.toNat_of_nonneg hq0.le
  have hH' : ((H m).toNat:ℤ)=H m := Int.toNat_of_nonneg hH.le
  have he' : (k+1)*(H m).toNat=(2^(k+1)-1)*q.toNat := by
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (Nat.one_le_pow (k+1) 2 (by decide) : (1:ℕ)≤2^(k+1))]
    rw [hq',hH']
    exact he
  obtain ⟨j,hj,hz⟩ := reduced_ratio7 (by omega) he'
  have hj0 : 0<j := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hj;omega)
  have hqj : q=(stride7 (k+1):ℤ)*(j:ℤ) := by
    rw [← hq',hj,Nat.cast_mul]
  refine ⟨j,hj0,?_,?_⟩
  · rw [hq,hqj,period7,Nat.cast_mul,Nat.cast_pow]
    norm_num
    ring
  · rw [← hH',hz,Nat.cast_mul]

/-- A prime dividing the reduced Mersenne factor cannot occur in F(m)
without also occurring in m or its divisor count. -/
theorem supply_prime7 (k : ℕ) {p m : ℕ} (hp : p.Prime) (hm : Odd m)
    (hm1 : 1<m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hs : p ∣ supply7 (k+1)) :
    (p:ℤ) ∣ F m ↔ p ∣ m ∨ p ∣ m.divisors.card := by
  obtain ⟨j,_,_,he⟩ := primitive_ray7 k hm hm1 ha
  have hd : (p:ℤ) ∣ F m - P m := by
    rw [← show H m=F m-P m by rfl,he]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hs) _
  have hpp : (p:ℤ) ∣ P m ↔ p ∣ m ∨ p ∣ m.divisors.card := by
    rw [P,← hp.dvd_mul]
    exact_mod_cast Iff.rfl
  rw [← hpp]
  exact ⟨fun hf => by simpa using dvd_sub hf hd, fun hu => by simpa using dvd_add hd hu⟩

/-- In particular, for a small prime the m alternative is impossible. -/
theorem supply_sieve7 (k : ℕ) {p m : ℕ} (hp : p.Prime) (hm : Odd m)
    (hm1 : 1<m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hs : p ∣ supply7 (k+1)) (hk : 2*p≤k) :
    (p:ℤ) ∣ F m ↔ p ∣ m.divisors.card := by
  have hnp : ¬p ∣ m := fun hd => hk.not_gt (exponent_bound hm hm1 ha hp hd)
  rw [supply_prime7 k hp hm hm1 ha hs, or_iff_right hnp]


/-! ### The forced last argument is antitone in the preceding one -/

theorem scaled_terms7 {x y : ℕ} (hxy : x≤y) (e : ℕ) :
    rf e y*x^e ≤ rf e x*y^e ∧ rs e y*x^e ≤ rs e x*y^e := by
  induction e with
  | zero => simp [rf,rs]
  | succ e ih =>
    obtain ⟨hf,hs⟩ := ih
    have h1 := Nat.mul_le_mul hf hxy
    have h2 := Nat.mul_le_mul hs hxy
    rw [rf,rf,rs,rs,pow_succ,pow_succ]
    exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem scaled_cost7 {x y : ℕ} (hxy : x≤y) (h t v w e : ℕ) :
    rRight h t (v*rf e y) (w*rs e y)*x^e ≤
    rRight h t (v*rf e x) (w*rs e x)*y^e := by
  obtain ⟨hf,hs⟩ := scaled_terms7 hxy e
  unfold rRight
  linarith only [Nat.mul_le_mul_left (rAlpha h*v*t) hf,
    Nat.mul_le_mul_left (rBeta h*w) hs]

def tailGap7 (h e d u v w x : ℕ) : ℕ :=
  rGap h (d+2) (u*x^e) (v*rf e x) (w*rs e x)

def tailChoice7 (h e d u v w x : ℕ) : ℕ :=
  rChoice h d (u*x^e) (v*rf e x) (w*rs e x)

theorem scaled_gap7 {x y : ℕ} (hxy : x≤y) (h e d u v w : ℕ) :
    tailGap7 h e d u v w x*y^e ≤ tailGap7 h e d u v w y*x^e := by
  unfold tailGap7 rGap
  rw [Nat.sub_mul,Nat.sub_mul,rLeft_step,rLeft_step,
    mul_right_comm (rLeft h u) (x^e) (y^e)]
  exact Nat.sub_le_sub_left (scaled_cost7 hxy h (d+2) v w e) _

theorem tailGap_pos7 {x y h e d u v w : ℕ} (hx : 0<x) (hxy : x≤y)
    (hg : 0<tailGap7 h e d u v w x) : 0<tailGap7 h e d u v w y := by
  have hy := hx.trans_le hxy
  have h1 := lt_of_lt_of_le (Nat.mul_pos hg (Nat.pow_pos hy (n:=e)))
    (scaled_gap7 hxy h e d u v w)
  exact Nat.pos_of_ne_zero (by intro hh;rw [hh,zero_mul] at h1;omega)

/-- A ceiling comparison with no division in the hypotheses. -/
theorem ceiling_cross7 {n₁ n₂ d₁ d₂ l r : ℕ}
    (hl : 0<l) (hr : 0<r) (hd : 0<d₁) (hn : 0<n₂)
    (hnm : n₂*l≤n₁*r) (hdm : d₁*r≤d₂*l) :
    (n₂-1)/d₂ + 1 ≤ (n₁-1)/d₁ + 1 := by
  let k := (n₂-1)/d₂
  have hh : k*d₂ < n₂ := (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have ht : k*d₁*r < n₁*r := by
    calc
      k*d₁*r = k*(d₁*r) := mul_assoc _ _ _
      _ ≤ k*(d₂*l) := Nat.mul_le_mul_left k hdm
      _ = k*d₂*l := (mul_assoc _ _ _).symm
      _ < n₂*l := (Nat.mul_lt_mul_right hl).mpr hh
      _ ≤ n₁*r := hnm
  have hlt := (Nat.mul_lt_mul_right hr).mp ht
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le hd).mpr (by change k*d₁≤n₁-1;omega)) _

/-- The last prime candidate is decreasing in the weak sense, at every
pair of exponents. The next-to-last exponent is e, the final one d+1. -/
theorem tail_antitone7 {x y h e d u v w : ℕ} (hx : 0<x) (hxy : x≤y)
    (hv : 0<v) (hg : 0<tailGap7 h e d u v w x) :
    tailChoice7 h e d u v w y ≤ tailChoice7 h e d u v w x := by
  have hy := hx.trans_le hxy
  have hrf := (rp_order e hy).1.trans_le (rp_order e hy).2.1
  have hal : 0<rAlpha h := Nat.succ_pos _
  have hn : 0<rRight h (d+1) (v*rf e y) (w*rs e y) := by
    unfold rRight
    positivity
  exact ceiling_cross7 (Nat.pow_pos hx) (Nat.pow_pos hy) hg hn
    (scaled_cost7 hxy h (d+1) v w e) (scaled_gap7 hxy h e d u v w)


/-! ### The remaining two variables can be treated as one rectangle -/

theorem gain7 {x y : ℕ} (hxy : x≤y) (e : ℕ) :
    rs e x ≤ rs e y ∧ rf e x + rs e y ≤ rf e y + rs e x := by
  induction e with
  | zero => simp [rs,rf]
  | succ e ih =>
    have hp := Nat.pow_le_pow_left hxy (e+1)
    rw [rs,rs,rf,rf]
    exact ⟨Nat.add_le_add hp ih.1,
      by linarith only [ih.2,Nat.mul_le_mul_left (e+1) hp]⟩

theorem weighted_gain7 {x y v w : ℕ} (hxy : x≤y) (hvw : w≤v) (e : ℕ) :
    v*rf e x+w*rs e y ≤ v*rf e y+w*rs e x := by
  obtain ⟨hs,hf⟩ := gain7 hxy e
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hvw
  rw [hb]
  linarith only [Nat.mul_le_mul_left w hf, Nat.mul_le_mul_left b (by omega : rf e x ≤ rf e y)]

def boxValue7 (e d v w x y : ℕ) : ℕ :=
  v*rf e x*rf (d+1) y - w*rs e x*rs (d+1) y

theorem box_mono7 {e d v w i j x y : ℕ}
    (hvw : w≤v) (hi : 0 < i) (hj : 0<j) (hix : i≤x) (hjy : j≤y) :
    boxValue7 e d v w i j ≤ boxValue7 e d v w x y := by
  have h₁ := weighted_gain7 hix (Nat.mul_le_mul hvw (rp_order (d+1) hj).2.1) e
  have h₂ := weighted_gain7 hjy (Nat.mul_le_mul hvw (rp_order e (hi.trans_le hix)).2.1) (d+1)
  have ht : v*rf e i*rf (d+1) j + w*rs e x*rs (d+1) y ≤
      v*rf e x*rf (d+1) y + w*rs e i*rs (d+1) j := by
    linarith only [h₁,h₂]
  unfold boxValue7
  omega

theorem interval_multiple7 {b t m j : ℕ} (hm : 0<m) (hj : 0<j)
    (hl : b≤m*j) (hu : m*j≤t) : (b-1)/m < t/m := by
  rw [mul_comm m j] at hl hu
  have hp := Nat.mul_pos hj hm
  exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hm).mpr (by omega : b-1<j*m))
    ((Nat.le_div_iff_mul_le hm).mpr hu)

/-- A whole interval can be discarded by comparing just two quotients.
No primality or residue test on the interior of the interval is needed. -/
theorem rectangle_test7 {k m e d u v w i j x y : ℕ}
    (hm : Odd m) (hm1 : 1<m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hf : Fingerprint m (↑(u*x^e*y^(d+1))) (↑(v*rf e x*rf (d+1) y))
      (↑(w*rs e x*rs (d+1) y)))
    (hw : 0<w) (hvw : w≤v) (hi : 0 < i) (hix : i≤x) (hxj : x≤j) (hy : 0<y)
    (hg : 0<tailGap7 (k+1) e d u v w i) :
    (boxValue7 e d v w i (tailChoice7 (k+1) e d u v w j)-1) / period7 (k+1) <
      boxValue7 e d v w j (tailChoice7 (k+1) e d u v w i) / period7 (k+1) := by
  have hx := hi.trans_le hix
  have hv := hw.trans_le hvw
  have ho := rp_order e hx
  have hvr := Nat.mul_pos hv (ho.1.trans_le ho.2.1)
  have hwr := Nat.mul_pos hw ho.1
  have hlast : tailChoice7 (k+1) e d u v w x = y :=
    rChoice_eq hvr hwr hy (ray_nat hm hf ha)
  have huh := tail_antitone7 hi hix hv hg
  have hlh := tail_antitone7 hx hxj hv (tailGap_pos7 hi hix hg)
  rw [hlast] at huh hlh
  have hl := box_mono7 (e:=e) (d:=d) hvw hi (by unfold tailChoice7 rChoice;exact Nat.succ_pos _) hix hlh
  have hu := box_mono7 (e:=e) (d:=d) hvw hx hy hxj huh
  obtain ⟨b,hb,he,_⟩ := primitive_ray7 k hm hm1 ha
  rw [L,hf.2.1,hf.2.2,← Nat.cast_mul] at he
  have he' : boxValue7 e d v w x y = period7 (k+1)*b := by
    unfold boxValue7
    omega
  rw [he'] at hl hu
  exact interval_multiple7 (period_pos7 (by omega)) hb hl hu


/-! ### An odd-prime obstruction which survives common factors with h -/

theorem geometric_power7 {p a : ℕ} (ha : a ≡ 1 [MOD p]) (n : ℕ) :
    (∑ i ∈ Finset.range n, a^i) ≡ n [MOD p] := by
  induction n with
  | zero => simp; exact Nat.ModEq.refl _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using ha.pow n : a^n ≡ 1 [MOD p])

theorem strip_lift7 {p d h z t : ℕ} (hp : p.Prime) (hc : d.Coprime p)
    (hd : 2^d ≡ 1 [MOD p]) (hh : 0<h) (hdh : d ∣ h)
    (he : h*z=(2^h-1)*t) : p ∣ z := by
  have hm (n : ℕ) (hn : d ∣ n) : 2^n ≡ 1 [MOD p] := by
    obtain ⟨j,rfl⟩ := hn
    rw [pow_mul]
    simpa using hd.pow j
  induction h using Nat.strong_induction_on generalizing t with
  | h h ih =>
    by_cases ph : p ∣ h
    · obtain ⟨u,hu⟩ := ph
      have hu0 : 0<u := Nat.pos_of_ne_zero (by intro ho;rw [ho,mul_zero] at hu;omega)
      have hul : u<h := by
        rw [hu]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
      have hdu : d ∣ u := hc.dvd_of_dvd_mul_left (by rw [← hu];exact hdh)
      have hg := geometric_power7 (hm u hdu) p
      have hdg : p ∣ ∑ i ∈ Finset.range p, (2^u)^i :=
        (hg.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
      obtain ⟨s,hs⟩ := hdg
      have hgeo := geom_sum_mul_add ((2:ℕ)^u-1) p
      rw [Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide)),hs] at hgeo
      have hq : 2^h-1=p*s*(2^u-1) := by
        rw [hu,mul_comm p u,pow_mul,← hgeo,Nat.add_sub_cancel]
      apply ih u hul hu0 hdu (t:=s*t)
      apply Nat.mul_left_cancel hp.pos
      calc
        p*(u*z) = h*z := by rw [hu,mul_assoc]
        _ = (2^h-1)*t := he
        _ = p*((2^u-1)*(s*t)) := by rw [hq];ring
    · have hm' : p ∣ 2^h-1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow h 2 (by decide))).mp (hm h hdh).symm
      exact (hp.dvd_mul.mp (show p ∣ h*z by rw [he]; exact dvd_mul_of_dvd_left hm' _)).resolve_left ph

/-- If the period d of 2 modulo p divides h and p does not divide d,
p necessarily divides the reduced supply, even when p divides h. -/
theorem survives_reduction7 {p d h : ℕ} (hp : p.Prime) (hc : d.Coprime p)
    (hd : 2^d ≡ 1 [MOD p]) (hh : 0<h) (hdh : d ∣ h) : p ∣ supply7 h := by
  let g := Nat.gcd h (2^h-1)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hh
  have h1 : stride7 h*g=h := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : supply7 h*g=2^h-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  apply strip_lift7 hp hc hd hh hdh (t:=stride7 h)
  apply Nat.mul_right_cancel hg
  rw [mul_assoc,h2,mul_assoc,h1,mul_comm]

theorem period_sieve7 (k : ℕ) {p d m : ℕ} (hp : p.Prime) (hc : d.Coprime p)
    (hd : 2^d ≡ 1 [MOD p]) (hdh : d ∣ k+1) (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hk : 2*p≤k) :
    (p:ℤ) ∣ F m ↔ p ∣ m.divisors.card :=
  supply_sieve7 k hp hm hm1 ha (survives_reduction7 hp hc hd (by omega) hdh) hk


theorem square_mod_three7 {q : ℕ} (hn : ¬3 ∣ q) :
    ∃ a : ℤ, (q:ℤ)^2-1=3*a := by
  let b := (q:ℤ)/3
  have hr : (q:ℤ)=3*b+1 ∨ (q:ℤ)=3*b+2 := by unfold b;omega
  rcases hr with h|h
  · exact ⟨3*b^2+2*b,by rw [h];ring⟩
  · exact ⟨3*b^2+4*b+1,by rw [h];ring⟩

/-- This residue works for every prime except 3, independently of its
residue class modulo 3. -/
theorem four_mod_six7 {q : ℕ} (hq : q.Prime) (hn : ¬3 ∣ q) (t : ℕ) :
    (3:ℤ) ∣ F (q^(6*t+4)) := by
  obtain ⟨a,ha⟩ := square_mod_three7 hn
  have hf : (3:ℤ) ∣ F (q^4) := by
    rw [(prime_polys hq 4).2.1]
    norm_num [rf]
    refine ⟨a*(5*(q:ℤ)^2+4*q+8)+2*q+3,?_⟩
    linarith only [congrArg (fun z : ℤ => z*(5*(q:ℤ)^2+4*q+8)) ha]
  have hs : (3:ℤ) ∣ S (q^5) := by
    rw [(prime_polys hq 5).2.2]
    norm_num [rs]
    refine ⟨((q:ℤ)+1)*(a*((q:ℤ)^2+2)+1),?_⟩
    linarith only [congrArg (fun z : ℤ => z*((q:ℤ)+1)*((q:ℤ)^2+2)) ha]
  have hf5 : (3:ℤ) ∣ F (q^5) := by
    rw [show (5:ℕ)=4+1 by rfl,F_step hq,P_pp hq]
    exact dvd_add hf (dvd_mul_of_dvd_right (by norm_num) _)
  induction t with
  | zero => exact hf
  | succ t ih =>
    rw [show 6*(t+1)+4=6*t+4+5+1 by omega,F_block hq (6*t+4) 5]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_add hf5 (dvd_mul_of_dvd_right hs _)) _)

/-- If k is odd and at least 7, an exponent 4 modulo 6 in the odd
part must be accompanied by a multiple of 3 in its divisor count.
For instance this excludes fourth powers of nontrivial squarefree odd
numbers for all these k. -/
theorem exponent_sieve_three7 (k : ℕ) {m q : ℕ} (hk : 7≤k) (ho : Odd k)
    (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hq : q ∈ m.primeFactors) (he : m.factorization q%6=4) :
    3 ∣ m.divisors.card := by
  have hp : Nat.Prime 3 := by decide
  have h3 : ¬3 ∣ m := fun h => (show 2*3≤k by omega).not_gt (exponent_bound hm hm1 ha hp h)
  have hq3 : ¬3 ∣ q := fun h => h3 (dvd_trans h (Nat.mem_primeFactors.mp hq).2.1)
  have hk2 : 2 ∣ k+1 := by rw [Nat.odd_iff] at ho;omega
  apply (period_sieve7 k hp (by decide : Nat.Coprime 2 3) (by decide) hk2 hm hm1 ha (by omega)).mp
  have hqp := (Nat.mem_primeFactors.mp hq).1
  have hc := Nat.coprime_ordCompl hqp (show m≠0 by omega)
  have hid : F m = F (q^(m.factorization q)) * F (m/q^(m.factorization q)) := by
    rw [← F_mul (hc.pow_left _),Nat.ordProj_mul_ordCompl_eq_self]
  rw [hid,show m.factorization q=6*(m.factorization q/6)+4 by omega]
  exact dvd_mul_of_dvd_left (four_mod_six7 hqp hq3 _) _


theorem forced_companion7 (k : ℕ) {m q : ℕ} (hk : 7≤k) (ho : Odd k)
    (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hq : q ∈ m.primeFactors) (he : m.factorization q%6=4) :
    ∃ r ∈ m.primeFactors, r≠q ∧ m.factorization r%3=2 := by
  have hd := exponent_sieve_three7 k hk ho hm hm1 ha hq he
  rw [Nat.card_divisors (show m≠0 by omega)] at hd
  have hp : Nat.Prime 3 := by decide
  obtain ⟨r,hr,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun p : ℕ => m.factorization p+1)).mp hd
  refine ⟨r,hr,?_,by omega⟩
  intro hh
  subst r
  omega

theorem exclude_all_four_mod_six7 (k : ℕ) {m : ℕ} (hk : 7≤k) (ho : Odd k)
    (hm : Odd m) (hm1 : 1<m)
    (he : ∀ p ∈ m.primeFactors, m.factorization p%6=4) :
    a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ) := by
  intro ha
  obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hm1
  obtain ⟨r,hr,_,hcon⟩ := forced_companion7 k hk ho hm hm1 ha hq (he q hq)
  have := he r hr
  omega

theorem exclude_squarefree_fourth7 (k : ℕ) {u : ℕ} (hk : 7≤k) (ho : Odd k)
    (hu : Odd u) (hu1 : 1<u) (hs : Squarefree u) :
    a (2^k*u^4) ≠ (σ 1 (2^k*u^4) : ℤ) := by
  apply exclude_all_four_mod_six7 k hk ho hu.pow (Nat.one_lt_pow (by decide) hu1)
  intro p hp
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hs hpp (hpp.dvd_of_dvd_pow hd)]

/- Dependency audit for Round 7. -/
#print axioms stride_pos7
#print axioms period_pos7
#print axioms reduced_ratio7
#print axioms primitive_ray7
#print axioms supply_prime7
#print axioms supply_sieve7
#print axioms scaled_terms7
#print axioms scaled_cost7
#print axioms scaled_gap7
#print axioms tailGap_pos7
#print axioms ceiling_cross7
#print axioms tail_antitone7
#print axioms gain7
#print axioms weighted_gain7
#print axioms box_mono7
#print axioms interval_multiple7
#print axioms rectangle_test7
#print axioms geometric_power7
#print axioms strip_lift7
#print axioms survives_reduction7
#print axioms period_sieve7
#print axioms square_mod_three7
#print axioms four_mod_six7
#print axioms exponent_sieve_three7
#print axioms forced_companion7
#print axioms exclude_all_four_mod_six7
#print axioms exclude_squarefree_fourth7

end OeisA245212
