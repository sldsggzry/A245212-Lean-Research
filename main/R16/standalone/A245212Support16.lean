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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max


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

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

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


theorem P_le_F {n : ℕ} (hn : 0 < n) : P n ≤ F n := by
  rw [F_decompose hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by unfold P; positivity))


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


theorem support_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h


theorem s5_pos {b : ℕ} (hb : 0<b) : 0<S b := by
  unfold S
  exact_mod_cast ArithmeticFunction.sigma_pos 1 b hb.ne'

theorem fs5 {b : ℕ} (hb : 0<b) : S b ≤ F b :=
  (S_le_P b).trans (P_le_F hb)

theorem f5_pos {b : ℕ} (hb : 0<b) : 0<F b :=
  lt_of_lt_of_le (s5_pos hb) (fs5 hb)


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


/-- Full local factorization in the existing exact-support notation. -/
theorem blocks14 {n : ℕ} (hn : 0<n) :
    F n=SupportProd (fun q e => F (q^e)) n ∧ S n=SupportProd (fun q e => S (q^e)) n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [SupportProd,F,P,S]
  | prime_pow p e hp he =>
    rw [SupportProd.pp _ hp he,SupportProd.pp _ hp he]
    exact ⟨rfl,rfl⟩
  | coprime x y hx hy hxy ix iy =>
    have hx' : 0<x := by omega
    have hy' : 0<y := by omega
    rw [F_mul hxy,S_mul hxy,SupportProd.mul _ hx' hy' hxy,SupportProd.mul _ hx' hy' hxy,
      (ix hx').1,(ix hx').2,(iy hy').1,(iy hy').2]
    exact ⟨rfl,rfl⟩


/-! ## Effective finiteness with only the number of distinct prime divisors bounded

This is a self-contained Mathlib-only file. No other project modules or
numerical certificates are required. It proves an effective height theorem,
NOT the original unrestricted conjecture. The main applications are
distinct_support_height15, finite_distinct_support15, finite_reduction15,
and odd_support_height15. See the accompanying report for a plain proof.

Original conjecture (quoted only, not used as input):
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

/-! ### Coord -/

/-- A rational Euler pair with an explicit common denominator. -/
structure W15 where
  f : ℚ
  s : ℚ
  d : ℕ

def X15 (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
def B15 (p h : ℕ) : ℚ := X15 p / h
def A15 (p h : ℕ) : ℚ := X15 p - B15 p h / ((p:ℚ)-1)
def u15 (p h : ℕ) : ℚ := 1/(p:ℚ)^h
def sat15 (p h : ℕ) : W15 := ⟨A15 p h, B15 p h, h*(p-1)^2⟩
def far15 (h : ℕ) : W15 := ⟨1,1/(h:ℚ),h⟩
def exact15 (p h : ℕ) : W15 :=
  ⟨A15 p h+B15 p h*u15 p h/((p:ℚ)-1),B15 p h*(1-u15 p h), h*p^(h-1)⟩

def Valid15 (s : Finset ℕ) (h : ℕ → ℕ) := ∀ p ∈ s, Nat.Prime p ∧ 2 ≤ h p

def tight15 (w : W15) : Prop :=
    1≤w.f ∧ w.f≤2 ∧ 0<w.s ∧ w.s≤1

def ratio15 (w : W15) (h : ℕ) : Prop :=
    (3/2:ℚ)*w.s≤w.f ∧ ((h:ℚ)-1)*w.s≤w.f

def num15 (w : W15) : Prop :=
  0<w.d ∧ ∃ a b : ℕ, w.f*w.d=a ∧ w.s*w.d=b

theorem Xbounds15 {p : ℕ} (hp : 2≤p) :
    1≤(p:ℚ)-1 ∧ X15 p = 1+1/((p:ℚ)-1) ∧ 1<X15 p ∧ X15 p≤2 := by
  have h : (2:ℚ)≤p := by exact_mod_cast hp
  have h1 : (0:ℚ)<(p:ℚ)-1 := by linarith
  have he : X15 p = 1+1/((p:ℚ)-1) := by unfold X15;field_simp;ring
  exact ⟨by linarith,he,by rw [he]; have := one_div_pos.mpr h1;linarith,
    (div_le_iff₀ h1).mpr (by linarith)⟩

theorem ubounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    0 < u15 p h ∧ u15 p h<1 ∧ 1/(h:ℚ)<B15 p h*(1-u15 p h) := by
  have hp0 : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
  have hh0 : (0:ℚ)<h := by exact_mod_cast (by omega : 0<h)
  have h1 : (0:ℚ)<p-1 := by linarith
  have ht : (p:ℚ)<(p:ℚ)^h := by
    have ht' : p^1 < p^h := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one] at ht'
    exact_mod_cast ht'
  have hu : 0<(p:ℚ)^h := by linarith
  refine ⟨one_div_pos.mpr hu, (div_lt_iff₀ hu).mpr (by linarith), ?_⟩
  unfold B15 X15 u15
  field_simp
  nlinarith

theorem satBounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    tight15 (sat15 p h) ∧ A15 p h=((h:ℚ)-1/((p:ℚ)-1))*B15 p h ∧
      ((h:ℚ)-1)*B15 p h≤A15 p h := by
  obtain ⟨h1,h2,h3,h4⟩:=Xbounds15 hp
  have hd : (0:ℚ)<p-1 := by linarith
  have hu : 1/((p:ℚ)-1)≤1 := (div_le_iff₀ hd).mpr (by linarith)
  have hh' : (2:ℚ)≤h := by exact_mod_cast hh
  have hh0 : (0:ℚ)<h := by linarith
  have hb : 0<B15 p h := div_pos (by linarith : 0<X15 p) hh0
  have ht : B15 p h≤1 := (div_le_iff₀ hh0).mpr (by linarith)
  have he : A15 p h=((h:ℚ)-1/((p:ℚ)-1))*B15 p h := by
    unfold A15 B15
    field_simp
  refine ⟨⟨?_,?_,hb,ht⟩,he,?_⟩
  · change 1≤A15 p h
    have := div_le_div_of_nonneg_right ht hd.le
    unfold A15
    linarith
  · change A15 p h≤2
    have := div_pos hb hd
    unfold A15
    linarith
  · rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) hb.le

theorem exactBounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    tight15 (exact15 p h) ∧ ratio15 (exact15 p h) h ∧
      A15 p h<(exact15 p h).f ∧ (exact15 p h).f≤X15 p ∧
      1/(h:ℚ)<(exact15 p h).s ∧ (exact15 p h).s<B15 p h := by
  obtain ⟨h1,_,_,hx⟩:=Xbounds15 hp
  obtain ⟨hu,hu',hs⟩:=ubounds15 hp hh
  obtain ⟨⟨ha,_,hb,hb'⟩,he,hle⟩:=satBounds15 hp hh
  change 1≤A15 p h at ha
  change 0<B15 p h at hb
  change B15 p h≤1 at hb'
  have hd : (0:ℚ)<p-1 := by linarith
  have ht : A15 p h<(exact15 p h).f := lt_add_of_pos_right _ (div_pos (mul_pos hb hu) hd)
  have hx' : (exact15 p h).f≤X15 p := by
    have := div_le_div_of_nonneg_right (mul_le_of_le_one_right hb.le hu'.le) hd.le
    simp only [exact15,A15];linarith
  have hs' : (exact15 p h).s<B15 p h := (mul_lt_of_lt_one_right hb (by linarith : 1-u15 p h < 1))
  have hh' : (2:ℚ)≤h := by exact_mod_cast hh
  have hs1 : 0<(exact15 p h).s := lt_trans (one_div_pos.mpr (by linarith : 0<(h:ℚ))) hs
  have hs2 : ((h:ℚ)-1)*(exact15 p h).s ≤ (exact15 p h).f :=
    (mul_le_mul_of_nonneg_left hs'.le (by linarith)).trans (hle.trans ht.le)
  refine ⟨⟨ha.trans ht.le,hx'.trans hx,hs1,hs'.le.trans hb'⟩,⟨?_,hs2⟩,ht,hx',hs,hs'⟩
  rcases le_or_gt 3 h with h3|h3
  · have : (3:ℚ)≤h := by exact_mod_cast h3
    exact (mul_le_mul_of_nonneg_right (by linarith) hs1.le).trans hs2
  rcases le_or_gt 3 p with hp3|hp3
  · have : (3:ℚ)≤p := by exact_mod_cast hp3
    have hu2 : 1/((p:ℚ)-1)≤1/2 := (div_le_iff₀ hd).mpr (by linarith)
    apply le_trans _ ht.le
    rw [he]
    exact mul_le_mul (by linarith) hs'.le hs1.le (by linarith)
  · rw [show h=2 by omega,show p=2 by omega]
    norm_num [exact15,A15,B15,X15,u15]


/-! ### Num -/

theorem satNum15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    0<(sat15 p h).d ∧ ∃ a b : ℕ, (sat15 p h).f*(sat15 p h).d=(p:ℚ)*a ∧
      (sat15 p h).s*(sat15 p h).d=(p:ℚ)*b := by
  have hp' : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
  have hh' : (0:ℚ)<h := by exact_mod_cast (by omega : 0<h)
  have hq : 1≤p-1 := by omega
  have hd : 1≤h*(p-1) := Nat.mul_pos (by omega) hq
  have hc : 0<(p:ℚ)-1 := by linarith
  refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos hq),h*(p-1)-1,p-1,?_,?_⟩
  all_goals
    simp only [sat15,A15,B15,X15,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    field_simp

theorem satInt15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    num15 (sat15 p h) := by
  obtain ⟨hd,a,b,ha,hb⟩:=satNum15 hp hh
  exact ⟨hd,p*a,p*b,by rw [ha,Nat.cast_mul],by rw [hb,Nat.cast_mul]⟩

theorem farInt15 {h : ℕ} (hh : 2≤h) : num15 (far15 h) := by
  have h0 : 0<h := by omega
  refine ⟨h0,h,1,by simp [far15],?_⟩
  simp only [far15,Nat.cast_one]
  field_simp

theorem expr15 {p e : ℕ} (hp : p.Prime) :
    (exact15 p (e+1)).f*(exact15 p (e+1)).d=(F (p^e):ℚ) ∧
    (exact15 p (e+1)).s*(exact15 p (e+1)).d=(S (p^e):ℚ) := by
  have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℚ)<p := by linarith
  have hd : (0:ℚ)<p-1 := by linarith
  have hs : ((p:ℚ)-1)*(S (p^e):ℚ)=(p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
  have hc : ((p:ℚ)-1)*((F (p^e):ℚ)-(P (p^e):ℚ))=(P (p^e):ℚ)-(S (p^e):ℚ) := by
    exact_mod_cast (show ((p:ℤ)-1)*(F (p^e)-P (p^e))=P (p^e)-S (p^e) from H_coeff hp e)
  have hP : (P (p^e):ℚ)=(p:ℚ)^e*(e+1:ℚ) := by rw [P_pp hp];push_cast;rfl
  rw [hP] at hc
  have h1 : (exact15 p (e+1)).s*(exact15 p (e+1)).d=(S (p^e):ℚ) := by
    apply mul_left_cancel₀ hd.ne'
    rw [hs]
    simp only [exact15,B15,X15,u15,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  refine ⟨?_,h1⟩
  apply mul_left_cancel₀ hd.ne'
  have h2 : ((p:ℚ)-1)*(exact15 p (e+1)).f+(exact15 p (e+1)).s=p := by
    simp only [exact15,A15,B15,X15]
    field_simp;ring
  have h3:=congrArg (fun t : ℚ => t*(exact15 p (e+1)).d) h2
  rw [add_mul,h1,show ((exact15 p (e+1)).d:ℚ)=(e+1:ℚ)*p^e by simp [exact15]] at h3
  rw [show ((exact15 p (e+1)).d:ℚ)=(e+1:ℚ)*p^e by simp [exact15]]
  linarith only [hc,h3]

theorem exactInt15 {p h : ℕ} (hp : p.Prime) (hh : 2≤h) : num15 (exact15 p h) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  obtain ⟨hf,hs⟩:=expr15 (e:=e) hp
  have hpp := Nat.pow_pos (n:=e) hp.pos
  refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos hp.pos),(F (p^e)).toNat,(S (p^e)).toNat,?_,?_⟩
  · rw [hf];exact_mod_cast (Int.toNat_of_nonneg (f5_pos hpp).le).symm
  · rw [hs];exact_mod_cast (Int.toNat_of_nonneg (s5_pos hpp).le).symm


/-! ### Local -/

def sep15 (B T z : ℕ) := z≤B ∨ T<z
def hi15 (B T p h : ℕ) : Prop := p≤B ∧ T<p^h
def full15 (h : ℕ → ℕ) (p : ℕ) := exact15 p (h p)
def app15 (B T : ℕ) (h : ℕ → ℕ) (p : ℕ) : W15 :=
  if B<p then far15 (h p) else if T<p^(h p) then sat15 p (h p) else full15 h p

structure Cut15 (s : Finset ℕ) (h : ℕ → ℕ) (B T : ℕ) : Prop where
  val : Valid15 s h
  b : 2≤B
  t : B^3≤T
  lim : ∀ p ∈ s, h p≤B
  sep : ∀ p ∈ s, sep15 B T p ∧ sep15 B T (p^(h p))

theorem Cut15.tpos {s h B T} (c : Cut15 s h B T) : 0<T :=
  lt_of_lt_of_le (Nat.pow_pos (by have := c.b;omega)) c.t

theorem farTight15 {h : ℕ} (hh : 2≤h) :
    tight15 (far15 h) ∧ ratio15 (far15 h) h := by
  have hc : (2:ℚ)≤h := by exact_mod_cast hh
  have ht : (0:ℚ)<h := by linarith
  simp only [far15,tight15,ratio15]
  refine ⟨⟨le_rfl,by norm_num,one_div_pos.mpr ht,(div_le_iff₀ ht).mpr (by linarith)⟩,?_,?_⟩
  all_goals field_simp;linarith

theorem satTight15 {p h : ℕ} (hp : 2≤p) (hh : 3≤h) :
    tight15 (sat15 p h) ∧ ratio15 (sat15 p h) h := by
  obtain ⟨ht,_,hr⟩:=satBounds15 hp (show 2≤h by omega)
  have hc : (3:ℚ)≤h := by exact_mod_cast hh
  exact ⟨ht,(mul_le_mul_of_nonneg_right (by linarith : (3:ℚ)/2≤h-1) ht.2.2.1.le).trans hr,hr⟩

theorem Cut15.hi {s h B T p} (c : Cut15 s h B T) (hL : hi15 B T p (h p)) :
    3<h p := by
  by_contra! ht
  have hB := c.b
  exact hL.2.not_ge ((Nat.pow_le_pow_left hL.1 _).trans
    ((Nat.pow_le_pow_right (by omega) ht).trans c.t))

theorem Cut15.app {s h B T p} (_c : Cut15 s h B T) (hL : hi15 B T p (h p)) :
    app15 B T h p=sat15 p (h p) := by
  rw [app15,if_neg hL.1.not_gt,if_pos hL.2]

theorem Cut15.basic {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    tight15 (app15 B T h p) ∧ ratio15 (app15 B T h p) (h p) ∧
      num15 (app15 B T h p) ∧ (app15 B T h p).d ≤ B^3 := by
  obtain ⟨hq,hh⟩:=c.val p hp
  have hp2 := hq.two_le
  have hb := c.b
  have h1 := c.lim p hp
  have hb1 : B≤B^3 := by simpa using Nat.pow_le_pow_right (n:=B) (by omega) (by decide : 1≤3)
  by_cases ht : B<p
  · rw [app15,if_pos ht]
    exact ⟨(farTight15 hh).1,(farTight15 hh).2,farInt15 hh,h1.trans hb1⟩
  by_cases hl : T<p^(h p)
  · have hL := And.intro (le_of_not_gt ht) hl
    rw [c.app hL]
    have ht' := satTight15 hp2 (c.hi hL).le
    refine ⟨ht'.1,ht'.2,satInt15 hp2 hh,?_⟩
    change h p*(p-1)^2≤B^3
    rw [show B^3=B*B^2 by ring]
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by omega) _)
  · have hsmall := (c.sep p hp).2.resolve_right hl
    rw [app15,if_neg ht,if_neg hl,full15]
    obtain ⟨hu,hv,_⟩:=exactBounds15 hp2 hh
    refine ⟨hu,hv,exactInt15 hq hh,?_⟩
    have hsm : p^(h p-1)≤B := (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _)).trans hsmall
    change h p*p^(h p-1)≤B^3
    exact (Nat.mul_le_mul h1 hsm).trans (by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide))

theorem Cut15.near {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    |(full15 h p).f-(app15 B T h p).f|≤1/(T:ℚ) ∧
    |(full15 h p).s-(app15 B T h p).s|≤1/(T:ℚ) := by
  obtain ⟨hq,hh⟩:=c.val p hp
  have hp2 := hq.two_le
  obtain ⟨ht,_,hA,hX,hs,hb⟩:=exactBounds15 hp2 hh
  obtain ⟨h1,he,_,_⟩:=Xbounds15 hp2
  have hd : (0:ℚ)<p-1 := by linarith
  have ht0 : (0:ℚ)<T := by exact_mod_cast c.tpos
  have hh' : (2:ℚ)≤h p := by exact_mod_cast hh
  have hh0 : (0:ℚ)<h p := by linarith
  have hh1 : 1≤(h p:ℚ) := by linarith
  by_cases hz : B<p
  · have hfar := (c.sep p hp).1.resolve_left hz.not_ge
    have hfar' : (T:ℚ)+1≤p := by exact_mod_cast hfar
    have hv := one_div_le_one_div_of_le ht0 (show (T:ℚ)≤p-1 by linarith)
    simp only [app15,if_pos hz,far15,full15,abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr hs.le)]
    refine ⟨by linarith,?_⟩
    have haux : B15 p (h p)-1/(h p:ℚ)≤1/((p:ℚ)-1) := by
      unfold B15
      rw [← sub_div]
      exact (div_le_self (by linarith) hh1).trans (by linarith)
    linarith
  by_cases hl : T<p^(h p)
  · obtain ⟨hu,_⟩:=ubounds15 hp2 hh
    have hv : u15 p (h p) ≤ 1/(T:ℚ) :=
      one_div_le_one_div_of_le ht0 (by exact_mod_cast hl.le)
    have hpos : 0<B15 p (h p) := (satBounds15 hp2 hh).1.2.2.1
    have hle : B15 p (h p)≤1 := (satBounds15 hp2 hh).1.2.2.2
    have hm := mul_pos hpos hu
    have hw := (mul_le_of_le_one_left hu.le hle).trans hv
    rw [c.app ⟨le_of_not_gt hz,hl⟩]
    simp only [full15,sat15]
    rw [abs_of_nonneg (sub_nonneg.mpr hA.le),
      abs_of_nonpos (sub_nonpos.mpr hb.le)]
    simp only [exact15,add_sub_cancel_left]
    exact ⟨(div_le_self hm.le h1).trans hw, by linarith⟩
  · simp only [app15,if_neg hz,if_neg hl,sub_self,abs_zero]
    exact ⟨(one_div_pos.mpr ht0).le,(one_div_pos.mpr ht0).le⟩


/-! ### Gap -/

def ff15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).f
def ss15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).s
def dd15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).d
def join15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) := C.f * ff15 s w + C.s * ss15 s w
def one15 : W15 := ⟨1,1,1⟩
def admiss15 (B : ℕ) (C : W15) :=
  0≤C.f ∧ C.f≤2 ∧ 0≤C.s ∧ C.s≤2 ∧ num15 C ∧ C.d≤B^4

theorem oneAdmiss15 {B : ℕ} (h : 2≤B) : admiss15 B one15 := by
  have ht : 1≤B^4 := Nat.pow_pos (by omega)
  norm_num [admiss15,one15,num15,ht]
  exact ⟨1, by norm_num⟩

theorem prodInt15 {s : Finset ℕ} {w : ℕ → W15} (h : ∀ p ∈ s, num15 (w p)) :
    0<dd15 s w ∧ ∃ a b : ℕ, ff15 s w * dd15 s w=a ∧ ss15 s w * dd15 s w=b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [dd15],1,1,by simp [ff15,dd15],by simp [ss15,dd15]⟩
  | @insert p s hp ih =>
    obtain ⟨hd,a,b,ha,hb⟩:=h p (Finset.mem_insert_self _ _)
    obtain ⟨hd',u,v,hu,hv⟩:=ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [ff15,ss15,dd15,Finset.prod_insert hp] at *
    refine ⟨Nat.mul_pos hd hd',a*u,b*v,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,ha,hu]
    · rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,hb,hv]

theorem joinInt15 {s : Finset ℕ} {w : ℕ → W15} {C : W15}
    (hc : num15 C) (h : ∀ p ∈ s, num15 (w p)) :
    ∃ k : ℕ, join15 C s w * ((C.d * dd15 s w:ℕ):ℚ) = k := by
  obtain ⟨_,a,b,ha,hb⟩:=hc
  obtain ⟨_,u,v,hu,hv⟩:=prodInt15 h
  refine ⟨a*u+b*v,?_⟩
  rw [join15,Nat.cast_mul,add_mul,mul_mul_mul_comm C.f,mul_mul_mul_comm C.s,ha,hb,hu,hv]
  push_cast
  rfl

theorem closeProd15 {s : Finset ℕ} {f g : ℕ → ℚ} {T : ℕ} (ht : 0<T)
    (h : ∀ p ∈ s, 0≤f p ∧ f p≤2 ∧ 0≤g p ∧ g p≤2 ∧ |f p-g p|≤1/(T:ℚ)) :
    |(∏ p ∈ s, f p)-(∏ p ∈ s, g p)| ≤ 8^(s.card+1)/(T:ℚ) := by
  have ht0 : (0:ℚ)<T := by exact_mod_cast ht
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,sub_self,abs_zero]
    positivity
  | @insert p s hp ih =>
    obtain ⟨hf,hf',_,_,he⟩:=h p (Finset.mem_insert_self _ _)
    have hh := fun i (hi : i∈s) => h i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, g i)≤(8:ℚ)^s.card := by
      apply (Finset.prod_le_prod (g:=fun _ => 8) (fun i hi => (hh i hi).2.2.1)
        (fun i hi => le_trans (hh i hi).2.2.2.1 (by norm_num))).trans
      rw [Finset.prod_const]
    have hg := Finset.prod_nonneg (s:=s) (f:=g) (fun i hi => (hh i hi).2.2.1)
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Finset.card_insert_of_notMem hp]
    refine (abs_sub_le _ (f p*(∏ i ∈ s, g i)) _).trans ?_
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_of_nonneg hf,abs_of_nonneg hg]
    apply (add_le_add (mul_le_mul hf' (ih hh) (abs_nonneg _) (by norm_num))
      (mul_le_mul he hprod hg (by positivity))).trans
    field_simp
    rw [pow_succ,pow_succ,pow_succ]
    linarith [show (0:ℚ)≤8^s.card by positivity]

theorem Cut15.close {s h B T C} (c : Cut15 s h B T) (hc : admiss15 B C)
    (hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ)) :
    |2-join15 C s (app15 B T h)|≤8^(s.card+2)/(T:ℚ) := by
  have hf (p) (hp : p∈s) : tight15 (full15 h p) :=
    (exactBounds15 (c.val p hp).1.two_le (c.val p hp).2).1
  have hg (p) (hp : p∈s) := (c.basic hp).1
  have hF : |ff15 s (full15 h)-ff15 s (app15 B T h)|≤8^(s.card+1)/(T:ℚ) :=
    closeProd15 c.tpos (fun p hp => ⟨zero_le_one.trans (hf p hp).1,(hf p hp).2.1,
      zero_le_one.trans (hg p hp).1,(hg p hp).2.1,(c.near hp).1⟩)
  have hS : |ss15 s (full15 h)-ss15 s (app15 B T h)|≤8^(s.card+1)/(T:ℚ) :=
    closeProd15 c.tpos (fun p hp => ⟨(hf p hp).2.2.1.le,(hf p hp).2.2.2.trans (by norm_num),
      (hg p hp).2.2.1.le,(hg p hp).2.2.2.trans (by norm_num),(c.near hp).2⟩)
  apply (abs_sub_le _ (join15 C s (full15 h)) _).trans
  rw [join15,join15,add_sub_add_comm,←mul_sub,←mul_sub]
  apply (add_le_add hm (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hc.1,abs_of_nonneg hc.2.2.1]
  apply (add_le_add le_rfl (add_le_add (mul_le_mul hc.2.1 hF (abs_nonneg _) (by norm_num))
    (mul_le_mul hc.2.2.2.1 hS (abs_nonneg _) (by norm_num)))).trans
  rw [pow_succ (8:ℚ) (s.card+1)]
  have ht := c.tpos
  field_simp
  linarith [show (0:ℚ)≤8^(s.card+1) by positivity]

theorem lattice15 {a : ℚ} {d k : ℕ} (hd : 0<d) (hk : a*d=k)
    (hh : |2-a| * (d:ℚ)<1) : a=2 := by
  rw [←abs_of_nonneg (by positivity : (0:ℚ)≤d),←abs_mul,
    sub_mul,hk,abs_lt] at hh
  have h₁ : 2*d<k+1 := by exact_mod_cast (show (2:ℚ)*d < k+1 by linarith)
  have h₂ : k<2*d+1 := by exact_mod_cast (show (k:ℚ) < 2*d+1 by linarith)
  apply mul_right_cancel₀ (by positivity : (d:ℚ)≠0)
  rw [hk]
  exact_mod_cast (by omega : k=2*d)

def step15 (r : ℕ) := 20*(r+2)

theorem Cut15.freeze {s h B T C R} (c : Cut15 s h B T) (hc : admiss15 B C)
    (hR : step15 s.card≤R) (hT : T=B^R)
    (hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ)) :
    join15 C s (app15 B T h)=2 := by
  let w:=app15 B T h
  have hw : ∀ p ∈ s, num15 (w p) := fun _ hp => (c.basic hp).2.2.1
  obtain ⟨k,hk⟩:=joinInt15 hc.2.2.2.2.1 hw
  have hd := Nat.mul_pos hc.2.2.2.2.1.1 (prodInt15 hw).1
  refine lattice15 hd hk ?_
  have hbound : C.d * dd15 s w ≤ B^(4+3*s.card) := by
    rw [pow_add,pow_mul]
    apply Nat.mul_le_mul hc.2.2.2.2.2
    apply (Finset.prod_le_prod (g:=fun _ => B^3) (fun _ _ => Nat.zero_le _)
      (fun i hi => (c.basic hi).2.2.2)).trans
    rw [Finset.prod_const]
  have hb := c.b
  have htop : 8^(s.card+2)*(C.d*dd15 s w)<T := by
    rw [hT]
    have hr : 3*(s.card+2)+(4+3*s.card)<R := by unfold step15 at hR;omega
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by omega : 1<B) hr)
    rw [pow_add B (3*(s.card+2)),pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by simpa using Nat.pow_le_pow_left hb 3) _) hbound
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (c.close hc hm) (by positivity))
  rw [div_mul_eq_mul_div]
  have hT' : (0:ℚ)<T := by exact_mod_cast c.tpos
  rw [div_lt_iff₀ hT',one_mul]
  exact_mod_cast htop


/-! ### Forced -/

def locks15 (s : Finset ℕ) (h : ℕ → ℕ) (B T : ℕ) :=
  s.filter (fun p => p≤B ∧ T<p^(h p))

theorem memLocks15 {s h B T p} :
    p ∈ locks15 s h B T ↔ p∈s ∧ hi15 B T p (h p) := Finset.mem_filter

theorem forceDen15 {C : W15} {s : Finset ℕ} {w : ℕ → W15} {p : ℕ}
    (hc : num15 C) (hw : ∀ i ∈ s, num15 (w i)) (hp : p∈s)
    (hnum : ∃ a b : ℕ, (w p).f*(w p).d=(p:ℚ)*a ∧ (w p).s*(w p).d=(p:ℚ)*b)
    (he : join15 C s w = 2) :
    p ∣ 2 * (C.d * dd15 s w) := by
  obtain ⟨_,u,v,hu,hv⟩:=hc
  obtain ⟨_,f,g,hf,hg⟩:=prodInt15 (s:=s.erase p) (w:=w)
    (fun i hi => hw i (Finset.mem_of_mem_erase hi))
  obtain ⟨a,b,ha,hb⟩:=hnum
  have hd : dd15 s w = (w p).d * dd15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).d) hp).symm
  have hF : ff15 s w = (w p).f * ff15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).f) hp).symm
  have hS : ss15 s w = (w p).s * ss15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).s) hp).symm
  have ht : (2:ℚ)*((C.d:ℚ)*dd15 s w) = (p:ℚ)*(u*(a:ℚ)*f+v*(b:ℚ)*g) := by
    rw [← he,join15,hF,hS,hd,Nat.cast_mul]
    calc
      _ = (C.f*C.d)*((w p).f*(w p).d)*(ff15 (s.erase p) w*dd15 (s.erase p) w)+
          (C.s*C.d)*((w p).s*(w p).d)*(ss15 (s.erase p) w*dd15 (s.erase p) w) := by ring
      _ = _ := by rw [hu,ha,hf,hv,hb,hg];ring
  exact ⟨u*a*f+v*b*g,by exact_mod_cast ht⟩

/-- In any exact resonance, the largest base whose exponential
correction was removed has to occur in a denominator elsewhere. -/
theorem Cut15.force {s h B T C p} (c : Cut15 s h B T) (hc : num15 C)
    (hp : p∈locks15 s h B T) (hm : ∀ q ∈ locks15 s h B T, q≤p)
    (he : join15 C s (app15 B T h)=2) :
    p ∣ 2 ∨ p ∣ C.d ∨ ∃ q ∈ s, p ∣ h q := by
  let w:=app15 B T h
  obtain ⟨hps,hL⟩:=memLocks15.mp hp
  obtain ⟨hpr,hh⟩:=c.val _ hps
  have hnum : ∃ a b : ℕ, (w p).f*(w p).d=(p:ℚ)*a ∧ (w p).s*(w p).d=(p:ℚ)*b := by
    unfold w
    rw [c.app hL]
    exact (satNum15 hpr.two_le hh).2
  have hd := forceDen15 hc (w:=w) (fun _ hi => (c.basic hi).2.2.1) hps hnum he
  rw [hpr.dvd_mul,hpr.dvd_mul,dd15,(Nat.prime_iff.mp hpr).dvd_finsetProd_iff] at hd
  rcases hd with h2|hc'|⟨q,hq,hd⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl hc')
  refine Or.inr (Or.inr ⟨q,hq,?_⟩)
  have hqr := (c.val q hq).1
  unfold w app15 at hd
  split_ifs at hd with hfar hlo
  · exact hd
  · change p ∣ h q*(q-1)^2 at hd
    have hqle := hm q (memLocks15.mpr ⟨hq,le_of_not_gt hfar,hlo⟩)
    have hq' := hqr.two_le
    exact (hpr.dvd_mul.mp hd).resolve_right (fun hh' =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0<q-1) (by omega : q-1<p) (hpr.dvd_of_dvd_pow hh'))
  · change p ∣ h q*q^(h q-1) at hd
    refine (hpr.dvd_mul.mp hd).resolve_right (fun hh' => ?_)
    have hhq := (Nat.dvd_prime hqr).mp (hpr.dvd_of_dvd_pow hh')
    have heq := hhq.resolve_left hpr.ne_one
    subst q
    exact hlo hL.2


/-! ### Tangent -/

/-- A product dominates its tangent if all coordinates move in the
same direction. The downward case only requires nonnegative endpoints. -/
theorem tangent15 {s : Finset ℕ} {x y : ℕ → ℚ}
    (hx : ∀ i ∈ s, 0≤x i) (hy : ∀ i ∈ s, 0≤y i)
    (hs : (∀ i ∈ s, x i ≤ y i) ∨ (∀ i ∈ s, y i ≤ x i)) :
    (∏ j ∈ s, y j) + (∑ i ∈ s, (x i-y i)*(∏ j ∈ s.erase i, y j)) ≤ ∏ j ∈ s, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hx' := fun i (hi : i∈s) => hx i (Finset.mem_insert_of_mem hi)
    have hy' := fun i (hi : i∈s) => hy i (Finset.mem_insert_of_mem hi)
    have hp' := Finset.mem_insert_self p s
    have hs' : (∀ i ∈ s, x i ≤ y i) ∨ (∀ i ∈ s, y i ≤ x i) :=
      hs.imp (fun h i hi => h i (Finset.mem_insert_of_mem hi))
        (fun h i hi => h i (Finset.mem_insert_of_mem hi))
    have h1 := mul_le_mul_of_nonneg_left (ih hx' hy' hs') (hy p hp')
    have h2 : (x p-y p)*(∏ j ∈ s, y j) ≤ (x p-y p)*(∏ j ∈ s, x j) := by
      rcases hs with h|h
      · exact mul_le_mul_of_nonpos_left (Finset.prod_le_prod hx' (fun i hi => h i
          (Finset.mem_insert_of_mem hi))) (sub_nonpos.mpr (h p hp'))
      · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod hy' (fun i hi => h i
          (Finset.mem_insert_of_mem hi))) (sub_nonneg.mpr (h p hp'))
    have he : (∑ i ∈ s, (x i-y i)*(∏ j ∈ (insert p s).erase i, y j)) =
        y p*(∑ i ∈ s, (x i-y i)*(∏ j ∈ s.erase i, y j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hn : i≠p := by rintro rfl;exact hp hi
      rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert (fun h => hp (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Finset.sum_insert hp,
      Finset.erase_insert hp,he]
    linarith only [h1,h2]

/-- Keep far primes at their lower endpoints, restore only high
powers on the near bases. -/
def mid15 (B : ℕ) (h : ℕ → ℕ) (p : ℕ) :=
  if B<p then far15 (h p) else full15 h p

def rise15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) (p : ℕ) : ℚ :=
  ((C.f * ff15 (s.erase p) w) / ((p:ℚ)-1)) * (w p).s

def gain15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) (h : ℕ → ℕ) (p : ℕ) : ℚ :=
  u15 p (h p) * (rise15 C s w p - C.s * ss15 s w)

theorem Cut15.mid {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    tight15 (mid15 B h p) ∧ (mid15 B h p).f≤(full15 h p).f ∧
    (mid15 B h p).s≤(full15 h p).s ∧ (B<p → (mid15 B h p).s<(full15 h p).s) ∧
    (app15 B T h p).f≤(mid15 B h p).f ∧ (mid15 B h p).s≤(app15 B T h p).s := by
  obtain ⟨hq,hh⟩:=c.val p hp
  obtain ⟨ht,_,hA,_,hs,hb⟩:=exactBounds15 hq.two_le hh
  unfold mid15 app15
  split_ifs
  · exact ⟨(farTight15 hh).1,ht.1,hs.le,fun _ => hs,le_rfl,le_rfl⟩
  · exact ⟨ht,le_rfl,le_rfl,by omega,hA.le,hb.le⟩
  · exact ⟨ht,le_rfl,le_rfl,by omega,le_rfl,le_rfl⟩

theorem Cut15.midLe {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0≤C.f) (hd : 0<C.s) :
    join15 C s (mid15 B h)≤join15 C s (full15 h) ∧
    ((∃ p ∈ s, B<p) → join15 C s (mid15 B h)<join15 C s (full15 h)) := by
  have hf : ff15 s (mid15 B h)≤ff15 s (full15 h) :=
    Finset.prod_le_prod (fun _ hp => zero_le_one.trans (c.mid hp).1.1) (fun _ hp => (c.mid hp).2.1)
  have hs (i) (hi : i∈s) := (c.mid hi).1.2.2.1
  have hs' (i) (hi : i∈s) := (c.mid hi).2.2.1
  have hm := mul_le_mul_of_nonneg_left hf hc
  refine ⟨add_le_add hm (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun i hi => (hs i hi).le) hs') hd.le),?_⟩
  rintro ⟨i,hi,hb⟩
  exact add_lt_add_of_le_of_lt hm (mul_lt_mul_of_pos_left
    (Finset.prod_lt_prod hs hs' ⟨i,hi,(c.mid hi).2.2.2.1 hb⟩) hd)

theorem Cut15.gain {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0≤C.f) (hd : 0<C.s) :
    join15 C s (app15 B T h) +
      (∑ i ∈ locks15 s h B T, gain15 C s (app15 B T h) h i) ≤ join15 C s (mid15 B h) := by
  let w:=app15 B T h
  let v:=mid15 B h
  have hF := tangent15 (s:=s) (x:=fun i => (v i).f) (y:=fun i => (w i).f)
    (fun i hi => zero_le_one.trans (c.mid hi).1.1) (fun i hi => zero_le_one.trans (c.basic hi).1.1)
    (Or.inr (fun i hi => (c.mid hi).2.2.2.2.1))
  have hS := tangent15 (s:=s) (x:=fun i => (v i).s) (y:=fun i => (w i).s)
    (fun i hi => (c.mid hi).1.2.2.1.le) (fun i hi => (c.basic hi).1.2.2.1.le)
    (Or.inl (fun i hi => (c.mid hi).2.2.2.2.2))
  have ht := add_le_add (mul_le_mul_of_nonneg_left hF hc) (mul_le_mul_of_nonneg_left hS hd.le)
  rw [mul_add,mul_add,add_add_add_comm,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib] at ht
  refine le_trans (add_le_add le_rfl ?_) ht
  rw [locks15,Finset.sum_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hL : i≤B ∧ T < i^h i
  · rw [if_pos hL,gain15,rise15,ss15,← Finset.mul_prod_erase _ (fun j => (app15 B T h j).s) hi]
    change u15 i (h i) * ((C.f * ff15 (s.erase i) w / (i-1:ℚ)) * (w i).s -
      C.s * ((w i).s * ss15 (s.erase i) w)) =
      C.f * (((v i).f-(w i).f)*ff15 (s.erase i) w) + C.s * (((v i).s-(w i).s)*ss15 (s.erase i) w)
    have hvi : v i=exact15 i (h i) := if_neg hL.1.not_gt
    have hwi : w i=sat15 i (h i) := c.app hL
    rw [hvi,hwi]
    simp only [exact15,sat15]
    ring
  · have he : v i=w i := by
      unfold v w mid15 app15
      split_ifs <;> first | rfl | omega
    rw [if_neg hL,he]
    simp


/-! ### Powers -/

theorem bern15 (q n : ℕ) (hn : n≤q+1) :
    (q+1-n)*(q+1)^n ≤ (q+1)*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ q,←mul_assoc,←mul_assoc]
    have hh : (q+1-(n+1))*(q+1) ≤ (q+1-n)*q := by
      have h : q+1-n = (q+1-(n+1))+1 := by omega
      rw [h]
      nlinarith [show q+1-(n+1)≤q by omega]
    calc
      _ = ((q+1-(n+1))*(q+1))*(q+1)^n := by ring
      _ ≤ ((q+1-n)*q)*(q+1)^n := Nat.mul_le_mul_right _ hh
      _ = (q+1-n)*(q+1)^n*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem doubling15 (q n : ℕ) (hn : 2*n≤q+1) :
    (q+1)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  have h := bern15 q n (by omega)
  nlinarith [Nat.mul_le_mul_right ((q+1)^n) (by omega : q+1≤2*(q+1-n))]

theorem exchange_step15 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    (q+1)^p ≤ q^p*p := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hq
    rw [hv]
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  · have ha := doubling15 q (p/2) (by omega)
    have hb := doubling15 q (p-p/2) (by omega)
    calc
      _ = (q+1)^(p/2)*(q+1)^(p-p/2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ (2*q^(p/2))*(2*q^(p-p/2)) := Nat.mul_le_mul ha hb
      _ = (q^(p/2)*q^(p-p/2))*4 := by ring
      _ = q^p*4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem exchange15 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    q^p ≤ p^q := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (exchange_step15 hp hq).trans (Nat.mul_le_mul_right _ ih)

def expCap15 (d : ℕ) := 2^(2*d+2)

theorem expCap_bound15 {d n : ℕ} (h : 2^n≤n^d) : n < expCap15 d := by
  have hd : d+1≤2^d := Nat.lt_two_pow_self
  have hbig : 2*d*d+2*d<expCap15 d := by
    unfold expCap15
    rw [pow_add,mul_comm 2 d,pow_mul]
    nlinarith [Nat.mul_le_mul hd hd]
  have aux (m : ℕ) (hm : expCap15 d ≤ m) : m^d < 2^m := by
    induction m,hm using Nat.le_induction with
    | base =>
      change (2^(2*d+2))^d < 2^expCap15 d
      rw [←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
    | succ m hm ih =>
      have hstep := doubling15 m d (by nlinarith)
      rw [pow_succ 2]
      exact hstep.trans_lt (by omega)
  exact lt_of_not_ge (fun hh => (aux n hh).not_ge h)


/-! ### Ratio -/

theorem ff_pos15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    0<ff15 s w := Finset.prod_pos (fun i hi => zero_lt_one.trans_le (ht i hi).1)

theorem ss_pos15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    0<ss15 s w := Finset.prod_pos (fun i hi => (ht i hi).2.2.1)

theorem ff_ge_ss15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    ss15 s w≤ff15 s w := Finset.prod_le_prod
      (fun i hi => (ht i hi).2.2.1.le) (fun i hi => (ht i hi).2.2.2.trans (ht i hi).1)

theorem ff_erase15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} (hp : p∈s) :
    ff15 s w=(w p).f*ff15 (s.erase p) w := (Finset.mul_prod_erase _ (fun i => (w i).f) hp).symm

theorem ss_erase15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} (hp : p∈s) :
    ss15 s w=(w p).s*ss15 (s.erase p) w := (Finset.mul_prod_erase _ (fun i => (w i).s) hp).symm

theorem ratio_insert15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ}
    (hp : p∈s) {r t : ℚ} (hs : 0<(w p).s) (hr : r*(w p).s≤(w p).f) (hr' : 0≤r)
    (hf : 0<ff15 (s.erase p) w) (ht : t*ss15 (s.erase p) w≤ff15 (s.erase p) w) :
    t*r*ss15 s w ≤ ff15 s w := by
  rw [ss_erase15 hp,ff_erase15 hp,show t*r*((w p).s*ss15 (s.erase p) w) =
    (r*(w p).s)*(t*ss15 (s.erase p) w) by ring]
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg hr' hs.le)).trans (mul_le_mul_of_nonneg_right hr hf.le)

theorem ratio_piece15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} {r : ℚ}
    (ht : ∀ i ∈ s, tight15 (w i)) (hp : p∈s) (hr : r*(w p).s≤(w p).f) (hr' : 0≤r) :
    r*ss15 s w ≤ ff15 s w := by
  have h := fun i (hi : i∈s.erase p) => ht i (Finset.mem_of_mem_erase hi)
  simpa only [one_mul] using ratio_insert15 hp (ht p hp).2.2.1 hr hr'
    (ff_pos15 h) (t:=1) (by rw [one_mul];exact ff_ge_ss15 h)

theorem Cut15.double_ratio {s h B T i q} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈s) (hq : q∈s) (hne : q≠i) :
    3/2*((h q:ℚ)-1)*ss15 (s.erase i) (app15 B T h) ≤ ff15 (s.erase i) (app15 B T h) := by
  have hq' : q∈s.erase i := Finset.mem_erase.mpr ⟨hne,hq⟩
  let t:=(s.erase i).erase q
  have hcard : 0<t.card := by
    rw [show t=(s.erase i).erase q by rfl,Finset.card_erase_of_mem hq',Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj⟩:=Finset.card_pos.mp hcard
  have hm := fun a (ha:a∈t) => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  have ht := fun a (ha:a∈t) => (c.basic (hm a ha)).1
  have h2 : (2:ℚ)≤h q := by exact_mod_cast (c.val q hq).2
  exact ratio_insert15 hq' (c.basic hq).1.2.2.1 (c.basic hq).2.1.2 (by linarith)
    (ff_pos15 ht) (ratio_piece15 ht hj (c.basic (hm j hj)).2.1.1 (by norm_num))

theorem Cut15.large_gain {s h B T i q} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈s) (hq : q∈s) (hne : q≠i) (hl : 5*i+1≤6*h q) :
    5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i := by
  let w := app15 B T h
  have ht : (0:ℚ) < (i:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (c.val i hi).1.one_lt)
  have hs : 0<ss15 (s.erase i) w := ss_pos15
    (fun a ha => (c.basic (Finset.mem_of_mem_erase ha)).1)
  have hm : (5:ℚ)*i+1≤6*h q := by exact_mod_cast hl
  have he : 5/4*ss15 (s.erase i) w ≤ ff15 (s.erase i) w/(i-1:ℚ) := by
    rw [le_div_iff₀ ht]
    apply le_trans _ (c.double_ratio hr hi hq hne)
    change 5/4*ss15 (s.erase i) w*(i-1:ℚ) ≤ 3/2*((h q:ℚ)-1)*ss15 (s.erase i) w
    nlinarith
  rw [ss_erase15 hi,rise15,show one15.f=1 from rfl,one_mul,mul_left_comm]
  rw [mul_comm (ff15 _ _ / _)]
  exact mul_le_mul_of_nonneg_left he (c.basic hi).1.2.2.1.le


/-! ### Bad -/

theorem Cut15.tiny {s h B T i} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈locks15 s h B T)
    (hm : 2≤(locks15 s h B T).card) (he : join15 one15 s (app15 B T h)=2)
    (hb : rise15 one15 s (app15 B T h) i < 5/4 * ss15 s (app15 B T h)) :
    ∃ q ∈ locks15 s h B T, (q^(h q))^9 ≤ (i^(h i))^8 := by
  let L:=locks15 s h B T
  have his := (memLocks15.mp hi).1
  have him : 2 ≤ i := (c.val i his).1.two_le
  have he' : (L.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hi]
    change 0<L.card-1
    change 2≤L.card at hm
    omega
  obtain ⟨q,hq'⟩:=he'
  obtain ⟨hne,hq⟩:=Finset.mem_erase.mp hq'
  obtain ⟨hqs,hql⟩:=memLocks15.mp hq
  have h3 := c.hi hql
  have hsmall (j) (hj : j∈s) (hji : j≠i) : 6*h j < 5*i+1 :=
    lt_of_not_ge (fun hge => hb.not_ge (c.large_gain hr his hj hji hge))
  have hqsm := hsmall q hqs hne
  have hi3 : 3 ≤ i := by omega
  obtain ⟨p,hp,hmax⟩:=Finset.exists_max_image L id ⟨i,hi⟩
  have hpi : i≤p := hmax i hi
  have hpr := (c.val p (memLocks15.mp hp).1).1
  have hforced := c.force (oneAdmiss15 c.b).2.2.2.2.1 hp hmax he
  have hhigh : p≤h i := by
    rcases hforced with h2|h1|⟨j,hj,hj'⟩
    · have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · exact (hpr.not_dvd_one h1).elim
    · have hj2 := (c.val j hj).2
      have hj3 := Nat.le_of_dvd (by omega : 0<h j) hj'
      by_cases hji : j=i
      · rwa [hji] at hj3
      · have := hsmall j hj hji
        omega
  have hlow : h q * 9 ≤ i * 8 := by omega
  refine ⟨q,hq,?_⟩
  calc
    _ = q^(h q*9) := (pow_mul ..).symm
    _ ≤ p^(h q*9) := Nat.pow_le_pow_left (hmax q hq) _
    _ ≤ p^(i*8) := Nat.pow_le_pow_right hpr.pos hlow
    _ = (p^i)^8 := pow_mul ..
    _ ≤ (i^p)^8 := Nat.pow_le_pow_left (exchange15 hi3 hpi) _
    _ ≤ (i^(h i))^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hhigh) _

theorem smallRatio15 {W Z k : ℕ} (hW : k^8 < W) (hZ : W^9 ≤ Z^8) :
    k*W < Z := by
  by_contra! h
  have h0 : 0<W := by omega
  have hh := hZ.trans (Nat.pow_le_pow_left h 8)
  rw [mul_pow,show W^9=W*W^8 by ring] at hh
  exact hW.not_ge (Nat.le_of_mul_le_mul_right hh (Nat.pow_pos h0))

theorem bigScale15 {B R r : ℕ} (hB : 2≤B) (hR : step15 r≤R) :
    (8*r)^8 ≤ B^R := by
  have hr : r≤2^r := Nat.lt_two_pow_self.le
  have h : 8*r≤2^(3+r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 8 hr
  have hgap : (3+r)*8≤R := by unfold step15 at hR;omega
  apply (Nat.pow_le_pow_left h 8).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) hgap)

theorem Cut15.alt {s h B T R i m} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hR : step15 s.card≤R) (hT : T=B^R)
    (hi : i∈locks15 s h B T) (hm : 2≤(locks15 s h B T).card)
    (hm' : m∈locks15 s h B T)
    (hmin : ∀ q ∈ locks15 s h B T, m^(h m)≤q^(h q))
    (he : join15 one15 s (app15 B T h)=2) :
    5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i ∨
    8*(s.card:ℚ)*u15 i (h i)<u15 m (h m) := by
  by_cases hb : 5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i
  · exact Or.inl hb
  obtain ⟨q,hq,hsm⟩:=c.tiny hr hi hm he (lt_of_not_ge hb)
  have hm0 : T < m^(h m) := (memLocks15.mp hm').2.2
  have ht := smallRatio15 ((bigScale15 c.b hR).trans_lt (hT ▸ hm0 : B^R<m^(h m)))
    ((Nat.pow_le_pow_left (hmin q hq) 9).trans hsm)
  have hi0 : 0 < i := (c.val _ (memLocks15.mp hi).1).1.pos
  have hm1 : 0<m := (c.val _ (memLocks15.mp hm').1).1.pos
  right
  unfold u15
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast ht


/-! ### Many -/

theorem totalRise15 {L : Finset ℕ} {m r : ℕ} {u v : ℕ → ℚ} {S : ℚ}
    (hm : m∈L) (hr : 3≤r) (hL : L.card≤r) (hS : 0<S)
    (hu : ∀ i ∈ L, 0<u i) (hv : ∀ i ∈ L, 0≤v i)
    (ha : ∀ i ∈ L, 5/4*S≤v i ∨ 8*(r:ℚ)*u i<u m) :
    0<∑ i ∈ L, u i*(v i-S) := by
  have hr' : (3:ℚ)≤r := by exact_mod_cast hr
  have h0 : (0:ℚ)<8*r := by linarith
  have hum := hu _ hm
  have h1 : 5/4*S≤v m := (ha _ hm).resolve_right (by
    have := mul_le_mul_of_nonneg_right (by linarith : (1:ℚ)≤8*r) hum.le
    linarith)
  have hlarge : 2*(r:ℚ)*(u m*S)≤8*(r:ℚ)*(u m*(v m-S)) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_pos h0 hum).le]
  have hpiece (i) (hi : i∈L.erase m) : -(u m*S) ≤ 8*(r:ℚ)*(u i*(v i-S)) := by
    have hh:=Finset.mem_of_mem_erase hi
    rcases ha i hh with h|h
    · exact (neg_nonpos.mpr (mul_pos hum hS).le).trans (mul_nonneg h0.le
        (mul_nonneg (hu i hh).le (by linarith)))
    · have ha' := mul_nonneg (mul_pos h0 (hu i hh)).le (hv i hh)
      nlinarith only [ha',mul_le_mul_of_nonneg_right h.le hS.le]
  have hsum := Finset.sum_le_sum hpiece
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hc : ((L.erase m).card:ℚ)≤r := by
    exact_mod_cast (le_trans (Finset.card_le_card (Finset.erase_subset m L)) hL)
  have hp := mul_pos (by linarith : (0:ℚ)<r) (mul_pos hum hS)
  rw [← Finset.add_sum_erase L (fun i => u i*(v i-S)) hm]
  apply pos_of_mul_pos_right _ h0.le
  nlinarith only [hsum,hlarge,hp,mul_le_mul_of_nonneg_right hc (mul_pos hum hS).le]

theorem Cut15.multiple {s h B T R} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hR : step15 s.card≤R) (hT : T=B^R)
    (hm : 2≤(locks15 s h B T).card) (he : join15 one15 s (app15 B T h)=2) :
    2<join15 one15 s (full15 h) := by
  let L:=locks15 s h B T
  let w:=app15 B T h
  have hL0 : L.Nonempty := Finset.card_pos.mp (by change 2≤L.card at hm;omega)
  obtain ⟨m,hm',hmin⟩:=Finset.exists_min_image L (fun i => i^(h i)) hL0
  have hL : L.card≤s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hS : 0<ss15 s w := ss_pos15 (fun i hi => (c.basic hi).1)
  have hu (i) (hi : i∈L) : 0<u15 i (h i) := by
    obtain ⟨hq,hh⟩:=c.val _ (memLocks15.mp hi).1
    exact (ubounds15 hq.two_le hh).1
  have hv (i) (hi : i∈L) : 0≤rise15 one15 s w i := by
    have his := (memLocks15.mp hi).1
    have hpos : 0<ff15 (s.erase i) w := ff_pos15
      (fun _ hj => (c.basic (Finset.mem_of_mem_erase hj)).1)
    have hi' : (0:ℚ) < (i:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (c.val _ his).1.one_lt)
    exact (mul_pos (div_pos (mul_pos zero_lt_one hpos) hi') (c.basic his).1.2.2.1).le
  have ha := totalRise15 hm' hr hL hS hu hv
    (fun i hi => c.alt hr hR hT hi hm hm' hmin he)
  have hg := (c.gain (C:=one15) zero_le_one zero_lt_one).trans
    (c.midLe (C:=one15) zero_le_one zero_lt_one).1
  rw [he] at hg
  simp only [gain15,show one15.s=1 from rfl,one_mul] at hg
  exact (lt_add_of_pos_right 2 ha).trans_le hg


/-! ### Single -/

theorem Cut15.singleton_slope {s h B T p} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hl : locks15 s h B T = {p}) (he : join15 one15 s (app15 B T h)=2)
    (hh : join15 one15 s (full15 h)=2) :
    3≤p ∧ p≤h p ∧ (∀ i ∈ s.erase p, h i<p) ∧
      ff15 (s.erase p) (app15 B T h) < ((p:ℚ)-1)*ss15 (s.erase p) (app15 B T h) := by
  let w := app15 B T h
  have hpl : p∈locks15 s h B T := by simp [hl]
  obtain ⟨hp,hL⟩:=memLocks15.mp hpl
  obtain ⟨hpr,h2⟩:=c.val _ hp
  have hu := (ubounds15 hpr.two_le h2).1
  have hg := (c.gain (C:=one15) zero_le_one zero_lt_one).trans
    (c.midLe (C:=one15) zero_le_one zero_lt_one).1
  rw [he,hh,hl,Finset.sum_singleton,gain15,show one15.s=1 from rfl,one_mul] at hg
  have hs : rise15 one15 s w p ≤ ss15 s w := by
    by_contra! ht
    have hpos := mul_pos hu (sub_pos.mpr ht)
    change 2+u15 p (h p)*(rise15 one15 s w p-ss15 s w)≤2 at hg
    linarith
  have hs0 : 0<ss15 s w := ss_pos15 (fun _ hi => (c.basic hi).1)
  have hrest : ∀ i ∈ s.erase p, h i<p := by
    intro i hi
    obtain ⟨hne,his⟩:=Finset.mem_erase.mp hi
    have hlo : 5*p+1>6*h i := lt_of_not_ge (fun hle => by
      have ht : 5/4*ss15 s w≤rise15 one15 s w p := c.large_gain hr hp his hne hle
      linarith)
    have := hpr.two_le
    omega
  have hn : (s.erase p).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem hp];omega
  obtain ⟨i,hi⟩:=hn
  have hi' := hrest i hi
  have hi2 := (c.val i (Finset.mem_of_mem_erase hi)).2
  have hp3 : 3≤p := by omega
  have hp2 : ¬p ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0<2) h;omega)
  have hph : p≤h p := by
    have hmax : ∀ q ∈ locks15 s h B T, q≤p := by simp [hl]
    rcases c.force (oneAdmiss15 c.b).2.2.2.2.1 hpl hmax he with hd|hd|⟨q,hq,hd⟩
    · exact (hp2 hd).elim
    · exact (hpr.not_dvd_one hd).elim
    have := (c.val q hq).2
    have hle := Nat.le_of_dvd (by omega : 0<h q) hd
    by_cases hqp : q=p
    · rwa [hqp] at hle
    · exact (hrest q (Finset.mem_erase.mpr ⟨hqp,hq⟩)).not_ge hle |>.elim
  refine ⟨hp3,hph,hrest,?_⟩
  have hd : (0:ℚ)<p-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
  have hs' : ff15 (s.erase p) w ≤ ((p:ℚ)-1)*ss15 (s.erase p) w := by
    rw [rise15,ss_erase15 hp,show one15.f=1 from rfl,one_mul,mul_comm (w p).s] at hs
    have hh' := (div_le_iff₀ hd).mp (le_of_mul_le_mul_right hs (c.basic hp).1.2.2.1)
    rwa [mul_comm] at hh'
  apply lt_of_le_of_ne hs'
  intro heq
  change ff15 (s.erase p) w=((p:ℚ)-1)*ss15 (s.erase p) w at heq
  have hw : w p=sat15 p (h p) := c.app hL
  change join15 one15 s w=2 at he
  rw [join15,ff_erase15 hp,ss_erase15 hp,hw] at he
  simp only [one15,sat15,one_mul,A15] at he
  have hr' : X15 p * ff15 (s.erase p) w = 2 := by
    have haux : B15 p (h p)/((p:ℚ)-1)*ff15 (s.erase p) w =
       B15 p (h p)*ss15 (s.erase p) w := by rw [heq];field_simp
    linarith only [he,haux]
  rw [X15,div_mul_eq_mul_div,div_eq_iff hd.ne'] at hr'
  have hden : ¬p ∣ dd15 (s.erase p) w := by
    rw [dd15,(Nat.prime_iff.mp hpr).dvd_finsetProd_iff]
    rintro ⟨q,hq,hqd⟩
    obtain ⟨hne,hqs⟩:=Finset.mem_erase.mp hq
    obtain ⟨hqr,hq2⟩:=c.val q hqs
    have hq0 := Nat.not_dvd_of_pos_of_lt (show 0<h q by omega) (hrest q hq)
    unfold w app15 at hqd
    split_ifs at hqd with hfar hhi
    · exact hq0 hqd
    · have ht : q∈locks15 s h B T := memLocks15.mpr ⟨hqs,le_of_not_gt hfar,hhi⟩
      rw [hl,Finset.mem_singleton] at ht
      exact hne ht
    · change p ∣ h q*q^(h q-1) at hqd
      have hdiv := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hqd).resolve_left hq0)
      exact hne ((Nat.dvd_prime hqr).mp hdiv |>.resolve_left hpr.ne_one).symm
  obtain ⟨_,a,_,ha,_⟩:=prodInt15 (s:=s.erase p) (w:=w)
    (fun i hi => (c.basic (Finset.mem_of_mem_erase hi)).2.2.1)
  have hdiv : p ∣ 2*(p-1)*dd15 (s.erase p) w := by
    refine ⟨a,?_⟩
    apply (Nat.cast_injective (R:=ℚ))
    push_cast [Nat.cast_sub hpr.one_lt.le]
    rw [←ha,←mul_assoc,hr']
  rw [hpr.dvd_mul,hpr.dvd_mul] at hdiv
  exact (hdiv.resolve_right hden).elim hp2
    (Nat.not_dvd_of_pos_of_lt (show 0<p-1 by omega) (by omega))

def core15 (p H t : ℕ) : W15 := ⟨A15 p H,B15 p H/t,H*(p-1)^2*t⟩

structure Core15 (s : Finset ℕ) (h : ℕ → ℕ) (p H t : ℕ) : Prop where
  val : Valid15 s h
  prime : p.Prime
  base : 3≤p
  large : p≤H
  tpos : 0<t
  tsmall : t<p
  small : ∀ i ∈ s, h i<p
  resonance : join15 (core15 p H t) s (full15 h)=2
  slope : (t:ℚ)*ff15 s (full15 h) < ((p:ℚ)-1)*ss15 s (full15 h)


/-! ### Extract -/

theorem Valid15.full {s h} (v : Valid15 s h) : ∀ i ∈ s, tight15 (full15 h i) :=
  fun _ hi => (exactBounds15 (v _ hi).1.two_le (v _ hi).2).1

theorem Cut15.extractCore {s h B T p} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hl : locks15 s h B T = {p}) (he : join15 one15 s (app15 B T h)=2)
    (hh : join15 one15 s (full15 h)=2) :
    ∃ x t, x⊆s ∧ Core15 x h p (h p) t := by
  let y:=s.erase p
  let x:=y.filter (fun i => i≤B)
  let z:=y.filter (fun i => ¬i≤B)
  let t:=∏ i ∈ z, h i
  let w:=app15 B T h
  have hpl : p∈locks15 s h B T := by simp [hl]
  obtain ⟨hp,hL⟩:=memLocks15.mp hpl
  obtain ⟨hp3,hph,hrest,hstrict⟩:=c.singleton_slope hr hl he hh
  have hxy : x⊆y := Finset.filter_subset _ _
  have hys : y⊆s := Finset.erase_subset _ _
  have hxs : x⊆s := hxy.trans hys
  have hx : Valid15 x h := fun _ hi => c.val _ (hxs hi)
  have hx' (i) (hi : i∈x) : w i=full15 h i := by
    obtain ⟨hiy,hiB⟩:=Finset.mem_filter.mp hi
    have hh' : ¬T < i^(h i) := by
      intro ht
      have ht' : i∈locks15 s h B T := memLocks15.mpr ⟨hys hiy,hiB,ht⟩
      rw [hl,Finset.mem_singleton] at ht'
      exact (Finset.mem_erase.mp hiy).1 ht'
    unfold w app15
    rw [if_neg hiB.not_gt,if_neg hh']
  have hz' (i) (hi : i∈z) : w i=far15 (h i) := by
    have hiB := lt_of_not_ge (Finset.mem_filter.mp hi).2
    unfold w app15
    rw [if_pos hiB]
  have ht : 0<t := Finset.prod_pos fun i hi => lt_of_lt_of_le
    (by decide : 0<2) (c.val i (hys (Finset.mem_filter.mp hi).1)).2
  have ht' : (0:ℚ)<t := by exact_mod_cast ht
  have hF : ff15 y w=ff15 x (full15 h) := by
    have hy : ff15 y w=ff15 x w*ff15 z w :=
      (Finset.prod_filter_mul_prod_filter_not y (fun i => i≤B) (fun i => (w i).f)).symm
    have hz : ff15 z w=1 := Finset.prod_eq_one (fun i hi => by rw [hz' i hi];rfl)
    rw [hy,hz,mul_one]
    exact Finset.prod_congr rfl (fun i hi => congrArg W15.f (hx' i hi))
  have hS : ss15 y w=ss15 x (full15 h)/(t:ℚ) := by
    have hy : ss15 y w=ss15 x w*ss15 z w :=
      (Finset.prod_filter_mul_prod_filter_not y (fun i => i≤B) (fun i => (w i).s)).symm
    have hz : ss15 z w=1/(t:ℚ) := by
      calc
        _ = ∏ i ∈ z, 1/(h i:ℚ) :=
          Finset.prod_congr rfl (fun i hi => by rw [hz' i hi];rfl)
        _ = _ := by rw [Finset.prod_div_distrib,Finset.prod_const_one];unfold t;rw [Nat.cast_prod]
    have hs : ss15 x w=ss15 x (full15 h) :=
      Finset.prod_congr rfl (fun i hi => congrArg W15.s (hx' i hi))
    rw [hy,hz,hs,mul_one_div]
  change ff15 y w<((p:ℚ)-1)*ss15 y w at hstrict
  rw [hF,hS,← mul_div_assoc,lt_div_iff₀ ht',mul_comm] at hstrict
  have hts : t<p := by
    by_contra! hge
    have htc : (p:ℚ)≤t := by exact_mod_cast hge
    have hs0 := ss_pos15 hx.full
    have hle := mul_le_mul_of_nonneg_left (ff_ge_ss15 hx.full) ht'.le
    nlinarith only [hle,hstrict,hs0,mul_le_mul_of_nonneg_right htc hs0.le]
  refine ⟨x,t,hxs,hx,(c.val p hp).1,hp3,hph,ht,hts,fun i hi => hrest i (hxy hi),?_,hstrict⟩
  change join15 one15 s w=2 at he
  rw [join15,ff_erase15 hp,ss_erase15 hp,show w p=sat15 p (h p) from c.app hL,hF,hS] at he
  simp only [one15,sat15,one_mul] at he
  simp only [join15,core15]
  rw [←he]
  ring

theorem Core15.admiss {s h p H t B} (c : Core15 s h p H t) (hb : H≤B) :
    admiss15 B (core15 p H t) := by
  have hp:=c.base
  have hh:=c.large
  have ht:=c.tpos
  have hl:=c.tsmall
  obtain ⟨hd,a,b,ha,hb'⟩:=satInt15 (show 2≤p by omega) (show 2≤H by omega)
  have hw:= (satBounds15 (show 2≤p by omega) (show 2≤H by omega)).1
  have hsf : 1≤A15 p H := hw.1
  have hss : 0<B15 p H := hw.2.2.1
  have h1 : (1:ℚ)≤t := by exact_mod_cast ht
  refine ⟨zero_le_one.trans hsf,hw.2.1,(div_pos hss (by positivity : (0:ℚ)<t)).le,
    (div_le_self hss.le h1).trans (hw.2.2.2.trans (by norm_num)),
    ⟨Nat.mul_pos hd ht,a*t,b,?_,?_⟩,?_⟩
  · change A15 p H*(↑((sat15 p H).d*t):ℚ)=↑(a*t)
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,show A15 p H*((sat15 p H).d:ℚ)=a from ha]
  · change B15 p H/t*(↑((sat15 p H).d*t):ℚ)=b
    rw [Nat.cast_mul,←hb']
    simp only [sat15]
    field_simp
  · change H*(p-1)^2*t≤B^4
    rw [show B^4=B*B^2*B by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega) _)) (by omega)


/-! ### Large -/

def top15 (p B : ℕ) : W15 :=
  if p≤B then ⟨X15 p,0,p-1⟩ else ⟨1,0,1⟩

theorem top_basic15 {p B T : ℕ} (hp : 3≤p) (hB : 2≤B) (hT : 0<T) (hc : sep15 B T p) :
    admiss15 B (top15 p B) ∧ (top15 p B).s=0 ∧
    (top15 p B).f≤X15 p ∧ X15 p-(top15 p B).f≤1/(T:ℚ) := by
  obtain ⟨hd,he,hx,hx'⟩:=Xbounds15 (show 2≤p by omega)
  have hb : B≤B^4 := by simpa using Nat.pow_le_pow_right (n:=B) (by omega) (by decide : 1≤4)
  have ht : (0:ℚ)<T := by exact_mod_cast hT
  unfold top15
  split_ifs with h
  · refine ⟨⟨by change 0≤X15 p;linarith,hx',le_rfl,by norm_num,
      ⟨by change 0<p-1;omega,p,0,?_,by simp⟩,by change p-1≤B^4;omega⟩,rfl,le_rfl,?_⟩
    · change X15 p * (↑(p-1:ℕ):ℚ)=p
      have h0 : (0:ℚ)<p-1 := by linarith
      rw [X15,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,div_mul_cancel₀ _ h0.ne']
    · change X15 p-X15 p≤1/(T:ℚ);rw [sub_self];positivity
  · have h' : T<p := hc.resolve_left h
    have h1 : (T:ℚ)+1≤p := by exact_mod_cast h'
    refine ⟨⟨by norm_num,by norm_num,le_rfl,by norm_num,⟨by decide,1,0,by simp,by simp⟩,
      by change 1≤B^4;omega⟩,rfl,hx.le,?_⟩
    change X15 p-1≤1/(T:ℚ)
    rw [he,add_sub_cancel_left]
    exact one_div_le_one_div_of_le ht (by linarith)

theorem Core15.upper {s h p H t T} (v : Core15 s h p H t) (ht : 0<T) (hu : T<H) :
    X15 p*ff15 s (full15 h)<2 ∧
    2-X15 p*ff15 s (full15 h)≤2/(T:ℚ) := by
  have hp := v.base
  have hh := v.large
  have h1 : (0:ℚ)<p-1 := by
    have h0 : (3:ℚ)≤p := by exact_mod_cast hp
    linarith
  have ht' := v.tpos
  have ht0 : (0:ℚ)<t := by exact_mod_cast ht'
  have hT : (0:ℚ)<T := by exact_mod_cast ht
  have hH : (T:ℚ) < (H:ℚ) := by exact_mod_cast hu
  have hh0 : (0:ℚ)<H := hT.trans hH
  have hslope : 0<ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1) := by
    rw [sub_pos,div_lt_div_iff₀ h1 ht0]
    simpa only [mul_comm] using v.slope
  have hs : ss15 s (full15 h)≤1 := by
    apply (Finset.prod_le_prod (g:=fun _ => (1:ℚ)) (fun i hi => (v.val.full i hi).2.2.1.le)
      (fun i hi => (v.val.full i hi).2.2.2)).trans
    simp
  have hs' : ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1) ≤ 1 := by
    have hf := div_pos (ff_pos15 v.val.full) h1
    have hs1 := div_le_self (ss_pos15 v.val.full).le (by exact_mod_cast ht' : (1:ℚ)≤t)
    linarith
  have hB : 0<B15 p H := (satBounds15 (show 2≤p by omega) (show 2≤H by omega)).1.2.2.1
  have hB' : B15 p H≤2/(T:ℚ) := by
    unfold B15
    exact (div_le_div_of_nonneg_right (Xbounds15 (show 2≤p by omega)).2.2.2 hh0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hT hH.le)
  have hid : 2-X15 p*ff15 s (full15 h) =
      B15 p H*(ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1)) := by
    rw [←v.resonance]
    simp only [join15,core15,A15]; ring
  exact ⟨sub_pos.mp (hid.symm ▸ mul_pos hB hslope),hid.le.trans
    ((mul_le_of_le_one_right hB.le hs').trans hB')⟩

theorem Core15.high_false {s h p H t B T R} (v : Core15 s h p H t)
    (c : Cut15 s h B T) (hR : step15 s.card≤R) (hT : T=B^R)
    (hp : sep15 B T p) (hu : T<H) : False := by
  let C:=top15 p B
  have ht0 : (0:ℚ)<T := by exact_mod_cast c.tpos
  obtain ⟨hC,hCs,hCf,hCe⟩:=top_basic15 v.base c.b c.tpos hp
  obtain ⟨hlt,herr⟩:=v.upper c.tpos hu
  have hpos := ff_pos15 v.val.full
  have hx := (Xbounds15 (show 2≤p by have := v.base;omega)).2.2.1
  have hfle : ff15 s (full15 h)≤2 := by nlinarith
  have hbelow : C.f*ff15 s (full15 h)<2 :=
    (mul_le_mul_of_nonneg_right hCf hpos.le).trans_lt hlt
  have hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ) := by
    rw [join15,show C.s=0 from hCs,zero_mul,add_zero,abs_of_pos (sub_pos.mpr hbelow)]
    have he := mul_le_mul hCe hfle hpos.le (one_div_pos.mpr ht0).le
    have ht : (4:ℚ)≤8^(s.card+1) := by
      rw [pow_succ]
      have : (1:ℚ)≤8^s.card := one_le_pow₀ (by norm_num)
      linarith
    apply le_trans _ (div_le_div_of_nonneg_right ht ht0.le)
    change (X15 p-C.f)*ff15 s (full15 h)≤1/(T:ℚ)*2 at he
    have : (4:ℚ)/T=(2:ℚ)/T+1/(T:ℚ)*2 := by ring
    linarith only [this,he,herr]
  have he := c.freeze hC hR hT hm
  rw [join15,hCs,zero_mul,add_zero] at he
  have hle : ff15 s (app15 B T h)≤ff15 s (full15 h) :=
    Finset.prod_le_prod (fun _ hi => zero_le_one.trans (c.basic hi).1.1)
      (fun _ hi => (c.mid hi).2.2.2.2.1.trans (c.mid hi).2.1)
  exact hbelow.not_ge (he ▸ mul_le_mul_of_nonneg_left hle hC.1)


/-! ### Safe -/

theorem Cut15.positive {s h B T q} {C : W15} (c : Cut15 s h B T) (hc : 0<C.f) (_hd : 0<C.s)
    (hq : q∈locks15 s h B T) (hb : ((q:ℚ)-1)*C.s<C.f) :
    0<gain15 C s (app15 B T h) h q := by
  let w:=app15 B T h
  have hqs := (memLocks15.mp hq).1
  have hq' := (c.val _ hqs).1
  have hu := (ubounds15 hq'.two_le (c.val _ hqs).2).1
  have hdq : (0:ℚ)<q-1 := sub_pos.mpr (by exact_mod_cast hq'.one_lt)
  have he := fun i (hi : i∈s.erase q) => (c.basic (Finset.mem_of_mem_erase hi)).1
  have hs0 := ss_pos15 he
  have hs := ff_ge_ss15 he
  have hlt : C.s * ss15 (s.erase q) w < C.f * ff15 (s.erase q) w / (q-1:ℚ) := by
    rw [lt_div_iff₀ hdq,mul_comm _ ((q:ℚ)-1),←mul_assoc]
    exact (mul_lt_mul_of_pos_right hb hs0).trans_le (mul_le_mul_of_nonneg_left hs hc.le)
  rw [gain15,rise15,ss_erase15 hqs,mul_left_comm C.s,mul_comm ((app15 B T h q).s)]
  exact mul_pos hu (sub_pos.mpr (mul_lt_mul_of_pos_right hlt (c.basic hqs).1.2.2.1))

theorem Cut15.safe {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0<C.f) (hd : 0<C.s)
    (hb : ∀ q ∈ locks15 s h B T, ((q:ℚ)-1)*C.s<C.f)
    (he : join15 C s (app15 B T h)=2) (ha : join15 C s (full15 h)=2) :
    ∀ i ∈ s, i^(h i)≤B := by
  have hpos := fun i (hi : i∈locks15 s h B T) => c.positive hc hd hi (hb _ hi)
  have hn := Finset.sum_nonneg (fun i hi => (hpos i hi).le)
  have hg := c.gain hc.le hd
  obtain ⟨hle,hlt⟩:=c.midLe hc.le hd
  rw [he] at hg
  rw [ha] at hle hlt
  intro i hi
  rcases (c.sep i hi).2 with hsmall|hbig
  · exact hsmall
  by_cases hfar : B < i
  · linarith only [hg,hn,hlt ⟨i,hi,hfar⟩]
  have hL : i∈locks15 s h B T := memLocks15.mpr ⟨hi,le_of_not_gt hfar,hbig⟩
  have hpositive := Finset.sum_pos hpos ⟨i,hL⟩
  linarith only [hg,hle,hpositive]

theorem Core15.local_ratio {s h p H t} (v : Core15 s h p H t) :
    0<(core15 p H t).f ∧ 0<(core15 p H t).s ∧
    ((H:ℚ)-1)*(core15 p H t).s < (core15 p H t).f := by
  have hp:=v.base
  have hh:=v.large
  have ht:=v.tpos
  have ht1 : (1:ℚ)≤t := by exact_mod_cast ht
  have hH : (3:ℚ)≤H := by exact_mod_cast (by omega : 3≤H)
  have hp' : (3:ℚ)≤p := by exact_mod_cast hp
  obtain ⟨hw,he,_⟩:=satBounds15 (show 2≤p by omega) (show 2≤H by omega)
  have hss : 0<B15 p H := hw.2.2.1
  have hd : 1/((p:ℚ)-1)<1 := (div_lt_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith)
  refine ⟨zero_lt_one.trans_le hw.1,div_pos hss (by linarith : (0:ℚ)<t),?_⟩
  change ((H:ℚ)-1)*(B15 p H / t)<A15 p H
  rw [he]
  exact (mul_le_mul_of_nonneg_left (div_le_self hss.le ht1) (by linarith : (0:ℚ)≤H-1)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) hss)

theorem Core15.second {s h p H t B T R} (v : Core15 s h p H t)
    (c : Cut15 s h B T) (hr : step15 s.card≤R) (ht : T=B^R)
    (hpp : sep15 B T p) (hh : sep15 B T H) :
    H≤B ∧ ∀ i ∈ s, i^(h i)≤B := by
  have hH := hh.resolve_right (fun hbig => v.high_false c hr ht hpp hbig)
  have hp:=v.base
  have hh':=v.large
  have ht':=v.tpos
  have htp:=v.tsmall
  have ha := v.admiss hH
  have he := c.freeze ha hr ht (by rw [v.resonance,sub_self,abs_zero];have := c.tpos;positivity)
  obtain ⟨hf,hs,hstrict⟩:=v.local_ratio
  refine ⟨hH,c.safe hf hs ?_ he v.resonance⟩
  intro i hi
  obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image (locks15 s h B T) id ⟨i,hi⟩
  have hqH : q≤H := by
    by_contra! hlarge
    have hpr := (c.val _ (memLocks15.mp hq).1).1
    rcases c.force ha.2.2.2.2.1 hq hmax he with hd|hd|⟨j,hj,hd⟩
    · have := Nat.le_of_dvd (by decide : 0<2) hd;omega
    · change q ∣ H*(p-1)^2*t at hd
      rw [hpr.dvd_mul,hpr.dvd_mul] at hd
      rcases hd with (h|h)|h
      · have := Nat.le_of_dvd (by omega : 0<H) h;omega
      · have := Nat.le_of_dvd (by omega : 0<p-1) (hpr.dvd_of_dvd_pow h);omega
      · have := Nat.le_of_dvd ht' h;omega
    · have hj' := (v.val _ hj).2
      have := Nat.le_of_dvd (by omega : 0<h j) hd
      have := v.small j hj
      omega
  have hiH : (i:ℚ)≤H := by exact_mod_cast le_trans (show i≤q from hmax i hi) hqH
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hiH 1) hs.le).trans_lt hstrict


/-! ### Scale -/

theorem emptyScale15 (s : Finset ℕ) {R A : ℕ} (hR : 1≤R) (hA : 2≤A) :
    ∃ B, A≤B ∧ B≤A^(R^s.card) ∧ ∀ i ∈ s, sep15 B (B^R) i := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hg : ∀ i ∈ s, sep15 A (A^R) i
    · have hp : 1≤R^s.card := Nat.pow_pos hR
      exact ⟨A,le_rfl,by simpa using Nat.pow_le_pow_right (n:=A) (by omega) hp,hg⟩
    push Not at hg
    obtain ⟨i,hi,hn⟩:=hg
    have hlt : i≤A^R := le_of_not_gt (fun h => hn (Or.inr h))
    have hge : A≤A^R := by simpa using Nat.pow_le_pow_right (n:=A) (by omega) hR
    obtain ⟨B,hB,hB',hs⟩:=ih (s.erase i) (Finset.erase_ssubset hi) (hA.trans hge)
    refine ⟨B,hge.trans hB,hB'.trans ?_,?_⟩
    · rw [←pow_mul,Finset.card_erase_of_mem hi,mul_comm R,←pow_succ]
      have hsc := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      rw [Nat.sub_add_cancel (by omega)]
    · intro j hj
      by_cases hje : j=i
      · subst j;exact Or.inl (hlt.trans hB)
      · exact hs j (Finset.mem_erase.mpr ⟨hje,hj⟩)

def scaleD15 (r R : ℕ) := R^(2*r+2)
def scaleCap15 (r R : ℕ) := (expCap15 (scaleD15 r R))^(scaleD15 r R)

theorem buildScale15 {s h r R} (v : Valid15 s h) (hr : s.card≤r)
    (hR : step15 r≤R) (p H : ℕ) :
    ∃ A B : ℕ, 2≤A ∧ (A=2 ∨ ∃ q ∈ s, h q=A) ∧ B≤A^(scaleD15 r R) ∧
      Cut15 s h B (B^R) ∧ sep15 B (B^R) p ∧ sep15 B (B^R) H := by
  let u:=insert 2 (s.image h)
  have hu0 : u.Nonempty := ⟨2,Finset.mem_insert_self _ _⟩
  obtain ⟨A,hA,hmax⟩:=Finset.exists_max_image u id hu0
  have h2 : 2≤A := hmax 2 (Finset.mem_insert_self _ _)
  have hmax' (q) (hq : q∈s) : h q≤A := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hq))
  have ha : A=2 ∨ ∃ q ∈ s, h q=A := by
    simpa only [u,Finset.mem_insert,Finset.mem_image] using hA
  let z:=insert p (insert H (s ∪ (s.image (fun i => i^(h i)))))
  have hz : z.card≤2*r+2 := by
    have he := Finset.card_image_le (s:=s) (f:=fun i => i^(h i))
    have hf := Finset.card_union_le s (s.image (fun i => i^(h i)))
    apply (Finset.card_insert_le _ _).trans
    have hg := Finset.card_insert_le H (s ∪ s.image (fun i => i^(h i)))
    omega
  have hRR : 3≤R := by unfold step15 at hR;omega
  obtain ⟨B,hB,hB',hs⟩:=emptyScale15 z (R:=R) (by omega) h2
  have hsub : s ∪ s.image (fun i => i^(h i)) ⊆ z :=
    fun _ hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
  refine ⟨A,B,h2,ha,hB'.trans ?_,⟨v,h2.trans hB,Nat.pow_le_pow_right (by omega) hRR,
    fun i hi => (hmax' i hi).trans hB,?_⟩, hs p (Finset.mem_insert_self _ _),
    hs H (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  · exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hz)
  · intro i hi
    exact ⟨hs i (hsub (Finset.mem_union_left _ hi)),
      hs _ (hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))⟩

theorem finishScale15 {s h r R A B} (v : Valid15 s h)
    (ha : A=2 ∨ ∃ q ∈ s, h q=A) (hb : B≤A^(scaleD15 r R))
    (hm : ∀ i ∈ s, i^(h i)≤B) :
    B≤scaleCap15 r R := by
  refine hb.trans (Nat.pow_le_pow_left ?_ _)
  rcases ha with rfl|⟨q,hq,rfl⟩
  · have hh : 1 ≤ 2*(scaleD15 r R)+2 := by omega
    simpa only [pow_one,expCap15] using Nat.pow_le_pow_right (n:=2) (by decide) hh
  · exact (expCap_bound15 ((Nat.pow_le_pow_left (v q hq).1.two_le _).trans
      ((hm q hq).trans hb))).le

theorem Core15.bound {s h p H t r} (v : Core15 s h p H t) (hr : s.card≤r) :
    H≤scaleCap15 r (step15 r) := by
  obtain ⟨A,B,_,ha,hb,c,hp,hH⟩:=buildScale15 v.val hr (le_refl (step15 r)) p H
  have hmono : step15 s.card≤step15 r := by unfold step15;omega
  obtain ⟨h1,h2⟩:=v.second c hmono rfl hp hH
  exact h1.trans (finishScale15 v.val ha hb h2)


/-! ### Bound -/

/-- The larger scale is chosen after bounding the unique negative
correction. This depends only on the number of distinct bases. -/
def outer15 (r : ℕ) := step15 r + scaleCap15 r (step15 r)
def blockCap15 (r : ℕ) := scaleCap15 r (outer15 r)
def supportCap15 (r : ℕ) := (blockCap15 r)^r

theorem outer_ge15 (r : ℕ) : step15 r≤outer15 r := Nat.le_add_right _ _

theorem Cut15.clean {s h B T r R} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hu : s.card≤r) (hR : outer15 r≤R) (hT : T=B^R)
    (ha : join15 one15 s (full15 h)=2) :
    ∀ i ∈ s, i^(h i)≤B := by
  have hmono : step15 s.card≤step15 r := by unfold step15;omega
  have hbig := hmono.trans ((outer_ge15 r).trans hR)
  have he := c.freeze (oneAdmiss15 c.b) hbig hT
    (by rw [ha,sub_self,abs_zero];have := c.tpos;positivity)
  apply c.safe (C:=one15) zero_lt_one zero_lt_one _ he ha
  intro i hi
  by_cases hm : 2≤(locks15 s h B T).card
  · have hgt := c.multiple hr hbig hT hm he
    exact (hgt.ne ha.symm).elim
  have hpos := Finset.card_pos.mpr (show (locks15 s h B T).Nonempty from ⟨i,hi⟩)
  obtain ⟨p,hp⟩:=Finset.card_eq_one.mp (by omega : (locks15 s h B T).card=1)
  obtain ⟨x,t,hx,v⟩:=c.extractCore hr hp he ha
  have hbound := v.bound ((Finset.card_le_card hx).trans hu)
  rw [hp,Finset.mem_singleton] at hi
  subst i
  have hL := (memLocks15.mp (show p∈locks15 s h B T by simp [hp])).2
  have hle : h p≤R := hbound.trans ((Nat.le_add_left _ _).trans hR)
  have hb := c.b
  exact (hL.2.not_ge ((Nat.pow_le_pow_left hL.1 _).trans
    ((Nat.pow_le_pow_right (by omega) hle).trans hT.ge))).elim

theorem Valid15.blocks {s h r} (v : Valid15 s h)
    (hr : 3≤s.card) (hu : s.card≤r) (ha : join15 one15 s (full15 h)=2) :
    ∀ i ∈ s, i^(h i) ≤ blockCap15 r := by
  obtain ⟨A,B,_,hx,hb,c,_,_⟩:=buildScale15 v hu (outer_ge15 r) 1 1
  have hcl := c.clean hr hu le_rfl rfl ha
  have hb' := finishScale15 v hx hb hcl
  exact fun i hi => (hcl i hi).trans hb'

def height15 (n p : ℕ) := n.factorization p + 1

theorem heights_valid15 (n : ℕ) : Valid15 n.primeFactors (height15 n) :=
  fun _ hp => ⟨(Nat.mem_primeFactors.mp hp).1, Nat.succ_le_succ (support_pos hp)⟩

theorem primeProduct15 {n : ℕ} (hn : 0<n) :
    (∏ p ∈ n.primeFactors, p^(n.factorization p))=n := by
  exact Nat.prod_factorization_pow_eq_self hn.ne'

theorem eq_to_normal15 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    join15 one15 n.primeFactors (full15 (height15 n))=2 := by
  let s:=n.primeFactors
  let w:=full15 (height15 n)
  have hD : dd15 s w=n.divisors.card*n := by
    simp only [dd15,w,full15,height15,exact15,Nat.add_sub_cancel]
    rw [Finset.prod_mul_distrib,primeProduct15 hn,Nat.card_divisors hn.ne']
  have hF : ff15 s w * (dd15 s w:ℚ) = (F n:ℚ) := by
    rw [(blocks14 hn).1,SupportProd,Int.cast_prod,ff15,dd15,Nat.cast_prod,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => (expr15 (Nat.mem_primeFactors.mp hp).1).1)
  have hS : ss15 s w * (dd15 s w:ℚ) = (S n:ℚ) := by
    rw [(blocks14 hn).2,SupportProd,Int.cast_prod,ss15,dd15,Nat.cast_prod,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => (expr15 (Nat.mem_primeFactors.mp hp).1).2)
  have he : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at he
  have hp : (F n:ℚ)+(S n:ℚ)=2*(P n:ℚ) := by
    exact_mod_cast (show F n+S n=2*P n by omega)
  have had := (prodInt15 (s:=s) (w:=w)
    (fun i hi => exactInt15 ((heights_valid15 n) i hi).1 ((heights_valid15 n) i hi).2)).1
  apply mul_right_cancel₀ (by positivity : (dd15 s w:ℚ)≠0)
  change (1*ff15 s w+1*ss15 s w)*dd15 s w=2*dd15 s w
  rw [one_mul,one_mul,add_mul,hF,hS,hp,hD,P]
  push_cast
  ring


/-! ### All -/

/-- Main structural theorem. Only the number of DISTINCT primes is
bounded. No input bound on any prime, exponent, or divisor count. -/
theorem distinct_support_height15 {n r : ℕ} (hn : 0<n)
    (ha : a n = (σ 1 n : ℤ)) (hex : ¬∃ k : ℕ, n=2^k) (hr : n.primeFactors.card≤r) :
    n≤supportCap15 r := by
  have hw := three_blocks6 hn hex ha
  have hb := (heights_valid15 n).blocks hw hr (eq_to_normal15 hn ha)
  have hsmall : ∀ i ∈ n.primeFactors, i^(n.factorization i)≤blockCap15 r := by
    intro i hi
    exact (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hi).1.pos
      (Nat.le_succ (n.factorization i))).trans (hb i hi)
  have hc : 0<blockCap15 r := Nat.pow_pos (Nat.pow_pos (by decide))
  calc
    n = ∏ i ∈ n.primeFactors, i^(n.factorization i) := (primeProduct15 hn).symm
    _ ≤ ∏ _i ∈ n.primeFactors, blockCap15 r :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hsmall
    _ = (blockCap15 r)^n.primeFactors.card := Finset.prod_const _
    _ ≤ supportCap15 r := Nat.pow_le_pow_right hc hr

/-- Hypothetical counterexamples with at most r distinct prime bases
are a finite set. This does NOT assert that the set is empty. -/
theorem finite_distinct_support15 (r : ℕ) :
    {n : ℕ | 0<n ∧ n.primeFactors.card≤r ∧ a n=(σ 1 n : ℤ) ∧
      ¬∃ k : ℕ, n=2^k}.Finite := by
  refine (Finset.finite_toSet (Finset.range (supportCap15 r+1))).subset ?_
  rintro n ⟨hn,hr,ha,hex⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (distinct_support_height15 hn ha hex hr))

/-- Effective finite reduction for each fixed support count, keeping
the original two sides unchanged. -/
theorem finite_reduction15 (r : ℕ) :
    (∀ n : ℕ, 0<n → n.primeFactors.card≤r →
      (a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n=2^k)) ↔
    (∀ n : ℕ, 0<n → n≤supportCap15 r → n.primeFactors.card≤r →
      (a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n=2^k)) := by
  refine ⟨fun h n hn _ => h n hn,?_⟩
  intro h n hn hr
  refine ⟨fun ha => ?_,sufficiency⟩
  by_contra hex
  have hb := distinct_support_height15 hn ha hex hr
  exact hex ((h n hn hb hr).mp ha)

/-- A version counting ONLY the distinct odd primes. The exponent
of 2 is free as well. -/
theorem odd_support_height15 {k m r : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hr : m.primeFactors.card≤r) :
    2^k*m ≤ supportCap15 (r+1) := by
  have hm0 : 0<m := by omega
  have hp : 0<2^k := by positivity
  have hn := Nat.mul_pos hp hm0
  apply distinct_support_height15 hn ha
  · rintro ⟨j,hj⟩
    have hd : m ∣ 2^j := hj ▸ (dvd_mul_left m (2^k))
    have hc := (Nat.coprime_two_left.mpr hm).pow_left j
    exact hm1.ne ((hc.symm.eq_one_of_dvd hd).symm)
  · rw [Nat.primeFactors_mul hp.ne' hm0.ne']
    apply (Finset.card_union_le _ _).trans
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simpa using (show m.primeFactors.card≤r+1 by omega)
    · rw [Nat.primeFactors_prime_pow hk.ne' prime_two,Finset.card_singleton];omega



/-! ## Uniform estimates over arbitrarily many prime factors

The exact equation is retained throughout. The weighted mass, reciprocal tail
and counting bounds are sparse-set estimates, not a complete proof of the
original conjecture. Main results: weighted_mass16, prime_tail16, uniform_tail16,
reciprocal_tail16 and count16. Unlike cap_tail16, the last three bounds do not
require the Round 15 height bound.
-/

/-! ### Weight -/

/-- Total multiplicity of odd primes only. -/
def J16 (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, if p=2 then 0 else n.factorization p

def W16 (n : ℕ) : ℚ := (2:ℚ)^(J16 n)/n
def atom16 (p : ℕ) : ℚ := if p=2 then 1/2 else 2/(p:ℚ)

theorem J16_one : J16 1=0 := by simp [J16]
theorem W16_one : W16 1=1 := by norm_num [W16,J16_one]

theorem W16_pos {n : ℕ} (hn : 0<n) : 0<W16 n := by unfold W16;positivity

theorem J16_prime {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    J16 (p*n)=(if p=2 then 0 else 1)+J16 n := by
  unfold J16
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne',hp.primeFactors,Finset.singleton_union]
  have hbase : (∑ q ∈ insert p n.primeFactors, if q=2 then 0 else n.factorization q) =
      ∑ q ∈ n.primeFactors, if q=2 then 0 else n.factorization q := by
    by_cases h : p ∈ n.primeFactors
    · rw [Finset.insert_eq_of_mem h]
    have hd : ¬p ∣ n := fun h' => h (Nat.mem_primeFactors.mpr ⟨hp,h',hn.ne'⟩)
    rw [Finset.sum_insert h,Nat.factorization_eq_zero_of_not_dvd hd,ite_self,zero_add]
  have hprime : (∑ q ∈ insert p n.primeFactors, if p=q then (if p=2 then 0 else 1:ℕ) else 0) =
      (if p=2 then 0 else 1) := by simp
  rw [←hbase,←hprime,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.factorization_mul hp.ne_zero hn.ne',hp.factorization,Finsupp.add_apply,Finsupp.single_apply]
  split_ifs <;> simp_all

theorem W16_prime {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    W16 (p*n)=atom16 p*W16 n := by
  rw [W16,J16_prime hp hn,Nat.cast_mul,pow_add,W16]
  by_cases hp2 : p=2
  · subst p;norm_num [atom16];ring
  · simp only [hp2,if_false,pow_one,atom16];ring

theorem W16_pp {p n : ℕ} (hp : p.Prime) (hn : 0<n) (e : ℕ) :
    W16 (p^e*n)=(atom16 p)^e*W16 n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,W16_prime hp (Nat.mul_pos (Nat.pow_pos hp.pos) hn),ih,pow_succ];ring

theorem J16_support (n : ℕ) : n.primeFactors.card ≤ J16 n+1 := by
  have hh : (n.primeFactors.erase 2).card≤J16 n := by
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, if p=2 then 0 else n.factorization p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hp
        rw [if_neg hne];exact support_pos hm
      _ ≤ J16 n := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  by_cases h : 2∈n.primeFactors
  · rw [Finset.card_erase_of_mem h] at hh;omega
  · rw [Finset.erase_eq_of_notMem h] at hh;omega


/-! ### Unique -/

def Hit16 (n : ℕ) := 0<n ∧ a n=(σ 1 n : ℤ)

theorem coordinate_strict16 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p<q)
    {e : ℕ} (he : 0<e) :
    (p:ℤ)^e*F (q^e)<(q:ℤ)^e*F (p^e) ∧ (p:ℤ)^e*S (q^e)<(q:ℤ)^e*S (p^e) := by
  have aux (k : ℕ) :
      (p:ℤ)^k*F (q^k) ≤ (q:ℤ)^k*F (p^k) ∧ (p:ℤ)^k*S (q^k)≤(q:ℤ)^k*S (p^k) →
      (p:ℤ)^(k+1)*F (q^(k+1))<(q:ℤ)^(k+1)*F (p^(k+1)) ∧
      (p:ℤ)^(k+1)*S (q^(k+1))<(q:ℤ)^(k+1)*S (p^(k+1)) := by
    rintro ⟨hf,hs⟩
    have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
    have hqp : (p:ℤ)<q := by exact_mod_cast h
    have hq0 : (0:ℤ)<q := by linarith
    have hf0 := mul_pos (pow_pos hq0 k) (f5_pos (Nat.pow_pos hp.pos (n:=k)))
    have hs0 := mul_pos (pow_pos hq0 k) (s5_pos (Nat.pow_pos hp.pos (n:=k)))
    have h1 := (mul_le_mul_of_nonneg_left hf hp0.le).trans_lt (mul_lt_mul_of_pos_right hqp hf0)
    have h2 := (mul_le_mul_of_nonneg_left hs hp0.le).trans_lt (mul_lt_mul_of_pos_right hqp hs0)
    rw [F_step hq,F_step hp,S_step hq,S_step hp,P_pp hq,P_pp hp,pow_succ (p:ℤ),pow_succ (q:ℤ)]
    constructor <;> linarith only [h1,h2]
  induction e with
  | zero => omega
  | succ k ih =>
    apply aux
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp
    · exact ⟨(ih hk).1.le,(ih hk).2.le⟩

theorem remove16 {b p e : ℕ} (hb : 0<b) (hp : p.Prime) (hc : p.Coprime b)
    (ha : Hit16 (p^e*b)) :
    F (p^e)*F b + S (p^e)*S b = (p:ℤ)^e*(2*((e:ℤ)+1)*P b) := by
  have he : D (p^e*b)=0 := sub_eq_zero.mpr ha.2
  rw [D_eq (Nat.mul_pos (Nat.pow_pos hp.pos) hb),P_mul (hc.pow_left _),P_pp hp,
    F_mul (hc.pow_left _),S_mul (hc.pow_left _)] at he
  linarith only [he]

theorem no_pair16 {b p q e : ℕ} (hb : 0<b) (hp : p.Prime) (hq : q.Prime) (h : p<q)
    (hc : p.Coprime b) (hd : q.Coprime b) (he : 0<e)
    (ha : Hit16 (p^e*b)) (ha' : Hit16 (q^e*b)) : False := by
  obtain ⟨hf,hs⟩:=coordinate_strict16 hp hq h he
  have hh := add_lt_add (mul_lt_mul_of_pos_right hf (f5_pos hb)) (mul_lt_mul_of_pos_right hs (s5_pos hb))
  rw [mul_assoc,mul_assoc ((p:ℤ)^e) (S (q^e)),mul_assoc ((q:ℤ)^e) (F (p^e)),
    mul_assoc ((q:ℤ)^e) (S (p^e)),←mul_add,←mul_add,remove16 hb hp hc ha,remove16 hb hq hd ha'] at hh
  linarith only [hh]

/-- For a fixed cofactor and exponent the entire prime base is
uniquely determined. No upper bound on either prime is required. -/
theorem base_unique16 {b p q e : ℕ} (hb : 0<b) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime b) (hd : q.Coprime b) (he : 0<e)
    (ha : Hit16 (p^e*b)) (ha' : Hit16 (q^e*b)) : p=q := by
  apply le_antisymm
  · exact le_of_not_gt (fun h => no_pair16 hb hq hp h hd hc he ha' ha)
  · exact le_of_not_gt (fun h => no_pair16 hb hp hq h hc hd he ha ha')


/-! ### Peel -/

def smooth16 (U : Finset ℕ) (n : ℕ) := 0<n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q∈U
def Bank16 (U : Finset ℕ) (C : ℚ) := ∀ A : Finset ℕ, (∀ n∈A, smooth16 U n) → (∑ n∈A, W16 n)≤C

theorem Bank16.base : Bank16 ∅ 1 := by
  intro A hA
  have ha : A⊆{1} := by
    intro n hn
    rw [Finset.mem_singleton]
    by_contra h
    obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h
    exact Finset.notMem_empty _ ((hA n hn).2 _ hp hd)
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=W16) ha ?_).trans
  · simp [W16_one]
  · intro n hn _
    rw [Finset.mem_singleton] at hn
    rw [hn,W16_one];norm_num

theorem Bank16.nonneg {U C} (b : Bank16 U C) : 0≤C := by
  simpa using b ∅ (by simp)

theorem Bank16.peel {U C p} (b : Bank16 U C) (hp : Nat.Prime p)
    (hc : 0<atom16 p) (hlt : atom16 p<1) : Bank16 (insert p U) (C/(1-atom16 p)) := by
  classical
  intro A hA
  let T := (Finset.range (A.sup id + 1)).filter (smooth16 (insert p U))
  let V := T.filter (fun i => p ∣ i)
  let I := V.image (fun i => i/p)
  have hsub : A⊆T := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)),hA n hn⟩
  have hT (n) (hn : n∈T) := (Finset.mem_filter.mp hn).2
  have hV (n) (hn : n∈V) : 0<n/p ∧ p*(n/p)=n := by
    obtain ⟨ht,hd⟩:=Finset.mem_filter.mp hn
    have he := Nat.mul_div_cancel' hd
    have hpos := (hT n ht).1
    exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he;omega),he⟩
  have hi : I⊆T := by
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨ht,_⟩:=Finset.mem_filter.mp hm
    obtain ⟨hr,hs⟩:=Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_le_self m p).trans_lt (Finset.mem_range.mp hr)),(hV m hm).1,?_⟩
    intro q hq hd
    apply hs.2 q hq
    exact hd.trans ⟨p,(hV m hm).2.symm.trans (Nat.mul_comm _ _)⟩
  have hinj : Set.InjOn (fun i : ℕ => i/p) (V : Set ℕ) := by
    intro x hx y hy he
    exact ((hV x hx).2.symm.trans (congrArg (fun v:ℕ => p*v) he)).trans (hV y hy).2
  have hnon := fun n (hn:n∈T) (_:n∉I) => (W16_pos (hT _ hn).1).le
  have hv : (∑ n∈V,W16 n) ≤ atom16 p*(∑ n∈T,W16 n) := by
    calc
      _ = atom16 p*(∑ n∈I,W16 n) := by
        rw [show I = V.image (fun i => i/p) from rfl,Finset.sum_image hinj,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (congrArg W16 (hV n hn).2.symm).trans (W16_prime hp (hV n hn).1)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hi hnon) hc.le
  have hu : (∑ n∈T with ¬p ∣ n,W16 n)≤C := by
    apply b
    intro n hn
    obtain ⟨ht,hd⟩:=Finset.mem_filter.mp hn
    have hu:=hT n ht
    refine ⟨hu.1,fun q hq hdiv => ?_⟩
    exact (Finset.mem_insert.mp (hu.2 q hq hdiv)).resolve_left (by rintro rfl;exact hd hdiv)
  have he := Finset.sum_filter_add_sum_filter_not T (fun i => p ∣ i) W16
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=W16) hsub
    (fun n hn _ => (W16_pos (hT n hn).1).le)).trans
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  unfold V at hv
  linarith only [hv,hu,he]

theorem Bank16.add {U C} {p : ℕ} (b : Bank16 U C) (hp : 3≤p) :
    Bank16 (insert p U) (C*(p:ℚ)/(p-2:ℚ)) := by
  have hh : (3:ℚ)≤p := by exact_mod_cast hp
  have h0 : (0:ℚ)<p := by linarith
  have hd : (0:ℚ)<p-2 := by linarith
  by_cases h : Nat.Prime p
  · have he : atom16 p=2/(p:ℚ) := if_neg (by omega)
    have ht : 0<atom16 p := by rw [he];positivity
    have hh' : atom16 p<1 := by rw [he,div_lt_iff₀ h0];linarith
    have hb := b.peel h ht hh'
    rw [he,show C/(1-2/(p:ℚ))=C*p/(p-2:ℚ) by field_simp] at hb
    exact hb
  · intro A hA
    have hs : ∀ n∈A, smooth16 U n := by
      intro n hn
      obtain ⟨ht,hq⟩:=hA n hn
      exact ⟨ht,fun q hq' hd' => (Finset.mem_insert.mp (hq q hq' hd')).resolve_left
        (fun he => h (he ▸ hq'))⟩
    apply (b A hs).trans
    rw [le_div_iff₀ hd]
    linarith [b.nonneg]


/-! ### Smooth -/

def small16 (Y n : ℕ) := 0<n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p≤Y

theorem pair_bank16 {U C} (b : Bank16 U C) (k : ℕ) :
    Bank16 (insert (6*k+7) (insert (6*k+5) U)) (C*((6:ℚ)*k+7)/(6*k+3:ℚ)) := by
  have hb := (b.add (show 3≤6*k+5 by omega)).add (show 3≤6*k+7 by omega)
  push_cast at hb
  convert hb using 1
  have he1 : (6:ℚ)*k+7-2=6*k+5 := by ring
  have he2 : (6:ℚ)*k+5-2=6*k+3 := by ring
  rw [he1,he2]
  field_simp

theorem sixth_full16 {U : Finset ℕ} {k : ℕ}
    (h : ∀ p : ℕ, p.Prime → p≤6*k+1 → p∈U) (hp : 2∈U) (hq : 3∈U) :
    ∀ p : ℕ, p.Prime → p≤6*(k+1)+1 → p∈insert (6*k+7) (insert (6*k+5) U) := by
  intro p hpr hle
  rw [Finset.mem_insert,Finset.mem_insert]
  by_cases hh : p≤6*k+1
  · exact Or.inr (Or.inr (h p hpr hh))
  by_cases h2 : 2 ∣ p
  · have he : 2=p := (Nat.dvd_prime hpr).mp h2 |>.resolve_left (by decide)
    exact Or.inr (Or.inr (he ▸ hp))
  by_cases h3 : 3 ∣ p
  · have he : 3=p := (Nat.dvd_prime hpr).mp h3 |>.resolve_left (by decide)
    exact Or.inr (Or.inr (he ▸ hq))
  omega

theorem pair_cube16 {k C : ℚ} (hk : 0≤k) (hc : C^3≤14^3*k^2) :
    (C*(6*k+7)/(6*k+3))^3 ≤ 14^3*(k+1)^2 := by
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(6*k+7)^3)).trans
  nlinarith [sq_nonneg k,show 0≤k^3 by positivity]

theorem some_bank16 (k : ℕ) (hk : 1≤k) :
    ∃ U C, (∀ p : ℕ, p.Prime → p≤6*k+1 → p∈U) ∧ Bank16 U C ∧ C^3≤14^3*(k:ℚ)^2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have b2 : Bank16 (insert 2 ∅) 2 := by
      have h := Bank16.base.peel Nat.prime_two (by norm_num [atom16]) (by norm_num [atom16])
      norm_num [atom16] at h
      exact h
    have b3 := b2.add (by decide : 3≤(3:ℕ))
    have b7 := pair_bank16 b3 0
    norm_num at b7
    refine ⟨_,_,?_,b7,by norm_num⟩
    intro p hpr hle
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have h2 : 2 ∣ p → p=2 := fun hh => ((Nat.dvd_prime hpr).mp hh |>.resolve_left (by decide)).symm
    have := hpr.two_le
    omega
  | succ k hk ih =>
    obtain ⟨U,C,hU,hB,hC⟩:=ih
    refine ⟨_,_,?_,pair_bank16 hB k,?_⟩
    · exact sixth_full16 hU (hU 2 Nat.prime_two (by omega)) (hU 3 Nat.prime_three (by omega))
    · push_cast
      exact pair_cube16 (by positivity) hC

theorem smooth_mass16 (j : ℕ) {A : Finset ℕ} (h : ∀ n∈A, small16 (6*8^j+1) n) :
    (∑ n∈A, W16 n) ≤ 14*4^j := by
  obtain ⟨U,C,hU,hB,hC⟩:=some_bank16 (8^j) (Nat.pow_pos (by decide))
  have hs : ∀ n∈A,smooth16 U n := fun n hn =>
    ⟨(h n hn).1,fun p hp hd => hU p hp ((h n hn).2 p hp hd)⟩
  apply (hB A hs).trans
  have hc : C^3≤(14*4^j)^3 := by
    push_cast at hC
    rw [mul_pow,←pow_mul,mul_comm j,pow_mul]
    rw [←pow_mul,mul_comm j,pow_mul] at hC
    norm_num at hC ⊢
    exact hC
  by_contra! hgt
  exact hc.not_gt (pow_lt_pow_left₀ hgt (by positivity) (by decide))


/-! ### Ray -/

def Ray16 (L b n : ℕ) : Prop :=
  ∃ e : ℕ, 0<e ∧ ∃ p : ℕ, p.Prime ∧ 6*L+1<p ∧ p.Coprime b ∧ n=p^e*b

theorem geo16 {E : Finset ℕ} (hp : ∀ e∈E, 0<e) {Z : ℚ} (hz : 0<Z) :
    (∑ e∈E, (1/(Z+1))^e) ≤ 1/Z := by
  let z:=1/(Z+1)
  have hz0 : 0<z := by unfold z;positivity
  have hz1 : z<1 := by unfold z;rw [div_lt_iff₀ (by positivity)];linarith
  let m:=E.sup id + 1
  have hs : E⊆(Finset.range m).erase 0 :=
    fun i hi => Finset.mem_erase.mpr ⟨(hp i hi).ne',
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => z^e) hs
    (fun i _ _ => (pow_pos hz0 i).le)).trans
  have h0 : 0∈Finset.range m := Finset.mem_range.mpr (Nat.succ_pos _)
  have hh := geom_sum_mul z m
  rw [←Finset.add_sum_erase _ (fun i => z^i) h0,pow_zero] at hh
  apply (le_div_iff₀ hz).mpr
  have hx : z*(Z+1)=1 := div_mul_cancel₀ _ (by positivity : Z+1≠0)
  have hm:=congrArg (fun v:ℚ => v*(Z+1)) hh
  have hb:=congrArg (fun v:ℚ => v*(1+∑ i∈(Finset.range m).erase 0,z^i)) hx
  nlinarith only [hm,hb,mul_nonneg (pow_pos hz0 m).le (by linarith : 0≤Z+1)]

theorem ray_mass16 {A : Finset ℕ} {L b : ℕ} (hL : 0<L) (hb : 0<b)
    (hA : ∀ n∈A, Hit16 n) (h : ∀ n∈A, Ray16 L b n) :
    (∑ n∈A,W16 n)≤(1/(3*L:ℚ))*W16 b := by
  let e (n : ℕ) := if hn : n∈A then Classical.choose (h n hn) else 1
  have hs (n) (hn : n∈A) :
      0<e n ∧ ∃ p : ℕ, p.Prime ∧ 6*L+1<p ∧ p.Coprime b ∧ n=p^(e n)*b := by
    rw [show e n=Classical.choose (h n hn) by unfold e; rw [dif_pos hn]]
    exact Classical.choose_spec (h n hn)
  have hinj : Set.InjOn e (A : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨he',p,hp,_,hc,hpn⟩:=hs n hn
    obtain ⟨_,q,hq,_,hd,hqm⟩:=hs m hm
    rw [←he] at hqm
    have h1 : Hit16 (p^(e n)*b) := hpn ▸ hA n hn
    have h2 : Hit16 (q^(e n)*b) := hqm ▸ hA m hm
    have hpq := base_unique16 hb hp hq hc hd he' h1 h2
    exact hpn.trans (by rw [hpq,hqm.symm])
  let z:=1/(3*(L:ℚ)+1)
  have ht : 0<(3*L:ℚ) := by positivity
  have hz (i) (hi : i∈A.image e) : 0 < i := by
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hi
    exact (hs n hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (geo16 hz ht) (W16_pos hb).le)
  rw [Finset.sum_image hinj,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨_,p,hp,hl,_,he⟩:=hs n hn
  have hpp : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hp' : (6:ℚ)*L+2≤p := by exact_mod_cast hl
  have hl' : atom16 p≤z := by
    rw [atom16,if_neg (by omega : p≠2)]
    unfold z
    rw [div_le_div_iff₀ hpp (by positivity)]
    linarith
  have h0 : 0≤atom16 p := by rw [atom16,if_neg (by omega : p≠2)];positivity
  have hm := (W16_pp hp hb (e n)).trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0 hl' _) (W16_pos hb).le)
  rwa [←he] at hm


/-! ### Shell -/

theorem small16.dvd {Y b n : ℕ} (hn : small16 Y n) (hb : b ∣ n) : small16 Y b :=
  ⟨Nat.pos_of_dvd_of_pos hb hn.1,fun p hp hd => hn.2 p hp (hd.trans hb)⟩

theorem carve16 {L n : ℕ} (hn : 0<n) (hx : ¬small16 (6*L+1) n) :
    ∃ b ∈ n.divisors, Ray16 L b n := by
  have hh : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 6*L+1<p := by
    by_contra! h
    exact hx ⟨hn,h⟩
  obtain ⟨p,hp,hd,hg⟩:=hh
  have he:= Nat.ordProj_mul_ordCompl_eq_self n p
  refine ⟨n/p^(n.factorization p),Nat.mem_divisors.mpr
    ⟨⟨p^(n.factorization p),he.symm.trans (Nat.mul_comm _ _)⟩,hn.ne'⟩,
    n.factorization p,support_pos (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩),
    p,hp,hg,Nat.coprime_ordCompl hp hn.ne',he.symm⟩

theorem shell16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hu : ∀ n∈A, small16 (6*8^(j+1)+1) n) (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (56:ℚ)/3/2^j := by
  classical
  let L:ℕ:=8^j
  have hL : 0<L := Nat.pow_pos (by decide)
  let B:= A.biUnion (fun n => n.divisors)
  have hB (b) (hb : b∈B) : small16 (6*8^(j+1)+1) b := by
    obtain ⟨n,hn,hd⟩:=Finset.mem_biUnion.mp hb
    exact (hu n hn).dvd (Nat.mem_divisors.mp hd).1
  calc
    (∑ n∈A,W16 n) ≤ ∑ n∈A,∑ b∈B, if Ray16 L b n then W16 n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨b,hb,hr⟩:=carve16 (hA n hn).1 (hl n hn)
      have hbm : b∈B := Finset.mem_biUnion.mpr ⟨n,hn,hb⟩
      have hnon : ∀ x∈B, 0 ≤ if Ray16 L x n then W16 n else 0 := by
        intro x _
        split_ifs
        · exact (W16_pos (hA n hn).1).le
        · exact le_rfl
      have ht := Finset.single_le_sum hnon hbm
      rw [if_pos (show Ray16 L b n from hr)] at ht
      exact ht
    _ = ∑ b∈B, ∑ n∈A with Ray16 L b n, W16 n := by
      rw [Finset.sum_comm];simp only [Finset.sum_filter]
    _ ≤ ∑ b∈B, (1/(3*L:ℚ))*W16 b := by
      apply Finset.sum_le_sum
      intro b hb
      exact ray_mass16 hL (hB b hb).1
        (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ (1/(3*L:ℚ))*(14*4^(j+1)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (smooth_mass16 (j+1) hB) (by positivity)
    _ = (56:ℚ)/3/2^j := by
      unfold L;push_cast
      rw [pow_succ,show (8:ℚ)^j=4^j*2^j by rw [←mul_pow];norm_num]
      field_simp
      ring


/-! ### Mass -/

theorem window16 (d j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hu : ∀ n∈A, small16 (6*8^(j+d)+1) n) (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (112:ℚ)/3/2^j := by
  classical
  induction d generalizing j A with
  | zero =>
    have hh : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun n hn => hl n hn (hu n hn))
    rw [hh,Finset.sum_empty];positivity
  | succ d ih =>
    let P := small16 (6*8^(j+1)+1)
    have h1 := shell16 j (A:=A.filter P) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
      (fun n hn => (Finset.mem_filter.mp hn).2) (fun n hn => hl n (Finset.mem_filter.mp hn).1)
    have h2 := ih (j+1) (A:=A.filter (fun n => ¬P n)) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
      (fun n hn => by rw [show j+1+d=j+d.succ by omega];exact hu n (Finset.mem_filter.mp hn).1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    rw [←Finset.sum_filter_add_sum_filter_not A P]
    apply (add_le_add h1 h2).trans
    rw [pow_succ];field_simp
    norm_num

/-- The shell estimate holds simultaneously over all upper endpoints.
Neither exponents nor the number of distinct primes have been bounded. -/
theorem prime_tail16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (112:ℚ)/3/2^j := by
  refine window16 (A.sup id) j hA ?_ hl
  intro n hn
  refine ⟨(hA n hn).1,?_⟩
  intro p hp hd
  have hle : p≤A.sup id :=
    (Nat.le_of_dvd (hA n hn).1 hd).trans (Finset.le_sup (f:=id) hn)
  have he := (Nat.lt_two_pow_self (n:=j+A.sup id)).trans_le
    (Nat.pow_le_pow_left (by decide : 2≤8) _)
  omega

theorem weighted_mass16 {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n) :
    (∑ n∈A,W16 n) ≤ (154:ℚ)/3 := by
  classical
  let P:=small16 (6*8^0+1)
  have h1 := smooth_mass16 0 (A:=A.filter P) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 := prime_tail16 0 (A:=A.filter (fun n => ¬P n))
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  exact (add_le_add h1 h2).trans (by norm_num)

theorem reciprocal_le16 {n : ℕ} (hn : 0<n) : (1:ℚ)/n≤W16 n := by
  unfold W16
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

theorem multiplicity_tail16 (r : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, r≤J16 n) :
    (∑ n∈A, (1:ℚ)/n) ≤ (154:ℚ)/3/2^r := by
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  refine le_trans ?_ (weighted_mass16 hA)
  apply Finset.sum_le_sum
  intro n hn
  rw [div_mul_eq_mul_div,one_mul,W16]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hl n hn)) (by positivity)

/-- Effective tail using the old cap, included for comparison only. -/
theorem cap_tail16 (r : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hnd : ∀ n∈A, ¬∃ k : ℕ, n=2^k) (hl : ∀ n∈A, supportCap15 r<n) :
    (∑ n∈A, (1:ℚ)/n) ≤ (154:ℚ)/3/2^r := by
  apply multiplicity_tail16 r hA
  intro n hn
  have hneg : ¬n.primeFactors.card≤r := fun h => (hl n hn).not_ge
    (distinct_support_height15 (hA n hn).1 (hA n hn).2 (hnd n hn) h)
  have := J16_support n
  omega


/-! ### Height -/

theorem smooth_height16 {Y n : ℕ} (hn : small16 Y n) :
    n ≤ 2^(n.factorization 2) * Y^(J16 n) := by
  let a (p : ℕ) := if p=2 then n.factorization p else 0
  let b (p : ℕ) := if p=2 then 0 else n.factorization p
  have ha : (∑ p ∈ n.primeFactors,a p) ≤ n.factorization 2 := by
    unfold a
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  calc
    _ = ∏ p ∈ n.primeFactors,p^(n.factorization p) := (primeProduct15 hn.1).symm
    _ ≤ ∏ p ∈ n.primeFactors, 2^(a p)*Y^(b p) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨hpr,hd,_⟩:=Nat.mem_primeFactors.mp hp
      by_cases he : p=2
      · simp [a,b,he]
      · simp only [a,b,he,if_false,pow_zero,one_mul]
        exact Nat.pow_le_pow_left (hn.2 p hpr hd) _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)

def cutoff16 (j : ℕ) : ℕ := 2^(3*j*(j+2))

theorem smooth_deep16 {n j : ℕ} (hn : small16 (6*8^j+1) n)
    (hl : cutoff16 j<n) (hr : J16 n<j) : 2^(3*j) ∣ n := by
  suffices h : 3*j≤n.factorization 2 from (Nat.pow_dvd_pow 2 h).trans (Nat.ordProj_dvd n 2)
  by_contra! hh
  apply hl.not_ge
  calc
    _ ≤ _ := smooth_height16 hn
    _ ≤ 2^(3*j)*(8^(j+1))^j := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh.le)
      have hh' : 6*8^j+1 ≤ 8^(j+1) := by
        have ht : 0<8^j := Nat.pow_pos (by decide)
        rw [pow_succ];omega
      exact (Nat.pow_le_pow_left hh' _).trans (Nat.pow_le_pow_right (by positivity) hr.le)
    _ = cutoff16 j := by
      rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,cutoff16]
      congr 1
      ring

theorem deep_mass16 (j : ℕ) {A : Finset ℕ}
    (hA : ∀ n∈A, small16 (6*8^j+1) n) (hD : ∀ n∈A, 2^(3*j) ∣ n) :
    (∑ n∈A,(1:ℚ)/n) ≤ 14/2^j := by
  let f (n : ℕ) := n/2^(3*j)
  have he (n) (hn : n∈A) : 2^(3*j)*f n=n := Nat.mul_div_cancel' (hD n hn)
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro n hn m hm h
    exact ((he n hn).symm.trans (congrArg (fun u => 2^(3*j)*u) h)).trans (he m hm)
  have hf : ∀ b∈A.image f, small16 (6*8^j+1) b := by
    intro b hb
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
    exact (hA n hn).dvd (Nat.div_dvd_of_dvd (hD n hn))
  calc
    _ ≤ ∑ n∈A,W16 n := Finset.sum_le_sum (fun n hn => reciprocal_le16 (hA n hn).1)
    _ = ((1:ℚ)/2)^(3*j)*(∑ b∈A.image f,W16 b) := by
      rw [Finset.sum_image hi,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hb := (hf (f n) (Finset.mem_image_of_mem f hn)).1
      exact (congrArg W16 (he n hn).symm).trans
        ((W16_pp Nat.prime_two hb (3*j)).trans (by simp [atom16]))
    _ ≤ ((1:ℚ)/2)^(3*j)*(14*4^j) := mul_le_mul_of_nonneg_left (smooth_mass16 j hf) (by positivity)
    _ = 14/2^j := by
      rw [div_pow,one_pow,pow_mul,show (2:ℚ)^3=4*2 by norm_num,mul_pow]
      field_simp


/-! ### Uniform -/

theorem smooth_beyond16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hs : ∀ n∈A, small16 (6*8^j+1) n) (hl : ∀ n∈A, cutoff16 j<n) :
    (∑ n∈A,(1:ℚ)/n) ≤ (196:ℚ)/3/2^j := by
  classical
  let P := fun n => j≤J16 n
  have h1 := multiplicity_tail16 j (A:=A.filter P)
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 := deep_mass16 j (A:=A.filter (fun n => ¬P n))
    (fun n hn => hs n (Finset.mem_filter.mp hn).1) (fun n hn => smooth_deep16
      (hs n (Finset.mem_filter.mp hn).1) (hl n (Finset.mem_filter.mp hn).1)
      (lt_of_not_ge (Finset.mem_filter.mp hn).2))
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  apply (add_le_add h1 h2).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A uniform reciprocal tail with no support restriction. Applies to
the full solution set, including the powers of two. -/
theorem uniform_tail16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, cutoff16 j<n) :
    (∑ n∈A,(1:ℚ)/n) ≤ (308:ℚ)/3/2^j := by
  classical
  let P:=small16 (6*8^j+1)
  have h1 := smooth_beyond16 j (A:=A.filter P) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
    (fun n hn => (Finset.mem_filter.mp hn).2) (fun n hn => hl n (Finset.mem_filter.mp hn).1)
  have h2 := prime_tail16 j (A:=A.filter (fun n => ¬P n))
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h3 : (∑ n∈A with ¬P n, (1:ℚ)/n)≤(112:ℚ)/3/2^j := by
    refine le_trans ?_ h2
    exact Finset.sum_le_sum (fun n hn => reciprocal_le16 (hA n (Finset.mem_filter.mp hn).1).1)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  apply (add_le_add h1 h3).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A computable Cauchy modulus for the reciprocal sum. -/
theorem reciprocal_tail16 (k : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, 2^(3*(k+7)*(k+9))<n) :
    (∑ n∈A,(1:ℚ)/n) < 1/2^k := by
  refine (uniform_tail16 (k+7) hA hl).trans_lt ?_
  rw [pow_add,mul_comm ((2:ℚ)^k),←div_div]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- Explicit counting bound for all solutions up to X, without a support cutoff. -/
theorem count16 (j X : ℕ) (hx : cutoff16 j*2^j≤X) {A : Finset ℕ}
    (hA : ∀ n∈A, Hit16 n) (hu : ∀ n∈A,n≤X) : A.card * 2^j ≤ 104 * X := by
  let P := fun n => n≤cutoff16 j
  let B:=A.filter (fun n => ¬P n)
  have hb : (A.filter P).card ≤ cutoff16 j := by
    have hs : A.filter P ⊆ Finset.Icc 1 (cutoff16 j) := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(hA n (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
    simpa using Finset.card_le_card hs
  have hd := uniform_tail16 j (A:=B) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
    (fun n hn => lt_of_not_ge (Finset.mem_filter.mp hn).2)
  have hb' : (B.card:ℚ)≤X*(∑ n∈B,(1:ℚ)/n) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ ∈ B,(1:ℚ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have h : (0:ℚ)<n := by exact_mod_cast (hA n (Finset.mem_filter.mp hn).1).1
        rw [←mul_div_assoc,mul_one,one_le_div h]
        exact_mod_cast hu n (Finset.mem_filter.mp hn).1
  have hc : (B.card:ℚ)*2^j ≤ 103*X := by
    rw [←le_div_iff₀ (by positivity)]
    refine (hb'.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
    rw [←mul_div_assoc,mul_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hc' : B.card*2^j≤103*X := by exact_mod_cast hc
  rw [←Finset.card_filter_add_card_filter_not P,add_mul]
  exact (Nat.add_le_add ((Nat.mul_le_mul_right _ hb).trans hx) hc').trans (by omega)


/-! ## Dependency checks -/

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
#print axioms S_le_P
#print axioms L_pos
#print axioms E_prime_pow
#print axioms E_coprime_pos
#print axioms E_nonneg
#print axioms positive_of_totient
#print axioms odd_totient_strict
#print axioms odd_two_prime_strict
#print axioms S_geom
#print axioms H_coeff
#print axioms P_le_F
#print axioms SupportProd.mul
#print axioms SupportProd.pp
#print axioms support_pos
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms one_block6
#print axioms three_blocks6
#print axioms blocks14
#print axioms Xbounds15
#print axioms ubounds15
#print axioms satBounds15
#print axioms exactBounds15
#print axioms satNum15
#print axioms satInt15
#print axioms farInt15
#print axioms expr15
#print axioms exactInt15
#print axioms Cut15.tpos
#print axioms farTight15
#print axioms satTight15
#print axioms Cut15.hi
#print axioms Cut15.app
#print axioms Cut15.basic
#print axioms Cut15.near
#print axioms oneAdmiss15
#print axioms prodInt15
#print axioms joinInt15
#print axioms closeProd15
#print axioms Cut15.close
#print axioms lattice15
#print axioms Cut15.freeze
#print axioms memLocks15
#print axioms forceDen15
#print axioms Cut15.force
#print axioms tangent15
#print axioms Cut15.mid
#print axioms Cut15.midLe
#print axioms Cut15.gain
#print axioms bern15
#print axioms doubling15
#print axioms exchange_step15
#print axioms exchange15
#print axioms expCap_bound15
#print axioms ff_pos15
#print axioms ss_pos15
#print axioms ff_ge_ss15
#print axioms ff_erase15
#print axioms ss_erase15
#print axioms ratio_insert15
#print axioms ratio_piece15
#print axioms Cut15.double_ratio
#print axioms Cut15.large_gain
#print axioms Cut15.tiny
#print axioms smallRatio15
#print axioms bigScale15
#print axioms Cut15.alt
#print axioms totalRise15
#print axioms Cut15.multiple
#print axioms Cut15.singleton_slope
#print axioms Valid15.full
#print axioms Cut15.extractCore
#print axioms Core15.admiss
#print axioms top_basic15
#print axioms Core15.upper
#print axioms Core15.high_false
#print axioms Cut15.positive
#print axioms Cut15.safe
#print axioms Core15.local_ratio
#print axioms Core15.second
#print axioms emptyScale15
#print axioms buildScale15
#print axioms finishScale15
#print axioms Core15.bound
#print axioms outer_ge15
#print axioms Cut15.clean
#print axioms Valid15.blocks
#print axioms heights_valid15
#print axioms primeProduct15
#print axioms eq_to_normal15
#print axioms distinct_support_height15
#print axioms finite_distinct_support15
#print axioms finite_reduction15
#print axioms odd_support_height15
#print axioms J16_one
#print axioms W16_one
#print axioms W16_pos
#print axioms J16_prime
#print axioms W16_prime
#print axioms W16_pp
#print axioms J16_support
#print axioms coordinate_strict16
#print axioms remove16
#print axioms no_pair16
#print axioms base_unique16
#print axioms Bank16.base
#print axioms Bank16.nonneg
#print axioms Bank16.peel
#print axioms Bank16.add
#print axioms pair_bank16
#print axioms sixth_full16
#print axioms pair_cube16
#print axioms some_bank16
#print axioms smooth_mass16
#print axioms geo16
#print axioms ray_mass16
#print axioms small16.dvd
#print axioms carve16
#print axioms shell16
#print axioms window16
#print axioms prime_tail16
#print axioms weighted_mass16
#print axioms reciprocal_le16
#print axioms multiplicity_tail16
#print axioms cap_tail16
#print axioms smooth_height16
#print axioms smooth_deep16
#print axioms deep_mass16
#print axioms smooth_beyond16
#print axioms uniform_tail16
#print axioms reciprocal_tail16
#print axioms count16

end OeisA245212
