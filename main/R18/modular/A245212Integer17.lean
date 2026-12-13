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


theorem P_pp_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < P (p^e) := by
  rw [P_pp hp]
  have := hp.pos
  positivity


theorem S_block {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    S (p^(x+y+1)) = S (p^x) + (p:ℤ)^(x+1)*S (p^y) := by
  induction y with
  | zero => simp [S_step hp, show S 1 = 1 by simp [S]]
  | succ y ih =>
    rw [show x+y.succ+1=(x+y+1)+1 by omega, S_step hp (x+y+1), ih, S_step hp y,
      show x+y+1+1=(x+1)+(y+1) by omega, pow_add]
    ring


theorem S_double {p : ℕ} (hp : p.Prime) (t : ℕ) :
    S (p^(2*(2*t+1)+1)) = (1+(p:ℤ)^(2*t+2))*S (p^(2*t+1)) := by
  rw [show 2*(2*t+1)+1=2*t+1+(2*t+1)+1 by omega, S_block hp (2*t+1) (2*t+1)]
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


theorem p5_pos {b : ℕ} (hb : 0<b) : 0 < P b := (s5_pos hb).trans_le (S_le_P b)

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


theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)



/-! ## No integer-abundancy solution above one
Self-contained file; no prior module or numerical certificate required.
Main new results: no_triperfect17, nonintegral17, conjecture_integral17 and
common_shortfall17. This is NOT a proof of the unrestricted conjecture.

Original target quoted here for reference only, not assumed or proved:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

/-! ### Basic -/

def f17 (n : ℕ) : ℚ := (F n : ℚ)/(P n : ℚ)
def i17 (n : ℕ) : ℚ := (S n : ℚ)/(n : ℚ)
def r17 (u v n : ℕ) : ℚ := (f17 n)^u/(i17 n)^v
abbrev d17 := r17 4 3
abbrev g17 := r17 6 5
abbrev z17 := r17 2 1

theorem f17_pos {n : ℕ} (hn : 0<n) : 0<f17 n := by
  exact div_pos (by exact_mod_cast f5_pos hn) (by exact_mod_cast p5_pos hn)

theorem i17_one {n : ℕ} (hn : 0<n) : 1≤ i17 n := by
  rw [i17,one_le_div (by positivity)]
  exact_mod_cast sigma_base6 hn

theorem i17_pos {n : ℕ} (hn : 0<n) : 0< i17 n := zero_lt_one.trans_le (i17_one hn)

theorem r17_pos {n : ℕ} (u v : ℕ) (hn : 0<n) : 0<r17 u v n :=
  div_pos (pow_pos (f17_pos hn) _) (pow_pos (i17_pos hn) _)

theorem f17_mul {m n : ℕ} (hc : m.Coprime n) : f17 (m*n)=f17 m*f17 n := by
  rw [f17,F_mul hc,P_mul hc,Int.cast_mul,Int.cast_mul,f17,f17];ring

theorem i17_mul {m n : ℕ} (hc : m.Coprime n) : i17 (m*n)=i17 m*i17 n := by
  rw [i17,S_mul hc,Int.cast_mul,Nat.cast_mul,i17,i17];ring

theorem r17_mul {m n : ℕ} (hc : m.Coprime n) (u v : ℕ) :
    r17 u v (m*n)=r17 u v m*r17 u v n := by
  rw [r17,f17_mul hc,i17_mul hc,mul_pow,mul_pow,r17,r17];ring

theorem r17_one (u v : ℕ) : r17 u v 1=1 := by norm_num [r17,i17,f17,F,S,P]

theorem z17_min {n : ℕ} (hn : 0<n) : 1≤z17 n := by
  rw [z17,r17,one_le_div (pow_pos (i17_pos hn) _),pow_one,i17,f17,div_pow]
  have hp : (0:ℚ)<P n := by exact_mod_cast p5_pos hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((F n:ℚ)^2)]
  exact_mod_cast abundancy_square5 hn

theorem f17_solution {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) : f17 n<2 := by
  have h0 : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at h0
  rw [f17,div_lt_iff₀ (by exact_mod_cast p5_pos hn)]
  exact_mod_cast (by linarith only [h0,s5_pos hn] : F n<2*P n)

theorem f17_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    f17 (p^e)=(F (p^e):ℚ)/((p:ℚ)^e*(e+1:ℚ)) := by
  rw [f17,P_pp hp];push_cast;rfl

theorem i17_pp (p e : ℕ) : i17 (p^e)=(S (p^e):ℚ)/(p:ℚ)^e := by
  rw [i17,Nat.cast_pow]

theorem i17_lt {p : ℕ} (hp : p.Prime) (e : ℕ) : i17 (p^e)<p/(p-1:ℚ) := by
  have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hf : ((p:ℚ)-1)*S (p^e)=(p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
  rw [i17_pp,div_lt_div_iff₀ (by positivity) (by linarith)]
  rw [pow_succ] at hf
  linarith only [hf]

theorem i17_mono {p : ℕ} (hp : p.Prime) {e d : ℕ} (h : e≤d) :
    i17 (p^e) ≤ i17 (p^d) := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hde ih =>
    have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hs : (p:ℚ)*S (p^d)=S (p^(d+1))-1 := by
      have hg:=S_geom hp d
      rw [S_step hp];push_cast
      exact_mod_cast (by linarith only [hg] : (p:ℤ)*S (p^d)=S (p^d)+(p:ℤ)^(d+1)-1)
    apply ih.trans
    rw [i17_pp,i17_pp,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    linarith only [congrArg (fun w:ℚ=>w*p^d) hs,show (0:ℚ)<p^d by positivity]

theorem f17_mono {p : ℕ} (hp : p.Prime) {e d : ℕ} (h : e≤d) :
    f17 (p^e) ≤ f17 (p^d) := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hde ih =>
    have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hf : (p:ℤ)*F (p^d)+S (p^(d+1))=F (p^(d+1)) := by
      have hg:=L_pp hp d
      unfold L H at hg
      rw [S_step hp,F_step hp,P_pp hp]
      rw [P_pp hp] at hg
      push_cast;rw [pow_succ];linarith only [hg]
    have hl : F (p^d)≤((d:ℤ)+1)*S (p^d) := by
      clear ih hf hde
      induction d with
      | zero => norm_num [F,S,P]
      | succ d ih =>
        rw [F_step hp,S_step hp,P_pp hp]
        push_cast
        linarith only [ih,s5_pos (Nat.pow_pos hp.pos (n:=d))]
    have hx : ((d:ℤ)+2)*p*F (p^d) ≤ ((d:ℤ)+1)*F (p^(d+1)) := by
      have hh : (p:ℤ)*S (p^d)+1=S (p^(d+1)) := by
        rw [S_step hp]; linarith only [S_geom hp d]
      linarith only [mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg p),
        congrArg (fun w:ℤ => (d+1:ℤ)*w) hh,congrArg (fun w:ℤ => (d+1:ℤ)*w) hf,Int.natCast_nonneg d]
    have hq : ((d:ℚ)+2)*p*F (p^d) ≤ ((d:ℚ)+1)*F (p^(d+1)) := by exact_mod_cast hx
    apply ih.trans
    rw [f17_pp hp,f17_pp hp,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hq (show (0:ℚ)≤p^d by positivity)]


/-! ### Frame -/

structure Eq17 (k m : ℕ) : Prop where
  odd : Odd m
  solve : a (2^k*m)=(σ 1 (2^k*m):ℤ)
  triple : S (2^k*m) = 3*((2^k*m:ℕ):ℤ)

theorem Eq17.pos {k m : ℕ} (h : Eq17 k m) : 0<m := by
  have h':=Nat.odd_iff.mp h.odd;omega

theorem Eq17.sm {k m : ℕ} (h : Eq17 k m) :
    (2^(k+1)-1)*S m = 3*2^k*(m:ℤ) := by
  have hx:=h.triple
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two] at hx
  push_cast at hx
  linarith only [hx]

theorem Eq17.fm {k m : ℕ} (h : Eq17 k m) :
    (((k:ℤ)+1)*2^(k+1)-(2^(k+1)-1))*F m =
      2^k*(m:ℤ)*(2*((k:ℤ)+1)*m.divisors.card-3) := by
  have hx : D (2^k*m)=0:=sub_eq_zero.mpr h.solve
  have hc:=(Nat.coprime_two_left.mpr h.odd).pow_left k
  rw [D_eq (Nat.mul_pos (by positivity) h.pos),h.triple,P_mul hc,F_mul hc,P_pp Nat.prime_two,
    F_two,P] at hx
  push_cast at hx
  rw [pow_succ] at *
  linarith only [hx]

theorem Eq17.im {k m : ℕ} (h : Eq17 k m) :
    i17 m=3*2^k/(2^(k+1)-1) := by
  have hq : (2^(k+1)-1:ℚ)*S m=3*2^k*(m:ℚ) := by exact_mod_cast h.sm
  have hm:=h.pos
  have hp : (1:ℚ)<2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [i17,div_eq_div_iff (by positivity) (by linarith)]
  linarith only [hq]

theorem Eq17.ratio {k m : ℕ} (h : Eq17 k m) {u : ℕ} (hu : 0<u) (v : ℕ) :
    r17 u v m < (2/f17 (2^k))^u/(3*2^k/(2^(k+1)-1))^v := by
  have hh:=f17_solution (Nat.mul_pos (by positivity) h.pos) h.solve
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),mul_comm] at hh
  have hl:=(lt_div_iff₀ (f17_pos (Nat.pow_pos Nat.prime_two.pos (n:=k)))).mpr hh
  rw [r17,←h.im]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hl (f17_pos h.pos).le hu.ne') (pow_pos (i17_pos h.pos) _)

theorem Eq17.r0 {m : ℕ} (h : Eq17 0 m) : d17 m < 16/27 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num at hh
  exact hh

theorem Eq17.r1 {m : ℕ} (h : Eq17 1 m) : d17 m < 8192/10000 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.g1 {m : ℕ} (h : Eq17 1 m) : g17 m < 5243/10000 := by
  have hh:=h.ratio (by decide : 0<6) 5
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.r2 {m : ℕ} (h : Eq17 2 m) : d17 m < 7885/10000 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.z3 {m : ℕ} (h : Eq17 3 m) : z17 m < 10663/10000 := by
  have hh:=h.ratio (by decide : 0<2) 1
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.kmax {k m : ℕ} (h : Eq17 k m) : k<4 := by
  by_contra! hh
  rcases eq_or_lt_of_le hh with he|he
  · subst k
    have h4:=h.ratio (by decide : 0<2) 1
    rw [f17_pp Nat.prime_two,F_two] at h4
    exact (z17_min h.pos).not_gt (h4.trans_le (by norm_num))
  have hf : 5/3 ≤ f17 (2^k) := by
    apply le_trans _ (f17_mono Nat.prime_two (show 5≤k by omega))
    rw [f17_pp Nat.prime_two,F_two];norm_num
  have h2 : (1:ℚ)<2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hi : 3/2 ≤ i17 m := by
    rw [h.im,le_div_iff₀ (by linarith),pow_succ]
    linarith
  have hs:=f17_solution (Nat.mul_pos (by positivity) h.pos) h.solve
  have hm:=f17_pos h.pos
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _)] at hs
  have hf': f17 m<6/5 := by linarith only [hs,mul_le_mul_of_nonneg_right hf hm.le]
  have hz:=z17_min h.pos
  rw [z17,r17,one_le_div (pow_pos (i17_pos h.pos) _),pow_one] at hz
  have hl := pow_lt_pow_left₀ hf' hm.le (by decide : 2≠0)
  linarith only [hi,hz,hl]


/-! ### Affine -/

theorem local_formula17 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℚ)-1)*((e:ℚ)+1)*(f17 (p^e)-1)=(e:ℚ)+1-i17 (p^e) := by
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  have h1 : ((p:ℤ)-1)*F (p^e)+S (p^e)=((e:ℤ)+1)*(p:ℤ)^(e+1) := by
    have hg := L_pp hp e
    unfold L H at hg
    rw [P_pp hp] at hg
    rw [pow_succ];linarith only [hg]
  have h2 : ((p:ℚ)-1)*F (p^e)+S (p^e)=((e:ℚ)+1)*(p:ℚ)^(e+1) := by exact_mod_cast h1
  rw [f17_pp hp,i17_pp]
  rw [pow_succ] at h2
  field_simp
  linarith only [h2]

theorem affine17 {p e : ℕ} (hp : p.Prime) {r : ℚ} (hr : 1≤r)
    (h : r*p ≤ (e+1:ℚ)*(p-1:ℚ)) :
    1+(r-1)/r*(i17 (p^e)-1) ≤ f17 (p^e) := by
  have h1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hr0 : 0<r := by linarith
  have hi := (lt_div_iff₀ (by linarith : (0:ℚ)<p-1)).mp (i17_lt hp e)
  have hk : r*i17 (p^e) ≤ (e+1:ℚ) := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℚ)<p-1)
    linarith only [h,mul_le_mul_of_nonneg_left hi.le hr0.le]
  have hp0 : (0:ℚ)<((p:ℚ)-1)*((e:ℚ)+1) := by
    exact mul_pos (by linarith) (by positivity)
  have hw : (p-1:ℚ)*(i17 (p^e)-1) ≤ 1 := by linarith only [hi]
  field_simp
  apply le_of_mul_le_mul_left _ hp0
  linarith only [congrArg (fun x : ℚ => r*x) (local_formula17 hp e),hk,
    mul_le_mul_of_nonneg_left hw (show 0≤(r-1)*(e+1:ℚ) from mul_nonneg (by linarith) (by positivity))]

theorem weighted17 {n : ℕ} (hn : 0<n) (hf : 1+3/4*(i17 n-1)≤f17 n) :
    1≤d17 n := by
  have hi:=i17_one hn
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [d17,r17,one_le_div (pow_pos (i17_pos hn) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 4)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf
    positivity
  · rw [←h];linarith

theorem quartic17 {p e : ℕ} (hp : p.Prime) (hl : 3≤p) (he : 4≤e)
    (h : 5≤p ∨ 5≤e) : 1≤d17 (p^e) := by
  apply weighted17 (Nat.pow_pos hp.pos)
  have hp3 : (3:ℚ)≤p := by exact_mod_cast hl
  have he4 : (4:ℚ)≤e := by exact_mod_cast he
  have hm : 4*(p:ℚ) ≤ (e+1:ℚ)*(p-1:ℚ) := by
    rcases h with h|h
    · have hh : (5:ℚ)≤p := by exact_mod_cast h
      nlinarith
    · have hh : (5:ℚ)≤e := by exact_mod_cast h
      nlinarith
  simpa only [show (4:ℚ)-1=3 by norm_num] using (affine17 hp (by norm_num) hm)

theorem sextic17 {p e : ℕ} (hp : p.Prime) (hl : 3≤p) (he : 8≤e) :
    1≤g17 (p^e) := by
  have hp3 : (3:ℚ)≤p := by exact_mod_cast hl
  have he8 : (8:ℚ)≤e := by exact_mod_cast he
  have hf := affine17 (e:=e) hp (by norm_num : (1:ℚ)≤6) (by nlinarith)
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [g17,r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf
    positivity
  · rw [←h];linarith

theorem quartic_rough17 {p : ℕ} (hp : p.Prime) (hl : 11≤p) (e : ℕ) :
    9/10 ≤ d17 (p^e) := by
  have hn : 0<p^e := Nat.pow_pos hp.pos
  have h11 : (11:ℚ)≤p := by exact_mod_cast hl
  have hi : i17 (p^e)≤10/9 := (i17_lt hp e).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  have hz := z17_min hn
  rw [z17,r17,one_le_div (pow_pos (i17_pos hn) _),pow_one] at hz
  rw [d17,r17,le_div_iff₀ (pow_pos (i17_pos hn) _)]
  have hs:=pow_le_pow_left₀ (i17_pos hn).le hz 2
  linarith only [hs,mul_le_mul_of_nonneg_right hi (sq_nonneg (i17 (p^e)))]

theorem sextic_five17 {p : ℕ} (hp : p.Prime) (hl : 7≤p) : 85/100 ≤ g17 (p^5) := by
  have hn : 0<p^5 := Nat.pow_pos hp.pos
  have h7 : (7:ℚ)≤p := by exact_mod_cast hl
  have hi : i17 (p^5)≤7/6 := (i17_lt hp 5).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  have hf:=affine17 (e:=5) hp (by norm_num : (1:ℚ)≤4) (by norm_num;linarith)
  have hf' : 19/20*i17 (p^5)≤f17 (p^5) := by linarith only [hi,hf]
  have hd:=quartic17 (e:=5) hp (by omega) (by decide) (Or.inr le_rfl)
  rw [d17,r17,one_le_div (pow_pos (i17_pos hn) _)] at hd
  rw [g17,r17,le_div_iff₀ (pow_pos (i17_pos hn) _)]
  have hi0:=i17_pos hn
  have hs:=pow_le_pow_left₀ (by positivity) hf' 2
  have hm:=mul_le_mul hd hs (by positivity) (by positivity)
  linarith only [hm,show 0≤ i17 (p^5)^5 by positivity]


/-! ### Loss -/

theorem r17sat {p : ℕ} (hp : p.Prime) (u v : ℕ) {e d : ℕ} (hed : e≤d) :
    (f17 (p^e))^u/(p/(p-1:ℚ))^v ≤ r17 u v (p^d) := by
  have hf:=f17_pos (Nat.pow_pos hp.pos (n:=e))
  have hi:=i17_pos (Nat.pow_pos hp.pos (n:=d))
  have hj:=i17_lt hp d
  rw [r17]
  rw [div_le_div_iff₀ (pow_pos (hi.trans hj) _) (pow_pos hi _)]
  exact mul_le_mul (pow_le_pow_left₀ hf.le (f17_mono hp hed) u) (pow_le_pow_left₀ hi.le hj.le v)
    (pow_pos hi _).le (pow_pos (f17_pos (Nat.pow_pos hp.pos)) _).le

theorem parone17 {p : ℕ} (hp : p.Prime) (u v : ℕ) :
    r17 u v (p^1)=((1+2*p:ℚ)/(p*2:ℚ))^u/(((1+p:ℚ)/p)^v) := by
  have hs : S (p^1)=1+(p:ℤ) := by
    rw [S_step hp 0];norm_num [S]
  have hf : F (p^1)=1+2*(p:ℤ) := by
    rw [F_step hp 0,P_pp hp 1];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem partwo17 {p : ℕ} (hp : p.Prime) :
    r17 4 3 (p^2)=((1+2*p+3*p^2:ℚ)/(p^2*3:ℚ))^4/(((1+p+p^2:ℚ)/p^2)^3) := by
  have hs : S (p^2)=1+(p:ℤ)+p^2 := by
    rw [S_step hp 1,S_step hp 0];norm_num [S]
  have hf : F (p^2)=1+2*(p:ℤ)+3*p^2 := by
    rw [F_step hp 1,F_step hp 0,P_pp hp 1,P_pp hp 2];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem loss_one11 {p : ℕ} (hp : p.Prime) (hl : 11≤p) :
    92/100 ≤ r17 4 3 (p^1) := by
  have h : (11:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_one13 {p : ℕ} (hp : p.Prime) (hl : 13≤p) :
    931/1000 ≤ r17 4 3 (p^1) := by
  have h : (13:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_one17 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9459/10000 ≤ r17 4 3 (p^1) := by
  have h : (17:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_two5 {p : ℕ} (hp : p.Prime) (hl : 5≤p) :
    906/1000 ≤ r17 4 3 (p^2) := by
  have h : (5:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [partwo17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_two11 {p : ℕ} (hp : p.Prime) (hl : 11≤p) :
    962/1000 ≤ r17 4 3 (p^2) := by
  have h : (11:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [partwo17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_sx13 {p : ℕ} (hp : p.Prime) (hl : 13≤p) :
    85/100 ≤ r17 6 5 (p^1) := by
  have h : (13:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity



/-! ### Rate -/

theorem SF_zero17 (p : ℕ) : S (p^0)=1 ∧ F (p^0)=1 := by norm_num [S,F,P]

theorem ep3 : Nat.Prime 3 := by decide

theorem ep3_1 : S (3^1)=4 ∧ F (3^1)=7 := by
  have hi:=SF_zero17 3
  rw [S_step ep3 0,F_step ep3 0,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_2 : S (3^2)=13 ∧ F (3^2)=34 := by
  have hi:=ep3_1
  rw [S_step ep3 1,F_step ep3 1,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_3 : S (3^3)=40 ∧ F (3^3)=142 := by
  have hi:=ep3_2
  rw [S_step ep3 2,F_step ep3 2,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_4 : S (3^4)=121 ∧ F (3^4)=547 := by
  have hi:=ep3_3
  rw [S_step ep3 3,F_step ep3 3,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep5 : Nat.Prime 5 := by decide

theorem ep5_1 : S (5^1)=6 ∧ F (5^1)=11 := by
  have hi:=SF_zero17 5
  rw [S_step ep5 0,F_step ep5 0,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_2 : S (5^2)=31 ∧ F (5^2)=86 := by
  have hi:=ep5_1
  rw [S_step ep5 1,F_step ep5 1,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_3 : S (5^3)=156 ∧ F (5^3)=586 := by
  have hi:=ep5_2
  rw [S_step ep5 2,F_step ep5 2,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_4 : S (5^4)=781 ∧ F (5^4)=3711 := by
  have hi:=ep5_3
  rw [S_step ep5 3,F_step ep5 3,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_5 : S (5^5)=3906 ∧ F (5^5)=22461 := by
  have hi:=ep5_4
  rw [S_step ep5 4,F_step ep5 4,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_6 : S (5^6)=19531 ∧ F (5^6)=131836 := by
  have hi:=ep5_5
  rw [S_step ep5 5,F_step ep5 5,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep7 : Nat.Prime 7 := by decide

theorem ep7_1 : S (7^1)=8 ∧ F (7^1)=15 := by
  have hi:=SF_zero17 7
  rw [S_step ep7 0,F_step ep7 0,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_2 : S (7^2)=57 ∧ F (7^2)=162 := by
  have hi:=ep7_1
  rw [S_step ep7 1,F_step ep7 1,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_3 : S (7^3)=400 ∧ F (7^3)=1534 := by
  have hi:=ep7_2
  rw [S_step ep7 2,F_step ep7 2,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_4 : S (7^4)=2801 ∧ F (7^4)=13539 := by
  have hi:=ep7_3
  rw [S_step ep7 3,F_step ep7 3,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_5 : S (7^5)=19608 ∧ F (7^5)=114381 := by
  have hi:=ep7_4
  rw [S_step ep7 4,F_step ep7 4,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_6 : S (7^6)=137257 ∧ F (7^6)=937924 := by
  have hi:=ep7_5
  rw [S_step ep7 5,F_step ep7 5,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_7 : S (7^7)=960800 ∧ F (7^7)=7526268 := by
  have hi:=ep7_6
  rw [S_step ep7 6,F_step ep7 6,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_8 : S (7^8)=6725601 ∧ F (7^8)=59409477 := by
  have hi:=ep7_7
  rw [S_step ep7 7,F_step ep7 7,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_9 : S (7^9)=47079208 ∧ F (7^9)=462945547 := by
  have hi:=ep7_8
  rw [S_step ep7 8,F_step ep7 8,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_10 : S (7^10)=329554457 ∧ F (7^10)=3570173286 := by
  have hi:=ep7_9
  rw [S_step ep7 9,F_step ep7 9,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep31 : Nat.Prime 31 := by decide

theorem ep31_1 : S (31^1)=32 ∧ F (31^1)=63 := by
  have hi:=SF_zero17 31
  rw [S_step ep31 0,F_step ep31 0,hi.1,hi.2,P_pp ep31]
  norm_num

theorem ep31_2 : S (31^2)=993 ∧ F (31^2)=2946 := by
  have hi:=ep31_1
  rw [S_step ep31 1,F_step ep31 1,hi.1,hi.2,P_pp ep31]
  norm_num

theorem rate4_3_1 : 7815/10000≤r17 4 3 (3^1) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_1.1,ep3_1.2];norm_num

theorem rate4_3_2 : 834/1000≤r17 4 3 (3^2) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_2.1,ep3_2.2];norm_num

theorem rate6_3_2 : 634/1000≤r17 6 5 (3^2) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_2.1,ep3_2.2];norm_num

theorem rate4_3_4 : 998/1000≤r17 4 3 (3^4) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_4.1,ep3_4.2];norm_num

theorem rate4_5_1 : 8472/10000≤r17 4 3 (5^1) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_1.1,ep5_1.2];norm_num

theorem rate4_5_2 : 9067/10000≤r17 4 3 (5^2) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_2.1,ep5_2.2];norm_num

theorem rate4_5_3 : 9706/10000≤r17 4 3 (5^3) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_3.1,ep5_3.2];norm_num

theorem rate2_5_2 : 10603/10000≤r17 2 1 (5^2) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_2.1,ep5_2.2];norm_num

theorem gain4_5_5 {d : ℕ} (hd : 5≤d) : 1054/1000≤r17 4 3 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_5.2];norm_num

theorem gain4_5_6 {d : ℕ} (hd : 6≤d) : 108/100≤r17 4 3 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_6.2];norm_num

theorem gain2_5_4 {d : ℕ} (hd : 4≤d) : 11/10≤r17 2 1 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_4.2];norm_num

theorem gain2_31_2 {d : ℕ} (hd : 2≤d) : 101/100≤r17 2 1 (31^d) := by
  refine le_trans ?_ (r17sat ep31 _ _ hd)
  rw [f17_pp ep31,ep31_2.2];norm_num

theorem gain4_7_4 {d : ℕ} (hd : 4≤d) : 10187/10000≤r17 4 3 (7^d) := by
  refine le_trans ?_ (r17sat ep7 _ _ hd)
  rw [f17_pp ep7,ep7_4.2];norm_num

theorem gain4_7_10 {d : ℕ} (hd : 10≤d) : 1097/1000≤r17 4 3 (7^d) := by
  refine le_trans ?_ (r17sat ep7 _ _ hd)
  rw [f17_pp ep7,ep7_10.2];norm_num



/-! ### Block -/

def Part17 (n x : ℕ) := ∃ y : ℕ, x.Coprime y ∧ n=x*y

theorem Part17.refl (n : ℕ) : Part17 n n := ⟨1,by simp,by simp⟩

theorem Part17.trans {n x y : ℕ} (h : Part17 n x) (hh : Part17 x y) : Part17 n y := by
  obtain ⟨a,ha,rfl⟩:=h
  obtain ⟨b,hb,rfl⟩:=hh
  exact ⟨b*a,hb.mul_right (ha.of_dvd_left (dvd_mul_right _ _)),Nat.mul_assoc _ _ _⟩

theorem Part17.dvd {n x : ℕ} (h : Part17 n x) : x ∣ n := by
  obtain ⟨a,ha,rfl⟩:=h;exact dvd_mul_right _ _

theorem Part17.sd {n x : ℕ} (h : Part17 n x) : S x ∣ S n := by
  obtain ⟨a,ha,rfl⟩:=h;rw [S_mul ha];exact dvd_mul_right _ _

theorem Part17.fd {n x : ℕ} (h : Part17 n x) : F x ∣ F n := by
  obtain ⟨a,ha,rfl⟩:=h;rw [F_mul ha];exact dvd_mul_right _ _

theorem Part17.td {n p e : ℕ} (h : Part17 n (p^e)) (hp : p.Prime) : e+1 ∣ n.divisors.card := by
  obtain ⟨a,ha,rfl⟩:=h
  rw [ha.card_divisors_mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  exact dvd_mul_right _ _

theorem Part17.pd {n p e : ℕ} (h : Part17 n (p^e)) (he : 0<e) : p ∣ n :=
  (dvd_pow_self _ he.ne').trans h.dvd

structure Split17 (n p e b : ℕ) : Prop where
  pr : p.Prime
  pos : 0<b
  cop : p.Coprime b
  eq : n=p^e*b

theorem split17 {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    ∃ e b, Split17 n p e b :=
  ⟨_,_,hp,Nat.ordCompl_pos p hn.ne',Nat.coprime_ordCompl hp hn.ne',
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

theorem Split17.left {n p e b : ℕ} (h : Split17 n p e b) : Part17 n (p^e) :=
  ⟨b,h.cop.pow_left e,h.eq⟩

theorem Split17.right {n p e b : ℕ} (h : Split17 n p e b) : Part17 n b :=
  ⟨p^e,(h.cop.pow_left e).symm,h.eq.trans (Nat.mul_comm _ _)⟩

theorem Split17.clear {n p e b : ℕ} (h : Split17 n p e b) : ¬p∣b :=
  h.pr.coprime_iff_not_dvd.mp h.cop

theorem Split17.powpos {n p e b : ℕ} (h : Split17 n p e b) (hd : p ∣ n) : 0<e := by
  by_contra! h0
  rw [h.eq,show e=0 by omega,pow_zero,one_mul] at hd
  exact h.clear hd

theorem Split17.s {n p e b : ℕ} (h : Split17 n p e b) : S n=S (p^e)*S b := by
  rw [h.eq,S_mul (h.cop.pow_left _)]

theorem Split17.f {n p e b : ℕ} (h : Split17 n p e b) : F n=F (p^e)*F b := by
  rw [h.eq,F_mul (h.cop.pow_left _)]

theorem Split17.i {n p e b : ℕ} (h : Split17 n p e b) : i17 n=i17 (p^e)*i17 b := by
  rw [h.eq,i17_mul (h.cop.pow_left _)]

theorem Split17.r {n p e b : ℕ} (h : Split17 n p e b) (u v : ℕ) :
    r17 u v n=r17 u v (p^e)*r17 u v b := by
  rw [h.eq,r17_mul (h.cop.pow_left _) u v]

theorem Split17.d {n p e b : ℕ} (h : Split17 n p e b) :
    d17 n=d17 (p^e)*d17 b := h.r _ _

theorem Split17.from_prime {n p e b : ℕ} (h : Split17 n p e b) {q : ℕ} (hq : q.Prime)
    (hq' : q≠p) (hd : q∣n) : q∣b := by
  rw [h.eq] at hd
  exact (hq.dvd_mul.mp hd).resolve_left (fun hq0 =>
    hq' ((Nat.dvd_prime h.pr).mp (hq.dvd_of_dvd_pow hq0) |>.resolve_left hq.ne_one))

theorem pponeS17 {p : ℕ} (hp : p.Prime) : S (p^1)=1+(p:ℤ) := by
  rw [S_step hp 0];norm_num [S]

theorem pponeF17 {p : ℕ} (hp : p.Prime) : F (p^1)=1+2*(p:ℤ) := by
  rw [F_step hp 0,P_pp hp 1];norm_num [F,P];ring

theorem evenS17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ S (p^(2*t+1)) := even_iff_two_dvd.mp (S_odd_power hp ho t)

theorem evenF17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ F (p^(4*t+2)) := by
  have h:= (F_mod_two hp ho (2*t+1)).1
  rw [show 2*(2*t+1)=4*t+2 by omega] at h
  omega

theorem fourS17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (4:ℤ) ∣ S (p^(4*t+3)) := by
  have hh := S_double hp t
  rw [show 4*t+3=2*(2*t+1)+1 by omega,hh]
  have op : Odd (p:ℤ) := by rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  have he : (2:ℤ) ∣ 1+(p:ℤ)^(2*t+1+1) :=
    even_iff_two_dvd.mp (odd_one.add_odd op.pow)
  exact (show (2:ℤ)*2 ∣ _ from mul_dvd_mul he (evenS17 hp ho t))


/-! ### Budget -/

def Charge17 (u v : ℕ) (A B : ℚ) (n : ℕ) : Prop :=
  ∃ i j : ℕ, (2:ℤ)^i∣S n ∧ (2:ℤ)^j∣F n ∧ A^i * B^j ≤ r17 u v n

theorem charge_zero17 {u v n : ℕ} {A B : ℚ} (h : 1≤r17 u v n) : Charge17 u v A B n :=
  ⟨0,0,by simp,by simp,by simpa using h⟩

theorem charge_s17 {u v n i : ℕ} {A B : ℚ}
    (hd : (2:ℤ)^i∣S n) (h : A^i≤r17 u v n) : Charge17 u v A B n :=
  ⟨i,0,hd,by simp,by simpa using h⟩

theorem charge_f17 {u v n : ℕ} {A B : ℚ}
    (hd : (2:ℤ)∣F n) (h : B≤r17 u v n) : Charge17 u v A B n :=
  ⟨0,1,by simp,by simpa using hd,by simpa using h⟩

theorem combine_charge17 {u v n : ℕ} {A B : ℚ} (ha : 0<A) (hb : 0<B)
    (hn : 0<n) (localc : ∀ p e : ℕ, p.Prime → 0<e → Part17 n (p^e) → Charge17 u v A B (p^e)) :
    Charge17 u v A B n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact charge_zero17 (r17_one u v).ge
  | prime_pow p e hp he => exact localc p e hp he (Part17.refl _)
  | coprime x y hx hy hc ix iy =>
    have hx0 : 0<x := by omega
    have hy0 : 0<y := by omega
    have hpx : Part17 (x*y) x := ⟨_,hc,rfl⟩
    have hpy : Part17 (x*y) y := ⟨_,hc.symm,Nat.mul_comm _ _⟩
    obtain ⟨i,j,h1,h2,h3⟩:=ix hx0 (fun p e hp he hh => localc p e hp he (hpx.trans hh))
    obtain ⟨k,l,h4,h5,h6⟩:=iy hy0 (fun p e hp he hh => localc p e hp he (hpy.trans hh))
    refine ⟨i+k,j+l,?_,?_,?_⟩
    · rw [pow_add,S_mul hc];exact mul_dvd_mul h1 h4
    · rw [pow_add,F_mul hc];exact mul_dvd_mul h2 h5
    · rw [pow_add,pow_add,r17_mul hc]
      linarith only [mul_le_mul h3 h6 (by positivity) (r17_pos u v hx0).le]

theorem budget17 {u v n r s : ℕ} {A B : ℚ} (ha : 0<A) (ha1 : A≤1) (hb : 0<B) (hb1 : B≤1)
    (hs : ¬(2:ℤ)^(r+1) ∣ S n) (hf : ¬(2:ℤ)^(s+1) ∣ F n)
    (hc : Charge17 u v A B n) : A^r*B^s ≤ r17 u v n := by
  obtain ⟨i,j,h1,h2,h3⟩:=hc
  have hi : i≤r:=le_of_not_gt (fun h => hs ((pow_dvd_pow (2:ℤ) h).trans h1))
  have hj : j≤s:=le_of_not_gt (fun h => hf ((pow_dvd_pow (2:ℤ) h).trans h2))
  exact (mul_le_mul (pow_le_pow_of_le_one ha.le ha1 hi) (pow_le_pow_of_le_one hb.le hb1 hj)
    (by positivity) (by positivity)).trans h3

theorem odds17 {p : ℕ} (hp : p.Prime) (h : 3≤p) : Odd p :=
  hp.odd_of_ne_two (by omega)

def Large17 (t L : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣t → L≤p

def First17 (t : ℕ) (A : ℚ) : Prop :=
    ∀ p : ℕ, p.Prime → Part17 t (p^1) → A≤d17 (p^1) ∨
      ((4:ℤ)∣S (p^1) ∧ A^2≤d17 (p^1))

def AnyTwo17 (t : ℕ) := ∃ p : ℕ, p.Prime ∧ Part17 t (p^2)

theorem tail_budget17 {t : ℕ} {A B : ℚ} (ht : 0<t) (ha : 0<A) (hb : 0<B)
    (hL : Large17 t 11) (h1 : First17 t A)
    (h2 : B≤962/1000 ∨ ¬AnyTwo17 t) (h3 : A^2≤9/10 ∨ ¬(4:ℤ) ∣ S t) :
    Charge17 4 3 A B t := by
  apply combine_charge17 ha hb ht
  intro p e hp he hx
  have hl:=hL p hp (hx.pd he)
  have ho:=odds17 hp (by omega)
  rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|hh
  · rcases h1 p hp hx with h|⟨hs,h⟩
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using h)
    · exact charge_s17 (i:=2) (by simpa using hs) h
  · have h := h2.resolve_right (fun h => h ⟨p,hp,hx⟩)
    exact charge_f17 (evenF17 hp ho 0) (h.trans (loss_two11 hp hl))
  · have hm : (4:ℤ)∣S (p^3) := fourS17 hp ho 0
    have h := h3.resolve_right (fun h => h (hm.trans hx.sd))
    exact charge_s17 (i:=2) (by simpa using hm) (h.trans (quartic_rough17 hp hl 3))
  · exact charge_zero17 (quartic17 hp (by omega) hh (Or.inl (by omega)))

theorem normal17 {t : ℕ} (hL : Large17 t 11) : First17 t (931/1000) := by
  intro p hp hx
  have hl:=hL p hp (hx.pd (by omega))
  have ho:=Nat.odd_iff.mp (odds17 hp (by omega))
  by_cases h : 13≤p
  · exact Or.inl (loss_one13 hp h)
  exact Or.inr ⟨by rw [pponeS17 hp];omega,(by norm_num : (931/1000:ℚ)^2≤92/100).trans (loss_one11 hp hl)⟩

theorem boost17 {t : ℕ} (hL : Large17 t 11) (h13 : ¬(9:ℤ)∣F t) :
    First17 t (9459/10000) := by
  intro p hp hx
  have hl:=hL p hp (hx.pd (by omega))
  have ho:=Nat.odd_iff.mp (odds17 hp (by omega))
  by_cases h : 17≤p
  · exact Or.inl (loss_one17 hp h)
  have hp13 : p≠13 := by
    intro he
    apply h13
    exact dvd_trans (by rw [pponeF17 hp,he];norm_num) hx.fd
  exact Or.inr ⟨by rw [pponeS17 hp];omega,
    (by norm_num : (9459/10000:ℚ)^2≤92/100).trans (loss_one11 hp hl)⟩


/-! ### Residue -/

theorem odd_order17 {d h : ℕ} (hd : d=3 ∨ d=5) {x : ZMod d} (hh : Odd h)
    (hx : x^h=1) : x=1 := by
  have h4 : ∀ y : ZMod d, y=0 ∨ y^4=1 := by rcases hd with rfl|rfl <;> decide
  have h01 : (0 : ZMod d)≠1 := by rcases hd with rfl|rfl <;> decide
  obtain ⟨t,rfl⟩:=hh
  rcases h4 x with he|he
  · rw [he,zero_pow (by omega)] at hx;exact (h01 hx).elim
  have h2 : x^2=1 := by
    have hh:=congrArg (fun v:ZMod d => v^2) hx
    rw [←pow_mul,show (2*t+1)*2=4*t+2 by omega,pow_add,pow_mul,he,one_pow,one_mul,one_pow] at hh
    exact hh
  rwa [pow_succ,pow_mul,h2,one_pow,one_mul] at hx

theorem residue17 {p e d : ℕ} (hp : p.Prime) (hd : d=3 ∨ d=5) (he : Even e)
    (hs : (d:ℤ)∣S (p^e)) : (p:ℤ) ≡ 1 [ZMOD (d:ℤ)] := by
  have h0 : ((S (p^e):ℤ):ZMod d)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  have hg:=congrArg (fun v:ℤ => (v:ZMod d)) (S_geom hp e)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_one,Int.cast_natCast,h0,mul_zero] at hg
  have h1 := odd_order17 hd (he.add_one) (sub_eq_zero.mp hg.symm)
  rw [Int.modEq_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [h1]

theorem linear17 {p d : ℕ} (hp : p.Prime) (hr : (p:ℤ) ≡ 1 [ZMOD (d:ℤ)]) (e : ℕ) :
    S (p^e) ≡ ((e:ℤ)+1) [ZMOD (d:ℤ)] ∧
    2*F (p^e) ≡ ((e:ℤ)+1)*((e:ℤ)+2) [ZMOD (d:ℤ)] := by
  induction e with
  | zero => rw [(SF_zero17 p).1,(SF_zero17 p).2];norm_num
  | succ e ih =>
    have ht : (p:ℤ)^(e+1) ≡ 1 [ZMOD (d:ℤ)] := by simpa using hr.pow (e+1)
    constructor
    · rw [S_step hp];push_cast
      exact ih.1.add ht
    · rw [F_step hp,P_pp hp,mul_add];push_cast
      have hh:=ih.2.add ((Int.ModEq.refl (n:=(d:ℤ)) 2).mul
        (ht.mul (Int.ModEq.refl ((e:ℤ)+1+1))))
      convert hh using 1
      ring

theorem firstPower17 {p e d : ℕ} (hp : p.Prime) (hd : d=3 ∨ d=5) (he : Even e)
    (hs : (d:ℤ)∣S (p^e)) : d∣e+1 ∧ (d:ℤ)∣F (p^e) := by
  have h := linear17 hp (residue17 hp hd he hs) e
  have h1:=h.1.dvd_iff.mp hs
  have h2:=h.2.dvd_iff.mpr (dvd_mul_of_dvd_left h1 _)
  rcases hd with rfl|rfl <;> constructor <;> omega

theorem lift17 {p : ℕ} {a : ℤ} (ha : (p:ℤ)=1+3*a) (e : ℕ) :
    (p:ℤ)^e ≡ 1+3*a*e [ZMOD 9] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    apply (ih.mul (Int.ModEq.refl (p:ℤ))).trans
    rw [ha,Int.modEq_iff_dvd]
    exact ⟨-a*a*e,by push_cast;ring⟩

theorem quadratic17 {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (p:ℤ)=1+3*a) (e : ℕ) :
    2*S (p^e) ≡ ((e:ℤ)+1)*(2+3*a*e) [ZMOD 9] ∧
    2*F (p^e) ≡ ((e:ℤ)+1)*((e:ℤ)+2)*(1+2*a*e) [ZMOD 9] := by
  induction e with
  | zero => rw [(SF_zero17 p).1,(SF_zero17 p).2];norm_num
  | succ e ih =>
    have ht:=lift17 ha (e+1)
    constructor
    · rw [S_step hp,mul_add]
      apply (ih.1.add ((Int.ModEq.refl 2).mul ht)).trans
      rw [Int.modEq_iff_dvd];exact ⟨0,by push_cast;ring⟩
    · rw [F_step hp,P_pp hp,mul_add]
      apply (ih.2.add ((Int.ModEq.refl 2).mul (ht.mul (Int.ModEq.refl (((e+1:ℕ):ℤ)+1))))).trans
      rw [Int.modEq_iff_dvd];exact ⟨0,by push_cast;ring⟩

theorem secondPower17 {p e : ℕ} (hp : p.Prime) (he : Even e)
    (hs : (9:ℤ)∣S (p^e)) : (9:ℤ)∣F (p^e) := by
  have h3 : ((3:ℕ):ℤ)∣S (p^e) := by omega
  have h := (firstPower17 hp (Or.inl rfl) he h3).1
  have ht:=residue17 hp (Or.inl rfl) he h3
  obtain ⟨a,ha⟩:=ht.symm.dvd
  have hh:=quadratic17 hp (a:=a) (by push_cast at ha;omega) e
  have hs9:=hh.1.dvd_iff.mp (show (9:ℤ)∣2*S (p^e) by omega)
  have hx : (9:ℤ)∣((e:ℤ)+1)*(3*a*e) := by
    obtain ⟨x,hx⟩:=h
    have heq : (e:ℤ)+1=3*x := by exact_mod_cast hx
    exact ⟨x*a*e,by rw [heq];ring⟩
  rw [mul_add] at hs9
  have he9 : (9:ℤ)∣((e:ℤ)+1) := by omega
  have hf:=hh.2.dvd_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he9 _) _)
  omega


/-! ### Powers -/

theorem oddplus17 {p : ℕ} (hp : p.Prime) (e : ℕ) (he : Odd e) :
    1+(p:ℤ) ∣ S (p^e) := by
  obtain ⟨t,rfl⟩:=he
  induction t with
  | zero => exact ⟨1,by rw [show 2*0+1=(1:ℕ) by decide,pponeS17 hp];ring⟩
  | succ t ih =>
    rw [show 2*(t+1)+1=1+(2*t+1)+1 by omega,S_block hp 1 (2*t+1),pponeS17 hp]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

theorem oddEX17 {p : ℕ} (hp : p.Prime) (ho : Odd p) {e : ℕ}
    (hs : ¬(2:ℤ) ∣ S (p^e)) : Even e := by
  rcases Nat.even_or_odd e with he|⟨t,rfl⟩
  · exact he
  · exact (hs (evenS17 hp ho t)).elim

theorem firstAll17 {m d : ℕ} (hd : d=3 ∨ d=5) (hm : Odd m) (hs : ¬(2:ℤ) ∣ S m)
    (h : d∣σ 1 m) : d∣m.divisors.card ∧ (d:ℤ)∣F m := by
  have hpr : Nat.Prime d:=by rcases hd with rfl|rfl <;> decide
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm;omega
  | one => simp [hpr.ne_one] at h
  | prime_pow p e hp he =>
    have ho:=hm.of_dvd_nat (dvd_pow_self p he.ne')
    have ht:=firstPower17 hp hd (oddEX17 hp ho hs) (by exact_mod_cast h)
    exact ⟨ht.1.trans ((Part17.refl _).td hp),ht.2⟩
  | coprime x y hx hy hc ix iy =>
    obtain ⟨ox,oy⟩:=Nat.odd_mul.mp hm
    rw [S_mul hc] at hs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at h
    rw [hc.card_divisors_mul,F_mul hc]
    rcases hpr.dvd_mul.mp h with hh|hh
    · obtain ⟨ha,hb⟩:=ix ox (fun h => hs (dvd_mul_of_dvd_left h _)) hh
      exact ⟨dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_left hb _⟩
    · obtain ⟨ha,hb⟩:=iy oy (fun h => hs (dvd_mul_of_dvd_right h _)) hh
      exact ⟨dvd_mul_of_dvd_right ha _,dvd_mul_of_dvd_right hb _⟩

theorem nine17 {a b : ℕ} (h : 9∣a*b) : 9∣a ∨ 9∣b ∨ (3∣a ∧ 3∣b) := by
  have h1 : 3∣a*b := by omega
  rcases Nat.prime_three.dvd_mul.mp h1 with ⟨x,rfl⟩|⟨x,rfl⟩
  · have h2 : 3∣x*b := by rw [mul_assoc] at h;omega
    rcases Nat.prime_three.dvd_mul.mp h2 with h3|h3 <;> omega
  · have h2 : 3∣a*x := by rw [mul_left_comm] at h;omega
    rcases Nat.prime_three.dvd_mul.mp h2 with h3|h3 <;> omega

theorem secondAll17 {m : ℕ} (hm : Odd m) (hs : ¬(2:ℤ) ∣ S m)
    (h : 9∣σ 1 m) : (9:ℤ)∣F m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm;omega
  | one => norm_num at h
  | prime_pow p e hp he =>
    have ho:=hm.of_dvd_nat (dvd_pow_self p he.ne')
    exact secondPower17 hp (oddEX17 hp ho hs) (by exact_mod_cast h)
  | coprime x y hx hy hc ix iy =>
    obtain ⟨ox,oy⟩:=Nat.odd_mul.mp hm
    rw [S_mul hc] at hs
    have h1:=fun (hh : (2:ℤ)∣S x) => hs (dvd_mul_of_dvd_left hh _)
    have h2:=fun (hh : (2:ℤ)∣S y) => hs (dvd_mul_of_dvd_right hh _)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at h
    rw [F_mul hc]
    rcases nine17 h with hh|hh|⟨h3,h4⟩
    · exact dvd_mul_of_dvd_left (ix ox h1 hh) _
    · exact dvd_mul_of_dvd_right (iy oy h2 hh) _
    · exact mul_dvd_mul (firstAll17 (Or.inl rfl) ox h1 h3).2 (firstAll17 (Or.inl rfl) oy h2 h4).2

theorem dynS17 {k m : ℕ} (h : Eq17 k m) : ¬(2:ℤ)^(k+1)∣S m := by
  intro hs
  have hd := dvd_mul_of_dvd_right hs (2^(k+1)-1:ℤ)
  rw [h.sm,pow_succ] at hd
  have hh : (2:ℤ) ∣ 3*(m:ℤ) := by
    apply (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k≠0)).mp
    convert hd using 1
    ring
  have ho:=Nat.odd_iff.mp h.odd
  omega

theorem dynF17 {k m : ℕ} (h : Eq17 k m) : ¬(2:ℤ)^(k+1)∣F m := by
  intro hf
  have hd:=dvd_mul_of_dvd_right hf (((k:ℤ)+1)*2^(k+1)-(2^(k+1)-1))
  rw [h.fm,pow_succ,mul_assoc (2^k)] at hd
  have hh := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k≠0)).mp hd
  have ho : Odd (m:ℤ) := by rw [Int.odd_iff];have :=Nat.odd_iff.mp h.odd;omega
  have ht : Odd (2*((k:ℤ)+1)*m.divisors.card-3) := by
    rw [mul_assoc,Int.odd_iff];omega
  have hu:=Int.odd_iff.mp (ho.mul ht)
  omega

theorem strict_i17 {n : ℕ} (hn : 1<n) : 1< i17 n := by
  have h : (0:ℕ)<∑ d∈n.properDivisors,d :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩,by decide⟩
  have hs : n<σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [i17,one_lt_div (by positivity)]
  exact_mod_cast hs


/-! ### Outer -/

theorem Split17.ilow {n p e b : ℕ} (h : Split17 n p e b) {j : ℕ} (hl : j≤e) :
    i17 (p^j)≤ i17 n := by
  rw [h.i]
  exact (i17_mono h.pr hl).trans (le_mul_of_one_le_right
    (i17_pos (Nat.pow_pos h.pr.pos)).le (i17_one h.pos))

theorem pmin17 {p n : ℕ} (hn : 0<n) (hp : p.Prime) (hd : p∣n) : i17 (p^1)≤ i17 n := by
  obtain ⟨e,b,h⟩:=split17 hn hp
  exact h.ilow (h.powpos hd)

theorem twomin17 {n p q a b e d r : ℕ} (hx : Split17 n p e a) (hy : Split17 a q d b)
    {s : ℕ} (hr : r≤e) (hs : s≤d) : i17 (p^r)*i17 (q^s)≤ i17 n := by
  rw [hx.i]
  exact mul_le_mul (i17_mono hx.pr hr) (hy.ilow hs)
    (i17_pos (Nat.pow_pos hy.pr.pos)).le (i17_pos (Nat.pow_pos hx.pr.pos)).le

theorem cube_no17 {m : ℕ} (h : Eq17 3 m) : False := by
  have hm:=h.sm
  norm_num at hm
  have hi:=h.im
  norm_num at hi
  have hs : ¬(16:ℤ)∣S m:=dynS17 h
  have hp5 : 5∣m := by omega
  obtain ⟨b,x,h5⟩:=split17 h.pos ep5
  have hb:=h5.powpos hp5
  have he : Even b := by
    rcases Nat.even_or_odd b with he|he
    · exact he
    have hd := (oddplus17 ep5 b he).trans h5.left.sd
    have hp3 : 3∣m := by omega
    obtain ⟨a,y,h3⟩:=split17 h5.pos ep3
    have ha:=h3.powpos (h5.from_prime ep3 (by decide) hp3)
    have he1 : b=1 := by
      by_contra! hn
      have hi' := (twomin17 h5 h3 (show 2≤b by omega) ha).trans_eq hi
      rw [i17_pp,i17_pp,ep5_2.1,ep3_1.1] at hi'
      norm_num at hi'
    have he2 : a=1 := by
      by_contra! hn
      have hi' := (twomin17 h5 h3 hb (show 2≤a by omega)).trans_eq hi
      rw [i17_pp,i17_pp,ep5_1.1,ep3_2.1] at hi'
      norm_num at hi'
    subst b;subst a
    have hy : y=1 := by
      by_contra! hn
      have hy0:=h3.pos
      have ht:=strict_i17 (show 1<y by omega)
      rw [h5.i,h3.i,i17_pp,i17_pp,ep5_1.1,ep3_1.1] at hi
      norm_num at hi;linarith
    exfalso
    have h8 : (8:ℤ)∣F m := by
      have ht:=h.fm
      norm_num at ht
      have hh : (8:ℤ)∣49*F m := by rw [ht];ring_nf;omega
      omega
    rw [h5.f,h3.f,hy,ep5_1.2,ep3_1.2,show F 1=1 by norm_num [F,P]] at h8
    norm_num at h8
  have hc:=h.z3
  rw [z17,h5.r 2 1] at hc
  by_cases ht : 4≤b
  · have hh:=mul_le_mul (gain2_5_4 ht) (z17_min h5.pos) (by norm_num)
      (r17_pos 2 1 (Nat.pow_pos ep5.pos (n:=b))).le
    exact (hh.trans_lt hc).not_ge (by norm_num)
  have hb2 : b=2 := by obtain ⟨d,hd⟩:=he;omega
  subst b
  have h31 : 31∣m := by rw [h5.s,ep5_2.1] at hm;omega
  obtain ⟨c,y,h31s⟩:=split17 h5.pos ep31
  have hcp:=h31s.powpos (h5.from_prime ep31 (by decide) h31)
  have hc2 : 2≤c := by
    by_contra! hn
    have hh:=h31s.left.sd.trans h5.right.sd
    rw [show c=1 by omega,ep31_1.1] at hh
    omega
  rw [h31s.r 2 1] at hc
  have hi' := mul_le_mul (gain2_31_2 hc2) (z17_min h31s.pos) (by norm_num)
    (r17_pos 2 1 (Nat.pow_pos ep31.pos (n:=c))).le
  have hj := mul_le_mul rate2_5_2 hi' (by norm_num) (r17_pos 2 1 (Nat.pow_pos ep5.pos)).le
  exact (hj.trans_lt hc).not_ge (by norm_num)

theorem regular_one17 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0<e)
    (hs : ¬(2:ℤ)∣S (p^e)) (hf : ¬(2:ℤ)∣F (p^e)) : 4≤e := by
  have ht:=oddEX17 hp ho hs
  obtain ⟨t,ht⟩:=ht
  by_contra! hn
  exact hf (by rw [show e=2 by omega];exact evenF17 hp ho 0)

theorem gain3_low17 {a : ℕ} (ha : a=0 ∨ 4≤a) : 998/1000 ≤ d17 (3^a) := by
  rcases ha with rfl|h
  · rw [pow_zero,d17,r17_one];norm_num
  rcases eq_or_lt_of_le h with he|he
  · rw [←he];exact rate4_3_4
  exact (by norm_num : (998:ℚ)/1000 ≤ 1).trans (quartic17 ep3 le_rfl h (Or.inr he))

theorem zero_no17 {m : ℕ} (h : Eq17 0 m) : False := by
  have hs : ¬(2:ℤ)∣S m:=by simpa using dynS17 h
  have hf : ¬(2:ℤ)∣F m:=by simpa using dynF17 h
  obtain ⟨a,t,ht⟩:=split17 h.pos ep3
  have he : a=0 ∨ 4≤a:=by
    rcases Nat.eq_zero_or_pos a with h0|ha
    · exact Or.inl h0
    exact Or.inr (regular_one17 ep3 (by decide) ha
      (fun h1 => hs (h1.trans ht.left.sd)) (fun h1 => hf (h1.trans ht.left.fd)))
  have hR : Charge17 4 3 1 1 t := by
    apply combine_charge17 (by norm_num) (by norm_num) ht.pos
    intro p e hp hx hh
    have hd := (ht.right.trans hh)
    have ho := h.odd.of_dvd_nat (hd.pd hx)
    have h4 := regular_one17 hp ho hx (fun h1 => hs (h1.trans hd.sd)) (fun h1 => hf (h1.trans hd.fd))
    have h3 : p≠3 := by
      intro he
      exact ht.clear (he ▸ hh.pd hx)
    have hp2:=hp.two_le
    rw [Nat.odd_iff] at ho
    exact charge_zero17 (quartic17 hp (by omega) h4 (Or.inl (by omega)))
  obtain ⟨i,j,_,_,hl⟩:=hR
  simp only [one_pow,one_mul] at hl
  have hr:=h.r0
  rw [ht.d] at hr
  have hx:=mul_le_mul (gain3_low17 he) hl (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
  exact (hx.trans_lt hr).not_ge (by norm_num)


/-! ### OneHead -/

theorem Eq17.one_no5 {m : ℕ} (h : Eq17 1 m) : ¬Part17 m (5^1) := by
  rintro ⟨y,hc,hy⟩
  have hs:=h.sm
  have hf:=h.fm
  have ht : ¬(4:ℤ) ∣ S m := dynS17 h
  rw [hy,S_mul hc,ep5_1.1] at hs ht
  rw [hy,F_mul hc,ep5_1.2] at hf
  norm_num at hs hf ht
  have ho : Odd y:=h.odd.of_dvd_nat (by rw [hy];exact dvd_mul_left _ _)
  have hy0 : ¬(2:ℤ)∣S y := by omega
  have hd : 5∣σ 1 y := by exact_mod_cast (by omega : (5:ℤ)∣S y)
  obtain ⟨hq,hr⟩:=firstAll17 (Or.inr rfl) ho hy0 hd
  have hty : 5∣(5*y).divisors.card := by
    rw [pow_one] at hc
    rw [hc.card_divisors_mul]
    exact dvd_mul_of_dvd_right hq _
  obtain ⟨a,ha⟩:=hty
  obtain ⟨b,hb⟩:=hr
  rw [ha,hb] at hf
  push_cast at hf
  ring_nf at hf
  have he : 5 ∣ y := by omega
  rw [pow_one] at hc
  exact ep5.coprime_iff_not_dvd.mp hc he

theorem Eq17.one_avoid {m : ℕ} (h : Eq17 1 m) (h5 : ¬5∣m) : ¬5∣m.divisors.card := by
  rintro ⟨y,hy⟩
  have hf:=h.fm
  rw [hy] at hf
  norm_num at hf
  ring_nf at hf
  omega

theorem Eq17.one_min {m p : ℕ} (h : Eq17 1 m) (hp : p.Prime) (hx : Part17 m (p^1)) :
    13≤p := by
  have h2:=hp.two_le
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have nh : ¬(4:ℤ)∣S (p^1) := fun h4 => dynS17 h (h4.trans hx.sd)
  rw [pponeS17 hp] at nh
  have h5 : p≠5 := by rintro rfl;exact h.one_no5 hx
  have h9 : p≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  omega

theorem Eq17.one_charge {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 5) : Charge17 4 3 (931/1000) (906/1000) t := by
  apply combine_charge17 (by norm_num) (by norm_num) ht
  intro p e hp he hh
  have hd:=hc.trans hh
  have h5:=hl p hp (hh.pd he)
  have ho:=h.odd.of_dvd_nat (hd.pd he)
  rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|h4
  · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0)
      (by simpa using loss_one13 hp (h.one_min hp hd))
  · exact charge_f17 (evenF17 hp ho 0) (loss_two5 hp h5)
  · exact (dynS17 h ((fourS17 hp ho 0).trans hd.sd)).elim
  · exact charge_zero17 (quartic17 hp (by omega) h4 (Or.inl h5))

theorem Eq17.one_gain {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 5) {i j : ℕ}
    (hs : ¬(2:ℤ)^(i+1) ∣ S t) (hf : ¬(2:ℤ)^(j+1)∣F t) :
    (931/1000)^i*(906/1000)^j ≤ d17 t :=
  budget17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hf (h.one_charge ht hc hl)

theorem Eq17.one_pure {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 7) (h5 : ¬5∣m) (hf : ¬(2:ℤ)∣F t) :
    85/100 ≤ g17 t := by
  have hb : Charge17 6 5 (85/100) 1 t := by
    apply combine_charge17 (by norm_num) (by norm_num) ht
    intro p e hp he hh
    have hd:=hc.trans hh
    have h7:=hl p hp (hh.pd he)
    have ho:=h.odd.of_dvd_nat (hd.pd he)
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ 8≤e by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h8
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0)
        (by simpa using loss_sx13 hp (h.one_min hp hd))
    · exact (hf ((evenF17 hp ho 0).trans hh.fd)).elim
    · exact (dynS17 h ((fourS17 hp ho 0).trans hd.sd)).elim
    · exact (h.one_avoid h5 (hd.td hp)).elim
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 2)
        (by simpa using sextic_five17 hp h7)
    · exact (hf ((evenF17 hp ho 1).trans hh.fd)).elim
    · exact (dynS17 h ((fourS17 hp ho 1).trans hd.sd)).elim
    · exact charge_zero17 (sextic17 hp (by omega) h8)
  have hs : ¬(4:ℤ)∣S t:=fun hh => dynS17 h (hh.trans hc.sd)
  simpa using (budget17 (r:=1) (s:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs (by simpa using hf) hb)


/-! ### One -/

theorem Eq17.one_bad_four {m x t : ℕ} (h : Eq17 1 m) (h3 : Split17 m 3 2 x)
    (h5 : Split17 x 5 4 t) : False := by
  have hs:=h.sm
  rw [h3.s,h5.s,ep3_2.1,ep5_4.1] at hs
  norm_num at hs
  have p11 : Nat.Prime 11:=by decide
  have p13 : Nat.Prime 13:=by decide
  have h11 : 11∣t := h5.from_prime p11 (by decide) (h3.from_prime p11 (by decide) (by omega))
  have h13 : 13∣t := h5.from_prime p13 (by decide) (h3.from_prime p13 (by decide) (by omega))
  obtain ⟨d,y,ht⟩:=split17 h5.pos p11
  have hl:=i17_mono p11 (show 1≤d from ht.powpos h11)
  have hr:=pmin17 ht.pos p13 (ht.from_prime p13 (by decide) h13)
  have hty := mul_le_mul hl hr (i17_pos (Nat.pow_pos p13.pos)).le
    (i17_pos (Nat.pow_pos p11.pos)).le
  rw [←ht.i] at hty
  rw [i17_pp,i17_pp,pponeS17 p11,pponeS17 p13] at hty
  have hi:=h.im
  rw [h3.i,h5.i,i17_pp,i17_pp,ep3_2.1,ep5_4.1] at hi
  norm_num at hty hi;linarith

theorem Eq17.one_square {m x : ℕ} (h : Eq17 1 m) (h3 : Split17 m 3 2 x) : False := by
  have hf : ¬(4:ℤ)∣F m := dynF17 h
  have hs : ¬(4:ℤ)∣S m := dynS17 h
  have hfx : ¬(2:ℤ)∣F x := by rw [h3.f,ep3_2.2] at hf;omega
  have hL : Large17 x 5 := by
    intro p hp hd
    have h2:=hp.two_le
    have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
    have hh : p≠3 := fun he => h3.clear (he ▸ hd)
    omega
  by_cases h5m : 5∣m
  · obtain ⟨b,t,h5⟩:=split17 h3.pos ep5
    have h5p:=h5.powpos (h3.from_prime ep5 (by decide) h5m)
    have h5c:=h3.right.trans h5.left
    have htc:=h3.right.trans h5.right
    have hlt : Large17 t 5:=fun p hp hd => hL p hp (hd.trans h5.right.dvd)
    have hft : ¬(2:ℤ)∣F t :=fun hh => hfx (hh.trans h5.right.fd)
    have hr:=h.r1
    rw [h3.d,h5.d] at hr
    rcases (show b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ 6≤b by omega) with rfl|rfl|rfl|rfl|rfl|hb
    · exact h.one_no5 h5c
    · exact hfx ((evenF17 ep5 (by decide) 0).trans h5.left.fd)
    · exact hs ((fourS17 ep5 (by decide) 0).trans h5c.sd)
    · exact h.one_bad_four h3 h5
    · have hst : ¬(2:ℤ)∣S t := by rw [h3.s,h5.s,ep3_2.1,ep5_5.1] at hs;omega
      have hq:=h.one_gain (i:=0) (j:=0) h5.pos htc hlt (by simpa using hst) (by simpa using hft)
      have hq' := mul_le_mul (gain4_5_5 le_rfl) hq (by norm_num)
        (r17_pos 4 3 (Nat.pow_pos ep5.pos (n:=5))).le
      have hh:=mul_le_mul rate4_3_2 hq' (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
      exact (hh.trans_lt hr).not_ge (by norm_num)
    · have hst : ¬(4:ℤ)∣S t :=fun hh => hs (hh.trans htc.sd)
      have hq:=h.one_gain (i:=1) (j:=0) h5.pos htc hlt hst (by simpa using hft)
      have hq' := mul_le_mul (gain4_5_6 hb) hq (by norm_num)
        (r17_pos 4 3 (Nat.pow_pos ep5.pos (n:=b))).le
      have hh:=mul_le_mul rate4_3_2 hq' (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
      exact (hh.trans_lt hr).not_ge (by norm_num)
  · have hL' : Large17 x 7 := by
      intro p hp hd
      have hl:=hL p hp hd
      have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
      have hh : p≠5 := fun he => h5m (he ▸ hd.trans h3.right.dvd)
      omega
    have hq:=h.one_pure h3.pos h3.right hL' h5m hfx
    have hr:=h.g1
    rw [g17,h3.r 6 5] at hr
    have hh:=mul_le_mul rate6_3_2 hq (by norm_num) (r17_pos 6 5 (Nat.pow_pos ep3.pos)).le
    exact (hh.trans_lt hr).not_ge (by norm_num)

theorem one_no17 {m : ℕ} (h : Eq17 1 m) : False := by
  obtain ⟨a,t,h3⟩:=split17 h.pos ep3
  have hs : ¬(4:ℤ)∣S m := dynS17 h
  have hf : ¬(4:ℤ)∣F m := dynF17 h
  have he : Even a := by
    rcases Nat.even_or_odd a with he|he
    · exact he
    exact (hs ((oddplus17 ep3 a he).trans h3.left.sd)).elim
  have hL : Large17 t 5 := by
    intro p hp hd
    have h2:=hp.two_le
    have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
    have hh : p≠3 := fun he => h3.clear (he ▸ hd)
    omega
  by_cases ha : a=2
  · subst a;exact h.one_square h3
  have hh : a=0 ∨ 4≤a := by obtain ⟨q,hq⟩:=he;omega
  have hq:=h.one_gain (i:=1) (j:=1) h3.pos h3.right hL (fun hh => hs (hh.trans h3.right.sd))
    (fun hh => hf (hh.trans h3.right.fd))
  have hr:=h.r1
  rw [h3.d] at hr
  have hj:=mul_le_mul (gain3_low17 hh) hq (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
  exact (hj.trans_lt hr).not_ge (by norm_num)


/-! ### TwoHead -/

theorem Eq17.two_prefix {m : ℕ} (h : Eq17 2 m) :
    ∃ c x a y, Split17 m 7 c x ∧ Split17 x 3 a y ∧ 2≤c ∧ Even c ∧ a≤1 := by
  have hs:=h.sm
  norm_num at hs
  have h7d : 7∣m := by omega
  obtain ⟨c,x,h7⟩:=split17 h.pos ep7
  have hc:=h7.powpos h7d
  have he : Even c := by
    rcases Nat.even_or_odd c with he|he
    · exact he
    have h8 : (8:ℤ)∣S m := (oddplus17 ep7 c he).trans h7.left.sd
    exact (dynS17 h h8).elim
  have h2 : 2≤c:=by obtain ⟨u,hu⟩:=he;omega
  obtain ⟨a,y,h3⟩:=split17 h7.pos ep3
  refine ⟨c,x,a,y,h7,h3,h2,he,?_⟩
  have hi:=h.im
  norm_num at hi
  by_cases ha : 3≤a
  · have hi':=(twomin17 h7 h3 h2 ha).trans_eq hi
    rw [i17_pp,i17_pp,ep7_2.1,ep3_3.1] at hi'
    norm_num at hi'
  by_contra! hh
  have ha2 : a=2 := by omega
  subst a
  rw [h7.s,h3.s,ep3_2.1] at hs
  have p13 : Nat.Prime 13:=by decide
  have h13 : 13∣y := h3.from_prime p13 (by decide) (h7.from_prime p13 (by decide)
    (by ring_nf at hs;omega))
  have ht:=mul_le_mul (i17_mono ep3 (le_refl 2)) (pmin17 h3.pos p13 h13)
    (i17_pos (Nat.pow_pos p13.pos)).le (i17_pos (Nat.pow_pos ep3.pos)).le
  rw [←h3.i] at ht
  have hu:=mul_le_mul (i17_mono ep7 h2) ht (mul_nonneg (i17_pos (Nat.pow_pos ep3.pos)).le
    (i17_pos (Nat.pow_pos p13.pos)).le) (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←h7.i,hi,i17_pp,i17_pp,i17_pp,ep7_2.1,ep3_2.1,pponeS17 p13] at hu
  norm_num at hu

theorem Eq17.two_mod {m : ℕ} (h : Eq17 2 m) (ht : 3∣m.divisors.card) :
    (¬3∣m → ¬(9:ℤ)∣F m) ∧ (¬9∣m → ¬(27:ℤ)∣F m) := by
  obtain ⟨t,ht⟩:=ht
  have hf:=h.fm
  rw [ht] at hf
  norm_num at hf
  ring_nf at hf
  constructor
  · omega
  · intro hm hh
    have h3m : 3∣m := by omega
    obtain ⟨x,hx⟩:=h3m
    rw [hx] at hf hm hh
    push_cast at hf
    ring_nf at hf hh
    omega

theorem no9prefix17 {m c x a y : ℕ} (h7 : Split17 m 7 c x) (h3 : Split17 x 3 a y)
    (ha : a≤1) : ¬9∣m := by
  have hd : ¬9∣x := by
    have hc:=h3.clear
    rw [h3.eq]
    rcases (show a=0 ∨ a=1 by omega) with h|h <;> rw [h] <;> norm_num <;> omega
  have hcp : Nat.Coprime 9 (7^c) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 9 7)
  rw [h7.eq]
  exact fun hh => hd (hcp.dvd_mul_left.mp hh)

theorem AnyTwo17.up {x m : ℕ} (hh : AnyTwo17 x) (hc : Part17 m x) : 3∣m.divisors.card := by
  obtain ⟨p,hp,ht⟩:=hh
  exact (hc.trans ht).td hp

theorem AnyTwo17.even {x : ℕ} (hh : AnyTwo17 x) (ho : Odd x) : (2:ℤ)∣F x := by
  obtain ⟨p,hp,ht⟩:=hh
  exact (evenF17 hp (ho.of_dvd_nat (ht.pd (by decide))) 0).trans ht.fd

theorem AnyTwo17.lift {x m : ℕ} (hh : AnyTwo17 x) (hc : Part17 m x) : AnyTwo17 m := by
  obtain ⟨p,hp,ht⟩:=hh
  exact ⟨p,hp,hc.trans ht⟩

theorem Eq17.two_seven {m c x : ℕ} (h : Eq17 2 m)
    (h7 : Split17 m 7 c x) (hc : 2≤c) (he : Even c) (h9 : ¬9∣m) :
    4≤c ∧ (AnyTwo17 x → c=4 ∨ 10≤c) := by
  have h2 : c≠2 := by
    rintro rfl
    have hn:= (h.two_mod (h7.left.td ep7)).2 h9
    apply hn
    exact dvd_trans (by rw [ep7_2.2];norm_num) h7.left.fd
  obtain ⟨q,hq⟩:=he
  refine ⟨by omega,fun hh => ?_⟩
  have h8 : c≠8 := by
    rintro rfl
    have hn:= (h.two_mod (hh.up h7.right)).2 h9
    exact hn (dvd_trans (by rw [ep7_8.2];norm_num) h7.left.fd)
  have h6 : c≠6 := by
    intro h6
    have hx:=hh.even (h.odd.of_dvd_nat h7.right.dvd)
    have hn : ¬(8:ℤ)∣F m:=dynF17 h
    rw [h7.f,h6,ep7_6.2] at hn
    omega
  omega


/-! ### TwoThree -/

theorem large_eleven17 {t : ℕ} (ho : Odd t) (h3 : ¬3∣t) (h5 : ¬5∣t) (h7 : ¬7∣t) :
    Large17 t 11 := by
  intro p hp hd
  have hp2:=hp.two_le
  have hop:=Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have ne3 : p≠3 :=fun he => h3 (he ▸ hd)
  have ne5 : p≠5 :=fun he => h5 (he ▸ hd)
  have ne7 : p≠7 :=fun he => h7 (he ▸ hd)
  omega

theorem Eq17.two_three_four {m x y : ℕ} (h : Eq17 2 m)
    (h7 : Split17 m 7 4 x) (h3 : Split17 x 3 1 y)
    (ht : AnyTwo17 x) (h9 : ¬9∣m) : False := by
  have hs : ¬(8:ℤ)∣S m :=dynS17 h
  have hx:=h.sm
  rw [h7.s,h3.s,ep7_4.1,ep3_1.1] at hs hx
  have h3m : 3∣m:=(h7.right.trans h3.left).pd (by decide)
  norm_num at hs hx
  have hy : Odd y:=h.odd.of_dvd_nat (h7.right.trans h3.right).dvd
  have h9s : 9∣σ 1 y:=by exact_mod_cast (by omega : (9:ℤ)∣S y)
  have h9f:=secondAll17 hy (by omega) h9s
  have hf:=(h.two_mod (ht.up h7.right)).2 h9
  rw [h7.f,h3.f,ep7_4.2,ep3_1.2] at hf
  omega

theorem Eq17.two_three_large {m c x y : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : Split17 x 3 1 y) (hc : 4≤c) : Large17 y 11 := by
  apply large_eleven17 (h.odd.of_dvd_nat (h7.right.trans h3.right).dvd)
    h3.clear _ (fun hh => h7.clear (hh.trans h3.right.dvd))
  intro h5
  have ht:=mul_le_mul (i17_mono ep3 (le_refl 1)) (pmin17 h3.pos ep5 h5)
    (i17_pos (Nat.pow_pos ep5.pos)).le (i17_pos (Nat.pow_pos ep3.pos)).le
  rw [←h3.i] at ht
  have hu:=mul_le_mul (i17_mono ep7 (show 2≤c by omega)) ht
    (mul_nonneg (i17_pos (Nat.pow_pos ep3.pos)).le (i17_pos (Nat.pow_pos ep5.pos)).le)
    (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←h7.i,h.im,i17_pp,i17_pp,i17_pp,ep7_2.1,ep3_1.1,ep5_1.1] at hu
  norm_num at hu

theorem Eq17.two_three {m c x y : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : Split17 x 3 1 y) (hc : 4≤c) (hnt : AnyTwo17 x → c=4 ∨ 10≤c)
    (h9 : ¬9∣m) : False := by
  have hL:=h.two_three_large h7 h3 hc
  have hsx : ¬(8:ℤ)∣S x:=fun hh => dynS17 h (hh.trans h7.right.sd)
  rw [h3.s,ep3_1.1] at hsx
  have hsy : ¬(2:ℤ)∣S y:=by omega
  have hfy : ¬(8:ℤ)∣F y:=fun hh => dynF17 h (hh.trans (h7.right.trans h3.right).fd)
  have hr:=h.r2
  rw [h7.d,h3.d] at hr
  by_cases hh : AnyTwo17 x
  · have h10 : 10≤c := (hnt hh).resolve_left
      (fun h4 => by subst c;exact h.two_three_four h7 h3 hh h9)
    have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h3.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:= budget17 (r:=0) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using hsy) hfy hq
    have ht:=mul_le_mul rate4_3_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
    have hu:=mul_le_mul (gain4_7_10 h10) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)
  · have hq:=tail_budget17 (A:=931/1000) (B:=1) h3.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inr (fun ha => hh (ha.lift h3.right))) (Or.inl (by norm_num))
    have hx:=budget17 (r:=0) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using hsy) hfy hq
    have ht:=mul_le_mul rate4_3_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)


/-! ### TwoEnd -/

theorem Eq17.two_no_first {m x t : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 4 x)
    (h5 : Split17 x 5 1 t) (h3 : ¬3∣m) (ht : AnyTwo17 x) : First17 t 1 := by
  have hs:=h.sm
  rw [h7.s,h5.s,ep7_4.1,ep5_1.1] at hs
  norm_num at hs
  have hf:=(h.two_mod (ht.up h7.right)).1 h3
  rw [h7.f,h5.f,ep7_4.2,ep5_1.2] at hf
  have hst : ¬(3:ℤ)∣S t:=by omega
  have hft : ¬(3:ℤ)∣F t:=by omega
  intro p hp hx
  have hd : ¬3∣p:=fun hh =>h3 (hh.trans (((h7.right.trans h5.right).trans hx).pd (by decide)))
  have hs' : ¬(3:ℤ)∣S (p^1):=fun hh =>hst (hh.trans hx.sd)
  have hf' : ¬(3:ℤ)∣F (p^1):=fun hh =>hft (hh.trans hx.fd)
  rw [pponeS17 hp] at hs'
  rw [pponeF17 hp] at hf'
  have h0 : ∀ p : ℕ, 3∣p ∨ (3:ℤ)∣(1+p:ℤ) ∨ (3:ℤ)∣(1+2*p:ℤ) := by
    intro q
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with hq|hq|hq
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hq)
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  exact ((h0 p).elim hd (fun hh => hh.elim hs' hf')).elim

theorem Eq17.two_no_three {m c x : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : ¬3∣m) (hc : 4≤c) (hnt : AnyTwo17 x → c=4 ∨ 10≤c) : False := by
  obtain ⟨b,t,h5⟩:=split17 h7.pos ep5
  have htc:=h7.right.trans h5.right
  have hL:=large_eleven17 (h.odd.of_dvd_nat htc.dvd) (fun hh =>h3 (hh.trans htc.dvd))
    h5.clear (fun hh =>h7.clear (hh.trans h5.right.dvd))
  have hst : ¬(8:ℤ)∣S t:=fun hh =>dynS17 h (hh.trans htc.sd)
  have hft : ¬(8:ℤ)∣F t:=fun hh =>dynF17 h (hh.trans htc.fd)
  have hr:=h.r2
  rw [h7.d,h5.d] at hr
  rcases (show b=1 ∨ b=2 ∨ b=0 ∨ 3≤b by omega) with rfl|rfl|hb
  · have hst4 : ¬(4:ℤ)∣S t := by
      have hsx : ¬(8:ℤ)∣S x:=fun hh =>dynS17 h (hh.trans h7.right.sd)
      rw [h5.s,ep5_1.1] at hsx;omega
    by_cases hh : AnyTwo17 x
    · rcases hnt hh with h4|h10
      · subst c
        have hq:=tail_budget17 (A:=1) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
          hL (h.two_no_first h7 h5 h3 hh) (Or.inl le_rfl) (Or.inr hst4)
        have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hst4 hft hq
        have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
        have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
        exact (hu.trans_lt hr).not_ge (by norm_num)
      · have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
          hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
        have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hst4 hft hq
        have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
        have hu:=mul_le_mul (gain4_7_10 h10) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
        exact (hu.trans_lt hr).not_ge (by norm_num)
    · have hq:=tail_budget17 (A:=931/1000) (B:=1) h5.pos (by norm_num) (by norm_num)
        hL (normal17 hL) (Or.inr (fun ha => hh (ha.lift h5.right))) (Or.inl (by norm_num))
      have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hst4 hft hq
      have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
      have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
      exact (hu.trans_lt hr).not_ge (by norm_num)
  · have hft4 : ¬(4:ℤ)∣F t := by
      have hfx : ¬(8:ℤ)∣F x:=fun hh =>dynF17 h (hh.trans h7.right.fd)
      rw [h5.f,ep5_2.2] at hfx;omega
    have hf9:=(h.two_mod ((h7.right.trans h5.left).td ep5)).1 h3
    have hq:=tail_budget17 (A:=9459/10000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
      hL (boost17 hL (fun hh =>hf9 (hh.trans htc.fd))) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:=budget17 (r:=2) (s:=1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hst hft4 hq
    have ht:=mul_le_mul rate4_5_2 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)
  · have h5r : 9706/10000 ≤ d17 (5^b) := by
      rcases hb with rfl|hh
      · rw [pow_zero,d17,r17_one];norm_num
      rcases eq_or_lt_of_le hh with h3|h4
      · rw [←h3];exact rate4_5_3
      exact (by norm_num : (9706:ℚ)/10000≤1).trans (quartic17 ep5 (by decide) h4 (Or.inl le_rfl))
    have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:=budget17 (r:=2) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hst hft hq
    have ht:=mul_le_mul h5r hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)

theorem two_no17 {m : ℕ} (h : Eq17 2 m) : False := by
  obtain ⟨c,x,a,y,h7,h3,hc,he,ha⟩:=h.two_prefix
  have h9:=no9prefix17 h7 h3 ha
  obtain ⟨h4,hnt⟩:=h.two_seven h7 hc he h9
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · apply h.two_no_three h7 _ h4 hnt
    intro hd
    have hx:=h7.from_prime ep3 (by decide) hd
    have hpos:=h3.powpos hx
    omega
  · exact h.two_three h7 h3 h4 hnt h9


/-! ### All -/

/-- There is no triperfect solution of the OEIS equality. -/
theorem no_triperfect17 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    S n≠3*(n:ℤ) := by
  intro hs
  obtain ⟨k,m,hm,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  have h : Eq17 k m := ⟨hm,ha,hs⟩
  have hk:=h.kmax
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact zero_no17 h
  · exact one_no17 h
  · exact two_no17 h
  · exact cube_no17 h

/-- All solutions greater than one have nonintegral abundancy. -/
theorem nonintegral17 {n : ℕ} (hn : 1<n) (ha : a n=(σ 1 n:ℤ)) :
    ¬n∣σ 1 n := by
  rintro ⟨z,hz⟩
  have hh : S n=(z:ℤ)*n := by unfold S;rw [hz,Nat.cast_mul,mul_comm]
  have h3:=integral_ratio6 hn ha hh
  rw [h3] at hh
  exact no_triperfect17 (by omega) ha (by exact_mod_cast hh)

/-- The unchanged equivalence on the full integer-abundancy branch. -/
theorem conjecture_integral17 (n : ℕ) (hn : 0<n) (hd : n∣σ 1 n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha => ?_,sufficiency⟩
  have h : n=1 := by
    by_contra! h
    exact nonintegral17 (by omega) ha hd
  exact ⟨0,by simpa using h⟩

theorem paired_divisors17 {n d : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : d∣n) :
    ((d:ℤ)∣S n ↔ (d:ℤ)∣F n) := by
  have h0 : D n=0:=sub_eq_zero.mpr ha
  rw [D_eq hn] at h0
  have hp : (d:ℤ)∣2*P n:=dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (by exact_mod_cast hd : (d:ℤ)∣(n:ℤ)) _) _
  constructor
  · intro hs
    rw [show F n=2*P n-S n by linarith];exact dvd_sub hp hs
  · intro hf
    rw [show S n=2*P n-F n by linarith];exact dvd_sub hp hf

theorem missed_block17 {n s : ℕ} (hn : 0<n) (hd : ¬n∣s) :
    ∃ p e : ℕ, p.Prime ∧ 0<e ∧ Part17 n (p^e) ∧ ¬p^e∣s := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hd (one_dvd _)).elim
  | prime_pow p e hp he => exact ⟨p,e,hp,he,Part17.refl _,hd⟩
  | coprime x y hx hy hc ix iy =>
    by_cases h : x∣s
    · have h' : ¬y∣s:=fun hh =>hd (hc.mul_dvd_of_dvd_of_dvd h hh)
      obtain ⟨p,e,hp,he,ht,hq⟩:=iy (by omega) h'
      exact ⟨p,e,hp,he,(show Part17 (x*y) y from ⟨_,hc.symm,Nat.mul_comm _ _⟩).trans ht,hq⟩
    · obtain ⟨p,e,hp,he,ht,hq⟩:=ix (by omega) h
      exact ⟨p,e,hp,he,(show Part17 (x*y) x from ⟨_,hc,rfl⟩).trans ht,hq⟩

/-- At least one prime-power block of a solution is not supplied in full
by either sum. At all lower powers the two divisibility tests agree. -/
theorem common_shortfall17 {n : ℕ} (hn : 1<n) (ha : a n=(σ 1 n:ℤ)) :
    ∃ p e : ℕ, p.Prime ∧ 0<e ∧ Part17 n (p^e) ∧ ¬(p:ℤ)^e∣S n ∧ ¬(p:ℤ)^e∣F n ∧
      ∀ i : ℕ, i≤e → ((p:ℤ)^i∣S n ↔ (p:ℤ)^i∣F n) := by
  obtain ⟨p,e,hp,he,hx,hh⟩:=missed_block17 (by omega : 0<n) (nonintegral17 hn ha)
  have hall (i : ℕ) (hi : i≤e) : ((p:ℤ)^i∣S n ↔ (p:ℤ)^i∣F n) := by
    have ht:=paired_divisors17 (by omega) ha ((Nat.pow_dvd_pow p hi).trans hx.dvd)
    rw [Nat.cast_pow] at ht
    exact ht
  have hs : ¬(p:ℤ)^e∣S n := fun ht => hh (by exact_mod_cast ht)
  exact ⟨p,e,hp,he,hx,hs,mt (hall e le_rfl).mpr hs,hall⟩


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
#print axioms P_pp_pos
#print axioms S_block
#print axioms S_double
#print axioms S_even_power
#print axioms S_odd_power
#print axioms F_mod_two
#print axioms p5_pos
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms solution_abundancy5
#print axioms tau_floor6
#print axioms layer_loss6
#print axioms slack_identity6
#print axioms abundance_cut6
#print axioms support_cut6
#print axioms solution_band6
#print axioms conjecture_nonabundant6
#print axioms integral_ratio6
#print axioms sigma_base6
#print axioms f17_pos
#print axioms i17_one
#print axioms i17_pos
#print axioms r17_pos
#print axioms f17_mul
#print axioms i17_mul
#print axioms r17_mul
#print axioms r17_one
#print axioms z17_min
#print axioms f17_solution
#print axioms f17_pp
#print axioms i17_pp
#print axioms i17_lt
#print axioms i17_mono
#print axioms f17_mono
#print axioms Eq17.pos
#print axioms Eq17.sm
#print axioms Eq17.fm
#print axioms Eq17.im
#print axioms Eq17.ratio
#print axioms Eq17.r0
#print axioms Eq17.r1
#print axioms Eq17.g1
#print axioms Eq17.r2
#print axioms Eq17.z3
#print axioms Eq17.kmax
#print axioms local_formula17
#print axioms affine17
#print axioms weighted17
#print axioms quartic17
#print axioms sextic17
#print axioms quartic_rough17
#print axioms sextic_five17
#print axioms r17sat
#print axioms parone17
#print axioms partwo17
#print axioms loss_one11
#print axioms loss_one13
#print axioms loss_one17
#print axioms loss_two5
#print axioms loss_two11
#print axioms loss_sx13
#print axioms SF_zero17
#print axioms ep3
#print axioms ep3_1
#print axioms ep3_2
#print axioms ep3_3
#print axioms ep3_4
#print axioms ep5
#print axioms ep5_1
#print axioms ep5_2
#print axioms ep5_3
#print axioms ep5_4
#print axioms ep5_5
#print axioms ep5_6
#print axioms ep7
#print axioms ep7_1
#print axioms ep7_2
#print axioms ep7_3
#print axioms ep7_4
#print axioms ep7_5
#print axioms ep7_6
#print axioms ep7_7
#print axioms ep7_8
#print axioms ep7_9
#print axioms ep7_10
#print axioms ep31
#print axioms ep31_1
#print axioms ep31_2
#print axioms rate4_3_1
#print axioms rate4_3_2
#print axioms rate6_3_2
#print axioms rate4_3_4
#print axioms rate4_5_1
#print axioms rate4_5_2
#print axioms rate4_5_3
#print axioms rate2_5_2
#print axioms gain4_5_5
#print axioms gain4_5_6
#print axioms gain2_5_4
#print axioms gain2_31_2
#print axioms gain4_7_4
#print axioms gain4_7_10
#print axioms Part17.refl
#print axioms Part17.trans
#print axioms Part17.dvd
#print axioms Part17.sd
#print axioms Part17.fd
#print axioms Part17.td
#print axioms Part17.pd
#print axioms split17
#print axioms Split17.left
#print axioms Split17.right
#print axioms Split17.clear
#print axioms Split17.powpos
#print axioms Split17.s
#print axioms Split17.f
#print axioms Split17.i
#print axioms Split17.r
#print axioms Split17.d
#print axioms Split17.from_prime
#print axioms pponeS17
#print axioms pponeF17
#print axioms evenS17
#print axioms evenF17
#print axioms fourS17
#print axioms charge_zero17
#print axioms charge_s17
#print axioms charge_f17
#print axioms combine_charge17
#print axioms budget17
#print axioms odds17
#print axioms tail_budget17
#print axioms normal17
#print axioms boost17
#print axioms odd_order17
#print axioms residue17
#print axioms linear17
#print axioms firstPower17
#print axioms lift17
#print axioms quadratic17
#print axioms secondPower17
#print axioms oddplus17
#print axioms oddEX17
#print axioms firstAll17
#print axioms nine17
#print axioms secondAll17
#print axioms dynS17
#print axioms dynF17
#print axioms strict_i17
#print axioms Split17.ilow
#print axioms pmin17
#print axioms twomin17
#print axioms cube_no17
#print axioms regular_one17
#print axioms gain3_low17
#print axioms zero_no17
#print axioms Eq17.one_no5
#print axioms Eq17.one_avoid
#print axioms Eq17.one_min
#print axioms Eq17.one_charge
#print axioms Eq17.one_gain
#print axioms Eq17.one_pure
#print axioms Eq17.one_bad_four
#print axioms Eq17.one_square
#print axioms one_no17
#print axioms Eq17.two_prefix
#print axioms Eq17.two_mod
#print axioms no9prefix17
#print axioms AnyTwo17.up
#print axioms AnyTwo17.even
#print axioms AnyTwo17.lift
#print axioms Eq17.two_seven
#print axioms large_eleven17
#print axioms Eq17.two_three_four
#print axioms Eq17.two_three_large
#print axioms Eq17.two_three
#print axioms Eq17.two_no_first
#print axioms Eq17.two_no_three
#print axioms two_no17
#print axioms no_triperfect17
#print axioms nonintegral17
#print axioms conjecture_integral17
#print axioms paired_divisors17
#print axioms missed_block17
#print axioms common_shortfall17

end OeisA245212
