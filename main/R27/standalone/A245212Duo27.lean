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



/-! ## Common content, odd prime-power shortfalls and dyadic denominators
Self-contained file. Does not settle all cases of the unrestricted conjecture.
Key statements: Hit18.missS, Hit18.index, Index18.fullS, Index18.doubleGap,
Hit18.heavy, Hit18.dichotomy, Hit18.firstOdd, Hit18.lower, Hit18.half.
-/

/-! ### Base -/

/-- A hypothetical non-dyadic solution, expressed on its actual odd part. -/
structure Hit18 (k m : ℕ) : Prop where
  odd : Odd m
  big : 1<m
  eq : a (2^k*m)=(σ 1 (2^k*m):ℤ)

theorem Hit18.pos {k m : ℕ} (h : Hit18 k m) : 0<m := by have := h.big;omega

theorem Hit18.full {k m : ℕ} (h : Hit18 k m) : 0<2^k*m :=
  Nat.mul_pos (by positivity) h.pos

theorem Hit18.fm {k m : ℕ} (h : Hit18 k m) : f17 (2^k)*f17 m<2 := by
  have ht:=f17_solution h.full h.eq
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _)] at ht
  exact ht

theorem Hit18.im {k m : ℕ} (h : Hit18 k m) {r : ℕ} (hr : r≤k) :
    i17 m < (2/f17 (2^r))^2 := by
  have ht := (mul_le_mul_of_nonneg_right (f17_mono Nat.prime_two hr) (f17_pos h.pos).le).trans_lt h.fm
  have hz:=z17_min h.pos
  rw [z17,r17,one_le_div (pow_pos (i17_pos h.pos) _),pow_one] at hz
  rw [mul_comm] at ht
  exact hz.trans_lt (pow_lt_pow_left₀
    ((lt_div_iff₀ (f17_pos (by positivity))).mpr ht) (f17_pos h.pos).le (by decide))

theorem Hit18.small {k m : ℕ} (h : Hit18 k m) (hk : 2≤k) : i17 m<2 := by
  refine (h.im hk).trans_le ?_
  rw [f17_pp Nat.prime_two,F_two];norm_num

/-- Even after removing *all* twos, the odd part cannot be multiperfect. -/
theorem Hit18.missS {k m : ℕ} (h : Hit18 k m) : ¬m∣σ 1 m := by
  rcases Nat.eq_zero_or_pos k with h0|hk
  · subst k;exact nonintegral17 h.big (by simpa using h.eq)
  rintro ⟨z,hz⟩
  have hs : i17 m=(z:ℚ) := by
    rw [i17,S,hz,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    have := h.pos;field_simp
  have hl : 1<z := by exact_mod_cast ((strict_i17 h.big).trans_eq hs)
  rcases eq_or_lt_of_le (show 1≤k by omega) with ht|ht
  · subst k
    have hh:=h.im (le_refl 1)
    rw [hs,f17_pp Nat.prime_two,F_two] at hh
    have hl' : (z:ℚ)<3 := hh.trans_le (by norm_num)
    have hl2 : z<3 := by exact_mod_cast hl'
    have hsz : S m=(m:ℤ)*2 := by rw [S,hz,show z=2 by omega];push_cast;rfl
    apply no_triperfect17 h.full h.eq
    rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,hsz]
    push_cast;ring
  · have := h.small ht
    rw [hs] at this
    have : z<2 := by exact_mod_cast this
    omega

theorem conjecture_odd_multiplicative18 (k : ℕ) {m : ℕ} (hm : Odd m)
    (hs : m∣σ 1 m) : a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t : ℕ, 2^k*m=2^t := by
  refine ⟨fun ha => ?_,sufficiency⟩
  have he : m=1 := by
    by_contra! h
    have hh:=Nat.odd_iff.mp hm
    exact Hit18.missS (k:=k) ⟨hm,by omega,ha⟩ hs
  exact ⟨k,by rw [he,mul_one]⟩


/-! ### Ray -/

/-- Local factors of the dyadic part. -/
def M18 (k : ℕ) := 2^(k+1)-1
def E18 (k : ℕ) := k*2^(k+1)+1
def U18 (k : ℕ) := Nat.gcd (M18 k) (E18 k)

theorem M18.pos (k : ℕ) : 0<M18 k := by
  have : (1:ℕ)<2^(k+1) := one_lt_pow₀ (by decide) (by omega)
  unfold M18;omega

theorem E18.pos (k : ℕ) : 0<E18 k := Nat.succ_pos _

theorem M18.raw (k : ℕ) : (M18 k:ℤ)=2^(k+1)-1 := by
  rw [M18,Nat.cast_sub (Nat.one_le_pow (k+1) 2 (by decide) : (1:ℕ)≤2^(k+1))]
  push_cast;rfl

theorem E18.raw (k : ℕ) : (E18 k:ℤ)=(k:ℤ)*2^(k+1)+1 := by
  unfold E18; push_cast;rfl

theorem E18.split (k : ℕ) : E18 k=k*M18 k+(k+1) := by
  apply Int.ofNat_inj.mp
  rw [E18.raw,Nat.cast_add,Nat.cast_mul,M18.raw];push_cast;ring

theorem U18.eq (k : ℕ) : U18 k=Nat.gcd (M18 k) (k+1) := by
  rw [U18,E18.split,Nat.add_comm (k*M18 k)]
  exact Nat.gcd_add_mul_right_right _ _ _

theorem U18.pos (k : ℕ) : 0<U18 k := Nat.gcd_pos_of_pos_left _ (M18.pos k)

theorem Hit18.line {k m : ℕ} (h : Hit18 k m) :
    (M18 k:ℤ)*(P m-S m)=(E18 k:ℤ)*H m := by
  have hh : D (2^k*m)=0:=sub_eq_zero.mpr h.eq
  rw [ray k h.odd] at hh
  rw [M18.raw,E18.raw]
  unfold L H at *
  linarith only [hh]

theorem primitive18 {a b : ℕ} (ha : 0<a) {x y : ℤ} (hy : 0<y)
    (h : (a:ℤ)*x=(b:ℤ)*y) :
    ∃ j : ℕ, 0<j ∧ x=((b/Nat.gcd a b:ℕ):ℤ)*j ∧ y=((a/Nat.gcd a b:ℕ):ℤ)*j := by
  let g:=Nat.gcd a b
  let p:=a/g
  let q:=b/g
  have hg : 0<g:=Nat.gcd_pos_of_pos_left _ ha
  have hp : 0<p:=Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hp' : 0<(p:ℤ):=by exact_mod_cast hp
  have h1 : g*p=a:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*q=b:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : p.Coprime q:=Nat.coprime_div_gcd_div_gcd hg
  have h3 : (p:ℤ)*x=(q:ℤ)*y := by
    apply mul_left_cancel₀ (by positivity : (g:ℤ)≠0)
    rw [←mul_assoc,←Nat.cast_mul,h1,←mul_assoc,←Nat.cast_mul,h2,h]
  have hy' : (y.toNat:ℤ)=y:=Int.toNat_of_nonneg hy.le
  have hd : p∣q*y.toNat := by
    have hh : (p:ℤ)∣(q:ℤ)*(y.toNat:ℤ) := by
      rw [hy',←h3];exact dvd_mul_right _ _
    exact_mod_cast hh
  obtain ⟨j,hj⟩:=hc.dvd_of_dvd_mul_left hd
  have hyj : y=(p:ℤ)*j:=by rw [←hy',hj,Nat.cast_mul]
  refine ⟨j, Nat.pos_of_ne_zero (by intro h0;rw [h0] at hyj;norm_num at hyj;omega),?_,hyj⟩
  apply mul_left_cancel₀ hp'.ne'
  change (p:ℤ)*x=p*((q:ℤ)*j)
  rw [h3,hyj];ring

theorem Hit18.cancel {k m c : ℕ} (h : Hit18 k m)
    (hm : c∣m) (hs : (c:ℤ)∣S m) (hf : (c:ℤ)∣F m) :
    ∃ j : ℕ, 0<j ∧
      P m-S m=(c:ℤ)*(((E18 k/U18 k:ℕ):ℤ)*j) ∧
      H m=(c:ℤ)*(((M18 k/U18 k:ℕ):ℤ)*j) := by
  have hc : 0<c:=Nat.pos_of_dvd_of_pos hm h.pos
  have hc' : 0<(c:ℤ):=by exact_mod_cast hc
  have hp : (c:ℤ)∣P m:=dvd_mul_of_dvd_left (by exact_mod_cast hm : (c:ℤ)∣(m:ℤ)) _
  obtain ⟨x,hx⟩:=dvd_sub hp hs
  obtain ⟨y,hy⟩:=show (c:ℤ)∣H m from dvd_sub hf hp
  have hy' : 0<y:=pos_of_mul_pos_right (by rw [←hy];exact H_pos h.big : 0<(c:ℤ)*y) hc'.le
  have ht:=h.line
  rw [hx,hy,mul_left_comm,mul_left_comm (E18 k:ℤ)] at ht
  obtain ⟨j,hj,h1,h2⟩:=primitive18 (M18.pos _) hy' (mul_left_cancel₀ hc'.ne' ht)
  exact ⟨j,hj,by rw [hx,h1];rfl,by rw [hy,h2];rfl⟩

theorem Hit18.radius {k m c : ℕ} (h : Hit18 k m)
    (hm : c∣m) (hs : (c:ℤ)∣S m) (hf : (c:ℤ)∣F m) :
    c*(E18 k/U18 k+1)+m ≤ m*m.divisors.card := by
  obtain ⟨j,hj,hx,_⟩:=h.cancel hm hs hf
  have hh:=strict_i17 h.big
  rw [i17,one_lt_div (by have := h.pos;positivity)] at hh
  have hh' : (m:ℤ)<S m:=by exact_mod_cast hh
  have hd : (c:ℤ)∣S m-(m:ℤ):=dvd_sub hs (by exact_mod_cast hm)
  have h1:=Int.le_of_dvd (sub_pos.mpr hh') hd
  have h2 : c*(E18 k/U18 k)≤c*(E18 k/U18 k*j):=by
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hj)
  have h3 : (c:ℤ)*((E18 k/U18 k:ℕ):ℤ)≤P m-S m:=by rw [hx];exact_mod_cast h2
  unfold P at h3
  apply Int.ofNat_le.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  linarith only [h1,h3]


/-! ### Index -/

/-- Relatively prime dyadic coefficients after removing their full gcd. -/
def A18 (k : ℕ) := M18 k/U18 k
def B18 (k : ℕ) := E18 k/U18 k

theorem A18.cop (k : ℕ) : (A18 k).Coprime (B18 k) :=
  Nat.coprime_div_gcd_div_gcd (U18.pos k)

theorem A18.mul (k : ℕ) : U18 k*A18 k = M18 k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem B18.mul (k : ℕ) : U18 k*B18 k = E18 k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- m = cD; the two off-diagonal entries use a single index j
coprime to D. No numerical restriction on the number of primes. -/
structure Index18 (k m c D j : ℕ) : Prop where
  hit : Hit18 k m
  cp : 0<c
  dp : 0<D
  jp : 0<j
  decomp : m=c*D
  cop : D.Coprime j
  first : P m-S m=(c:ℤ)*((B18 k:ℤ)*j)
  second : H m=(c:ℤ)*((A18 k:ℤ)*j)

theorem Hit18.index {k m : ℕ} (h : Hit18 k m) :
    ∃ c D j : ℕ, Index18 k m c D j := by
  obtain ⟨a,ha,hx,hy⟩:=h.cancel (one_dvd m) (by simp) (by simp)
  let c:=m.gcd a
  let d:=m/c
  let j:=a/c
  have hc : 0<c:=Nat.gcd_pos_of_pos_left _ h.pos
  have hd : m=c*d:=(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hj : a=c*j:=(Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have h0:=h.pos
  refine ⟨c,d,j,h,hc,Nat.pos_of_ne_zero (by intro h';rw [h',mul_zero] at hd;omega),
    Nat.pos_of_ne_zero (by intro h';rw [h',mul_zero] at hj;omega),hd,
    Nat.coprime_div_gcd_div_gcd hc,?_,?_⟩
  · rw [hx,hj,Nat.cast_mul,B18,Nat.cast_one,one_mul];ring
  · rw [hy,hj,Nat.cast_mul,A18,Nat.cast_one,one_mul];ring

theorem Index18.P {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣d) :
    ((c:ℤ)*x)∣OeisA245212.P m := by
  have h : c*x ∣ m := by rw [v.decomp]; exact Nat.mul_dvd_mul_left c hx
  exact dvd_mul_of_dvd_left (by exact_mod_cast h : (c:ℤ)*x∣(m:ℤ)) _

theorem Index18.clear {k m c d j : ℕ} (v : Index18 k m c d j)
    {x r : ℕ} (hx : x∣d) :
    ((c:ℤ)*x∣(c:ℤ)*((r:ℤ)*j) ↔ x∣r) := by
  have hc : (c:ℤ)≠0:=by exact_mod_cast v.cp.ne'
  rw [mul_dvd_mul_iff_left hc]
  have he : ((x:ℤ)∣(r:ℤ)*j) ↔ x∣r*j := by exact_mod_cast Iff.rfl
  rw [he]
  exact ⟨(v.cop.of_dvd_left hx).dvd_of_dvd_mul_right,fun h=>dvd_mul_of_dvd_left h _⟩

theorem Index18.supplyS {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) : ((c:ℤ)*x∣S m ↔ x∣B18 k) := by
  rw [←v.clear (r:=B18 k) hx,←v.first]
  exact ⟨fun hs=>dvd_sub (v.P hx) hs,fun hh=>by simpa using dvd_sub (v.P hx) hh⟩

theorem Index18.supplyF {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) : ((c:ℤ)*x∣F m ↔ x∣A18 k) := by
  rw [←v.clear (r:=A18 k) hx,←v.second,H]
  exact ⟨fun hf=>dvd_sub hf (v.P hx),fun hh=>by simpa using dvd_add hh (v.P hx)⟩

theorem Index18.factorS {k m c d j : ℕ} (v : Index18 k m c d j) :
    S m=(c:ℤ)*((d:ℤ)*m.divisors.card-(B18 k:ℤ)*j) := by
  have hf:=v.first
  unfold OeisA245212.P at hf
  have hd : (m:ℤ)=(c:ℤ)*d:=by exact_mod_cast v.decomp
  rw [hd] at hf
  linarith only [hf]

theorem Index18.supplyFull {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) :
    ((c:ℤ)*x∣(A18 k:ℤ)*S m ↔ x∣A18 k*B18 k) := by
  have hh:=v.P hx
  have hp:=dvd_mul_of_dvd_right hh (A18 k:ℤ)
  rw [←v.clear (r:=A18 k*B18 k) hx,Nat.cast_mul]
  have he : (c:ℤ)*((A18 k:ℤ)*B18 k*j) = (A18 k:ℤ)*OeisA245212.P m-(A18 k:ℤ)*S m := by
    rw [←mul_sub,v.first];ring
  rw [he]
  exact ⟨fun hs=>dvd_sub hp hs,fun ht=>by simpa using dvd_sub hp ht⟩

theorem Index18.cS {k m c d j : ℕ} (v : Index18 k m c d j) : (c:ℤ)∣S m := by
  simpa using (v.supplyS (one_dvd _)).mpr (one_dvd _)

theorem Index18.cF {k m c d j : ℕ} (v : Index18 k m c d j) : (c:ℤ)∣F m := by
  simpa using (v.supplyF (one_dvd _)).mpr (one_dvd _)

theorem Index18.cm {k m c d j : ℕ} (v : Index18 k m c d j) : c∣m := ⟨d,v.decomp⟩

theorem Index18.defectS {k m c d j : ℕ} (v : Index18 k m c d j) : ¬d∣B18 k := by
  intro hx
  have ht:=(v.supplyS (dvd_refl _)).mpr hx
  rw [←Nat.cast_mul,←v.decomp] at ht
  exact v.hit.missS (by exact_mod_cast ht)

theorem Index18.nontrivial {k m c d j : ℕ} (v : Index18 k m c d j) : 1<d := by
  have h0:=v.dp
  exact lt_of_le_of_ne (show 1≤d by omega) (by intro h;exact v.defectS (h ▸ one_dvd _))

theorem Index18.bound {k m c d j : ℕ} (v : Index18 k m c d j) :
    B18 k+1+d ≤ d*m.divisors.card := by
  have ht:=v.hit.radius v.cm v.cS v.cF
  apply Nat.le_of_mul_le_mul_left _ v.cp
  rw [Nat.mul_add,←Nat.mul_assoc c d,←v.decomp]
  exact ht


/-! ### Gap -/

theorem Index18.strictS {k m c d j : ℕ} (v : Index18 k m c d j) :
    B18 k*j+d < d*m.divisors.card := by
  have hh:=strict_i17 v.hit.big
  rw [i17,one_lt_div (by have := v.hit.pos;positivity)] at hh
  have hm : (m:ℤ)<S m:=by exact_mod_cast hh
  rw [v.factorS,show (m:ℤ)=(c:ℤ)*d by exact_mod_cast v.decomp] at hm
  have hc : (0:ℤ)<c:=by exact_mod_cast v.cp
  have ht:=(lt_of_mul_lt_mul_left hm hc.le)
  exact_mod_cast (by linarith only [ht] : (B18 k:ℤ)*j+d<d*(m.divisors.card:ℤ))

theorem odd_legacy18 {m : ℕ} (hm : Odd m) :
    (2:ℤ)∣P m-S m := by
  unfold P
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  have hx : (m:ℤ)*m.divisors.card=∑ _i∈m.divisors,(m:ℤ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hx,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro u h
  have ho:=hm.of_dvd_nat (Nat.dvd_of_mem_divisors h)
  rw [Nat.odd_iff] at ho hm
  omega

theorem odd_coeff18 (k : ℕ) : ¬(2:ℤ)∣(B18 k:ℤ) := by
  rintro hd
  have hh : (2:ℤ)∣(E18 k:ℤ) := by
    rw [←B18.mul,Nat.cast_mul];exact dvd_mul_of_dvd_right hd _
  rw [E18.raw,pow_succ] at hh
  ring_nf at hh;omega

theorem Index18.even {k m c d j : ℕ} (v : Index18 k m c d j) : 2∣j := by
  have hh:=odd_legacy18 v.hit.odd
  rw [v.first,←Nat.cast_mul,←Nat.cast_mul] at hh
  have he : 2∣c*(B18 k*j):=by exact_mod_cast hh
  have hc := Nat.odd_iff.mp (v.hit.odd.of_dvd_nat v.cm)
  have hb : ¬2∣B18 k := fun h=>odd_coeff18 k (by exact_mod_cast h)
  exact (Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp he).resolve_left (by omega))).resolve_left hb

theorem Index18.doubleGap {k m c d j : ℕ} (v : Index18 k m c d j) :
    2*B18 k+d < d*m.divisors.card := by
  have h:=Nat.le_of_dvd v.jp v.even
  rw [Nat.mul_comm]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) v.strictS

theorem Hit18.weight {k m : ℕ} (h : Hit18 k m) :
    (k:ℤ)*H m<P m-S m := by
  have hh:=h.line
  rw [E18.split,Nat.cast_add,Nat.cast_mul] at hh
  have ht : 0<((k+1:ℕ):ℤ)*H m:=mul_pos (by positivity) (H_pos h.big)
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ)≤M18 k by positivity)
  linarith only [ht,hh]

theorem Hit18.tight {k m : ℕ} (h : Hit18 k m) :
    (k:ℤ)^2*S m<((k:ℤ)+1)^2*m := by
  have hs:=s5_pos h.pos
  have hh:=h.weight
  unfold H at hh
  have hf : (k:ℤ)*F m<((k:ℤ)+1)*P m:=by linarith only [hs,hh]
  have hx : ((k:ℤ)*F m)^2<(((k:ℤ)+1)*P m)^2:=
    pow_lt_pow_left₀ hf (mul_nonneg (by positivity) (f5_pos h.pos).le) (by decide)
  rw [mul_pow,mul_pow] at hx
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ)≤(P m)^2 by positivity)
  have hz:=mul_le_mul_of_nonneg_left (abundancy_square5 h.pos) (sq_nonneg (k:ℤ))
  have hy:=mul_lt_mul_of_pos_left hx (show (0:ℤ)<m by exact_mod_cast h.pos)
  linarith only [hz,hy]

/-- Integrality of the odd weighted quotient forces exponentially many divisors. -/
theorem Hit18.mass {k m : ℕ} (h : Hit18 k m) (hf : (m:ℤ)∣F m) :
    ((k:ℤ)^2-2*k-1)*M18 k < (k:ℤ)*(k+1)*((m.divisors.card:ℤ)-2) := by
  have hm : (0:ℤ)<m:=by exact_mod_cast h.pos
  have hs:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hs
  have hs' : (m:ℤ)<S m:=by exact_mod_cast hs
  have hp : (m:ℤ)∣P m:=dvd_mul_right _ _
  have hd : (m:ℤ)∣P m-(k:ℤ)*H m:=dvd_sub hp (dvd_mul_of_dvd_right (dvd_sub hf hp) _)
  have he : 2*(m:ℤ)≤P m-(k:ℤ)*H m := by
    obtain ⟨u,hu⟩:=hd
    have h0:=h.weight
    have hu1 : (m:ℤ)*1<(m:ℤ)*u := by linarith only [h0,hs',hu]
    have hu2 : 2≤u:=by have:=lt_of_mul_lt_mul_left hu1 hm.le;omega
    rw [hu,mul_comm 2];exact mul_le_mul_of_nonneg_left hu2 hm.le
  have hl:=h.line
  rw [E18.split,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hl
  have hh : (M18 k:ℤ)*(2*m-S m) ≤ ((k:ℤ)+1)*H m := by
    linarith only [hl,mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (M18 k))]
  have ht:=h.tight
  have h1:=mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℤ))
  have h2:=mul_lt_mul_of_pos_left ht (show (0:ℤ)<M18 k by exact_mod_cast M18.pos k)
  have h3:=mul_le_mul_of_nonneg_left he (show (0:ℤ)≤(k:ℤ)*(k+1) by positivity)
  unfold P at h3
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [h1,h2,h3]

theorem Hit18.heavy {k m : ℕ} (h : Hit18 k m) (hk : 6≤k) (hf : (m:ℤ)∣F m) :
    2^k+2 ≤ m.divisors.card := by
  have h1:=h.mass hf
  have h2 : (k:ℤ)*(k+1)≤2*((k:ℤ)^2-2*k-1):=by
    nlinarith [sq_nonneg ((k:ℤ)-6)]
  have hp : (0:ℤ)<(k:ℤ)*(k+1):=by positivity
  have h3:=mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg (M18 k))
  have h4 : (M18 k:ℤ)<2*((m.divisors.card:ℤ)-2):=by
    apply lt_of_mul_lt_mul_left _ hp.le;linarith only [h1,h3]
  rw [M18.raw,pow_succ] at h4
  have h5 : (2:ℤ)^k+2 ≤ (m.divisors.card:ℤ):=by omega
  exact_mod_cast h5


/-! ### Primes -/

theorem Hit18.pmin {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime) (hd : p∣m) :
    k<2*p := by
  obtain ⟨e,b,hx⟩:=split17 h.pos hp
  have hh:=h.weight
  unfold H at hh
  have hf : (k:ℤ)*F m<((k:ℤ)+1)*P m:=by linarith only [hh,s5_pos h.pos]
  have hq : (k:ℚ)*f17 m<k+1 := by
    rw [f17,←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast p5_pos h.pos)]
    exact_mod_cast hf
  have hb : 1≤f17 b:=by
    rw [f17,one_le_div (by exact_mod_cast p5_pos hx.pos)]
    exact_mod_cast P_le_F hx.pos
  have ht : f17 (p^1)≤f17 m:=by
    rw [hx.eq,f17_mul (hx.cop.pow_left _)]
    exact (f17_mono hp (hx.powpos hd)).trans
      (le_mul_of_one_le_right (f17_pos (Nat.pow_pos hp.pos)).le hb)
  have ht':= (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans_lt hq
  have hp' : (0:ℚ)<p:=by exact_mod_cast hp.pos
  rw [f17_pp hp,pponeF17 hp,←mul_div_assoc,div_lt_iff₀ (by positivity)] at ht'
  push_cast at ht'
  exact_mod_cast (by linarith only [ht'] : (k:ℚ)<2*p)

/-- The special case of the prime binomial congruence needed for the common factor. -/
theorem binomial18 {p : ℕ} (hp : p.Prime) : (p:ℤ)∣(2:ℤ)^p-2 := by
  have he:=Nat.sum_range_choose p
  rw [Finset.sum_range_succ,Nat.choose_self] at he
  have h0 : 0∈Finset.range p:=Finset.mem_range.mpr hp.pos
  have h1:=Finset.add_sum_erase (Finset.range p) (fun i=>p.choose i) h0
  rw [Nat.choose_zero_right] at h1
  have hd : p∣∑ i∈(Finset.range p).erase 0,p.choose i:=by
    apply Finset.dvd_sum;intro i hi
    obtain ⟨hne,hi⟩:=Finset.mem_erase.mp hi
    have hl:=Finset.mem_range.mp hi
    have hh : p∣p.choose i*i := by
      have ht:=Nat.add_one_mul_choose_eq (p-1) (i-1)
      rw [Nat.sub_add_cancel hp.pos,Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at ht
      rw [←ht];exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp hh).resolve_right (fun h=>hl.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h))
  have he' : (2:ℕ)^p=1+(∑ i∈(Finset.range p).erase 0,p.choose i)+1:=by omega
  have he'' : (2:ℤ)^p=1+((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ)+1:=by exact_mod_cast he'
  rw [he'',show 1+((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ)+1-2
      = ((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ) by ring]
  exact_mod_cast hd

theorem Hit18.exception {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime)
    (hd : p∣m) (hu : p∣U18 k) : k=5 ∧ p=3 := by
  have hl:=h.pmin hp hd
  rw [U18.eq] at hu
  have ht:=hu.trans (Nat.gcd_dvd_right _ _)
  have hs:=hu.trans (Nat.gcd_dvd_left _ _)
  have hs' : (p:ℤ)∣(M18 k:ℤ):=by exact_mod_cast hs
  rw [M18.raw] at hs'
  have hb:=binomial18 hp
  have he : k+1=p ∨ k+1=2*p:=by
    obtain ⟨s,hs⟩:=ht
    have ha : s≤2 := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [←hs];omega
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>omega
  rcases he with he|he
  · rw [he] at hs'
    have hh : (p:ℤ)∣1:=by simpa using dvd_sub hs' hb
    exact (hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hh))).elim
  · rw [he,Nat.mul_comm,pow_mul] at hs'
    have hh : (p:ℤ)∣3 := by
      have hi:=dvd_sub hs' (dvd_mul_of_dvd_left hb ((2:ℤ)^p+2))
      rw [show (3:ℤ)=((2:ℤ)^p)^2-1-(2^p-2)*(2^p+2) by ring];exact hi
    have hp3 : p=3:= (Nat.dvd_prime ep3).mp (by exact_mod_cast hh) |>.resolve_left hp.ne_one
    omega

theorem Hit18.exceptionOnce {m : ℕ} (h : Hit18 5 m) : ¬3^2∣m := by
  intro hd
  obtain ⟨e,b,hx⟩:=split17 h.pos ep3
  have he : 2≤e:=by
    by_contra! he
    rw [hx.eq] at hd
    have he' : 3∣b := by
      rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · norm_num at hd;omega
      · norm_num at hd;omega
    exact hx.clear he'
  have hb : 1≤f17 b:=by
    rw [f17,one_le_div (by exact_mod_cast p5_pos hx.pos)]
    exact_mod_cast P_le_F hx.pos
  have ht : f17 (3^2)≤f17 m:=by
    rw [hx.eq,f17_mul (hx.cop.pow_left _)]
    exact (f17_mono ep3 he).trans (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep3.pos)).le hb)
  have hq:=(mul_le_mul_of_nonneg_left ht (f17_pos (by norm_num : 0<2^5)).le).trans_lt h.fm
  rw [f17_pp ep3,f17_pp Nat.prime_two,ep3_2.2,F_two] at hq
  norm_num at hq


/-! ### Content -/

theorem Index18.dm {k m c d j : ℕ} (v : Index18 k m c d j) : d∣m :=
  v.decomp ▸ dvd_mul_left _ _

theorem Index18.strip {k m c d j : ℕ} (v : Index18 k m c d j) {x r : ℕ} (hx : x∣m) :
    ((x:ℤ)∣(c:ℤ)*((r:ℤ)*j) ↔ x∣c*r) := by
  have he : ((x:ℤ)∣(c:ℤ)*((r:ℤ)*j)) ↔ x∣c*(r*j) := by exact_mod_cast Iff.rfl
  rw [he,mul_comm r j,←mul_assoc]
  constructor
  · intro hu
    have hm : x∣c*d*r := dvd_mul_of_dvd_left (v.decomp ▸ hx) _
    rw [Nat.mul_right_comm] at hm hu
    have hh:=Nat.dvd_gcd hm hu
    rw [Nat.gcd_mul_left,v.cop.gcd_eq_one,Nat.mul_one] at hh
    exact hh
  · intro hu;rw [Nat.mul_right_comm];exact dvd_mul_of_dvd_left hu _

theorem Index18.mS {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S m ↔ x∣c*B18 k) := by
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  rw [←v.strip (r:=B18 k) hx,←v.first]
  exact ⟨fun hs=>dvd_sub hp hs,fun hh=>by simpa using dvd_sub hp hh⟩

theorem Index18.mF {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣F m ↔ x∣c*A18 k) := by
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  rw [←v.strip (r:=A18 k) hx,←v.second,H]
  exact ⟨fun hf=>dvd_sub hf hp,fun hh=>by simpa using dvd_add hh hp⟩

theorem Index18.content {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S m ∧ (x:ℤ)∣F m ↔ x∣c) := by
  rw [v.mS hx,v.mF hx]
  constructor
  · rintro ⟨hs,hf⟩
    have hd:=Nat.dvd_gcd hf hs
    rw [Nat.gcd_mul_left,(A18.cop k).gcd_eq_one,Nat.mul_one] at hd
    exact hd
  · intro h;exact ⟨dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left h _⟩

theorem Hit18.remove {k m : ℕ} (h : Hit18 k m) {x t : ℕ} (hx : x∣m)
    (h3 : 3∣t ∨ k≠5) (hu : x∣U18 k*t) : x∣t := by
  by_cases hc : x.Coprime (U18 k)
  · exact hc.dvd_of_dvd_mul_left hu
  obtain ⟨p,hp,hx',hu'⟩:=Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨rfl,rfl⟩:=h.exception hp (hx'.trans hx) hu'
  change x∣3*t at hu
  obtain ⟨b,hb⟩:=hx'
  rw [hb] at hu hx ⊢
  have hh : ¬3∣b:=by
    intro hd
    have h9 : 3^2∣m:=(show 3^2 ∣ 3*b by rw [pow_two];exact Nat.mul_dvd_mul_left _ hd).trans hx
    exact h.exceptionOnce h9
  have hc' := ep3.coprime_iff_not_dvd.mpr hh
  exact hc'.mul_dvd_of_dvd_of_dvd (h3.resolve_right (by simp))
    ((Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp hu)

theorem Index18.fullS {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S (2^k*m) ↔ x∣c*(A18 k*B18 k)) := by
  have hc:=(Nat.coprime_two_left.mpr v.hit.odd).pow_left k
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  have hh:=dvd_mul_of_dvd_right hp (M18 k:ℤ)
  have hi : (x:ℤ)∣(M18 k:ℤ)*S m ↔ x∣U18 k*(c*(A18 k*B18 k)):=by
    rw [mul_left_comm (U18 k) c,←mul_assoc (U18 k),A18.mul,←v.strip hx]
    have hr : (c:ℤ)*(((M18 k*B18 k:ℕ):ℤ)*j)=
        (M18 k:ℤ)*OeisA245212.P m-(M18 k:ℤ)*S m := by
      rw [←mul_sub,v.first,Nat.cast_mul];ring
    rw [hr]
    exact ⟨fun hs=>dvd_sub hh hs,fun ht=>by simpa using dvd_sub hh ht⟩
  rw [S_mul hc,S_two,←M18.raw,hi]
  constructor
  · intro hd
    apply v.hit.remove hx _ hd
    by_cases hk : k=5
    · subst k;exact Or.inl (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 3∣A18 5) _) _)
    · exact Or.inr hk
  · intro hd;exact dvd_mul_of_dvd_right hd _

theorem Index18.cover {k m c d j : ℕ} (v : Index18 k m c d j) :
    (m∣σ 1 (2^k*m) ↔ d∣A18 k*B18 k) := by
  have hh:=v.fullS (dvd_refl _)
  rw [show m∣c*(A18 k*B18 k) ↔ d∣A18 k*B18 k by
    rw [v.decomp,Nat.mul_dvd_mul_iff_left v.cp]] at hh
  exact_mod_cast hh

theorem Index18.coverF {k m c d j : ℕ} (v : Index18 k m c d j) :
    ((m:ℤ)∣F m ↔ d∣A18 k) := by
  rw [v.mF (dvd_refl _)]
  rw [v.decomp,Nat.mul_dvd_mul_iff_left v.cp]


/-! ### Pair -/

/-- An odd block missing on the full integer. The tests agree at every lower level. -/
def External18 (k m : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0<e ∧ Part17 m (p^e) ∧
    ¬(p:ℤ)^e∣S (2^k*m) ∧ ¬(p:ℤ)^e∣F (2^k*m) ∧
    ∀ i : ℕ, i≤e → ((p:ℤ)^i∣S (2^k*m) ↔ (p:ℤ)^i∣F (2^k*m))

theorem Hit18.external {k m : ℕ} (h : Hit18 k m) (hs : ¬m∣σ 1 (2^k*m)) :
    External18 k m := by
  obtain ⟨p,e,hp,he,hx,hh⟩:=missed_block17 h.pos hs
  have hall (i : ℕ) (hi : i≤e) : ((p:ℤ)^i∣S (2^k*m) ↔ (p:ℤ)^i∣F (2^k*m)) := by
    have ht:=paired_divisors17 h.full h.eq
      ((Nat.pow_dvd_pow p hi).trans (hx.dvd.trans (dvd_mul_left _ _)))
    rw [Nat.cast_pow] at ht
    exact ht
  have hss : ¬(p:ℤ)^e∣S (2^k*m) := fun ht => hh (by exact_mod_cast ht)
  exact ⟨p,e,hp,h.odd.of_dvd_nat (hx.pd he),he,hx,hss,mt (hall e le_rfl).mpr hss,hall⟩

theorem Hit18.external_iff {k m : ℕ} (h : Hit18 k m) :
    External18 k m ↔ ¬m∣σ 1 (2^k*m) := by
  refine ⟨?_,h.external⟩
  rintro ⟨p,e,_,_,_,hx,hy,_⟩ hs
  exact hy (by exact_mod_cast hx.dvd.trans hs)

theorem move_power18 {p e a b c : ℕ} (hp : p.Prime)
    (hd : p^e∣c*(a*b)) (hu : ¬p^e∣c*b) (hc : a.Coprime b) :
    p∣a ∧ p^e∣c*a := by
  have ha : p∣a:=by
    by_contra! h
    rw [Nat.mul_left_comm] at hd
    exact hu (((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_left hd)
  have hb:=hc.of_dvd_left ha
  rw [←Nat.mul_assoc] at hd
  exact ⟨ha,(hb.pow_left _).dvd_of_dvd_mul_right hd⟩

/-- When the full dyadic factor has filled all odd gaps, two directed gaps
on m can be filled only by different primes in the two coprime factors. -/
def FirstGap18 (k m p : ℕ) : Prop :=
  p.Prime ∧ p∣A18 k ∧ ∃ e : ℕ, 0<e ∧ Part17 m (p^e) ∧
    ¬(p:ℤ)^e∣S m ∧ (p:ℤ)^e∣F m

def SecondGap18 (k m q : ℕ) : Prop :=
  q.Prime ∧ q∣B18 k ∧ ∃ f : ℕ, 0<f ∧ Part17 m (q^f) ∧
    ¬(q:ℤ)^f∣F m ∧ (q:ℤ)^f∣S m

theorem Index18.firstGap {k m c d j : ℕ} (v : Index18 k m c d j) (hs : m∣σ 1 (2^k*m)) :
    ∃ p, FirstGap18 k m p := by
  obtain ⟨p,e,hp,he,hx,hq⟩:=missed_block17 v.hit.pos v.hit.missS
  have hd := (v.fullS hx.dvd).mp (by exact_mod_cast hx.dvd.trans hs)
  have hu : ¬(↑(p^e:ℕ):ℤ)∣S m:=fun h=>hq (by exact_mod_cast h)
  obtain ⟨ha,hb⟩:=move_power18 hp hd (mt (v.mS hx.dvd).mpr hu) (A18.cop _)
  exact ⟨p,hp,ha,e,he,hx,by rw [←Nat.cast_pow];exact hu,
    by rw [←Nat.cast_pow];exact (v.mF hx.dvd).mpr hb⟩

theorem Index18.secondGap {k m c d j : ℕ} (v : Index18 k m c d j) (hs : m∣σ 1 (2^k*m))
    (hf : ¬(m:ℤ)∣F m) : ∃ q, SecondGap18 k m q := by
  have h0 : ((F m).toNat:ℤ)=F m:=Int.toNat_of_nonneg (f5_pos v.hit.pos).le
  have ht : ¬m∣(F m).toNat := by
    intro h;apply hf;rw [←h0];exact_mod_cast h
  obtain ⟨p,e,hp,he,hx,hq⟩:=missed_block17 v.hit.pos ht
  have hd := (v.fullS hx.dvd).mp (by exact_mod_cast hx.dvd.trans hs)
  rw [Nat.mul_comm (A18 k)] at hd
  have hu : ¬(↑(p^e:ℕ):ℤ)∣F m:=by
    intro h;rw [←h0] at h;exact hq (by exact_mod_cast h)
  obtain ⟨ha,hb⟩:=move_power18 hp hd (mt (v.mF hx.dvd).mpr hu) (A18.cop _).symm
  exact ⟨p,hp,ha,e,he,hx,by rw [←Nat.cast_pow];exact hu,
    by rw [←Nat.cast_pow];exact (v.mS hx.dvd).mpr hb⟩

theorem Hit18.dichotomy {k m : ℕ} (h : Hit18 k m) :
    External18 k m ∨
    (∃ p, FirstGap18 k m p ∧ ((∃ q, p≠q ∧ SecondGap18 k m q) ∨
      ((m:ℤ)∣F m ∧ ((k:ℤ)^2-2*k-1)*M18 k < (k:ℤ)*(k+1)*((m.divisors.card:ℤ)-2)))) := by
  by_cases hs : m∣σ 1 (2^k*m)
  · obtain ⟨c,d,j,v⟩:=h.index
    obtain ⟨p,hp⟩:=v.firstGap hs
    refine Or.inr ⟨p,hp,?_⟩
    by_cases hf : (m:ℤ)∣F m
    · exact Or.inr ⟨hf,h.mass hf⟩
    obtain ⟨q,hq⟩:=v.secondGap hs hf
    have hn : p≠q:=by
      intro h';subst q
      exact hp.1.coprime_iff_not_dvd.mp ((A18.cop _).of_dvd_left hp.2.1) hq.2.1
    exact Or.inl ⟨q,hn,hq⟩
  exact Or.inl (h.external hs)

theorem Hit18.paired {k m : ℕ} (h : Hit18 k m) (hk : 6≤k)
    (hc : m.divisors.card ≤ 2^k+1) :
    External18 k m ∨ (∃ p q, p≠q ∧ FirstGap18 k m p ∧ SecondGap18 k m q) := by
  rcases h.dichotomy with he | ⟨p,hp,⟨q,hne,hq⟩ | ⟨hf,_⟩⟩
  · exact Or.inl he
  · exact Or.inr ⟨p,q,hne,hp,hq⟩
  · have := h.heavy hk hf;omega


/-! ### Four -/

theorem fourth_local18 {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : ¬(2:ℤ)∣S (p^e)) (hf : ¬(2:ℤ)∣F (p^e)) : 4∣e := by
  obtain ⟨t,ht⟩:=oddEX17 hp ho hs
  rcases Nat.even_or_odd t with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨a,by omega⟩
  · exact (hf (by rw [show e=4*a+2 by omega];exact evenF17 hp ho a)).elim

theorem four_step18 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (4:ℤ)∣S (p^(4*t))-1 ∧ (4:ℤ)∣(p:ℤ)^(4*t)-1 := by
  have ho' : Odd (p:ℤ):=by exact_mod_cast ho
  have h0 : (2:ℤ)∣1+(p:ℤ):=even_iff_two_dvd.mp (odd_one.add_odd ho')
  have h3 : (4:ℤ)∣S (p^3):=fourS17 hp ho 0
  have h4 : (4:ℤ)∣(p:ℤ)^4-1:=by
    have h5 : (2:ℤ)∣(p:ℤ)-1:=by omega
    have ht : (2:ℤ)*2∣(1+(p:ℤ))*(p-1:ℤ):=mul_dvd_mul h0 h5
    have hh:=dvd_mul_of_dvd_left ht ((p:ℤ)^2+1)
    ring_nf at hh;exact hh
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [show 4*(t+1)=4*t+3+1 by omega,S_block hp (4*t) 3]
    constructor
    · rw [add_sub_right_comm];exact dvd_add ih.1 (dvd_mul_of_dvd_right h3 _)
    · rw [show 4*t+3+1=4*t+4 by omega,pow_add,
        show (p:ℤ)^(4*t)*p^4-1=(p:ℤ)^(4*t)*(p^4-1)+(p^(4*t)-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right h4 _) ih.2

theorem four_mul18 {a b : ℤ} (ha : 4∣a-1) (hb : 4∣b-1) : 4∣a*b-1 := by
  rw [show a*b-1=a*(b-1)+(a-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hb _) ha

theorem four_global18 {m : ℕ} (ho : Odd m)
    (hs : ¬(2:ℤ)∣S m) (hf : ¬(2:ℤ)∣F m) :
    (4:ℤ)∣S m-1 ∧ (4:ℤ)∣(m:ℤ)-1 ∧ 4∣m.divisors.card-1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp [S]
  | prime_pow p e hp he =>
    have hop:=ho.of_dvd_nat (dvd_pow_self p he.ne')
    obtain ⟨t,rfl⟩:=fourth_local18 hp hop hs hf
    have h:=four_step18 hp hop t
    rw [Nat.cast_pow,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
    exact ⟨h.1,h.2,by omega⟩
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs ⊢
    rw [F_mul hc] at hf
    obtain ⟨a,b,c⟩:=ix (ho.of_dvd_nat (dvd_mul_right _ _))
      (fun h=>hs (dvd_mul_of_dvd_left h _)) (fun h=>hf (dvd_mul_of_dvd_left h _))
    obtain ⟨d,e,f⟩:=iy (ho.of_dvd_nat (dvd_mul_left _ _))
      (fun h=>hs (dvd_mul_of_dvd_right h _)) (fun h=>hf (dvd_mul_of_dvd_right h _))
    rw [Nat.cast_mul,hc.card_divisors_mul]
    refine ⟨four_mul18 a d,four_mul18 b e,?_⟩
    have tx : 1≤x.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    have ty : 1≤y.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    have ht:=four_mul18 (a:=x.divisors.card) (b:=y.divisors.card) (by omega) (by omega)
    rw [←Nat.cast_mul] at ht
    omega

theorem Hit18.twin {k m : ℕ} (h : Hit18 k m) (hs : ¬(2:ℤ)∣S m) : ¬(2:ℤ)∣F m := by
  have hh:=(show (2:ℤ)∣2^(k+1) from dvd_pow_self _ (by omega)).trans (dyadic_obstruction k h.odd h.eq)
  intro hf;exact hs (by simpa using dvd_sub hf hh)

theorem Index18.four {k m c d j : ℕ} (v : Index18 k m c d j)
    (hs : ¬(2:ℤ)∣S m) : 4∣j := by
  obtain ⟨a,b,hτ⟩:=four_global18 v.hit.odd hs (v.hit.twin hs)
  have hτ0 : 1≤m.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.hit.pos.ne'⟩⟩
  have hh : (4:ℤ)∣OeisA245212.P m-S m:=by
    have hp:=four_mul18 (b:=m.divisors.card) b (by omega)
    unfold OeisA245212.P;omega
  rw [v.first,←Nat.cast_mul,←Nat.cast_mul] at hh
  have he : 4∣c*(B18 k*j):=by exact_mod_cast hh
  have hco:=(Nat.coprime_two_left.mpr (v.hit.odd.of_dvd_nat v.cm)).pow_left 2
  have hb : ¬2∣B18 k := fun h=>odd_coeff18 k (by exact_mod_cast h)
  have hc:=(Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left 2
  exact hc.dvd_of_dvd_mul_left (hco.dvd_of_dvd_mul_left he)


/-! ### Slope -/

def lift18 (x : ℚ) := 1+16/15*(x-1)

theorem lift18.pos {x : ℚ} (hx : 1≤x) : 0<lift18 x := by unfold lift18;linarith

theorem lift18.mul {x y : ℚ} (hx : 1≤x) (hy : 1≤y) :
    lift18 (x*y) ≤ lift18 x*lift18 y := by
  unfold lift18
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem localSlope18 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 5≤p) (he : 4≤e) :
    lift18 (i17 (p^e)) ≤ r17 4 2 (p^e) := by
  by_cases hs : p=5 ∧ e=4
  · obtain ⟨rfl,rfl⟩:=hs
    rw [lift18,r17,i17_pp,f17_pp ep5,ep5_4.1,ep5_4.2];norm_num
  have hl' : (5:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  rw [Nat.odd_iff] at ho
  have hx : (30/7:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by
    rcases (show 7≤p ∨ 5≤e by omega) with h|h
    · have : (7:ℚ)≤p:=by exact_mod_cast h
      nlinarith
    · have : (5:ℚ)≤e:=by exact_mod_cast h
      nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 4)
  · rw [←h,lift18]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

/-- The quartic estimate retains a strictly positive linear correction even
for products with arbitrarily many prime-power factors. -/
theorem slope18 {m : ℕ} (ho : Odd m) (hp : ¬3∣m)
    (hs : ¬(2:ℤ)∣S m) (hf : ¬(2:ℤ)∣F m) :
    lift18 (i17 m) ≤ r17 4 2 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => norm_num [r17_one,lift18,i17,S]
  | prime_pow p e hp' he =>
    have hd:=dvd_pow_self p he.ne'
    have hop:=ho.of_dvd_nat hd
    have h3 : p≠3:=by rintro rfl;exact hp hd
    have h2:=hp'.two_le
    have hpo:=Nat.odd_iff.mp hop
    exact localSlope18 hp' hop (by omega) (regular_one17 hp' hop he hs hf)
  | coprime x y hx hy hc ix iy =>
    have a:=ix (ho.of_dvd_nat (dvd_mul_right _ _))
      (fun h=>hp (dvd_mul_of_dvd_left h _))
      (fun h=>hs (by rw [S_mul hc];exact dvd_mul_of_dvd_left h _))
      (fun h=>hf (by rw [F_mul hc];exact dvd_mul_of_dvd_left h _))
    have b:=iy (ho.of_dvd_nat (dvd_mul_left _ _))
      (fun h=>hp (dvd_mul_of_dvd_right h _))
      (fun h=>hs (by rw [S_mul hc];exact dvd_mul_of_dvd_right h _))
      (fun h=>hf (by rw [F_mul hc];exact dvd_mul_of_dvd_right h _))
    have hx' : 0<x:=by omega
    have hy' : 0<y:=by omega
    rw [i17_mul hc,r17_mul hc]
    exact (lift18.mul (i17_one hx') (i17_one hy')).trans
      (mul_le_mul a b (lift18.pos (i17_one hy')).le (r17_pos 4 2 hx').le)

theorem Hit18.ratio {k m : ℕ} (h : Hit18 k m) {u : ℕ} (hu : 0<u) (v : ℕ) :
    r17 u v m < (2/f17 (2^k))^u/(i17 m)^v := by
  have hh:=h.fm
  rw [mul_comm] at hh
  have hl:=(lt_div_iff₀ (f17_pos (Nat.pow_pos Nat.prime_two.pos (n:=k)))).mpr hh
  rw [r17]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hl (f17_pos h.pos).le hu.ne') (pow_pos (i17_pos h.pos) _)


/-! ### Screen -/

/-- The full contribution is an integer after dividing only by the odd part. -/
structure Covered18 (k m z : ℕ) extends Hit18 k m where
  value : (M18 k:ℤ)*S m=(z:ℤ)*m

theorem Hit18.covered {k m : ℕ} (h : Hit18 k m) (h0 : ¬External18 k m) :
    ∃ z, Covered18 k m z := by
  obtain ⟨z,hz⟩:=not_not.mp (mt h.external_iff.mpr h0)
  have he : S (2^k*m)=(z:ℤ)*m:=by rw [S,hz,Nat.cast_mul,mul_comm]
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,←M18.raw] at he
  exact ⟨z,h,he⟩

theorem Covered18.fullEq {k m z : ℕ} (h : Covered18 k m z) :
    S (2^k*m)=(z:ℤ)*m := by
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,←M18.raw,h.value]

theorem Covered18.val {k m z : ℕ} (h : Covered18 k m z) :
    i17 m=(z:ℚ)/M18 k := by
  have hp : (0:ℚ)<M18 k:=by exact_mod_cast M18.pos k
  have hs : (M18 k:ℚ)*S m=(z:ℚ)*m:=by exact_mod_cast h.value
  rw [i17,div_eq_div_iff (by have:=h.toHit18.pos;positivity) hp.ne',mul_comm];exact hs

theorem Covered18.low {k m z : ℕ} (h : Covered18 k m z) : M18 k < z := by
  have hh:=strict_i17 h.big
  rw [h.val,one_lt_div (by exact_mod_cast M18.pos k)] at hh
  exact_mod_cast hh

theorem Covered18.high {k m z : ℕ} (h : Covered18 k m z) :
    (z:ℚ)/M18 k < (2/f17 (2^k))^2 := by
  rw [←h.val];exact h.toHit18.im le_rfl

theorem Covered18.notfull {k m z : ℕ} (h : Covered18 k m z) : ¬2^k∣z := by
  intro hd
  have hb:=h.big
  have hn : 1<2^k*m:=hb.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  apply nonintegral17 hn h.eq
  have hh : (↑(2^k*m:ℕ):ℤ)∣S (2^k*m):=by
    rw [h.fullEq,Nat.cast_mul]
    exact mul_dvd_mul (by exact_mod_cast hd) (dvd_refl _)
  exact_mod_cast hh

theorem Covered18.oddS {k m z : ℕ} (h : Covered18 k m z) (hz : ¬2∣z) : ¬(2:ℤ)∣S m := by
  intro hd
  have hh := dvd_mul_of_dvd_right hd (M18 k:ℤ)
  rw [h.value] at hh
  have hx:=(Nat.prime_two.dvd_mul.mp (by exact_mod_cast hh : 2∣z*m)).resolve_left hz
  have ho:=Nat.odd_iff.mp h.odd
  omega

theorem Covered18.oddmod {k m z : ℕ} (h : Covered18 k m z) (hz : ¬2∣z) :
    (4:ℤ)∣(z:ℤ)-(M18 k:ℤ) := by
  have hs:=h.oddS hz
  obtain ⟨a,b,_⟩:=four_global18 h.odd hs (h.toHit18.twin hs)
  have hc:=dvd_sub (dvd_mul_of_dvd_left a (M18 k:ℤ)) (dvd_mul_of_dvd_left b (z:ℤ))
  have he:=h.value
  rw [show (S m-1)*(M18 k:ℤ)-((m:ℤ)-1)*z=(z:ℤ)-M18 k by linarith only [he]] at hc
  exact hc

theorem Hit18.strict {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime) (hd : p∣m) :
    i17 (p^1)< i17 m := by
  obtain ⟨e,b,hx⟩:=split17 h.pos hp
  have he:=hx.powpos hd
  have hb : 1<b:=by
    by_contra! h0
    have hg:=hx.pos
    have hh:=h.eq
    rw [hx.eq,show b=1 by omega,mul_one] at hh
    exact exclude_one_odd_prime k hp (h.odd.of_dvd_nat hd) he hh
  rw [hx.i]
  exact (i17_mono hp he).trans_lt (lt_mul_of_one_lt_right (i17_pos (Nat.pow_pos hp.pos)) (strict_i17 hb))

theorem Hit18.lowerD {k m : ℕ} (h : Hit18 k m) (hs : ¬(2:ℤ)∣S m) :
    998/1000 ≤ d17 m := by
  have hf:=h.twin hs
  obtain ⟨a,t,ht⟩:=split17 h.pos ep3
  have he : a=0 ∨ 4≤a:=by
    rcases Nat.eq_zero_or_pos a with h0|ha
    · exact Or.inl h0
    exact Or.inr (regular_one17 ep3 (by decide) ha
      (fun h1 => hs (h1.trans ht.left.sd)) (fun h1 => hf (h1.trans ht.left.fd)))
  have hu:=slope18 (h.odd.of_dvd_nat ht.right.dvd) ht.clear
    (fun h1=>hs (h1.trans ht.right.sd)) (fun h1=>hf (h1.trans ht.right.fd))
  have hl : 1≤d17 t:=by
    rw [d17,r17,one_le_div (pow_pos (i17_pos ht.pos) _)]
    rw [r17,le_div_iff₀ (pow_pos (i17_pos ht.pos) _)] at hu
    have hx : i17 t ≤ lift18 (i17 t):=by unfold lift18;linarith only [i17_one ht.pos]
    linarith only [hu,mul_le_mul_of_nonneg_right hx (sq_nonneg (i17 t))]
  rw [ht.d]
  simpa using mul_le_mul (gain3_low17 he) hl (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le


/-! ### Small -/

theorem Covered18.one {m z : ℕ} (h : Covered18 1 m z) : False := by
  have hl:=h.low
  have hz : ¬2∣z:=h.notfull
  have hh:=h.high
  have ht:=h.oddmod hz
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl ht
  have hi : (z:ℚ)<8:=by linarith only [hh]
  have hi' : z<8:=by exact_mod_cast hi
  have he : z=7:=by omega
  have hd:=h.toHit18.lowerD (h.oddS hz)
  have hb:=h.toHit18.ratio (by decide : 0<4) 3
  rw [h.val,he,f17_pp Nat.prime_two,F_two] at hb
  exact (hd.trans_lt hb).not_ge (by norm_num [M18])

theorem Covered18.two {m z : ℕ} (h : Covered18 2 m z) : z=10 := by
  have hl:=h.low
  have hz : ¬4∣z:=h.notfull
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<14:=by linarith only [hh]
  have hi' : z<14:=by exact_mod_cast hi
  by_contra! ht
  have h0 : ¬2∣z:=by omega
  have h4:=h.oddmod h0
  norm_num [M18] at h4
  have he : z=11:=by omega
  subst z
  have hs:=h.oddS h0
  have hf:=h.toHit18.twin hs
  have hv:=h.value
  norm_num [M18] at hv
  have h7 : 7∣m:=by omega
  have hi:=h.val
  have h3 : ¬3∣m:=by
    intro hd
    obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep3
    have ha:=regular_one17 ep3 (by decide) (hx.powpos hd)
      (fun h1=>hs (h1.trans hx.left.sd)) (fun h1=>hf (h1.trans hx.left.fd))
    obtain ⟨b,u,hy⟩:=split17 hx.pos ep7
    have hb:=hy.powpos (hx.from_prime ep7 (by decide) h7)
    have hh:=(twomin17 hx hy ha hb).trans_eq hi
    rw [i17_pp,i17_pp,ep3_4.1,ep7_1.1] at hh
    norm_num [M18] at hh
  have hb:=h.toHit18.ratio (by decide : 0<4) 2
  rw [hi,f17_pp Nat.prime_two,F_two] at hb
  have hd:=slope18 h.odd h3 hs hf
  rw [hi] at hd
  exact (hd.trans_lt hb).not_ge (by norm_num [M18,lift18])

theorem Hit18.both35 {k m : ℕ} (h : Hit18 k m) (h3 : 3∣m) (h5 : 5∣m) :
    8/5 ≤ i17 m := by
  obtain ⟨a,t,hx⟩:=split17 h.pos ep3
  obtain ⟨b,u,hy⟩:=split17 hx.pos ep5
  have ha:=hx.powpos h3
  have hb:=hy.powpos (hx.from_prime ep5 (by decide) h5)
  refine le_trans ?_ (twomin17 hx hy ha hb)
  rw [i17_pp,i17_pp,ep3_1.1,ep5_1.1];norm_num

theorem Covered18.three {m z : ℕ} (h : Covered18 3 m z) : False := by
  have hl:=h.low
  have hz : ¬8∣z:=h.notfull
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<26:=by linarith only [hh]
  have hi' : z<26:=by exact_mod_cast hi
  have ho : ¬2∣z → (4:ℤ)∣(z:ℤ)-15:=h.oddmod
  have he : z=18 ∨ z=20 ∨ z=19 ∨ z=22 ∨ z=23:=by omega
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  rcases he with rfl|rfl|ht
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep5 (by omega)).trans_eq hi
    rw [i17_pp,ep5_1.1] at hx;norm_num at hx
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep3 (by omega)).trans_eq hi
    rw [i17_pp,ep3_1.1] at hx;norm_num at hx
  · have h35 : 3∣m ∧ 5∣m := by
      rcases ht with rfl|rfl|rfl <;>norm_num at hv <;>omega
    have hh:=(h.toHit18.both35 h35.1 h35.2).trans_eq hi
    rcases ht with rfl|rfl|rfl <;>norm_num at hh

theorem Hit18.smallCover {k m : ℕ} (h : Hit18 k m) (hk : k≤3) :
    External18 k m ∨ (k=2 ∧ 7*S m=10*(m:ℤ)) := by
  by_cases he : External18 k m
  · exact Or.inl he
  obtain ⟨z,hz⟩:=h.covered he
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact (hz.notfull (one_dvd _)).elim
  · exact hz.one.elim
  · have hh:=hz.value
    rw [hz.two] at hh
    exact Or.inr ⟨rfl,by norm_num [M18] at hh;exact hh⟩
  · exact hz.three.elim


/-! ### Five -/

theorem low_one18 {p : ℕ} (hp : p.Prime) (hl : 5≤p) :
    84/100 ≤ r17 4 3 (p^1) := by
  have h : (5:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem Hit18.budget {k m : ℕ} (h : Hit18 k m)
    (hk : 1≤k) (h3 : ¬3∣m) (hs : ¬(4:ℤ)∣S m) :
    84/100*(906/1000)≤d17 m := by
  have ht : (4:ℤ)∣F m-S m:=
    (show (2:ℤ)^2∣2^(k+1) from pow_dvd_pow _ (by omega)).trans (dyadic_obstruction k h.odd h.eq)
  have hf : ¬(4:ℤ)∣F m:=by omega
  have hu : Charge17 4 3 (84/100) (906/1000) m:=by
    apply combine_charge17 (by norm_num) (by norm_num) h.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    have hl : 5≤p:=by
      have hp3 : p≠3:=by intro he;exact h3 (he ▸ hd)
      have h2:=hp.two_le
      have hpo:=Nat.odd_iff.mp ho;omega
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|hh
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using low_one18 hp hl)
    · exact charge_f17 (evenF17 hp ho 0) (loss_two5 hp hl)
    · exact (hs ((fourS17 hp ho 0).trans hx.sd)).elim
    · exact charge_zero17 (quartic17 hp (by omega) hh (Or.inl hl))
  simpa using budget17 (r:=1) (s:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hf hu

theorem Covered18.five {m z : ℕ} (h : Covered18 5 m z) : False := by
  have hl:=h.low
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<91:=by linarith only [hh]
  have hi' : z<91:=by exact_mod_cast hi
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  have h3 : ¬3∣m:=by
    intro h3
    have h7 : ¬7∣m:=by
      intro h7
      obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep3
      obtain ⟨b,u,hy⟩:=split17 hx.pos ep7
      have hx' := (twomin17 hx hy (hx.powpos h3) (hy.powpos (hx.from_prime ep7 (by decide) h7))).trans_eq hi
      rw [i17_pp,i17_pp,ep3_1.1,ep7_1.1] at hx'
      norm_num at hx'
      linarith only [hx',show (z:ℚ)<91 by exact_mod_cast hi']
    have h7z : 7∣z:=by
      have hd : (7:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
      exact (ep7.dvd_mul.mp (by exact_mod_cast hd : 7∣z*m)).resolve_right h7
    have h3z : 3∣z:=by
      have hd : (9:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
      have hh : 9∣z*m:=by exact_mod_cast hd
      obtain ⟨t,he⟩:=h3
      rw [he,mul_left_comm] at hh
      have hk : 3∣z*t:=(Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp hh
      exact (ep3.dvd_mul.mp hk).resolve_right (fun ht=>h.toHit18.exceptionOnce
        (by rw [he,pow_two];exact Nat.mul_dvd_mul_left _ ht))
    have hx:=(h.toHit18.strict ep3 h3).trans_eq hi
    rw [i17_pp,ep3_1.1] at hx
    norm_num at hx
    have hb : (84:ℚ)<z:=by linarith only [hx]
    have hb' : 84<z:=by exact_mod_cast hb
    omega
  have hd : (9:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
  have h9 : 9∣z:=((ep3.coprime_iff_not_dvd.mpr h3).pow_left 2).dvd_of_dvd_mul_right
    (by exact_mod_cast hd : 9∣z*m)
  rcases (show z=72 ∨ z=81 ∨ z=90 by omega) with rfl|rfl|rfl
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep7 (by omega)).trans_eq hi
    rw [i17_pp,ep7_1.1] at hx;norm_num at hx
  · have hh:=h.oddmod (by decide)
    norm_num [M18] at hh
  · norm_num at hv hi
    have ho:=Nat.odd_iff.mp h.odd
    have hb:=h.toHit18.budget (by decide) h3 (by omega)
    have hg:=h.toHit18.ratio (by decide : 0<4) 3
    rw [hi,f17_pp Nat.prime_two,F_two] at hg
    exact (hb.trans_lt hg).not_ge (by norm_num)

theorem Hit18.firstOdd {k m : ℕ} (h : Hit18 k m) (hk : k=0 ∨ k=1 ∨ k=3 ∨ k=5) :
    External18 k m := by
  by_contra he
  obtain ⟨z,hz⟩:=h.covered he
  rcases hk with rfl|rfl|rfl|rfl
  · exact hz.notfull (one_dvd _)
  · exact hz.one
  · exact hz.three
  · exact hz.five


/-! ### Band -/

theorem Hit18.twoFactors {k m : ℕ} (h : Hit18 k m) : 2≤m.primeFactors.card := by
  by_contra! hh
  obtain ⟨p,e,hp,hm⟩:=one_block6 h.big (by omega)
  have ho:=h.odd.of_dvd_nat (show p∣m by rw [hm];exact dvd_pow_self _ (Nat.succ_ne_zero _))
  have heq:=h.eq
  rw [hm] at heq
  exact exclude_one_odd_prime k hp ho (Nat.succ_pos _) heq

theorem Hit18.layer {k m : ℕ} (h : Hit18 k m) :
    H m < ((m.divisors.card:ℤ)-(2:ℤ)^(m.primeFactors.card-1))*(S m-m) := by
  have ht:=support_cut6 h.big h.twoFactors
  dsimp only at ht
  rw [D_eq h.pos,P] at ht
  unfold H P
  linarith only [ht]

theorem Hit18.layer2 {k m : ℕ} (h : Hit18 k m) :
    H m < ((m.divisors.card:ℤ)-2)*(S m-m) := by
  have hm:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hm
  have hs : (m:ℤ)<S m:=by exact_mod_cast hm
  have h2 : (2:ℤ)≤(2:ℤ)^(m.primeFactors.card-1):=by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2)
      (show 1≤m.primeFactors.card-1 by have:=h.twoFactors;omega)
  exact h.layer.trans_le (mul_le_mul_of_nonneg_right (by linarith only [h2]) (sub_nonneg.mpr hs.le))

theorem Hit18.lower {k m : ℕ} (h : Hit18 k m) :
    (M18 k:ℤ)*m<(E18 k:ℤ)*(S m-m) := by
  have hm:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hm
  have hs : (m:ℤ)<S m:=by exact_mod_cast hm
  have he : M18 k≤E18 k:=by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · decide
    rw [E18.split]
    exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_right _ _)
  have hub:=mul_le_mul_of_nonneg_right (show (M18 k:ℤ)≤E18 k by exact_mod_cast he) (sub_nonneg.mpr hs.le)
  have ht:=mul_lt_mul_of_pos_left h.layer2 (show (0:ℤ)<E18 k by exact_mod_cast E18.pos _)
  have heq:=h.line
  unfold P at heq
  have hτ:=tau_floor6 h.pos
  have hw : 2^2≤m.divisors.card:=(Nat.pow_le_pow_right (by decide : 0<2) h.twoFactors).trans hτ
  apply lt_of_mul_lt_mul_right _ (by omega : (0:ℤ)≤(m.divisors.card:ℤ)-1)
  linarith only [ht,heq,hub]

/-- For the denominator s of S(m)/m in lowest terms (or any denominator
dividing m), the numerator exceeds s by at least three. -/
theorem Hit18.minNumerator {k m s a : ℕ} (h : Hit18 k m) (hs : s∣m)
    (hr : (s:ℤ)*S m=(a:ℤ)*m) : s+3≤a := by
  have h0:=h.pos
  have hs0:=Nat.pos_of_dvd_of_pos hs h0
  have h1 : i17 m=(a:ℚ)/s:=by
    rw [i17,div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast hr
  have ha:=strict_i17 h.big
  rw [h1,one_lt_div (by positivity)] at ha
  have ha' : s<a:=by exact_mod_cast ha
  have hs1 : s≠1:=by
    intro hh;rw [hh,Nat.cast_one,one_mul,mul_comm] at hr
    exact h.missS ⟨a,by exact_mod_cast hr⟩
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hs1
  have hh:=(h.strict hp (hd.trans hs)).trans_eq h1
  rw [i17_pp,pponeS17 hp] at hh
  have hp0:=hp.pos
  norm_num at hh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have h2 : (1+p)*s<a*p:=by exact_mod_cast hh
  have h3:=Nat.le_of_dvd hs0 hd
  have ha2 : s+1<a:=by nlinarith
  by_contra! ht
  have ha3 : a=s+2:=by omega
  have hm:=Nat.odd_iff.mp h.odd
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hs)
  have hh : ¬(2:ℤ)∣S m:=by
    intro he
    have hu := dvd_mul_of_dvd_right he (s:ℤ)
    rw [hr] at hu
    have hx:=Nat.prime_two.dvd_mul.mp (by exact_mod_cast hu : 2∣a*m)
    omega
  obtain ⟨u,v,_⟩:=four_global18 h.odd hh (h.twin hh)
  have hx:=dvd_sub (dvd_mul_of_dvd_left u (s:ℤ)) (dvd_mul_of_dvd_left v (a:ℤ))
  rw [show (S m-1)*(s:ℤ)-((m:ℤ)-1)*a=(a:ℤ)-s by linarith only [hr]] at hx
  omega

theorem Hit18.denominator {k m s a : ℕ} (h : Hit18 k m) (hs : s∣m)
    (hr : (s:ℤ)*S m=(a:ℤ)*m) : 3*k≤2*s+1 := by
  have hn:=h.minNumerator hs hr
  have hh:=mul_lt_mul_of_pos_left h.tight
    (show (0:ℤ)<s by exact_mod_cast Nat.pos_of_dvd_of_pos hs h.pos)
  have ht:=congrArg (fun x:ℤ=>(k:ℤ)^2*x) hr
  have hl : (k:ℤ)^2*a<((k:ℤ)+1)^2*s:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg m)
    linarith only [hh,ht]
  have ha : (s:ℤ)+3≤a:=by exact_mod_cast hn
  have hz : 3*(k:ℤ)^2<(2*(k:ℤ)+1)*s:=by
    linarith only [hl,mul_le_mul_of_nonneg_left ha (sq_nonneg (k:ℤ))]
  by_contra! he
  have hb : 2*(s:ℤ)+2≤3*k:=by omega
  linarith only [hz,mul_le_mul_of_nonneg_left hb (show (0:ℤ)≤2*(k:ℤ)+1 by positivity),
    Int.natCast_nonneg k]


/-! ### Half -/

theorem Hit18.notpower {k m : ℕ} (h : Hit18 k m) : ¬∃ i : ℕ, 2^k*m=2^i := by
  rintro ⟨i,hi⟩
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h.big.ne'
  have hu : p∣2^i:=hi ▸ (hd.trans (dvd_mul_left _ _))
  have h2 : p=2:=(Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hu) |>.resolve_left hp.ne_one
  have ho:=Nat.odd_iff.mp h.odd
  subst p;omega

theorem Covered18.bound2 {k m z : ℕ} (h : Covered18 k m z) : 2*2^k<z := by
  have hv:=(solution_band6 h.toHit18.full h.toHit18.notpower h.eq).2.2.1
  rw [h.fullEq,Nat.cast_mul,←mul_assoc] at hv
  have hh:=lt_of_mul_lt_mul_right hv (Int.natCast_nonneg m)
  exact_mod_cast hh

theorem Covered18.high9 {k m z : ℕ} (h : Covered18 k m z) (hk : 9≤k) :
    2*z<5*2^k := by
  have hh:=h.toHit18.im hk
  rw [h.val,f17_pp Nat.prime_two,F_two] at hh
  have hv:= (div_lt_iff₀ (by exact_mod_cast M18.pos k : (0:ℚ)<M18 k)).mp hh
  have hs : M18 k<2*2^k:=by
    rw [M18,pow_succ]
    have : 0<2^k:=by positivity
    omega
  have hs' : (M18 k:ℚ)<2*(2:ℚ)^k:=by exact_mod_cast hs
  norm_num at hv
  have h5 : (2:ℚ)*z<5*2^k:=by linarith only [hv,hs',Nat.cast_nonneg (α:=ℚ) (M18 k)]
  exact_mod_cast h5

theorem Covered18.high4 {k m z : ℕ} (h : Covered18 k m z) (hk : 4≤k) :
    2*z<7*2^k := by
  have hh:=h.toHit18.im hk
  rw [h.val,f17_pp Nat.prime_two,F_two] at hh
  have hv:= (div_lt_iff₀ (by exact_mod_cast M18.pos k : (0:ℚ)<M18 k)).mp hh
  have hs : M18 k<2*2^k:=by
    rw [M18,pow_succ]
    have : 0<2^k:=by positivity
    omega
  have hs' : (M18 k:ℚ)<2*(2:ℚ)^k:=by exact_mod_cast hs
  norm_num at hv
  have h5 : (2:ℚ)*z<7*2^k:=by linarith only [hv,hs',Nat.cast_nonneg (α:=ℚ) (M18 k)]
  exact_mod_cast h5

theorem Covered18.eight {m : ℕ} (h : Covered18 8 m 640) : False := by
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  have h7 : 7∣m:=by omega
  obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep7
  have ha:=hx.powpos h7
  have h1 : a=1:=by
    by_contra! he
    have hz:=r17sat ep7 2 1 (show 2≤a by omega)
    have hr:=h.toHit18.ratio (by decide : 0<2) 1
    rw [hi,hx.r,f17_pp Nat.prime_two,F_two] at hr
    have hm:=mul_le_mul hz (z17_min hx.pos) (by norm_num) (r17_pos 2 1 (Nat.pow_pos ep7.pos)).le
    rw [mul_one,f17_pp ep7,ep7_2.2] at hm
    exact (hm.trans_lt hr).not_ge (by norm_num)
  subst a
  have hd : D (2^8*m)=0:=sub_eq_zero.mpr h.eq
  have hc:=(Nat.coprime_two_left.mpr h.odd).pow_left 8
  rw [D_eq h.toHit18.full,h.fullEq,F_mul hc,P_mul hc,P_pp Nat.prime_two,F_two,
    hx.f,ep7_1.2,P] at hd
  norm_num at hd
  ring_nf at hd
  have hh : 3∣m:=by omega
  have :=h.toHit18.pmin ep3 hh
  omega

theorem Covered18.seven {m : ℕ} (h : Covered18 7 m 320) : False := by
  have hv:=h.value
  norm_num [M18] at hv
  have :=h.toHit18.pmin ep3 (by omega)
  omega

theorem Covered18.half {k m z : ℕ} (h : Covered18 k m z) (hd : 2^k∣2*z) :
    (k=2 ∨ k=4 ∨ k=6) ∧ 2*z=5*2^k := by
  rcases Nat.lt_or_ge k 4 with hk|hk
  · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact (h.notfull (one_dvd _)).elim
    · exact h.one.elim
    · rw [h.two];norm_num
    · exact h.three.elim
  have hl:=h.bound2
  have hu:=h.high4 hk
  obtain ⟨a,ha⟩:=hd
  have hl' : 4<a:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    rw [←ha];omega
  have hu' : a<7:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    rw [←ha];omega
  have he : a=5:=by
    by_contra! hh
    have : a=6:=by omega
    rw [this] at ha
    exact h.notfull ⟨3,by omega⟩
  have h5 : 2*z=5*2^k:=by rw [ha,he,Nat.mul_comm]
  have hk' : k<9:=by
    by_contra! hh
    exact (h.high9 hh).ne h5
  refine ⟨?_,h5⟩
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp
  · exact h.five.elim
  · simp
  · norm_num at h5
    have : z=320:=by omega
    subst z;exact h.seven.elim
  · norm_num at h5
    have : z=640:=by omega
    subst z;exact h.eight.elim

theorem Hit18.half {k m : ℕ} (h : Hit18 k m) (hd : 2^k*m∣2*σ 1 (2^k*m)) :
    (k=2 ∨ k=4 ∨ k=6) ∧ 2*S (2^k*m)=5*(↑(2^k*m:ℕ):ℤ) := by
  have hh : m∣σ 1 (2^k*m):=(Nat.coprime_two_right.mpr h.odd).dvd_of_dvd_mul_left
    ((dvd_mul_left m (2^k)).trans hd)
  obtain ⟨z,hz⟩:=h.covered (mt h.external_iff.mp (not_not.mpr hh))
  have he : σ 1 (2^k*m)=z*m := by exact_mod_cast hz.fullEq
  rw [he,←Nat.mul_assoc,Nat.mul_dvd_mul_iff_right h.pos] at hd
  obtain ⟨hk,h5⟩:=hz.half hd
  refine ⟨hk,?_⟩
  have hx : 2*(z:ℤ)=5*(2:ℤ)^k:=by exact_mod_cast h5
  rw [hz.fullEq,Nat.cast_mul,Nat.cast_pow]
  push_cast;linarith only [congrArg (fun w:ℤ=>w*m) hx]


/-! ### Result -/

theorem Hit18.reduced {k m : ℕ} (h : Hit18 k m) :
    let g:=Nat.gcd m (σ 1 m)
    let s:=m/g
    let z:=(σ 1 m)/g
    s.Coprime z ∧ s+3≤z ∧ 3*k≤2*s+1 := by
  let g:=Nat.gcd m (σ 1 m)
  let s:=m/g
  let z:=(σ 1 m)/g
  have hg : 0<g:=Nat.gcd_pos_of_pos_left _ h.pos
  have hc : s.Coprime z:=Nat.coprime_div_gcd_div_gcd hg
  have hs : s*g=m:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hz : z*g=σ 1 m:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd : s∣m:=⟨g,hs.symm⟩
  have he : (s:ℤ)*S m=(z:ℤ)*m:=by
    have hh : s*σ 1 m=z*m:=by rw [←hz,←hs];ring
    exact_mod_cast hh
  exact ⟨hc,h.minNumerator hd he,h.denominator hd he⟩

/-- The original equivalence for all solutions whose full abundancy has
denominator at most two, outside the three specified valuations of two. -/
theorem conjecture_half18 (k : ℕ) {m : ℕ} (ho : Odd m)
    (hd : 2^k*m∣2*σ 1 (2^k*m)) (hk : k≠2 ∧ k≠4 ∧ k≠6) :
    a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t : ℕ, 2^k*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1 : m=1
  · exact ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have := Nat.odd_iff.mp ho;omega,ha⟩
  have :=(h.half hd).1
  omega

/-- In the denominator-two branch, the ratio itself is forced to be 5/2.
This does not assert that such a nontrivial solution exists. -/
theorem half_alternatives18 (n : ℕ) (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : n∣2*σ 1 n) :
    (∃ t : ℕ, n=2^t) ∨ (2*S n=5*(n:ℤ) ∧ ∃ k m : ℕ, n=2^k*m ∧ Odd m ∧ (k=2 ∨ k=4 ∨ k=6)) := by
  obtain ⟨k,m,ho,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases h1 : m=1
  · exact Or.inl ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have := Nat.odd_iff.mp ho;omega,ha⟩
  obtain ⟨hk,h5⟩:=h.half hd
  exact Or.inr ⟨h5,k,m,rfl,ho,hk⟩



/-! ## Uniform signs at three and constraints for 64 times an odd integer
Self-contained file. Does not settle all cases of the unrestricted conjecture.
Key statements: Six19.noSecond, Six19.hasSeven, Six19.progression,
trichotomy19, Six19.variable, Six19.pattern, half19, conjecture_six19.
-/

/-! ### Wallet -/
set_option maxHeartbeats 3200000

/-- A price attached to each of the exceptional primes is payable at
most once. This handles unboundedly many prime factors outside the list. -/
def Coupons19 (T : Finset ℕ) (w : ℕ→ℚ) (n : ℕ) :=
  ∏ p∈T,if p∣n then w p else 1

structure Prices19 (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) : Prop where
  special : ∀ p∈T, Nat.Prime p ∧ 0<w p ∧ w p≤1
  s0 : 0<s
  f0 : 0<f
  t0 : 0<t
  s1 : s≤1
  f1 : f≤1
  t1 : t≤1

theorem Prices19.pos {T w s f t} (h : Prices19 T w s f t) (n : ℕ) : 0<Coupons19 T w n := by
  apply Finset.prod_pos
  intro p hp
  split_ifs
  · exact (h.special p hp).2.1
  · exact zero_lt_one

theorem Prices19.one {T w s f t} (h : Prices19 T w s f t) : Coupons19 T w 1=1 := by
  apply Finset.prod_eq_one;intro p hp
  exact if_neg (fun hu=>(h.special p hp).1.ne_one (Nat.eq_one_of_dvd_one hu))

theorem Prices19.floor {T w s f t} (h : Prices19 T w s f t) (n : ℕ) :
    ∏ p∈T,w p ≤ Coupons19 T w n := by
  apply Finset.prod_le_prod
  · intro p hp;exact (h.special p hp).2.1.le
  · intro p hp;split_ifs
    · exact le_rfl
    · exact (h.special p hp).2.2

theorem Prices19.pp {T w s f t} (h : Prices19 T w s f t)
    {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    Coupons19 T w (p^e)=(if p∈T then w p else 1) := by
  have hx (q : ℕ) (hq : q∈T) (hne : q≠p) : ¬q∣p^e:=by
    intro hd
    have hh:=(h.special q hq).1
    exact hne ((Nat.dvd_prime hp).mp (hh.dvd_of_dvd_pow hd) |>.resolve_left hh.ne_one)
  unfold Coupons19
  split_ifs with hu
  · rw [Finset.prod_eq_single_of_mem p hu (fun q hq hn=>if_neg (hx q hq hn)),if_pos (dvd_pow_self _ he.ne')]
  · apply Finset.prod_eq_one; intro q hq
    exact if_neg (hx q hq (fun he=>hu (he ▸ hq)))

theorem Prices19.mul {T w s f t} (h : Prices19 T w s f t)
    {x y : ℕ} (hc : x.Coprime y) :
    Coupons19 T w (x*y)=Coupons19 T w x * Coupons19 T w y := by
  rw [Coupons19,Coupons19,Coupons19,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro p hp
  have hp':=(h.special p hp).1
  simp only [hp'.dvd_mul]
  by_cases h1 : p∣x
  · have h2:=hp'.coprime_iff_not_dvd.mp (hc.of_dvd_left h1)
    simp [h1,h2]
  · simp [h1]

def Wallet19 (u v : ℕ) (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) (n : ℕ) : Prop :=
  ∃ i j l : ℕ, (2:ℤ)^i∣S n ∧ (2:ℤ)^j∣F n ∧ 5^l∣n.divisors.card ∧
    Coupons19 T w n * (s^i*f^j*t^l) ≤ r17 u v n

def Local19 (u v : ℕ) (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) (p e : ℕ) : Prop :=
  ∃ i j l : ℕ, (2:ℤ)^i∣S (p^e) ∧ (2:ℤ)^j∣F (p^e) ∧ 5^l∣e+1 ∧
    (if p∈T then w p else 1) * (s^i*f^j*t^l) ≤ r17 u v (p^e)

theorem Prices19.combine {u v T w s f t} (h : Prices19 T w s f t)
    {n : ℕ} (hn : 0<n)
    (localc : ∀ p e, Nat.Prime p → 0<e → Part17 n (p^e) → Local19 u v T w s f t p e) :
    Wallet19 u v T w s f t n := by
  have hs:=h.s0
  have hf:=h.f0
  have ht:=h.t0
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,0,by simp,by simp,by simp,by simp [h.one,r17_one]⟩
  | prime_pow p e hp he =>
    obtain ⟨i,j,l,ha,hb,hc,hd⟩:=localc p e hp he (Part17.refl _)
    exact ⟨i,j,l,ha,hb,(by rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range];exact hc),
      by rw [h.pp hp he];exact hd⟩
  | coprime x y hx hy hc ix iy =>
    have hx0 : 0<x:=by omega
    have hy0 : 0<y:=by omega
    have hpx : Part17 (x*y) x:=⟨_,hc,rfl⟩
    have hpy : Part17 (x*y) y:=⟨_,hc.symm,Nat.mul_comm _ _⟩
    obtain ⟨i,j,l,h1,h2,h3,h4⟩:=ix hx0 (fun p e hp he hh=>localc p e hp he (hpx.trans hh))
    obtain ⟨a,b,c,h5,h6,h7,h8⟩:=iy hy0 (fun p e hp he hh=>localc p e hp he (hpy.trans hh))
    refine ⟨i+a,j+b,l+c,?_,?_,?_,?_⟩
    · rw [pow_add,S_mul hc];exact mul_dvd_mul h1 h5
    · rw [pow_add,F_mul hc];exact mul_dvd_mul h2 h6
    · rw [pow_add,hc.card_divisors_mul];exact mul_dvd_mul h3 h7
    · rw [h.mul hc,pow_add,pow_add,pow_add,r17_mul hc]
      have hq:=h.pos y
      have hr:=mul_le_mul h4 h8 (by positivity) (r17_pos u v hx0).le
      apply le_trans _ hr;exact le_of_eq (by ring)

theorem Prices19.finish {u v T w s f t} (h : Prices19 T w s f t)
    {n I J L : ℕ} (hs : ¬(2:ℤ)^(I+1)∣S n) (hf : ¬(2:ℤ)^(J+1)∣F n)
    (ht : ¬5^(L+1)∣n.divisors.card) (hc : Wallet19 u v T w s f t n) :
    (∏ p∈T,w p) * (s^I*f^J*t^L) ≤ r17 u v n := by
  obtain ⟨i,j,l,h1,h2,h3,h4⟩:=hc
  have hi : i≤I:=le_of_not_gt (fun h=>hs ((pow_dvd_pow _ h).trans h1))
  have hj : j≤J:=le_of_not_gt (fun h=>hf ((pow_dvd_pow _ h).trans h2))
  have hl : l≤L:=le_of_not_gt (fun h=>ht ((pow_dvd_pow _ h).trans h3))
  have s0:=h.s0
  have f0:=h.f0
  have t0:=h.t0
  exact (mul_le_mul (h.floor n) (mul_le_mul
    (mul_le_mul (pow_le_pow_of_le_one s0.le h.s1 hi) (pow_le_pow_of_le_one f0.le h.f1 hj)
      (by positivity) (by positivity)) (pow_le_pow_of_le_one t0.le h.t1 hl)
    (by positivity) (by positivity)) (by positivity) (h.pos n).le).trans h4

theorem Prices19.no5 {u v T w s f} (h : Prices19 T w s f 1)
    {n I J : ℕ} (hn : 0<n) (hs : ¬(2:ℤ)^(I+1)∣S n) (hf : ¬(2:ℤ)^(J+1)∣F n)
    (hc : Wallet19 u v T w s f 1 n) :
    (∏ p∈T,w p) * (s^I*f^J) ≤ r17 u v n := by
  have hτ : 0<n.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  have ht : ¬5^(n.divisors.card+1)∣n.divisors.card:=by
    intro hd
    have hh:=Nat.le_of_dvd hτ hd
    have hi : n.divisors.card<2^n.divisors.card:=Nat.lt_two_pow_self
    have hu:=(Nat.pow_le_pow_left (by decide : 2≤5) n.divisors.card).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    omega
  simpa using h.finish hs hf ht hc

theorem Prices19.face {T w s f t} (h : Prices19 T w s f t) (p : ℕ) :
    (if p∈T then w p else 1)≤1 := by
  split_ifs with hp
  · exact (h.special p hp).2.2
  · exact le_rfl

theorem Prices19.basic {u v T w s f t p e} (h : Prices19 T w s f t)
    (hh : 1≤r17 u v (p^e)) : Local19 u v T w s f t p e := by
  exact ⟨0,0,0,by simp,by simp,by simp,by simpa using (h.face p).trans hh⟩


/-! ### Core -/
set_option maxHeartbeats 3200000

structure Six19 (m : ℕ) extends Hit18 6 m where
  sm : 127*S m=160*(m:ℤ)

theorem Six19.ival {m : ℕ} (h : Six19 m) : i17 m=160/127 := by
  have hc : Covered18 6 m 160:=⟨h.toHit18,by norm_num [M18];exact h.sm⟩
  simpa [M18] using hc.val

theorem Six19.rmax {m u : ℕ} (h : Six19 m) (hu : 0<u) (v : ℕ) :
    r17 u v m<(896/769)^u/(160/127)^v := by
  have hh:=h.toHit18.ratio hu v
  rw [h.ival,f17_pp Nat.prime_two,F_two] at hh
  norm_num at hh;exact hh

theorem Six19.formula {m : ℕ} (h : Six19 m) :
    769*F m=(896*(m.divisors.card:ℤ)-160)*m := by
  have hh:=h.toHit18.line
  norm_num [M18,E18,H,P] at hh
  linarith only [hh,h.sm]

theorem Six19.keepS {m : ℕ} (h : Six19 m) : ¬(64:ℤ)∣S m := by
  have ho:=Nat.odd_iff.mp h.odd
  have hh:=h.sm
  omega

theorem Six19.keepF {m : ℕ} (h : Six19 m) : ¬(64:ℤ)∣F m := by
  have ho:=Nat.odd_iff.mp h.odd
  have hh:=h.formula
  ring_nf at hh
  omega

theorem Six19.no3 {m : ℕ} (h : Six19 m) : ¬3∣m := by
  intro hd;have :=h.toHit18.pmin ep3 hd;omega

theorem Six19.no3S {m : ℕ} (h : Six19 m) : ¬(3:ℤ)∣S m := by
  have hs:=h.sm; have hn:=h.no3;omega

theorem Six19.no3F {m : ℕ} (h : Six19 m) (ht : 3∣m.divisors.card) : ¬(3:ℤ)∣F m := by
  have hn:=h.no3
  have hh:=h.formula
  obtain ⟨a,ha⟩:=ht
  rw [ha] at hh;push_cast at hh;ring_nf at hh
  omega

theorem Six19.no5 {m : ℕ} (h : Six19 m) : ¬5∣m := by
  intro hd
  obtain ⟨b,t,ht⟩:=split17 h.toHit18.pos ep5
  have hb:=ht.powpos hd
  rcases (show b=1 ∨ b=2 ∨ 3≤b by omega) with rfl|rfl|h3
  · exact h.no3S ((show (3:ℤ)∣S (5^1) by rw [ep5_1.1];decide).trans ht.left.sd)
  · have hs:=h.sm
    rw [ht.s,ep5_2.1] at hs
    obtain ⟨b,y,hy⟩:=split17 ht.pos ep31
    have h1:=hy.powpos (ht.from_prime ep31 (by decide) (by omega))
    have hi:=(twomin17 ht hy le_rfl h1).trans_eq h.ival
    rw [i17_pp,i17_pp,ep5_2.1,ep31_1.1] at hi;norm_num at hi
  · have hh:=h.toHit18.fm
    have hx : 1≤f17 t:=by
      rw [f17,one_le_div (by exact_mod_cast p5_pos ht.pos)]
      exact_mod_cast P_le_F ht.pos
    have hf : f17 (5^3)≤f17 m:=by
      rw [ht.eq,f17_mul (ht.cop.pow_left _)]
      exact (f17_mono ep5 h3).trans (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep5.pos)).le hx)
    have hu:=(mul_le_mul_of_nonneg_left hf (f17_pos (by decide : 0<2^6)).le).trans_lt hh
    rw [f17_pp Nat.prime_two,f17_pp ep5,ep5_3.2,F_two] at hu;norm_num at hu

theorem Six19.p7 {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) : 7≤p := by
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hd)
  have h2:=hp.two_le
  have h3 : p≠3:=by rintro rfl;exact h.no3 hd
  have h5 : p≠5:=by rintro rfl;exact h.no5 hd
  omega

theorem Six19.has127 {m : ℕ} (h : Six19 m) : 127∣m := by have :=h.sm;omega

theorem Six19.no11sq {m : ℕ} (h : Six19 m) : ¬Part17 m (11^2) := by
  rintro ⟨t,ht,he⟩
  have hs:=h.sm
  have hp : Nat.Prime 11:=by decide
  have hs11 : S (11^2)=133:=by
    rw [S_step hp 1,pponeS17 hp];norm_num
  rw [he,S_mul ht,hs11] at hs
  have ht' : 0<t:=by have:=h.toHit18.pos;norm_num at he;omega
  obtain ⟨a,x,hx⟩:=split17 ht' ep7
  have ha:=hx.powpos (by norm_num at he;omega)
  have hp' : Nat.Prime 19:=by decide
  obtain ⟨b,y,hy⟩:=split17 hx.pos hp'
  have hb:=hy.powpos (hx.from_prime hp' (by decide) (by norm_num at he;omega))
  have hlow:=twomin17 hx hy ha hb
  have hi:=h.ival
  rw [he,i17_mul ht,i17_pp,hs11] at hi
  rw [i17_pp,i17_pp,ep7_1.1,pponeS17 hp'] at hlow
  norm_num at hi hlow;linarith

theorem Six19.first {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hx : Part17 m (p^1)) :
    p%3=1 ∧ ¬3∣m.divisors.card := by
  have h3 : ¬3∣p:=fun ht=>h.no3 (ht.trans (hx.pd (by decide)))
  have hs : ¬(3:ℤ)∣S (p^1):=fun ht=>h.no3S (ht.trans hx.sd)
  rw [pponeS17 hp] at hs
  have h1 : p%3=1:=by omega
  refine ⟨h1,?_⟩
  intro hd
  exact h.no3F hd ((show (3:ℤ)∣F (p^1) by rw [pponeF17 hp];exact ⟨2*((p:ℤ)/3)+1,by omega⟩).trans hx.fd)

theorem Six19.second {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hx : Part17 m (p^2)) :
    17≤p ∧ p≠19 := by
  have hl:=h.p7 hp (hx.pd (by decide))
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have hs : ¬(3:ℤ)∣S (p^2):=fun ht=>h.no3S (ht.trans hx.sd)
  rw [S_step hp 1,pponeS17 hp] at hs
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have h11 : p≠11:=by rintro rfl;exact h.no11sq hx
  have h15 : p≠15:=by rintro rfl;exact (by decide : ¬Nat.Prime 15) hp
  constructor
  · by_contra! h0
    rcases (show p=7 ∨ p=13 by omega) with rfl|rfl <;> norm_num at hs
  · rintro rfl;norm_num at hs


/-! ### Poly -/
set_option maxHeartbeats 3200000

theorem two19 {p : ℕ} (hp : p.Prime) :
    r17 7 5 (p^2)=((1+2*p+3*p^2:ℚ)/(p^2*3:ℚ))^7/(((1+p+p^2:ℚ)/p^2)^5) := by
  have hs : S (p^2)=1+(p:ℤ)+p^2 := by
    rw [S_step hp 1,S_step hp 0];norm_num [S]
  have hf : F (p^2)=1+2*(p:ℤ)+3*p^2 := by
    rw [F_step hp 1,F_step hp 0,P_pp hp 1,P_pp hp 2];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem low72_29 {p : ℕ} (hp : p.Prime) (hl : 29≤p) :
    9866/10000 ≤ r17 7 5 (p^2) := by
  have h : (29:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [two19 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity

theorem low91_73 {p : ℕ} (hp : p.Prime) (hl : 73≤p) :
    9667/10000 ≤ r17 9 7 (p^1) := by
  have h : (73:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity

theorem low61_73 {p : ℕ} (hp : p.Prime) (hl : 73≤p) :
    9732/10000 ≤ r17 6 5 (p^1) := by
  have h : (73:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity




/-! ### Affine -/
set_option maxHeartbeats 3200000

theorem high7_3 {p e : ℕ} (hp : p.Prime) (hl : 11≤p) (he : 3≤e) :
    1≤r17 7 5 (p^e) := by
  have hl' : (11:ℚ)≤p:=by exact_mod_cast hl
  have he' : (3:ℚ)≤e:=by exact_mod_cast he
  have hx : (7/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 7)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high7_4 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 4≤e) :
    1≤r17 7 5 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  have hx : (7/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 7)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high9_4 {p e : ℕ} (hp : p.Prime) (hl : 11≤p) (he : 4≤e) :
    1≤r17 9 7 (p^e) := by
  have hl' : (11:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  have hx : (9/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high9_5 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 5≤e) :
    1≤r17 9 7 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (5:ℚ)≤e:=by exact_mod_cast he
  have hx : (9/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high6_6 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 6≤e) :
    1≤r17 6 5 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (6:ℚ)≤e:=by exact_mod_cast he
  have hx : (6/1:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part9_3 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9749/10000≤r17 9 7 (p^3) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (15/4:ℚ)*p≤((3:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=3) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=3))
  have hu : i17 (p^3) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9749:ℚ)/10000≤1-(2/5:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part6_3 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9624/10000≤r17 6 5 (p^3) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (15/4:ℚ)*p≤((3:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=3) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=3))
  have hu : i17 (p^3) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9624:ℚ)/10000≤1-(3/5:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part6_4 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9828/10000≤r17 6 5 (p^4) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (80/17:ℚ)*p≤((4:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=4) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=4))
  have hu : i17 (p^4) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9828:ℚ)/10000≤1-(11/40:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith



/-! ### Square -/
set_option maxHeartbeats 3200000

def w7_19 (p : ℕ) : ℚ := if p=17 then 9752/9866 else 9826/9866

theorem price7_19 : Prices19 {17,23} w7_19 1 (9866/10000) 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact ⟨by decide,by norm_num [w7_19],by norm_num [w7_19]⟩
  all_goals norm_num

theorem Six19.noSecond {m : ℕ} (h : Six19 m) : ¬AnyTwo17 m := by
  rintro ⟨y,hy,hy2⟩
  have h3 : 3∣m.divisors.card:=hy2.td hy
  have hh : Wallet19 7 5 {17,23} w7_19 1 (9866/10000) 1 m:=by
    apply price7_19.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    have hl:=h.p7 hp hd
    have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
    have hp2:=Nat.odd_iff.mp ho
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|he'
    · exact ((h.first hp hx).2 h3).elim
    · refine ⟨0,1,0,by simp,by simpa using evenF17 hp ho 0,by simp,?_⟩
      obtain ⟨h17,h19⟩:=h.second hp hx
      have h21 : p≠21:=by rintro rfl;exact (by decide : ¬Nat.Prime 21) hp
      have h25 : p≠25:=by rintro rfl;exact (by decide : ¬Nat.Prime 25) hp
      have h27 : p≠27:=by rintro rfl;exact (by decide : ¬Nat.Prime 27) hp
      rcases (show p=17 ∨ p=23 ∨ 29≤p by omega) with rfl|rfl|hl'
      · rw [two19 hp];norm_num [w7_19]
      · rw [two19 hp];norm_num [w7_19]
      · have ht:=price7_19.face p
        simp only [pow_zero,pow_one,one_mul,mul_one]
        exact (mul_le_of_le_one_left (by norm_num) ht).trans (low72_29 hp hl')
    · apply price7_19.basic
      rcases (show p=7 ∨ 11≤p by omega) with rfl|hl'
      · rw [r17,f17_pp ep7,i17_pp,ep7_3.1,ep7_3.2];norm_num
      exact high7_3 hp hl' le_rfl
    · exact price7_19.basic (high7_4 hp hl he')
  have hl:=price7_19.no5 (I:=5) (J:=5) h.toHit18.pos h.keepS h.keepF hh
  have hu:=h.rmax (by decide : 0<7) 5
  exact (hl.trans_lt hu).not_ge (by norm_num [w7_19,Finset.prod_insert,Finset.prod_singleton])

theorem Six19.after2 {m : ℕ} (h : Six19 m) {p : ℕ} (hp : p.Prime) (hx : Part17 m (p^2)) :
    False := h.noSecond ⟨p,hp,hx⟩


/-! ### Thirteen -/
set_option maxHeartbeats 3200000

theorem ef19 {m : ℕ} (hm : 0<m) : f17 m≤ i17 m := by
  have hd : F m≤(m.divisors.card:ℤ)*S m := by
    rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hl:=Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' (Nat.dvd_of_mem_divisors hi))
    rw [P,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Int.natCast_nonneg _)
  have hh : (F m:ℚ)≤(m.divisors.card:ℚ)*S m:=by exact_mod_cast hd
  rw [f17,i17,div_le_div_iff₀ (by exact_mod_cast p5_pos hm) (by positivity),P]
  unfold S at hh ⊢
  push_cast at hh ⊢
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)]

theorem Six19.f8 {m : ℕ} (h : Six19 m) (ht : 8≤m.divisors.card) :
    876/769 ≤ f17 m := by
  have hv:=h.formula
  have hm:=h.toHit18.pos
  have hi : (876:ℤ)*P m≤769*F m:=by
    rw [hv,P]
    linarith only [mul_le_mul_of_nonneg_right (show (8:ℤ)≤m.divisors.card by exact_mod_cast ht)
      (Int.natCast_nonneg m)]
  rw [f17,div_le_div_iff₀ (by norm_num) (by exact_mod_cast p5_pos hm),mul_comm (F m:ℚ)]
  exact_mod_cast hi

theorem p13_19 : Nat.Prime 13:=by decide
theorem p127_19 : Nat.Prime 127:=by decide

theorem Six19.no13 {m : ℕ} (h : Six19 m) : ¬Part17 m (13^1) := by
  rintro ⟨x,hx,he⟩
  have hs:=h.sm
  have h0:=h.toHit18.pos
  have hx0 : 0<x:=by norm_num at he;omega
  rw [he,S_mul hx,pponeS17 p13_19] at hs
  norm_num at hs
  have hx7 : 7∣x:=by omega
  have hu:=h.has127
  have hx127 : 127∣x:=by norm_num at he;omega
  obtain ⟨b,t,hy⟩:=split17 hx0 ep7
  have hb:=hy.powpos hx7
  have ht127:=hy.from_prime p127_19 (by decide) hx127
  have hi:=h.ival
  rw [he,i17_mul hx,hy.i] at hi
  have hb1 : b=1:=by
    by_contra! hh
    have hu:=mul_le_mul (i17_mono ep7 (show 2≤b by omega))
      (pmin17 hy.pos p127_19 ht127) (i17_pos (Nat.pow_pos p127_19.pos)).le (i17_pos (Nat.pow_pos ep7.pos)).le
    rw [i17_pp,i17_pp,ep7_2.1,pponeS17 p127_19] at hu
    rw [i17_pp,pponeS17 p13_19] at hi
    norm_num at hu hi;linarith
  subst b
  have hτ : 8≤m.divisors.card:=by
    rw [he,hx.card_divisors_mul,hy.eq,(hy.cop.pow_left _).card_divisors_mul,
      Nat.divisors_prime_pow ep7,Nat.divisors_prime_pow p13_19,
      Finset.card_map,Finset.card_map,Finset.card_range]
    have ht : 2≤t.divisors.card:=
      (show 2≤(2:ℕ)^1 by decide).trans ((Nat.pow_le_pow_right (by decide) (Finset.card_pos.mpr
        ⟨127,Nat.mem_primeFactors.mpr ⟨p127_19,ht127,hy.pos.ne'⟩⟩)).trans (tau_floor6 hy.pos))
    omega
  have hf:=h.f8 hτ
  rw [he,f17_mul hx,hy.eq,f17_mul (hy.cop.pow_left _),f17_pp p13_19,f17_pp ep7,
    pponeF17 p13_19,ep7_1.2] at hf
  rw [i17_pp,i17_pp,pponeS17 p13_19,ep7_1.1] at hi
  norm_num at hf hi;linarith only [hf,hi,ef19 hy.pos]


/-! ### Tickets -/
set_option maxHeartbeats 3200000

theorem Local19.Spay {u v T w s f t p e i}
    (hd : (2:ℤ)^i∣S (p^e)) (hr : (if p∈T then w p else 1)*s^i≤r17 u v (p^e)) :
    Local19 u v T w s f t p e :=
  ⟨i,0,0,hd,by simp,by simp,by simpa using hr⟩

theorem Prices19.cheap {u v T w s f t p e i} (h : Prices19 T w s f t)
    {r : ℚ} (hc : s≤r) (hd : (2:ℤ)^i∣S (p^e)) (hr : r^i≤r17 u v (p^e)) :
    Local19 u v T w s f t p e := by
  have hs:=h.s0
  apply Local19.Spay hd
  exact (mul_le_of_le_one_left (pow_nonneg hs.le _) (h.face p)).trans
    ((pow_le_pow_left₀ hs.le hc i).trans hr)

theorem Six19.firstCases {m p : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    (hp : p.Prime) (hx : Part17 m (p^1)) :
    p=19 ∨ p=31 ∨ p=37 ∨ p=43 ∨ p=61 ∨ p=67 ∨ 73≤p := by
  have hl:=h.p7 hp (hx.pd (by decide))
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have h3:=(h.first hp hx).1
  have hn7 : p≠7:=by rintro rfl;exact h7 hx
  have hn13 : p≠13:=by rintro rfl;exact h.no13 hx
  have hn25 : p≠25:=by rintro rfl;exact (by decide : ¬Nat.Prime 25) hp
  have hn49 : p≠49:=by rintro rfl;exact (by decide : ¬Nat.Prime 49) hp
  have hn55 : p≠55:=by rintro rfl;exact (by decide : ¬Nat.Prime 55) hp
  omega

theorem Six19.primeGap {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) :
    p=7 ∨ p=11 ∨ p=13 ∨ 17≤p := by
  have hl:=h.p7 hp hd
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hd)
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have h15 : p≠15:=by rintro rfl;exact (by decide : ¬Nat.Prime 15) hp
  omega

theorem Six19.no11cube {m : ℕ} (h : Six19 m) : ¬Part17 m (11^3) := by
  intro hx
  have hp : Nat.Prime 11:=by decide
  have hs : (3:ℤ)∣S (11^3):=by
    rw [S_step hp 2,S_step hp 1,pponeS17 hp];norm_num
  exact h.no3S (hs.trans hx.sd)

theorem val13_cube19 : S (13^3)=2380 ∧ F (13^3)=9322:=by
  rw [S_step p13_19 2,S_step p13_19 1,pponeS17 p13_19,F_step p13_19 2,F_step p13_19 1,
    pponeF17 p13_19,P_pp p13_19,P_pp p13_19];norm_num

theorem val13_four19 : S (13^4)=30941 ∧ F (13^4)=152127:=by
  rw [S_step p13_19 3,val13_cube19.1,F_step p13_19 3,val13_cube19.2,P_pp p13_19];norm_num

theorem Six19.nn9 {m p e : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) (he : 4≤e) :
    1≤r17 9 7 (p^e) := by
  rcases h.primeGap hp hd with rfl|rfl|rfl|hl
  · rcases eq_or_lt_of_le he with ht|ht
    · rw [←ht,r17,f17_pp ep7,i17_pp,ep7_4.1,ep7_4.2];norm_num
    exact high9_5 hp le_rfl ht
  · exact high9_4 hp le_rfl he
  · exact high9_4 hp (by decide) he
  exact high9_4 hp (by omega) he


/-! ### Nine -/
set_option maxHeartbeats 3200000

theorem Six19.low9 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    {T w s} (v : Prices19 T w s 1 1) (hs : s≤9667/10000)
    (h19 : Part17 m (19^1) → (if 19∈T then w 19 else 1)*s^2≤8822/10000)
    (h37 : Part17 m (37^1) → (if 37∈T then w 37 else 1)*s≤9362/10000)
    (h61 : (if 61∈T then w 61 else 1)*s≤9604/10000) :
    (∏ p∈T,w p)*s^5≤r17 9 7 m := by
  have hb : Wallet19 9 7 T w s 1 1 m:=by
    apply v.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|he'
    · rcases h.firstCases h7 hp hx with rfl|rfl|rfl|rfl|rfl|rfl|hl
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        exact (h19 hx).trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=3) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [pow_one];exact (h37 hx).trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [pow_one];exact h61.trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · exact v.cheap hs (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using low91_73 hp hl)
    · exact (h.after2 hp hx).elim
    · rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · apply v.cheap hs (i:=3) (by rw [ep7_3.1];norm_num)
        rw [r17,f17_pp ep7,i17_pp,ep7_3.1,ep7_3.2];norm_num
      · exact (h.no11cube hx).elim
      · apply v.cheap hs (i:=2) (by rw [val13_cube19.1];norm_num)
        rw [r17,f17_pp p13_19,i17_pp,val13_cube19.1,val13_cube19.2];norm_num
      · exact v.cheap hs (i:=2) (fourS17 hp ho 0)
          ((show ((9667:ℚ)/10000)^2≤9749/10000 by norm_num).trans (part9_3 hp hl))
    · exact v.basic (h.nn9 hp hd he')
  simpa using v.no5 (I:=5) (J:=5) h.toHit18.pos h.keepS h.keepF hb

def w9_19 (p : ℕ) : ℚ :=
  if p=19 then (8822/10000)/(9667/10000)^2 else 9604/9667

theorem price9_19 : Prices19 {19,61} w9_19 (9667/10000) 1 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact ⟨by decide,by norm_num [w9_19],by norm_num [w9_19]⟩
  all_goals norm_num

theorem price9b_19 : Prices19 {37} (fun _=>9362/9604) (9604/10000) 1 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p;exact ⟨by decide,by norm_num,by norm_num⟩
  all_goals norm_num

theorem Six19.force19 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    Part17 m (19^1) := by
  by_contra! he
  have hh:=h.low9 h7 price9b_19 (by norm_num) (fun ht=>(he ht).elim)
    (by intro _;norm_num) (by norm_num)
  exact (hh.trans_lt (h.rmax (by decide) _)).not_ge (by norm_num)

theorem Six19.force37 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    Part17 m (37^1) := by
  by_contra! he
  have hh:=h.low9 h7 price9_19 (by norm_num) (by intro _;norm_num [w9_19])
    (fun ht=>(he ht).elim) (by norm_num [w9_19])
  exact (hh.trans_lt (h.rmax (by decide) _)).not_ge
    (by norm_num [w9_19,Finset.prod_insert,Finset.prod_singleton])


/-! ### Priority -/
set_option maxHeartbeats 3200000

set_option maxHeartbeats 300000
theorem Part17.remove19 {m x y t : ℕ} (h : Part17 m y)
    (hy : 0<y) (hc : y.Coprime x) (he : m=x*t) : Part17 t y := by
  have hd : y∣t:=hc.dvd_of_dvd_mul_left (he ▸ h.dvd)
  obtain ⟨a,ha⟩:=hd
  obtain ⟨u,hu,hmu⟩:=h
  have hh : u=x*a:=by
    apply Nat.mul_left_cancel hy
    rw [←hmu,he,ha];ring
  rw [hh] at hu
  exact ⟨a,hu.of_dvd_right (dvd_mul_left _ _),ha⟩

theorem Six19.no7high {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    {e : ℕ} (he : 3≤e) (hx : Part17 m (7^e)) : False := by
  have h19:=(h.force19 h7).pd (by decide)
  have h37:=(h.force37 h7).pd (by decide)
  obtain ⟨x,hc,hm⟩:=hx
  have hp : Nat.Prime 19:=by decide
  have hp' : Nat.Prime 37:=by decide
  have h0:=h.toHit18.pos
  have hx : Split17 m 7 e x:=by
    refine ⟨ep7, Nat.pos_of_ne_zero (by intro he';rw [he',mul_zero] at hm;omega),
      hc.of_dvd_left (dvd_pow_self _ (by omega)),hm⟩
  obtain ⟨b,t,hy⟩:=split17 hx.pos hp
  have hb:=hy.powpos (hx.from_prime hp (by decide) h19)
  have ht:=hy.from_prime hp' (by decide) (hx.from_prime hp' (by decide) h37)
  have hu:=mul_le_mul (i17_mono hp hb) (pmin17 hy.pos hp' ht)
    (i17_pos (Nat.pow_pos hp'.pos)).le (i17_pos (Nat.pow_pos hp.pos)).le
  rw [←hy.i] at hu
  have hi:=mul_le_mul (i17_mono ep7 he) hu
    (mul_nonneg (i17_pos (Nat.pow_pos hp.pos)).le (i17_pos (Nat.pow_pos hp'.pos)).le)
    (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←hx.i,h.ival,i17_pp,i17_pp,i17_pp,ep7_3.1,pponeS17 hp,pponeS17 hp'] at hi
  norm_num at hi




/-! ### Forces -/
set_option maxHeartbeats 3200000

theorem Six19.no25 {m : ℕ} (h : Six19 m) : ¬(25:ℤ)∣160*(m:ℤ):=by
  intro hd
  have hm : (25:ℕ)∣160*m:=by exact_mod_cast hd
  have hh : 5∣32*m:=by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<5)).mp
    rw [←Nat.mul_assoc];exact hm
  exact h.no5 ((ep5.dvd_mul.mp hh).resolve_left (by decide))

theorem Six19.no11high {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    ¬Part17 m (11^4) := by
  intro hx
  obtain ⟨t,hc,ht⟩:=h.force19 h7
  obtain ⟨x,ha,hx⟩:=hx.remove19 (by decide) (by decide) ht
  have hp : Nat.Prime 11:=by decide
  have hp' : Nat.Prime 19:=by decide
  have hs11 : S (11^4)=16105:=by
    rw [S_step hp 3,S_step hp 2,S_step hp 1,pponeS17 hp];norm_num
  have hh : (25:ℤ)∣S m:=by
    rw [ht,S_mul hc,pponeS17 hp',hx,S_mul ha,hs11,←mul_assoc]
    exact dvd_mul_of_dvd_left (by norm_num) _
  exact h.no25 (by rw [←h.sm];exact dvd_mul_of_dvd_right hh _)

theorem Six19.tau {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    ¬25∣m.divisors.card := by
  rintro ⟨x,hx⟩
  have h37:=h.force37 h7
  have hp : Nat.Prime 37:=by decide
  have hf : (25:ℤ)∣F m:=(by rw [pponeF17 hp];norm_num : (25:ℤ)∣F (37^1)).trans h37.fd
  apply h.no25
  have hx' : (25:ℤ)∣(m.divisors.card:ℤ):=by exact_mod_cast (⟨x,hx⟩ : 25∣m.divisors.card)
  have hd:=dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx' 896) (m:ℤ))
    (dvd_mul_of_dvd_right hf 769)
  rw [h.formula,show (896:ℤ)*m.divisors.card*m-(896*(m.divisors.card:ℤ)-160)*m=160*m by ring] at hd
  exact hd

theorem Six19.not5exp {m p : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) (hp : p.Prime)
    (hx : Part17 m (p^5)) : False :=
  (h.first (by decide : Nat.Prime 19) (h.force19 h7)).2 ((by decide : 3∣5+1).trans (hx.td hp))


/-! ### Seven -/
set_option maxHeartbeats 3200000

def w6_19 (p : ℕ) : ℚ :=
  if p=19 then (9042/10000)/(9732/10000)^2 else if p=37 then 9485/9732 else 9681/9732

theorem price6_19 : Prices19 {19,37,61} w6_19 (9732/10000) 1 (9794/10000) := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> exact ⟨by decide,by norm_num [w6_19],by norm_num [w6_19]⟩
  all_goals norm_num

theorem Six19.hasSeven {m : ℕ} (h : Six19 m) : Part17 m (7^1) := by
  by_contra! h7
  have hb : Wallet19 6 5 {19,37,61} w6_19 (9732/10000) 1 (9794/10000) m:=by
    apply price6_19.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ 6≤e by omega) with rfl|rfl|rfl|rfl|rfl|he'
    · rcases h.firstCases h7 hp hx with rfl|rfl|rfl|rfl|rfl|rfl|hl
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=3) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · exact price6_19.cheap le_rfl (i:=1) (by simpa using evenS17 hp ho 0)
          (by simpa using low61_73 hp hl)
    · exact (h.after2 hp hx).elim
    · rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · exact (h.no7high h7 le_rfl hx).elim
      · exact (h.no11cube hx).elim
      · apply price6_19.cheap le_rfl (i:=2) (by rw [val13_cube19.1];norm_num)
        rw [r17,f17_pp p13_19,i17_pp,val13_cube19.1,val13_cube19.2];norm_num
      · exact price6_19.cheap le_rfl (i:=2) (fourS17 hp ho 0)
          ((show ((9732:ℚ)/10000)^2≤9624/10000 by norm_num).trans (part6_3 hp hl))
    · refine ⟨0,0,1,by simp,by simp,by decide,?_⟩
      simp only [pow_zero,pow_one,one_mul]
      refine (mul_le_of_le_one_left (by norm_num) (price6_19.face p)).trans ?_
      rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · exact (h.no7high h7 (by decide) hx).elim
      · exact (h.no11high h7 hx).elim
      · rw [r17,f17_pp p13_19,i17_pp,val13_four19.1,val13_four19.2];norm_num
      · exact (show (9794:ℚ)/10000≤9828/10000 by norm_num).trans (part6_4 hp hl)
    · exact (h.not5exp h7 hp hx).elim
    · exact price6_19.basic (high6_6 hp (h.p7 hp hd) he')
  have hl:=price6_19.finish (I:=5) (J:=5) (L:=1) h.keepS h.keepF (h.tau h7) hb
  exact (hl.trans_lt (h.rmax (by decide) _)).not_ge
    (by norm_num [w6_19,Finset.prod_insert,Finset.prod_singleton])


/-! ### Dual -/
set_option maxHeartbeats 3200000

theorem witness19 (G : ℕ→ℤ) (hg : G 1=1)
    (mul : ∀ {x y : ℕ}, x.Coprime y → G (x*y)=G x*G y)
    {n : ℕ} (hn : 0<n) (hh : ¬S n ≡ G n [ZMOD 3]) :
    ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 n (p^e) ∧ ¬S (p^e) ≡ G (p^e) [ZMOD 3] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hh (by simp [hg,S])).elim
  | prime_pow p e hp he => exact ⟨p,e,hp,he,Part17.refl _,hh⟩
  | coprime x y hx hy hc ix iy =>
    by_cases h : S x ≡ G x [ZMOD 3]
    · have hh' : ¬S y ≡ G y [ZMOD 3]:=by
        intro h1;apply hh;rw [S_mul hc,mul hc];exact h.mul h1
      obtain ⟨p,e,hp,he,hw,hq⟩:=iy (by omega) hh'
      exact ⟨p,e,hp,he,(show Part17 (x*y) y from ⟨_,hc.symm,Nat.mul_comm _ _⟩).trans hw,hq⟩
    · obtain ⟨p,e,hp,he,hw,hq⟩:=ix (by omega) h
      exact ⟨p,e,hp,he,(show Part17 (x*y) x from ⟨_,hc,rfl⟩).trans hw,hq⟩

theorem unit19 {p : ℕ} (h3 : ¬3∣p) : (p:ℤ) ≡ 1 [ZMOD 3] ∨ (p:ℤ) ≡ -1 [ZMOD 3] := by
  unfold Int.ModEq;omega

theorem minus19 {p e : ℕ} (hp : p.Prime) (hm : (p:ℤ) ≡ -1 [ZMOD 3])
    (hs : ¬(3:ℤ)∣S (p^e)) :
    Even e ∧ S (p^e) ≡ 1 [ZMOD 3] ∧ (p:ℤ)^e ≡ 1 [ZMOD 3] := by
  have hg:=S_geom hp e
  rw [pow_succ] at hg
  have ht:=((hm.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (S (p^e))))
  rw [hg] at ht
  have hu:=((Int.ModEq.refl (n:=3) ((p:ℤ)^e)).mul hm).sub (Int.ModEq.refl 1)
  have hf:=(hu.symm.trans ht)
  ring_nf at hf
  rcases Nat.even_or_odd e with he|he
  · have hp':=(hm.pow e).trans (show (-1:ℤ)^e ≡ 1 [ZMOD 3] by rw [he.neg_one_pow])
    refine ⟨he,?_,hp'⟩
    unfold Int.ModEq at *;omega
  · have hp':=(hm.pow e).trans (show (-1:ℤ)^e ≡ -1 [ZMOD 3] by rw [he.neg_one_pow])
    unfold Int.ModEq at *;omega

theorem faultA19 {p e : ℕ} (hp : p.Prime) (h3 : ¬3∣p)
    (hs : ¬(3:ℤ)∣S (p^e)) (hd : ¬S (p^e) ≡ ((p^e:ℕ):ℤ) [ZMOD 3]) :
    p%3=1 ∧ e%3=1 ∧ (3:ℤ)∣F (p^e) := by
  rw [Nat.cast_pow] at hd
  rcases unit19 h3 with hu|hu
  · obtain ⟨h1,h2⟩:=linear17 (d:=3) hp hu e
    have hh:=hu.pow e
    rw [one_pow] at hh
    have h0 : e%3=1:=by unfold Int.ModEq at *;omega
    have h3' : (3:ℤ)∣(e:ℤ)+2:=by omega
    have hf:=h2.dvd_iff.mpr (dvd_mul_of_dvd_right h3' _)
    exact ⟨by unfold Int.ModEq at hu;omega,h0,by omega⟩
  · obtain ⟨_,a,b⟩:=minus19 hp hu hs
    exact (hd (a.trans b.symm)).elim

theorem faultB19 {p e : ℕ} (hp : p.Prime) (h3 : ¬3∣p)
    (hs : ¬(3:ℤ)∣S (p^e)) (ht : ¬(3:ℤ)∣P (p^e))
    (hd : ¬S (p^e) ≡ P (p^e) [ZMOD 3]) :
    p%3=2 ∧ e%6=4 ∧ (3:ℤ)∣F (p^e) := by
  have hh:=H_coeff hp e
  rcases unit19 h3 with hu|hu
  · have h0:=((hu.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e))))
    rw [hh,sub_self,zero_mul] at h0
    exact (hd (by unfold Int.ModEq at *;omega)).elim
  obtain ⟨he,ha,hb⟩:=minus19 hp hu hs
  have hb':=hb.mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_mul,←P_pp hp e] at hb'
  have hu':=(hu.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e)))
  rw [hh,H] at hu'
  obtain ⟨t,ht'⟩:=he
  have h1 : (p:ℤ)%3=2:=by unfold Int.ModEq at hu;omega
  have h2 : e%3=1:=by unfold Int.ModEq at *;omega
  have h3 : e%6=4:=by omega
  norm_num at hu'
  exact ⟨by omega,h3,by unfold Int.ModEq at *;omega⟩


/-! ### Transfer -/
set_option maxHeartbeats 3200000

def Plus19 (x : ℕ) : Prop := ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 x (p^e) ∧
  p%3=1 ∧ e%3=1 ∧ (3:ℤ)∣F (p^e)

def Minus19 (x : ℕ) : Prop := ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 x (p^e) ∧
  p%3=2 ∧ e%6=4 ∧ (3:ℤ)∣F (p^e)

theorem incompatible19 {x : ℕ} (h3 : ¬3∣x) (hs : ¬(3:ℤ)∣S x)
    (ht : ¬(3:ℤ)∣P x) (ha : ¬S x ≡ (x:ℤ) [ZMOD 3]) (hb : ¬S x ≡ P x [ZMOD 3]) :
    Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x := by
  have hx:=Nat.pos_of_ne_zero (by intro h;exact h3 (by rw [h];simp) : x≠0)
  obtain ⟨p,e,hp,he,hpe,hu⟩:=witness19 (fun i=>(i:ℤ)) (by simp) (fun _=>Nat.cast_mul _ _) hx ha
  obtain ⟨q,f,hq,hf,hqf,hv⟩:=witness19 P (by simp [P]) (fun h=>P_mul h) hx hb
  obtain ⟨hp3,he3,hpf⟩:=faultA19 hp (fun h=>h3 (h.trans (hpe.pd he)))
    (fun h=>hs (h.trans hpe.sd)) hu
  have hd : P (q^f)∣P x:=by
    obtain ⟨y,hy,he⟩:=hqf
    rw [he,P_mul hy];exact dvd_mul_right _ _
  obtain ⟨hq3,hf3,hqff⟩:=faultB19 hq (fun h=>h3 (h.trans (hqf.pd hf)))
    (fun h=>hs (h.trans hqf.sd)) (fun h=>ht (h.trans hd)) hv
  refine ⟨⟨p,e,hp,he,hpe,hp3,he3,hpf⟩,⟨q,f,hq,hf,hqf,hq3,hf3,hqff⟩,?_⟩
  obtain ⟨t,hc,hxt⟩:=hpe
  have hh:=hqf.remove19 (Nat.pow_pos hq.pos)
    (((Nat.coprime_primes hq hp).mpr (by omega)).pow_left f |>.pow_right e) hxt
  rw [hxt,F_mul hc]
  exact mul_dvd_mul hpf (hqff.trans hh.fd)

/-- Remove the forced block of weight seven. -/
structure Tail19 (x : ℕ) extends Six19 (7*x) where
  poss : 0<x
  cop : Nat.Coprime 7 x

theorem Six19.tail {m : ℕ} (h : Six19 m) : ∃ x, m=7*x ∧ Tail19 x := by
  obtain ⟨t,hc,hm⟩:=h.hasSeven
  rw [pow_one] at hm hc
  have h0:=h.toHit18.pos
  exact ⟨t,hm,hm ▸ h,by omega,hc⟩

theorem Tail19.h3 {x : ℕ} (h : Tail19 x) : ¬3∣x:=fun hd=>h.toSix19.no3 (dvd_mul_of_dvd_right hd _)

theorem Tail19.sx {x : ℕ} (h : Tail19 x) : 127*S x=140*(x:ℤ) := by
  have hh:=h.sm
  rw [S_mul h.cop,show S 7=8 from ep7_1.1] at hh
  push_cast at hh;linarith only [hh]

theorem Tail19.fx {x : ℕ} (h : Tail19 x) :
    769*15*F x=7*(1792*P x-160*(x:ℤ)) := by
  have hh:=h.toSix19.formula
  rw [F_mul h.cop,show F 7=15 from ep7_1.2,h.cop.card_divisors_mul] at hh
  have ht : (7:ℕ).divisors.card=2:=by
    conv => lhs;arg 1;arg 1;rw [←pow_one 7]
    rw [Nat.divisors_prime_pow ep7,Finset.card_map,Finset.card_range]
  rw [ht] at hh
  unfold P;push_cast at hh;linarith only [hh]

theorem Tail19.div9 {x : ℕ} (h : Tail19 x) :
    Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x := by
  have hn:=h.h3
  have hs:=h.sx
  have hf:=h.fx
  have ha : (3:ℤ)∣S x+x:=⟨47*x-42*S x,by linarith only [hs]⟩
  have hb : (3:ℤ)∣P x-x:=⟨3845*F x-4181*P x+373*x,by linarith only [hf]⟩
  clear hs hf
  apply incompatible19 hn
  · omega
  · omega
  · unfold Int.ModEq;omega
  · unfold Int.ModEq;omega

theorem Six19.div27 {m : ℕ} (h : Six19 m) : (27:ℤ)∣F m := by
  obtain ⟨x,rfl,hx⟩:=h.tail
  rw [F_mul hx.cop,show F 7=15 from ep7_1.2]
  exact mul_dvd_mul (by decide : (3:ℤ)∣15) hx.div9.2.2

theorem stripN19 {s m : ℕ} (h : s.Coprime m) {x:ℤ} (hd : (s:ℤ)∣x*m) : (s:ℤ)∣x := by
  have hh:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_right hh))

theorem Six19.three27 {m : ℕ} (h : Six19 m) : m.divisors.card%27=5 := by
  have hh:=dvd_mul_of_dvd_right h.div27 769
  rw [h.formula] at hh
  have hc:= (ep3.coprime_iff_not_dvd.mpr h.no3).pow_left 3
  have h0 : (27:ℤ)∣((896*(m.divisors.card:ℤ)-160):ℤ) := stripN19 hc hh
  obtain ⟨r,hr⟩:=h0
  have ht : (27:ℤ)∣(m.divisors.card:ℤ)-5:=
    ⟨11*r-365*m.divisors.card+65,by linarith only [hr]⟩
  clear hh hr
  omega


/-! ### Residual -/
set_option maxHeartbeats 3200000

theorem Six19.fiveT {m : ℕ} (h : Six19 m) : 5∣m.divisors.card := by
  have hh : (5:ℤ)∣F m := (show (5:ℤ)∣F (7^1) by rw [ep7_1.2];decide).trans h.hasSeven.fd
  have he:=dvd_mul_of_dvd_right hh 769
  rw [h.formula] at he
  have ht : (5:ℤ)∣896*(m.divisors.card:ℤ)-160:=stripN19 (ep5.coprime_iff_not_dvd.mpr h.no5) he
  have hh' : (5:ℤ)∣(m.divisors.card:ℤ):=by
    obtain ⟨u,hu⟩:=ht
    exact ⟨u-179*m.divisors.card+32,by linarith only [hu]⟩
  exact_mod_cast hh'

theorem Six19.fourT {m : ℕ} (h : Six19 m) : 4∣m.divisors.card := by
  obtain ⟨x,rfl,hx⟩:=h.tail
  have ho:=(Nat.odd_mul.mp h.odd).2
  have hs:=hx.sx
  have hp : (2:ℤ)∣P x:=by have:=odd_legacy18 ho;omega
  unfold P at hp
  have hd : 2∣x*x.divisors.card:=by exact_mod_cast hp
  have ht :=(Nat.coprime_two_left.mpr ho).dvd_of_dvd_mul_left hd
  have hg : (7:ℕ).divisors.card=2:=by
    conv => lhs;arg 1;arg 1;rw [←pow_one 7]
    rw [Nat.divisors_prime_pow ep7,Finset.card_map,Finset.card_range]
  rw [hx.cop.card_divisors_mul,hg]
  exact mul_dvd_mul (dvd_refl 2) ht

theorem Six19.progression {m : ℕ} (h : Six19 m) : m.divisors.card%540=140 := by
  have ha:=h.three27
  have hb:=h.fiveT
  have hc:=h.fourT
  have ha' : (27:ℤ)∣(m.divisors.card:ℤ)-5:=by omega
  obtain ⟨u,hu⟩:=ha'
  obtain ⟨v,hv⟩:=show (5:ℤ)∣(m.divisors.card:ℤ) by exact_mod_cast hb
  obtain ⟨w,hw⟩:=show (4:ℤ)∣(m.divisors.card:ℤ) by exact_mod_cast hc
  have hd : (540:ℤ)∣(m.divisors.card:ℤ)-140:=
    ⟨-4*u+2*v-w-1,by linarith only [hu,hv,hw]⟩
  clear hu hv hw ha hb hc
  omega

theorem Tail19.oddX {x : ℕ} (h : Tail19 x) : Odd x := (Nat.odd_mul.mp h.toSix19.odd).2

theorem Tail19.ival {x : ℕ} (h : Tail19 x) : i17 x=140/127 := by
  rw [i17,div_eq_div_iff (by have:=h.poss;positivity) (by norm_num),mul_comm]
  exact_mod_cast h.sx

theorem Tail19.inherit {x p e : ℕ} (h : Tail19 x) (hx : Part17 x (p^e)) :
    Part17 (7*x) (p^e) :=
  (show Part17 (7*x) x from ⟨7,h.cop.symm,Nat.mul_comm _ _⟩).trans hx

theorem Tail19.no11 {x : ℕ} (h : Tail19 x) : ¬11∣x := by
  intro hd
  have hp : Nat.Prime 11:=by decide
  obtain ⟨e,y,hx⟩:=split17 h.poss hp
  have he:=hx.powpos hd
  have hl : 4≤e:=by
    by_contra! hh
    rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl
    · have hs:=(h.toSix19.first hp (h.inherit hx.left)).1;norm_num at hs
    · exact h.toSix19.after2 hp (h.inherit hx.left)
    · exact h.toSix19.no11cube (h.inherit hx.left)
  have hu:=h.toSix19.has127
  have hx127:=hx.from_prime p127_19 (by decide)
    ((p127_19.dvd_mul.mp hu).resolve_left (by decide))
  have hm:=mul_le_mul (i17_mono hp hl) (pmin17 hx.pos p127_19 hx127)
    (i17_pos (Nat.pow_pos p127_19.pos)).le (i17_pos (Nat.pow_pos hp.pos)).le
  rw [←hx.i,h.ival,i17_pp,i17_pp,pponeS17 p127_19,S_step hp 3,S_step hp 2,S_step hp 1,pponeS17 hp] at hm
  norm_num at hm


/-! ### Support -/
set_option maxHeartbeats 3200000

def SupportSum19 (g : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportSum19.mul (g : ℕ → ℕ → ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportSum19 g (x*y) = SupportSum19 g x + SupportSum19 g y := by
  unfold SupportSum19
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

theorem SupportSum19.pp (g : ℕ → ℕ → ℕ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportSum19 g (p^e) = g p e := by
  simp only [SupportSum19, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]

def Acount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=1 ∧ e%3=1 then 1 else 0) n
def Bcount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=2 ∧ e%3=1 then 1 else 0) n
def Ccount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=2 ∧ e%3=2 then 1 else 0) n
def Wcount19 (n:ℕ) : ℕ := Acount19 n+Bcount19 n

structure Signs19 (n : ℕ) : Prop where
  fd : (3:ℤ)^Wcount19 n∣F n
  pd : (3:ℤ)^Ccount19 n∣P n
  s : S n ≡ (-1:ℤ)^Acount19 n [ZMOD 3]
  f : Wcount19 n=0 → F n ≡ (-1:ℤ)^Ccount19 n [ZMOD 3]
  p : ¬(3:ℤ)∣P n → P n ≡ (-1:ℤ)^Wcount19 n [ZMOD 3]

theorem Wcount19.mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) :
    Wcount19 (x*y) = Wcount19 x + Wcount19 y := by
  unfold Wcount19 Acount19 Bcount19
  rw [SupportSum19.mul _ hx hy hc,SupportSum19.mul _ hx hy hc]
  omega

theorem Signs19.mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (a : Signs19 x) (b : Signs19 y) : Signs19 (x*y) := by
  have ha : Acount19 (x*y)=Acount19 x+Acount19 y:=SupportSum19.mul _ hx hy hc
  have hc' : Ccount19 (x*y)=Ccount19 x+Ccount19 y:=SupportSum19.mul _ hx hy hc
  have hw:=Wcount19.mul hx hy hc
  constructor
  · rw [hw,pow_add,F_mul hc];exact mul_dvd_mul a.fd b.fd
  · rw [hc',pow_add,P_mul hc];exact mul_dvd_mul a.pd b.pd
  · rw [ha,pow_add,S_mul hc];exact a.s.mul b.s
  · intro hn;rw [hc',pow_add,F_mul hc];exact (a.f (by omega)).mul (b.f (by omega))
  · rw [hw,pow_add,P_mul hc]
    intro ht
    exact (a.p (fun hd=>ht (dvd_mul_of_dvd_left hd _))).mul (b.p (fun hd=>ht (dvd_mul_of_dvd_right hd _)))

theorem signs_three19 {e : ℕ} (he : 0<e) : Signs19 (3^e) := by
  have h0 : (3:ℤ)∣(3:ℤ)^e:=dvd_pow_self _ he.ne'
  have hh:=S_geom ep3 e
  rw [pow_succ] at hh
  have hl:=L_pp ep3 e
  unfold L at hl
  have hp : (3:ℤ)∣P (3^e):=by rw [P_pp ep3];exact dvd_mul_of_dvd_left h0 _
  have hs : S (3^e) ≡ 1 [ZMOD 3]:=by unfold Int.ModEq;norm_num at hh ⊢;omega
  have hf : F (3^e) ≡ 1 [ZMOD 3]:=by unfold Int.ModEq at *;norm_num at hl ⊢;omega
  constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ ep3 he,hp,hs,hf]



/-! ### Signs -/
set_option maxHeartbeats 3200000


theorem signs_plus19 {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (hm : (p:ℤ) ≡ 1 [ZMOD 3]) (hs : ¬(3:ℤ)∣S (p^e)) :
    Signs19 (p^e) := by
  obtain ⟨h1,h2⟩:=linear17 (d:=3) hp hm e
  have hp1 : p%3=1:=by unfold Int.ModEq at hm;omega
  have he' : e%3=0 ∨ e%3=1:=by unfold Int.ModEq at h1;omega
  have h3:= (hm.pow e).mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_pow,one_mul,←P_pp hp] at h3
  rcases he' with h0|h0
  · have h4 : (e:ℤ) ≡ 0 [ZMOD 3] := by unfold Int.ModEq;omega
    have h5:=h2.trans ((h4.add (Int.ModEq.refl 1)).mul (h4.add (Int.ModEq.refl 2)))
    norm_num at h5
    have h6 : F (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h7 : S (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp1,h0,h6,h7,h8]
  · have h4 : (3:ℤ)∣(e:ℤ)+2:=by omega
    have h5:=h2.dvd_iff.mpr (dvd_mul_of_dvd_right h4 _)
    have h6 : (3:ℤ)∣F (p^e):=by omega
    have h7 : S (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp1,h0,h6,h7,h8]

theorem signs_minus19 {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (hm : (p:ℤ) ≡ -1 [ZMOD 3]) (hs : ¬(3:ℤ)∣S (p^e)) :
    Signs19 (p^e) := by
  obtain ⟨_,ha,hb⟩:=minus19 hp hm hs
  have h3:=hb.mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_mul,←P_pp hp e] at h3
  have h4:=(hm.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e)))
  rw [H_coeff hp,H] at h4
  norm_num at h4
  have hp2 : p%3=2:=by unfold Int.ModEq at hm;omega
  rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with h0|h0|h0
  · have h6 : F (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]
  · have h6 : (3:ℤ)∣F (p^e):=by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]
  · have h6 : F (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : (3:ℤ)∣P (p^e):=by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]

theorem signs19 {n : ℕ} (hn : 0<n) (hs : ¬(3:ℤ)∣S n) : Signs19 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19,F,P,S]
  | prime_pow p e hp he =>
    by_cases hd : 3∣p
    · have heq : 3=p:=(Nat.prime_dvd_prime_iff_eq ep3 hp).mp hd
      subst p;exact signs_three19 he
    rcases unit19 hd with hu|hu
    · exact signs_plus19 hp he hu hs
    · exact signs_minus19 hp he hu hs
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs
    exact Signs19.mul (by omega) (by omega) hc
      (ix (by omega) (fun hd=>hs (dvd_mul_of_dvd_left hd _)))
      (iy (by omega) (fun hd=>hs (dvd_mul_of_dvd_right hd _)))



/-! ### Tri -/
set_option maxHeartbeats 3200000


theorem Signs19.orP {n : ℕ} (h : Signs19 n) (hd : ¬(3:ℤ)∣P n) :
    Ccount19 n=0 := by
  by_contra hn;exact hd ((dvd_pow_self _ hn).trans h.pd)

theorem equation19 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    2*P n=F n+S n := by
  have h:=D_eq hn
  rw [D,ha] at h;linarith

theorem Signs19.twist {n : ℕ} (h : Signs19 n) (he : 2*P n=F n+S n)
    (hs : ¬(3:ℤ)∣S n) (hw : Wcount19 n≠0) :
    ¬(3:ℤ)∣P n ∧ Ccount19 n=0 ∧ Odd (Bcount19 n) := by
  have hf:=(dvd_pow_self _ hw).trans h.fd
  have hp : ¬(3:ℤ)∣P n:=by omega
  refine ⟨hp,h.orP hp,?_⟩
  have hp' := h.p hp
  have hs':=h.s
  rcases Nat.even_or_odd (Bcount19 n) with hb|hb
  · rw [Wcount19,pow_add,hb.neg_one_pow,mul_one] at hp'
    unfold Int.ModEq at *;omega
  · exact hb

theorem Signs19.flat {n : ℕ} (h : Signs19 n) (he : 2*P n=F n+S n)
    (hw : Wcount19 n=0) :
    (Ccount19 n=0 ∧ ¬(3:ℤ)∣P n) ∨ (Odd (Ccount19 n) ∧ (3:ℤ)∣P n) := by
  by_cases ht : (3:ℤ)∣P n
  · have h0 : Acount19 n=0:=by unfold Wcount19 at hw;omega
    have hs:=h.s;rw [h0,pow_zero] at hs
    have hf:=h.f hw
    right;refine ⟨?_,ht⟩
    rcases Nat.even_or_odd (Ccount19 n) with hc|hc
    · rw [hc.neg_one_pow] at hf;unfold Int.ModEq at *;omega
    · exact hc
  · exact Or.inl ⟨h.orP ht,ht⟩

theorem trichotomy19 {n:ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hs : ¬(3:ℤ)∣S n) :
    (Wcount19 n=0 ∧ Ccount19 n=0 ∧ ¬(3:ℤ)∣P n) ∨
    (Wcount19 n=0 ∧ Odd (Ccount19 n) ∧ (3:ℤ)∣P n) ∨
    (0<Wcount19 n ∧ ¬(3:ℤ)∣P n ∧ Ccount19 n=0 ∧ Odd (Bcount19 n)
      ∧ (3:ℤ)^Wcount19 n∣(2*P n-S n)) := by
  have h:=signs19 hn hs
  have he:=equation19 hn ha
  by_cases hw : Wcount19 n=0
  · rcases h.flat he hw with h0|h0
    · exact Or.inl ⟨hw,h0⟩
    · exact Or.inr (Or.inl ⟨hw,h0⟩)
  obtain ⟨ht,hc,hb⟩:=h.twist he hs hw
  exact Or.inr (Or.inr ⟨by omega,ht,hc,hb,by rw [he,add_sub_cancel_right];exact h.fd⟩)



/-! ### Strong -/
set_option maxHeartbeats 3200000


theorem residue19 {n:ℕ} (hn : 0<n) (h3 : ¬3∣n) (hs : ¬(3:ℤ)∣S n) :
    (n:ℤ) ≡ 1 [ZMOD 3] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p e hp he =>
    rw [Nat.cast_pow]
    rcases unit19 (fun h=>h3 (h.trans (dvd_pow_self p he.ne'))) with hu|hu
    · simpa using hu.pow e
    · exact (minus19 hp hu hs).2.2
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs
    have hx':=ix (by omega) (fun hd=>h3 (dvd_mul_of_dvd_left hd _))
      (fun hd=>hs (dvd_mul_of_dvd_left hd _))
    have hy':=iy (by omega) (fun hd=>h3 (dvd_mul_of_dvd_right hd _))
      (fun hd=>hs (dvd_mul_of_dvd_right hd _))
    simpa using hx'.mul hy'

theorem Six19.countA {m:ℕ} (h : Six19 m) : 2≤Acount19 m ∧ Even (Acount19 m) := by
  have h0:=h.toHit18.pos
  have hm:=residue19 h0 h.no3 h.no3S
  have hs:=(signs19 h0 h.no3S).s
  have hx:=h.sm
  have he : Even (Acount19 m) := by
    rcases Nat.even_or_odd (Acount19 m) with hi|hi
    · exact hi
    · rw [hi.neg_one_pow] at hs
      unfold Int.ModEq at *;omega
  refine ⟨?_,he⟩
  obtain ⟨x,rfl,ht⟩:=h.tail
  have hh : Acount19 (7*x)=Acount19 7+Acount19 x:=SupportSum19.mul _ (by decide) ht.poss ht.cop
  have ht' : Acount19 (7^1)=1:=by rw [Acount19,SupportSum19.pp _ ep7 (by decide:0<1)];decide
  rw [pow_one] at ht'
  rw [hh,ht'] at he ⊢
  obtain ⟨u,hu⟩:=he;omega

theorem Six19.countB {m:ℕ} (h : Six19 m) : Odd (Bcount19 m) ∧ Ccount19 m=0 := by
  have h0:=h.toHit18.pos
  have hm:=residue19 h0 h.no3 h.no3S
  have hh:=h.three27
  have ht : (m.divisors.card:ℤ) ≡ -1 [ZMOD 3]:=by unfold Int.ModEq;omega
  have hp : P m ≡ -1 [ZMOD 3]:=by simpa [P] using hm.mul ht
  have hs:=signs19 h0 h.no3S
  have hd : ¬(3:ℤ)∣P m:=by unfold Int.ModEq at hp;omega
  refine ⟨?_,hs.orP hd⟩
  have hu:=hs.p hd
  rcases Nat.even_or_odd (Bcount19 m) with hb|hb
  · rw [Wcount19,pow_add,h.countA.2.neg_one_pow,hb.neg_one_pow] at hu
    unfold Int.ModEq at *;omega
  · exact hb

theorem Six19.variable {m:ℕ} (h : Six19 m) :
    3≤Wcount19 m ∧ Odd (Wcount19 m) ∧ (3:ℤ)^Wcount19 m∣28*(m.divisors.card:ℤ)-5 := by
  have hf:=(signs19 h.toHit18.pos h.no3S).fd
  have hg:=dvd_mul_of_dvd_right hf 769
  rw [h.formula,show (896*(m.divisors.card:ℤ)-160)*m=(28*(m.divisors.card:ℤ)-5)*((32*m:ℕ):ℤ)
    by push_cast;ring] at hg
  have hc : Nat.Coprime (3^Wcount19 m) (32*m):=
    ((show Nat.Coprime 3 32 by decide).mul_right (ep3.coprime_iff_not_dvd.mpr h.no3)).pow_left _
  rw [←Nat.cast_ofNat (n:=3) (R:=ℤ),←Nat.cast_pow] at hg
  refine ⟨?_,h.countA.2.add_odd h.countB.1,?_⟩
  · have:=h.countA.1
    obtain ⟨u,hu⟩:=h.countB.1
    unfold Wcount19;omega
  · simpa using stripN19 hc hg



/-! ### Bridge -/
set_option maxHeartbeats 3200000


theorem Hit18.six19 {m:ℕ} (h : Hit18 6 m) (hd : 2^6*m∣2*σ 1 (2^6*m)) :
    Six19 m := by
  have hs:=(h.half hd).2
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two] at hs
  norm_num at hs
  exact ⟨h,by linarith only [hs]⟩

/-- Necessary conditions only, not an existence assertion. The exponent Wcount19 m is
the number of exact prime-power blocks of the odd part with exponent 1 mod 3. -/
def Pattern19 (m:ℕ) : Prop :=
  (∃ x, m=7*x ∧ Nat.Coprime 7 x ∧ ¬3∣x ∧ ¬5∣x ∧ ¬11∣x ∧ 127∣x ∧
   127*S x=140*(x:ℤ) ∧ 769*15*F x=7*(1792*P x-160*(x:ℤ)) ∧
   Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x) ∧
  (∀ p : ℕ, Nat.Prime p → ¬Part17 m (p^2)) ∧
  m.divisors.card%540=140 ∧ Ccount19 m=0 ∧
  (2≤Acount19 m ∧ Even (Acount19 m)) ∧ Odd (Bcount19 m) ∧
  (3≤Wcount19 m ∧ Odd (Wcount19 m) ∧ (3:ℤ)^Wcount19 m∣28*(m.divisors.card:ℤ)-5)

theorem Six19.pattern {m:ℕ} (h : Six19 m) : Pattern19 m := by
  refine ⟨?_,fun p hp hpe=>h.noSecond ⟨p,hp,hpe⟩,h.progression,h.countB.2,h.countA,h.countB.1,h.variable⟩
  obtain ⟨x,rfl,hx⟩:=h.tail
  exact ⟨x,rfl,hx.cop,hx.h3,(fun hd=>h.no5 (dvd_mul_of_dvd_right hd _)),hx.no11,
    (p127_19.dvd_mul.mp h.has127).resolve_left (by decide),hx.sx,hx.fx,hx.div9⟩

theorem half19 (n : ℕ) (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : n∣2*σ 1 n) :
    (∃ t:ℕ, n=2^t) ∨ (2*S n=5*(n:ℤ) ∧ ∃ k m:ℕ, n=2^k*m ∧ Odd m ∧
      (k=2 ∨ k=4 ∨ (k=6 ∧ Pattern19 m))) := by
  obtain ⟨k,m,ho,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases h1 : m=1
  · exact Or.inl ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have:=Nat.odd_iff.mp ho;omega,ha⟩
  obtain ⟨hk,h5⟩:=h.half hd
  refine Or.inr ⟨h5,k,m,rfl,ho,?_⟩
  rcases hk with h2|h4|rfl
  · exact Or.inl h2
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr ⟨rfl,(h.six19 hd).pattern⟩)

theorem conjecture_six19 {m : ℕ} (ho : Odd m) (hd : 2^6*m∣2*σ 1 (2^6*m))
    (hx : ¬Pattern19 m) :
    a (2^6*m)=(σ 1 (2^6*m):ℤ) ↔ ∃ t:ℕ, 2^6*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1 : m=1
  · exact ⟨6,by simp [h1]⟩
  have h : Hit18 6 m:=⟨ho,by have:=Nat.odd_iff.mp ho;omega,ha⟩
  exact (hx (h.six19 hd).pattern).elim




/-! ## Prime-dependent clocks and two-variable rigidity
Self-contained file. Does not settle all cases of the unrestricted conjecture.
Key statements: period20, Hit18.loss20, Hit18.resonant20, Hit18.cross20,
weight_iff20, permutation20, unique_class20, clock_obstruction20,
conjecture_clock20, two_indices20.
-/

/-! ### Fermat -/
set_option maxHeartbeats 3200000


theorem binom20 {p:ℕ} (hp:p.Prime) (q:ℕ) :
    (p:ℤ)∣(q:ℤ)^p-q := by
  induction q with
  | zero => rw [Nat.cast_zero,zero_pow hp.ne_zero];simp
  | succ q ih =>
    have he:=add_pow (q:ℤ) 1 p
    simp only [one_pow,mul_one] at he
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,mul_one] at he
    have h0 : 0∈Finset.range p:=Finset.mem_range.mpr hp.pos
    have h1:=Finset.add_sum_erase (Finset.range p) (fun i=>(q:ℤ)^i*p.choose i) h0
    rw [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one] at h1
    have hd : (p:ℤ)∣∑ i∈(Finset.range p).erase 0,(q:ℤ)^i*p.choose i:=by
      apply Finset.dvd_sum;intro i hi
      obtain ⟨hne,hi⟩:=Finset.mem_erase.mp hi
      have hl:=Finset.mem_range.mp hi
      have hh : p∣p.choose i*i := by
        have ht:=Nat.add_one_mul_choose_eq (p-1) (i-1)
        rw [Nat.sub_add_cancel hp.pos,Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at ht
        rw [←ht];exact dvd_mul_right _ _
      have ht:=(hp.dvd_mul.mp hh).resolve_right (fun h=>hl.not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h))
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ht) _
    rw [Nat.cast_succ,he,←h1]
    obtain ⟨r,hr⟩:=dvd_add ih hd
    exact ⟨r,by linarith only [hr]⟩

theorem fermat20 {p q:ℕ} (hp:p.Prime) (hc:p.Coprime q) :
    (q:ℤ)^(p-1) ≡ 1 [ZMOD (p:ℤ)] := by
  have hh:=binom20 hp q
  have h1 : (p:ℤ)∣((q:ℤ)^(p-1)-1)*q:=by
    rw [sub_mul,one_mul,←pow_succ,Nat.sub_add_cancel hp.pos];exact hh
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (stripN19 hc h1))



/-! ### Power -/
set_option maxHeartbeats 3200000


theorem append20 {q:ℕ} (hq:q.Prime) (u v:ℕ) :
    S (q^(u+v))-1 = S (q^u)-1+(q:ℤ)^u*(S (q^v)-1) ∧
    F (q^(u+v))-1 = F (q^u)-1+(q:ℤ)^u*(F (q^v)-1+(u:ℤ)*(S (q^v)-1)) := by
  induction v with
  | zero => rw [(SF_zero17 q).1,(SF_zero17 q).2];simp
  | succ v ih =>
    rw [←Nat.add_assoc,S_step hq (u+v),F_step hq (u+v),P_pp hq,
      F_step hq v,P_pp hq,S_step hq v,Nat.add_assoc u v 1,pow_add (q:ℤ) u (v+1)]
    push_cast
    constructor <;> linarith only [ih.1,ih.2]

theorem repeatedly20 {p q u:ℕ} (hq:q.Prime) (d:ℤ)
    (hu:(q:ℤ)^u ≡ 1 [ZMOD (p:ℤ)]) (hs:d∣S (q^u)-1) (hf:d∣F (q^u)-1) (t:ℕ) :
    S (q^(u*t))-1 ≡ (t:ℤ)*(S (q^u)-1) [ZMOD (p:ℤ)*d] ∧
    2*(F (q^(u*t))-1) ≡ (t:ℤ)*(2*(F (q^u)-1)+(t-1:ℤ)*u*(S (q^u)-1)) [ZMOD (p:ℤ)*d] := by
  induction t with
  | zero => simp [S,F,P]
  | succ t ih =>
    have hx : (p:ℤ)∣(q:ℤ)^(u*t)-1:=by
      rw [pow_mul];exact Int.modEq_iff_dvd.mp (by simpa using (hu.pow t).symm)
    have hy (v:ℤ) (hd:d∣v) : (q:ℤ)^(u*t)*v ≡ v [ZMOD (p:ℤ)*d] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd,←sub_one_mul]
      exact mul_dvd_mul hx hd
    rw [Nat.mul_succ,(append20 hq (u*t) u).1,(append20 hq (u*t) u).2]
    constructor
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.1.add (hy _ hs)
    · rw [mul_add 2]
      have hh:=ih.2.add ((hy _ (dvd_add hf (dvd_mul_of_dvd_right hs ((u*t:ℕ):ℤ)))).mul_left 2)
      convert hh using 1
      push_cast;ring

theorem lift20 {p q u d:ℕ} (hq:q.Prime) (ho:Odd (p*d))
    (hu:(q:ℤ)^u ≡ 1 [ZMOD (p:ℤ)]) (hs:(d:ℤ)∣S (q^u)-1) (hf:(d:ℤ)∣F (q^u)-1) :
    ((p*d:ℕ):ℤ)∣S (q^(u*p))-1 ∧ ((p*d:ℕ):ℤ)∣F (q^(u*p))-1 := by
  obtain ⟨ha,hb⟩:=repeatedly20 hq d hu hs hf p
  constructor
  · rw [Nat.cast_mul]
    exact ha.dvd_iff.mpr (mul_dvd_mul (dvd_refl _) hs)
  · have hh:=(hb.dvd_iff.mpr (mul_dvd_mul (dvd_refl _) (dvd_add (dvd_mul_of_dvd_right hf _)
      (dvd_mul_of_dvd_right hs (((p:ℤ)-1)*u)))))
    have hd : ((p*d:ℕ):ℤ)∣(F (q^(u*p))-1)*(↑(2:ℕ):ℤ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (F (q^(u*p))-1)]
      exact hh
    exact stripN19 (Nat.coprime_two_right.mpr ho) hd



/-! ### Period -/
set_option maxHeartbeats 3200000


/-- Equality to the identity element for all three local factors. -/
structure Quiet20 (d x : ℕ) : Prop where
  s : S x ≡ 1 [ZMOD (d:ℤ)]
  f : F x ≡ 1 [ZMOD (d:ℤ)]
  t : P x ≡ 1 [ZMOD (d:ℤ)]

theorem Quiet20.mul {d x y:ℕ} (hx:Quiet20 d x) (hy:Quiet20 d y) (hc:x.Coprime y) :
    Quiet20 d (x*y) := by
  constructor
  · rw [S_mul hc];simpa only [one_mul] using hx.s.mul hy.s
  · rw [F_mul hc];simpa only [one_mul] using hx.f.mul hy.f
  · rw [P_mul hc];simpa only [one_mul] using hx.t.mul hy.t

theorem two_to_three20 {q e d:ℕ} (hq:q.Prime) (hc:d.Coprime q)
    (hs:(d:ℤ)∣S (q^e)-1) (hf:(d:ℤ)∣F (q^e)-1) :
    Quiet20 d (q^e) := by
  have hh:=H_coeff hq e
  unfold H at hh
  have hd : (d:ℤ)∣(P (q^e)-1)*q:=by
    rw [show (P (q^e)-1)*q=S (q^e)-1+((q:ℤ)-1)*(F (q^e)-1) by linarith only [hh]]
    exact dvd_add hs (dvd_mul_of_dvd_right hf _)
  exact ⟨(Int.modEq_iff_dvd.mpr hs).symm,(Int.modEq_iff_dvd.mpr hf).symm,
    (Int.modEq_iff_dvd.mpr (stripN19 hc hd)).symm⟩

theorem clock20 {p q u:ℕ} (hq:q.Prime) (ho:Odd p) (hc:p.Coprime q)
    (hu:(q:ℤ)^u ≡ 1 [ZMOD (p:ℤ)]) (d:ℕ) :
    Quiet20 (p^d) (q^(u*p^d)) := by
  induction d with
  | zero => constructor <;>simp [Int.ModEq]
  | succ d ih =>
    have hu' : (q:ℤ)^(u*p^d) ≡ 1 [ZMOD (p:ℤ)] := by rw [pow_mul];simpa using hu.pow (p^d)
    obtain ⟨hs,hf⟩:=lift20 hq (ho.mul ho.pow) hu'
      (Int.modEq_iff_dvd.mp ih.s.symm) (Int.modEq_iff_dvd.mp ih.f.symm)
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_comm (p^d) p]
    exact two_to_three20 hq (hc.mul_left (hc.pow_left d)) hs hf

theorem frobenius20 {p:ℕ} (hp:p.Prime) (x d:ℕ) :
    (x:ℤ)^(p^d) ≡ (x:ℤ) [ZMOD (p:ℤ)] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_mul]
    exact (ih.pow p).trans (Int.modEq_iff_dvd.mpr (binom20 hp x)).symm

theorem period20 {p q e d:ℕ} (hp:p.Prime) (ho:Odd p) (hq:q.Prime) (hc:p.Coprime q)
    (hd:0<d) :
    Quiet20 (p^d) (q^e) ↔ p^d∣e ∧ (q:ℤ)^e ≡ 1 [ZMOD (p:ℤ)] := by
  have hfr (u:ℕ) : (q:ℤ)^(u*p^d) ≡ (q:ℤ)^u [ZMOD (p:ℤ)]:=by
    rw [pow_mul];simpa only [Nat.cast_pow] using frobenius20 hp (q^u) d
  constructor
  · intro h
    have ht:=Int.modEq_iff_dvd.mp h.s.symm
    have hg:=S_geom hq e
    rw [pow_succ] at hg
    have hu : ((p^d:ℕ):ℤ)∣(q:ℤ)^e-1:=by
      apply stripN19 (hc.pow_left d)
      rw [show ((q:ℤ)^e-1)*q=((q:ℤ)-1)*(S (q^e)-1) by linarith only [hg]]
      exact dvd_mul_of_dvd_right ht _
    have hv:=dvd_sub (Int.modEq_iff_dvd.mp h.t.symm) (dvd_mul_of_dvd_left hu ((e:ℤ)+1))
    rw [P_pp hq,show (q:ℤ)^e*((e:ℤ)+1)-1-((q:ℤ)^e-1)*((e:ℤ)+1)=(e:ℤ) by ring] at hv
    exact ⟨by exact_mod_cast hv,(Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr
      (dvd_pow_self p hd.ne')).trans hu)).symm⟩
  · rintro ⟨⟨u,rfl⟩,hu⟩
    rw [Nat.mul_comm (p^d) u] at *
    exact clock20 hq ho hc ((hfr u).symm.trans hu) d



/-! ### Projection -/
set_option maxHeartbeats 3200000


def C20 (k p:ℕ) : ℤ := (E18 k:ℤ)-((p:ℤ)-1)*M18 k

theorem raw20 (k p:ℕ) :
    C20 k p=((k:ℤ)+1-p)*2^(k+1)+p := by rw [C20,M18.raw,E18.raw];ring

theorem projection20 {k m p e x:ℕ} (h:Hit18 k m) (v:Split17 m p e x) :
    C20 k p * S x * H (p^e) =
      ((E18 k:ℤ)+M18 k)*P (p^e)*(P x-S x) - E18 k*F (p^e)*(F x-S x) := by
  have h1:=h.line
  rw [H,v.f,v.s,v.eq,P_mul (v.cop.pow_left _)] at h1
  have h2:=H_coeff v.pr e
  unfold C20 H
  unfold H at h2
  linarith only [h1,congrArg (fun z:ℤ=>M18 k*S x*z) h2]

theorem cancel_unit20 {p:ℕ} (hp:p.Prime) {a b:ℤ} (ha:¬(p:ℤ)∣a)
    {d:ℕ} (hd:(p:ℤ)^d∣b*a) : (p:ℤ)^d∣b := by
  have hc : p.Coprime a.natAbs:=hp.coprime_iff_not_dvd.mpr
    (fun hv=>ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hv)))
  rw [←Nat.cast_pow] at hd ⊢
  apply stripN19 (hc.pow_left d)
  rw [Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h];exact hd
  · rw [abs_of_nonpos h,mul_neg];exact dvd_neg.mpr hd

theorem H_unit20 {p e:ℕ} (hp:p.Prime) (he:0<e) : ¬(p:ℤ)∣H (p^e) := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [H,F_step hp,add_sub_cancel_right]
  intro hd
  have h1 : (p:ℤ)∣F (p^u)-1:=by
    clear hd he
    induction u with
    | zero => simp [F,P]
    | succ u ih =>
      rw [F_step hp,P_pp hp,add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have h2 : (p:ℤ)∣1:=by simpa using dvd_sub hd h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h2))

theorem residue20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (ht:(p:ℤ)^d∣P (p^e)*(P x-S x)) (hf:(p:ℤ)^d∣(E18 k:ℤ)*(F x-S x)) :
    (p:ℤ)^d∣C20 k p*S x := by
  apply cancel_unit20 v.pr (H_unit20 v.pr he)
  rw [projection20 h v,mul_assoc _ (P _),mul_right_comm (E18 k:ℤ) (F _) (F x-S x)]
  exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_left hf _)

theorem residue_short20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (hd:d≤e) (hf:(p:ℤ)^d∣F x-S x) :
    (p:ℤ)^d∣C20 k p*S x := by
  apply residue20 h v he _ (dvd_mul_of_dvd_right hf _)
  rw [P_pp v.pr]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _) _

theorem Quiet20.obstruction {k m p e x d:ℕ} (w:Quiet20 (p^d) x)
    (h:Hit18 k m) (v:Split17 m p e x) (he:0<e) (hd:0<d) :
    (p:ℤ)^d∣C20 k p := by
  have hs : ¬(p:ℤ)∣S x:=by
    intro hx
    have hu:=Int.modEq_iff_dvd.mp w.s.symm
    rw [Nat.cast_pow] at hu
    have h1 : (p:ℤ)∣1:=by simpa using dvd_sub hx ((dvd_pow_self _ hd.ne').trans hu)
    exact v.pr.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h1))
  have ht:=Int.modEq_iff_dvd.mp (w.s.trans w.t.symm)
  have hf:=Int.modEq_iff_dvd.mp (w.s.trans w.f.symm)
  rw [Nat.cast_pow] at ht hf
  exact cancel_unit20 v.pr hs (residue20 h v he
    (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hf _))



/-! ### Digit -/
set_option maxHeartbeats 3200000


theorem Hit18.digitOne20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hc:(p:ℤ)∣C20 k p) : k+1=p ∨ k+1=2*p := by
  have hl:=h.pmin hp hd
  rw [raw20] at hc
  have ht : (p:ℤ)∣((k:ℤ)+1)*2^(k+1):=by
    rw [show ((k:ℤ)+1)*2^(k+1)=((k:ℤ)+1-p)*2^(k+1)+p+p*(2^(k+1)-1) by ring]
    exact dvd_add hc (dvd_mul_right _ _)
  have hp2 : p.Coprime (2^(k+1)):=(Nat.coprime_two_right.mpr (h.odd.of_dvd_nat hd)).pow_right _
  have hs : p∣k+1:=hp2.dvd_of_dvd_mul_right (by exact_mod_cast ht)
  obtain ⟨s,hs⟩:=hs
  have ha : s≤2:=by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [←hs];omega
  rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>omega

theorem Hit18.digitTwo20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hc:(p:ℤ)^2∣C20 k p) : p=5 ∧ k=9 := by
  have hp' : (p:ℤ)≠0:=by exact_mod_cast hp.ne_zero
  rcases h.digitOne20 hp hd ((dvd_pow_self _ (by decide:2≠0)).trans hc) with h1|h2
  · have he : (k:ℤ)+1=p:=by exact_mod_cast h1
    rw [raw20,he,sub_self,zero_mul,zero_add,pow_two] at hc
    have ht : (p:ℤ)∣1:=(mul_dvd_mul_iff_left hp').mp (by simpa using hc)
    exact (hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast ht))).elim
  · have he : (k:ℤ)+1=2*p:=by exact_mod_cast h2
    rw [raw20,he,h2,Nat.mul_comm 2 p,pow_mul,show (2:ℤ)*p-p=p by ring,
      show (p:ℤ)*(2^p)^2+p=p*((2^p)^2+1) by ring,pow_two (p:ℤ)] at hc
    have ht : (p:ℤ)∣((2:ℤ)^p)^2+1:=(mul_dvd_mul_iff_left hp').mp hc
    have hf : (p:ℤ)∣5:=by
      rw [show (5:ℤ)=((2:ℤ)^p)^2+1-(2^p-2)*(2^p+2) by ring]
      exact dvd_sub ht (dvd_mul_of_dvd_left (binomial18 hp) _)
    have hh : p=5:=(Nat.prime_dvd_prime_iff_eq hp ep5).mp (by exact_mod_cast hf)
    omega

theorem Hit18.digitFour20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    ¬(p:ℤ)^4∣C20 k p := by
  intro hc
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 hp hd ((pow_dvd_pow _ (by decide:2≤4)).trans hc)
  norm_num [C20,E18,M18] at hc

theorem Hit18.fiveNine20 {m e x:ℕ} (h:Hit18 9 m) (v:Split17 m 5 e x) (he:0<e) :
    e=1 ∧ (2:ℤ)∣F x := by
  have h1 : e=1:=by
    by_contra! h2
    have h3 : 1≤f17 x:=by
      rw [f17,one_le_div (by exact_mod_cast p5_pos v.pos)]
      exact_mod_cast P_le_F v.pos
    have hv : f17 (5^2)≤f17 m:=by
      rw [v.eq,f17_mul (v.cop.pow_left _)]
      exact (f17_mono ep5 (by omega:2≤e)).trans
        (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep5.pos)).le h3)
    have ht:=(mul_le_mul_of_nonneg_left hv (f17_pos (by decide:0<2^9)).le).trans_lt h.fm
    rw [f17_pp ep5,f17_pp Nat.prime_two,F_two,ep5_2.2] at ht
    norm_num at ht
  subst e
  refine ⟨rfl,?_⟩
  have hh:=h.line
  rw [H,v.s,v.f,ep5_1.1,ep5_1.2] at hh
  norm_num [M18,E18] at hh
  omega



/-! ### Strip -/
set_option maxHeartbeats 3200000


theorem F_unit20 {p:ℕ} (hp:p.Prime) (e:ℕ) : ¬(p:ℤ)∣F (p^e) := by
  have h:=H_unit20 hp (by omega:0<e+1)
  rw [H,F_step hp,add_sub_cancel_right] at h
  exact h

theorem transfer20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (hd:d≤e) :
    ((p:ℤ)^d∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣C20 k p*S x) := by
  have ht : (p:ℤ)^d∣P (p^e)*(P x-S x):=by
    rw [P_pp v.pr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _) _
  refine ⟨fun hf=>residue20 h v he ht hf,?_⟩
  intro hu
  apply cancel_unit20 v.pr (F_unit20 v.pr e)
  have hw:=dvd_sub (dvd_mul_of_dvd_right ht ((E18 k:ℤ)+M18 k)) (dvd_mul_of_dvd_left hu (H (p^e)))
  rw [projection20 h v,←mul_assoc ((E18 k:ℤ)+M18 k),sub_sub_cancel] at hw
  rw [L,mul_right_comm]
  exact hw



/-! ### Digits -/
set_option maxHeartbeats 3200000


theorem Hit18.digitIff20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    (p:ℤ)∣C20 k p ↔ p∣k+1 := by
  constructor
  · intro hu
    rcases h.digitOne20 hp hd hu with ht|ht <;> simp [ht]
  · intro ht
    have hu : (p:ℤ)∣(k:ℤ)+1:=by exact_mod_cast ht
    rw [raw20]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_sub hu (dvd_refl _)) _) (dvd_refl _)

theorem Hit18.nodouble20 {k m p e x:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:2≤e) :
    ¬(p:ℤ)^2∣C20 k p := by
  intro hu
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 v.pr (v.left.pd (by omega)) hu
  have hh:=(h.fiveNine20 v (by omega)).1
  omega

theorem Hit18.loss20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (hd:d≤e) (hc:¬p∣k+1) :
    (p:ℤ)^d∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣S x := by
  have hu:=mt (h.digitIff20 v.pr (v.left.pd he)).mp hc
  rw [transfer20 h v he hd,mul_comm (C20 k p)]
  exact ⟨cancel_unit20 v.pr hu,fun hv=>dvd_mul_of_dvd_left hv _⟩

theorem Hit18.resonant20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x)
    (hd:d+1≤e) (hc:p∣k+1) :
    (p:ℤ)^(d+1)∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣S x := by
  have he : 0<e:=by omega
  obtain ⟨u,hu⟩:=(h.digitIff20 v.pr (v.left.pd he)).mpr hc
  rw [transfer20 h v he hd,hu,pow_succ,mul_comm ((p:ℤ)^d),mul_assoc,mul_dvd_mul_iff_left
    (show (p:ℤ)≠0 by exact_mod_cast v.pr.ne_zero),mul_comm u]
  rcases Nat.eq_zero_or_pos d with rfl|hd'
  · simp
  have hv : ¬(p:ℤ)∣u:=by
    intro hv
    apply h.nodouble20 v (by omega)
    rw [hu,pow_two]
    exact mul_dvd_mul (dvd_refl _) hv
  exact ⟨cancel_unit20 v.pr hv,fun hs=>dvd_mul_of_dvd_left hs _⟩



/-! ### Witness -/
set_option maxHeartbeats 3200000


theorem local_clocks20 {p x d:ℕ} (hp:p.Prime) (ho:Odd p) (hx:0<x) (hc:p.Coprime x)
    (hd:0<d)
    (h:∀ q b:ℕ, q.Prime → 0<b → Part17 x (q^b) → p^d∣b ∧ (q:ℤ)^b ≡ 1 [ZMOD (p:ℤ)]) :
    Quiet20 (p^d) x := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => constructor <;>simp [P,S,F]
  | prime_pow q b hq hb =>
    have hq':=hc.of_dvd_right (dvd_pow_self q hb.ne')
    exact (period20 hp ho hq hq' hd).mpr (h q b hq hb (Part17.refl _))
  | coprime x y hx hy hxy ix iy =>
    have ha:Part17 (x*y) x:=⟨_,hxy,rfl⟩
    have hb:Part17 (x*y) y:=⟨_,hxy.symm,Nat.mul_comm _ _⟩
    exact (ix (by omega) (hc.of_dvd_right ha.dvd) (fun q b hq hpos hv=>h q b hq hpos (ha.trans hv))).mul
      (iy (by omega) (hc.of_dvd_right hb.dvd) (fun q b hq hpos hv=>h q b hq hpos (hb.trans hv))) hxy

theorem odd_four20 {x:ℕ} (ho:Odd x)
    (h:∀ q b:ℕ, q.Prime → 0<b → Part17 x (q^b) → b%4≠2 ∧ b%4≠3) : Odd (F x) := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp [F,P]
  | prime_pow q b hq hb =>
    have h4:=h q b hq hb (Part17.refl _)
    have hq':=ho.of_dvd_nat (dvd_pow_self q hb.ne')
    rw [Int.odd_iff]
    rcases Nat.even_or_odd b with ⟨u,hu⟩|⟨u,hu⟩
    · rw [show b=2*u by omega,(F_mod_two hq hq' _).1];omega
    · rw [hu,(F_mod_two hq hq' _).2];omega
  | coprime x y hx hy hxy ix iy =>
    have ha:Part17 (x*y) x:=⟨_,hxy,rfl⟩
    have hb:Part17 (x*y) y:=⟨_,hxy.symm,Nat.mul_comm _ _⟩
    rw [F_mul hxy]
    exact (ix (ho.of_dvd_nat ha.dvd) (fun q b hq hpos hv=>h q b hq hpos (ha.trans hv))).mul
      (iy (ho.of_dvd_nat hb.dvd) (fun q b hq hpos hv=>h q b hq hpos (hb.trans hv)))

theorem no_quiet20 {k m p e x:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (w:Quiet20 (p^2) x) :
    p=5 ∧ k=9 ∧ e=1 ∧ ∃ q b:ℕ, q.Prime ∧ 0<b ∧ Part17 x (q^b) ∧ (b%4=2 ∨ b%4=3) := by
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 v.pr (v.left.pd he) (w.obstruction h v he (by decide))
  obtain ⟨he,hf⟩:=h.fiveNine20 v he
  refine ⟨rfl,rfl,he,?_⟩
  by_contra! hh
  have hu:=Int.odd_iff.mp (odd_four20 (h.odd.of_dvd_nat v.right.dvd) hh)
  omega

theorem Hit18.cross20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧ ¬p^2*(p-1)∣b := by
  obtain ⟨e,x,v⟩:=split17 h.pos hp
  have he:=v.powpos hd
  by_contra! hb
  have hh (q b:ℕ) (hq:q.Prime) (hb':0<b) (hv:Part17 x (q^b)) : p^2*(p-1)∣b:=by
    have hne : q≠p:=by intro h';subst q;exact v.clear (hv.pd hb')
    exact hb q b hq hne hb' (v.right.trans hv)
  have hw : Quiet20 (p^2) x:=by
    apply local_clocks20 hp (h.odd.of_dvd_nat hd) v.pos v.cop (by decide)
    intro q b hq hb' hv
    have h0:=hh q b hq hb' hv
    refine ⟨(dvd_mul_right _ _).trans h0,?_⟩
    obtain ⟨a,ha⟩:=(dvd_mul_left (p-1) (p^2)).trans h0
    rw [ha,pow_mul]
    simpa using (fermat20 hp (v.cop.of_dvd_right (hv.pd hb'))).pow a
  obtain ⟨rfl,_,_,q,b,hq,hb',hv,hr⟩:=no_quiet20 h v he hw
  have : 4∣b:=(show 4∣5^2*(5-1) by decide).trans (hh q b hq hb' hv)
  omega



/-! ### Rise -/
set_option maxHeartbeats 3200000


theorem grow20 {p x:ℕ} (h:(x:ℤ) ≡ 1 [ZMOD (p:ℤ)]) (d:ℕ) :
    (x:ℤ)^(p^d) ≡ 1 [ZMOD (p:ℤ)^(d+1)] := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    let y:ℤ:=(x:ℤ)^(p^d)
    have hy : y ≡ 1 [ZMOD (p:ℤ)]:=by simpa [y] using h.pow (p^d)
    have hs : (p:ℤ)∣∑ i∈Finset.range p,y^i:=by
      have hz : (p:ℤ)∣∑ i∈Finset.range p,(y^i-1):=by
        apply Finset.dvd_sum;intro i _
        exact Int.modEq_iff_dvd.mp (by simpa using (hy.pow i).symm)
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hz
      simpa using dvd_add hz (dvd_refl (p:ℤ))
    have ht:=mul_dvd_mul hs (Int.modEq_iff_dvd.mp ih.symm)
    change (p:ℤ)*(p:ℤ)^(d+1)∣(∑ i∈Finset.range p,y^i)*(y-1) at ht
    rw [geom_sum_mul,mul_comm (p:ℤ),←pow_succ] at ht
    rw [pow_succ p,pow_mul]
    exact (Int.modEq_iff_dvd.mpr ht).symm

theorem raise20 {p q b c d:ℕ} (hp:p.Prime) (hc:p.Coprime q) (hbc:b≤c)
    (hq:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) (hb:b ≡ c [MOD p^d]) :
    (q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^(d+1)] := by
  obtain ⟨u,hu⟩:=(Nat.modEq_iff_dvd' hbc).mp hb
  have ht : c=u*p^d+b:=by rw [Nat.mul_comm];omega
  rw [ht,pow_add (q:ℤ)] at hq ⊢
  have hh:=Int.modEq_iff_dvd.mp hq
  rw [←sub_one_mul,←Nat.cast_pow q b] at hh
  have hz:=Int.modEq_iff_dvd.mpr (stripN19 (hc.pow_right b) hh)
  have ha:=(frobenius20 hp (q^u) d)
  rw [Nat.cast_pow,←pow_mul] at ha
  have hs:=grow20 (x:=q^u) (p:=p) (by rw [Nat.cast_pow];exact (hz.trans ha).symm) d
  rw [Nat.cast_pow,←pow_mul] at hs
  simpa using (hs.symm.mul_right ((q:ℤ)^b))



/-! ### Weight -/
set_option maxHeartbeats 3200000


def W20 (A B:ℤ) (q b:ℕ) : ℤ := A*F (q^b)+B*S (q^b)

theorem coefficient20 {q:ℕ} (hq:q.Prime) (A B:ℤ) (b:ℕ) :
    ((q:ℤ)-1)^2*W20 A B q b =
    (A*((q:ℤ)-1)*(b+1:ℤ)+B*((q:ℤ)-1)-A)*(q:ℤ)^(b+1) - (B*((q:ℤ)-1)-A) := by
  have h1:=H_coeff hq b
  rw [H,P_pp hq] at h1
  have h2:=S_geom hq b
  rw [W20,pow_succ (q:ℤ) b]
  rw [pow_succ] at h2
  linarith only [congrArg (fun z:ℤ=>((q:ℤ)-1)*A*z) h1,congrArg (fun z:ℤ=>(B*((q:ℤ)-1)-A)*z) h2]

theorem weight_diff20 {q:ℕ} (hq:q.Prime) (A B:ℤ) (b c:ℕ) :
    (W20 A B q c-W20 A B q b)*((q:ℤ)-1)^2 =
    (A*((q:ℤ)-1)*(c+1:ℤ)+B*((q:ℤ)-1)-A)*((q:ℤ)^c-q^b)*q+
    (((c:ℤ)-b)*A*((q:ℤ)-1))*(q:ℤ)^(b+1) := by
  rw [mul_comm, mul_sub,coefficient20 hq,coefficient20 hq,pow_succ (q:ℤ) c,pow_succ (q:ℤ) b]
  ring

theorem weight_step20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^d])
    (hw:W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d]) : b ≡ c [MOD p^d] := by
  have hh:=dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hw) (((q:ℤ)-1)^2)
  rw [weight_diff20 hq] at hh
  have h1:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hx)
    (A*((q:ℤ)-1)*(c+1:ℤ)+B*((q:ℤ)-1)-A)) (q:ℤ)
  have h2:=dvd_sub hh h1
  rw [add_sub_cancel_left,←Nat.cast_pow q (b+1),←Nat.cast_pow p d] at h2
  have h3:=stripN19 ((hc.pow_right (b+1)).pow_left d) h2
  rw [Nat.cast_pow] at h3
  rw [Nat.modEq_iff_dvd,Nat.cast_pow]
  exact cancel_unit20 hp ha (cancel_unit20 hp hu h3)



/-! ### Extract -/
set_option maxHeartbeats 3200000


theorem obstruction20 {n p e x:ℕ} (v:Split17 n p e x) (he:0<e) (ha:a n=(σ 1 n:ℤ)) :
    (p:ℤ)^e∣F x-((p:ℤ)-1)*S x := by
  have hn:0<n:=by rw [v.eq];exact Nat.mul_pos (Nat.pow_pos v.pr.pos) v.pos
  have h1:=equation19 hn ha
  rw [v.s,v.f,v.eq,P_mul (v.cop.pow_left _)] at h1
  have h2:=H_coeff v.pr e
  unfold H at h2
  have h3 : (F x-((p:ℤ)-1)*S x)*H (p^e)=(2*P x-F x-S x)*P (p^e):=by
    unfold H;linarith only [h1,congrArg (fun z:ℤ=>S x*z) h2]
  apply cancel_unit20 v.pr (H_unit20 v.pr he)
  rw [h3,P_pp v.pr]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _



/-! ### Rigid -/
set_option maxHeartbeats 3200000


theorem weight_down20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)])
    (hw:W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d]) : b ≡ c [MOD p^d] := by
  induction d with
  | zero => rw [pow_zero];exact Nat.modEq_one
  | succ d ih =>
    have h0:=Int.modEq_iff_dvd.mpr ((pow_dvd_pow (p:ℤ) (Nat.le_succ d)).trans
      (Int.modEq_iff_dvd.mp hw))
    have h1:=ih h0
    rcases le_total b c with h2|h2
    · exact weight_step20 hp hq hc ha hu (raise20 hp hc h2 hx h1) hw
    · exact (weight_step20 hp hq hc ha hu (raise20 hp hc h2 hx.symm h1.symm) hw.symm).symm

theorem weight_up20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (hu:¬(p:ℤ)∣(q:ℤ)-1) (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)])
    (he:b ≡ c [MOD p^d]) : W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d] := by
  have hq' : (q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^(d+1)] := by
    rcases le_total b c with h|h
    · exact raise20 hp hc h hx he
    · exact (raise20 hp hc h hx.symm he.symm).symm
  have h1:=(pow_dvd_pow (p:ℤ) (Nat.le_succ d)).trans (Int.modEq_iff_dvd.mp hq')
  have h2:=Nat.modEq_iff_dvd.mp he;rw [Nat.cast_pow] at h2
  rw [Int.modEq_iff_dvd]
  apply cancel_unit20 hp hu
  apply cancel_unit20 hp hu
  rw [mul_assoc _ ((q:ℤ)-1),←pow_two,weight_diff20 hq]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _) _)

theorem weight_iff20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) :
    W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d] ↔ b ≡ c [MOD p^d] :=
  ⟨weight_down20 hp hq hc ha hu hx,weight_up20 hp hq hc hu hx⟩



/-! ### Permutation -/
set_option maxHeartbeats 3200000


theorem section20 {p q:ℕ} (hp:p.Prime) (hc:p.Coprime q) (r i j:ℕ) :
    (q:ℤ)^(r+(p-1)*i) ≡ (q:ℤ)^(r+(p-1)*j) [ZMOD (p:ℤ)] := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  have h:=fermat20 hp hc
  have hi := h.pow i
  have hj := h.pow j
  rw [one_pow] at hi hj
  exact (hi.trans hj.symm).mul_left _

theorem section_iff20 {p q d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r i j:ℕ) :
    W20 A B q (r+(p-1)*i) ≡ W20 A B q (r+(p-1)*j) [ZMOD (p:ℤ)^d] ↔
    i ≡ j [MOD p^d] := by
  rw [weight_iff20 hp hq hc ha hu (section20 hp hc r i j)]
  have hh:p.Coprime (p-1):=(Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right _)
  constructor
  · intro ht
    exact Nat.ModEq.cancel_left_of_coprime (hh.pow_left d).gcd_eq_one
      (Nat.ModEq.add_left_cancel' r ht)
  · intro ht;exact (ht.mul_left _).add_left _

/-- Independent of any conjectured solution: on each section of exponents
modulo p−1, the linear combination permutes all residues modulo p^d. -/
theorem permutation20 {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r d:ℕ) :
    Function.Bijective (fun i:ZMod (p^d)=>
      (W20 A B q (r+(p-1)*i.val):ZMod (p^d))) := by
  let _ : NeZero (p^d) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at hij
  have h: i.val ≡ j.val [MOD p^d]:=(section_iff20 hp hq hc ha hu _ _ _).mp hij
  exact ZMod.val_injective _ (h.eq_of_lt_of_lt i.val_lt j.val_lt)

/-- There is exactly one residue class of indices t yielding the prescribed
target, for exponents r+(p-1)t. -/
theorem unique_class20 {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r d:ℕ) (z:ℤ) :
    ∃ i:ℕ, i<p^d ∧ ∀ t:ℕ,
      W20 A B q (r+(p-1)*t) ≡ z [ZMOD (p:ℤ)^d] ↔ t ≡ i [MOD p^d] := by
  let _ : NeZero (p^d) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  obtain ⟨i,hi⟩:=(permutation20 (B:=B) hp hq hc ha hu r d).2 (z:ZMod (p^d))
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at hi
  refine ⟨i.val,i.val_lt,fun t=>?_⟩
  rw [←section_iff20 (B:=B) hp hq hc ha hu r t i.val]
  exact ⟨fun hj=>hj.trans hi.symm,fun hj=>hj.trans hi⟩



/-! ### Axis -/
set_option maxHeartbeats 3200000

/-- Coefficient of the prime-direction correction term; independent of the exponent. -/
def axisC20 (p b : ℕ) : ℤ := F b - ((p:ℤ)-1)*S b

theorem prime_ray20 {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : p.Coprime b) (e : ℕ) :
    D (p^e*b) = P (p^e)*D b - H (p^e)*axisC20 p b := by
  have cop := hc.pow_left e
  have h := L_pp hp e
  unfold L H at h
  rw [D_eq (mul_pos (Nat.pow_pos hp.pos) hb), D_eq hb, P_mul cop, F_mul cop, S_mul cop]
  unfold axisC20 H
  linarith only [congrArg (fun t : ℤ => t * S b) h]
theorem S_pp_lower20 {p : ℕ} (hp : p.Prime) (e : ℕ) : (e:ℤ)+1 ≤ S (p^e) := by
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
theorem det_step20 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^(e+1))*H (p^e) < P (p^e)*H (p^(e+1)) := by
  have hp1 : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hS := S_pp_lower20 hp e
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

theorem det_pos20 {p i j : ℕ} (hp : p.Prime) (h : i < j) :
    P (p^j)*H (p^i) < P (p^i)*H (p^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hl
    · subst j
      exact det_step20 hp i
    · apply lt_of_mul_lt_mul_left _ (P_pp_pos hp j).le
      linarith only [mul_lt_mul_of_pos_left (det_step20 hp j) (P_pp_pos hp i),
        mul_lt_mul_of_pos_left (ih hl) (P_pp_pos hp (j+1))]

/-- If two exponents solve the equation on one prime ray, then all do,
    including the base exponent zero. The two necessary vanishing conditions
    are recorded explicitly. -/
theorem two_implies_all20 {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    axisC20 p b = 0 ∧ a b = (σ 1 b : ℤ) ∧ ∀ e : ℕ, a (p^e*b) = (σ 1 (p^e*b) : ℤ) := by
  have di : D (p^i*b) = 0 := sub_eq_zero.mpr hi
  have dj : D (p^j*b) = 0 := sub_eq_zero.mpr hj
  rw [prime_ray20 hp hb hc] at di dj
  have hz : (P (p^i)*H (p^j) - P (p^j)*H (p^i))*axisC20 p b = 0 := by
    linarith only [congrArg (fun t : ℤ => t*P (p^j)) di, congrArg (fun t : ℤ => t*P (p^i)) dj]
  have hC := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr (det_pos20 hp hij)).ne'
  rw [hC, mul_zero, sub_zero] at di
  have hD := (mul_eq_zero.mp di).resolve_left (P_pp_pos hp i).ne'
  refine ⟨hC, sub_eq_zero.mp hD, fun e => ?_⟩
  apply sub_eq_zero.mp
  change D (p^e*b) = 0
  rw [prime_ray20 hp hb hc, hC, hD]
  ring
theorem fp5_exponent20 {q : ℕ} (hq : q.Prime) (e : ℕ) :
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
theorem tau_prime_forces_ratio20 {p b : ℕ} (hp : p.Prime) (hb : 0<b)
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
      (s5_pos hb).le) (fp5_exponent20 hq e)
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

theorem tau5_extract20 {p b t r : ℕ} {x : ℤ} (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime b)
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
theorem two_solutions_only_dyadic20 {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    p = 2 ∧ b = 1 := by
  obtain ⟨hz,ha,_⟩ := two_implies_all20 hp hb hc hij hi hj
  unfold axisC20 at hz
  by_cases he : p=2
  · subst p
    norm_num at hz
    refine ⟨rfl,?_⟩
    by_contra hn
    exact (L_pos (by omega : 1<b)).ne' hz
  · have hd : D b=0 := sub_eq_zero.mpr ha
    rw [D_eq hb] at hd
    have ht : p ∣ b.divisors.card :=
      tau5_extract20 (r:=p) (t:=1) (x:=S b) hp he hc (dvd_refl _) hp.not_dvd_one
        (by push_cast; linarith only [hd,hz])
    linarith only [tau_prime_forces_ratio20 hp hb ht,hz]



/-! ### Grid -/
set_option maxHeartbeats 3200000


structure Grid20 (p q x:ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  pos : 0<x
  pq : p.Coprime q
  px : p.Coprime x
  qx : q.Coprime x
  pu : ¬(p:ℤ)∣(q:ℤ)-1
  qu : ¬(q:ℤ)∣(p:ℤ)-1
  pf : ¬(p:ℤ)∣F x
  qf : ¬(q:ℤ)∣F x

theorem Grid20.flip {p q x:ℕ} (v:Grid20 p q x) : Grid20 q p x:=
  ⟨v.hq,v.hp,v.pos,v.pq.symm,v.qx,v.px,v.qu,v.pu,v.qf,v.pf⟩

theorem Grid20.cop {p q x:ℕ} (v:Grid20 p q x) (b:ℕ) : p.Coprime (q^b*x) :=
  (v.pq.pow_right b).mul_right v.px

theorem Grid20.tail {p q x:ℕ} (v:Grid20 p q x) (b:ℕ) : 0<q^b*x :=
  Nat.mul_pos (Nat.pow_pos v.hq.pos) v.pos

structure Hit20 (p q x e b:ℕ) : Prop where
  he : 0<e
  hb : 0<b
  eq : a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)

theorem Hit20.flip {p q x e b:ℕ} (h:Hit20 p q x e b) : Hit20 q p x b e :=
  ⟨h.hb,h.he,by rw [Nat.mul_left_comm];exact h.eq⟩

theorem Grid20.weight {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b) :
    (p:ℤ)^e∣W20 (F x) (-((p:ℤ)-1)*S x) q b := by
  have hv:Split17 (p^e*(q^b*x)) p e (q^b*x):=⟨v.hp,v.tail _,v.cop _,rfl⟩
  have hu:=obstruction20 hv h.he h.eq
  rw [F_mul (v.qx.pow_left _),S_mul (v.qx.pow_left _)] at hu
  rw [W20,show F x*F (q^b)+(-((p:ℤ)-1)*S x)*S (q^b)
    =F (q^b)*F x-((p:ℤ)-1)*(S (q^b)*S x) by ring]
  exact hu

theorem Grid20.lock {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hq:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) : b ≡ c [MOD p^min e f] := by
  have hb:=(pow_dvd_pow (p:ℤ) (min_le_left e f)).trans (v.weight h)
  have hc:=(pow_dvd_pow (p:ℤ) (min_le_right e f)).trans (v.weight h')
  exact weight_down20 v.hp v.hq v.pq v.pf v.pu hq (Int.modEq_iff_dvd.mpr (dvd_sub hc hb))

theorem Grid20.index {p q x e f b c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (h0:e%(q-1)=f%(q-1)) : e ≡ f [MOD q^min b c] := by
  apply v.flip.lock h.flip h'.flip
  have ha (u:ℕ) : (p:ℤ)^u ≡ (p:ℤ)^(u%(q-1)) [ZMOD (q:ℤ)]:=by
    have hs:=section20 v.hq v.pq.symm (u%(q-1)) (u/(q-1)) 0
    rw [Nat.mod_add_div,Nat.mul_zero,Nat.add_zero] at hs;exact hs
  exact (ha e).trans (by rw [h0];exact (ha f).symm)



/-! ### Motion -/
set_option maxHeartbeats 3200000


theorem decline20 {p y e f:ℕ} (hp:p.Prime) (hy:0<y) (hc:p.Coprime y) (hef:e<f)
    (hv:0<axisC20 p y) (hd:D (p^e*y)≤0) : D (p^f*y)<0 := by
  rw [prime_ray20 hp hy hc] at hd ⊢
  apply lt_of_mul_lt_mul_left _ (P_pp_pos hp e).le
  linarith only [mul_lt_mul_of_pos_right (det_pos20 hp hef) hv,
    mul_le_mul_of_nonneg_left hd (P_pp_pos hp f).le]

theorem Grid20.up {p q x b:ℕ} (v:Grid20 p q x) (hb:p-1≤b) : 0<axisC20 p (q^b*x) := by
  have hs:=s5_pos (Nat.pow_pos v.hq.pos (n:=b))
  have h0 : (p:ℤ)-1≤b:=by omega
  have hi:=(mul_le_mul_of_nonneg_right h0 hs.le).trans_lt (fp5_exponent20 v.hq b)
  rw [axisC20,S_mul (v.qx.pow_left _),F_mul (v.qx.pow_left _),sub_pos,←mul_assoc]
  exact (mul_lt_mul_of_pos_right hi (s5_pos v.pos)).trans_le
    (mul_le_mul_of_nonneg_left (fs5 v.pos) (f5_pos (Nat.pow_pos v.hq.pos)).le)

theorem Grid20.diagonal {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c) (hef:e<f) (hbc:b<c)
    (hb:p-1≤b) (hf:q-1≤f) : False := by
  have hu : D (p^e*(q^b*x))=0:=sub_eq_zero.mpr h.eq
  have hv:=decline20 v.hp (v.tail _) (v.cop _) hef (v.up hb) hu.le
  rw [Nat.mul_left_comm] at hv
  have hw:=decline20 v.hq (v.flip.tail _) (v.flip.cop _) hbc (v.flip.up hf) hv.le
  exact hw.ne (sub_eq_zero.mpr h'.flip.eq : D (q^c*(p^f*x))=0)

theorem Grid20.sameFirst {p q x e b c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x e c) : b=c := by
  have hx : 1<p^e*x:=(Nat.one_lt_pow h.he.ne' v.hp.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ v.pos)
  rcases lt_trichotomy b c with hi|hi|hi
  · exact (hx.ne' (two_solutions_only_dyadic20 v.hq (v.flip.tail _) (v.flip.cop _) hi
      h.flip.eq h'.flip.eq).2).elim
  · exact hi
  · exact (hx.ne' (two_solutions_only_dyadic20 v.hq (v.flip.tail _) (v.flip.cop _) hi
      h'.flip.eq h.flip.eq).2).elim

def Wing20 (p q e b:ℕ) : Prop := p-1≤b ∧ e<q^b

theorem Grid20.tilt {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hu:Wing20 p q e b) (hv:Wing20 p q f c)
    (hr:e%(q-1)=f%(q-1)) (hef:e<f) : False := by
  have hh:=v.index h h' hr
  have hl : q^min b c ≤ f-e:=Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hef.le).mp hh)
  have hb : b<c:=by
    by_contra! h1;rw [min_eq_right h1] at hl
    have:=hv.2;omega
  have hf : q-1≤f:=by
    have hq:=v.hq.two_le
    have hl' := Nat.le_of_dvd (show 0<f-e by omega)
      ((Nat.modEq_iff_dvd' hef.le).mp (show e ≡ f [MOD q-1] from hr))
    omega
  exact v.diagonal h h' hef hb hu.1 hf

theorem Grid20.wing {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hu:Wing20 p q e b) (hv:Wing20 p q f c)
    (hr:e%(q-1)=f%(q-1)) : e=f ∧ b=c := by
  rcases lt_trichotomy e f with hef|rfl|hfe
  · exact (v.tilt h h' hu hv hr hef).elim
  · exact ⟨rfl,v.sameFirst h h'⟩
  · exact (v.tilt h' h hv hu hr.symm hfe).elim



/-! ### Count -/
set_option maxHeartbeats 3200000


theorem Grid20.inside {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b)
    (h1:¬Wing20 p q e b) (h2:¬Wing20 q p b e) : b<p-1 := by
  by_contra! hb
  have he : q^b≤e:=le_of_not_gt (fun hx=>h1 ⟨hb,hx⟩)
  have hx : b<q^b:=Nat.lt_pow_self v.hq.one_lt
  have hy : e<p^e:=Nat.lt_pow_self v.hp.one_lt
  have hz : q≤q^b:=by simpa using Nat.pow_le_pow_right v.hq.pos h.hb
  exact h2 ⟨by omega,by omega⟩

instance instWing20 (p q e b : ℕ) : Decidable (Wing20 p q e b) := by unfold Wing20;infer_instance

def Slot20 (p q:ℕ) (t:ℕ×ℕ) : ℕ :=
  if Wing20 p q t.1 t.2 then t.1%(q-1)
  else if Wing20 q p t.2 t.1 then q-1+t.2%(p-1)
  else q-1+(p-1)+(t.2-1)

theorem Grid20.slotBound {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b) :
    Slot20 p q (e,b)<q+2*p-4 := by
  have hp:=v.hp.two_le
  have hq:=v.hq.two_le
  have h0:=h.hb
  have he:=Nat.mod_lt e (show 0<q-1 by omega)
  have hb:=Nat.mod_lt b (show 0<p-1 by omega)
  simp only [Slot20]
  split
  · omega
  · next ha =>
      split
      · omega
      · next hb' =>have:=v.inside h ha hb';omega

theorem Grid20.inject {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hs:Slot20 p q (e,b)=Slot20 p q (f,c)) : (e,b)=(f,c) := by
  have hp:=v.hp.two_le
  have hq:=v.hq.two_le
  have he:=Nat.mod_lt e (show 0<q-1 by omega)
  have hb:=Nat.mod_lt b (show 0<p-1 by omega)
  have hf:=Nat.mod_lt f (show 0<q-1 by omega)
  have hc:=Nat.mod_lt c (show 0<p-1 by omega)
  simp only [Slot20] at hs
  by_cases h1:Wing20 p q e b
  · rw [if_pos h1] at hs
    by_cases h2:Wing20 p q f c
    · rw [if_pos h2] at hs
      exact Prod.ext (v.wing h h' h1 h2 hs).1 (v.wing h h' h1 h2 hs).2
    · rw [if_neg h2] at hs;split at hs <;>omega
  rw [if_neg h1] at hs
  by_cases h2:Wing20 p q f c
  · rw [if_pos h2] at hs;split at hs <;>omega
  rw [if_neg h2] at hs
  by_cases h3:Wing20 q p b e
  · rw [if_pos h3] at hs
    by_cases h4:Wing20 q p c f
    · rw [if_pos h4] at hs
      obtain ⟨a,b'⟩:=v.flip.wing h.flip h'.flip h3 h4 (Nat.add_left_cancel hs)
      exact Prod.ext b' a
    · rw [if_neg h4] at hs;omega
  rw [if_neg h3] at hs
  by_cases h4:Wing20 q p c f
  · rw [if_pos h4] at hs;omega
  rw [if_neg h4] at hs
  have hbc : b=c:=by have:=h.hb;have:=h'.hb;omega
  subst c
  exact Prod.ext (v.flip.sameFirst h.flip h'.flip) rfl

/-- A uniform linear bound on a two-exponent grid. The bound is independent
of the cofactor x, including both its number of primes and their exponents. -/
theorem Grid20.count {p q x:ℕ} (v:Grid20 p q x) (T:Finset (ℕ×ℕ))
    (h:∀ t∈T, Hit20 p q x t.1 t.2) : T.card≤q+2*p-4 := by
  rw [←Finset.card_range (q+2*p-4)]
  apply Finset.card_le_card_of_injOn (Slot20 p q)
  · rintro ⟨e,b⟩ ht
    exact Finset.mem_range.mpr (v.slotBound (h (e,b) ht))
  · rintro ⟨e,b⟩ hb ⟨f,c⟩ hc hs
    exact v.inject (h (e,b) hb) (h (f,c) hc) hs



/-! ### Open -/
set_option maxHeartbeats 3200000


theorem Hit18.crossOne20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) (hz:¬p∣k+1) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧
      (¬p∣b ∨ ¬(q:ℤ)^b ≡ 1 [ZMOD (p:ℤ)]) := by
  obtain ⟨e,x,v⟩:=split17 h.pos hp
  have he:=v.powpos hd
  by_contra! hb
  have hw : Quiet20 (p^1) x:=by
    apply local_clocks20 hp (h.odd.of_dvd_nat hd) v.pos v.cop (by decide)
    intro q b hq hb' hv
    rw [pow_one]
    have hne:q≠p:=by intro hh;subst q;exact v.clear (hv.pd hb')
    exact hb q b hq hne hb' (v.right.trans hv)
  have hc:=hw.obstruction h v he (by decide)
  rw [pow_one] at hc
  exact hz ((h.digitIff20 hp hd).mp hc)

theorem Hit18.collapse20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hz:∀ q b:ℕ, q.Prime → q≠p → 0<b → Part17 m (q^b) → p*(p-1)∣b) :
    k+1=p ∨ k+1=2*p := by
  apply h.digitOne20 hp hd
  rw [h.digitIff20 hp hd]
  by_contra hu
  obtain ⟨q,b,hq,hn,hb,hv,hc⟩:=h.crossOne20 hp hd hu
  have hh:=hz q b hq hn hb hv
  rcases hc with hc|hc
  · exact hc ((dvd_mul_right _ _).trans hh)
  · obtain ⟨u,he⟩:=(dvd_mul_left _ _).trans hh
    apply hc;rw [he,pow_mul]
    simpa using (fermat20 hp ((Nat.coprime_primes hp hq).mpr (Ne.symm hn))).pow u

theorem clock_obstruction20 {k m:ℕ} (ho:Odd m) (ha:a (2^k*m)=(σ 1 (2^k*m):ℤ))
    {p:ℕ} (hp:p.Prime) (hd:p∣m) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧ ¬p^2*(p-1)∣b := by
  have h0 : 0<m:=by have:=Nat.odd_iff.mp ho;omega
  exact (show Hit18 k m from ⟨ho,hp.one_lt.trans_le (Nat.le_of_dvd h0 hd),ha⟩).cross20 hp hd

theorem conjecture_clock20 (k:ℕ) {m:ℕ} (ho:Odd m)
    (hs:1<m → ∃ p:ℕ, p.Prime ∧ p∣m ∧
      ∀ q b:ℕ, q.Prime → q≠p → 0<b → Part17 m (q^b) → p^2*(p-1)∣b) :
    a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t:ℕ, 2^k*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1:m=1
  · exact ⟨k,by simp [h1]⟩
  obtain ⟨p,hp,hd,hx⟩:=hs (by have:=Nat.odd_iff.mp ho;omega)
  obtain ⟨q,b,hq,hn,hb,hv,hf⟩:=clock_obstruction20 ho ha hp hd
  exact (hf (hx q b hq hn hb hv)).elim

theorem two_indices20 {p q x:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q) (hx:0<x)
    (hc:(p*q).Coprime x) (hu:¬p∣q-1) (hf:¬(p:ℤ)∣F x) (hg:¬(q:ℤ)∣F x)
    (T:Finset (ℕ×ℕ)) (h:∀ t∈T, 0<t.1 ∧ 0<t.2 ∧
      a (p^t.1*(q^t.2*x))=(σ 1 (p^t.1*(q^t.2*x)):ℤ)) :
    T.card≤q+2*p-4 := by
  have hv:¬(p:ℤ)∣(q:ℤ)-1:=by
    rw [←Nat.cast_one (R:=ℤ),←Nat.cast_sub hq.one_le]
    exact mt Int.natCast_dvd_natCast.mp hu
  have hw:¬(q:ℤ)∣(p:ℤ)-1:=by
    rw [←Nat.cast_one (R:=ℤ),←Nat.cast_sub hp.one_le]
    intro hh
    have ht:=Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Int.natCast_dvd_natCast.mp hh)
    omega
  have v:Grid20 p q x:=⟨hp,hq,hx,(Nat.coprime_primes hp hq).mpr hl.ne,
    hc.of_dvd_left (dvd_mul_right _ _),hc.of_dvd_left (dvd_mul_left _ _),hv,hw,hf,hg⟩
  exact v.count T (fun t ht=>⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2⟩)




/-! ## A polynomial bound for two arbitrary prime-power blocks
Self-contained file. Does not settle all cases of the unrestricted conjecture.
Key statements: Pair21.notzero, Pair21.lowerBlock, Pair21.upperBlock,
two_prime_height21, sharp21, sharp_attained21, sixth_power21, rectangle21.
-/

/-! ### Swap -/
set_option maxHeartbeats 3200000

theorem bern21 (q n : ℕ) (hn : n≤q+1) :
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

theorem doubling21 (q n : ℕ) (hn : 2*n≤q+1) :
    (q+1)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  have h := bern21 q n (by omega)
  nlinarith [Nat.mul_le_mul_right ((q+1)^n) (by omega : q+1≤2*(q+1-n))]

theorem exchange_step21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    (q+1)^p ≤ q^p*p := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hq
    rw [hv]
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  · have ha := doubling21 q (p/2) (by omega)
    have hb := doubling21 q (p-p/2) (by omega)
    calc
      _ = (q+1)^(p/2)*(q+1)^(p-p/2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ (2*q^(p/2))*(2*q^(p-p/2)) := Nat.mul_le_mul ha hb
      _ = (q^(p/2)*q^(p-p/2))*4 := by ring
      _ = q^p*4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem exchange21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    q^p ≤ p^q := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (exchange_step21 hp hq).trans (Nat.mul_le_mul_right _ ih)


theorem power_growth21 (h:ℕ) : (h+3)^4≤256*2^h := by
  by_cases hs:h≤3
  · rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  have hs':4≤h:=by omega
  clear hs
  induction h,hs' using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hh' : (h+1+3)^4 ≤ 2*(h+3)^4 := by
      obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hh
      rw [ha]
      nlinarith [Nat.zero_le (a^2),Nat.zero_le (a^3),Nat.zero_le (a^4)]
    rw [pow_succ 2]
    exact hh'.trans (by linarith only [ih])

theorem high_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣j)
    (hj:0<j) (hc:l≤p-1) : 2*q^l ≤ p^j := by
  have hq:=Nat.le_of_dvd hj hd
  have h0 : 2*q^l≤q^(l+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega)
  exact h0.trans ((Nat.pow_le_pow_right (by omega) (by omega:l+1≤p)).trans
    ((exchange21 (by omega) hpq.le).trans (Nat.pow_le_pow_right (by omega) hq)))

theorem low_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣l)
    (hc:j≤q-1) : 2*p^j ≤ q^l := by
  have hq:=Nat.le_of_dvd (show 0<l by omega) hd
  have h0 : 2*p^j≤p^(j+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ hp
  exact h0.trans ((Nat.pow_le_pow_left hpq.le _).trans (Nat.pow_le_pow_right (by omega) (by omega)))



/-! ### Pair -/
set_option maxHeartbeats 3200000


structure Pair21 (p q x e b:ℕ) extends Hit20 p q x e b where
  hp:p.Prime
  hq:q.Prime
  lt:p<q
  pos:0<x
  cop:(p*q).Coprime x

theorem Pair21.q3 {p q x e b:ℕ} (v:Pair21 p q x e b) : 3≤q := by
  have:=v.hp.two_le;have:=v.lt;omega

theorem Pair21.pq {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime q :=
  (Nat.coprime_primes v.hp v.hq).mpr v.lt.ne

theorem Pair21.px {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_right _ _)

theorem Pair21.qx {p q x e b:ℕ} (v:Pair21 p q x e b) : q.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_left _ _)

theorem Pair21.big {p q x e b:ℕ} (v:Pair21 p q x e b) : 1<x := by
  by_contra! hx
  have h1:x=1:=by have:=v.pos;omega
  subst x
  have ha:=v.eq
  rw [Nat.mul_one] at ha
  have hqo:=odds17 v.hq v.q3
  by_cases h:p=2
  · subst p;exact exclude_one_odd_prime e v.hq hqo v.hb ha
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.he.ne'
    obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.hb.ne'
    exact (odd_two_prime_strict v.hp v.hq (v.hp.odd_of_ne_two h) hqo v.lt a c).ne' ha

theorem ratio21 {x:ℕ} (hx:1<x) : 3*S x≤2*F x := by
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hx.ne'
  obtain ⟨e,y,v⟩:=split17 (by omega:x>0) hp
  have he:=v.powpos hd
  have hi : 3*S (p^e)≤2*F (p^e):=by
    by_cases h:e=1
    · subst e;rw [pponeS17 hp,pponeF17 hp];have:=hp.two_le;omega
    have hs:=s5_pos (Nat.pow_pos hp.pos (n:=e))
    have hu:=(mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by omega) hs.le).trans_lt
      (fp5_exponent20 hp e)
    linarith
  rw [v.s,v.f,←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hi (s5_pos v.pos).le).trans
    (mul_le_mul_of_nonneg_left (fs5 v.pos) (mul_nonneg (by norm_num) (f5_pos (Nat.pow_pos hp.pos)).le))

theorem F_exact21 {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((p:ℤ)-1)^2*F (p^e)=(p:ℤ)^(e+1)*(((p:ℤ)-1)*((e:ℤ)+1)-1)+1 := by
  have h:=coefficient20 hp 1 0 e
  rw [W20] at h;linarith only [h]

def T21 (p e:ℕ):ℤ:=((p:ℤ)-1)*((e:ℤ)+1)
def R21 (p q:ℕ):ℤ:=((p:ℤ)-1)*((q:ℤ)-1)
def K21 (p q x:ℕ):ℤ:=(p:ℤ)*q*F x
def N21 (p q x:ℕ):ℤ:=(p:ℤ)*q*R21 p q*S x
def Z21 (p q x e b:ℕ):ℤ:=
  K21 p q x*(T21 p e-1)*(T21 q b-1)+N21 p q x-
    2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)

theorem T21.low {p:ℕ} (hp:p.Prime) {e:ℕ} (he:0<e) : 2*((p:ℤ)-1)≤T21 p e := by
  rw [T21,mul_comm]
  exact mul_le_mul_of_nonneg_left (by omega) (by have:=hp.two_le;omega)



/-! ### Identity -/
set_option maxHeartbeats 3200000


theorem Pair21.cancel {p q x e b:ℕ} (v:Pair21 p q x e b) :
    (p:ℤ)^(e+1)*q^(b+1)*Z21 p q x e b+
    (K21 p q x*(T21 q b-1)-N21 p q x)*q^(b+1)+
    (K21 p q x*(T21 p e-1)-N21 p q x)*p^(e+1)+K21 p q x+N21 p q x=0 := by
  have hn:0<p^e*(q^b*x):=Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.mul_pos (Nat.pow_pos v.hq.pos) v.pos)
  have hh:=equation19 hn v.eq
  have h1:=(v.pq.pow_right b).mul_right v.px |>.pow_left e
  have h2:=v.qx.pow_left b
  rw [F_mul h1,S_mul h1,P_mul h1,F_mul h2,S_mul h2,P_mul h2,P_pp v.hp,P_pp v.hq] at hh
  have hs :
      K21 p q x*(((p:ℤ)-1)^2*F (p^e))*(((q:ℤ)-1)^2*F (q^b))+
      N21 p q x*(((p:ℤ)-1)*S (p^e))*(((q:ℤ)-1)*S (q^b))=
      2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)*p^(e+1)*q^(b+1) := by
    rw [pow_succ (p:ℤ) e,pow_succ (q:ℤ) b,N21,K21,R21]
    linarith only [congrArg (fun z:ℤ=>p*q*((p:ℤ)-1)^2*((q:ℤ)-1)^2*z) hh]
  rw [F_exact21 v.hp,F_exact21 v.hq,S_geom v.hp,S_geom v.hq,←T21,←T21] at hs
  unfold Z21
  linarith only [hs]

theorem Pair21.posK {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<K21 p q x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos) (Int.natCast_pos.mpr v.hq.pos)) (f5_pos v.pos)

theorem Pair21.posR {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<R21 p q :=
  mul_pos (sub_pos.mpr (by exact_mod_cast v.hp.one_lt))
    (sub_pos.mpr (by exact_mod_cast v.hq.one_lt))

theorem Pair21.posN {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<N21 p q x :=
  mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos)
    (Int.natCast_pos.mpr v.hq.pos)) v.posR) (s5_pos v.pos)

theorem Pair21.capN {p q x e b:ℕ} (v:Pair21 p q x e b) :
    3*N21 p q x ≤ 2*K21 p q x*R21 p q := by
  unfold K21 N21
  have hr:=v.posR
  linarith only [mul_le_mul_of_nonneg_left (ratio21 v.big) (show 0≤(p:ℤ)*q*R21 p q by positivity)]

theorem Pair21.exactQ {p q x e b:ℕ} (v:Pair21 p q x e b) (h:Z21 p q x e b=0) :
    q∣x.divisors.card ∨ q∣e+1 ∨ q∣b+1 := by
  unfold Z21 K21 N21 at h
  have hs : (q:ℤ)∣2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1):=by
    rw [←sub_eq_zero.mp h]
    have hd : (q:ℤ)∣(p:ℤ)*q:=dvd_mul_left _ _
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht : q∣2*((p-1)*(q-1))^2*(x*x.divisors.card)*(e+1)*(b+1):=by
    apply Int.natCast_dvd_natCast.mp
    push_cast [Nat.cast_sub v.hp.one_le,Nat.cast_sub v.hq.one_le]
    exact hs
  have hq2 : ¬q∣2:=by intro hq;have:=Nat.le_of_dvd (by decide:0<2) hq;have:=v.q3;omega
  have hqp : ¬q∣p-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hp.one_lt) hq;have:=v.lt;omega
  have hqq : ¬q∣q-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hq.one_lt) hq;have:=v.q3;omega
  have hqR : ¬q∣((p-1)*(q-1))^2:=fun hh=>hqq ((v.hq.dvd_mul.mp (v.hq.dvd_of_dvd_pow hh)).resolve_left hqp)
  have hqx:=v.hq.coprime_iff_not_dvd.mp v.qx
  rcases v.hq.dvd_mul.mp ht with ht|ht
  · rcases v.hq.dvd_mul.mp ht with ht|ht
    · rcases v.hq.dvd_mul.mp ht with ht|ht
      · exact (hqR ((v.hq.dvd_mul.mp ht).resolve_left hq2)).elim
      · exact Or.inl ((v.hq.dvd_mul.mp ht).resolve_left hqx)
    · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)



/-! ### Solo -/
set_option maxHeartbeats 3200000


theorem nonzero_single21 {p y e:ℕ} (hp:p.Prime) (hy:1<y) (hc:p.Coprime y) (he:0<e)
    (ha:a (p^e*y)=(σ 1 (p^e*y):ℤ)) :
    (p:ℤ)^e≤|axisC20 p y| := by
  have hy0:0<y:=by omega
  have hne : axisC20 p y ≠ 0 := by
    intro hz
    have h : D (p^e*y)=0 := sub_eq_zero.mpr ha
    rw [prime_ray20 hp hy0 hc,hz,mul_zero,sub_zero] at h
    have hd := (mul_eq_zero.mp h).resolve_left (P_pp_pos hp e).ne'
    apply hy.ne'
    apply (two_solutions_only_dyadic20 (i:=0) (j:=1) hp hy0 hc (by decide) _ _).2
    all_goals apply sub_eq_zero.mp;change D _=0;rw [prime_ray20 hp hy0 hc,hz,hd];ring
  apply Int.le_of_dvd (abs_pos.mpr hne)
  have hh : (p:ℤ)^e∣axisC20 p y:=obstruction20 (show Split17 (p^e*y) p e y from ⟨hp,hy0,hc,rfl⟩) he ha
  rcases le_total 0 (axisC20 p y) with hn|hn
  · rwa [abs_of_nonneg hn]
  · rwa [abs_of_nonpos hn,dvd_neg]

theorem double_F21 {q:ℕ} (hq:q.Prime) (b:ℕ) : F (q^b)≤2*(q:ℤ)^b*((b:ℤ)+1) := by
  have h1:=H_coeff hq b
  rw [H] at h1
  have h2:=s5_pos (Nat.pow_pos hq.pos (n:=b))
  have h3:=P_pp_pos hq b
  have h4:=(show (2:ℤ)≤q by exact_mod_cast hq.two_le)
  have h5 : F (q^b)≤2*P (q^b):=by
    apply le_of_mul_le_mul_left _ (show 0<(q:ℤ)-1 by omega)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h4 h3.le]
  rw [P_pp hq,←mul_assoc] at h5;exact h5

theorem axis_limit21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hx:0<x) (hc:p.Coprime q) (hp':p.Coprime x) (hq':q.Coprime x) (h:Hit20 p q x e b) :
    (p:ℤ)^e ≤ 2*((p:ℤ)*q)*((e:ℤ)+b+2)*F x*q^b := by
  have hy:1<q^b*x:=(Nat.one_lt_pow h.hb.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right _ hx)
  have h1:=nonzero_single21 hp hy ((hc.pow_right b).mul_right hp') h.he h.eq
  have hs:=s5_pos (show 0<q^b*x by omega)
  have hf:=fs5 (show 0<q^b*x by omega)
  have h2 : |axisC20 p (q^b*x)|≤(p:ℤ)*F (q^b*x):=by
    rw [axisC20,abs_le]
    have h3 : 1≤(p:ℤ):=by exact_mod_cast hp.one_le
    constructor
    · linarith only [hs,hf,mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg p)]
    · linarith only [hs,hf,mul_le_mul_of_nonneg_right h3 (hs.le.trans hf),mul_le_mul_of_nonneg_right h3 hs.le]
  have h3:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (double_F21 hq b)
    (f5_pos hx).le) (Int.natCast_nonneg p)
  rw [←F_mul (hq'.pow_left _)] at h3
  have hu : (b:ℤ)+1≤q*((e:ℤ)+b+2):=by
    have hq1 : (1:ℤ)≤q:=by exact_mod_cast hq.one_le
    exact (show (b:ℤ)+1≤(e:ℤ)+b+2 by omega).trans (le_mul_of_one_le_left (by positivity) hq1)
  have hv:=mul_le_mul_of_nonneg_left hu
    (show 0≤2*(p:ℤ)*F x*q^b by have:=f5_pos hx;positivity)
  exact (h1.trans h2).trans (h3.trans (by linarith only [hv]))



/-! ### Nonzero -/
set_option maxHeartbeats 3200000


theorem slope_pos21 {K N T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (ht:0≤K*(T-1)-N) (hu:0≤K*(U-1)-N) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  linarith only [mul_nonneg ht hX.le,mul_nonneg hu hY.le,hK,hN]

theorem high_pos21 {K N R T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (hr:3*N≤2*K*R) (ht:R+1≤T) (hu:1≤U) (hs:U≤R→2*Y≤X) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  have h1: N≤2*(K*(T-1)-N):=by
    linarith only [hr,mul_le_mul_of_nonneg_left ht hK.le]
  by_cases h2:U≤R
  · have h3:=mul_le_mul_of_nonneg_left (hs h2) hN.le
    have h4:=mul_le_mul_of_nonneg_right h1 hX.le
    have h5:=mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hu)) hY.le
    linarith only [hK,hN,h3,h4,h5]
  have h3:R+1≤U:=by omega
  exact slope_pos21 hK hN hX hY (by omega) (by
    linarith only [hr,hN,mul_le_mul_of_nonneg_left h3 hK.le])

theorem Pair21.notzero {p q x e b:ℕ} (v:Pair21 p q x e b) : Z21 p q x e b≠0 := by
  intro hz
  have hp:=v.hp.two_le
  have hq:=v.q3
  have hl:=v.lt
  have he:=v.he
  have hb:=v.hb
  have hX : 0<(p:ℤ)^(e+1):=by positivity
  have hY : 0<(q:ℤ)^(b+1):=by positivity
  have ht:=T21.low v.hp he
  have hu:=T21.low v.hq hb
  have hh:=v.cancel
  rw [hz,mul_zero,zero_add] at hh
  apply (ne_of_gt _ : _≠(0:ℤ)) hh
  rcases v.exactQ hz with hd|hd|hd
  · have h1:=tau_prime_forces_ratio20 v.hq v.pos hd
    have h2 : N21 p q x < K21 p q x*((p:ℤ)-1) := by
      unfold N21 K21 R21
      linarith only [mul_lt_mul_of_pos_left h1 (show 0<(p:ℤ)*q*((p:ℤ)-1)
        by exact mul_pos (by positivity) (by omega))]
    exact slope_pos21 v.posK v.posN hX hY
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
  · apply high_pos21 v.posK v.posN hX hY v.capN _ (by omega)
    · intro hr
      have hr' : b+1≤p-1:=by
        rw [T21,R21,mul_comm ((p:ℤ)-1)] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(q:ℤ)-1 by omega)
        omega
      exact_mod_cast high_shift21 hp hl (by omega) hd (by omega) hr'
    · have h1 : (q:ℤ)≤e+1:=by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos e) hd
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(p:ℤ)-1 by omega),
        (show 2≤(p:ℤ) by omega)]
  · rw [add_comm ((K21 p q x*(T21 q b-1)-N21 p q x)*(q:ℤ)^(b+1))]
    apply high_pos21 v.posK v.posN hY hX v.capN _ (by omega)
    · intro hr
      have hr' : e+1≤q-1:=by
        rw [T21,R21] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(p:ℤ)-1 by omega)
        omega
      exact_mod_cast low_shift21 hp hl (by omega) hd hr'
    · have h1 : (p:ℤ)≤b+1:=by exact_mod_cast hl.le.trans (Nat.le_of_dvd (Nat.succ_pos b) hd)
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(q:ℤ)-1 by omega),
        (show 2≤(q:ℤ) by omega)]



/-! ### Gap -/
set_option maxHeartbeats 3200000


theorem algebraic_gap21 {X Y K N T U R z:ℤ}
    (hx:0<X) (hy:0<Y) (hk:0<K) (hn:0<N) (ht:1≤T) (hu:1≤U)
    (hc:3*N≤2*K*R) (hz:z≠0)
    (h:X*Y*z+(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N=0) :
    min X Y≤K*(T+U+2*R+1) := by
  let W:=max X Y
  have h1:X≤W:=le_max_left _ _
  have h2:Y≤W:=le_max_right _ _
  have hw:0<W:=hx.trans_le h1
  have h3 : min X Y*W=X*Y:=by
    rcases le_total X Y with hh|hh
    · simp [W,min_eq_left hh,max_eq_right hh]
    · simp [W,min_eq_right hh,max_eq_left hh,mul_comm]
  have ha:=mul_le_mul_of_nonneg_left h1 hn.le
  have hb:=mul_le_mul_of_nonneg_left h2 hn.le
  have hn' : N≤K*R:=by linarith only [hn,hc]
  have hg:=mul_le_mul_of_nonneg_right hn' hw.le
  apply le_of_mul_le_mul_right _ hw
  rw [h3]
  have hxy:=mul_pos hx hy
  by_cases hl:0<z
  · have hs:=mul_le_mul_of_nonneg_left (show 1≤z by omega) hxy.le
    have h4:=mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr ht)) hx.le
    have h5:=mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hu)) hy.le
    have h6:=mul_nonneg (mul_nonneg hk.le (show 0≤T+U+1 by omega)) hw.le
    linarith only [h,hs,h4,h5,h6,ha,hb,hg,hk,hn]
  · have hs:=mul_le_mul_of_nonneg_left (show z≤-1 by omega) hxy.le
    have h4:=mul_le_mul_of_nonneg_left h1 (mul_nonneg hk.le (show 0≤T by omega))
    have h5:=mul_le_mul_of_nonneg_left h2 (mul_nonneg hk.le (show 0≤U by omega))
    have h6:=mul_le_mul_of_nonneg_left (show 1≤W by omega) (show 0≤K+N by omega)
    linarith only [h,hs,h4,h5,h6,hg,mul_pos hn hw,mul_pos hn hx,mul_pos hn hy,mul_pos hk hx,mul_pos hk hy]

theorem Pair21.lowerBlock {p q x e b:ℕ} (v:Pair21 p q x e b) :
    min ((p:ℤ)^e) ((q:ℤ)^b) ≤ ((p:ℤ)*q)^2*F x*((e:ℤ)+b+6) := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:0<(p:ℤ)^(e+1):=by positivity
  have hy:0<(q:ℤ)^(b+1):=by positivity
  have ht:=T21.low v.hp v.he
  have hu:=T21.low v.hq v.hb
  have h:=algebraic_gap21 hx hy v.posK v.posN (show 1≤T21 p e by omega) (show 1≤T21 q b by omega)
    v.capN v.notzero v.cancel
  have h0 : min ((p:ℤ)^e) ((q:ℤ)^b) ≤ min ((p:ℤ)^(e+1)) ((q:ℤ)^(b+1)):=
    min_le_min (pow_le_pow_right₀ (by omega) (by omega)) (pow_le_pow_right₀ (by omega) (by omega))
  have hpq : (p:ℤ)≤p*(q:ℤ):=le_mul_of_one_le_right (by omega) (by omega)
  have hqp : (q:ℤ)≤p*(q:ℤ):=le_mul_of_one_le_left (by omega) (by omega)
  have hR : R21 p q ≤ (p:ℤ)*q:=by unfold R21;linarith only [hp,hq]
  have ht' : T21 p e≤(p:ℤ)*q*((e:ℤ)+1):=mul_le_mul_of_nonneg_right (show (p:ℤ)-1≤p*(q:ℤ) by omega) (by positivity)
  have hu' : T21 q b≤(p:ℤ)*q*((b:ℤ)+1):=mul_le_mul_of_nonneg_right (show (q:ℤ)-1≤p*(q:ℤ) by omega) (by positivity)
  have h4 : T21 p e+T21 q b+2*R21 p q+1 ≤ (p:ℤ)*q*((e:ℤ)+b+6):=by
    linarith only [ht',hu',hR,hpq,hp]
  have h5:=mul_le_mul_of_nonneg_left h4 v.posK.le
  exact ((h0.trans h).trans h5).trans_eq (by unfold K21;ring)



/-! ### Height -/
set_option maxHeartbeats 3200000


theorem Pair21.upperBlock {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 2*((p:ℤ)*q)^3*F x^2*((e:ℤ)+b+6)^2 := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:=f5_pos v.pos
  have hp' :=axis_limit21 v.hp v.hq v.pos v.pq v.px v.qx v.toHit20
  have hq' :=axis_limit21 v.hq v.hp v.pos v.pq.symm v.qx v.px v.toHit20.flip
  have hu : max ((p:ℤ)^e) ((q:ℤ)^b) ≤
      (2*((p:ℤ)*q)*((e:ℤ)+b+2)*F x)*min ((p:ℤ)^e) ((q:ℤ)^b) := by
    rcases le_total ((p:ℤ)^e) ((q:ℤ)^b) with h|h
    · rw [max_eq_right h,min_eq_left h]
      linarith only [hq']
    · rw [max_eq_left h,min_eq_right h]
      exact hp'
  have hu':=hu.trans (mul_le_mul_of_nonneg_left v.lowerBlock (by positivity))
  exact hu'.trans (by linarith only [show 0<((p:ℤ)*q)^3*F x^2*((e:ℤ)+b+6) by positivity])

theorem Pair21.height {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 16384*((p:ℤ)*q)^6 * F x^4 := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:=f5_pos v.pos
  let H:=max ((p:ℤ)^e) ((q:ℤ)^b)
  let r:=max e b
  have h0 : 0<H:=(show 0<(p:ℤ)^e by positivity).trans_le (le_max_left _ _)
  have h1 : (2:ℤ)^r≤H:=by
    unfold H r
    rcases le_total e b with h|h
    · rw [max_eq_right h]
      exact (pow_le_pow_left₀ (by norm_num) hq _).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (pow_le_pow_left₀ (by norm_num) hp _).trans (le_max_left _ _)
  have h2 : ((r:ℤ)+3)^4≤256*(2:ℤ)^r:=by exact_mod_cast power_growth21 r
  have h3 : ((e:ℤ)+b+6)^4≤4096*H:=by
    have ha:=pow_le_pow_left₀ (show 0≤(e:ℤ)+b+6 by positivity)
      (show (e:ℤ)+b+6≤2*((r:ℤ)+3) by unfold r;omega) 4
    linarith only [ha,h2,h1]
  have h4:=pow_le_pow_left₀ h0.le v.upperBlock 2
  have h5:=mul_le_mul_of_nonneg_left h3 (show 0≤((p:ℤ)*q)^6*F x^4 by positivity)
  apply le_of_mul_le_mul_right _ h0
  change H*H≤16384*((p:ℤ)*q)^6*F x^4*H
  linarith only [h4,h5]

/-- No assumptions on coprimality to F(x), primes minus one, or supports.
The cofactor x may itself contain arbitrarily many primes. -/
theorem two_prime_height21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) (he:0<e) (hb:0<b)
    (ha:a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 16384*((p:ℤ)*q)^6 * F x^4 :=
  (show Pair21 p q x e b from ⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩).height



/-! ### Local -/
set_option maxHeartbeats 3200000


theorem local_step21 {p e:ℕ} (hp:p.Prime) (he:1≤e) :
    2*F (p^(e+1))≤(2+3*(p:ℤ))*F (p^e) := by
  have hh:=P_le_F (Nat.pow_pos hp.pos (n:=e))
  rw [P_pp hp] at hh
  rw [F_step hp,P_pp hp,pow_succ]
  push_cast
  have hp0:0<(p:ℤ):=Int.natCast_pos.mpr hp.pos
  linarith only [mul_le_mul_of_nonneg_left hh hp0.le,mul_le_mul_of_nonneg_left
    (show (1:ℤ)≤e by exact_mod_cast he) (show 0≤(p:ℤ)^e*p by positivity)]

theorem local_five21 {p e:ℕ} (hp:p.Prime) (h5:5≤p) :
    F (p^e)^2 ≤ (p:ℤ)^(3*e) := by
  have h5' : (5:ℤ)≤p:=by exact_mod_cast h5
  have h0:0≤(p:ℤ)-5:=by omega
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    by_cases h1:e=0
    · subst e
      rw [pponeF17 hp]
      norm_num
      linarith only [h0,sq_nonneg ((p:ℤ)-5),show 0≤((p:ℤ)-5)^3 by positivity]
    have h2 : (2+3*(p:ℤ))^2≤4*(p:ℤ)^3:=by
      linarith only [h0,sq_nonneg ((p:ℤ)-5),show 0≤((p:ℤ)-5)^3 by positivity]
    have hs:=pow_le_pow_left₀
      (show 0≤2*F (p^(e+1)) by have:=f5_pos (Nat.pow_pos hp.pos (n:=e+1));positivity)
      (local_step21 hp (by omega:1≤e)) 2
    have ht:=mul_le_mul_of_nonneg_right h2 (sq_nonneg (F (p^e)))
    have hu:=mul_le_mul_of_nonneg_left ih (show 0≤4*(p:ℤ)^3 by positivity)
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [hs,ht,hu]

theorem local_three21 (e:ℕ) : 27*F (3^e)^2 ≤ 49*(3:ℤ)^(3*e) := by
  induction e with
  | zero => norm_num [F,P]
  | succ e ih =>
    by_cases h1:e≤1
    · rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · rw [ep3_1.2];norm_num
      · rw [ep3_2.2];norm_num
    have hh:=P_le_F (Nat.pow_pos ep3.pos (n:=e))
    rw [P_pp ep3] at hh
    have hl : F (3^(e+1))≤5*F (3^e):=by
      rw [F_step ep3,P_pp ep3,pow_succ]
      push_cast at hh ⊢
      linarith only [hh,mul_le_mul_of_nonneg_left (show (2:ℤ)≤e by omega)
        (show 0≤(3:ℤ)^e by positivity)]
    have hv:=pow_le_pow_left₀ (f5_pos (Nat.pow_pos ep3.pos)).le hl 2
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [ih,hv,sq_nonneg (F (3^e))]

theorem local_two21 (e:ℕ) : 512*F (2^e)^2 ≤ 2401*(2:ℤ)^(3*e) := by
  induction e with
  | zero => norm_num [F,P]
  | succ e ih =>
    by_cases h1:e≤2
    · rw [F_two]
      rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl <;> norm_num
    have hl : 3*F (2^(e+1)) ≤ 8*F (2^e):=by
      rw [F_two,F_two,pow_succ 2 (e+1)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (show (3:ℤ)≤e by omega)
        (show 0≤(2:ℤ)^(e+1) by positivity)]
    have hv:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (f5_pos (Nat.pow_pos Nat.prime_two.pos)).le) hl 2
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [ih,hv,sq_nonneg (F (2^e))]



/-! ### Sharp -/
set_option maxHeartbeats 3200000


theorem local_rest21 {x:ℕ} (hx:0<x) (h2:¬2∣x) (h3:¬3∣x) : F x^2≤(x:ℤ)^3 := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [F,P]
  | prime_pow p e hp he =>
    have h0:=hp.two_le
    have h1:p≠2:=by rintro rfl;exact h2 (dvd_pow_self _ he.ne')
    have h4:p≠3:=by rintro rfl;exact h3 (dvd_pow_self _ he.ne')
    have h5:p≠4:=by rintro rfl;exact (show ¬Nat.Prime 4 by decide) hp
    rw [Nat.cast_pow,←pow_mul,Nat.mul_comm e]
    exact local_five21 hp (by omega)
  | coprime x y hx hy hc ix iy =>
    rw [F_mul hc,Nat.cast_mul,mul_pow,mul_pow]
    have hv:=ix (by omega) (fun h=>h2 (dvd_mul_of_dvd_left h _))
      (fun h=>h3 (dvd_mul_of_dvd_left h _))
    have hw:=iy (by omega) (fun h=>h2 (dvd_mul_of_dvd_right h _))
      (fun h=>h3 (dvd_mul_of_dvd_right h _))
    exact mul_le_mul hv hw (sq_nonneg _) (by positivity)

/-- Sharp global constant, with equality attained by x = 24. -/
theorem sharp21 {x:ℕ} (hx:0<x) : 13824*F x^2 ≤ 117649*(x:ℤ)^3 := by
  obtain ⟨e,y,v⟩:=split17 hx Nat.prime_two
  obtain ⟨b,z,w⟩:=split17 v.pos ep3
  have hr:=local_rest21 w.pos (fun h=>v.clear (h.trans w.right.dvd)) w.clear
  have h1:=mul_le_mul (local_two21 e) (local_three21 b) (by positivity) (by positivity)
  have h2:=mul_le_mul h1 hr (sq_nonneg _) (by positivity)
  rw [v.f,w.f,v.eq,w.eq]
  push_cast
  rw [Nat.mul_comm 3 e,Nat.mul_comm 3 b,pow_mul (2:ℤ),pow_mul (3:ℤ)] at h2
  linarith only [h2]

theorem sharp_attained21 : 13824*F 24^2 = 117649*(24:ℤ)^3 := by
  rw [show (24:ℕ)=2^3*3^1 by decide,F_mul (by decide:Nat.Coprime (2^3) (3^1)),F_two,ep3_1.2]
  norm_num

theorem global21 {x:ℕ} (hx:0<x) : F x^2≤9*(x:ℤ)^3 := by
  linarith only [sharp21 hx,show 0≤(x:ℤ)^3 by positivity]



/-! ### Rectangle -/
set_option maxHeartbeats 3200000


theorem Pair21.sixth {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max (p^e) (q^b) ≤ (11*p*q*x)^6 := by
  have hi:=pow_le_pow_left₀ (sq_nonneg (F x)) (global21 v.pos) 2
  have hj:=mul_le_mul_of_nonneg_left hi (show 0≤((p:ℤ)*q)^6 by positivity)
  have hv : max ((p:ℤ)^e) ((q:ℤ)^b)≤(11*(p:ℤ)*q*x)^6:=by
    linarith only [v.height,hj,show 0≤((p:ℤ)*q)^6*(x:ℤ)^6 by positivity]
  exact_mod_cast hv

theorem Pair21.indices {p q x e b:ℕ} (v:Pair21 p q x e b) :
    e≤Nat.log p ((11*p*q*x)^6) ∧ b≤Nat.log q ((11*p*q*x)^6) := by
  exact ⟨Nat.le_log_of_pow_le v.hp.one_lt ((le_max_left _ _).trans v.sixth),
    Nat.le_log_of_pow_le v.hq.one_lt ((le_max_right _ _).trans v.sixth)⟩

/-- Uniform in the base cofactor and both primes; no bound on how many
distinct prime factors are in the cofactor. -/
theorem sixth_power21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) (he:0<e) (hb:0<b)
    (ha:a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)) :
    max (p^e) (q^b) ≤ (11*p*q*x)^6 :=
  (show Pair21 p q x e b from ⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩).sixth

/-- Exact reduction to an explicit finite rectangle, not a claim that
the rectangle is empty. -/
theorem rectangle21 {p q x:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) :
    (∀ e b:ℕ, 0<e → 0<b →
      (a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ) ↔ ∃ t:ℕ, p^e*(q^b*x)=2^t)) ↔
    (∀ e b:ℕ, 0<e → 0<b →
      e≤Nat.log p ((11*p*q*x)^6) → b≤Nat.log q ((11*p*q*x)^6) →
      (a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ) ↔ ∃ t:ℕ, p^e*(q^b*x)=2^t)) := by
  constructor
  · intro h e b he hb _ _
    exact h e b he hb
  · intro h e b he hb
    refine ⟨fun ha=>?_,sufficiency⟩
    have v:Pair21 p q x e b:=⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩
    exact (h e b he hb v.indices.1 v.indices.2).mp ha




/-! ## Simultaneous nonresonance, sub-support height and the radical
Self-contained file. Does not settle all cases of the unrestricted conjecture.
Key statements: Block22.universal, min_block22, ladder22,
block_height22, radical_height22, top_exponent22, finite_strip22.
-/

/-! ### Rise -/
section
set_option maxHeartbeats 3200000


def slope22 (s : Finset ℕ) (w : ℕ → ℤ) := ∑ i ∈ s, ∏ t ∈ s.erase i, w t

theorem slope_insert22 {s : Finset ℕ} {i:ℕ} (hi:i∉s) (w:ℕ→ℤ) :
    slope22 (insert i s) w = ∏ t ∈ s,w t + w i * slope22 s w := by
  unfold slope22
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl (fun t ht=>?_)
  have he:i≠t:=by intro h;subst t;exact hi ht
  rw [erase_insert_of_ne he,prod_insert (by simpa [he] using hi)]

theorem tangent22 {s:Finset ℕ} {w:ℕ→ℤ} (hw:∀ t∈s,0≤w t) :
    ∏ t∈s,w t + slope22 s w ≤ ∏ t∈s,(w t + 1) ∧
    ∏ t∈s,(w t + 1) ≤ ∏ t∈s,w t + slope22 s (fun t=>w t+1) := by
  induction s using Finset.induction_on with
  | empty => simp [slope22]
  | @insert i s hi ih =>
    have ha:=hw i (mem_insert_self _ _)
    have hb:∀ t∈s,0≤w t:=fun t ht=>hw t (mem_insert_of_mem ht)
    obtain ⟨hl,hu⟩:=ih hb
    have hp:∏ t∈s,w t ≤ ∏ t∈s,(w t+1):=prod_le_prod hb (fun t _=>by omega)
    have hz:0≤slope22 s (fun t=>w t+1):=by
      exact sum_nonneg (fun _ _=>prod_nonneg fun t ht=>by have:=hb t (mem_of_mem_erase ht);omega)
    rw [prod_insert hi,prod_insert hi,slope_insert22 hi,slope_insert22 hi]
    constructor
    · linarith only [hp,mul_le_mul_of_nonneg_left hl ha]
    · linarith only [hz,mul_le_mul_of_nonneg_left hu ha]

theorem scale_slope22 {s:Finset ℕ} {w:ℕ→ℤ} {M:ℤ} (hw:∀ t∈s,0≤w t)
    (hm:∀ t∈s,M≤w t) :
    M*slope22 s w≤(s.card:ℤ)*∏ t∈s,w t := by
  unfold slope22
  rw [mul_sum]
  calc
    _ ≤ ∑ _∈s, ∏ t∈s,w t :=by
      refine sum_le_sum fun i hi=>?_
      conv_rhs => rw [←mul_prod_erase s w hi]
      exact mul_le_mul_of_nonneg_right (hm i hi)
        (prod_nonneg (fun t ht=>hw t (mem_of_mem_erase ht)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]


end

/-! ### Block -/
section
set_option maxHeartbeats 3200000


def rad22 (s:Finset ℕ) := ∏ p∈s,p
def size22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,p^e p
def tau22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,(e p+1)
def tot22 (s:Finset ℕ) := ∏ p∈s,(p-1)
def b22 (p:ℕ) : ℤ := (p:ℤ)-1
def u22 (e:ℕ→ℕ) (p:ℕ) := b22 p*((e p:ℤ)+1)-1
def y22 (e:ℕ→ℕ) (p:ℕ) := (p:ℤ)^(e p+1)
def w22 (e:ℕ→ℕ) (p:ℕ) := u22 e p*y22 e p
def k22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*F x
def c22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*S x*∏ p∈s,b22 p
def d22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := 2*P x*(tot22 s:ℤ)^2*tau22 s e
def z22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) :=
  k22 s x*∏ p∈s,u22 e p + c22 s x - d22 s e x

structure Block22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  hp:∀ p∈s, Nat.Prime p
  he:∀ p∈s, 0<e p
  hx:0<x
  cop:∀ p∈s, Nat.Coprime p x

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.pr (v:Block22 s e x) : 0<rad22 s :=
  prod_pos fun i hi=>(v.hp i hi).pos

theorem Block22.pn (v:Block22 s e x) : 0<size22 s e :=
  prod_pos fun i hi=>Nat.pow_pos (v.hp i hi).pos

theorem Block22.pb (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<b22 i := by
  unfold b22
  have:=(v.hp i hi).two_le;omega

theorem Block22.pu (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    b22 i * (e i:ℤ)≤u22 e i := by
  unfold u22
  linarith only [v.pb i hi]

theorem Block22.bu (v:Block22 s e x) (i:ℕ) (hi:i∈s) : b22 i≤u22 e i :=
  (le_mul_of_one_le_right (v.pb i hi).le (by have:=v.he i hi;omega)).trans (v.pu i hi)

theorem Block22.py (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<y22 e i :=
  pow_pos (Int.natCast_pos.mpr (v.hp i hi).pos) _

theorem Block22.pw (v:Block22 s e x) (i:ℕ) (hi:i∈s) : y22 e i≤w22 e i :=
  le_mul_of_one_le_left (v.py i hi).le (by have:=v.pb i hi;have:=v.bu i hi;omega)

theorem Block22.pk (v:Block22 s e x) : 0<k22 s x :=
  mul_pos (Int.natCast_pos.mpr v.pr) (f5_pos v.hx)

theorem Block22.pc (v:Block22 s e x) : 0<c22 s x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.pr) (s5_pos v.hx)) (prod_pos v.pb)

theorem Block22.rest (v:Block22 s e x) (_hp:p∈s) : Block22 (s.erase p) e x :=
  ⟨fun i hi=>v.hp i (mem_of_mem_erase hi),fun i hi=>v.he i (mem_of_mem_erase hi),
    v.hx,fun i hi=>v.cop i (mem_of_mem_erase hi)⟩

theorem Block22.split (v:Block22 s e x) (hp:p∈s) : Block22 (s.erase p) e (p^e p*x) := by
  refine ⟨(v.rest hp).hp,(v.rest hp).he,Nat.mul_pos (Nat.pow_pos (v.hp p hp).pos) v.hx,?_⟩
  intro i hi
  exact (((Nat.coprime_primes ((v.rest hp).hp i hi) (v.hp p hp)).mpr
    (mem_erase.mp hi).1).pow_right _).mul_right ((v.rest hp).cop i hi)

theorem cut22 (hp:p∈s) (e:ℕ→ℕ) (x:ℕ) : size22 s e*x=size22 (s.erase p) e*(p^e p*x) := by
  rw [←mul_assoc]; unfold size22; rw [prod_erase_mul _ _ hp]

theorem Block22.tot (v:Block22 s e x) : (tot22 s:ℤ) = ∏ i∈s,b22 i := by
  rw [tot22,Nat.cast_prod]
  exact prod_congr rfl fun i hi=>Nat.cast_sub (v.hp i hi).one_le |>.trans (by simp [b22])


end

/-! ### Identity -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.mult (v:Block22 s e x) (f:ℕ→ℤ)
    (hm:∀ {m n:ℕ}, m.Coprime n → f (m*n)=f m*f n) :
    f (size22 s e*x)= f x * ∏ i∈s,f (i^e i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [size22]
  | @insert i s hi ih =>
    have h:=mem_insert_self i s
    have hv:=v.split h
    have he:=cut22 h e x
    rw [erase_insert hi] at hv he
    rw [he,ih hv,hm ((v.cop i h).pow_left _),prod_insert hi]
    ring

theorem Block22.tau (v:Block22 s e x) :
    (size22 s e*x).divisors.card=x.divisors.card*tau22 s e := by
  have hm:=v.mult P P_mul
  have hu:∏ i∈s,P (i^e i)=(size22 s e:ℤ)*tau22 s e:=by
    rw [size22,tau22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by rw [P_pp (v.hp i hi)];push_cast;rfl
  rw [hu,P,P,Nat.cast_mul] at hm
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_mul]
  apply mul_left_cancel₀ (show (size22 s e:ℤ)*x≠0 by
    have:=v.pn;have:=v.hx;positivity)
  linarith only [hm]

theorem Block22.ay (_v:Block22 s e x) :
    ∏ i∈s,y22 e i=(size22 s e:ℤ)*rad22 s := by
  rw [size22,rad22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  exact prod_congr rfl fun i _=>by simp [y22,pow_succ]

theorem Block22.lhs (v:Block22 s e x) :
    d22 s e x * ∏ i∈s,y22 e i =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*(2*P (size22 s e*x)) := by
  rw [v.ay,d22,P,P,v.tau,Nat.cast_mul,Nat.cast_mul];ring

theorem Block22.rightF (v:Block22 s e x) :
    k22 s x * ∏ i∈s,(w22 e i+1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*F (size22 s e*x) := by
  have hw:∏ i∈s,(w22 e i+1)=(tot22 s:ℤ)^2 * ∏ i∈s,F (i^e i):=by
    rw [v.tot,←prod_pow,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by
      unfold w22 u22 b22
      rw [F_exact21 (v.hp i hi)]; unfold y22; ring
  rw [hw,k22,v.mult F F_mul];ring

theorem Block22.rightS (v:Block22 s e x) :
    c22 s x * ∏ i∈s,(y22 e i-1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*S (size22 s e*x) := by
  have hw:∏ i∈s,(y22 e i-1)=(tot22 s:ℤ) * ∏ i∈s,S (i^e i):=by
    rw [v.tot,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>(S_geom (v.hp i hi) _).symm
  rw [hw,c22,←v.tot,v.mult S S_mul];ring

theorem Block22.cancel (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) :
    k22 s x * ∏ i∈s,(w22 e i+1) + c22 s x * ∏ i∈s,(y22 e i-1) =
      d22 s e x * ∏ i∈s,y22 e i := by
  rw [v.rightF,v.rightS,v.lhs,equation19 (Nat.mul_pos v.pn v.hx) ha,mul_add]


end

/-! ### Force -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.force (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z22 s e x=0) :
    q∣x.divisors.card ∨ ∃ j∈s, q≤e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣d22 s e x:=by
    unfold z22 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht':q∣2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
  have hn2:¬ q∣2:=fun hd=>by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
  have hnx:=hp.coprime_iff_not_dvd.mp (v.cop q hq)
  have hnb:¬ q∣(tot22 s)^2:=by
    have hc:q.Coprime (tot22 s):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.hp i hi).one_lt) hd
      have:=hb i hi;omega
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  rcases hp.dvd_mul.mp ht' with h|h
  · have hr:=(hp.dvd_mul.mp h).resolve_right hnb
    exact Or.inl ((hp.dvd_mul.mp ((hp.dvd_mul.mp hr).resolve_left hn2)).resolve_left hnx)
  · right
    by_contra! hn
    have hc:q.Coprime (tau22 s e):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      exact fun hh=>(hn i hi).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hh)
    exact hp.coprime_iff_not_dvd.mp hc h

def core22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  k22 s x * ∏ j∈s.erase i,u22 e j

def gain22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  (core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.core (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    0<core22 s e x i :=
  mul_pos v.pk (prod_pos fun j hj=>((v.rest hi).pb j hj).trans_le ((v.rest hi).bu j hj))

theorem Block22.ub (v:Block22 s e x) :
    ∏ i∈s,b22 i≤ ∏ i∈s,u22 e i :=
  prod_le_prod (fun i hi=>(v.pb i hi).le) v.bu

theorem Block22.forceTau (v:Block22 s e x) {q:ℕ} (hq:q∈s)
    (hb:∀ p∈s,p≤q) (ht:q∣x.divisors.card) (i:ℕ) (hi:i∈s) :
    0<gain22 s e x i := by
  have h1: b22 i*S x<F x :=
    (mul_le_mul_of_nonneg_right (show b22 i≤(q:ℤ)-1 by unfold b22;have:=hb i hi;omega)
      (s5_pos v.hx).le).trans_lt (tau_prime_forces_ratio20 (v.hp q hq) v.hx ht)
  have h2:=mul_lt_mul_of_pos_left h1 (Int.natCast_pos.mpr v.pr)
  have h3:=mul_lt_mul_of_pos_right h2 (prod_pos (v.rest hi).pb)
  have h4:=mul_le_mul_of_nonneg_left (v.rest hi).ub v.pk.le
  unfold gain22
  refine mul_pos (sub_pos.mpr ?_) (prod_pos (v.rest hi).py)
  unfold c22 core22
  rw [←mul_prod_erase s b22 hi]
  unfold k22 at *
  linarith only [h3,h4]


end

/-! ### Tangent -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.tangent (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) (hz:z22 s e x=0) :
    ∑ i∈s,gain22 s e x i≤0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf v.pk.le
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  have h3:=v.cancel ha
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain22 s e x i=k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain22 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,h3,h4]


end

/-! ### Boost -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.boost (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a * ∏ i∈s.erase p,b22 i≤ ∏ i∈s.erase p,u22 e i) :
    (e p:ℤ)*a*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_left hu (mul_nonneg (v.pb p hp).le (Int.natCast_nonneg (e p)))
  have h2:=mul_le_mul_of_nonneg_right (v.pu p hp)
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.singleBoost (v:Block22 s e x) (hp:p∈s) :
    (e p:ℤ)*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  simpa using v.boost hp (a:=1) (by simpa using (v.rest hp).ub)

theorem Block22.crux (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a*b22 p * ∏ i∈s.erase p,b22 i ≤ ∏ i∈s.erase p,u22 e i) :
    a*c22 s x≤core22 s e x p := by
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hp]
  have h1:=mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.bad (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (h:core22 s e x j<c22 s x) : e i+1<j := by
  by_contra! hn
  have hu:=(v.rest hj).singleBoost (mem_erase.mpr ⟨hij,hi⟩)
  have ht:=v.crux hj (a:=1) ((mul_le_mul_of_nonneg_right
    (show 1*b22 j ≤ (e i:ℤ) by unfold b22;omega) (prod_pos (v.rest hj).pb).le).trans hu)
  linarith only [h,ht]

theorem Block22.oddBoost (v:Block22 s e x) (hp:p∈s) (ho:3≤p) :
    3 * ∏ i∈s,b22 i ≤ 2*∏ i∈s,u22 e i := by
  have hk:b22 p≤b22 p*(e p:ℤ) :=le_mul_of_one_le_right (v.pb p hp).le (by have:=v.he p hp;omega)
  have hb:2≤b22 p:=by unfold b22;omega
  have hl:3*b22 p≤2*u22 e p:=by unfold u22;linarith only [hk,hb]
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_right hl (prod_pos (v.rest hp).pb).le
  have h2:=mul_le_mul_of_nonneg_left (v.rest hp).ub ((v.pb p hp).le.trans (v.bu p hp))
  linarith only [h1,h2]

theorem Block22.good (v:Block22 s e x) {i j t:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) (hb:i≤e j+1) :
    3*c22 s x≤2*core22 s e x i := by
  have hj':j∈s.erase i:=mem_erase.mpr ⟨hij.symm,hj⟩
  have r:=(v.rest hi).rest hj'
  have h1:=r.oddBoost (mem_erase.mpr ⟨htj,mem_erase.mpr ⟨hti,ht⟩⟩) hto
  have h2:b22 i*b22 j≤u22 e j:=
    (mul_le_mul_of_nonneg_right (show b22 i≤(e j:ℤ) by unfold b22;omega) (v.pb j hj).le).trans
      (by rw [mul_comm];exact v.pu j hj)
  have h3:3*b22 i * ∏ k∈s.erase i,b22 k ≤ 2*∏ k∈s.erase i,u22 e k:=by
    rw [←mul_prod_erase (s.erase i) b22 hj',←mul_prod_erase (s.erase i) (u22 e) hj']
    have h4:=mul_le_mul_of_nonneg_left h1 (mul_nonneg (v.pb i hi).le (v.pb j hj).le)
    have h5:=mul_le_mul_of_nonneg_right h2
      (prod_pos (fun k hk=>(r.pb k hk).trans_le (r.bu k hk))).le
    linarith only [h4,h5]
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hi]
  have h4:=mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h5:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun k hk=>((v.rest hi).pb k hk).trans_le ((v.rest hi).bu k hk))).le
  linarith only [h4,h5]


end

/-! ### Nozero -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.swap (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    {t:ℕ} (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<gain22 s e x i+gain22 s e x j := by
  have hg:=v.good hi hj hij ht hti htj hto ((hq i hi).trans hb)
  have hgi:=mul_le_mul_of_nonneg_right
    (show c22 s x ≤ 2*(core22 s e x i - c22 s x) by omega) (prod_pos (v.rest hi).py).le
  unfold gain22
  by_cases hh:c22 s x≤core22 s e x j
  · exact add_pos_of_pos_of_nonneg (mul_pos (by have:=v.pc;omega) (prod_pos (v.rest hi).py))
      (mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest hj).py).le)
  have hji:=v.bad hi hj hij (lt_of_not_ge hh)
  have hy:2*y22 e i ≤ y22 e j:=by
    unfold y22
    have hq1:0<q:=(v.hp j hj).pos.trans_le (hq j hj)
    have hj3:3≤j:=by have:=v.he i hi;omega
    have h0:2*i^(e i+1)≤ i^(e i+1+1):=by
      rw [pow_succ' i (e i+1)]; exact Nat.mul_le_mul_right _ (v.hp i hi).two_le
    exact_mod_cast h0.trans ((Nat.pow_le_pow_left (hq i hi) (e i+1+1)).trans
      ((Nat.pow_le_pow_right hq1 hji).trans ((exchange21 hj3 (hq j hj)).trans
        (Nat.pow_le_pow_right (v.hp j hj).pos hb))))
  have hcomp:2*∏ t∈s.erase j,y22 e t ≤ ∏ t∈s.erase i,y22 e t:=by
    apply le_of_mul_le_mul_left _ (v.py i hi)
    rw [←mul_assoc,mul_comm (y22 e i) 2]
    exact (mul_le_mul_of_nonneg_right hy (prod_pos (v.rest hj).py).le).trans
      (by rw [mul_prod_erase _ _ hi,mul_prod_erase _ _ hj])
  have hr:=mul_le_mul_of_nonneg_left hcomp v.pc.le
  have hs':=mul_pos (v.core j hj) (prod_pos (v.rest hj).py)
  linarith only [hr,hgi,hs']

theorem Block22.forceIndex (v:Block22 s e x) {j:ℕ} (hj:j∈s)
    (hs:3≤s.card) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<∑ i∈s,gain22 s e x i := by
  have htwo:1<(s.erase j).card:=by rw [card_erase_of_mem hj];omega
  obtain ⟨t,ht,ht2⟩:=exists_mem_ne htwo 2
  obtain ⟨i,hi,hit⟩:=exists_mem_ne htwo t
  obtain ⟨htj,ht⟩:=mem_erase.mp ht
  obtain ⟨hij,hi⟩:=mem_erase.mp hi
  have hto:3≤t:=by have:=(v.hp t ht).two_le;omega
  have hu:∀ t∈s.erase j,0≤gain22 s e x t:=by
    intro t ht
    obtain ⟨htj,ht⟩:=mem_erase.mp ht
    have hh:c22 s x≤core22 s e x t:=le_of_not_gt (fun h=>
      (v.bad hj ht htj.symm h).not_ge ((hq t ht).trans hb))
    exact mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest ht).py).le
  have hr:=single_le_sum hu (mem_erase.mpr ⟨hij,hi⟩)
  rw [←sum_erase_add s _ hj]
  exact (v.swap hi hj hij ht hit.symm htj hto hq hb).trans_le (add_le_add_left hr _)

theorem Block22.notzero (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hs:3≤s.card) :
    z22 s e x≠0 := by
  intro hz
  have hn:s.Nonempty:=card_pos.mp (by omega)
  let q:=s.max' hn
  have hq:q∈s:=max'_mem s hn
  have hb:∀ t∈s,t≤q:=fun t ht=>le_max' s t ht
  have h3:3≤q:=by
    obtain ⟨i,hi,hneq⟩:=exists_mem_ne (by omega:1<s.card) q
    have:=(v.hp i hi).two_le;have:=hb i hi;omega
  apply (v.tangent ha hz).not_gt
  rcases v.force hq h3 hb hz with h|⟨j,hj,h⟩
  · exact sum_pos (v.forceTau hq hb h) hn
  · exact v.forceIndex hj hs hb h


end

/-! ### Separation -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.radLe (v:Block22 s e x) : rad22 s≤tot22 s*tau22 s e := by
  rw [tot22,tau22,←prod_mul_distrib]
  refine prod_le_prod (fun _ _=>Nat.zero_le _) ?_
  intro i hi
  have h:=(v.hp i hi).two_le
  exact (show i≤(i-1)*2 by omega).trans (Nat.mul_le_mul_left _ (by have:=v.he i hi;omega))

theorem Block22.cLe (v:Block22 s e x) : c22 s x≤d22 s e x := by
  have h1:=(s5_pos v.hx).le
  have h2:=mul_le_mul_of_nonneg_right (show (rad22 s:ℤ)≤(tot22 s:ℤ)*tau22 s e
    by exact_mod_cast v.radLe) h1
  have h3:=mul_le_mul_of_nonneg_left (S_le_P x)
    (show 0≤(tot22 s:ℤ)*tau22 s e by positivity)
  have h4:=mul_le_mul_of_nonneg_right (h2.trans h3) (Int.natCast_nonneg (tot22 s))
  unfold c22 d22
  rw [←v.tot]
  linarith only [h4,show 0≤P x*(tot22 s:ℤ)^2*tau22 s e by have:=p5_pos v.hx;positivity]

theorem Block22.min (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) (hz:z22 s e x≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) :
    m ≤ (s.card:ℤ)*d22 s e x := by
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=v.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos v.py
  have h1:=v.cancel ha
  have h2:=mul_nonneg v.pc.le (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z22 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show k22 s x*∏ i∈s,u22 e i+c22 s x+1≤d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 v.pk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) v.pc.le
    have h5:∏ i∈s,y22 e i≤k22 s x * slope22 s (fun i=>w22 e i+1):=by
      linarith only [he,h1,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=v.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 v.pk.le
    have h8:=mul_le_mul_of_nonneg_left (show k22 s x*∏ i∈s,(w22 e i+1)≤d22 s e x*∏ i∈s,y22 e i
      by linarith only [h1,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8]
  · have he:=mul_le_mul_of_nonneg_right (show d22 s e x+1≤k22 s x*∏ i∈s,u22 e i+c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) v.pk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤c22 s x*slope22 s (y22 e):=by
      linarith only [he,h1,h3,mul_le_mul_of_nonneg_left h4 v.pc.le]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(v.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 v.pc.le
    have h8:=mul_le_mul_of_nonneg_right v.cLe
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8]


end

/-! ### Small -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem singleton22 (v:Block22 {p} e x)
    (ha:a (size22 {p} e*x)=(σ 1 (size22 {p} e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 {p} e*x=2^t) :
    z22 {p} e x≠0 := by
  intro hz
  have h1:=v.cancel ha
  have hp:=v.hp p (mem_singleton_self _)
  simp only [size22,prod_singleton] at ha hn
  have hx:1<x:=by
    by_contra! hu
    have hx:=v.hx
    have hx1:x=1:=by omega
    subst x
    apply hn
    exact (conjecture_two_times_prime_pow 0 hp (e p)).mp (by simpa using ha) |>.imp
      (fun j hj=>by simpa using hj)
  have h2:=nonzero_single21 hp hx (v.cop p (mem_singleton_self _)) (v.he p (mem_singleton_self _)) ha
  simp only [z22,prod_singleton] at hz
  simp only [prod_singleton,w22] at h1
  have h3:k22 {p} x = c22 {p} x:=by
    linarith only [h1,congrArg (fun t:ℤ=> t*y22 e p) hz]
  simp only [k22,c22,rad22,prod_singleton,b22] at h3
  have h4:axisC20 p x=0:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr hp.pos).ne'
    unfold axisC20;linarith only [h3]
  rw [h4,abs_zero] at h2
  exact (pow_pos (Int.natCast_pos.mpr hp.pos) (e p)).not_ge h2

theorem doubleton22 {q:ℕ} (hpq:p<q) (v:Block22 {p,q} e x)
    (ha:a (size22 {p,q} e*x)=(σ 1 (size22 {p,q} e*x):ℤ)) :
    z22 {p,q} e x≠0 := by
  have hp:p∈({p,q}:Finset ℕ):=by simp
  have hq:q∈({p,q}:Finset ℕ):=by simp
  have hn:p∉({q}:Finset ℕ):=by simp [hpq.ne]
  have h:Pair21 p q x (e p) (e q) := by
    refine ⟨⟨v.he p hp,v.he q hq,?_⟩,v.hp p hp,v.hp q hq,hpq,v.hx,(v.cop p hp).mul_left (v.cop q hq)⟩
    simpa only [size22,prod_insert hn,prod_singleton,mul_assoc] using ha
  have hei:(p:ℤ)-1=(↑(p-1):ℤ):=by rw [Nat.cast_sub h.hp.one_le];norm_num
  have hej:(q:ℤ)-1=(↑(q-1):ℤ):=by rw [Nat.cast_sub h.hq.one_le];norm_num
  have hz:z22 {p,q} e x=Z21 p q x (e p) (e q):=by
    simp only [z22,k22,c22,d22,rad22,tau22,tot22,u22,b22,prod_insert hn,prod_singleton,
      Z21,K21,N21,T21,R21,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←hei,←hej]
    ring
  rw [hz];exact h.notzero

theorem Block22.universal (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t) (hs:s.Nonempty) :
    z22 s e x≠0 := by
  have hc:=card_pos.mpr hs
  by_cases h:3≤s.card
  · exact v.notzero ha h
  by_cases h1:s.card=1
  · obtain ⟨p,rfl⟩:=Finset.card_eq_one.mp h1;exact singleton22 v ha hn
  obtain ⟨p,q,hpq,rfl⟩:=Finset.card_eq_two.mp (by omega:s.card=2)
  rcases lt_or_gt_of_ne hpq with hlt|hlt
  · exact doubleton22 hlt v ha
  · rw [Finset.pair_comm] at v ha ⊢
    exact doubleton22 hlt v ha


end

/-! ### Minimum -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.d (v:Block22 s e x) :
    d22 s e x=↑(2*x*(size22 s e*x).divisors.card*(tot22 s)^2:ℕ) := by
  rw [d22,P,v.tau]; push_cast;ring

/-- Simultaneous truncation at arbitrarily many distinct primes, uniformly in x. -/
theorem min_block22 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t) (hs:s.Nonempty) :
    ∃ i∈s, i^(e i+1)≤2*s.card*x*(size22 s e*x).divisors.card*(tot22 s)^2 := by
  obtain ⟨i,hi,hmin⟩:=exists_mem_eq_inf' hs (y22 e)
  have hl:=v.min ha (v.universal ha hn hs) (v.py i hi).le
    (fun j hj=>hmin ▸ inf'_le (y22 e) hj)
  rw [v.d,y22] at hl
  have hw: i^(e i+1) ≤ s.card*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    := by exact_mod_cast hl
  exact ⟨i,hi,by linarith only [hw]⟩

theorem tot_le22 (s:Finset ℕ) : tot22 s≤rad22 s :=
  prod_le_prod (fun _ _=>Nat.zero_le _) (fun _ _=>Nat.sub_le _ _)

theorem Block22.rad (v:Block22 s e x) : 2^s.card≤rad22 s := by
  rw [←prod_const];exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun i hi=>(v.hp i hi).two_le)

theorem Block22.rad_drop (v:Block22 s e x) (hp:p∈s) : rad22 (s.erase p)≤rad22 s := by
  have hu:rad22 (s.erase p)*p=rad22 s:=prod_erase_mul s (fun t=>t) hp
  exact (Nat.le_mul_of_pos_right _ (v.hp p hp).pos).trans_eq hu


end

/-! ### Ladder -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.tot_pos (v:Block22 s e x) : 0<tot22 s :=
  prod_pos fun i hi=>Nat.sub_pos_of_lt (v.hp i hi).one_lt

theorem Block22.tot_drop (v:Block22 s e x) (hp:p∈s) : tot22 (s.erase p)≤tot22 s := by
  have hu:tot22 (s.erase p)*(p-1)=tot22 s:=prod_erase_mul s (fun t=>t-1) hp
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (v.hp p hp).one_lt)).trans_eq hu

theorem Block22.ladder (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t)
    {C:ℕ} (hc:0<C) (hc':2*s.card*(size22 s e*x).divisors.card≤C) :
    size22 s e*x ≤ (C*x*(tot22 s)^2)^(2^s.card) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      simpa [size22,tot22] using Nat.le_mul_of_pos_left x hc
    obtain ⟨p,hp,hp'⟩:=min_block22 v ha hn hs
    have ht:=cut22 hp e x
    have hg:p^e p≤C*x*(tot22 s)^2:=by
      have h0:=Nat.pow_le_pow_right (v.hp p hp).pos (Nat.le_succ (e p))
      have h1:=(Nat.mul_le_mul_right (x*(tot22 s)^2) hc')
      exact h0.trans (hp'.trans (by linarith only [h1]))
    have hh:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
      have h2:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.tot_drop hp) 2)
      exact h2.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) hg])
    have hu:2*(s.erase p).card*(size22 (s.erase p) e*(p^e p*x)).divisors.card≤C:=by
      rw [←ht,card_erase_of_mem hp]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans hc'
    rw [ht] at ha hn ⊢
    have h3:=ih (s.erase p) (erase_ssubset hp) (v.split hp) ha hn hu
    refine h3.trans ((Nat.pow_le_pow_left hh _).trans_eq ?_)
    rw [←pow_mul,card_erase_of_mem hp,←pow_succ',show (s.card-1).succ=s.card by have:=card_pos.mpr hs;omega]

theorem full22 (n:ℕ) : Block22 n.primeFactors n.factorization 1 :=
  ⟨fun _ hi=>(Nat.mem_primeFactors.mp hi).1,fun _ hi=>support_pos hi,
    by decide,fun _ _=>Nat.coprime_one_right _⟩

theorem ladder22 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t) :
    n≤(2*n.primeFactors.card*n.divisors.card*(tot22 n.primeFactors)^2)^(2^n.primeFactors.card) := by
  have hs:1<n:=by
    by_contra! h1;apply hn;exact ⟨0,by rw [pow_zero];omega⟩
  have hc:0<n.primeFactors.card:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hs)
  have hd:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  have he:size22 n.primeFactors n.factorization*1=n:=by
    rw [mul_one];exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have ht:=(full22 n).ladder (by rw [he];exact ha) (by rw [he];exact hn)
    (C:=2*n.primeFactors.card*n.divisors.card) (by positivity) (by rw [he])
  rwa [he,mul_one] at ht


end

/-! ### Weight -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem local_weight22 {K:ℕ} (hK:0<K) {q:ℕ} (hq:2≤q) (j:ℕ) :
    (j+1)^K≤K^K*q^j := by
  have h1:j+1≤K*2^(j/K):=(Nat.lt_mul_div_succ j hK).trans_le
    (Nat.mul_le_mul_left _ (show j/K+1≤2^(j/K) from Nat.lt_two_pow_self))
  calc
    _ ≤ (K*2^(j/K))^K:=Nat.pow_le_pow_left h1 K
    _ = K^K*2^(j/K*K):=by rw [mul_pow,←pow_mul]
    _ ≤ _:=Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)))

theorem Block22.weight (v:Block22 s e x) {K:ℕ} (hK:0<K) :
    (tau22 s e)^K ≤ (K^s.card)^K*size22 s e := by
  have h1:∏ i∈s,(e i+1)^K≤∏ i∈s,(K^K*i^e i):=
    prod_le_prod (fun _ _=>Nat.zero_le _) fun i hi=>local_weight22 hK (v.hp i hi).two_le _
  rw [prod_mul_distrib,prod_const,prod_pow,←pow_mul,Nat.mul_comm K s.card,pow_mul] at h1
  exact h1

theorem first22 (r:ℕ) : 2*r≤2^r := by
  cases r with
  | zero => decide
  | succ r =>
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ 2 (r+1)];omega

theorem Block22.absorb (v:Block22 s e x) :
    (tau22 s e)^(2^(s.card+1)) ≤
    ((rad22 s)^(s.card+1))^(2^(s.card+1))*size22 s e := by
  have h1:(2^(s.card+1))^s.card≤(rad22 s)^(s.card+1):=by
    rw [←pow_mul,Nat.mul_comm (s.card+1),pow_mul]
    exact Nat.pow_le_pow_left v.rad _
  exact (v.weight (by positivity)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _))


end

/-! ### Radical -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.mass (v:Block22 s e x) :
    2*s.card*x*(size22 s e*x).divisors.card*(tot22 s)^2 ≤
      (rad22 s)^3*(x*x.divisors.card)*tau22 s e := by
  rw [v.tau]
  have h0:=Nat.mul_le_mul ((first22 s.card).trans v.rad)
    (Nat.pow_le_pow_left (tot_le22 s) 2)
  linarith only [Nat.mul_le_mul_right (x*x.divisors.card*tau22 s e) h0]

/-- A polynomial height bound on any sub-support, without the unknown
exponents or the divisor function of the full solution on the right. -/
theorem block_height22 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬∃ t:ℕ,size22 s e*x=2^t) (hs:s.Nonempty) :
    size22 s e*x^2 ≤ ((rad22 s)^(s.card+4)*(x*x.divisors.card))^(2^(s.card+1)) := by
  have h0:=Nat.mul_pos v.pn v.hx
  have hc:=card_pos.mpr hs
  have hd:0<(size22 s e*x).divisors.card:=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h0.ne'⟩⟩
  have h1:=v.ladder ha hn (C:=2*s.card*(size22 s e*x).divisors.card) (by positivity) le_rfl
  rw [show 2*s.card*(size22 s e*x).divisors.card*x =
      2*s.card*x*(size22 s e*x).divisors.card by ring] at h1
  have h2:=Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_left v.mass (2^s.card))) 2
  rw [←pow_mul,←pow_succ 2 s.card] at h2
  have h3:=Nat.mul_le_mul_left (((rad22 s)^3*(x*x.divisors.card))^(2^(s.card+1))) v.absorb
  apply Nat.le_of_mul_le_mul_right _ v.pn
  calc
    _ = (size22 s e*x)^2:=by ring
    _ ≤ _:=h2
    _ ≤ _:=by
      rw [mul_pow ((rad22 s)^3*(x*x.divisors.card)) (tau22 s e)]
      exact h3.trans_eq (by rw [←mul_assoc,←mul_pow,show s.card+4=3+(s.card+1) by omega,
        pow_add (rad22 s) 3];ring)

def radical22 (n:ℕ) := rad22 n.primeFactors
def degree22 (r:ℕ) := (r+4)*2^(r+1)

/-- Height bound depending only on the radical and the number of distinct primes. -/
theorem radical_height22 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t) :
    n≤(radical22 n)^(degree22 n.primeFactors.card) := by
  have hs:1<n:=by
    by_contra! h1;apply hn;exact ⟨0,by rw [pow_zero];omega⟩
  have he:size22 n.primeFactors n.factorization=n:=(Nat.prod_primeFactors_pow_factorization h.ne').symm
  have ht:=block_height22 (full22 n) (by rw [he,mul_one];exact ha)
    (by rw [he,mul_one];exact hn) (Nat.nonempty_primeFactors.mpr hs)
  rw [he] at ht
  simpa [radical22,degree22,pow_mul] using ht


end

/-! ### Top -/
section
set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


/-- In particular the exponent of the largest prime admits a bound in the
number of prime species alone, much smaller than a height bound for n. -/
theorem top_exponent22 {n q:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t)
    (hq:q∈n.primeFactors) (ht:∀ p∈n.primeFactors,p≤q) :
    n.factorization q ≤ n.primeFactors.card * degree22 n.primeFactors.card := by
  have h1:radical22 n≤q^n.primeFactors.card:=by
    rw [←prod_const]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) ht
  have h2:q^n.factorization q∣n:=by
    have hd:=dvd_prod_of_mem (fun i=>i^n.factorization i) hq
    rwa [←Nat.prod_primeFactors_pow_factorization h.ne'] at hd
  apply (Nat.pow_le_pow_iff_right (Nat.mem_primeFactors.mp hq).1.one_lt).mp
  rw [pow_mul]
  exact (Nat.le_of_dvd h h2).trans ((radical_height22 h ha hn).trans (Nat.pow_le_pow_left h1 _))

/-- Exact reduction of the OEIS statement to a bounded strip over any
fixed set of primes. Exponents need not be bounded in the hypotheses. -/
theorem finite_strip22 (s:Finset ℕ) :
    (∀ n:ℕ, 0<n → n.primeFactors=s →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) ↔
    (∀ n:ℕ, 0<n → n.primeFactors=s → n≤(rad22 s)^(degree22 s.card) →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) := by
  constructor
  · intro hu n h hn _;exact hu n h hn
  · intro hu n h hn
    refine ⟨fun ha=>?_,sufficiency⟩
    by_contra hp
    have hh:=radical_height22 h ha hp
    rw [radical22,hn] at hh
    exact hp ((hu n h hn hh).mp ha)


end


/-! ## Mixed truncation, a doubly exponential bound, and an exceptional prime
Self-contained file. Does not settle the unrestricted conjecture.
Key statements: State23.move, State23.cascade, bound23, cap_bound23,
dichotomy23, giants23, short23, Resonance23.algebra, Resonance23.abundant.
-/

/-! ### State -/
section
set_option maxHeartbeats 3200000


def num23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := (size22 s e*x)*size22 u e
structure State23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  near:Block22 s e x
  far:Block22 u e x
  dis:Disjoint s u

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem Block22.primes (v:Block22 s e x) : (size22 s e).primeFactors=s := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    by_contra h
    have hc:p.Coprime (size22 s e):=by
      apply Nat.Coprime.prod_right;intro q hq
      exact ((Nat.coprime_primes hp (v.hp q hq)).mpr
        (by intro he;subst q;exact h hq)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hc hd
  · intro hp
    exact ⟨v.hp p hp,(dvd_pow_self _ (v.he p hp).ne').trans
      (dvd_prod_of_mem (fun i=>i^e i) hp),v.pn.ne'⟩

theorem Block22.unit (v:Block22 s e x) : Block22 s e 1 :=
  ⟨v.hp,v.he,by decide,fun _ _=>Nat.coprime_one_right _⟩

theorem Block22.copx (v:Block22 s e x) : (size22 s e).Coprime x :=
  Nat.Coprime.prod_left fun i hi=>(v.cop i hi).pow_left _

theorem Block22.tc (v:Block22 s e x) : (size22 s e).divisors.card=tau22 s e := by
  simpa using v.unit.tau

theorem Block22.tau_pos (_v:Block22 s e x) : 0<tau22 s e :=
  prod_pos fun _ _=>Nat.succ_pos _

theorem Block22.tau_two (v:Block22 s e x) (hs:s.Nonempty) : 2≤tau22 s e := by
  rw [←v.tc]
  have hb:=tau_floor6 v.pn
  rw [v.primes] at hb
  exact (show 2^1≤2^s.card from Nat.pow_le_pow_right (by decide) (card_pos.mpr hs)).trans hb

theorem State23.cop (v:State23 s u e x) : (size22 s e*x).Coprime (size22 u e) := by
  refine Nat.Coprime.mul_left ?_ v.far.copx.symm
  apply Nat.Coprime.prod_left
  intro i hi
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro j hj
  exact ((Nat.coprime_primes (v.near.hp i hi) (v.far.hp j hj)).mpr
    (by intro he;subst j;exact Finset.disjoint_left.mp v.dis hi hj)).pow_right _

theorem State23.pos (v:State23 s u e x) : 0<num23 s u e x :=
  Nat.mul_pos (Nat.mul_pos v.near.pn v.near.hx) v.far.pn

theorem State23.tau (v:State23 s u e x) :
    (num23 s u e x).divisors.card=(size22 s e*x).divisors.card*tau22 u e := by
  rw [num23,v.cop.card_divisors_mul,v.far.tc]

theorem State23.absorb (v:State23 s u e x) (hp:p∈s) :
    State23 (s.erase p) u e (p^e p*x) := by
  refine ⟨v.near.split hp,⟨v.far.hp,v.far.he,(v.near.split hp).hx,?_⟩,
    Disjoint.mono_left (erase_subset _ _) v.dis⟩
  intro i hi
  exact (((Nat.coprime_primes (v.far.hp i hi) (v.near.hp p hp)).mpr
    (by intro hh;subst i;exact Finset.disjoint_left.mp v.dis hp hi)).pow_right _).mul_right
      (v.far.cop i hi)

theorem State23.n_absorb (_v:State23 s u e x) (hp:p∈s) :
    num23 (s.erase p) u e (p^e p*x)=num23 s u e x := by
  rw [num23,num23,cut22 hp]

theorem State23.fresh (v:State23 s u e x) (hp:p∈u) : p∉s:=
  fun h=>Finset.disjoint_left.mp v.dis h hp

theorem State23.notice (v:State23 s u e x) (hp:p∈u) :
    State23 (insert p s) (u.erase p) e x := by
  have aux:∀ {f:ℕ→Prop}, f p→(∀ i∈s,f i)→∀ i∈insert p s,f i:=by
    intro f h1 h2 i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact h1
    · exact h2 i hh
  refine ⟨⟨aux (v.far.hp p hp) v.near.hp,aux (v.far.he p hp) v.near.he,
    v.near.hx,aux (v.far.cop p hp) v.near.cop⟩,v.far.rest hp,?_⟩
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (mem_insert.mp hi).elim (mem_erase.mp hj).1
    (fun h=>Finset.disjoint_left.mp v.dis h (mem_of_mem_erase hj))

theorem State23.n_notice (v:State23 s u e x) (hp:p∈u) :
    num23 (insert p s) (u.erase p) e x=num23 s u e x := by
  rw [num23,num23,size22,prod_insert (v.fresh hp)]
  have h:size22 u e=p^e p*size22 (u.erase p) e:=(mul_prod_erase _ (fun i=>i^e i) hp).symm
  rw [h];unfold size22;ring


end

/-! ### Far -/
section
set_option maxHeartbeats 3200000


theorem tailS23 {M:ℤ} {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(S n-n) ≤ (n.primeFactors.card:ℤ)*S n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [S]
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp] at hm ⊢
    have h0:=hm p (mem_singleton_self _)
    have h1:=mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr (sigma_base6 hn))
    rw [card_singleton,Nat.cast_one,one_mul]
    have h2:=S_geom hp e
    rw [pow_succ] at h2
    push_cast at h1
    push_cast
    linarith only [h1,h2]
  | coprime x y hx hy hc ix iy =>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    rw [Nat.primeFactors_mul hx'.ne' hy'.ne'] at hm ⊢
    rw [card_union_of_disjoint hc.disjoint_primeFactors,Nat.cast_add,Nat.cast_mul,S_mul hc]
    have h1:=mul_le_mul_of_nonneg_right (ix hx' (fun p hp=>hm p (mem_union_left _ hp))) (s5_pos hy').le
    have h2:=mul_le_mul_of_nonneg_right (iy hy' (fun p hp=>hm p (mem_union_right _ hp))) (Int.natCast_nonneg x)
    have h3:=mul_le_mul_of_nonneg_right (sigma_base6 hx')
      (mul_nonneg (Int.natCast_nonneg y.primeFactors.card) (s5_pos hy').le)
    linarith only [h1,h2,h3]

theorem tailF23 {M:ℤ} (hM:0≤M) {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(F n-P n) ≤ (n.primeFactors.card:ℤ)*F n := by
  have hd : F n≤(n.divisors.card:ℤ)*S n := by
    rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hl:=Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hi))
    rw [P,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Int.natCast_nonneg _)
  apply le_of_mul_le_mul_right _ (s5_pos hn)
  rw [P]
  have h1:=mul_le_mul_of_nonneg_right (tailS23 hn hm) (f5_pos hn).le
  have h2:=mul_le_mul_of_nonneg_right hd (mul_nonneg hM (Int.natCast_nonneg n))
  linarith only [h1,h2]


end

/-! ### Residual -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


def gap23 (y t:ℕ) := 2*P y*t - F y*t - S y
def res23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*d22 s e x*∏ i∈s,y22 e i -
  (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1) - c22 s x*∏ i∈s,(y22 e i-1)

def z23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*k22 s x*∏ i∈s,u22 e i + c22 s x - (t:ℤ)*d22 s e x

theorem gap_eq23 {y z:ℕ} (hy:0<y) (hz:0<z) (hc:y.Coprime z)
    (ha:a (y*z)=(σ 1 (y*z):ℤ)) (ht:z.divisors.card=t) :
    (z:ℤ)*gap23 y t=F y*(F z-P z)+S y*(S z-z) := by
  have h:=equation19 (Nat.mul_pos hy hz) ha
  rw [F_mul hc,S_mul hc,P_mul hc] at h
  subst t;unfold gap23 P at *
  linarith only [h]

theorem Block22.resEq (v:Block22 s e x) (t:ℕ) :
    res23 s e x t=(rad22 s:ℤ)*(tot22 s:ℤ)^2*gap23 (size22 s e*x) t:=by
  unfold res23 gap23
  linarith only [congrArg (fun z:ℤ=>(t:ℤ)*z) v.lhs,
    congrArg (fun z:ℤ=>(t:ℤ)*z) v.rightF,v.rightS]

theorem State23.res (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) :
    0≤res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  rw [v.near.resEq]
  refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right ?_ (Int.natCast_pos.mpr hz))
  rw [h1]
  exact add_nonneg (mul_nonneg (f5_pos hy).le (sub_nonneg.mpr (P_le_F hz)))
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.strict (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hu:u.Nonempty) : 0<res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have h2:1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have h3:=H_pos h2
  rw [v.near.resEq]
  have h4:=v.near.pr
  have h5:=v.near.tot_pos
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ (Int.natCast_nonneg (size22 u e)))
  rw [h1]
  exact add_pos_of_pos_of_nonneg (mul_pos (f5_pos hy) h3)
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.far_bound (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    {M:ℤ} (hM:0≤M) (hm:∀ p∈u,M≤p) :
    M*res23 s e x (tau22 u e) ≤
      (u.card:ℤ)*tau22 u e*d22 s e x*∏ i∈s,y22 e i := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have hms:∀ p∈(size22 u e).primeFactors,M≤p:=by rwa [v.far.primes]
  have h2:=mul_le_mul_of_nonneg_left (tailF23 hM hz hms) (f5_pos hy).le
  have h3:=mul_le_mul_of_nonneg_left (tailS23 hz hms) (s5_pos hy).le
  rw [v.far.primes] at h2 h3
  have h4:=equation19 v.pos ha
  rw [num23,P_mul v.cop,F_mul v.cop,S_mul v.cop,
    show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at h4
  have h5:M*gap23 (size22 s e*x) (tau22 u e) ≤
      (u.card:ℤ)*2*P (size22 s e*x)*tau22 u e:=by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hz)
    linarith only [h2,h3,congrArg (fun z:ℤ=>M*z) h1,congrArg (fun z:ℤ=>(u.card:ℤ)*z) h4]
  rw [v.near.resEq,mul_assoc ((u.card:ℤ)*tau22 u e),v.near.lhs]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0≤(rad22 s:ℤ)*(tot22 s:ℤ)^2 by positivity)]


end

/-! ### Forced -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


def gain23 (s:Finset ℕ) (e:ℕ→ℕ) (x t i:ℕ) :=
  ((t:ℤ)*core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.force23 (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z23 s e x t=0) :
    q∣t ∨ q∣x.divisors.card ∨ ∃ j∈s, q∣e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣(t:ℤ)*d22 s e x:=by
    unfold z23 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hj:q∣t*(2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e) := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
  rcases hp.dvd_mul.mp hj with h|ht'
  · exact Or.inl h
  right
  have hn2:¬ q∣2:=fun hd=>by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
  have hnx:=hp.coprime_iff_not_dvd.mp (v.cop q hq)
  have hnb:¬ q∣(tot22 s)^2:=by
    have hc:q.Coprime (tot22 s):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.hp i hi).one_lt) hd
      have:=hb i hi;omega
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  rcases hp.dvd_mul.mp ht' with h|h
  · have hr:=(hp.dvd_mul.mp h).resolve_right hnb
    exact Or.inl ((hp.dvd_mul.mp ((hp.dvd_mul.mp hr).resolve_left hn2)).resolve_left hnx)
  · right
    by_contra! hn
    have hc:q.Coprime (tau22 s e):=by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hp.coprime_iff_not_dvd.mpr (hn i hi)
    exact hp.coprime_iff_not_dvd.mp hc h


theorem Block22.tangent23 (v:Block22 s e x)
    (hr:0<res23 s e x t) (hz:z23 s e x t=0) :
    ∑ i∈s,gain23 s e x t i<0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  unfold res23 at hr
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain23 s e x t i=(t:ℤ)*k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain23 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,hr,h4]

theorem Block22.inc23 (v:Block22 s e x) (ht:1≤t) (i:ℕ) (hi:i∈s) :
    gain22 s e x i ≤ gain23 s e x t i:=by
  unfold gain22 gain23
  have h0:=le_mul_of_one_le_left (v.core i hi).le (show 1≤(t:ℤ) by exact_mod_cast ht)
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le


end

/-! ### Unique -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem Block22.nonneg23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) (hb:i≤e j+1) :
    c22 s x*∏ z∈s.erase i,y22 e z ≤ gain23 s e x t i := by
  have hh:c22 s x≤core22 s e x i:=
    le_of_not_gt (fun h=>(v.bad hj hi hij.symm h).not_ge hb)
  have hg:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by exact_mod_cast ht) (v.core i hi).le
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le

theorem Block22.pair23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) {q:ℕ} (hq:∀ z∈s,z≤q) (hb:q≤e j+1) :
    0≤gain23 s e x t i+gain23 s e x t j := by
  have hgi:=v.nonneg23 hi hj hij ht ((hq i hi).trans hb)
  have hge:0≤gain23 s e x t i:=(mul_pos v.pc (prod_pos (v.rest hi).py)).le.trans hgi
  by_cases hh:c22 s x≤core22 s e x j
  · have h0:=le_mul_of_one_le_left (v.core j hj).le (show 1≤(t:ℤ) by omega)
    exact add_nonneg hge (mul_nonneg (sub_nonneg.mpr (hh.trans h0)) (prod_pos (v.rest hj).py).le)
  have hji:=v.bad hi hj hij (lt_of_not_ge hh)
  have hy:2*y22 e i ≤ y22 e j:=by
    unfold y22
    have hq1:0<q:=(v.hp j hj).pos.trans_le (hq j hj)
    have hj3:3≤j:=by have:=v.he i hi;omega
    have h0:2*i^(e i+1)≤ i^(e i+1+1):=by
      rw [pow_succ' i (e i+1)]; exact Nat.mul_le_mul_right _ (v.hp i hi).two_le
    exact_mod_cast h0.trans ((Nat.pow_le_pow_left (hq i hi) (e i+1+1)).trans
      ((Nat.pow_le_pow_right hq1 hji).trans ((exchange21 hj3 (hq j hj)).trans
        (Nat.pow_le_pow_right (v.hp j hj).pos hb))))
  have hcomp:2*∏ t∈s.erase j,y22 e t ≤ ∏ t∈s.erase i,y22 e t:=by
    apply le_of_mul_le_mul_left _ (v.py i hi)
    rw [←mul_assoc,mul_comm (y22 e i) 2]
    exact (mul_le_mul_of_nonneg_right hy (prod_pos (v.rest hj).py).le).trans
      (by rw [mul_prod_erase _ _ hi,mul_prod_erase _ _ hj])
  have hr:=mul_le_mul_of_nonneg_left hcomp v.pc.le

  have hs':=mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (v.core j hj).le) (prod_pos (v.rest hj).py).le
  have hpos:=mul_pos v.pc (prod_pos (v.rest hj).py)
  unfold gain23 at *
  linarith only [hr,hgi,hs',hpos]

theorem Block22.bad23 (v:Block22 s e x) (hr:0<res23 s e x t) (hz:z23 s e x t=0)
    (ht:2≤t) :
    ∃ q, s={q} ∧ q∣e q+1 ∧ (t:ℤ)*F x < b22 q*S x := by
  have hg:=v.tangent23 hr hz
  obtain ⟨i,hi,hn⟩:∃ i∈s,gain23 s e x t i<0:=by
    by_contra! h;exact hg.not_ge (sum_nonneg h)
  have hl:(t:ℤ)*core22 s e x i<c22 s x:=by
    by_contra! h
    exact hn.not_ge (mul_nonneg (sub_nonneg.mpr h) (prod_pos (v.rest hi).py).le)
  have hs:s.Nonempty:=⟨i,hi⟩
  let q:=s.max' hs
  have hq:q∈s:=max'_mem s hs
  have hb:∀ z∈s,z≤q:=fun z hz=>le_max' s z hz
  have hi':t< i:=by
    by_contra! h
    have h0:=mul_le_mul_of_nonneg_left (v.rest hi).ub (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
    have h1:=mul_le_mul (fs5 v.hx) (show b22 i≤(t:ℤ) by unfold b22;omega)
      (v.pb i hi).le (f5_pos v.hx).le
    have h2:=mul_le_mul_of_nonneg_right h1 (mul_nonneg (Int.natCast_nonneg (rad22 s))
      (prod_pos (v.rest hi).pb).le)
    unfold core22 c22 k22 at hl
    rw [←mul_prod_erase s b22 hi] at hl
    unfold k22 at h0
    linarith only [hl,h0,h2]
  have h3:3≤q:=by have:=hb i hi;omega
  rcases v.force23 hq h3 hb hz with htq|hxq|⟨j,hj,hd⟩
  · have:=Nat.le_of_dvd (by omega:0<t) htq;have:=hb i hi;omega
  · exact (hn.not_ge ((v.forceTau hq hb hxq i hi).le.trans (v.inc23 (by omega) i hi))).elim
  have hmax:=Nat.le_of_dvd (Nat.succ_pos _) hd
  by_cases hm:1<s.card
  · obtain ⟨k,hk,hkj⟩:=exists_mem_ne hm j
    have hu:∀ z∈s.erase j,0≤gain23 s e x t z:=by
      intro z hz
      obtain ⟨hzj,hz⟩:=mem_erase.mp hz
      exact (mul_pos v.pc (prod_pos (v.rest hz).py)).le.trans
        (v.nonneg23 hz hj hzj ht ((hb z hz).trans hmax))
    have hh:=single_le_sum hu (mem_erase.mpr ⟨hkj,hk⟩)
    rw [←sum_erase_add s _ hj] at hg
    exact (hg.not_ge ((v.pair23 hk hj hkj ht hb hmax).trans (add_le_add_left hh _))).elim
  have hs':s={q}:=eq_singleton_iff_unique_mem.mpr
    ⟨hq,fun z hz=>card_le_one_iff.mp (by omega:s.card≤1) hz hq⟩
  have hjq:=card_le_one_iff.mp (by omega:s.card≤1) hj hq
  have hiq:=card_le_one_iff.mp (by omega:s.card≤1) hi hq
  rw [hjq] at hd
  rw [hiq,hs'] at hl
  simp only [core22,c22,k22,erase_singleton,prod_empty,mul_one,prod_singleton,rad22] at hl
  refine ⟨q,hs',hd,?_⟩
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg q)
  linarith only [hl]


end

/-! ### Core -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


structure Resonance23 (p H t x:ℕ) : Prop where
  pr:p.Prime
  div:p∣H
  hpos:0<H
  far:2≤t
  xpos:0<x
  cop:p.Coprime x
  slope:(t:ℤ)*F x<b22 p*S x
  eq:(p:ℤ)*t*((b22 p*H-1)*F x) + (p:ℤ)*b22 p*S x =
    2*P x*(b22 p)^2*H*t

variable {H:ℕ}

theorem one23 (v:Block22 {p} e x) (ht:2≤t) (hd:p∣e p+1)
    (hs:(t:ℤ)*F x<b22 p*S x) (hz:z23 {p} e x t=0) :
    Resonance23 p (e p+1) t x := by
  have h:=mem_singleton_self p
  have hp:=v.hp p h
  refine ⟨hp,hd,Nat.succ_pos _,ht,v.hx,v.cop p h,hs,?_⟩
  have hi:(↑(p-1):ℤ)=b22 p:=by rw [Nat.cast_sub hp.one_le];simp [b22]
  simp only [z23,k22,d22,c22,rad22,tau22,tot22,u22,prod_singleton,hi] at hz
  push_cast at hz ⊢
  linarith only [hz]

theorem Resonance23.tp (v:Resonance23 p H t x) : t+1<p := by
  have h1:=mul_le_mul_of_nonneg_left (fs5 v.xpos) (Int.natCast_nonneg t)
  have h2:=lt_of_mul_lt_mul_right (h1.trans_lt v.slope) (s5_pos v.xpos).le
  unfold b22 at h2;omega

theorem Resonance23.bp (v:Resonance23 p H t x) : 0<b22 p:=by
  unfold b22;have:=v.tp;omega

theorem Resonance23.gap (v:Resonance23 p H t x) :
    b22 p*H*t*(2*b22 p*P x - (p:ℤ)*F x) =
      (p:ℤ)*(b22 p*S x - (t:ℤ)*F x) := by
  linarith only [v.eq]

theorem Resonance23.delta (v:Resonance23 p H t x) :
    (p:ℤ)*F x < 2*b22 p*P x := by
  have h1:=mul_pos (Int.natCast_pos.mpr v.pr.pos) (sub_pos.mpr v.slope)
  rw [←v.gap] at h1
  exact sub_pos.mp (pos_of_mul_pos_right h1 (by have:=v.bp;positivity))

theorem Resonance23.small (v:Resonance23 p H t x) :
    (t*x.divisors.card)≤2*(p-2) := by
  have h1:=abundancy_square5 v.xpos
  have h2:=mul_lt_mul_of_pos_right v.delta (f5_pos v.xpos)
  have h3:S x*(x.divisors.card:ℤ)*p<2*b22 p*F x:=by
    apply lt_of_mul_lt_mul_right _ (p5_pos v.xpos).le
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg x)
    have hf:=mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg p)
    have hg:=mul_lt_mul_of_pos_right h2 (Int.natCast_pos.mpr v.xpos)
    unfold P at *
    linarith only [hf,hg]
  have h4:=mul_lt_mul_of_pos_right h3 (Int.natCast_pos.mpr (by have:=v.far;omega:0<t))
  have h5:=mul_lt_mul_of_pos_right v.slope (v.bp)
  have h6:(t:ℤ)*x.divisors.card*p<2*(b22 p)^2:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos v.xpos).le
    linarith only [h4,h5]
  have hp:2<(p:ℤ):=by have:=v.tp;have:=v.far;omega
  have h7:(t:ℤ)*x.divisors.card < 2*((p:ℤ)-2)+1:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg p)
    unfold b22 at h6
    linarith only [h6,hp]
  have hh:(↑(t*x.divisors.card):ℤ)≤↑(2*(p-2):ℕ):=by
    push_cast [Nat.cast_sub v.pr.two_le];omega
  exact_mod_cast hh


end

/-! ### Scale -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem State23.min (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) (hz:z23 s e x (tau22 u e)≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) (hu:∀ i∈u,m≤ i) :
    m ≤ ((s.card:ℤ)+u.card)*tau22 u e*d22 s e x := by
  have r:=v.near
  let t:=tau22 u e
  have ht:0<(t:ℤ):=Int.natCast_pos.mpr v.far.tau_pos
  have hpk:=mul_pos ht r.pk
  have hpd:=r.pc.trans_le r.cLe
  have hres:=v.res ha
  have hfar:=v.far_bound ha hm hu
  change 0≤res23 s e x t at hres
  change m*res23 s e x t ≤
    (u.card:ℤ)*t*d22 s e x*∏ i∈s,y22 e i at hfar
  change z23 s e x t≠0 at hz
  change m≤((s.card:ℤ)+u.card)*t*d22 s e x
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=r.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos r.py
  unfold res23 at hres hfar
  have h2:=mul_nonneg r.pc.le (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z23 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x+1≤(t:ℤ)*d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 hpk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) r.pc.le
    have h5:∏ i∈s,y22 e i≤res23 s e x t+(t:ℤ)*k22 s x * slope22 s (fun i=>w22 e i+1):=by
      unfold res23;linarith only [he,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    unfold res23 at hh
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=r.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 hpk.le
    have h8:=mul_le_mul_of_nonneg_left (show (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1)≤(t:ℤ)*d22 s e x*∏ i∈s,y22 e i
      by linarith only [hres,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8,hfar]
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*d22 s e x+1≤(t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) hpk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤c22 s x*slope22 s (y22 e):=by
      linarith only [he,hres,h3,mul_le_mul_of_nonneg_left h4 r.pc.le]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(r.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 r.pc.le
    have h8:=mul_le_mul_of_nonneg_right (r.cLe.trans (le_mul_of_one_le_left hpd.le (show 1≤(t:ℤ) by omega)))
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8,mul_nonneg (Int.natCast_nonneg u.card) (mul_nonneg (mul_nonneg ht.le hpd.le) h0.le)]


end

/-! ### Exceptional -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


/-- Whole arithmetic exception, not just a divisibility test. -/
structure Special23 (n p:ℕ) : Prop where
  mem:p∈n.primeFactors
  div:p∣n.factorization p + 1
  small:n.divisors.card ≤ 2*(p-2)*(n.factorization p+1)
  exact:∃ x z:ℕ, 1<z ∧ (p^n.factorization p*x).Coprime z ∧
    n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x

def Except23 (n:ℕ) := ∃ p:ℕ, Special23 n p

theorem State23.singleton (v:State23 {p} u e x) (hu:u.Nonempty)
    (h:Resonance23 p (e p+1) (tau22 u e) x) :
    Special23 (num23 {p} u e x) p := by
  have hprime:=v.near.hp p (mem_singleton_self _)
  have hpp:0<p^e p:=Nat.pow_pos hprime.pos
  have hu':1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have hx:=h.xpos
  have hp1:¬p∣size22 u e:=by
    intro hd
    have hm:p∈(size22 u e).primeFactors:=Nat.mem_primeFactors.mpr ⟨hprime,hd,v.far.pn.ne'⟩
    rw [v.far.primes] at hm
    exact v.fresh hm (mem_singleton_self _)
  have h1:(num23 {p} u e x).factorization p=e p:=by
    rw [num23,show size22 {p} e=p^e p by simp [size22],
      Nat.factorization_mul (Nat.mul_pos hpp hx).ne' v.far.pn.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp1,add_zero,
      Nat.factorization_mul hpp.ne' hx.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hprime.coprime_iff_not_dvd.mp h.cop),
      add_zero,hprime.factorization_pow,Finsupp.single_eq_same]
  constructor
  · rw [num23,Nat.primeFactors_mul (Nat.mul_pos v.near.pn hx).ne' v.far.pn.ne',
      Nat.primeFactors_mul v.near.pn.ne' hx.ne',v.near.primes]
    simp
  · rw [h1];exact h.div
  · rw [h1,v.tau,v.near.tau,show tau22 {p} e=e p+1 by simp [tau22]]
    linarith only [Nat.mul_le_mul_right (e p+1) h.small]
  · rw [h1]
    refine ⟨x,size22 u e,hu',?_,?_,by rw [v.far.tc];exact h⟩
    · simpa only [size22,prod_singleton] using v.cop
    · simp [num23,size22]

theorem State23.separate (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty) : z23 s e x (tau22 u e)≠0 := by
  rcases u.eq_empty_or_nonempty with hu|hu
  · subst u
    simp only [num23,show size22 ∅ e=1 by simp [size22],mul_one] at ha hn
    have hs:s.Nonempty:=h.resolve_right (by simp)
    simpa [z23,z22,tau22] using v.near.universal ha hn hs
  intro hz
  have ht:=v.far.tau_two hu
  obtain ⟨p,hp,hd,hs⟩:=v.near.bad23 (v.strict ha hu) hz ht
  subst s
  exact he ⟨p,v.singleton hu (one23 v.near ht hd hs hz)⟩

theorem State23.move (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty)
    {C:ℕ} (hc:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    (∃ p∈s,p^(e p+1)≤C*x*(tot22 s)^2) ∨ (∃ p∈u,p≤C*x*(tot22 s)^2) := by
  by_contra! hb
  obtain ⟨hl,hr⟩:=hb
  let m:=C*x*(tot22 s)^2+1
  have hy:∀ i∈s,(m:ℤ)≤y22 e i:=by
    intro i hi
    unfold y22
    exact_mod_cast (show m≤ i^(e i+1) from hl i hi)
  have hu:∀ i∈u,(m:ℤ)≤ i:=by
    intro i hi
    exact_mod_cast (show m≤ i from hr i hi)
  have hh:=v.min ha (v.separate ha hn he h) (Int.natCast_nonneg m) hy hu
  rw [v.near.d] at hh
  have hh':m≤(s.card+u.card)*tau22 u e*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    :=by exact_mod_cast hh
  rw [v.tau] at hc
  have hw:=Nat.mul_le_mul_right (x*(tot22 s)^2) hc
  unfold m at hh'
  linarith only [hh',hw]


end

/-! ### Cascade -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem State23.cascade (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    {C:ℕ} (hc:0<C) (hd:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    num23 s u e x≤(C*x*(tot22 s)^2)^(2^s.card*6^u.card) := by
  generalize hk:s.card+2*u.card=k
  induction k using Nat.strong_induction_on generalizing s u x with
  | h k ih =>
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.move ha hn he h hd with ⟨p,hp,hb⟩|⟨p,hp,hb⟩
      · have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(s.erase p).card+2*u.card<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase p).card+u.card)*(num23 (s.erase p) u e (p^e p*x)).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card≤s.card+u.card))).trans hd
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp p hp).pos (Nat.le_succ (e p))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,←Nat.mul_assoc,card_erase_of_mem hp,←pow_succ' 2,
          show s.card-1+1=s.card by omega]
      · have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(insert p s).card+2*(u.erase p).card<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert p s).card+(u.erase p).card)*
            (num23 (insert p s) (u.erase p) e x).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*x*(tot22 (insert p s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert p s)=(p-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le p 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring
    · push Not at h
      obtain ⟨hs,hu⟩:=h
      subst s;subst u
      simpa [num23,size22,tot22] using Nat.le_mul_of_pos_left x hc

theorem cascade23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ))
    (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤(2*n.primeFactors.card*n.divisors.card)^(6^n.primeFactors.card) := by
  have v:State23 ∅ n.primeFactors n.factorization 1:=
    ⟨⟨by simp,by simp,by decide,by simp⟩,full22 n,by simp⟩
  have hi:num23 ∅ n.primeFactors n.factorization 1=n:=by
    simp only [num23,size22,prod_empty,mul_one,one_mul]
    exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have h1:=three_blocks6 h hn ha
  have h2:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  have h3:=v.cascade (by rwa [hi]) (by rwa [hi]) (by rwa [hi])
    (C:=2*n.primeFactors.card*n.divisors.card) (by positivity) (by simp [hi])
  simpa [hi,tot22] using h3


end

/-! ### Dominance -/
section
set_option maxHeartbeats 3200000


variable {n p q:ℕ}

theorem tau_erase23 {s:Finset ℕ} (h:s⊆n.primeFactors) :
    2^s.card≤tau22 s n.factorization := by
  rw [←prod_const]
  exact prod_le_prod (fun _ _=>by decide) (fun i hi=>by have:=support_pos (h hi);omega)

theorem Special23.base (v:Special23 n p) :
    2^(n.primeFactors.card-1) ≤ 2*(p-2) := by
  have h:=v.mem
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp h).2.2,
    ←prod_erase_mul n.primeFactors _ h] at hd
  have h1:=tau_erase23 (n:=n) (erase_subset p n.primeFactors)
  rw [card_erase_of_mem h] at h1
  exact h1.trans (Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))

theorem Special23.heavy (v:Special23 n p) (hr:3≤n.primeFactors.card) :
    2^(n.primeFactors.card-2)+2≤p ∧ p≤n.factorization p+1 := by
  have h:=v.base
  rw [show n.primeFactors.card-1=(n.primeFactors.card-2)+1 by omega,pow_succ] at h
  have hp:=(Nat.mem_primeFactors.mp v.mem).1.two_le
  exact ⟨by omega,Nat.le_of_dvd (Nat.succ_pos _) v.div⟩

theorem Special23.others (v:Special23 n p) (hr:3≤n.primeFactors.card)
    (hq:q∈n.primeFactors) (hqp:q≠p) :
    n.factorization q+1≤p-2 := by
  have hp:=v.mem
  have hq':q∈n.primeFactors.erase p:=mem_erase.mpr ⟨hqp,hq⟩
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp hp).2.2,
    ←prod_erase_mul n.primeFactors _ hp,←prod_erase_mul (n.primeFactors.erase p) _ hq'] at hd
  have h1:=tau_erase23 (n:=n) ((erase_subset q (n.primeFactors.erase p)).trans (erase_subset p _))
  have h2:2≤tau22 ((n.primeFactors.erase p).erase q) n.factorization:=by
    refine le_trans (show 2^1≤2^((n.primeFactors.erase p).erase q).card from ?_) h1
    exact Nat.pow_le_pow_right (by decide) (by rw [card_erase_of_mem hq',card_erase_of_mem hp];omega)
  have h3:=(Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h2).trans h3) (by decide:0<2)

theorem Special23.unique (v:Special23 n p) (w:Special23 n q) (hr:3≤n.primeFactors.card) :
    p=q := by
  by_contra h
  have:=v.others hr w.mem (Ne.symm h)
  have:=w.others hr v.mem h
  have:=(v.heavy hr).2
  have:=(w.heavy hr).2
  omega


end

/-! ### Bound -/
section
set_option maxHeartbeats 3200000


def index23 (r:ℕ) := 2*6^r
def cap23 (r:ℕ) := (2*r*(index23 r)^r)^(index23 r)

theorem bound23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤cap23 n.primeFactors.card := by
  let r:=n.primeFactors.card
  let K:=index23 r
  have hw:=(full22 n).weight (K:=K) (by unfold K index23;positivity)
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [←(full22 n).tc,hu] at hw
  have h1:=Nat.pow_le_pow_left (cascade23 h ha hn he) 2
  rw [←pow_mul,Nat.mul_comm (6^n.primeFactors.card),mul_pow (2*n.primeFactors.card)] at h1
  apply Nat.le_of_mul_le_mul_right _ h
  rw [←sq]
  exact h1.trans ((Nat.mul_le_mul_left ((2*r)^K) hw).trans_eq
    (by rw [←mul_assoc,←mul_pow];rfl))

theorem cap_bound23 {r:ℕ} (hr:3≤r) :
    cap23 r ≤ 2^(2*24^r) := by
  have h1:index23 r ≤ 2^(3*r+1):=by
    rw [index23,pow_succ' 2, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide:6≤2^3) _)
  have h2:=Nat.mul_le_mul (first22 r) (Nat.pow_le_pow_left h1 r)
  rw [←pow_mul,←pow_add] at h2
  have h3:r+(3*r+1)*r≤4^r:=by
    have h4:=Nat.pow_le_pow_left (first22 r) 2
    rw [←pow_mul,Nat.mul_comm r 2,pow_mul] at h4
    norm_num at h4
    nlinarith only [h4,hr]
  have h5:=Nat.pow_le_pow_left (h2.trans (Nat.pow_le_pow_right (by decide:0<2) h3)) (index23 r)
  unfold cap23
  refine h5.trans_eq ?_
  rw [←pow_mul,index23,show 24=(4:ℕ)*6 by decide,mul_pow]
  ring


end

/-! ### Divisor -/
section
set_option maxHeartbeats 3200000


variable {p H t x:ℕ}

def u23 (x:ℕ) := 2*P x-F x
def delta23 (p x:ℕ) := b22 p*u23 x-F x

theorem Resonance23.U (v:Resonance23 p H t x) : 0<u23 x ∧ 0<delta23 p x := by
  have h:=v.delta
  have h1:0<delta23 p x:=by
    unfold delta23 u23 b22;unfold b22 at h;linarith only [h]
  have h2:0<b22 p*u23 x:=(f5_pos v.xpos).trans (sub_pos.mp h1)
  exact ⟨pos_of_mul_pos_right h2 v.bp.le,h1⟩

theorem Resonance23.yDiv (v:Resonance23 p H t x) : b22 p∣(t:ℤ)*F x := by
  have h1:b22 p∣(p:ℤ)*(b22 p*S x-(t:ℤ)*F x) := by
    rw [←v.gap]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨a,ha⟩:=h1
  refine ⟨(p:ℤ)*S x-(t:ℤ)*F x-a,?_⟩
  unfold b22 at *
  linarith only [ha]

theorem Resonance23.algebra (v:Resonance23 p H t x) :
    ∃ w d:ℕ, 0<w ∧ 0<d ∧ H=p*w ∧
      (t:ℤ)*delta23 p x = b22 p*d ∧
      S x - (t:ℤ)*u23 x = ((w:ℤ)*b22 p-1)*d ∧
      (p:ℤ)*S x - 2*t*P x = ((H:ℤ)*b22 p-1)*d ∧
      (t:ℤ)*F x = b22 p*((t:ℤ)*u23 x-d) ∧
      (w:ℤ)*b22 p*d<S x := by
  obtain ⟨w,hw⟩:=v.div
  have hw0:0<w:=by
    by_contra! hh
    rw [show w=0 by omega,mul_zero] at hw
    have:=v.hpos;omega
  obtain ⟨c,hc⟩:=v.yDiv
  have h0: b22 p*((t:ℤ)*u23 x-c)=(t:ℤ)*delta23 p x := by
    unfold delta23;linarith only [hc]
  have ht:0<(t:ℤ):=by have:=v.far;omega
  have hd:0<(t:ℤ)*u23 x-c:=pos_of_mul_pos_right
    (h0.trans_gt (mul_pos ht v.U.2)) v.bp.le
  let d:=((t:ℤ)*u23 x-c).toNat
  have he:(d:ℤ)=(t:ℤ)*u23 x-c:=Int.toNat_of_nonneg hd.le
  have hd0:0<d:=Int.natCast_pos.mp (he.trans_gt hd)
  have h1:(t:ℤ)*delta23 p x=b22 p*d:=by rw [he,h0]
  have h2:(t:ℤ)*F x=b22 p*((t:ℤ)*u23 x-d):=by rw [he,sub_sub_cancel,hc]
  have h3: b22 p*S x-(t:ℤ)*F x=(w:ℤ)*b22 p^2*d:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr v.pr.pos).ne'
    have h4:=v.gap
    have h5:=congrArg (fun z:ℤ=>(p:ℤ)*w*b22 p*z) h1
    rw [hw,Nat.cast_mul] at h4
    have h6:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
    rw [h6] at h5
    linarith only [h4,h5]
  have h4:S x-(t:ℤ)*u23 x=((w:ℤ)*b22 p-1)*d:=by
    apply mul_left_cancel₀ v.bp.ne'
    linarith only [h2,h3]
  refine ⟨w,d,hw0,hd0,hw,h1,h4,?_,h2,?_⟩
  · rw [hw,Nat.cast_mul]
    have h5:=congrArg (fun z:ℤ=>(p:ℤ)*z) h4
    unfold b22 u23 at *
    linarith only [h2,h5]
  · have h5:0<(t:ℤ)*u23 x-d:=
      pos_of_mul_pos_right (h2.symm.trans_gt (mul_pos ht (f5_pos v.xpos))) v.bp.le
    linarith only [h4,h5]


end

/-! ### Order -/
section
set_option maxHeartbeats 3200000


variable {p H t x:ℕ}

theorem Resonance23.values (v:Resonance23 p H t x) :
    0<a x ∧ (t:ℤ)*a x<S x ∧ S x<4*(x:ℤ) ∧ (p:ℤ)≤S x ∧ (H:ℤ)<2*S x := by
  obtain ⟨w,d,hw,hd,hwe,_,he,_,_,hb⟩:=v.algebra
  have hu:a x=u23 x:=by rw [all_divisors v.xpos,mul_assoc];rfl
  have hp:=v.tp;have ht:=v.far
  have h0:2≤b22 p:=by unfold b22;omega
  have h1:b22 p≤(w:ℤ)*b22 p:=le_mul_of_one_le_left v.bp.le (by omega)
  have h2:(w:ℤ)*b22 p≤(w:ℤ)*b22 p*d:=
    le_mul_of_one_le_right (by omega) (by omega)
  have h3:=mul_pos (show 0<(w:ℤ)*b22 p-1 by omega) (Int.natCast_pos.mpr hd)
  have hf:F x<2*P x:=sub_pos.mp v.U.1
  have hs:S x<4*(x:ℤ):=by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (P x))
    have h4:=pow_lt_pow_left₀ hf (f5_pos v.xpos).le (by decide:2≠0)
    have h5:=mul_lt_mul_of_pos_left h4 (Int.natCast_pos.mpr v.xpos)
    linarith only [h5,abundancy_square5 v.xpos]
  have h4:1≤b22 p:=by omega
  have h5:=le_mul_of_one_le_right (Int.natCast_nonneg w) h4
  rw [hu,hwe,Nat.cast_mul]
  refine ⟨v.U.1,by linarith only [he,h3],hs,?_,?_⟩
  · unfold b22 at *;omega
  · unfold b22 at *;linarith only [h5,h2,hb]

theorem Resonance23.low (v:Resonance23 p H t x) : a x<S x ∧ 1<x := by
  have h:=v.values
  have h1:=le_mul_of_one_le_left h.1.le (show 1≤(t:ℤ) by have:=v.far;omega)
  have h2:=h1.trans_lt h.2.1
  refine ⟨h2,?_⟩
  by_contra! hx
  have hx1:x=1:=by have:=v.xpos;omega
  rw [hx1] at h2
  exact h2.ne (power_of_two 0)

theorem Resonance23.support (v:Resonance23 p H t x) : 2≤x.primeFactors.card := by
  by_contra! hn
  obtain ⟨q,b,hq,hx⟩:=one_block6 v.low.2 (by omega)
  have hh:=v.low.1
  rw [hx] at hh
  by_cases h:q=2
  · subst q;exact hh.ne (power_of_two (b+1))
  exact hh.not_ge (odd_prime_power_strict hq (hq.odd_of_ne_two h) (Nat.succ_pos b)).le

theorem Resonance23.abundant (v:Resonance23 p H t x) : 2*(x:ℤ)<S x := by
  have hc:2≤2^(x.primeFactors.card-1):=(show 2^1≤2^(x.primeFactors.card-1) by
    exact Nat.pow_le_pow_right (by decide) (by have:=v.support;omega))
  have ht:2^(x.primeFactors.card-1)≤x.divisors.card:=
    (Nat.pow_le_pow_right (by decide:0<2) (Nat.sub_le _ 1)).trans (tau_floor6 v.xpos)
  have hd:D x<0:=sub_neg.mpr v.low.1
  have hw:=support_cut6 v.low.2 v.support
  dsimp only at hw
  by_contra! hn
  have h1:=mul_nonneg (show 0≤(x.divisors.card:ℤ)-↑(2^(x.primeFactors.card-1):ℕ)+1 by omega)
    (sub_nonneg.mpr hn)
  have h2:=mul_nonneg (show 0≤(↑(2^(x.primeFactors.card-1):ℕ):ℤ)-2 by omega) (Int.natCast_nonneg x)
  push_cast at h1 h2
  linarith only [h1,h2,hw,hd]


end

/-! ### Main -/
section
set_option maxHeartbeats 3200000


variable {n p:ℕ}

theorem Special23.four (v:Special23 n p) : 4≤n.primeFactors.card := by
  obtain ⟨x,z,hz,hc,hn,r⟩:=v.exact
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have hu:=r.support
  have he:=support_pos v.mem
  have hv:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  let H:=n.factorization p
  have hh:n.primeFactors.card=(p^H*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

/-- If a non-dyadic solution is above an explicit doubly exponential
threshold, a single prime has the specified resonance, with all other
exponents separated from its base. This does not assert either
branch is empty. -/
theorem dichotomy23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n≤cap23 n.primeFactors.card ∨
    (4≤n.primeFactors.card ∧ ∃! p:ℕ,Special23 n p) := by
  by_cases he:Except23 n
  · obtain ⟨p,v⟩:=he
    exact Or.inr ⟨v.four,p,v,fun q w=>w.unique v (by have:=v.four;omega)⟩
  exact Or.inl (bound23 h ha hn he)

theorem giants23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p∈n.primeFactors,
      p∣n.factorization p+1 ∧
      2^(n.primeFactors.card-2)+2≤p ∧ p≤n.factorization p+1 ∧
      n.divisors.card ≤ 2*(p-2)*(n.factorization p+1) ∧
      (∀ q∈n.primeFactors,q≠p → n.factorization q+1≤p-2) ∧
      (∃ x z:ℕ, n=p^n.factorization p*x*z ∧ 1<z ∧
        2*(x:ℤ)<S x ∧ S x<4*(x:ℤ) ∧
        0<a x ∧ (z.divisors.card:ℤ)*a x<S x ∧
        (p:ℤ)≤S x ∧ (n.factorization p:ℤ)+1<2*S x ∧
        Resonance23 p (n.factorization p+1) z.divisors.card x) := by
  obtain ⟨hr,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  have hw:3≤n.primeFactors.card:=by omega
  obtain ⟨x,z,hz,_,he,r⟩:=v.exact
  obtain ⟨h0,h1,h2,h3,h4⟩:=r.values
  refine ⟨p,v.mem,v.div,(v.heavy hw).1,(v.heavy hw).2,v.small,
    fun q hq hqp=>v.others hw hq hqp,x,z,he,hz,r.abundant,h2,h0,h1,h3,?_,r⟩
  simpa only [Nat.cast_add,Nat.cast_one] using h4

theorem short23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (he:∀ p∈n.primeFactors, p∣n.factorization p+1 →
        n.factorization p+1<2^(n.primeFactors.card-2)+2) :
    n≤2^(2*24^n.primeFactors.card) := by
  refine le_trans ?_ (cap_bound23 (three_blocks6 h hn ha))
  by_contra! hg
  obtain ⟨p,hp,hd,hl,hu,_⟩:=giants23 h ha hn hg
  exact (he p hp hd).not_ge (hl.trans hu)

theorem three23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hc:n.primeFactors.card≤3) : n≤cap23 3 := by
  rcases dichotomy23 h ha hn with hv|⟨h4,_⟩
  · rw [show n.primeFactors.card=3 by have:=three_blocks6 h hn ha;omega] at hv
    exact hv
  · omega


end


/-! ## Removing the exceptional branch from the divisor-count bound
Self-contained file. Does not settle the unrestricted conjecture.
Key statements: Resonance23.cascade24, Resonance23.eighth, Special23.square24,
tau_square24, tau24, exponents24, divisor_height24, tower24, bounded24, finite24.
-/

/-! ### Weighted -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def slack24 (n A B C:ℕ) := 2*(C:ℤ)*P n-(A:ℤ)*F n-(B:ℤ)*S n

structure Fit24 (n A B C:ℕ) : Prop where
  pa:0<A
  bc:B≤C
  pc:0<C
  slack:0≤slack24 n A B C

def res24 (s:Finset ℕ) (e:ℕ→ℕ) (x t A B C:ℕ) :=
  (C:ℤ)*t*d22 s e x*∏ i∈s,y22 e i -
  (A:ℤ)*t*k22 s x*∏ i∈s,(w22 e i+1) - (B:ℤ)*c22 s x*∏ i∈s,(y22 e i-1)

def z24 (s:Finset ℕ) (e:ℕ→ℕ) (x t A B C:ℕ) :=
  (A:ℤ)*t*k22 s x*∏ i∈s,u22 e i + (B:ℤ)*c22 s x - (C:ℤ)*t*d22 s e x

def loss24 (y t A B C:ℕ) := 2*(C:ℤ)*P y*t - (A:ℤ)*F y*t - (B:ℤ)*S y

theorem loss24_eq {y z:ℕ} (hc:y.Coprime z) (ht:z.divisors.card=t) :
    (z:ℤ)*loss24 y t A B C =
    (A:ℤ)*F y*(F z-P z)+(B:ℤ)*S y*(S z-z)+slack24 (y*z) A B C:=by
  subst t
  rw [slack24,F_mul hc,S_mul hc,P_mul hc,loss24]
  unfold P
  ring

theorem Block22.res_eq24 (v:Block22 s e x) (t A B C:ℕ) :
    res24 s e x t A B C=(rad22 s:ℤ)*(tot22 s:ℤ)^2*loss24 (size22 s e*x) t A B C:=by
  unfold res24 loss24
  linarith only [congrArg (fun z:ℤ=>(C:ℤ)*t*z) v.lhs, congrArg (fun z:ℤ=>(A:ℤ)*t*z) v.rightF,
    congrArg (fun z:ℤ=>(B:ℤ)*z) v.rightS]

theorem State23.res24_le (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C) :
    0≤res24 s e x (tau22 u e) A B C := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  rw [v.near.res_eq24]
  refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right ?_ (Int.natCast_pos.mpr hz))
  rw [loss24_eq v.cop v.far.tc]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (f5_pos hy).le) (sub_nonneg.mpr (P_le_F hz)))
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (s5_pos hy).le) (sub_nonneg.mpr (sigma_base6 hz)))) h.slack

theorem State23.res24_lt (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    (hh:u.Nonempty ∨ 0<slack24 (num23 s u e x) A B C) :
    0<res24 s e x (tau22 u e) A B C := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  rw [v.near.res_eq24]
  have h4:=v.near.pr;have h5:=v.near.tot_pos
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ (Int.natCast_nonneg (size22 u e)))
  rw [loss24_eq v.cop v.far.tc]
  have h1:=mul_pos (Int.natCast_pos.mpr h.pa) (f5_pos hy)
  have h2:=mul_nonneg (mul_nonneg (Int.natCast_nonneg B) (s5_pos hy).le)
    (sub_nonneg.mpr (sigma_base6 hz))
  rcases hh with hu|hh
  · have h3:=H_pos (show 1<size22 u e by rw [←Nat.nonempty_primeFactors,v.far.primes];exact hu)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h1 h3) h2) h.slack
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h1.le (sub_nonneg.mpr (P_le_F hz))) h2) hh


end

/-! ### Far -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.horizon (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    {m:ℤ} (hm:0≤m) (hu:∀ i∈u,m≤ i)
    (hg:m*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    m*res24 s e x (tau22 u e) A B C ≤
    ((u.card:ℤ)+2)*C*tau22 u e*d22 s e x*∏ i∈s,y22 e i := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=loss24_eq (A:=A) (B:=B) (C:=C) v.cop v.far.tc
  have hms:∀ p∈(size22 u e).primeFactors,m≤p:=by rwa [v.far.primes]
  have h2:=mul_le_mul_of_nonneg_left (tailF23 hm hz hms)
    (mul_nonneg (Int.natCast_nonneg A) (f5_pos hy).le)
  have h3:=mul_le_mul_of_nonneg_left (tailS23 hz hms)
    (mul_nonneg (Int.natCast_nonneg B) (s5_pos hy).le)
  rw [v.far.primes] at h2 h3
  have h4:=h.slack
  have h5:m*loss24 (size22 s e*x) (tau22 u e) A B C ≤
      ((u.card:ℤ)+2)*C*2*P (size22 s e*x)*tau22 u e:=by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hz)
    have h6:=mul_nonneg (Int.natCast_nonneg u.card) h4
    unfold num23 at hg h6
    unfold slack24 at hg h6 h1
    rw [P_mul v.cop,F_mul v.cop,S_mul v.cop,
      show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at hg h6 h1
    rw [show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at h2
    linarith only [h2,h3,congrArg (fun z:ℤ=>m*z) h1,hg,h6]
  rw [v.near.res_eq24,mul_assoc (((u.card:ℤ)+2)*C*tau22 u e),v.near.lhs]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0≤(rad22 s:ℤ)*(tot22 s:ℤ)^2 by positivity)]

theorem State23.weightC (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C) :
    (B:ℤ)*c22 s x ≤ (C:ℤ)*tau22 u e*d22 s e x := by
  have hc:B≤C*tau22 u e:=h.bc.trans (Nat.le_mul_of_pos_right _ v.far.tau_pos)
  exact mul_le_mul (by exact_mod_cast hc) v.near.cLe v.near.pc.le (by positivity)


end

/-! ### Forbid -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def Strict24 (n A B C:ℕ) := ∀ q:ℕ,q.Prime→q∣2*C*n.divisors.card→B*(q-1)<A

theorem State23.top24 (v:State23 s u e x) {q:ℕ} (hq:q∈s)
    (hb:∀ i∈s,i≤q) (hz:z24 s e x (tau22 u e) A B C=0) :
    q∣2*C*(num23 s u e x).divisors.card := by
  have hp:=v.near.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣(C:ℤ)*tau22 u e*d22 s e x:=by
    unfold z24 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
  have hj:q∣2*C*(num23 s u e x).divisors.card*(x*(tot22 s)^2) := by
    apply Int.natCast_dvd_natCast.mp
    rw [v.tau]
    rw [v.near.d] at ht
    push_cast at ht ⊢
    convert ht using 1;ring
  have hc:q.Coprime (tot22 s):=by
    apply Nat.Coprime.prod_right
    intro i hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.near.hp i hi).one_lt) hd
    exact (Nat.sub_lt (v.near.hp i hi).pos Nat.one_pos).not_ge ((hb i hi).trans this)
  exact (hp.dvd_mul.mp hj).resolve_right
    (hp.coprime_iff_not_dvd.mp ((v.near.cop q hq).mul_right (hc.pow_right _)))

theorem State23.rise24 (v:State23 s u e x) (hs:s.Nonempty)
    (h:Strict24 (num23 s u e x) A B C)
    (hz:z24 s e x (tau22 u e) A B C=0) :
    (B:ℤ)*c22 s x*slope22 s (y22 e) <
    (A:ℤ)*tau22 u e*k22 s x*slope22 s (w22 e) := by
  let q:=s.max' hs
  have hq:q∈s:=max'_mem s hs
  have hb:∀ i∈s,i≤q:=fun i hi=>le_max' s i hi
  have ht:=h q (v.near.hp q hq) (v.top24 hq hb hz)
  have hu:A≤A*tau22 u e:=Nat.le_mul_of_pos_right _ v.far.tau_pos
  unfold slope22
  rw [mul_sum,mul_sum]
  refine sum_lt_sum_of_nonempty hs (fun i hi=>?_)
  have h1:B*(i-1)<A*tau22 u e:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hb i hi) 1)).trans_lt (ht.trans_le hu)
  have h2:(B:ℤ)*b22 i<(A:ℤ)*tau22 u e:=by
    have h3:=Int.ofNat_lt.mpr h1
    push_cast [Nat.cast_sub (v.near.hp i hi).one_le] at h3
    exact h3
  have h3:=(v.near.rest hi).ub
  have h4:=mul_le_mul_of_nonneg_right (fs5 v.near.hx) (prod_pos (v.near.rest hi).pb).le
  have h5:=mul_le_mul_of_nonneg_left h3 (f5_pos v.near.hx).le
  have h6:=mul_lt_mul_of_pos_right h2 (mul_pos (Int.natCast_pos.mpr v.near.pr)
    (mul_pos (s5_pos v.near.hx) (prod_pos (v.near.rest hi).pb)))
  have h7:=mul_le_mul_of_nonneg_left (h4.trans h5)
    (show 0≤(A:ℤ)*tau22 u e*rad22 s by positivity)
  unfold c22 k22 w22
  rw [←mul_prod_erase s b22 hi,prod_mul_distrib,←mul_assoc _ (∏ z∈s.erase i,u22 e z)]
  apply mul_lt_mul_of_pos_right _ (prod_pos (v.near.rest hi).py)
  linarith only [h6,h7]


end

/-! ### Scale -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.floor24 (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    (hz:z24 s e x (tau22 u e) A B C≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) (hu:∀ i∈u,m≤ i)
    (hg:m*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    m ≤ ((s.card:ℤ)+u.card+2)*C*tau22 u e*d22 s e x := by
  have r:=v.near
  let tt:=tau22 u e
  have ht:0<(tt:ℤ):=Int.natCast_pos.mpr v.far.tau_pos
  have hpk:=mul_pos (mul_pos (Int.natCast_pos.mpr h.pa) ht) r.pk
  have hpc:=mul_nonneg (Int.natCast_nonneg B) r.pc.le
  have hpd:=mul_pos (mul_pos (Int.natCast_pos.mpr h.pc) ht) (r.pc.trans_le r.cLe)
  have hres:=v.res24_le h
  have hfar:=v.horizon h hm hu hg
  change 0≤res24 s e x tt A B C at hres
  change m*res24 s e x tt A B C ≤
    ((u.card:ℤ)+2)*C*tt*d22 s e x*∏ i∈s,y22 e i at hfar
  change z24 s e x tt A B C≠0 at hz
  change m≤((s.card:ℤ)+u.card+2)*C*tt*d22 s e x
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=r.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos r.py
  unfold res24 at hres hfar
  have h2:=mul_nonneg hpc (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z24 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show (A:ℤ)*tt*k22 s x*∏ i∈s,u22 e i+(B:ℤ)*c22 s x+1≤(C:ℤ)*tt*d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 hpk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) hpc
    have h5:∏ i∈s,y22 e i≤res24 s e x tt A B C+(A:ℤ)*tt*k22 s x * slope22 s (fun i=>w22 e i+1):=by
      unfold res24;linarith only [he,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    unfold res24 at hh
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=r.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 hpk.le
    have h8:=mul_le_mul_of_nonneg_left (show (A:ℤ)*tt*k22 s x*∏ i∈s,(w22 e i+1)≤(C:ℤ)*tt*d22 s e x*∏ i∈s,y22 e i
      by linarith only [hres,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8,hfar]
  · have he:=mul_le_mul_of_nonneg_right (show (C:ℤ)*tt*d22 s e x+1≤(A:ℤ)*tt*k22 s x*∏ i∈s,u22 e i+(B:ℤ)*c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) hpk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤(B:ℤ)*c22 s x*slope22 s (y22 e):=by
      linarith only [he,hres,h3,mul_le_mul_of_nonneg_left h4 hpc]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(r.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 hpc
    have h8:=mul_le_mul_of_nonneg_right (v.weightC h)
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8,mul_nonneg (show 0≤(u.card:ℤ)+2 by positivity) (mul_nonneg hpd.le h0.le)]


end

/-! ### Step -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.nozero24 (v:State23 s u e x)
    (h:Fit24 (num23 s u e x) A B C) (ht:Strict24 (num23 s u e x) A B C)
    (hw:s.Nonempty ∨ u.Nonempty) :
    z24 s e x (tau22 u e) A B C≠0:=by
  intro hz
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    have hh:=v.res24_lt h (Or.inl (hw.resolve_left (by simp)))
    simp only [res24,z24,prod_empty,mul_one] at hz hh
    linarith only [hz,hh]
  have r:=v.near
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=r.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf (mul_nonneg
    (show 0≤(A:ℤ)*tau22 u e by positivity) r.pk.le)
  have h2:=mul_le_mul_of_nonneg_left hl (mul_nonneg (Int.natCast_nonneg B) r.pc.le)
  have h3:=v.res24_le h
  have h6:=v.rise24 hs ht hz
  unfold res24 at h3
  unfold z24 at hz
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  rw [h5] at h1
  linarith only [h1,h2,h3,h4,h6]

def potential24 (L C x:ℕ) (s:Finset ℕ) := L*C*x*(tot22 s)^2

def breach24 (s u:Finset ℕ) (e:ℕ→ℕ) (V:ℕ) :=
  (∃ p∈s,p^(e p+1)≤V) ∨ (∃ p∈u,p≤V)

theorem State23.step24 (v:State23 s u e x)
    (h:Fit24 (num23 s u e x) A B C) (ht:Strict24 (num23 s u e x) A B C)
    (hw:s.Nonempty ∨ u.Nonempty) {L:ℕ}
    (hc:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    (hg:((potential24 L C x s:ℤ)+1)*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    breach24 s u e (potential24 L C x s) := by
  unfold breach24
  by_contra! hb
  obtain ⟨hl,hr⟩:=hb
  let m:=potential24 L C x s+1
  have hy:∀ i∈s,(m:ℤ)≤y22 e i:=by
    intro i hi
    unfold y22
    exact_mod_cast (show m≤ i^(e i+1) from hl i hi)
  have hu:∀ i∈u,(m:ℤ)≤ i:=by
    intro i hi
    exact_mod_cast (show m≤ i from hr i hi)
  have hgm:(m:ℤ)*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x):=by
    simpa [m] using hg
  have hh:=v.floor24 h (v.nozero24 h ht hw) (Int.natCast_nonneg m) hy hu hgm
  rw [v.near.d] at hh
  have hh':m≤(s.card+u.card+2)*C*tau22 u e*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    :=by exact_mod_cast hh
  rw [v.tau] at hc
  have hw:=Nat.mul_le_mul_right (C*x*(tot22 s)^2) hc
  unfold m potential24 at hh'
  linarith only [hh',hw]


end

/-! ### Phase -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Resonance23.large24 (v:Resonance23 p H t n) : p≤H :=
  Nat.le_of_dvd v.hpos v.div

theorem Resonance23.upper24 (v:Resonance23 p H t n) :
    (H:ℤ)*delta23 p n ≤ b22 p*P n := by
  have h0:=v.bp
  have ht:0<(t:ℤ):=by have:=v.far;omega
  have h1:(p:ℤ)≤b22 p*t:=by
    have hp:=v.pr.two_le
    have hd:=mul_le_mul_of_nonneg_left (show (2:ℤ)≤t by have:=v.far;omega) h0.le
    unfold b22 at *;linarith
  have h2:=mul_le_mul_of_nonneg_right h1 (mul_nonneg h0.le (s5_pos v.xpos).le)
  have h3:=mul_le_mul_of_nonneg_left (S_le_P n) (show 0≤b22 p*b22 p*t by positivity)
  have h4:delta23 p n=2*b22 p*P n-(p:ℤ)*F n:=by unfold delta23 b22 u23;ring
  have h5:=mul_pos (Int.natCast_pos.mpr v.pr.pos) (mul_pos ht (f5_pos v.xpos))
  apply le_of_mul_le_mul_left _ (mul_pos h0 ht)
  rw [h4]
  linarith only [h2,h3,h5,v.gap]

theorem Resonance23.approx24 (v:Resonance23 p H t n) :
    (p:ℤ)*u23 n≤3*P n := by
  have h0:b22 p≤(H:ℤ):=by unfold b22;have:=v.large24;omega
  have h1:=v.upper24.trans (mul_le_mul_of_nonneg_right h0 (p5_pos v.xpos).le)
  have h2:=le_of_mul_le_mul_left h1 (Int.natCast_pos.mpr v.hpos)
  unfold delta23 b22 u23 at *
  linarith only [h2]

theorem Resonance23.start24 (v:Resonance23 p H t n) :
    Fit24 n 1 0 1 ∧ Strict24 n 1 0 1 ∧
    (p:ℤ)*slack24 n 1 0 1≤4*(1:ℤ)*P n := by
  have h1:=v.U.1
  have h2:=v.approx24
  refine ⟨⟨by decide,by decide,by decide,?_⟩,by simp [Strict24],?_⟩
  · simpa [slack24,u23] using h1.le
  · unfold u23 at h2
    simp only [slack24,Nat.cast_one,Nat.cast_zero];linarith only [h2,p5_pos v.xpos]

theorem Resonance23.half24 (v:Resonance23 p H t n) :
    Fit24 n p 0 (p-1) ∧ Strict24 n p 0 (p-1) ∧
    (H:ℤ)*slack24 n p 0 (p-1)≤4*(↑(p-1):ℤ)*P n := by
  have h0:slack24 n p 0 (p-1)=delta23 p n:=by
    rw [slack24,Nat.cast_sub v.pr.one_le];unfold delta23 b22 u23
    push_cast;ring
  refine ⟨⟨v.pr.pos,Nat.zero_le _,Nat.sub_pos_of_lt v.pr.one_lt,by rw [h0];exact v.U.2.le⟩,
    (fun _ _ _=>by rw [zero_mul];exact v.pr.pos),?_⟩
  rw [h0,Nat.cast_sub v.pr.one_le,Nat.cast_one]
  apply v.upper24.trans
  have h:=v.bp
  unfold b22 at h ⊢
  linarith only [mul_pos h (p5_pos v.xpos)]

def coefA24 (p H t:ℕ) := p*t*((p-1)*H-1)
def coefB24 (p:ℕ) := p*(p-1)
def coefC24 (p H t:ℕ) := (p-1)^2*H*t

theorem Resonance23.cpos24 (v:Resonance23 p H t n) : 0<coefC24 p H t := by
  have h:=Nat.sub_pos_of_lt v.pr.one_lt
  have hu:=v.hpos
  have ht:0<t:=by have:=v.far;omega
  unfold coefC24;positivity

theorem Resonance23.scale24 (v:Resonance23 p H t n) : coefB24 p ≤ coefC24 p H t := by
  have hp:=Nat.sub_pos_of_lt v.pr.one_lt
  have ht:0<t:=by have:=v.far;omega
  have h1:=Nat.mul_le_mul_right (p-1) v.large24
  have h2:=Nat.le_mul_of_pos_right (H*(p-1)) (Nat.mul_pos hp ht)
  unfold coefB24 coefC24
  linarith only [h1,h2]

theorem Resonance23.noLoss24 (v:Resonance23 p H t n) :
    slack24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t)=0 := by
  have hp:=Nat.sub_pos_of_lt v.pr.one_lt
  have h1:1≤(p-1)*H:=Nat.mul_pos hp v.hpos
  unfold slack24 coefA24 coefB24 coefC24
  push_cast [Nat.cast_sub h1,Nat.cast_sub v.pr.one_le]
  have h:=v.eq
  unfold b22 at h
  linarith only [h]


end

/-! ### Full -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Resonance23.all_small24 (v:Resonance23 p H t n) {q:ℕ} (hq:q.Prime)
    (hd:q∣2*coefC24 p H t*n.divisors.card) : q≤H := by
  have ht:=v.tp
  have hh:=v.large24
  have h2:=v.pr.two_le
  have hc:n.divisors.card≤p-2:=by
    have h1:=Nat.mul_le_mul_right n.divisors.card v.far
    exact Nat.le_of_mul_le_mul_left (h1.trans v.small) (by decide:0<2)
  have hn:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  unfold coefC24 at hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · rcases hq.dvd_mul.mp hd with hd|hd
    · have:=Nat.le_of_dvd (by decide:0<2) hd;omega
    rcases hq.dvd_mul.mp hd with hd|hd
    · rcases hq.dvd_mul.mp hd with hd|hd
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.pr.one_lt) (hq.dvd_of_dvd_pow hd);omega
      · exact Nat.le_of_dvd v.hpos hd
    · have:=Nat.le_of_dvd (by have:=v.far;omega:0<t) hd;omega
  · have:=Nat.le_of_dvd hn hd;omega

theorem Resonance23.higher24 (v:Resonance23 p H t n) :
    coefB24 p*(H-1)<coefA24 p H t := by
  have h0:=v.large24
  have h1:=v.tp
  have h2:=v.far
  have h4:2≤p-1:=by omega
  have h5:1<(p-1)*H:=(show 1<p-1 by omega).trans_le (Nat.le_mul_of_pos_right _ v.hpos)
  have h7:(p-1)*(H-1)<(p-1)*H-1:=by rw [Nat.mul_sub,Nat.mul_one];omega
  have h8:=Nat.le_mul_of_pos_left ((p-1)*H-1) (by omega:0<t)
  unfold coefB24 coefA24
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (h7.trans_le h8) v.pr.pos

theorem Resonance23.final24 (v:Resonance23 p H t n) :
    Fit24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t) ∧
    Strict24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t) := by
  refine ⟨⟨lt_of_le_of_lt (Nat.zero_le _) v.higher24,v.scale24,v.cpos24,v.noLoss24.ge⟩,?_⟩
  intro q hq hd
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (v.all_small24 hq hd) 1)).trans_lt v.higher24


end

/-! ### Advance -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def coeff24 (p H t:ℕ) : ℕ→ℕ
  | 0 => coefC24 p H t
  | 1 => p-1
  | _ => 1

def cost24 : ℕ→ℕ
  | 0 => 1
  | 1 => 4
  | _ => 8

def bank24 (L p H t x:ℕ) (s:Finset ℕ) (i:ℕ) :=
  potential24 L (coeff24 p H t i) x s

theorem Resonance23.coeff24pos (r:Resonance23 p H t n) (i:ℕ) : 0<coeff24 p H t i:=by
  rcases i with _|(_|i)
  · exact r.cpos24
  · exact Nat.sub_pos_of_lt r.pr.one_lt
  · exact Nat.one_pos

theorem Resonance23.stage24 (r:Resonance23 p H t n) {L:ℕ}
    (h:H≤bank24 L p H t x s 1) :
    bank24 L p H t x s 0≤(bank24 L p H t x s 1)^4:=by
  let V:=bank24 L p H t x s 1
  have h1:p-1≤V:=(Nat.sub_le _ _).trans (r.large24.trans h)
  have h2:t≤V:=((show t≤p by have:=r.tp;omega).trans r.large24).trans h
  have h3:=Nat.mul_le_mul (Nat.mul_le_mul h1 h) h2
  have h4:=Nat.mul_le_mul_left V h3
  unfold V bank24 potential24 at *
  simp only [coeff24,coefC24] at *
  linarith only [h4]

theorem State23.advance24 (v:State23 s u e x)
    (r:Resonance23 p H t (num23 s u e x)) (hw:s.Nonempty ∨ u.Nonempty)
    {L:ℕ} (hc:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    {i:ℕ} (hi:i≤2) :
    breach24 s u e (bank24 L p H t x s i) ∨
    ∃ j< i, (bank24 L p H t x s j)^(cost24 j)≤(bank24 L p H t x s i)^(cost24 i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · left
    have hP:=p5_pos v.pos
    refine v.step24 r.final24.1 r.final24.2 hw hc ?_
    rw [r.noLoss24,mul_zero]; positivity
  · by_cases h:H≤bank24 L p H t x s 1
    · right
      exact ⟨0,by decide,by simpa only [cost24,pow_one] using r.stage24 h⟩
    left
    obtain ⟨ha,hb,hg⟩:=r.half24
    refine v.step24 ha hb hw hc (le_trans (mul_le_mul_of_nonneg_right ?_ ha.slack) hg)
    exact_mod_cast (show potential24 L (p-1) x s+1≤H from lt_of_not_ge h)
  by_cases h:p≤bank24 L p H t x s 2
  · right
    have h1:=Nat.mul_le_mul_left (bank24 L p H t x s 2) ((Nat.sub_le p 1).trans h)
    have h2:bank24 L p H t x s 1≤(bank24 L p H t x s 2)^2:=by
      unfold bank24 potential24 at *
      simp only [coeff24] at *
      linarith only [h1]
    refine ⟨1,by decide,?_⟩
    have h3:=Nat.pow_le_pow_left h2 4
    rw [←pow_mul] at h3
    exact h3
  left
  obtain ⟨ha,hb,hg⟩:=r.start24
  refine v.step24 ha hb hw hc ?_
  have h1:(potential24 L 1 x s:ℤ)+1≤p:=by
    exact_mod_cast (show potential24 L 1 x s+1≤p from lt_of_not_ge h)
  exact (mul_le_mul_of_nonneg_right h1 ha.slack).trans (by simpa using hg)


end

/-! ### Cascade -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.cascade24 (v:State23 s u e x)
    (r:Resonance23 p H t (num23 s u e x))
    {L:ℕ} (hc:0<L) (hd:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    {i:ℕ} (hi:i≤2) :
    num23 s u e x≤(bank24 L p H t x s i)^(cost24 i*(2^s.card*6^u.card)) := by
  generalize hk:s.card+2*u.card+i=k
  induction k using Nat.strong_induction_on generalizing s u x i with
  | h k ih =>
    let C:=L*coeff24 p H t i
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.advance24 r h hd hi with (⟨q,hp,hb⟩|⟨q,hp,hb⟩)|⟨j,hj,hb⟩
      · change _≤C*x*(tot22 s)^2 at hb
        have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨q,hp⟩
        have h2:(s.erase q).card+2*u.card+i<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase q).card+u.card+2)*(num23 (s.erase q) u e (q^e q*x)).divisors.card≤L:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card+2≤s.card+u.card+2))).trans hd
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact r) h3 hi rfl
        have h4:C*(q^e q*x)*(tot22 (s.erase q))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(q^e q*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp q hp).pos (Nat.le_succ (e q))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        rw [h1] at low
        change _≤(C*x*(tot22 s)^2)^(cost24 i*(2^s.card*6^u.card))
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_erase_of_mem hp]
        have hh:2^s.card=2^(s.card-1)*2:=by rw [←pow_succ,show s.card-1+1=s.card by omega]
        rw [hh];ring
      · change _≤C*x*(tot22 s)^2 at hb
        have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨q,hp⟩
        have h2:(insert q s).card+2*(u.erase q).card+i<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert q s).card+(u.erase q).card+2)*
            (num23 (insert q s) (u.erase q) e x).divisors.card≤L:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact r) h3 hi rfl
        have h4:C*x*(tot22 (insert q s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert q s)=(q-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le q 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        rw [h1] at low
        change _≤(C*x*(tot22 s)^2)^(cost24 i*(2^s.card*6^u.card))
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring

      · have hjk:s.card+2*u.card+j<k:=by omega
        have ht:=ih _ hjk v r hd (hj.le.trans hi) rfl
        rw [pow_mul] at ht ⊢
        exact ht.trans (Nat.pow_le_pow_left hb _)
    · push Not at h
      obtain ⟨hs,hu⟩:=h
      subst s;subst u
      have h1:0<C:=Nat.mul_pos hc (r.coeff24pos i)
      have h2:0<cost24 i:=by rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
      have h3:=Nat.le_mul_of_pos_left x h1
      have h4:=Nat.pow_le_pow_right (Nat.mul_pos h1 v.near.hx) h2
      rw [pow_one] at h4
      simpa [C,bank24,potential24,num23,size22,tot22] using h3.trans h4

theorem Resonance23.cascade24 (r:Resonance23 p H t n) :
    n≤(2*(n.primeFactors.card+2)*n.divisors.card)^(8*6^n.primeFactors.card) := by
  have v:State23 ∅ n.primeFactors n.factorization 1:=
    ⟨⟨by simp,by simp,by decide,by simp⟩,full22 n,by simp⟩
  have hi:num23 ∅ n.primeFactors n.factorization 1=n:=by
    simp only [num23,size22,prod_empty,mul_one,one_mul]
    exact (Nat.prod_primeFactors_pow_factorization r.xpos.ne').symm
  have h2:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,r.xpos.ne'⟩⟩
  have h3:=v.cascade24 (by rw [hi];exact r)
    (L:=2*(n.primeFactors.card+2)*n.divisors.card) (by positivity) (by simp [hi])
    (i:=2) (by decide)
  simpa [hi,bank24,potential24,coeff24,cost24,tot22] using h3


end

/-! ### Shrink -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem compress24 {j r:ℕ} (hn:0<n) (hr:n.primeFactors.card≤r) (hr1:1≤r)
    (hb:n^j≤(2*r*n.divisors.card)^(index23 r)) :
    n^(j-1)≤cap23 r := by
  by_cases hj:j=0
  · subst j;rw [Nat.zero_sub,pow_zero]
    unfold cap23 index23
    exact Nat.succ_le_of_lt (by positivity)
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hw:=(full22 n).weight hk
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [←(full22 n).tc,hu] at hw
  have h0:=(Nat.pow_le_pow_left (Nat.pow_le_pow_right hk hr) K)
  have h1:=hw.trans (Nat.mul_le_mul_right _ h0)
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [←pow_succ,show j-1+1=j by omega]
  rw [mul_pow (2*r)] at hb
  exact hb.trans ((Nat.mul_le_mul_left ((2*r)^K) h1).trans_eq (by rw [←mul_assoc,←mul_pow];rfl))

theorem Resonance23.eighth (v:Resonance23 p H t n) {r:ℕ} (hr:n.primeFactors.card+2≤r) :
    n^8≤cap23 r := by
  have h1:=Nat.pow_le_pow_left v.cascade24 9
  rw [←pow_mul] at h1
  have h2:8*6^n.primeFactors.card*9≤ index23 r:=by
    have h3:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
    rw [pow_add] at h3
    unfold index23;linarith only [h3]
  have h4:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  have h5:=Nat.pow_le_pow_right (by positivity:0<2*(n.primeFactors.card+2)*n.divisors.card) h2
  have h6:=Nat.pow_le_pow_left (Nat.mul_le_mul_right n.divisors.card (Nat.mul_le_mul_left 2 hr)) (index23 r)
  exact compress24 (j:=9) v.xpos (by omega) (by omega) ((h1.trans h5).trans h6)

theorem Resonance23.eight (v:Resonance23 p H t n) : 8≤n := by
  have h:=v.abundant
  by_contra! hn
  have h1:n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7:=by omega
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact (by decide : ¬_) h


end

/-! ### Special -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Special23.cost24 (v:Special23 n p)
    {z:ℕ} (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (r:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    x.primeFactors.card+2≤n.primeFactors.card := by
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have he:=support_pos v.mem
  have hv:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  let h:=n.factorization p
  have hh:n.primeFactors.card=(p^h*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

theorem Special23.local24 (v:Special23 n p)
    (r:Resonance23 p (n.factorization p+1) t x) : n.divisors.card≤x^4 := by
  obtain ⟨_,_,hs,hp,hh⟩:=r.values
  have hu:p≤4*x:=by omega
  have hw:n.factorization p+1≤8*x:=by omega
  have h0:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((Nat.sub_le p 2).trans hu)) hw
  have h1:=Nat.pow_le_pow_left r.eight 2
  have h2:=Nat.mul_le_mul_right (x^2) h1
  exact v.small.trans (h0.trans (by linarith only [h2]))

theorem Special23.square24 (v:Special23 n p) :
    n.divisors.card^2≤cap23 n.primeFactors.card := by
  obtain ⟨x,z,hz,hc,hn,r⟩:=v.exact
  have h1:=r.eighth (v.cost24 hz hc hn r)
  have h2:=Nat.pow_le_pow_left (v.local24 r) 2
  rw [←pow_mul] at h2
  exact h2.trans h1


end

/-! ### Tau -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def light24 (r:ℕ) := 2*r*(index23 r)^(2*r)

theorem light_tau24 (h:0<n) (hn:n≤cap23 n.primeFactors.card) :
    n.divisors.card≤light24 n.primeFactors.card := by
  let r:=n.primeFactors.card
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hw:=(full22 n).weight hk
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [←(full22 n).tc,hu] at hw
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  refine hw.trans ((Nat.mul_le_mul_left ((K^r)^K) hn).trans_eq ?_)
  change (K^r)^K * (2*r*K^r)^K=(2*r*K^(2*r))^K
  rw [←mul_pow,show 2*r=r+r by omega,pow_add]
  ring

theorem light_square24 {r:ℕ} (hr:3≤r) : (light24 r)^2≤cap23 r := by
  let K:=index23 r
  have h0:0<K:=by unfold K index23;positivity
  have h1:4≤K:=(show 4≤2*6^1 by decide).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega:1≤r)))
  have h2:light24 r≤(2*r*K^r)^2:=by
    unfold light24
    rw [show index23 r=K by rfl,mul_pow,←pow_mul,Nat.mul_comm r 2]
    exact Nat.mul_le_mul_right _ ((show 2*r=(2*r)^1 by simp).trans_le
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h3:=Nat.pow_le_pow_left h2 2
  rw [←pow_mul] at h3
  exact h3.trans (Nat.pow_le_pow_right (by positivity) h1)

theorem tau_square24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n.divisors.card^2≤cap23 n.primeFactors.card := by
  rcases dichotomy23 h ha hn with hl|⟨_,q,v,_⟩
  · exact (Nat.pow_le_pow_left (light_tau24 h hl) 2).trans (light_square24 (three_blocks6 h hn ha))
  · exact v.square24

/-- No excluded arithmetic branch. -/
theorem tau24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n.divisors.card ≤ 2^(24^n.primeFactors.card) := by
  have hu:=(tau_square24 h ha hn).trans (cap_bound23 (three_blocks6 h hn ha))
  rw [Nat.mul_comm 2, pow_mul] at hu
  exact (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp hu

theorem exponents24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (p:ℕ) (hp:p∈n.primeFactors) : n.factorization p+1≤2^(24^n.primeFactors.card) := by
  have hd:=dvd_prod_of_mem (fun j=>n.factorization j+1) hp
  rw [←Nat.card_divisors h.ne'] at hd
  have ht:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  exact (Nat.le_of_dvd ht hd).trans (tau24 h ha hn)


end

/-! ### Whole -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Block22.charge24 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hs:s.Nonempty) {L:ℕ} (hc:2*s.card*(size22 s e*x).divisors.card≤L) :
    ∃ q∈s,q≤L*x := by
  have w:State23 ∅ s e x:=⟨⟨by simp,by simp,v.hx,by simp⟩,v,by simp⟩
  have he:num23 ∅ s e x=size22 s e*x:=by simp [num23,size22,mul_comm]
  have h:a (num23 ∅ s e x)=(σ 1 (num23 ∅ s e x):ℤ):=by rwa [he]
  have hh:=w.strict h hs
  have hz:z23 ∅ e x (tau22 s e)≠0:=by
    simp only [res23,z23,prod_empty,mul_one] at hh ⊢;omega
  by_contra! hb
  have hu:∀ i∈s,(↑(L*x+1):ℤ)≤ i:=by
    intro i hi;exact_mod_cast (show L*x+1≤ i from hb i hi)
  have hl:=w.min h hz (Int.natCast_nonneg (L*x+1)) (by simp) hu
  rw [w.near.d] at hl
  have h1: L*x+1≤((∅:Finset ℕ).card+s.card)*tau22 s e*
    (2*x*(size22 ∅ e*x).divisors.card*(tot22 ∅)^2):=by exact_mod_cast hl
  rw [v.tau] at hc
  simp only [card_empty,zero_add,tot22,prod_empty,size22,one_mul] at h1
  linarith only [h1,Nat.mul_le_mul_right x hc]

theorem Block22.entire24 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    {L:ℕ} (hc:2*s.card*(size22 s e*x).divisors.card≤L) :
    L*(size22 s e*x)≤(L*x)^(tau22 s e) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s; simp [size22,tau22]
    obtain ⟨q,hq,hb⟩:=v.charge24 ha hs hc
    have h1:=cut22 hq e x
    have h2:2*(s.erase q).card*(size22 (s.erase q) e*(q^e q*x)).divisors.card≤L:=by
      rw [←h1,card_erase_of_mem hq]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans hc
    rw [h1] at ha ⊢
    have hh:=ih (s.erase q) (erase_ssubset hq) (v.split hq) ha h2
    have he:L*(q^e q*x)≤(L*x)^(e q+1):=by
      rw [pow_succ]
      exact (show L*(q^e q*x)=q^e q*(L*x) by ring).trans_le
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
    refine hh.trans ((Nat.pow_le_pow_left he _).trans_eq ?_)
    rw [←pow_mul,tau22,tau22,mul_prod_erase _ (fun i=>e i+1) hq]

theorem entire24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) :
    (2*n.primeFactors.card*n.divisors.card)*n≤
      (2*n.primeFactors.card*n.divisors.card)^n.divisors.card := by
  have he:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have hh:=(full22 n).entire24 (by rwa [he,mul_one])
    (L:=2*n.primeFactors.card*n.divisors.card) (by rw [he,mul_one])
  rwa [←(full22 n).tc,he,mul_one,mul_one] at hh


end

/-! ### Tower -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


/-- Every solution, including every power of two, admits an elementary
bound in its divisor count alone. -/
theorem divisor_height24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) :
    n≤n.divisors.card^(2*(n.divisors.card-1)) := by
  by_cases ht:n=1
  · subst n;simp
  have hr:0<n.primeFactors.card:=card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hd:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  let L:=2*n.primeFactors.card*n.divisors.card
  have hp:0<L:=by unfold L;positivity
  have hb:n≤L^(n.divisors.card-1):=by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [←pow_succ', show (n.divisors.card-1).succ=n.divisors.card by omega]
    exact entire24 h ha
  have hl:L≤n.divisors.card^2:=by
    unfold L;rw [sq]
    exact Nat.mul_le_mul_right _ ((first22 _).trans (tau_floor6 h))
  rw [pow_mul]
  exact hb.trans (Nat.pow_le_pow_left hl _)

def ceiling24 (r:ℕ) := 2^(2^(2*24^r))

theorem tower24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n≤ceiling24 n.primeFactors.card := by
  let W:=24^n.primeFactors.card
  have ht:n.divisors.card≤2^W:=tau24 h ha hn
  have h1:=(divisor_height24 h ha).trans (Nat.pow_le_pow_left ht _)
  rw [←pow_mul] at h1
  have h2:W*(2*(n.divisors.card-1))≤2^(2*W):=by
    rw [two_mul W,pow_add,←mul_assoc,mul_comm W 2]
    exact Nat.mul_le_mul (first22 W) ((Nat.sub_le _ _).trans ht)
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

theorem ceiling24_mono {i j:ℕ} (h:i≤j) : ceiling24 i≤ceiling24 j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))

theorem bounded24 {r:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤r) : n≤ceiling24 r :=
  (tower24 h ha hn).trans (ceiling24_mono hr)

/-- Exact finite reduction, not a claim that the remaining set is empty. -/
theorem finite24 (r:ℕ) :
    (∀ n:ℕ, 0<n → n.primeFactors.card≤r →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) ↔
    (∀ n:ℕ, 0<n → n.primeFactors.card≤r → n≤ceiling24 r →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) := by
  constructor
  · exact fun hv n h hr _=>hv n h hr
  · intro hv n h hr
    refine ⟨fun ha=>?_,sufficiency⟩
    by_contra hn
    exact hn ((hv n h hr (bounded24 h ha hn hr)).mp ha)


end


/-! ## Restricting the final block of the exceptional branch.
Self-contained file. Does not settle the unrestricted conjecture.
Key statements: Tip25.square, Tip25.cube, Tip25.light, Special23.shape25,
Resonance23.oddExponent25, giants25, four25, odd_four25.
-/

/-! ### Linear -/
section
set_option maxHeartbeats 3200000


variable {p e x t:ℕ}

def Y25 (p e:ℕ) : ℤ := (p:ℤ)^(e+1)
def J25 (p e:ℕ) : ℤ := b22 p*((e:ℤ)+1)-1
def E25 (p e x t:ℕ) := gap23 (p^e*x) t

theorem Resonance23.linear25 (v:Resonance23 p (e+1) t x) :
    b22 p^2*F (p^e*x)=(Y25 p e*J25 p e+1)*F x ∧
    b22 p*S (p^e*x)=(Y25 p e-1)*S x := by
  rw [F_mul (v.cop.pow_left e),S_mul (v.cop.pow_left e),←mul_assoc,←mul_assoc (b22 p)]
  unfold Y25 J25 b22
  rw [F_exact21 v.pr,S_geom v.pr]
  exact ⟨rfl,rfl⟩

theorem Resonance23.const25 (v:Resonance23 p (e+1) t x) :
    b22 p^2*E25 p e x t=b22 p*S x-(t:ℤ)*F x := by
  obtain ⟨h1,h2⟩:=v.linear25
  have h3:=v.eq
  push_cast at h3
  have h4:=congrArg (fun z:ℤ=>(p:ℤ)^e*z) h3
  have hf:=congrArg (fun z:ℤ=>(t:ℤ)*z) h1
  have hs:=congrArg (fun z:ℤ=>b22 p*z) h2
  unfold Y25 at hf hs
  unfold J25 at hf
  rw [pow_succ (p:ℤ) e] at hf hs
  unfold E25 gap23
  rw [P_mul (v.cop.pow_left e),P_pp v.pr]
  linarith only [h4,hf,hs]

theorem Resonance23.est25 (v:Resonance23 p (e+1) t x) :
    0<E25 p e x t ∧ b22 p*E25 p e x t<S x ∧ E25 p e x t<S x := by
  have he:=v.const25
  have hp:=v.bp
  have h1:=pos_of_mul_pos_right (he.trans_gt (sub_pos.mpr v.slope)) (sq_nonneg (b22 p))
  have h2:b22 p*E25 p e x t<S x:=by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he,mul_pos (show 0<(t:ℤ) by have:=v.far;omega) (f5_pos v.xpos)]
  exact ⟨h1,h2,(le_mul_of_one_le_left h1.le (by omega)).trans_lt h2⟩

theorem Resonance23.floor25 (v:Resonance23 p (e+1) t x) :
    Y25 p e*S x ≤ F (p^e*x) ∧ S x ≤ S (p^e*x) := by
  rw [F_mul (v.cop.pow_left e),S_mul (v.cop.pow_left e)]
  have hpos:=Nat.pow_pos v.pr.pos (n:=e)
  have hw:=P_le_F hpos
  rw [P_pp v.pr] at hw
  have h1:Y25 p e≤F (p^e):=by
    rw [Y25,pow_succ]
    exact (mul_le_mul_of_nonneg_left (by have:=v.large24;omega) (by positivity)).trans hw
  exact ⟨mul_le_mul h1 (fs5 v.xpos) (s5_pos v.xpos).le (f5_pos hpos).le,
     le_mul_of_one_le_left (s5_pos v.xpos).le (show 1≤S (p^e) by have:=s5_pos hpos;omega)⟩


end

/-! ### Tip -/
section
set_option maxHeartbeats 3200000


/-- Here b+1 is the exponent of the remaining prime q. -/
structure Tip25 (p e x q b:ℕ) : Prop where
  v:Resonance23 p (e+1) (b+2) x
  hq:q.Prime
  cop:(p^e*x).Coprime (q^(b+1))
  eq:a (p^e*x*q^(b+1))=(σ 1 (p^e*x*q^(b+1)):ℤ)

variable {p e x q b:ℕ}

theorem Tip25.pos (w:Tip25 p e x q b) : 1<p^e*x :=
  w.v.low.2.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos w.v.pr.pos))

theorem Tip25.tail (w:Tip25 p e x q b) :
    (q:ℤ)^(b+1)*E25 p e x (b+2)=F (p^e*x)*F (q^b)+S (p^e*x)*S (q^b) := by
  have h:=gap_eq23 (show 0<p^e*x by have:=w.pos;omega) (Nat.pow_pos w.hq.pos)
    w.cop w.eq (show (q^(b+1)).divisors.card=b+2 by
      rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow w.hq])
  rw [Nat.cast_pow,F_step w.hq,S_step w.hq,add_sub_cancel_right,add_sub_cancel_right] at h
  exact h

theorem Tip25.first (w:Tip25 p e x q b) :
    F (p^e*x)+S (p^e*x)≤q*E25 p e x (b+2) := by
  have h:=w.tail
  rw [pow_succ, mul_assoc] at h
  have hx:0<p^e*x:=by have:=w.pos;omega
  have h0:=Nat.pow_pos w.hq.pos (n:=b)
  have hq:=(sigma_base6 h0)
  rw [Nat.cast_pow] at hq
  apply le_of_mul_le_mul_left _ (show 0<(q:ℤ)^b by exact_mod_cast h0)
  rw [h,mul_add,mul_comm _ (F _),mul_comm _ (S _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq.trans (fs5 h0)) (f5_pos hx).le)
    (mul_le_mul_of_nonneg_left hq (s5_pos hx).le)

theorem Tip25.big (w:Tip25 p e x q b) : Y25 p e < q := by
  have hv:=w.v
  obtain ⟨_,_,h3⟩:=hv.est25
  have h2:=mul_lt_mul_of_pos_left h3 (Int.natCast_pos.mpr w.hq.pos)
  apply lt_of_mul_lt_mul_right _ (s5_pos hv.xpos).le
  exact hv.floor25.1.trans_lt ((le_add_of_nonneg_right
    (s5_pos (show 0<p^e*x by have:=w.pos;omega)).le).trans_lt (w.first.trans_lt h2))

theorem Tip25.upper (w:Tip25 p e x q b) :
    (q:ℤ)^(b+1)≤q*S (p^e*x) := by
  have hg:=(w.cop.symm.of_dvd_left (dvd_pow_self q (Nat.succ_pos b).ne'))
  have ha:=w.eq
  rw [mul_comm (p^e*x)] at ha
  have h:=nonzero_single21 w.hq w.pos hg (Nat.succ_pos b) ha
  have h1:=w.first.trans (mul_le_mul_of_nonneg_left (w.v.est25.2.2.le.trans w.v.floor25.2)
     (Int.natCast_nonneg q))
  have hf:=f5_pos (show 0<p^e*x by have:=w.pos;omega)
  have hs:=s5_pos (show 0<p^e*x by have:=w.pos;omega)
  exact h.trans (abs_le.mpr (by unfold axisC20;constructor <;> linarith only [h1,hf,hs]))


end

/-! ### Elim -/
section
set_option maxHeartbeats 3200000


/-- Clear the square tail with the auxiliary integer L, rather than
estimating q by the height of every other prime-power block. -/
theorem affine_elimination25 {Y J y E F₀ S₀ A B q:ℤ}
    (hY:0<Y) (hy:0<y) (hE:0<E) (hF:0<F₀) (hA:0<A) (hB:0<B) (hq:0<q)
    (h0:y^2*E=y*S₀-3*F₀) (h1:y^2*A=(Y*J+1)*F₀) (h2:y*B=(Y-1)*S₀)
    (h3:q^2*E=A*(2*q+1)+B*(q+1)) :
    Y≤2*E*y*S₀ ∧ q*E≤2*A+B+E := by
  let L:=q*E-(2*A+B)
  have h4:q*L=A+B:=by unfold L;linarith only [h3]
  have hl:0<L:=pos_of_mul_pos_right (h4.trans_gt (add_pos hA hB)) hq.le
  have hle:L<E:=by
    apply lt_of_mul_lt_mul_left _ hq.le
    have hw:q*E=L+(2*A+B):=by unfold L;ring
    linarith only [h4,hw,hA,hl]
  refine ⟨?_,by unfold L at hle;omega⟩
  let c:=2*F₀-y*S₀
  let d:=F₀-y*S₀
  let R:=L*c+y^2*L^2-E*d
  let M:=E*(J*F₀+y*S₀)-L*(2*J*F₀+y*S₀)
  have h5:E*(A+B)=L*(2*A+B)+L^2:=by
    rw [←h4];unfold L;ring
  have h6:M*Y=R:=by
    unfold M R c d
    linarith only [congrArg (fun z:ℤ=>y^2*z) h5,
       congrArg (fun z:ℤ=>(E-2*L)*z) h1,congrArg (fun z:ℤ=>(E-L)*y*z) h2]
  have h7:c<0:=by
    unfold c;linarith only [h0,hF,mul_pos (sq_pos_of_pos hy) hE]
  have h8:0<R:=by
    have ha:=mul_lt_mul_of_neg_right hle h7
    have hcd:d<c:=by unfold d c;omega
    have hb:=mul_lt_mul_of_pos_left hcd hE
    unfold R;linarith only [ha,hb,mul_nonneg (sq_nonneg y) (sq_nonneg L)]
  have h9:1≤M:=by have:=pos_of_mul_pos_left (h6.trans_gt h8) hY.le;omega
  refine ((le_mul_of_one_le_left hY.le h9).trans_eq h6).trans ?_
  have h10:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hle.le 2) (sq_nonneg y)
  have h11:=mul_neg_of_pos_of_neg hl h7
  unfold R d
  linarith only [h11,h10,congrArg (fun z:ℤ=>E*z) h0,mul_pos hE hF]


end

/-! ### Square -/
section
set_option maxHeartbeats 3200000


variable {p e x q:ℕ}

theorem Tip25.eliminate (w:Tip25 p e x q 1) :
    Y25 p e≤2*E25 p e x 3*b22 p*S x ∧
    (q:ℤ)*E25 p e x 3≤6*P (p^e*x) := by
  have h0:=w.v.const25
  norm_num at h0
  have h:=w.tail
  have h1:F (q^1)=2*q+1:=by
    rw [show 1=0+1 by decide,F_step w.hq 0,P_pp w.hq]
    norm_num [show F 1=1 by norm_num [F,P]];ring
  have h2:S (q^1)=(q:ℤ)+1:=by
    rw [show 1=0+1 by decide,S_step w.hq 0]
    norm_num [show S 1=1 by simp [S]];ring
  rw [h1,h2] at h
  have hx:0<p^e*x:=by have:=w.pos;omega
  have hY:0<Y25 p e:=pow_pos (Int.natCast_pos.mpr w.v.pr.pos) _
  have he:0<E25 p e x 3:=w.v.est25.1
  obtain ⟨hy,hq⟩:=affine_elimination25 hY w.v.bp he (f5_pos w.v.xpos)
    (f5_pos hx) (s5_pos hx) (Int.natCast_pos.mpr w.hq.pos)
    h0 w.v.linear25.1 w.v.linear25.2 h
  refine ⟨hy,?_⟩
  have hb:E25 p e x 3<S (p^e*x):=w.v.est25.2.2.trans_le w.v.floor25.2
  have hw:F (p^e*x)≤2*P (p^e*x):=by
    unfold E25 gap23 at he
    norm_num at he
    linarith only [he,s5_pos hx]
  linarith only [hq,hb,hw,S_le_P (p^e*x)]

theorem Tip25.square (w:Tip25 p e x q 1) :
    p^(e+1)≤32*x^2 ∧ q≤48*(e+1)*x.divisors.card*x^2 := by
  obtain ⟨h1,h2⟩:=w.eliminate
  obtain ⟨he,hb,_⟩:=w.v.est25
  have hs:=w.v.values.2.2.1
  have hf:=s5_pos w.v.xpos
  have hp:=Int.natCast_pos.mpr w.v.pr.pos
  have h3:Y25 p e≤2*(S x)^2:=by
    linarith only [h1,mul_le_mul_of_nonneg_right hb.le hf.le]
  constructor
  · have h4:Y25 p e≤32*(x:ℤ)^2:=by
      linarith only [h3,pow_le_pow_left₀ hf.le hs.le 2]
    unfold Y25 at h4
    exact_mod_cast h4
  have h5:(p:ℤ)^e≤8*E25 p e x 3*x:=by
    apply le_of_mul_le_mul_right _ hp
    rw [Y25,pow_succ,b22] at h1
    have hh:=mul_le_mul_of_nonneg_left hs.le (mul_pos he hp).le
    linarith only [h1,hh,mul_pos he hf]
  have hh:=(mul_le_mul_of_nonneg_right h5
     (show 0≤((e:ℤ)+1)*P x by have:=p5_pos w.v.xpos;positivity))
  rw [P_mul (w.v.cop.pow_left e),P_pp w.v.pr] at h2
  have hq:(q:ℤ)≤48*((e:ℤ)+1)*x.divisors.card*(x:ℤ)^2:=by
    apply le_of_mul_le_mul_right _ he
    unfold P at h2 hh
    linarith only [h2,hh]
  exact_mod_cast hq


end

/-! ### Cube -/
section
set_option maxHeartbeats 3200000


variable {p e x q b:ℕ}

theorem Tip25.cube (w:Tip25 p e x q b) (hb:2≤b) :
    p^(e+1)≤4*x ∧ q^(b+1)≤(4*x)^4 := by
  have hq:=Int.natCast_pos.mpr w.hq.pos
  have hY:0<Y25 p e:=pow_pos (Int.natCast_pos.mpr w.v.pr.pos) _
  have hs:=s5_pos w.v.xpos
  have hh:=w.upper
  have h1:(q:ℤ)^b≤S (p^e*x):=by
    rw [pow_succ,mul_comm] at hh
    exact le_of_mul_le_mul_left hh hq
  have h2:(q:ℤ)^2≤S (p^e*x):=
    (pow_le_pow_right₀ (show (1:ℤ)≤q by omega) hb).trans h1
  have h3:S (p^e*x)≤Y25 p e*S x:=by
    have hs':=s5_pos (show 0<p^e*x by have:=w.pos;omega)
    have h0:=w.v.bp
    have h4:=le_mul_of_one_le_left hs'.le (show 1≤b22 p by omega)
    rw [w.v.linear25.2] at h4
    linarith only [h4,hs]
  have h5:Y25 p e≤S x:=by
    apply le_of_mul_le_mul_left _ hY
    rw [←sq]
    exact (pow_le_pow_left₀ hY.le w.big.le 2).trans (h2.trans h3)
  have h6:=w.v.values.2.2.1.le
  have h7:=h5.trans h6
  have h8:=mul_le_mul h7 h6 hs.le (show 0≤4*(x:ℤ) by positivity)
  have h9:=h3.trans h8
  have h10:(q:ℤ)≤4*x*(4*x:ℤ):=by
    have h11:=(h2.trans h9)
    exact (show (q:ℤ)≤(q:ℤ)^2 by nlinarith only [hq]).trans h11
  have hu:(q:ℤ)^(b+1)≤(4*(x:ℤ))^4:=by
    exact hh.trans ((mul_le_mul h10 h9 (h1.trans' (by positivity)) (by positivity)).trans_eq (by ring))
  unfold Y25 at h7
  exact ⟨by exact_mod_cast h7,by exact_mod_cast hu⟩


end

/-! ### Cost -/
section
set_option maxHeartbeats 3200000


variable {p e x q b H t:ℕ}

theorem Resonance23.six25 (v:Resonance23 p H t x) : 6≤p ∧ x.divisors.card≤p-2 := by
  have hw:4≤x.divisors.card:=(show 2^2≤2^x.primeFactors.card from
    Nat.pow_le_pow_right (by decide) v.support).trans (tau_floor6 v.xpos)
  have h1:=(Nat.mul_le_mul_right _ v.far).trans v.small
  omega

theorem Tip25.cost2 (w:Tip25 p e x q 1) :
    p^e*x*q^2≤442368*x^8 := by
  obtain ⟨hp,hx⟩:=w.v.six25
  obtain ⟨h1,h2⟩:=w.square
  have h3:=w.v.large24
  have h4:(e+1)^3≤6*x:=by
    apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
    rw [←pow_mul]
    refine (Nat.pow_le_pow_right (Nat.succ_pos _) hp).trans ?_
    exact ((exchange21 (by omega) h3).trans h1).trans (by rw [mul_pow];gcongr;decide)
  have h5:x.divisors.card^2≤p*(e+1):=by
    rw [sq];exact Nat.mul_le_mul (by omega) (by omega)
  have h6:=Nat.mul_le_mul_left (p^e) h5
  rw [←mul_assoc,←pow_succ] at h6
  have h7:=h6.trans (Nat.mul_le_mul_right (e+1) h1)
  calc
    p^e*x*q^2 ≤ p^e*x*(48*(e+1)*x.divisors.card*x^2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = 2304*(p^e*x.divisors.card^2)*(e+1)^2*x^5 := by ring
    _ ≤ 2304*(32*x^2*(e+1))*(e+1)^2*x^5 := by gcongr
    _ = 73728*(e+1)^3*x^7 := by ring
    _ ≤ 73728*(6*x)*x^7 := by gcongr
    _ = 442368*x^8 := by ring


end

/-! ### Reserve -/
section
set_option maxHeartbeats 3200000


variable {p H t x r:ℕ}

theorem Resonance23.reserve25 (v:Resonance23 p H t x) (hr:x.primeFactors.card+2≤r) :
    442368*x^8≤cap23 r := by
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hr0:=v.support
  have hk1:2592≤K:=Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (show 0<6 by decide) (by omega:4≤r))
  have h1:=Nat.pow_le_pow_left v.cascade24 9
  rw [←pow_mul] at h1
  have h2:8*6^x.primeFactors.card*9≤K:=by
    have h3:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
    rw [pow_add] at h3
    unfold K index23;linarith only [h3]
  have h4:0<x.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  have h5:=Nat.pow_le_pow_right (by positivity:0<2*(x.primeFactors.card+2)*x.divisors.card) h2
  have h6:=Nat.pow_le_pow_left (Nat.mul_le_mul_right x.divisors.card (Nat.mul_le_mul_left 2 hr)) K
  have h7:=(h1.trans h5).trans h6
  have hw:=(full22 x).weight hk
  have hu:size22 x.primeFactors x.factorization=x:=
    (Nat.prod_primeFactors_pow_factorization v.xpos.ne').symm
  rw [←(full22 x).tc,hu] at hw
  rw [mul_pow] at h7
  have h8:x^8≤(2*r*K^x.primeFactors.card)^K:=by
    apply Nat.le_of_mul_le_mul_right _ v.xpos
    rw [←pow_succ]
    exact h7.trans ((Nat.mul_le_mul_left _ hw).trans_eq (by rw [←mul_assoc,←mul_pow]))
  have hb:442368≤(K^2)^K:=by
    have hk2:442368≤K^2:=(by decide:442368≤2592^2).trans (Nat.pow_le_pow_left hk1 2)
    exact hk2.trans (Nat.le_self_pow (by omega) _)
  have h9:=Nat.mul_le_mul hb h8
  rw [←mul_pow,show K^2 * (2*r*K^x.primeFactors.card) = 2*r*K^(x.primeFactors.card+2)
    by rw [pow_add];ring] at h9
  exact h9.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk hr)) K)


end

/-! ### Point -/
section
set_option maxHeartbeats 3200000


variable {n p e x q b r z:ℕ}

theorem Tip25.cost3 (w:Tip25 p e x q b) (hb:2≤b) :
    p^e*x*q^(b+1)≤1024*x^6 := by
  obtain ⟨h1,h2⟩:=w.cube hb
  have h3:=(Nat.pow_le_pow_right w.v.pr.pos (Nat.le_succ e)).trans h1
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right x h3) h2).trans_eq (by ring)

theorem Tip25.light (w:Tip25 p e x q b) (hb:0<b)
    (hr:x.primeFactors.card+2≤r) :
    p^e*x*q^(b+1)≤cap23 r := by
  refine le_trans ?_ (w.v.reserve25 hr)
  by_cases h:b=1
  · subst b;exact w.cost2
  exact (w.cost3 (by omega)).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right w.v.xpos (by decide)))

theorem Special23.shape25 (v:Special23 n p) (ha:a n=(σ 1 n:ℤ))
    (hg:cap23 n.primeFactors.card<n)
    (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (d:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    2≤z.primeFactors.card ∨
    (z.Prime ∧ Tip25 p (n.factorization p) x z 0) := by
  by_cases h:2≤z.primeFactors.card
  · exact Or.inl h
  obtain ⟨q,b,hq,he⟩:=one_block6 hz (by omega)
  have hr:=v.cost24 hz hc hn d
  subst z
  rw [←ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq] at d
  have heq:a (p^n.factorization p*x*q^(b+1))=(σ 1 (p^n.factorization p*x*q^(b+1)):ℤ):=
    by rw [←hn];exact ha
  have w:Tip25 p (n.factorization p) x q b:=⟨d,hq,hc,heq⟩
  have h0:b=0:=by
    by_contra h0
    exact hg.not_ge (hn.trans_le (w.light (Nat.pos_of_ne_zero h0) hr))
  subst b;rw [pow_one];exact Or.inr ⟨hq,w⟩

theorem Special23.parts25 (v:Special23 n p)
    (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (r:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    n.primeFactors.card=x.primeFactors.card+z.primeFactors.card+1 := by
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have he:=support_pos v.mem
  let h:=n.factorization p
  have hh:n.primeFactors.card=(p^h*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega


end

/-! ### Double -/
section
set_option maxHeartbeats 3200000


variable {p e:ℕ}

theorem F_double25 (hp:p.Prime) (a:ℕ) :
    F (p^(2*a+1))=(1+(p:ℤ)^(a+1))*F (p^a)+
      ((a:ℤ)+1)*(p:ℤ)^(a+1)*S (p^a) := by
  have h0:0<(p:ℤ)-1:=by have:=hp.two_le;omega
  apply mul_left_cancel₀ (sq_pos_of_pos h0).ne'
  have h1:=F_exact21 hp (2*a+1)
  rw [show 2*a+1+1=(a+1)+(a+1) by omega,pow_add (p:ℤ)] at h1
  push_cast at h1
  have h2:=congrArg (fun z:ℤ=>(1+(p:ℤ)^(a+1))*z) (F_exact21 hp a)
  have h3:=congrArg (fun z:ℤ=>((a:ℤ)+1)*(p:ℤ)^(a+1)*((p:ℤ)-1)*z) (S_geom hp a)
  linarith only [h1,h2,h3]

theorem odd_square25 {u:ℤ} (hu:Odd u) : ∃ m:ℤ,1+u^2=2*m ∧ Odd m := by
  obtain ⟨a,ha⟩:=hu
  exact ⟨2*(a^2+a)+1,by rw [ha];ring,⟨a^2+a,rfl⟩⟩

theorem odd_gain25 (hp:p.Prime) (ho:Odd p) (he:Odd e) :
    ∃ c m:ℤ, 0<c ∧ Odd m ∧ F (p^e)=c*m ∧ 2*c∣S (p^e) ∧ 2*c∣((e:ℤ)+1) := by
  have hop:Odd (p:ℤ):=by rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    obtain ⟨a,rfl⟩:=he
    rcases Nat.even_or_odd a with ha|ha
    · have hf:= (F_mod_two hp ho a).2
      have hs:= S_odd_power hp ho a
      refine ⟨1,F (p^(2*a+1)),by decide,?_,by ring,?_,?_⟩
      · rw [Int.odd_iff,Nat.even_iff] at *
        omega
      · rw [mul_one];exact even_iff_two_dvd.mp hs
      · omega
    obtain ⟨c,m,hc,hm,hf,hs,he⟩:=ih a (by omega) ha
    obtain ⟨t,ht⟩:=ha
    obtain ⟨z,hz,hzo⟩:=odd_square25 (hop.pow : Odd ((p:ℤ)^(t+1)))
    rw [←pow_mul,show (t+1)*2=a+1 by omega] at hz
    have h1:S (p^(2*a+1))=(1+(p:ℤ)^(a+1))*S (p^a):=by
      rw [show 2*a+1=a+a+1 by omega,S_block hp];ring
    obtain ⟨d,hd⟩:=hs
    obtain ⟨g,hg⟩:=he
    refine ⟨2*c,z*m+((a:ℤ)+1)*(p:ℤ)^(a+1)*d,by positivity,
      (hzo.mul hm).add_even ((show Even ((a:ℤ)+1) from ⟨(t:ℤ)+1,by omega⟩).mul_right _ |>.mul_right _),?_,?_,?_⟩
    · rw [F_double25 hp,hz,hf,hd];ring
    · exact ⟨z*d,by rw [h1,hz,hd];ring⟩
    · exact ⟨g,by push_cast;linarith only [hg]⟩


end

/-! ### Parity -/
section
set_option maxHeartbeats 3200000


variable {p H x ℓ a:ℕ}

theorem odd_binary25 (k:ℕ) : Odd (F (2^k)) := by
  rw [F_two,pow_succ]
  exact ⟨(k:ℤ)*2^k,by ring⟩

theorem Resonance23.parity25 (v:Resonance23 p H 2 x) {c m:ℤ}
    (hc:0<c) (hm:Odd m) (hf:F x=c*m) (hs:2*c∣S x) (ht:2*c∣P x) : False := by
  have hop:Odd (p:ℤ):=by
    have ho:=odds17 v.pr (by have:=v.six25;omega)
    rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  have hy:Even (b22 p):=by
    obtain ⟨u,hu⟩:=hop;exact ⟨u,by unfold b22;rw [hu];ring⟩
  obtain ⟨d,hd⟩:=hs
  obtain ⟨b,hb⟩:=ht
  have h0:=v.eq
  rw [hf,hd,hb] at h0
  norm_num at h0
  have h1:(p:ℤ)*(b22 p*H-1)*m=4*b*b22 p^2*H-p*b22 p*d:=by
    apply mul_left_cancel₀ hc.ne'
    linarith only [h0]
  have h2:Odd (b22 p*H-1):=by
    obtain ⟨u,hu⟩:=hy
    exact ⟨u*H-1,by rw [hu];ring⟩
  have h3:=Int.odd_iff.mp ((hop.mul h2).mul hm)
  rw [h1] at h3
  obtain ⟨u,hu⟩:=hy
  have h4:4*b*b22 p^2*H-p*b22 p*d=2*(2*b*b22 p^2*H-p*u*d):=by rw [hu];ring
  rw [h4] at h3
  omega

theorem Resonance23.oddExponent25 {k:ℕ}
    (v:Resonance23 p H 2 (2^k*ℓ^a)) (hl:ℓ.Prime) (ho:Odd ℓ) : Even a := by
  rcases Nat.even_or_odd a with h|h
  · exact h
  obtain ⟨c,m,hc,hm,hf,hs,ht⟩:=odd_gain25 hl ho h
  have hcp:=(Nat.coprime_two_left.mpr (ho.pow (n:=a))).pow_left k
  apply (v.parity25 hc ((odd_binary25 k).mul hm) ?_ ?_ ?_).elim
  · rw [F_mul hcp,hf];ring
  · rw [S_mul hcp];exact dvd_mul_of_dvd_right hs _
  · rw [P_mul hcp,P_pp hl];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht _) _


end

/-! ### Core -/
section
set_option maxHeartbeats 3200000


variable {p H t x:ℕ}

theorem two_prime_parts25 {m:ℕ} (h:m.primeFactors.card=2) :
    ∃ u v a b:ℕ, u.Prime ∧ v.Prime ∧ u<v ∧ m=u^(a+1)*v^(b+1) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at h
  | one => simp at h
  | prime_pow p e hp he => rw [Nat.primeFactors_prime_pow he.ne' hp,card_singleton] at h;omega
  | coprime x y hx hy hc _ _ =>
    rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : y≠0),
        Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
    have h0:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have h1:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨u,a,hu,rfl⟩ := one_block6 hx (by omega)
    obtain ⟨v,b,hv,rfl⟩ := one_block6 hy (by omega)
    have hnep : u≠v:= by
      intro he
      subst v
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show u ∈ (u^(a+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
    rcases lt_or_gt_of_ne hnep with hn|hn
    · exact ⟨u,v,a,b,hu,hv,hn,rfl⟩
    · exact ⟨v,u,b,a,hv,hu,hn,mul_comm _ _⟩

theorem Resonance23.core25 (w:Resonance23 p H t x) (h:x.primeFactors.card=2) :
    ∃ k ℓ a:ℕ, 0<k ∧ 0<a ∧ ℓ.Prime ∧ Odd ℓ ∧ x=2^k*ℓ^a := by
  obtain ⟨u,v,k,b,hu,hv,h0,he⟩:=two_prime_parts25 h
  have ho:=hv.odd_of_ne_two (by have:=hu.two_le;omega)
  have h1:u=2:=by
    by_contra h1
    have hh:=odd_two_prime_strict hu hv (hu.odd_of_ne_two h1) ho h0 k b
    rw [←he] at hh
    exact w.low.1.not_ge hh.le
  subst u
  exact ⟨k+1,v,b+1,Nat.succ_pos _,Nat.succ_pos _,hv,ho,he⟩

theorem Resonance23.evenCore25 (w:Resonance23 p H 2 x) (h:x.primeFactors.card=2) :
    ∃ k ℓ a:ℕ, 0<k ∧ 0<a ∧ ℓ.Prime ∧ Odd ℓ ∧ x=2^k*ℓ^(2*a) := by
  obtain ⟨k,ℓ,b,hk,hb,hl,ho,he⟩:=w.core25 h
  subst x
  obtain ⟨a,ha⟩:=w.oddExponent25 hl ho
  exact ⟨k,ℓ,a,hk,by omega,hl,ho,by rw [show b=2*a by omega]⟩


end

/-! ### Giants -/
section
set_option maxHeartbeats 3200000


variable {n p e x q:ℕ}

theorem Tip25.simple (w:Tip25 p e x q 0) :
    p^(e+1)<q ∧ (q:ℤ)*E25 p e x 2=F (p^e*x)+S (p^e*x) := by
  have h:=w.big
  unfold Y25 at h
  refine ⟨by exact_mod_cast h,?_⟩
  have hh:=w.tail
  norm_num [show F 1=1 by norm_num [F,P],show S 1=1 by simp [S]] at hh
  exact hh

theorem giants25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p x z:ℕ, Special23 n p ∧ 1<z ∧ (p^n.factorization p*x).Coprime z ∧
      n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x ∧
      n.primeFactors.card=x.primeFactors.card+z.primeFactors.card+1 ∧
      (2≤z.primeFactors.card ∨ (z.Prime ∧ p^(n.factorization p+1)<z ∧
        (z:ℤ)*E25 p (n.factorization p) x 2=F (p^n.factorization p*x)+S (p^n.factorization p*x))) := by
  obtain ⟨_,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  obtain ⟨x,z,hz,hc,he,r⟩:=v.exact
  refine ⟨p,x,z,v,hz,hc,he,r,v.parts25 hz hc he r,?_⟩
  rcases v.shape25 ha hg hz hc he r with left|⟨hq,w⟩
  · exact Or.inl left
  · exact Or.inr ⟨hq,w.simple⟩

theorem four25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) (hr:n.primeFactors.card=4) :
    ∃ p q ℓ k b:ℕ, Special23 n p ∧ q.Prime ∧ ℓ.Prime ∧ Odd ℓ ∧ 0<k ∧ 0<b ∧
      n=p^n.factorization p*(2^k*ℓ^(2*b))*q ∧ p^(n.factorization p+1)<q ∧
      Tip25 p (n.factorization p) (2^k*ℓ^(2*b)) q 0 := by
  obtain ⟨_,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  obtain ⟨x,z,hz,hc,he,r⟩:=v.exact
  have hd:=v.parts25 hz hc he r
  have hs:=r.support
  have hs':=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  obtain ⟨k,ℓ,b,hk,hb,hl,ho,hx⟩:=w.v.evenCore25 (by omega)
  subst x
  exact ⟨p,z,ℓ,k,b,v,hq,hl,ho,hk,hb,he,w.simple.1,w⟩

theorem odd_four25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (ho:Odd n) (hr:n.primeFactors.card≤4) :
    n≤cap23 n.primeFactors.card ∨ n=1 := by
  by_cases hn:∃ k:ℕ,n=2^k
  · obtain ⟨k,rfl⟩:=hn
    rcases k with _|k
    · exact Or.inr rfl
    have hh:=ho.of_dvd_nat (dvd_pow_self 2 (Nat.succ_pos k).ne')
    rw [Nat.odd_iff] at hh;omega
  left
  by_contra! hg
  have hr':n.primeFactors.card=4:=by
    have hh:=((dichotomy23 h ha hn).resolve_left hg.not_ge).1;omega
  obtain ⟨p,q,ℓ,k,b,_,_,_,_,hk,_,he,_,_⟩:=four25 h ha hn hg hr'
  have hd:2∣n:=by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_pow_self 2 hk.ne') _) _) _
  have hh:=ho.of_dvd_nat hd
  rw [Nat.odd_iff] at hh;omega


end


/-! ## A uniform four-prime height cutoff; a kernel-checked resonance exclusion.
Self-contained file. Does not settle the unrestricted conjecture.
Key statements: scale26, Resonance23.use26, Bi26.bound, complete26,
Bi26.impossible, Resonance23.three26, giant_support26, four26, four_count26.
-/

/-! ### Scale -/
section
set_option maxHeartbeats 3200000


theorem scale26 {R A s u v J D p y t w f:ℤ}
    (hr:0<R) (ha:0<A) (hs:0<s) (hu:0<u) (hv0:0≤v) (hv:v≤u)
    (hp:3≤p) (hy:y=p-1) (ht:2≤t) (hw:1≤w)
    (hJ:0<J*R-u) (hD:0<D*R-p*u)
    (hU:2*p*(J*R-u)≤3*A*R)
    (hW:t*w*(D*R-p*u)≤s*R)
    (hE:t*y*w*(D*R-p*u)=y*(s*R-v)-t*(f*R+u)) :
    R≤18*A^2*s*u := by
  have h1:1≤J:=by
    have h2:=pos_of_mul_pos_left (show 0<J*R by omega) hr.le
    omega
  have h3:1≤D:=by
    have h4:=pos_of_mul_pos_left (show 0<D*R from (mul_pos (by omega) hu).trans
      (sub_pos.mp hD)) hr.le
    omega
  have h5:A≤A^2:=by nlinarith only [ha]
  have h6:A≤A^2*s:=h5.trans (le_mul_of_one_le_right (sq_nonneg _) (by omega))
  have h7:u≤A*u:=le_mul_of_one_le_left hu.le (by omega)
  have h8:=mul_le_mul_of_nonneg_right h6 hu.le
  by_cases hh:R≤2*u
  · linarith only [hh,h7,h8,hu]
  have hpA:p≤3*A:=by
    apply le_of_mul_le_mul_right _ hr
    have hh':=le_mul_of_one_le_left hr.le h1
    have h₀:=mul_le_mul_of_nonneg_left (show R≤2*(J*R-u) by omega) (by omega:0≤p)
    linarith only [hU,h₀]
  by_cases hh':R≤2*p*u
  · linarith only [hh',mul_le_mul_of_nonneg_right hpA hu.le,h8,h7,hu]
  have ht0:0<t:=by omega
  have hy0:0<y:=by omega
  have hp0:0<p:=by omega
  have hw0:0<w:=by omega
  have htw:t*w≤2*s:=by
    apply le_of_mul_le_mul_right _ hr
    have hd:=le_mul_of_one_le_left hr.le h3
    have h₀:=mul_le_mul_of_nonneg_left (show R≤2*(D*R-p*u) by linarith only [hd,hh'])
      (mul_pos ht0 hw0).le
    linarith only [hW,h₀]
  let M:=t*y*w*D-y*s+t*f
  have hm:M*R=t*y*w*p*u-y*v-t*u:=by
    unfold M;linarith only [hE]
  have hm0:0<M:=by
    apply pos_of_mul_pos_left _ hr.le
    rw [hm]
    have h10:t+y<t*y*w*p:=by
      have h11:t≤t*y:=le_mul_of_one_le_right ht0.le (by omega)
      have h12:y≤t*y:=le_mul_of_one_le_left hy0.le (by omega)
      have h13:t*y≤t*y*w:=le_mul_of_one_le_right (by positivity) hw
      linarith only [h11,h12,h13,mul_le_mul_of_nonneg_left hp
        (show 0≤t*y*w by positivity),ht0]
    linarith only [mul_lt_mul_of_pos_right h10 hu,mul_le_mul_of_nonneg_left hv hy0.le]
  have hupper:t*w*(y*p)≤2*s*((3*A)^2):=by
    rw [sq]
    exact mul_le_mul htw (mul_le_mul (by omega) hpA hp0.le (by positivity))
      (by positivity) (by positivity)
  have hv':0≤y*v+t*u:=by
    positivity
  linarith only [le_mul_of_one_le_left hr.le (show 1≤M by omega),hm,hv',
    mul_le_mul_of_nonneg_right hupper hu.le]


end

/-! ### ScaleUse -/
section
set_option maxHeartbeats 3200000


theorem Resonance23.use26 {p H t x:ℕ} (g:Resonance23 p H t x)
    {R A s u v f M:ℤ}
    (hr:0<R) (ha:0<A) (hs:0<s) (hu:0<u) (hv0:0≤v) (hv:v≤u) (hm:0<M)
    (hP:M*(2*P x)=A*R) (hF:M*F x=f*R+u) (hS:M*S x=s*R-v) :
    R≤18*A^2*s*u := by
  obtain ⟨w,d,hw,hd,he,h1,_,_,h2,h3⟩:=g.algebra
  have hu0:M*u23 x=(A-f)*R-u:=by unfold u23;linarith only [hP,hF]
  have hd0:M*delta23 p x=(b22 p*A-p*f)*R-p*u:=by
    unfold delta23
    have h4:=congrArg (fun z:ℤ=>b22 p*z) hu0
    have h5:=congrArg (fun z:ℤ=>p*z) hF
    unfold b22 at *
    linarith only [h4,h5,hF]
  have h4:(t:ℤ)*w*delta23 p x≤S x:=by
    linarith only [h3,congrArg (fun z:ℤ=>(w:ℤ)*z) h1]
  have h5:(t:ℤ)*b22 p*w*delta23 p x=b22 p*S x-t*F x:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr g.pr.pos).ne'
    have h6:=g.gap
    rw [he,Nat.cast_mul] at h6
    have h7:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
    rw [h7];linarith only [h6]
  refine scale26 (J:=A-f) (D:=b22 p*A-p*f) (p:=(p:ℤ)) (y:=b22 p)
    (t:=(t:ℤ)) (w:=(w:ℤ)) (f:=f)
    hr ha hs hu hv0 hv (by have:=g.six25;omega) rfl
    (by have:=g.far;omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · rw [←hu0];exact mul_pos hm g.U.1
  · rw [←hd0];exact mul_pos hm g.U.2
  · rw [←hu0]
    linarith only [mul_le_mul_of_nonneg_left g.approx24 hm.le,hP]
  · rw [←hd0];linarith only [mul_le_mul_of_nonneg_left h4 hm.le,hS,hv0]
  · rw [←hd0,←hS,←hF]
    linarith only [congrArg (fun z:ℤ=>M*z) h5]


end

/-! ### Blocks -/
section
set_option maxHeartbeats 3200000


structure Bi26 (p h k l e:ℕ) : Prop where
  v:Resonance23 p h 2 (2^k*l^e)
  pr:l.Prime
  odd:Odd l
  hk:0<k
  he:2≤e
  even:Even e

variable {p h k l e:ℕ}

def X26 (k:ℕ) : ℤ := 2^(k+1)
def I26 (l e:ℕ) : ℤ := (l:ℤ)*(((l:ℤ)-1)*((e:ℤ)+1)-1)
def A26 (k:ℕ) : ℤ := k*X26 k+1

theorem Bi26.lp (b:Bi26 p h k l e) : 3≤l:=by
  have:=b.pr.two_le
  have:=Nat.odd_iff.mp b.odd
  omega

theorem Bi26.pos (b:Bi26 p h k l e) : 0<l^e:=Nat.pow_pos b.pr.pos

theorem Bi26.split (b:Bi26 p h k l e) :
    2*P (2^k*l^e)=((k:ℤ)+1)*((e:ℤ)+1)*X26 k*l^e ∧
    F (2^k*l^e)=A26 k*F (l^e) ∧
    S (2^k*l^e)=(X26 k-1)*S (l^e) := by
  have hc:=(Nat.coprime_two_left.mpr (b.odd.pow (n:=e))).pow_left k
  rw [P_mul hc,F_mul hc,S_mul hc,P_pp Nat.prime_two,P_pp b.pr,F_two,S_two]
  unfold A26 X26;push_cast
  exact ⟨by rw [pow_succ (2:ℤ) k];ring,by ring,rfl⟩

theorem Bi26.regular (b:Bi26 p h k l e) :
    ((l:ℤ)-1)^2*F (l^e)=I26 l e*l^e+1 ∧
    ((l:ℤ)-1)*S (l^e)=(l:ℤ)*l^e-1 ∧
    F (l^e)-S (l^e)=l*H (l^e) := by
  exact ⟨(F_exact21 b.pr e).trans (by rw [pow_succ,I26];ring),
    (S_geom b.pr e).trans (by rw [pow_succ];ring),L_pp b.pr e⟩

theorem Bi26.digit (b:Bi26 p h k l e) :
    ((l:ℤ)-1)*l*H (l^e)=((e:ℤ)*(l-1)-1)*S (l^e)+(e+1:ℤ) := by
  have h1:=b.regular.2.1
  have h2:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h2 ⊢
  linarith only [congrArg (fun z:ℤ=>(e+1:ℤ)*z) h1,h2,
    congrArg (fun z:ℤ=>(l:ℤ)*z) h2]

theorem Bi26.positive (b:Bi26 p h k l e) : 0<H (l^e) := by
  have hl:=b.lp
  have h0:=mul_le_mul (show (2:ℤ)≤e by have:=b.he;omega)
    (show (2:ℤ)≤(l:ℤ)-1 by omega) (by omega) (by omega)
  have h1:=mul_pos (show 0<(e:ℤ)*(l-1)-1 by omega) (s5_pos b.pos)
  have h2:=b.digit
  exact pos_of_mul_pos_right (show 0<((l:ℤ)-1)*l*H (l^e) by omega) (by
    exact mul_nonneg (by omega) (by omega))

theorem Bi26.cross (b:Bi26 p h k l e) :
    S (2^k*l^e)-u23 (2^k*l^e)=(((k:ℤ)+1-l)*X26 k+l)*H (l^e) := by
  obtain ⟨h1,h2,h3⟩:=b.split
  have h4:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h4 ⊢
  unfold u23
  rw [h1,h2,h3]
  unfold A26
  linarith only [h4,congrArg (fun z:ℤ=>X26 k*z) h4]

theorem Bi26.short (b:Bi26 p h k l e) : (l:ℤ)<X26 k := by
  have ha:=b.v.abundant
  rw [b.split.2.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at ha
  have hu:(2:ℤ)*↑(2:ℕ)^k=X26 k:=by unfold X26;push_cast;rw [pow_succ];ring
  rw [←mul_assoc,hu] at ha
  have hr:=b.regular.2.1
  have h1:=mul_lt_mul_of_pos_left ha (show 0<(l:ℤ)-1 by have:=b.lp;omega)
  have h2:=congrArg (fun z:ℤ=>(X26 k-1)*z) hr
  have hw:1≤X26 k:=one_le_pow₀ (by decide)
  apply lt_of_mul_lt_mul_right _ (show 0≤(l:ℤ)^e by positivity)
  linarith only [h1,h2,hw]

theorem Bi26.start (b:Bi26 p h k l e) : l≤k+1 := by
  have h0:=b.v.low.1
  rw [all_divisors b.v.xpos,mul_assoc] at h0
  have h1:0<S (2^k*l^e)-u23 (2^k*l^e):=sub_pos.mpr h0
  rw [b.cross] at h1
  have h2:=pos_of_mul_pos_left h1 b.positive.le
  by_contra! hh
  have h3:=mul_le_mul_of_nonneg_right (show (k:ℤ)+1-l≤-1 by omega)
    (show 0≤X26 k by unfold X26;positivity)
  linarith only [h2,h3,b.short]


end

/-! ### Spread -/
section
set_option maxHeartbeats 3200000


variable {p h k l e:ℕ}

theorem Bi26.spread (b:Bi26 p h k l e) :
    (k+1-l)*e≤l := by
  let s:=k+1-l
  have hs:(s:ℤ)=k+1-(l:ℤ):=by unfold s;have:=b.start;omega
  have hX:0<X26 k:=by unfold X26;positivity
  have h0:=b.v.U.1
  have h1:=b.cross
  rw [b.split.2.2,←hs] at h1
  have h2:(s:ℤ)*H (l^e)<S (l^e):=by
    apply lt_of_mul_lt_mul_left _ hX.le
    linarith only [h0,h1,b.regular.2.2,f5_pos b.pos]
  have hl:=b.lp
  have h3:=mul_lt_mul_of_pos_left h2 (show 0<((l:ℤ)-1)*l by
    exact mul_pos (by omega) (by omega))
  have h4:=congrArg (fun z:ℤ=>(s:ℤ)*z) b.digit
  have h5:(s:ℤ)*((e:ℤ)*(l-1)-1)<((l:ℤ)-1)*l:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h3,h4,show 0≤(s:ℤ)*((e:ℤ)+1) by positivity]
  have h6:(s:ℤ)<l-1:=by
    by_contra! hh
    have ha:(l:ℤ)≤e*((l:ℤ)-1)-1:=by
      linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by have:=b.he;omega)
        (show 0≤(l:ℤ)-1 by omega),show (3:ℤ)≤l by omega]
    exact h5.not_ge (mul_le_mul hh ha (by omega) (by omega))
  by_contra! hh
  change l<s*e at hh
  have h7:(l:ℤ)+1≤s*(e:ℤ):=by exact_mod_cast hh
  linarith only [h5,h6,mul_le_mul_of_nonneg_right h7 (show 0≤(l:ℤ)-1 by omega)]

theorem Bi26.flat (b:Bi26 p h k l e) (h0:k+1=l) :
    2^l≤2*e ∧ e<2^l := by
  have hl:=b.lp
  have h1:=b.cross
  rw [show (k:ℤ)+1-l=0 by omega,zero_mul,zero_add,b.split.2.2] at h1
  have h2:=b.v.values.2.1
  rw [all_divisors b.v.xpos,mul_assoc,b.split.2.2] at h2
  change (↑(2:ℕ):ℤ)*u23 (2^k*l^e)<(X26 k-1)*S (l^e) at h2
  norm_num at h2
  have h3:(l:ℤ)*H (l^e)≤e*S (l^e):=by
    apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
    have h4:=S_pp_lower20 b.pr e
    linarith only [b.digit,h4]
  have h4:(X26 k-1)<2*(e:ℤ):=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,h2,h3]
  have he1:((e:ℤ)-1)*S (l^e)<l*H (l^e):=by
    apply lt_of_mul_lt_mul_left _ (show 0≤(l:ℤ)-1 by omega)
    have h5:=mul_nonneg (show 0≤(l:ℤ)-2 by omega) (s5_pos b.pos).le
    linarith only [b.digit,h5,Int.natCast_nonneg e]
  have h5:(e:ℤ)<X26 k:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,he1,b.v.U.1]
  unfold X26 at *
  rw [h0] at h4 h5
  exact ⟨by exact_mod_cast (show (2:ℤ)^l≤2*(e:ℤ) by omega),by exact_mod_cast h5⟩


end

/-! ### Binary -/
section
set_option maxHeartbeats 3200000


variable {p h k l e:ℕ}

theorem Bi26.smallS (b:Bi26 p h k l e) :
    S (l^e)≤2*(l:ℤ)^e := by
  have h3:(2:ℤ)≤l:=by have:=b.lp;omega
  apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
  linarith only [b.regular.2.1,mul_le_mul_of_nonneg_right h3
    (show 0≤(l:ℤ)^e by positivity)]

theorem Bi26.binary (b:Bi26 p h k l e) :
    2^(k+1)≤72*(k+1)^2*(e+1)^3*(l^e)^4 := by
  have hX:0<X26 k:=by unfold X26;positivity
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hs:=s5_pos b.pos
  have hf:=f5_pos b.pos
  have h0:=b.v.use26 (R:=X26 k) (A:=((k:ℤ)+1)*((e:ℤ)+1)*l^e)
    (s:=S (l^e)) (f:=k*F (l^e)) (u:=F (l^e)) (v:=S (l^e)) (M:=1)
    hX (by positivity) hs hf hs.le (fs5 b.pos) (by decide)
    (by rw [b.split.1];ring) (by rw [b.split.2.1,A26];ring) (by rw [b.split.2.2];ring)
  have h1:=mul_le_mul_of_nonneg_left b.smallS
    (show 0≤18*(((k:ℤ)+1)*((e:ℤ)+1)*l^e)^2 by positivity)
  have h2:=mul_le_mul h1 (double_F21 b.pr e) hf.le (by positivity)
  have h3:X26 k≤72*((k:ℤ)+1)^2*((e:ℤ)+1)^3*((l:ℤ)^e)^4:=
    (h0.trans h2).trans_eq (by ring)
  unfold X26 at h3
  exact_mod_cast h3

theorem Bi26.aBound (b:Bi26 p h k l e) :
    0<A26 k ∧ ((l:ℤ)-1)*(X26 k-1)≤A26 k ∧ A26 k≤((k:ℤ)+1)*X26 k := by
  have hx:1≤X26 k:=one_le_pow₀ (by decide)
  have h1:(l:ℤ)-1≤k:=by have:=b.start;omega
  unfold A26
  refine ⟨by positivity,?_,by linarith only [hx]⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤X26 k-1 by omega),Int.natCast_nonneg k]

theorem Bi26.oddOnly (b:Bi26 p h k l e) :
    l^e≤18*(k+1)^3*(e+1)^2*l^6*(2^(k+1))^4 := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have h0:=b.v.use26 (R:=(l:ℤ)^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)
    (s:=((l:ℤ)-1)*l*(X26 k-1)) (f:=A26 k*I26 l e) (u:=A26 k)
    (v:=((l:ℤ)-1)*(X26 k-1)) (M:=((l:ℤ)-1)^2)
    hn (by positivity) (by positivity) b.aBound.1 (by positivity) b.aBound.2.1 (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:0<X26 k-1:=by omega
  have h3:0<X26 k:=by omega
  have h4:=b.aBound.2.2
  have h5:X26 k-1≤X26 k:=by omega
  have h6:(l:ℤ)^e≤18*((k:ℤ)+1)^3*((e:ℤ)+1)^2*l^6*X26 k^4:=by
    apply h0.trans
    calc
      _ ≤ 18*((l:ℤ)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)^2*
            ((l:ℤ)*l*X26 k)*(((k:ℤ)+1)*X26 k) := by
          have:=b.aBound.1
          gcongr
      _ = _ := by ring
  unfold X26 at h6
  exact_mod_cast h6


end

/-! ### Joint -/
section
set_option maxHeartbeats 3200000


variable {p h k l e:ℕ}

theorem Bi26.iBound (b:Bi26 p h k l e) :
    ((l:ℤ)-1)*l≤I26 l e ∧ I26 l e≤(l:ℤ)^2*((e:ℤ)+1) := by
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have h1:=mul_le_mul_of_nonneg_left (show (2:ℤ)≤e by have:=b.he;omega) hl.le
  have hq:=Int.natCast_pos.mpr b.pr.pos
  unfold I26
  constructor
  · rw [mul_comm _ (l:ℤ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [h1,show (3:ℤ)≤l by have:=b.lp;omega]
  · rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [Int.natCast_nonneg e]

theorem Bi26.joint (b:Bi26 p h k l e) :
    min (2^(k+1)) (l^e)≤18*(k+1)^2*(e+1)^2*l^6*((k+1)+l^2*(e+1)) := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have ha:=b.aBound.1
  have hi:0<I26 l e:=(mul_pos hl hq).trans_le b.iBound.1
  have hx0:0<X26 k-1:=by omega
  have hx1:0<X26 k:=by omega
  let u:=A26 k+I26 l e*l^e
  have hu:0<u:=by unfold u;positivity
  have h0:=b.v.use26 (R:=X26 k*l^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1))
    (s:=((l:ℤ)-1)*l) (f:=k*I26 l e) (u:=u)
    (v:=((l:ℤ)-1)*(X26 k-1)+((l:ℤ)-1)*l*l^e) (M:=((l:ℤ)-1)^2)
    (by positivity) (by positivity) (by positivity) hu (by positivity)
    (add_le_add b.aBound.2.1 (mul_le_mul_of_nonneg_right b.iBound.1 hn.le)) (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];unfold u A26;ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  let m:=min (X26 k) ((l:ℤ)^e)
  have hm:0≤m:=le_min hx1.le hn.le
  have hu':m*u≤(((k:ℤ)+1)+l^2*((e:ℤ)+1))*(X26 k*l^e):=by
    have h1:=mul_le_mul (show m≤(l:ℤ)^e from min_le_right _ _) b.aBound.2.2 ha.le hn.le
    have h2:=mul_le_mul (show m≤X26 k from min_le_left _ _)
      (mul_le_mul_of_nonneg_right b.iBound.2 hn.le) (mul_pos hi hn).le hx1.le
    unfold u;linarith only [h1,h2]
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:X26 k*l^e≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ)*u:=by
    apply h0.trans;gcongr
  have h3:m≤18*((k:ℤ)+1)^2*((e:ℤ)+1)^2*l^6*(((k:ℤ)+1)+l^2*((e:ℤ)+1)):=by
    apply le_of_mul_le_mul_right _ (mul_pos hx1 hn)
    linarith only [mul_le_mul_of_nonneg_left h2 hm,
      mul_le_mul_of_nonneg_left hu' (show 0≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ) by positivity)]
  unfold m X26 at h3
  exact_mod_cast h3


end

/-! ### Ranges -/
section
set_option maxHeartbeats 3200000


variable {p h k l e:ℕ}

theorem exp26 {d n t:ℕ} (hd:2*d≤t+1) (h:t^d<2^t) (hn:t≤n) : n^d<2^n := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [pow_succ 2,mul_comm (2^n)]
    exact (doubling21 n d (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem Bi26.edge (b:Bi26 p h k l e) (hz:k+1=l) : l<7 ∧ e<32 := by
  obtain ⟨hs,hh⟩:=b.flat hz
  have h0:=b.oddOnly
  rw [hz] at h0
  have hl:=b.lp
  by_cases hg:7≤l
  · have h1:18≤l^2:=(by decide:18≤7^2).trans (Nat.pow_le_pow_left hg 2)
    have h2:2^l≤l^l:=Nat.pow_le_pow_left (by omega) _
    have h3:e+1≤l^l:=(show e+1≤2^l from hh).trans h2
    have h4:l^e≤l^(11+6*l):=by
      apply h0.trans
      calc
        _ ≤ l^2*l^3*(l^l)^2*l^6*(l^l)^4 := by gcongr
        _ = _ := by simp only [←pow_mul,←pow_add];congr 1;ring
    have h5:= (Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h4
    have hl':22+12*l<2^l:=by
      clear * - hg
      induction l, hg using Nat.le_induction with
      | base => decide
      | succ l h ih => rw [pow_succ];omega
    omega
  have h7:l≤5:=by have:=Nat.odd_iff.mp b.odd;omega
  exact ⟨by omega,hh.trans_le (Nat.pow_le_pow_right (by decide) h7)⟩

theorem Bi26.mid (b:Bi26 p h k l e) (hz:l<k+1) : k+1≤2*l ∧ e+1≤l := by
  have he:=b.he
  have hs:=b.spread
  have h1:=Nat.mul_le_mul_left (k+1-l) he
  have h2:=Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)
  have h3:=Nat.odd_iff.mp b.odd
  have h4:=Nat.even_iff.mp b.even
  omega

theorem Bi26.bound (b:Bi26 p h k l e) (hz:l<k+1) (hh:128≤l) :
    e≤14 ∧ l<560 := by
  obtain ⟨h1,h2⟩:=b.mid hz
  have hl:0<l:=by omega
  have hc:2*l≤l^3:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2≤2^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2))
  have hb:k+1+l^2*(e+1)≤2*l^3:=by
    have h0:=Nat.mul_le_mul_left (l^2) h2
    rw [←pow_succ,show 2+1=3 by decide] at h0;omega
  have h3:min (2^(k+1)) (l^e)≤l^15:=by
    apply b.joint.trans
    calc
      _ ≤ 18*(2*l)^2*l^2*l^6*(2*l^3) := by gcongr
      _ = 144*l^13 := by ring
      _ ≤ l^2*l^13 := Nat.mul_le_mul_right _
        ((show 144≤128^2 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^15 := by ring
  have h4:l^15<2^(k+1):=(exp26 (t:=128) (by decide) (by decide) hh).trans_le
    (Nat.pow_le_pow_right (by decide) hz.le)
  have h5:l^e≤l^15:=(min_le_iff.mp h3).resolve_left h4.not_ge
  have h6:=(Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h5
  have he:e≤14:=by have:=Nat.even_iff.mp b.even;omega
  refine ⟨he,?_⟩
  have h7:2^l≤l^61:=by
    refine ((Nat.pow_le_pow_right (by decide:0<2) hz.le).trans b.binary).trans ?_
    calc
      _ ≤ 72*(2*l)^2*15^3*(l^14)^4 := by gcongr;omega
      _ = 972000*l^58 := by ring
      _ ≤ l^3*l^58 := Nat.mul_le_mul_right _
        ((show 972000≤128^3 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^61 := by ring
  by_contra! hu
  exact h7.not_gt (exp26 (t:=560) (by decide) (by decide) hu)


end

/-! ### Probe -/
section
set_option maxHeartbeats 3200000


def band26 (f:ℕ→Bool) : ℕ→Bool
  | 0 => true
  | n+1 => (f n) && band26 f n

def test26 (G C U y:ℕ) : Bool :=
  (Nat.beq (Nat.mod (2*G) y) 0).not ||
  (Nat.beq (Nat.mod (y*C-2*G) (2*y*(y*U-G))) 0).not

def row26 (G C T:ℕ) : Bool :=
  let U:=T-G
  let i:=G/U
  let j:=(2*G+C)/(2*U)
  Nat.beq U 0 || Nat.ble C (2*U) || band26 (fun a=>test26 G C U (i+1+a)) (j-i)

def numF26 (l e k:ℕ) : ℕ :=
  (k*2^(k+1)+1)*(l*((l-1)*(e+1)-1)*l^e+1)
def numS26 (l e k:ℕ) : ℕ :=
  (2^(k+1)-1)*(l-1)*(l*l^e-1)
def numT26 (l e k:ℕ) : ℕ :=
  (l-1)^2*(k+1)*(e+1)*2^(k+1)*l^e

def tri26 (l e s:ℕ) : Bool :=
  let k:=l+s-1
  row26 (numF26 l e k) (numS26 l e k) (numT26 l e k)

def base26 (l:ℕ) := if Nat.ble l 6 then 0 else 1
def limit26 (l:ℕ) := if Nat.ble l 6 then 15 else if Nat.ble 128 l then 7 else l/2
def plane26 (l:ℕ) : Bool :=
  band26 (fun j=>
    let e:=2*(j+1)
    band26 (fun u=>tri26 l e (base26 l+u)) (l/e+1-base26 l)) (limit26 l)

def area26 (i n:ℕ) := band26 (fun j=>plane26 (2*(i+j)+3)) n


end

/-! ### Row -/
section
set_option maxHeartbeats 3200000


theorem band26_sound {f:ℕ→Bool} {n j:ℕ} (hb:band26 f n=true) (hj:j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [band26,Bool.and_eq_true] at hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hn
    · exact hb.1
    · exact ih hb.2 hn

theorem cover26 {i j n:ℕ} (hc:area26 i n=true) (hl:i≤j) (hu:j< i+n) :
    plane26 (2*j+3)=true := by
  have hh:plane26 (2*(i+(j-i))+3)=true:=band26_sound (f:=fun u=>plane26 (2*(i+u)+3)) hc (by omega:j-i<n)
  rwa [Nat.add_sub_of_le hl] at hh

theorem row26_sound {G C T U y:ℕ} (hr:row26 G C T=true)
    (hU:U=T-G) (h0:0<U) (h1:2*U<C) (h2:G<y*U) (h3:2*(y*U-G)<C)
    (h4:y∣2*G) (h5:2*y*(y*U-G)∣y*C-2*G) : False := by
  have hlo:G/U<y:=(Nat.div_lt_iff_lt_mul h0).mpr h2
  have hhi:y≤(2*G+C)/(2*U):=(Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_left_comm];omega)
  have hb:Nat.ble C (2*U)=false:=by
    cases hbc:Nat.ble C (2*U) with
    | false => rfl
    | true => exact (h1.not_ge (Nat.le_of_ble_eq_true hbc)).elim
  unfold row26 at hr
  dsimp only at hr
  rw [←hU,hb,show Nat.beq U 0=false by
    cases he:Nat.beq U 0 with
    | false => rfl
    | true => exact (h0.ne' (Nat.beq_eq.mp he)).elim] at hr
  change band26 (fun a=>test26 G C U (G/U+1+a)) ((2*G+C)/(2*U)-G/U)=true at hr
  have ht:=band26_sound hr (show y-(G/U+1)<(2*G+C)/(2*U)-G/U by omega)
  rw [Nat.add_sub_of_le (by omega:G/U+1≤y),test26,
    show Nat.beq (Nat.mod (2*G) y) 0=true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h4),
    show Nat.beq (Nat.mod (y*C-2*G) (2*y*(y*U-G))) 0=true from
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h5)] at ht
  contradiction


end

/-! ### Slices -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 0

theorem slab26_0 : area26 0 20=true := by decide +kernel

theorem slab26_20 : area26 20 20=true := by decide +kernel

theorem slab26_40 : area26 40 20=true := by decide +kernel

theorem slab26_60 : area26 60 20=true := by decide +kernel

theorem slab26_80 : area26 80 20=true := by decide +kernel

theorem slab26_100 : area26 100 20=true := by decide +kernel

theorem slab26_120 : area26 120 20=true := by decide +kernel

theorem slab26_140 : area26 140 20=true := by decide +kernel

theorem slab26_160 : area26 160 20=true := by decide +kernel

theorem slab26_180 : area26 180 20=true := by decide +kernel

theorem slab26_200 : area26 200 20=true := by decide +kernel

theorem slab26_220 : area26 220 20=true := by decide +kernel

theorem slab26_240 : area26 240 20=true := by decide +kernel

theorem slab26_260 : area26 260 19=true := by decide +kernel


end

/-! ### Nums -/
section
set_option maxHeartbeats 3200000


variable {p h k l e:ℕ}

theorem Bi26.nums (b:Bi26 p h k l e) :
    (numF26 l e k:ℤ)=((l:ℤ)-1)^2*F (2^k*l^e) ∧
    (numS26 l e k:ℤ)=((l:ℤ)-1)^2*S (2^k*l^e) ∧
    (numT26 l e k:ℤ)=((l:ℤ)-1)^2*(2*P (2^k*l^e)) := by
  have hl:=b.pr.one_le
  have hl':1≤(l-1)*(e+1):=Nat.mul_pos (Nat.sub_pos_of_lt b.pr.one_lt) (Nat.succ_pos e)
  have hh:1≤2^(k+1):=Nat.pow_pos (by decide)
  have h0:1≤l*l^e:=Nat.mul_pos b.pr.pos b.pos
  obtain ⟨hP,hF,hS⟩:=b.split
  obtain ⟨hi,hs,_⟩:=b.regular
  unfold A26 at hF
  unfold X26 at hP hF hS
  unfold I26 at hi
  unfold numF26 numS26 numT26
  push_cast [Nat.cast_sub hl',Nat.cast_sub hl,Nat.cast_sub hh,Nat.cast_sub h0]
  rw [hP,hF,hS]
  refine ⟨?_,?_,by ring⟩
  · linarith only [congrArg (fun z:ℤ=>((k:ℤ)*2^(k+1)+1)*z) hi]
  · linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(2^(k+1)-1)*z) hs]

theorem Resonance23.gate26 {x:ℕ} (v:Resonance23 p h 2 x) :
    2*u23 x<S x ∧ 2*delta23 p x<S x ∧
    ∃ w:ℕ, b22 p*S x-2*F x=2*b22 p*delta23 p x*w := by
  have h0:=v.values.2.1
  rw [all_divisors v.xpos,mul_assoc] at h0
  change (↑(2:ℕ):ℤ)*u23 x<S x at h0
  have hu:2*u23 x<S x:=by simpa using h0
  obtain ⟨w,d,hw,hd,h1,h2,_,_,_,h3⟩:=v.algebra
  norm_num at h2
  have h4:=le_mul_of_one_le_left (mul_pos v.bp (Int.natCast_pos.mpr hd)).le
    (show 1≤(w:ℤ) by omega)
  refine ⟨hu,by linarith only [h2,h3,h4],w,?_⟩
  apply mul_left_cancel₀ (Int.natCast_pos.mpr v.pr.pos).ne'
  have h5:=v.gap
  rw [h1,Nat.cast_mul] at h5
  norm_num at h5
  have h6:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
  rw [h6];linarith only [h5]


end

/-! ### Reject -/
section
set_option maxHeartbeats 3200000


variable {p h k l e t x:ℕ}

theorem Resonance23.reject26 {G C T:ℕ} {M:ℤ}
    (v:Resonance23 p h 2 x) (hm:0<M)
    (hG:(G:ℤ)=M*F x) (hC:(C:ℤ)=M*S x) (hT:(T:ℤ)=M*(2*P x))
    (hr:row26 G C T=true) : False := by
  let y:=p-1
  have hy:(y:ℤ)=b22 p:=by unfold y b22;have:=v.pr.one_le;omega
  let U:=T-G
  have h0:G<T:=by
    have hw:=mul_pos hm v.U.1
    unfold u23 at hw
    have h1:(G:ℤ)<T:=by linarith only [hG,hT,hw]
    exact_mod_cast h1
  have hu:(U:ℤ)=M*u23 x:=by
    rw [show U=T-G by rfl,Nat.cast_sub h0.le,hG,hT,u23,mul_sub]
  have hd:(y:ℤ)*U-G=M*delta23 p x:=by rw [hy,hu,hG,delta23];ring
  have h2:G<y*U:=by
    have hh:=sub_pos.mp (hd.trans_gt (mul_pos hm v.U.2))
    exact_mod_cast hh
  obtain ⟨ha,hb,w,hw⟩:=v.gate26
  refine row26_sound (U:=U) (y:=y) hr rfl (Nat.sub_pos_of_lt h0) ?_ h2 ?_ ?_ ?_
  · have hh:2*(U:ℤ)<C:=by rw [hu,hC];linarith only [mul_lt_mul_of_pos_left ha hm]
    exact_mod_cast hh
  · have hh:2*((y:ℤ)*U-G)<C:=by rw [hd,hC];linarith only [mul_lt_mul_of_pos_left hb hm]
    exact_mod_cast (show 2*(↑(y*U-G):ℤ)<C by rw [Nat.cast_sub h2.le,Nat.cast_mul];exact hh)
  · have hh:=v.yDiv
    apply Int.natCast_dvd_natCast.mp
    rw [hy,Nat.cast_mul,hG,mul_left_comm]
    exact dvd_mul_of_dvd_right hh _
  · have hc:2*G<y*C:=by
      have hh:2*(G:ℤ)<y*(C:ℤ):=by
        rw [hG,hC,hy]
        have hsl:=v.slope;norm_num at hsl
        linarith only [mul_lt_mul_of_pos_left hsl hm]
      exact_mod_cast hh
    apply Int.natCast_dvd_natCast.mp
    refine ⟨w,?_⟩
    push_cast [Nat.cast_sub hc.le,Nat.cast_sub h2.le]
    rw [hd,hy,hG,hC]
    linarith only [congrArg (fun z:ℤ=>M*z) hw]

theorem Bi26.reject (b:Bi26 p h k l e) (h0:tri26 l e (k+1-l)=true) : False := by
  unfold tri26 at h0
  dsimp only at h0
  rw [show l+(k+1-l)-1=k by have:=b.start;omega] at h0
  exact b.v.reject26 (sq_pos_of_pos (show 0<(l:ℤ)-1 by have:=b.lp;omega))
    b.nums.1 b.nums.2.1 b.nums.2.2 h0


end

/-! ### Cover -/
section
set_option maxHeartbeats 3200000


theorem slab26_all {j:ℕ} (hj:j<279) : plane26 (2*j+3)=true := by
  by_cases hj0:j<20
  · exact cover26 slab26_0 (by omega) hj0
  by_cases hj20:j<40
  · exact cover26 slab26_20 (by omega) hj20
  by_cases hj40:j<60
  · exact cover26 slab26_40 (by omega) hj40
  by_cases hj60:j<80
  · exact cover26 slab26_60 (by omega) hj60
  by_cases hj80:j<100
  · exact cover26 slab26_80 (by omega) hj80
  by_cases hj100:j<120
  · exact cover26 slab26_100 (by omega) hj100
  by_cases hj120:j<140
  · exact cover26 slab26_120 (by omega) hj120
  by_cases hj140:j<160
  · exact cover26 slab26_140 (by omega) hj140
  by_cases hj160:j<180
  · exact cover26 slab26_160 (by omega) hj160
  by_cases hj180:j<200
  · exact cover26 slab26_180 (by omega) hj180
  by_cases hj200:j<220
  · exact cover26 slab26_200 (by omega) hj200
  by_cases hj220:j<240
  · exact cover26 slab26_220 (by omega) hj220
  by_cases hj240:j<260
  · exact cover26 slab26_240 (by omega) hj240
  exact cover26 slab26_260 (by omega) hj

theorem complete26 {p h k l e:ℕ} (b:Bi26 p h k l e) :
    tri26 l e (k+1-l)=true := by
  obtain ⟨a,ha⟩:=b.even
  have he:=b.he
  have hl:=b.lp
  have ho:=Nat.odd_iff.mp b.odd
  have h0:=b.start
  have h1:l<560 ∧ a≤limit26 l ∧ base26 l≤k+1-l:=by
    by_cases hz:k+1=l
    · obtain ⟨hl',he'⟩:=b.edge hz
      have hsmall:Nat.ble l 6=true:=Nat.ble_eq.mpr (by omega)
      simp only [base26,limit26,hsmall,if_true];omega
    have hz':l<k+1:=by omega
    have hw:=b.mid hz'
    by_cases h6:l≤6
    · simp only [base26,limit26,Nat.ble_eq.mpr h6,if_true];omega
    have hb:Nat.ble l 6=false:=by
      cases hm:Nat.ble l 6 with
      | false => rfl
      | true => exact (h6 (Nat.le_of_ble_eq_true hm)).elim
    simp only [base26,limit26,hb,Bool.false_eq_true,if_false]
    by_cases ht:128≤l
    · have hh:=b.bound hz' ht
      rw [if_pos (Nat.ble_eq.mpr ht)];omega
    rw [if_neg (fun h=>ht (Nat.le_of_ble_eq_true h))];omega
  have hh:plane26 l=true:=by
    have hh:=slab26_all (j:=l/2-1) (by omega)
    rwa [show 2*(l/2-1)+3=l by omega] at hh
  unfold plane26 at hh
  have h2:=band26_sound hh (show a-1<limit26 l by omega)
  rw [show 2*(a-1+1)=e by omega] at h2
  have h3:k+1-l≤l/e:=(Nat.le_div_iff_mul_le (by omega)).mpr b.spread
  have h4:=band26_sound h2 (show k+1-l-base26 l<l/e+1-base26 l by omega)
  rwa [Nat.add_sub_of_le h1.2.2] at h4


end

/-! ### Main -/
section
set_option maxHeartbeats 3200000


variable {p h k l e n x:ℕ}

theorem Bi26.impossible (b:Bi26 p h k l e) : False := b.reject (complete26 b)

theorem Resonance23.three26 (v:Resonance23 p h 2 x) : 3≤x.primeFactors.card := by
  by_contra! hh
  obtain ⟨k,l,a,hk,ha,hl,ho,he⟩:=v.evenCore25 (by have:=v.support;omega)
  subst x
  exact (show Bi26 p h k l (2*a) from
    ⟨v,hl,ho,hk,by omega,⟨a,by omega⟩⟩).impossible

theorem giant_support26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) : 5≤n.primeFactors.card := by
  have h4:=((dichotomy23 h ha hn).resolve_left hg.not_ge).1
  by_contra! hh
  obtain ⟨p,x,z,v,hz,hc,he,r,hs,hu⟩:=giants25 h ha hn hg
  have hx:=r.support
  have hw:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  have hh':=w.v.three26
  omega

/-- The height limit is uniform for at most four distinct primes.
It is not an assertion that no solution exists below the limit. -/
theorem four26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤4) : n≤cap23 n.primeFactors.card := by
  by_contra! hg
  have:=giant_support26 h ha hn hg
  omega

theorem four_count26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤4) :
    n.divisors.card≤8*2592^8 := by
  have hh:=light_tau24 h (four26 h ha hn hr)
  unfold light24 index23 at hh
  have hw:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
  have hb:2*6^n.primeFactors.card≤2592:=hw.trans (by decide)
  exact hh.trans (Nat.mul_le_mul (by omega)
    ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) (by omega))))


end


/-! ## No two-prime core in the exceptional identity, uniformly in the final block.
Self-contained file. Does not settle the unrestricted conjecture.
Key statements: Duo27.bound, complete27, Duo27.impossible,
Resonance23.support27, giant_shape27, five27, no_single27.
-/

/-! ### Blocks -/
section
set_option maxHeartbeats 3200000


structure Duo27 (p h t k l e:ℕ) : Prop where
  v:Resonance23 p h t (2^k*l^e)
  pr:l.Prime
  odd:Odd l
  hk:0<k
  he:0<e

variable {p h t k l e:ℕ}

theorem Resonance23.lower27 {x:ℕ} (v:Resonance23 p h t x) :
    2*u23 x<S x := by
  have h2:=v.values.2.1
  rw [all_divisors v.xpos,mul_assoc] at h2
  change (t:ℤ)*u23 x<S x at h2
  exact (mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by have:=v.far;omega) v.U.1.le).trans_lt h2

theorem Duo27.lp (b:Duo27 p h t k l e) : 3≤l:=by
  have:=b.pr.two_le
  have:=Nat.odd_iff.mp b.odd
  omega

theorem Duo27.pos (b:Duo27 p h t k l e) : 0<l^e:=Nat.pow_pos b.pr.pos

theorem Duo27.split (b:Duo27 p h t k l e) :
    2*P (2^k*l^e)=((k:ℤ)+1)*((e:ℤ)+1)*X26 k*l^e ∧
    F (2^k*l^e)=A26 k*F (l^e) ∧
    S (2^k*l^e)=(X26 k-1)*S (l^e) := by
  have hc:=(Nat.coprime_two_left.mpr (b.odd.pow (n:=e))).pow_left k
  rw [P_mul hc,F_mul hc,S_mul hc,P_pp Nat.prime_two,P_pp b.pr,F_two,S_two]
  unfold A26 X26;push_cast
  exact ⟨by rw [pow_succ (2:ℤ) k];ring,by ring,rfl⟩

theorem Duo27.regular (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)^2*F (l^e)=I26 l e*l^e+1 ∧
    ((l:ℤ)-1)*S (l^e)=(l:ℤ)*l^e-1 ∧
    F (l^e)-S (l^e)=l*H (l^e) := by
  exact ⟨(F_exact21 b.pr e).trans (by rw [pow_succ,I26];ring),
    (S_geom b.pr e).trans (by rw [pow_succ];ring),L_pp b.pr e⟩

theorem Duo27.digit (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)*l*H (l^e)=((e:ℤ)*(l-1)-1)*S (l^e)+(e+1:ℤ) := by
  have h1:=b.regular.2.1
  have h2:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h2 ⊢
  linarith only [congrArg (fun z:ℤ=>(e+1:ℤ)*z) h1,h2,
    congrArg (fun z:ℤ=>(l:ℤ)*z) h2]

theorem Duo27.positive (b:Duo27 p h t k l e) : 0<H (l^e) := by
  obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero b.he.ne'
  rw [H,hd,F_step b.pr,add_sub_cancel_right]
  exact f5_pos (Nat.pow_pos b.pr.pos)

theorem Duo27.cross (b:Duo27 p h t k l e) :
    S (2^k*l^e)-u23 (2^k*l^e)=(((k:ℤ)+1-l)*X26 k+l)*H (l^e) := by
  obtain ⟨h1,h2,h3⟩:=b.split
  have h4:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h4 ⊢
  unfold u23
  rw [h1,h2,h3]
  unfold A26
  linarith only [h4,congrArg (fun z:ℤ=>X26 k*z) h4]

theorem Duo27.short (b:Duo27 p h t k l e) : (l:ℤ)<X26 k := by
  have ha:=b.v.abundant
  rw [b.split.2.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at ha
  have hu:(2:ℤ)*↑(2:ℕ)^k=X26 k:=by unfold X26;push_cast;rw [pow_succ];ring
  rw [←mul_assoc,hu] at ha
  have hr:=b.regular.2.1
  have h1:=mul_lt_mul_of_pos_left ha (show 0<(l:ℤ)-1 by have:=b.lp;omega)
  have h2:=congrArg (fun z:ℤ=>(X26 k-1)*z) hr
  have hw:1≤X26 k:=one_le_pow₀ (by decide)
  apply lt_of_mul_lt_mul_right _ (show 0≤(l:ℤ)^e by positivity)
  linarith only [h1,h2,hw]

theorem Duo27.start (b:Duo27 p h t k l e) : l≤k+1 := by
  have h0:=b.v.low.1
  rw [all_divisors b.v.xpos,mul_assoc] at h0
  have h1:0<S (2^k*l^e)-u23 (2^k*l^e):=sub_pos.mpr h0
  rw [b.cross] at h1
  have h2:=pos_of_mul_pos_left h1 b.positive.le
  by_contra! hh
  have h3:=mul_le_mul_of_nonneg_right (show (k:ℤ)+1-l≤-1 by omega)
    (show 0≤X26 k by unfold X26;positivity)
  linarith only [h2,h3,b.short]


end

/-! ### Spread -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e:ℕ}

theorem Duo27.spread (b:Duo27 p h t k l e) :
    (k+1-l)*e≤l := by
  let s:=k+1-l
  have hs:(s:ℤ)=k+1-(l:ℤ):=by unfold s;have:=b.start;omega
  have hX:0<X26 k:=by unfold X26;positivity
  have h0:=b.v.U.1
  have h1:=b.cross
  rw [b.split.2.2,←hs] at h1
  have h2:(s:ℤ)*H (l^e)<S (l^e):=by
    apply lt_of_mul_lt_mul_left _ hX.le
    linarith only [h0,h1,b.regular.2.2,f5_pos b.pos]
  have hl:=b.lp
  by_cases he:e=1
  · subst e
    have hu:H (l^1)=1:=by
      rw [H,F_step b.pr 0,add_sub_cancel_right];norm_num [F,P]
    rw [hu,pponeS17 b.pr,mul_one] at h2
    change s*1≤l
    omega
  have h3:=mul_lt_mul_of_pos_left h2 (show 0<((l:ℤ)-1)*l by
    exact mul_pos (by omega) (by omega))
  have h4:=congrArg (fun z:ℤ=>(s:ℤ)*z) b.digit
  have h5:(s:ℤ)*((e:ℤ)*(l-1)-1)<((l:ℤ)-1)*l:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h3,h4,show 0≤(s:ℤ)*((e:ℤ)+1) by positivity]
  have h6:(s:ℤ)<l-1:=by
    by_contra! hh
    have ha:(l:ℤ)≤e*((l:ℤ)-1)-1:=by
      linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by have:=b.he;omega)
        (show 0≤(l:ℤ)-1 by omega),show (3:ℤ)≤l by omega]
    exact h5.not_ge (mul_le_mul hh ha (by omega) (by omega))
  by_contra! hh
  change l<s*e at hh
  have h7:(l:ℤ)+1≤s*(e:ℤ):=by exact_mod_cast hh
  linarith only [h5,h6,mul_le_mul_of_nonneg_right h7 (show 0≤(l:ℤ)-1 by omega)]

theorem Duo27.flat (b:Duo27 p h t k l e) (h0:k+1=l) :
    2^l≤2*e ∧ e<2^l := by
  have hl:=b.lp
  have h1:=b.cross
  rw [show (k:ℤ)+1-l=0 by omega,zero_mul,zero_add,b.split.2.2] at h1
  have h2:=b.v.lower27
  rw [b.split.2.2] at h2
  have h3:(l:ℤ)*H (l^e)≤e*S (l^e):=by
    apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
    have h4:=S_pp_lower20 b.pr e
    linarith only [b.digit,h4]
  have h4:(X26 k-1)<2*(e:ℤ):=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,h2,h3]
  have he1:((e:ℤ)-1)*S (l^e)<l*H (l^e):=by
    apply lt_of_mul_lt_mul_left _ (show 0≤(l:ℤ)-1 by omega)
    have h5:=mul_nonneg (show 0≤(l:ℤ)-2 by omega) (s5_pos b.pos).le
    linarith only [b.digit,h5,Int.natCast_nonneg e]
  have h5:(e:ℤ)<X26 k:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,he1,b.v.U.1]
  unfold X26 at *
  rw [h0] at h4 h5
  exact ⟨by exact_mod_cast (show (2:ℤ)^l≤2*(e:ℤ) by omega),by exact_mod_cast h5⟩


end

/-! ### Binary -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e:ℕ}

theorem Duo27.smallS (b:Duo27 p h t k l e) :
    S (l^e)≤2*(l:ℤ)^e := by
  have h3:(2:ℤ)≤l:=by have:=b.lp;omega
  apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
  linarith only [b.regular.2.1,mul_le_mul_of_nonneg_right h3
    (show 0≤(l:ℤ)^e by positivity)]

theorem Duo27.binary (b:Duo27 p h t k l e) :
    2^(k+1)≤72*(k+1)^2*(e+1)^3*(l^e)^4 := by
  have hX:0<X26 k:=by unfold X26;positivity
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hs:=s5_pos b.pos
  have hf:=f5_pos b.pos
  have h0:=b.v.use26 (R:=X26 k) (A:=((k:ℤ)+1)*((e:ℤ)+1)*l^e)
    (s:=S (l^e)) (f:=k*F (l^e)) (u:=F (l^e)) (v:=S (l^e)) (M:=1)
    hX (by positivity) hs hf hs.le (fs5 b.pos) (by decide)
    (by rw [b.split.1];ring) (by rw [b.split.2.1,A26];ring) (by rw [b.split.2.2];ring)
  have h1:=mul_le_mul_of_nonneg_left b.smallS
    (show 0≤18*(((k:ℤ)+1)*((e:ℤ)+1)*l^e)^2 by positivity)
  have h2:=mul_le_mul h1 (double_F21 b.pr e) hf.le (by positivity)
  have h3:X26 k≤72*((k:ℤ)+1)^2*((e:ℤ)+1)^3*((l:ℤ)^e)^4:=
    (h0.trans h2).trans_eq (by ring)
  unfold X26 at h3
  exact_mod_cast h3

theorem Duo27.aBound (b:Duo27 p h t k l e) :
    0<A26 k ∧ ((l:ℤ)-1)*(X26 k-1)≤A26 k ∧ A26 k≤((k:ℤ)+1)*X26 k := by
  have hx:1≤X26 k:=one_le_pow₀ (by decide)
  have h1:(l:ℤ)-1≤k:=by have:=b.start;omega
  unfold A26
  refine ⟨by positivity,?_,by linarith only [hx]⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤X26 k-1 by omega),Int.natCast_nonneg k]

theorem Duo27.oddOnly (b:Duo27 p h t k l e) :
    l^e≤18*(k+1)^3*(e+1)^2*l^6*(2^(k+1))^4 := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have h0:=b.v.use26 (R:=(l:ℤ)^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)
    (s:=((l:ℤ)-1)*l*(X26 k-1)) (f:=A26 k*I26 l e) (u:=A26 k)
    (v:=((l:ℤ)-1)*(X26 k-1)) (M:=((l:ℤ)-1)^2)
    hn (by positivity) (by positivity) b.aBound.1 (by positivity) b.aBound.2.1 (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:0<X26 k-1:=by omega
  have h3:0<X26 k:=by omega
  have h4:=b.aBound.2.2
  have h5:X26 k-1≤X26 k:=by omega
  have h6:(l:ℤ)^e≤18*((k:ℤ)+1)^3*((e:ℤ)+1)^2*l^6*X26 k^4:=by
    apply h0.trans
    calc
      _ ≤ 18*((l:ℤ)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)^2*
            ((l:ℤ)*l*X26 k)*(((k:ℤ)+1)*X26 k) := by
          have:=b.aBound.1
          gcongr
      _ = _ := by ring
  unfold X26 at h6
  exact_mod_cast h6


end

/-! ### Joint -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e:ℕ}

theorem Duo27.iBound (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)*l≤I26 l e ∧ I26 l e≤(l:ℤ)^2*((e:ℤ)+1) := by
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have h1:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤e by have:=b.he;omega) hl.le
  have hq:=Int.natCast_pos.mpr b.pr.pos
  unfold I26
  constructor
  · rw [mul_comm _ (l:ℤ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [h1,show (3:ℤ)≤l by have:=b.lp;omega]
  · rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [Int.natCast_nonneg e]

theorem Duo27.joint (b:Duo27 p h t k l e) :
    min (2^(k+1)) (l^e)≤18*(k+1)^2*(e+1)^2*l^6*((k+1)+l^2*(e+1)) := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have ha:=b.aBound.1
  have hi:0<I26 l e:=(mul_pos hl hq).trans_le b.iBound.1
  have hx0:0<X26 k-1:=by omega
  have hx1:0<X26 k:=by omega
  let u:=A26 k+I26 l e*l^e
  have hu:0<u:=by unfold u;positivity
  have h0:=b.v.use26 (R:=X26 k*l^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1))
    (s:=((l:ℤ)-1)*l) (f:=k*I26 l e) (u:=u)
    (v:=((l:ℤ)-1)*(X26 k-1)+((l:ℤ)-1)*l*l^e) (M:=((l:ℤ)-1)^2)
    (by positivity) (by positivity) (by positivity) hu (by positivity)
    (add_le_add b.aBound.2.1 (mul_le_mul_of_nonneg_right b.iBound.1 hn.le)) (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];unfold u A26;ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  let m:=min (X26 k) ((l:ℤ)^e)
  have hm:0≤m:=le_min hx1.le hn.le
  have hu':m*u≤(((k:ℤ)+1)+l^2*((e:ℤ)+1))*(X26 k*l^e):=by
    have h1:=mul_le_mul (show m≤(l:ℤ)^e from min_le_right _ _) b.aBound.2.2 ha.le hn.le
    have h2:=mul_le_mul (show m≤X26 k from min_le_left _ _)
      (mul_le_mul_of_nonneg_right b.iBound.2 hn.le) (mul_pos hi hn).le hx1.le
    unfold u;linarith only [h1,h2]
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:X26 k*l^e≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ)*u:=by
    apply h0.trans;gcongr
  have h3:m≤18*((k:ℤ)+1)^2*((e:ℤ)+1)^2*l^6*(((k:ℤ)+1)+l^2*((e:ℤ)+1)):=by
    apply le_of_mul_le_mul_right _ (mul_pos hx1 hn)
    linarith only [mul_le_mul_of_nonneg_left h2 hm,
      mul_le_mul_of_nonneg_left hu' (show 0≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ) by positivity)]
  unfold m X26 at h3
  exact_mod_cast h3


end

/-! ### Ranges -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e:ℕ}

theorem Duo27.edge (b:Duo27 p h t k l e) (hz:k+1=l) : l<7 ∧ e<32 := by
  obtain ⟨hs,hh⟩:=b.flat hz
  have h0:=b.oddOnly
  rw [hz] at h0
  have hl:=b.lp
  by_cases hg:7≤l
  · have h1:18≤l^2:=(by decide:18≤7^2).trans (Nat.pow_le_pow_left hg 2)
    have h2:2^l≤l^l:=Nat.pow_le_pow_left (by omega) _
    have h3:e+1≤l^l:=(show e+1≤2^l from hh).trans h2
    have h4:l^e≤l^(11+6*l):=by
      apply h0.trans
      calc
        _ ≤ l^2*l^3*(l^l)^2*l^6*(l^l)^4 := by gcongr
        _ = _ := by simp only [←pow_mul,←pow_add];congr 1;ring
    have h5:= (Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h4
    have hl':22+12*l<2^l:=by
      clear * - hg
      induction l, hg using Nat.le_induction with
      | base => decide
      | succ l h ih => rw [pow_succ];omega
    omega
  have h7:l≤5:=by have:=Nat.odd_iff.mp b.odd;omega
  exact ⟨by omega,hh.trans_le (Nat.pow_le_pow_right (by decide) h7)⟩

theorem Duo27.mid (b:Duo27 p h t k l e) (hz:l<k+1) : k+1≤2*l ∧ e+1≤2*l := by
  have he:=b.he
  have hs:=b.spread
  have h1:=Nat.mul_le_mul_left (k+1-l) he
  have h2:=Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)
  have h3:=Nat.odd_iff.mp b.odd

  omega

theorem Duo27.bound (b:Duo27 p h t k l e) (hz:l<k+1) (hh:128≤l) :
    e≤15 ∧ l<608 := by
  obtain ⟨h1,h2⟩:=b.mid hz
  have hl:0<l:=by omega
  have hc:2*l≤l^3:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2≤2^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2))
  have hb:k+1+l^2*(e+1)≤3*l^3:=by
    linarith only [h1,hc,Nat.mul_le_mul_left (l^2) h2]
  have h3:min (2^(k+1)) (l^e)≤l^15:=by
    apply b.joint.trans
    calc
      _ ≤ 18*(2*l)^2*(2*l)^2*l^6*(3*l^3) := by gcongr
      _ = 864*l^13 := by ring
      _ ≤ l^2*l^13 := Nat.mul_le_mul_right _
        ((show 864≤128^2 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^15 := by ring
  have h4:l^15<2^(k+1):=(exp26 (t:=128) (by decide) (by decide) hh).trans_le
    (Nat.pow_le_pow_right (by decide) hz.le)
  have h5:l^e≤l^15:=(min_le_iff.mp h3).resolve_left h4.not_ge
  have h6:=(Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h5
  refine ⟨h6,?_⟩
  have h7:2^l≤l^65:=by
    refine ((Nat.pow_le_pow_right (by decide:0<2) hz.le).trans b.binary).trans ?_
    calc
      _ ≤ 72*(2*l)^2*16^3*(l^15)^4 := by gcongr;omega
      _ = 1179648*l^62 := by ring
      _ ≤ l^3*l^62 := Nat.mul_le_mul_right _
        ((show 1179648≤128^3 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^65 := by ring
  by_contra! hu
  exact h7.not_gt (exp26 (t:=608) (by decide) (by decide) hu)

theorem Duo27.filter (b:Duo27 p h t k l e) :
    2^l≤288*l^2*(e+1)^3*(l^e)^4 := by
  have h0:k+1≤2*l:=by
    rcases eq_or_lt_of_le b.start with he|he
    · omega
    · exact (b.mid he).1
  refine ((Nat.pow_le_pow_right (by decide:0<2) b.start).trans b.binary).trans ?_
  calc
    _ ≤ 72*(2*l)^2*(e+1)^3*(l^e)^4 := by gcongr
    _ = _ := by ring


end

/-! ### Probe -/
section
set_option maxHeartbeats 3200000


def pass27 (G C y δ t:ℕ) : Bool :=
  Nat.ble t 1 || (Nat.beq (Nat.mod (y*C-t*G) (t*y*δ)) 0).not

def test27 (G C U y:ℕ) : Bool :=
  let δ:=y*U-G
  let g:=y/(Nat.gcd y G)
  let limit:=y*C/(G+y*δ)
  band26 (fun i=>pass27 G C y δ (g*(i+1))) (limit/g)

def row27 (G C T:ℕ) : Bool :=
  let U:=T-G
  let i:=G/U
  let j:=(2*G+C)/(2*U)
  Nat.beq U 0 || Nat.ble C (2*U) || band26 (fun a=>test27 G C U (i+1+a)) (j-i)

def tri27 (l e s:ℕ) : Bool :=
  let k:=l+s-1
  row27 (numF26 l e k) (numS26 l e k) (numT26 l e k)

def limit27 (l:ℕ) := if Nat.ble l 6 then 31 else if Nat.ble 128 l then 15 else l

def line27 (l e:ℕ) :=
  (Nat.ble (2^l) (288*l^2*(e+1)^3*(l^e)^4)).not ||
  band26 (fun u=>tri27 l e (base26 l+u)) (l/e+1-base26 l)

def plane27 (l:ℕ) : Bool := band26 (fun j=>line27 l (j+1)) (limit27 l)

def area27 (i n:ℕ) := band26 (fun j=>plane27 (2*(i+j)+3)) n


end

/-! ### Row -/
section
set_option maxHeartbeats 3200000


theorem stride27 {y G t:ℕ} (hy:0<y) (ht:0<t) (hd:y∣t*G) :
    ∃ a:ℕ, t=(y/Nat.gcd y G)*(a+1) := by
  obtain ⟨x,hx⟩:=hd
  have he:(y:ℤ)*x=(G:ℤ)*t:=by rw [←Nat.cast_mul,←hx,mul_comm,Nat.cast_mul]
  obtain ⟨j,hj,_,h0⟩:=primitive18 hy (Int.natCast_pos.mpr ht) he
  obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [ha] at h0
  exact ⟨a,by exact_mod_cast h0⟩

theorem test27_sound {G C U y t:ℕ} (hr:test27 G C U y=true) (hy:0<y)
    (ht:2≤t) (h4:y∣t*G) (h5:t*y*(y*U-G)∣y*C-t*G)
    (h6:t*(G+y*(y*U-G))≤y*C) (hg:0<G) : False := by
  let g:=y/Nat.gcd y G
  have hgp:0<g:=Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hy)
  obtain ⟨a,ha⟩:=stride27 hy (by omega:0<t) h4
  have hb:t≤y*C/(G+y*(y*U-G)):=(Nat.le_div_iff_mul_le (by omega)).mpr h6
  have hc:a+1≤y*C/(G+y*(y*U-G))/g:=by
    apply (Nat.le_div_iff_mul_le hgp).mpr
    rw [mul_comm,←ha];exact hb
  unfold test27 at hr
  dsimp only at hr
  have hw:=band26_sound hr (show a<y*C/(G+y*(y*U-G))/g from hc)
  rw [←ha,pass27,show Nat.ble t 1=false by
    cases hu:Nat.ble t 1 with
    | false => rfl
    | true => have:=Nat.le_of_ble_eq_true hu;omega,
    show Nat.beq (Nat.mod (y*C-t*G) (t*y*(y*U-G))) 0=true from
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h5)] at hw
  contradiction
theorem row27_sound {G C T U y t:ℕ} (hr:row27 G C T=true)
    (hU:U=T-G) (h0:0<U) (h1:2*U<C) (h2:G<y*U) (h3:2*(y*U-G)<C)
    (ht:2≤t) (h4:y∣t*G) (h5:t*y*(y*U-G)∣y*C-t*G)
    (h6:t*(G+y*(y*U-G))≤y*C) (hg:0<G) : False := by
  have hlo:G/U<y:=(Nat.div_lt_iff_lt_mul h0).mpr h2
  have hhi:y≤(2*G+C)/(2*U):=(Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_left_comm];omega)
  have hb:Nat.ble C (2*U)=false:=by
    cases hbc:Nat.ble C (2*U) with
    | false => rfl
    | true => exact (h1.not_ge (Nat.le_of_ble_eq_true hbc)).elim
  unfold row27 at hr
  dsimp only at hr
  rw [←hU,hb,show Nat.beq U 0=false by
    cases he:Nat.beq U 0 with
    | false => rfl
    | true => exact (h0.ne' (Nat.beq_eq.mp he)).elim] at hr
  change band26 (fun a=>test27 G C U (G/U+1+a)) ((2*G+C)/(2*U)-G/U)=true at hr
  have ht':=band26_sound hr (show y-(G/U+1)<(2*G+C)/(2*U)-G/U by omega)
  rw [Nat.add_sub_of_le (by omega:G/U+1≤y)] at ht'
  exact test27_sound ht' ((Nat.zero_le _).trans_lt hlo) ht h4 h5 h6 hg


end

/-! ### Slices -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 0

theorem slab27_0 : area27 0 8=true := by decide +kernel

theorem slab27_8 : area27 8 8=true := by decide +kernel

theorem slab27_16 : area27 16 8=true := by decide +kernel

theorem slab27_24 : area27 24 8=true := by decide +kernel

theorem slab27_32 : area27 32 4=true := by decide +kernel

theorem slab27_36 : area27 36 4=true := by decide +kernel

theorem slab27_40 : area27 40 4=true := by decide +kernel

theorem slab27_44 : area27 44 4=true := by decide +kernel

theorem slab27_48 : area27 48 4=true := by decide +kernel

theorem slab27_52 : area27 52 4=true := by decide +kernel

theorem slab27_56 : area27 56 4=true := by decide +kernel

theorem slab27_60 : area27 60 4=true := by decide +kernel

theorem slab27_64 : area27 64 20=true := by decide +kernel

theorem slab27_84 : area27 84 20=true := by decide +kernel

theorem slab27_104 : area27 104 20=true := by decide +kernel

theorem slab27_124 : area27 124 20=true := by decide +kernel

theorem slab27_144 : area27 144 20=true := by decide +kernel

theorem slab27_164 : area27 164 20=true := by decide +kernel

theorem slab27_184 : area27 184 20=true := by decide +kernel

theorem slab27_204 : area27 204 20=true := by decide +kernel

theorem slab27_224 : area27 224 20=true := by decide +kernel

theorem slab27_244 : area27 244 20=true := by decide +kernel

theorem slab27_264 : area27 264 20=true := by decide +kernel

theorem slab27_284 : area27 284 19=true := by decide +kernel


end

/-! ### Nums -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e:ℕ}

theorem Duo27.nums (b:Duo27 p h t k l e) :
    (numF26 l e k:ℤ)=((l:ℤ)-1)^2*F (2^k*l^e) ∧
    (numS26 l e k:ℤ)=((l:ℤ)-1)^2*S (2^k*l^e) ∧
    (numT26 l e k:ℤ)=((l:ℤ)-1)^2*(2*P (2^k*l^e)) := by
  have hl:=b.pr.one_le
  have hl':1≤(l-1)*(e+1):=Nat.mul_pos (Nat.sub_pos_of_lt b.pr.one_lt) (Nat.succ_pos e)
  have hh:1≤2^(k+1):=Nat.pow_pos (by decide)
  have h0:1≤l*l^e:=Nat.mul_pos b.pr.pos b.pos
  obtain ⟨hP,hF,hS⟩:=b.split
  obtain ⟨hi,hs,_⟩:=b.regular
  unfold A26 at hF
  unfold X26 at hP hF hS
  unfold I26 at hi
  unfold numF26 numS26 numT26
  push_cast [Nat.cast_sub hl',Nat.cast_sub hl,Nat.cast_sub hh,Nat.cast_sub h0]
  rw [hP,hF,hS]
  refine ⟨?_,?_,by ring⟩
  · linarith only [congrArg (fun z:ℤ=>((k:ℤ)*2^(k+1)+1)*z) hi]
  · linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(2^(k+1)-1)*z) hs]


theorem Resonance23.gate27 {x:ℕ} (v:Resonance23 p h t x) :
    2*u23 x<S x ∧ 2*delta23 p x<S x ∧
    ∃ w:ℕ, 0<w ∧ b22 p*S x-t*F x=t*b22 p*delta23 p x*w := by
  obtain ⟨w,d,hw,hd,h1,h2,_,_,_,h3⟩:=v.algebra
  have h4:=le_mul_of_one_le_left (mul_pos v.bp (Int.natCast_pos.mpr hd)).le
    (show 1≤(w:ℤ) by omega)
  have h5:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by have:=v.far;omega) v.U.2.le
  refine ⟨v.lower27,by linarith only [h2,h3,h4,h5],w,hw,?_⟩
  apply mul_left_cancel₀ (Int.natCast_pos.mpr v.pr.pos).ne'
  have h6:=v.gap
  rw [h1,Nat.cast_mul] at h6
  have h7:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
  rw [h7];linarith only [h6]


end

/-! ### Reject -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e t x:ℕ}

theorem Resonance23.reject27 {G C T:ℕ} {M:ℤ}
    (v:Resonance23 p h t x) (hm:0<M)
    (hG:(G:ℤ)=M*F x) (hC:(C:ℤ)=M*S x) (hT:(T:ℤ)=M*(2*P x))
    (hr:row27 G C T=true) : False := by
  let y:=p-1
  have hy:(y:ℤ)=b22 p:=by unfold y b22;have:=v.pr.one_le;omega
  let U:=T-G
  have h0:G<T:=by
    have hw:=mul_pos hm v.U.1
    unfold u23 at hw
    have h1:(G:ℤ)<T:=by linarith only [hG,hT,hw]
    exact_mod_cast h1
  have hu:(U:ℤ)=M*u23 x:=by
    rw [show U=T-G by rfl,Nat.cast_sub h0.le,hG,hT,u23,mul_sub]
  have hd:(y:ℤ)*U-G=M*delta23 p x:=by rw [hy,hu,hG,delta23];ring
  have h2:G<y*U:=by
    have hh:=sub_pos.mp (hd.trans_gt (mul_pos hm v.U.2))
    exact_mod_cast hh
  obtain ⟨ha,hb,w,hw0,hw⟩:=v.gate27
  refine row27_sound (U:=U) (y:=y) hr rfl (Nat.sub_pos_of_lt h0) ?_ h2 ?_ v.far ?_ ?_ ?_ ?_
  · have hh:2*(U:ℤ)<C:=by rw [hu,hC];linarith only [mul_lt_mul_of_pos_left ha hm]
    exact_mod_cast hh
  · have hh:2*((y:ℤ)*U-G)<C:=by rw [hd,hC];linarith only [mul_lt_mul_of_pos_left hb hm]
    exact_mod_cast (show 2*(↑(y*U-G):ℤ)<C by rw [Nat.cast_sub h2.le,Nat.cast_mul];exact hh)
  · have hh:=v.yDiv
    apply Int.natCast_dvd_natCast.mp
    rw [hy,Nat.cast_mul,hG,mul_left_comm]
    exact dvd_mul_of_dvd_right hh _
  · have hc:t*G<y*C:=by
      have hh:t*(G:ℤ)<y*(C:ℤ):=by
        rw [hG,hC,hy]
        have hsl:=v.slope
        linarith only [mul_lt_mul_of_pos_left hsl hm]
      exact_mod_cast hh
    apply Int.natCast_dvd_natCast.mp
    refine ⟨w,?_⟩
    push_cast [Nat.cast_sub hc.le,Nat.cast_sub h2.le]
    rw [hd,hy,hG,hC]
    linarith only [congrArg (fun z:ℤ=>M*z) hw]

  · have hu':t*((G:ℤ)+y*((y:ℤ)*U-G))≤y*(C:ℤ):=by
      rw [hd,hy,hG,hC]
      have h1:=mul_pos (mul_pos (Int.natCast_pos.mpr (by have:=v.far;omega:0<t)) v.bp) v.U.2
      have h2:=le_mul_of_one_le_right h1.le (show 1≤(w:ℤ) by omega)
      linarith only [congrArg (fun z:ℤ=>M*z) hw,mul_le_mul_of_nonneg_left h2 hm.le]
    exact_mod_cast (show (t:ℤ)*((G:ℤ)+y*↑(y*U-G))≤y*(C:ℤ) by
      rw [Nat.cast_sub h2.le,Nat.cast_mul];exact hu')
  · exact Int.natCast_pos.mp (hG.trans_gt (mul_pos hm (f5_pos v.xpos)))

theorem Duo27.reject (b:Duo27 p h t k l e) (h0:tri27 l e (k+1-l)=true) : False := by
  unfold tri27 at h0
  dsimp only at h0
  rw [show l+(k+1-l)-1=k by have:=b.start;omega] at h0
  exact b.v.reject27 (sq_pos_of_pos (show 0<(l:ℤ)-1 by have:=b.lp;omega))
    b.nums.1 b.nums.2.1 b.nums.2.2 h0


end

/-! ### Cover -/
section
set_option maxHeartbeats 3200000


theorem cover27 {i j n:ℕ} (hc:area27 i n=true) (hl:i≤j) (hu:j< i+n) :
    plane27 (2*j+3)=true := by
  have hh:plane27 (2*(i+(j-i))+3)=true:=
    band26_sound (f:=fun u=>plane27 (2*(i+u)+3)) hc (by omega:j-i<n)
  rwa [Nat.add_sub_of_le hl] at hh

theorem slab27_all {j:ℕ} (hj:j<303) : plane27 (2*j+3)=true := by
  by_cases hj0:j<8
  · exact cover27 slab27_0 (by omega) hj0
  by_cases hj8:j<16
  · exact cover27 slab27_8 (by omega) hj8
  by_cases hj16:j<24
  · exact cover27 slab27_16 (by omega) hj16
  by_cases hj24:j<32
  · exact cover27 slab27_24 (by omega) hj24
  by_cases hj32:j<36
  · exact cover27 slab27_32 (by omega) hj32
  by_cases hj36:j<40
  · exact cover27 slab27_36 (by omega) hj36
  by_cases hj40:j<44
  · exact cover27 slab27_40 (by omega) hj40
  by_cases hj44:j<48
  · exact cover27 slab27_44 (by omega) hj44
  by_cases hj48:j<52
  · exact cover27 slab27_48 (by omega) hj48
  by_cases hj52:j<56
  · exact cover27 slab27_52 (by omega) hj52
  by_cases hj56:j<60
  · exact cover27 slab27_56 (by omega) hj56
  by_cases hj60:j<64
  · exact cover27 slab27_60 (by omega) hj60
  by_cases hj64:j<84
  · exact cover27 slab27_64 (by omega) hj64
  by_cases hj84:j<104
  · exact cover27 slab27_84 (by omega) hj84
  by_cases hj104:j<124
  · exact cover27 slab27_104 (by omega) hj104
  by_cases hj124:j<144
  · exact cover27 slab27_124 (by omega) hj124
  by_cases hj144:j<164
  · exact cover27 slab27_144 (by omega) hj144
  by_cases hj164:j<184
  · exact cover27 slab27_164 (by omega) hj164
  by_cases hj184:j<204
  · exact cover27 slab27_184 (by omega) hj184
  by_cases hj204:j<224
  · exact cover27 slab27_204 (by omega) hj204
  by_cases hj224:j<244
  · exact cover27 slab27_224 (by omega) hj224
  by_cases hj244:j<264
  · exact cover27 slab27_244 (by omega) hj244
  by_cases hj264:j<284
  · exact cover27 slab27_264 (by omega) hj264
  exact cover27 slab27_284 (by omega) hj

theorem complete27 {p h t k l e:ℕ} (b:Duo27 p h t k l e) :
    tri27 l e (k+1-l)=true := by
  have he:=b.he
  have hl:=b.lp
  have ho:=Nat.odd_iff.mp b.odd
  have h0:=b.start
  have h1:l<608 ∧ e≤limit27 l ∧ base26 l≤k+1-l:=by
    by_cases hz:k+1=l
    · obtain ⟨hl',he'⟩:=b.edge hz
      have hsmall:Nat.ble l 6=true:=Nat.ble_eq.mpr (by omega)
      simp only [base26,limit27,hsmall,if_true];omega
    have hz':l<k+1:=by omega
    have hw:e≤l:=(Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)).trans b.spread
    by_cases h6:l≤6
    · simp only [base26,limit27,Nat.ble_eq.mpr h6,if_true];omega
    have hb:Nat.ble l 6=false:=by
      cases hm:Nat.ble l 6 with
      | false => rfl
      | true => exact (h6 (Nat.le_of_ble_eq_true hm)).elim
    simp only [base26,limit27,hb,Bool.false_eq_true,if_false]
    by_cases ht:128≤l
    · have hh:=b.bound hz' ht
      rw [if_pos (Nat.ble_eq.mpr ht)];omega
    rw [if_neg (fun h=>ht (Nat.le_of_ble_eq_true h))];omega
  have hh:plane27 l=true:=by
    have hh:=slab27_all (j:=l/2-1) (by omega)
    rwa [show 2*(l/2-1)+3=l by omega] at hh
  unfold plane27 at hh
  have h2:=band26_sound hh (show e-1<limit27 l by omega)
  rw [show e-1+1=e by omega,line27,Nat.ble_eq.mpr b.filter] at h2
  change band26 (fun u=>tri27 l e (base26 l+u)) (l/e+1-base26 l)=true at h2
  have h3:k+1-l≤l/e:=(Nat.le_div_iff_mul_le (by omega)).mpr b.spread
  have h4:=band26_sound h2 (show k+1-l-base26 l<l/e+1-base26 l by omega)
  rwa [Nat.add_sub_of_le h1.2.2] at h4


end

/-! ### Main -/
section
set_option maxHeartbeats 3200000


variable {p h t k l e n x:ℕ}

theorem Duo27.impossible (b:Duo27 p h t k l e) : False := b.reject (complete27 b)

/-- No assumption on t beyond those in the actual resonance identities. -/
theorem Resonance23.support27 (v:Resonance23 p h t x) : 3≤x.primeFactors.card := by
  by_contra! hh
  obtain ⟨k,l,e,hk,he,hl,ho,hx⟩:=v.core25 (by have:=v.support;omega)
  subst x
  exact (show Duo27 p h t k l e from ⟨v,hl,ho,hk,he⟩).impossible

theorem giant_shape27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p x z:ℕ, Special23 n p ∧ 1<z ∧ (p^n.factorization p*x).Coprime z ∧
      n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x ∧
      3≤x.primeFactors.card ∧ z.primeFactors.card+4≤n.primeFactors.card ∧
      (2≤z.primeFactors.card ∨ (z.Prime ∧ p^(n.factorization p+1)<z ∧
        (z:ℤ)*E25 p (n.factorization p) x 2=F (p^n.factorization p*x)+S (p^n.factorization p*x))) := by
  obtain ⟨p,x,z,v,hz,hc,he,r,hs,hu⟩:=giants25 h ha hn hg
  exact ⟨p,x,z,v,hz,hc,he,r,r.support27,by have:=r.support27;omega,hu⟩

theorem five27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) (hr:n.primeFactors.card=5) :
    ∃ p x q:ℕ, Special23 n p ∧ x.primeFactors.card=3 ∧
      n=p^n.factorization p*x*q ∧ q.Prime ∧ p^(n.factorization p+1)<q ∧
      n.factorization q=1 ∧ Tip25 p (n.factorization p) x q 0 := by
  obtain ⟨p,x,q,v,hz,hc,he,r,hs,_⟩:=giants25 h ha hn hg
  have hx:=r.support27
  have hw:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  refine ⟨p,x,q,v,by omega,he,hq,w.simple.1,?_,w⟩
  have hh:=congrArg (fun m:ℕ=>m.factorization q) he
  have h0:=Nat.mul_pos (Nat.pow_pos r.pr.pos (n:=n.factorization p)) r.xpos
  rw [hh,Nat.factorization_mul h0.ne' hq.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hc.symm),zero_add,
    hq.factorization,Finsupp.single_eq_same]

theorem no_single27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤5) (hs:∀ q∈n.primeFactors, q≠2 → n.factorization q≠1) :
    n≤cap23 n.primeFactors.card := by
  by_contra! hg
  obtain ⟨p,x,q,v,_,_,hq,hb,he,w⟩:=five27 h ha hn hg (by have:=giant_support26 h ha hn hg;omega)
  have hw:q∈n.primeFactors:=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,he];decide
  have hu:p≤p^(n.factorization p+1):=Nat.le_self_pow (Nat.succ_pos _).ne' _
  exact hs q hw (by have:=w.v.six25;omega) he


end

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
#print axioms Hit18.pos
#print axioms Hit18.full
#print axioms Hit18.fm
#print axioms Hit18.im
#print axioms Hit18.small
#print axioms Hit18.missS
#print axioms conjecture_odd_multiplicative18
#print axioms M18.pos
#print axioms E18.pos
#print axioms M18.raw
#print axioms E18.raw
#print axioms E18.split
#print axioms U18.eq
#print axioms U18.pos
#print axioms Hit18.line
#print axioms primitive18
#print axioms Hit18.cancel
#print axioms Hit18.radius
#print axioms A18.cop
#print axioms A18.mul
#print axioms B18.mul
#print axioms Hit18.index
#print axioms Index18.P
#print axioms Index18.clear
#print axioms Index18.supplyS
#print axioms Index18.supplyF
#print axioms Index18.factorS
#print axioms Index18.supplyFull
#print axioms Index18.cS
#print axioms Index18.cF
#print axioms Index18.cm
#print axioms Index18.defectS
#print axioms Index18.nontrivial
#print axioms Index18.bound
#print axioms Index18.strictS
#print axioms odd_legacy18
#print axioms odd_coeff18
#print axioms Index18.even
#print axioms Index18.doubleGap
#print axioms Hit18.weight
#print axioms Hit18.tight
#print axioms Hit18.mass
#print axioms Hit18.heavy
#print axioms Hit18.pmin
#print axioms binomial18
#print axioms Hit18.exception
#print axioms Hit18.exceptionOnce
#print axioms Index18.dm
#print axioms Index18.strip
#print axioms Index18.mS
#print axioms Index18.mF
#print axioms Index18.content
#print axioms Hit18.remove
#print axioms Index18.fullS
#print axioms Index18.cover
#print axioms Index18.coverF
#print axioms Hit18.external
#print axioms Hit18.external_iff
#print axioms move_power18
#print axioms Index18.firstGap
#print axioms Index18.secondGap
#print axioms Hit18.dichotomy
#print axioms Hit18.paired
#print axioms fourth_local18
#print axioms four_step18
#print axioms four_mul18
#print axioms four_global18
#print axioms Hit18.twin
#print axioms Index18.four
#print axioms lift18.pos
#print axioms lift18.mul
#print axioms localSlope18
#print axioms slope18
#print axioms Hit18.ratio
#print axioms Hit18.covered
#print axioms Covered18.fullEq
#print axioms Covered18.val
#print axioms Covered18.low
#print axioms Covered18.high
#print axioms Covered18.notfull
#print axioms Covered18.oddS
#print axioms Covered18.oddmod
#print axioms Hit18.strict
#print axioms Hit18.lowerD
#print axioms Covered18.one
#print axioms Covered18.two
#print axioms Hit18.both35
#print axioms Covered18.three
#print axioms Hit18.smallCover
#print axioms low_one18
#print axioms Hit18.budget
#print axioms Covered18.five
#print axioms Hit18.firstOdd
#print axioms Hit18.twoFactors
#print axioms Hit18.layer
#print axioms Hit18.layer2
#print axioms Hit18.lower
#print axioms Hit18.minNumerator
#print axioms Hit18.denominator
#print axioms Hit18.notpower
#print axioms Covered18.bound2
#print axioms Covered18.high9
#print axioms Covered18.high4
#print axioms Covered18.eight
#print axioms Covered18.seven
#print axioms Covered18.half
#print axioms Hit18.half
#print axioms Hit18.reduced
#print axioms conjecture_half18
#print axioms half_alternatives18
#print axioms Prices19.pos
#print axioms Prices19.one
#print axioms Prices19.floor
#print axioms Prices19.pp
#print axioms Prices19.mul
#print axioms Prices19.combine
#print axioms Prices19.finish
#print axioms Prices19.no5
#print axioms Prices19.face
#print axioms Prices19.basic
#print axioms Six19.ival
#print axioms Six19.rmax
#print axioms Six19.formula
#print axioms Six19.keepS
#print axioms Six19.keepF
#print axioms Six19.no3
#print axioms Six19.no3S
#print axioms Six19.no3F
#print axioms Six19.no5
#print axioms Six19.p7
#print axioms Six19.has127
#print axioms Six19.no11sq
#print axioms Six19.first
#print axioms Six19.second
#print axioms two19
#print axioms low72_29
#print axioms low91_73
#print axioms low61_73
#print axioms high7_3
#print axioms high7_4
#print axioms high9_4
#print axioms high9_5
#print axioms high6_6
#print axioms part9_3
#print axioms part6_3
#print axioms part6_4
#print axioms price7_19
#print axioms Six19.noSecond
#print axioms Six19.after2
#print axioms ef19
#print axioms Six19.f8
#print axioms p13_19
#print axioms p127_19
#print axioms Six19.no13
#print axioms Local19.Spay
#print axioms Prices19.cheap
#print axioms Six19.firstCases
#print axioms Six19.primeGap
#print axioms Six19.no11cube
#print axioms val13_cube19
#print axioms val13_four19
#print axioms Six19.nn9
#print axioms Six19.low9
#print axioms price9_19
#print axioms price9b_19
#print axioms Six19.force19
#print axioms Six19.force37
#print axioms Part17.remove19
#print axioms Six19.no7high
#print axioms Six19.no25
#print axioms Six19.no11high
#print axioms Six19.tau
#print axioms Six19.not5exp
#print axioms price6_19
#print axioms Six19.hasSeven
#print axioms witness19
#print axioms unit19
#print axioms minus19
#print axioms faultA19
#print axioms faultB19
#print axioms incompatible19
#print axioms Six19.tail
#print axioms Tail19.h3
#print axioms Tail19.sx
#print axioms Tail19.fx
#print axioms Tail19.div9
#print axioms Six19.div27
#print axioms stripN19
#print axioms Six19.three27
#print axioms Six19.fiveT
#print axioms Six19.fourT
#print axioms Six19.progression
#print axioms Tail19.oddX
#print axioms Tail19.ival
#print axioms Tail19.inherit
#print axioms Tail19.no11
#print axioms SupportSum19.mul
#print axioms SupportSum19.pp
#print axioms Wcount19.mul
#print axioms Signs19.mul
#print axioms signs_three19
#print axioms signs_plus19
#print axioms signs_minus19
#print axioms signs19
#print axioms Signs19.orP
#print axioms equation19
#print axioms Signs19.twist
#print axioms Signs19.flat
#print axioms trichotomy19
#print axioms residue19
#print axioms Six19.countA
#print axioms Six19.countB
#print axioms Six19.variable
#print axioms Hit18.six19
#print axioms Six19.pattern
#print axioms half19
#print axioms conjecture_six19
#print axioms binom20
#print axioms fermat20
#print axioms append20
#print axioms repeatedly20
#print axioms lift20
#print axioms Quiet20.mul
#print axioms two_to_three20
#print axioms clock20
#print axioms frobenius20
#print axioms period20
#print axioms raw20
#print axioms projection20
#print axioms cancel_unit20
#print axioms H_unit20
#print axioms residue20
#print axioms residue_short20
#print axioms Quiet20.obstruction
#print axioms Hit18.digitOne20
#print axioms Hit18.digitTwo20
#print axioms Hit18.digitFour20
#print axioms Hit18.fiveNine20
#print axioms F_unit20
#print axioms transfer20
#print axioms Hit18.digitIff20
#print axioms Hit18.nodouble20
#print axioms Hit18.loss20
#print axioms Hit18.resonant20
#print axioms local_clocks20
#print axioms odd_four20
#print axioms no_quiet20
#print axioms Hit18.cross20
#print axioms grow20
#print axioms raise20
#print axioms coefficient20
#print axioms weight_diff20
#print axioms weight_step20
#print axioms obstruction20
#print axioms weight_down20
#print axioms weight_up20
#print axioms weight_iff20
#print axioms section20
#print axioms section_iff20
#print axioms permutation20
#print axioms unique_class20
#print axioms prime_ray20
#print axioms S_pp_lower20
#print axioms det_step20
#print axioms det_pos20
#print axioms two_implies_all20
#print axioms fp5_exponent20
#print axioms tau_prime_forces_ratio20
#print axioms tau5_extract20
#print axioms two_solutions_only_dyadic20
#print axioms Grid20.flip
#print axioms Grid20.cop
#print axioms Grid20.tail
#print axioms Hit20.flip
#print axioms Grid20.weight
#print axioms Grid20.lock
#print axioms Grid20.index
#print axioms decline20
#print axioms Grid20.up
#print axioms Grid20.diagonal
#print axioms Grid20.sameFirst
#print axioms Grid20.tilt
#print axioms Grid20.wing
#print axioms Grid20.inside
#print axioms Grid20.slotBound
#print axioms Grid20.inject
#print axioms Grid20.count
#print axioms Hit18.crossOne20
#print axioms Hit18.collapse20
#print axioms clock_obstruction20
#print axioms conjecture_clock20
#print axioms two_indices20
#print axioms bern21
#print axioms doubling21
#print axioms exchange_step21
#print axioms exchange21
#print axioms power_growth21
#print axioms high_shift21
#print axioms low_shift21
#print axioms Pair21.q3
#print axioms Pair21.pq
#print axioms Pair21.px
#print axioms Pair21.qx
#print axioms Pair21.big
#print axioms ratio21
#print axioms F_exact21
#print axioms T21.low
#print axioms Pair21.cancel
#print axioms Pair21.posK
#print axioms Pair21.posR
#print axioms Pair21.posN
#print axioms Pair21.capN
#print axioms Pair21.exactQ
#print axioms nonzero_single21
#print axioms double_F21
#print axioms axis_limit21
#print axioms slope_pos21
#print axioms high_pos21
#print axioms Pair21.notzero
#print axioms algebraic_gap21
#print axioms Pair21.lowerBlock
#print axioms Pair21.upperBlock
#print axioms Pair21.height
#print axioms two_prime_height21
#print axioms local_step21
#print axioms local_five21
#print axioms local_three21
#print axioms local_two21
#print axioms local_rest21
#print axioms sharp21
#print axioms sharp_attained21
#print axioms global21
#print axioms Pair21.sixth
#print axioms Pair21.indices
#print axioms sixth_power21
#print axioms rectangle21
#print axioms slope_insert22
#print axioms tangent22
#print axioms scale_slope22
#print axioms Block22.pr
#print axioms Block22.pn
#print axioms Block22.pb
#print axioms Block22.pu
#print axioms Block22.bu
#print axioms Block22.py
#print axioms Block22.pw
#print axioms Block22.pk
#print axioms Block22.pc
#print axioms Block22.rest
#print axioms Block22.split
#print axioms cut22
#print axioms Block22.tot
#print axioms Block22.mult
#print axioms Block22.tau
#print axioms Block22.ay
#print axioms Block22.lhs
#print axioms Block22.rightF
#print axioms Block22.rightS
#print axioms Block22.cancel
#print axioms Block22.force
#print axioms Block22.core
#print axioms Block22.ub
#print axioms Block22.forceTau
#print axioms Block22.tangent
#print axioms Block22.boost
#print axioms Block22.singleBoost
#print axioms Block22.crux
#print axioms Block22.bad
#print axioms Block22.oddBoost
#print axioms Block22.good
#print axioms Block22.swap
#print axioms Block22.forceIndex
#print axioms Block22.notzero
#print axioms Block22.radLe
#print axioms Block22.cLe
#print axioms Block22.min
#print axioms singleton22
#print axioms doubleton22
#print axioms Block22.universal
#print axioms Block22.d
#print axioms min_block22
#print axioms tot_le22
#print axioms Block22.rad
#print axioms Block22.rad_drop
#print axioms Block22.tot_pos
#print axioms Block22.tot_drop
#print axioms Block22.ladder
#print axioms full22
#print axioms ladder22
#print axioms local_weight22
#print axioms Block22.weight
#print axioms first22
#print axioms Block22.absorb
#print axioms Block22.mass
#print axioms block_height22
#print axioms radical_height22
#print axioms top_exponent22
#print axioms finite_strip22
#print axioms Block22.primes
#print axioms Block22.unit
#print axioms Block22.copx
#print axioms Block22.tc
#print axioms Block22.tau_pos
#print axioms Block22.tau_two
#print axioms State23.cop
#print axioms State23.pos
#print axioms State23.tau
#print axioms State23.absorb
#print axioms State23.n_absorb
#print axioms State23.fresh
#print axioms State23.notice
#print axioms State23.n_notice
#print axioms tailS23
#print axioms tailF23
#print axioms gap_eq23
#print axioms Block22.resEq
#print axioms State23.res
#print axioms State23.strict
#print axioms State23.far_bound
#print axioms Block22.force23
#print axioms Block22.tangent23
#print axioms Block22.inc23
#print axioms Block22.nonneg23
#print axioms Block22.pair23
#print axioms Block22.bad23
#print axioms one23
#print axioms Resonance23.tp
#print axioms Resonance23.bp
#print axioms Resonance23.gap
#print axioms Resonance23.delta
#print axioms Resonance23.small
#print axioms State23.min
#print axioms State23.singleton
#print axioms State23.separate
#print axioms State23.move
#print axioms State23.cascade
#print axioms cascade23
#print axioms tau_erase23
#print axioms Special23.base
#print axioms Special23.heavy
#print axioms Special23.others
#print axioms Special23.unique
#print axioms bound23
#print axioms cap_bound23
#print axioms Resonance23.U
#print axioms Resonance23.yDiv
#print axioms Resonance23.algebra
#print axioms Resonance23.values
#print axioms Resonance23.low
#print axioms Resonance23.support
#print axioms Resonance23.abundant
#print axioms Special23.four
#print axioms dichotomy23
#print axioms giants23
#print axioms short23
#print axioms three23
#print axioms loss24_eq
#print axioms Block22.res_eq24
#print axioms State23.res24_le
#print axioms State23.res24_lt
#print axioms State23.horizon
#print axioms State23.weightC
#print axioms State23.top24
#print axioms State23.rise24
#print axioms State23.floor24
#print axioms State23.nozero24
#print axioms State23.step24
#print axioms Resonance23.large24
#print axioms Resonance23.upper24
#print axioms Resonance23.approx24
#print axioms Resonance23.start24
#print axioms Resonance23.half24
#print axioms Resonance23.cpos24
#print axioms Resonance23.scale24
#print axioms Resonance23.noLoss24
#print axioms Resonance23.all_small24
#print axioms Resonance23.higher24
#print axioms Resonance23.final24
#print axioms Resonance23.coeff24pos
#print axioms Resonance23.stage24
#print axioms State23.advance24
#print axioms State23.cascade24
#print axioms Resonance23.cascade24
#print axioms compress24
#print axioms Resonance23.eighth
#print axioms Resonance23.eight
#print axioms Special23.cost24
#print axioms Special23.local24
#print axioms Special23.square24
#print axioms light_tau24
#print axioms light_square24
#print axioms tau_square24
#print axioms tau24
#print axioms exponents24
#print axioms Block22.charge24
#print axioms Block22.entire24
#print axioms entire24
#print axioms divisor_height24
#print axioms tower24
#print axioms ceiling24_mono
#print axioms bounded24
#print axioms finite24
#print axioms Resonance23.linear25
#print axioms Resonance23.const25
#print axioms Resonance23.est25
#print axioms Resonance23.floor25
#print axioms Tip25.pos
#print axioms Tip25.tail
#print axioms Tip25.first
#print axioms Tip25.big
#print axioms Tip25.upper
#print axioms affine_elimination25
#print axioms Tip25.eliminate
#print axioms Tip25.square
#print axioms Tip25.cube
#print axioms Resonance23.six25
#print axioms Tip25.cost2
#print axioms Resonance23.reserve25
#print axioms Tip25.cost3
#print axioms Tip25.light
#print axioms Special23.shape25
#print axioms Special23.parts25
#print axioms F_double25
#print axioms odd_square25
#print axioms odd_gain25
#print axioms odd_binary25
#print axioms Resonance23.parity25
#print axioms Resonance23.oddExponent25
#print axioms two_prime_parts25
#print axioms Resonance23.core25
#print axioms Resonance23.evenCore25
#print axioms Tip25.simple
#print axioms giants25
#print axioms four25
#print axioms odd_four25
#print axioms scale26
#print axioms Resonance23.use26
#print axioms Bi26.lp
#print axioms Bi26.pos
#print axioms Bi26.split
#print axioms Bi26.regular
#print axioms Bi26.digit
#print axioms Bi26.positive
#print axioms Bi26.cross
#print axioms Bi26.short
#print axioms Bi26.start
#print axioms Bi26.spread
#print axioms Bi26.flat
#print axioms Bi26.smallS
#print axioms Bi26.binary
#print axioms Bi26.aBound
#print axioms Bi26.oddOnly
#print axioms Bi26.iBound
#print axioms Bi26.joint
#print axioms exp26
#print axioms Bi26.edge
#print axioms Bi26.mid
#print axioms Bi26.bound
#print axioms band26_sound
#print axioms cover26
#print axioms row26_sound
#print axioms slab26_0
#print axioms slab26_20
#print axioms slab26_40
#print axioms slab26_60
#print axioms slab26_80
#print axioms slab26_100
#print axioms slab26_120
#print axioms slab26_140
#print axioms slab26_160
#print axioms slab26_180
#print axioms slab26_200
#print axioms slab26_220
#print axioms slab26_240
#print axioms slab26_260
#print axioms Bi26.nums
#print axioms Resonance23.gate26
#print axioms Resonance23.reject26
#print axioms Bi26.reject
#print axioms slab26_all
#print axioms complete26
#print axioms Bi26.impossible
#print axioms Resonance23.three26
#print axioms giant_support26
#print axioms four26
#print axioms four_count26
#print axioms Resonance23.lower27
#print axioms Duo27.lp
#print axioms Duo27.pos
#print axioms Duo27.split
#print axioms Duo27.regular
#print axioms Duo27.digit
#print axioms Duo27.positive
#print axioms Duo27.cross
#print axioms Duo27.short
#print axioms Duo27.start
#print axioms Duo27.spread
#print axioms Duo27.flat
#print axioms Duo27.smallS
#print axioms Duo27.binary
#print axioms Duo27.aBound
#print axioms Duo27.oddOnly
#print axioms Duo27.iBound
#print axioms Duo27.joint
#print axioms Duo27.edge
#print axioms Duo27.mid
#print axioms Duo27.bound
#print axioms Duo27.filter
#print axioms stride27
#print axioms test27_sound
#print axioms row27_sound
#print axioms slab27_0
#print axioms slab27_8
#print axioms slab27_16
#print axioms slab27_24
#print axioms slab27_32
#print axioms slab27_36
#print axioms slab27_40
#print axioms slab27_44
#print axioms slab27_48
#print axioms slab27_52
#print axioms slab27_56
#print axioms slab27_60
#print axioms slab27_64
#print axioms slab27_84
#print axioms slab27_104
#print axioms slab27_124
#print axioms slab27_144
#print axioms slab27_164
#print axioms slab27_184
#print axioms slab27_204
#print axioms slab27_224
#print axioms slab27_244
#print axioms slab27_264
#print axioms slab27_284
#print axioms Duo27.nums
#print axioms Resonance23.gate27
#print axioms Resonance23.reject27
#print axioms Duo27.reject
#print axioms cover27
#print axioms slab27_all
#print axioms complete27
#print axioms Duo27.impossible
#print axioms Resonance23.support27
#print axioms giant_shape27
#print axioms five27
#print axioms no_single27

end OeisA245212
