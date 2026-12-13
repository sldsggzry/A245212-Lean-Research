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

end OeisA245212

/-! ## Round 38. A uniform strict rise above every single odd factor
This is not a proof of the unrestricted conjecture.
Original target quoted for comparison only:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000


/-! ### Count -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

theorem Hit18.five38 (h:Hit18 k m) : 4<m.divisors.card:=by
  by_contra! ht
  obtain ⟨p,q,hp,hq,hneq⟩:=Finset.one_lt_card_iff.mp h.twoFactors
  obtain ⟨hp',hp0,_⟩:=Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq0,_⟩:=Nat.mem_primeFactors.mp hq
  have hp1:=hp'.one_lt
  have hq1:=hq'.one_lt
  have hm:=h.big
  have hpm:p<m:=lt_of_le_of_ne (Nat.le_of_dvd h.pos hp0) (by
    intro he
    rw [←he] at hq0
    exact hneq ((Nat.dvd_prime hp').mp hq0|>.resolve_left hq'.ne_one).symm)
  have hqm:q<m:=lt_of_le_of_ne (Nat.le_of_dvd h.pos hq0) (by
    intro he
    rw [←he] at hp0
    exact hneq ((Nat.dvd_prime hq').mp hp0|>.resolve_left hp'.ne_one))
  have hs:({1,p,q,m}:Finset ℕ)⊆m.divisors:=by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h.pos.ne'⟩
    rcases hx with rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact hp0
    · exact hq0
    · exact dvd_refl _
  have h1:(1:ℕ)∉({p,q,m}:Finset ℕ):=by simp;omega
  have h2:p∉({q,m}:Finset ℕ):=by simp;omega
  have h3:q∉({m}:Finset ℕ):=by simp;omega
  have hc:({1,p,q,m}:Finset ℕ).card=4:=by
    rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem h3,card_singleton]
  have hd:=Finset.eq_of_subset_of_card_le hs (by omega)
  have h4:m.divisors.card=4:=by rw [←hd,hc]
  have hi:(2:ℤ)∣F m-S m:=(dvd_pow_self _ (Nat.succ_ne_zero _)).trans
      (dyadic_obstruction k h.odd h.eq)
  rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,←hd] at hi
  simp only [sum_insert h1,sum_insert h2,sum_insert h3,sum_singleton,P,
    hp'.divisors,hq'.divisors,h4] at hi
  simp [hp'.ne_one.symm,hq'.ne_one.symm] at hi
  have h5:=Nat.odd_iff.mp (h.odd.of_dvd_nat hp0)
  have h6:=Nat.odd_iff.mp (h.odd.of_dvd_nat hq0)
  have h7:=Nat.odd_iff.mp h.odd
  omega

theorem Hit18.more38 (h:Hit18 k m) {u:Finset ℕ} (hd:u⊆m.divisors) (hl:u.card≤4):
    (∑ x∈u,(x:ℤ))<S m:=by
  have h1:u⊂m.divisors:=⟨hd,fun hh=>by have:=card_le_card hh;have:=h.five38;omega⟩
  have h2:=Finset.sdiff_nonempty.mpr h1.2
  have h3:0<∑ x∈m.divisors\u,(x:ℤ):=by
    refine Finset.sum_pos (fun x hx=> ?_) h2
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_sdiff.mp hx).1) h.pos
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,←sum_sdiff hd]
  exact lt_add_of_pos_left _ h3


end
#print axioms Hit18.five38
#print axioms Hit18.more38

/-! ### Lattice -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

theorem Hit18.rectangle38 (h:Hit18 k m) (hd:1<d) (hu:1<u) (hne:d≠u) (hm:d*u∣m):
    ((d:ℤ)+1)*(u+1)*m<d*(u:ℤ)*S m:=by
  obtain ⟨z,hz⟩:=hm
  have hx:0<z:=Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hz;have:=h.pos;omega)
  let D:Finset ℕ:={z,d*z,u*z,m}
  have hh:D⊆m.divisors:=by
    intro i hi
    simp only [D,mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h.pos.ne'⟩
    rcases hi with rfl|rfl|rfl|rfl
    · rw [hz];exact dvd_mul_left _ _
    · exact ⟨u,hz.trans (by ring)⟩
    · exact ⟨d,hz.trans (by ring)⟩
    exact dvd_refl _
  have h1:z<d*z:=lt_mul_of_one_lt_left hx hd
  have h2:z<u*z:=lt_mul_of_one_lt_left hx hu
  have h3:d*z<m:=by rw [hz,mul_right_comm];exact lt_mul_of_one_lt_right (by omega) hu
  have h4:u*z<m:=by rw [hz,mul_assoc];exact lt_mul_of_one_lt_left (by omega) hd
  have h5:d*z≠u*z:=fun he=>hne (Nat.eq_of_mul_eq_mul_right hx he)
  have hv:z∉({d*z,u*z,m}:Finset ℕ):=by simp;omega
  have hw:d*z∉({u*z,m}:Finset ℕ):=by simp;omega
  have hl:u*z∉({m}:Finset ℕ):=by simp;omega
  have ht:=h.more38 hh (by unfold D;rw [card_insert_of_notMem hv,card_insert_of_notMem hw,
    card_insert_of_notMem hl,card_singleton])
  simp only [D,sum_insert hv,sum_insert hw,sum_insert hl,sum_singleton,Nat.cast_mul] at ht
  have hz':(m:ℤ)=d*(u:ℤ)*z:=by exact_mod_cast hz
  have h6:=mul_lt_mul_of_pos_left ht (show 0<(d:ℤ)*u by positivity)
  linarith only [h6,congrArg (fun x:ℤ=>((d:ℤ)+u+1)*x) hz']

theorem Hit18.triangle38 (h:Hit18 k m) (hd:1<d) (hm:d*d∣m):
    ((d:ℤ)^2+d+1)*m<(d:ℤ)^2*S m:=by
  obtain ⟨z,hz⟩:=hm
  have hx:0<z:=Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hz;have:=h.pos;omega)
  let D:Finset ℕ:={z,d*z,m}
  have hh:D⊆m.divisors:=by
    intro i hi
    simp only [D,mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h.pos.ne'⟩
    rcases hi with rfl|rfl|rfl
    · rw [hz];exact dvd_mul_left _ _
    · exact ⟨d,hz.trans (by ring)⟩
    exact dvd_refl _
  have h1:z<d*z:=lt_mul_of_one_lt_left hx hd
  have h2:d*z<m:=by rw [hz,mul_assoc];exact lt_mul_of_one_lt_left (by omega) hd
  have hv:z∉({d*z,m}:Finset ℕ):=by simp;omega
  have hw:d*z∉({m}:Finset ℕ):=by simp;omega
  have ht:=h.more38 hh (by unfold D;rw [card_insert_of_notMem hv,card_insert_of_notMem hw,card_singleton];decide)
  simp only [D,sum_insert hv,sum_insert hw,sum_singleton,Nat.cast_mul] at ht
  have hz':(m:ℤ)=(d:ℤ)^2*z:=by rw [sq];exact_mod_cast hz
  have h3:=mul_lt_mul_of_pos_left ht (show 0<(d:ℤ)^2 by positivity)
  linarith only [h3,congrArg (fun x:ℤ=>((d:ℤ)+1)*x) hz']


end
#print axioms Hit18.rectangle38
#print axioms Hit18.triangle38

/-! ### Height -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

structure Close38 (k m d:ℕ) : Prop extends Hit18 k m where
  floor:2≤k
  two:1<d
  dvd:d∣m
  close:(d:ℤ)*M18 k*S m≤((d:ℤ)+1)*(M18 k+1)*(m:ℤ)

theorem table38 {k:ℕ} (h:4≤k): (k+1)*(k+2)≤M18 k:=by
  induction k,h using Nat.le_induction with
  | base=>decide
  | succ k hk ih=>
    have hi:M18 (k+1)=2*M18 k+1:=by
      have hu:=M18.pos k
      unfold M18 at *
      rw [pow_succ _ (k+1)]
      omega
    rw [hi]
    nlinarith only [ih,hk]

theorem Close38.arith (v:Close38 k m d):
    (d:ℤ)*((M18 k:ℤ)-k-1)<E18 k:=by
  have hM:=M18.pos k
  have hm:=v.toHit18.pos
  have hd:=v.two
  have h1:=mul_lt_mul_of_pos_left v.toHit18.lower (show 0<(d:ℤ)*M18 k by positivity)
  have h2:=mul_le_mul_of_nonneg_left v.close (Int.natCast_nonneg (E18 k))
  have h3:(E18 k:ℤ)=k*(M18 k:ℤ)+(k+1):=by rw [E18.split];push_cast;rfl
  rw [h3] at h1 h2 ⊢
  apply lt_of_mul_lt_mul_right _ (show 0≤((M18 k:ℤ)+1)*m by positivity)
  linarith only [h1,h2]

theorem Close38.small (v:Close38 k m d):
    (k=2 ∧ d≤4) ∨ (k=3 ∧ d≤4) ∨ (4≤k ∧ d≤k):=by
  have h1:=v.arith
  rcases (show k=2 ∨ k=3 ∨ 4≤k by have:=v.floor;omega) with h|h|h
  · subst k
    norm_num [M18,E18] at h1
    omega
  · subst k
    norm_num [M18,E18] at h1
    omega
  refine Or.inr (Or.inr ⟨h,?_⟩)
  have h2:((k:ℤ)+1)*(k+2)≤M18 k:=by exact_mod_cast table38 h
  have h3:(E18 k:ℤ)=k*(M18 k:ℤ)+(k+1):=by rw [E18.split];push_cast;rfl
  have h4:0≤(M18 k:ℤ)-k-1:=by nlinarith only [h2,Int.natCast_nonneg k]
  by_contra! h5
  have h6:=mul_le_mul_of_nonneg_right (show (k:ℤ)+1≤d by omega) h4
  linarith only [h1,h2,h3,h6]

theorem Close38.below (v:Close38 k m d) : d+1<M18 k:=by
  rcases v.small with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨hk,hd⟩
  · norm_num [M18];omega
  · norm_num [M18];omega
  nlinarith [table38 hk]

theorem Close38.square (v:Close38 k m d) (hc:d∣M18 k) : d*(d+1)≤M18 k:=by
  have h3:Odd d:=v.odd.of_dvd_nat v.dvd
  have h4:=v.two
  rw [Nat.odd_iff] at h3
  rcases v.small with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨hk,hd⟩
  · have h:d=3:=by omega
    subst d
    norm_num [M18] at hc
  · have h:d=3:=by omega
    subst d
    decide
  exact le_trans (Nat.mul_le_mul (Nat.le_succ_of_le hd) (by omega)) (table38 hk)


end
#print axioms table38
#print axioms Close38.arith
#print axioms Close38.small
#print axioms Close38.below
#print axioms Close38.square

/-! ### Geometry -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

theorem Close38.stop (v:Close38 k m d) (hu:1<u) (hv:d*u∣m) (hl:u≤M18 k):u=d:=by
  have hM:=M18.pos k
  have hm:=v.toHit18.pos
  by_contra hn
  have h1:=mul_lt_mul_of_pos_left (v.toHit18.rectangle38 v.two hu (Ne.symm hn) hv)
    (Int.natCast_pos.mpr hM)
  have h2:=mul_le_mul_of_nonneg_left v.close (Int.natCast_nonneg u)
  have h3:=mul_le_mul_of_nonneg_right (show (u:ℤ)≤M18 k by exact_mod_cast hl)
    (show 0≤((d:ℤ)+1)*m by positivity)
  linarith only [h1,h2,h3]

theorem Close38.repeat (v:Close38 k m d) (hv:d*d∣m) : M18 k<d*(d+1):=by
  have hM:=M18.pos k
  have hm:=v.toHit18.pos
  have h1:=mul_lt_mul_of_pos_left (v.toHit18.triangle38 v.two hv) (Int.natCast_pos.mpr hM)
  have h2:=mul_le_mul_of_nonneg_left v.close (Int.natCast_nonneg d)
  by_contra! hn
  have h3:=mul_le_mul_of_nonneg_right (show (d:ℤ)*(d+1)≤M18 k by exact_mod_cast hn)
    (Int.natCast_nonneg m)
  linarith only [h1,h2,h3]

theorem Close38.coprime (v:Close38 k m d) (he:m=d*u):u.Coprime (M18 k):=by
  by_contra hn
  obtain ⟨p,hp,h1,h2⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have h3:d*p∣m:=he.symm ▸ mul_dvd_mul_left d h1
  have h4:=v.stop hp.one_lt h3 (Nat.le_of_dvd (M18.pos k) h2)
  subst p
  exact (v.repeat h3).not_ge (v.square h2)

theorem Close38.lone (v:Close38 k m d):¬m∣d*σ 1 (2^k*m):=by
  intro ht
  obtain ⟨u,he⟩:=v.dvd
  have h0:u∣σ 1 (2^k*m):=Nat.dvd_of_mul_dvd_mul_left (by have:=v.two;omega:0<d)
    (by rw [←he];exact ht)
  have h1:σ 1 (2^k*m)=M18 k*σ 1 m:=by
    have h2:=S_mul ((Nat.coprime_two_left.mpr v.odd).pow_left k)
    rw [S_two,←M18.raw] at h2
    exact_mod_cast h2
  rw [h1] at h0
  obtain ⟨l,hl⟩:=(v.coprime he).dvd_of_dvd_mul_left h0
  have hr:(d:ℤ)*S m=(l:ℤ)*m:=by
    unfold S;rw [hl,he,Nat.cast_mul,Nat.cast_mul];ring
  have h2:=v.toHit18.minNumerator v.dvd hr
  have h3:=(v.below)
  have hm:=v.toHit18.pos
  have h4:(M18 k:ℤ)*(d+3)≤M18 k*(l:ℤ):=by
    exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  have h5:((d:ℤ)+1)*(M18 k+1)<M18 k*(l:ℤ):=by linarith only [h4,show (d:ℤ)+1<M18 k by omega,Int.natCast_nonneg (M18 k)]
  linarith only [mul_lt_mul_of_pos_right h5 (Int.natCast_pos.mpr hm),v.close,
    congrArg (fun t:ℤ=>M18 k*t) hr]


end
#print axioms Close38.stop
#print axioms Close38.repeat
#print axioms Close38.coprime
#print axioms Close38.lone

/-! ### Denom -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u s N Y:ℕ}

theorem Hit18.close38 (v:Hit18 k m) (hk:2≤k) (hd:1<d) (hx:d∣m)
    (h:(d:ℤ)*S (2^k*m)≤2*(d+1)*((2^k*m:ℕ):ℤ)) :
    Close38 k m d:=by
  refine ⟨v,hk,hd,hx,?_⟩
  rw [S_mul ((Nat.coprime_two_left.mpr v.odd).pow_left _),S_two,←M18.raw] at h
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have hu:(M18 k:ℤ)+1=2*(2:ℤ)^k:=by rw [M18.raw,pow_succ];ring
  rw [hu]
  linarith only [h]

theorem Hit18.odd_gap38 (v:Hit18 k m) (hk:2≤k) (hd:1<d)
    (hx:d∣m) (hc:m∣d*σ 1 (2^k*m)):
    2*(d+1)*((2^k*m:ℕ):ℤ)<(d:ℤ)*S (2^k*m):=by
  by_contra! hl
  exact (v.close38 hk hd hx hl).lone hc

theorem Hit18.price38 (v:Hit18 k m) (hk:2≤k) (hd:1<d) (a:ℕ) (hOdd:Odd d)
    (hdv:2^a*d∣2^k*m) (hr:2^a*d*σ 1 (2^k*m)=Y*(2^k*m)):
    2*(2^a*d)+2^(a+1)<Y:=by
  have ho:=Nat.coprime_two_right.mpr v.odd
  have ht:d∣m:=by
    have h0:d∣2^k*m:=(dvd_mul_left _ _).trans hdv
    -- A factor of the odd part is required; its oddness is supplied separately.
    exact ((Nat.coprime_two_right.mpr hOdd).pow_right k).dvd_of_dvd_mul_left h0
  have hh:m∣d*σ 1 (2^k*m):=by
    apply (ho.pow_right a).dvd_of_dvd_mul_left
    rw [←mul_assoc,hr]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h1:=v.odd_gap38 hk hd ht hh
  have h2:2*(d+1)*(2^k*m)<d*σ 1 (2^k*m):=by exact_mod_cast h1
  have h3:=Nat.mul_lt_mul_of_pos_left h2 (show 0<2^a by positivity)
  rw [←mul_assoc (2^a) d,hr] at h3
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^k*m))
  exact lt_of_eq_of_lt (by ring) h3

theorem Hit18.no_thirds38 (v:Hit18 k m) (hk:2≤k) :3*S (2^k*m)≠8*((2^k*m:ℕ):ℤ):=by
  intro hr
  have hn:3*σ 1 (2^k*m)=8*(2^k*m):=by exact_mod_cast hr
  have he:3∣2^k*m:=(by decide:Nat.Coprime 3 8).dvd_of_dvd_mul_left
    (by rw [←hn];exact dvd_mul_right _ _)
  have hi:=v.price38 hk (by decide:1<3) 0 (by decide) (by simpa using he) (Y:=8) (by simpa using hn)
  omega


end
#print axioms Hit18.close38
#print axioms Hit18.odd_gap38
#print axioms Hit18.price38
#print axioms Hit18.no_thirds38

/-! ### Model -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

structure Ray38 (k p u:ℕ) : Prop where
  prime:p.Prime
  hit:Hit18 k (p*u)
  cop:p.Coprime u
  big:1<u

theorem Ray38.tt (v:Ray38 k p u): (p*u).divisors.card=2*u.divisors.card:=by
  rw [v.cop.card_divisors_mul,v.prime.divisors,card_insert_of_notMem (by simp [v.prime.ne_one.symm]),card_singleton]

theorem Ray38.base (v:Ray38 k p u):0<u ∧ 3≤u.divisors.card ∧ Odd u:=by
  have h:=v.hit.five38
  rw [v.tt] at h
  exact ⟨by have:=v.big;omega,by omega,v.hit.odd.of_dvd_nat (dvd_mul_left _ _)⟩

theorem Ray38.id (v:Ray38 k p u):
    ((2*(p:ℤ)-k)*u.divisors.card-(p+1))*M18 k*u =
      ((k:ℤ)+1)*u.divisors.card*u + E18 k*(2*p+1)*H u + M18 k*(p+1)*(S u-u):=by
  have h:=v.hit.line
  have hp:F p=1+2*(p:ℤ):=by simpa using pponeF17 v.prime
  have hs:S p=1+(p:ℤ):=by simpa using pponeS17 v.prime
  have hP:P p=2*(p:ℤ):=by simpa using (show P (p^1)=2*(p:ℤ) by rw [P_pp v.prime];norm_num;ring)
  unfold H at *
  rw [P_mul v.cop,F_mul v.cop,S_mul v.cop,hp,hs,hP] at h
  have he:(E18 k:ℤ)=k*(M18 k:ℤ)+(k+1):=by rw [E18.split];push_cast;rfl
  unfold P at h ⊢
  rw [he] at h ⊢
  linarith only [h]

theorem Ray38.positive (v:Ray38 k p u): 0<(2*(p:ℤ)-k)*u.divisors.card-(p+1):=by
  have h:=v.id
  have ht:=v.base.2.1
  have hu:=v.base.1
  have he:=H_pos v.big
  have hf:=sub_nonneg.mpr (sigma_base6 hu)
  have h0:0<((k:ℤ)+1)*u.divisors.card*u:=by positivity
  have h1:0<(2*(p:ℤ)-k)*u.divisors.card-(p+1):=by
    have h2:0<((2*(p:ℤ)-k)*u.divisors.card-(p+1))*M18 k*u:=by rw [h]; positivity
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h2 (by positivity)) (by positivity)
  exact h1

theorem margin38 (hu:0<u):
    H u≤((u.divisors.card:ℤ)-1)*(S u-u):=by
  have hs:S u=(∑ d∈u.properDivisors,(d:ℤ))+u:=by
    rw [S,ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,
        Nat.cast_add,Nat.cast_sum]
  rw [H,F_decompose hu,add_sub_cancel_left,hs,add_sub_cancel_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨p,hp,x,hx,_,_,ht⟩:=layer_loss6 hu hd
  have h1:=tau_floor6 hx
  have h2:0<2^x.primeFactors.card:=Nat.pow_pos (by decide)
  rw [P,mul_comm (d:ℤ)]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

theorem margin2_38 (hu:1<u) (hw:2≤u.primeFactors.card):
    H u<((u.divisors.card:ℤ)-2)*(S u-u):=by
  have h0:0<u:=by omega
  have h:=support_cut6 hu hw
  dsimp only at h
  rw [D_eq h0,P] at h
  have h2:(2:ℤ)≤(2:ℤ)^(u.primeFactors.card-1):=by
    simpa using pow_le_pow_right₀ (by norm_num : (2:ℤ)≥1) (show 1≤u.primeFactors.card-1 by omega)
  unfold H P
  linarith only [h,mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (sigma_base6 h0))]


end
#print axioms Ray38.tt
#print axioms Ray38.base
#print axioms Ray38.id
#print axioms Ray38.positive
#print axioms margin38
#print axioms margin2_38

/-! ### Price -/
section
set_option maxHeartbeats 3200000


variable {k m d p q u:ℕ}

def cost38 (k p:ℕ):ℤ:= (E18 k:ℤ)*(2*p+1)*(p+2) + (M18 k:ℤ)*(p+1)

theorem Ray38.excess (v:Ray38 k p u) :
    ((M18 k:ℤ)-(k+1)*(p+2))*u≤cost38 k p*(S u-u):=by
  let w:=(2*(p:ℤ)-k)*u.divisors.card-(p+1)
  have hw:0<w:=v.positive
  have h1:(u.divisors.card:ℤ)≤((p:ℤ)+2)*w:=by
    have hk:=v.hit.pmin v.prime (dvd_mul_right _ _)
    have h2:=mul_le_mul_of_nonneg_right (show (1:ℤ)≤2*p-(k:ℤ) by omega)
      (Int.natCast_nonneg u.divisors.card)
    have h3:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤w by omega) (show (0:ℤ)≤p+1 by positivity)
    unfold w at *
    linarith only [h2,h3]
  have h4:=sub_nonneg.mpr (sigma_base6 v.base.1)
  have h5:H u≤((p:ℤ)+2)*w*(S u-u):=(margin38 v.base.1).trans
    (mul_le_mul_of_nonneg_right (by omega) h4)
  have h6:=mul_le_mul_of_nonneg_right h1 (show 0≤((k:ℤ)+1)*u by positivity)
  have h7:=mul_le_mul_of_nonneg_left h5 (show 0≤(E18 k:ℤ)*(2*p+1) by positivity)
  have h8:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤ w by omega)
    (show 0≤(M18 k:ℤ)*(p+1)*(S u-u) by positivity)
  have h9:w*M18 k*u = ((k:ℤ)+1)*u.divisors.card*u + E18 k*(2*p+1)*H u +
      M18 k*(p+1)*(S u-u):=v.id
  apply le_of_mul_le_mul_right _ hw
  unfold cost38
  linarith only [h6,h7,h8,h9]

theorem Ray38.cost (v:Ray38 k p u) (h:(M18 k:ℤ)*(S u-u)≤u):
    ((M18 k:ℤ)-(k+1)*(p+2))*M18 k ≤ cost38 k p:=by
  have hc:0≤cost38 k p:=by unfold cost38;positivity
  apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr v.base.1)
  linarith only [mul_le_mul_of_nonneg_right v.excess (Int.natCast_nonneg (M18 k)),
    mul_le_mul_of_nonneg_left h hc]

theorem Ray38.cap (v:Ray38 k p u) (h:(M18 k:ℤ)*(S u-u)≤u) {i:ℤ}
    (hi:H u≤((u.divisors.card:ℤ)-i)*(S u-u)) :
    ((2*(p:ℤ)-k)*u.divisors.card-(p+1))*(M18 k:ℤ)^2≤
      ((k:ℤ)+1)*u.divisors.card*M18 k+
      (E18 k:ℤ)*(2*p+1)*(u.divisors.card-i)+(M18 k:ℤ)*(p+1):=by
  have hm:=M18.pos k
  have hpos:=H_pos v.big
  have hz:=pos_of_mul_pos_left (hpos.trans_le hi) (sub_nonneg.mpr (sigma_base6 v.base.1))
  have h1:(M18 k:ℤ)*H u≤((u.divisors.card:ℤ)-i)*u:=by
    linarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg (M18 k)),mul_le_mul_of_nonneg_left h hz.le]
  apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr v.base.1)
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(E18 k:ℤ)*(2*p+1) by positivity),
     mul_le_mul_of_nonneg_left h (show 0≤(M18 k:ℤ)*(p+1) by positivity),
     congrArg (fun x:ℤ=>x*M18 k) v.id]


end
#print axioms Ray38.excess
#print axioms Ray38.cost
#print axioms Ray38.cap

/-! ### Cube -/
section
set_option maxHeartbeats 3200000


variable {k m p u:ℕ}

def cube38 (k:ℕ) :ℕ:=2*(k+1)^2*(k+2)+(k+1)

theorem sharp38 (hk:11≤k):cube38 k<M18 k:=by
  induction k,hk using Nat.le_induction with
  | base=>decide
  | succ k hk ih=>
    have hi:M18 (k+1)=2*M18 k+1:=by
      have hu:=M18.pos k
      unfold M18 at *
      rw [pow_succ _ (k+1)]
      omega
    rw [hi]
    have h0:2*cube38 k≥cube38 (k+1):=by
      obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hk
      rw [hz];unfold cube38; ring_nf
      omega
    omega

theorem rough38 (hk:11≤k) (hp:p≤k):
    cost38 k p + (M18 k:ℤ)*(k+1)*(p+2)≤(M18 k:ℤ)*cube38 k:=by
  have h0:(k:ℤ)+1≤M18 k:=by
    have hh:=table38 (show 4≤k by omega)
    exact_mod_cast (Nat.le_mul_of_pos_right (k+1) (by omega:0<k+2)).trans hh
  have h1:(E18 k:ℤ)≤(M18 k:ℤ)*(k+1):=by
    rw [E18.split]
    push_cast
    linarith only [h0]
  have h2:(E18 k:ℤ)*(2*p+1)*(p+2) ≤ (M18 k:ℤ)*(k+1)*(2*k+1)*(k+2):=by
    exact mul_le_mul (mul_le_mul h1 (by omega) (by positivity) (by positivity))
      (by omega) (by positivity) (by positivity)
  have h3:=mul_le_mul_of_nonneg_left (show (p:ℤ)+1≤k+1 by omega) (Int.natCast_nonneg (M18 k))
  have h4:=mul_le_mul_of_nonneg_left (show (p:ℤ)+2≤k+2 by omega) (show 0≤(M18 k:ℤ)*(k+1) by positivity)
  unfold cost38 cube38
  push_cast
  linarith only [h2,h3,h4]

theorem Ray38.sparse (v:Ray38 k p u) (hk:11≤k) (hp:p≤k) :
    (u:ℤ)<(cube38 k:ℤ)*(S u-u):=by
  have c:=v.excess
  have h1:(cube38 k:ℤ)<M18 k:=by exact_mod_cast sharp38 hk
  have h2:0≤(M18 k:ℤ)-(k+1)*(p+2):=by
    have h3:=Nat.mul_le_mul (Nat.le_refl (k+1)) (Nat.add_le_add_right hp 2)
    have hc:(k+1)*(k+2)≤cube38 k:=by
      unfold cube38
      nlinarith [Nat.mul_le_mul_right (k+2) (show k+1≤(k+1)^2 by nlinarith)]
    exact sub_nonneg.mpr (by exact_mod_cast (h3.trans hc).trans (sharp38 hk).le)
  have h3:0<S u-u:=by
    have hh:=strict_i17 v.big
    rw [i17,one_lt_div (by have:=v.base.1;positivity)] at hh
    exact sub_pos.mpr (by exact_mod_cast hh)
  have h4:cost38 k p<((M18 k:ℤ)-(k+1)*(p+2))*cube38 k:=by
    have h5:=mul_lt_mul_of_pos_left h1 (show 0<((k:ℤ)+1)*(p+2) by positivity)
    linarith only [h5,rough38 hk hp]
  exact lt_of_mul_lt_mul_left (c.trans_lt (by rw [←mul_assoc];exact mul_lt_mul_of_pos_right h4 h3)) h2

theorem Ray38.small (v:Ray38 k p u) (hp:p≤k) (h:(M18 k:ℤ)*(S u-u)≤u) : k≤10:=by
  by_contra! hk
  exact (v.sparse hk hp).not_ge ((mul_le_mul_of_nonneg_right
    (show (cube38 k:ℤ)≤M18 k by exact_mod_cast (sharp38 hk).le)
    (sub_nonneg.mpr (sigma_base6 v.base.1))).trans h)


end
#print axioms sharp38
#print axioms rough38
#print axioms Ray38.sparse
#print axioms Ray38.small

/-! ### Even -/
section
set_option maxHeartbeats 3200000


variable {k m e p u x y:ℕ}

theorem two38 (hx:1<x):2≤x.divisors.card:=by
  apply Finset.one_lt_card_iff.mpr
  exact ⟨1,x,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
    Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,by omega⟩

theorem fOdd38 (ho:Odd x) (ht:x.divisors.card≤2):¬(2:ℤ)∣F x:=by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero=>simp at ho
  | one=>simp [F,P]
  | prime_pow p e hp he=>
    rw [divisors_prime_pow hp,card_map,card_range] at ht
    rw [show e=1 by omega,pponeF17 hp]
    omega
  | coprime x y hx hy hc _ _=>
    rw [hc.card_divisors_mul] at ht
    have h:=Nat.mul_le_mul (two38 hx) (two38 hy)
    omega

theorem four_mul38 {a b:ℤ} (ha:¬2∣a) (hb:¬4∣b):¬4∣a*b:=by
  have h1:a%4=1 ∨ a%4=3:=by omega
  rcases h1 with h|h
  · have h2:(4:ℤ)∣a-1:=by omega
    have h3:=dvd_mul_of_dvd_left h2 b
    rw [sub_mul,one_mul] at h3
    omega
  have h2:(4:ℤ)∣a+1:=by omega
  have h3:=dvd_mul_of_dvd_left h2 b
  rw [add_mul,one_mul] at h3
  omega

theorem fLow38 (ho:Odd x) (ht:x.divisors.card≤4):¬(4:ℤ)∣F x:=by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero=>simp at ho
  | one=>simp [F,P]
  | prime_pow p e hp he=>
    rw [divisors_prime_pow hp,card_map,card_range] at ht
    have hp':Odd p:=ho.of_dvd_nat (dvd_pow_self _ he.ne')
    have h4:¬(4:ℤ)∣F (p^2):=by
      rw [F_step hp 1,pponeF17 hp,P_pp hp 2]
      obtain ⟨b,hb⟩:=hp'
      rw [hb];push_cast;ring_nf
      omega
    rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with h|h|h
    · rw [h,pponeF17 hp];omega
    · rw [h];exact h4
    rw [h,F_step hp 2,P_pp hp 3]
    norm_num
    omega
  | coprime x y hx hy hc _ _=>
    rw [hc.card_divisors_mul] at ht
    have h1:=two38 hx
    have h2:=two38 hy
    have h3:=Nat.mul_le_mul_left x.divisors.card h2
    have h4:=Nat.mul_le_mul_right y.divisors.card h1
    have h5:=fOdd38 (ho.of_dvd_nat (dvd_mul_right x y)) (by omega)
    have h6:=fOdd38 (ho.of_dvd_nat (dvd_mul_left y x)) (by omega)
    rw [F_mul hc]
    exact four_mul38 h5 (by omega)

theorem fMany38 (ho:Odd u) (ht:u.divisors.card≤8) (hw:2≤u.primeFactors.card):¬(4:ℤ)∣F u:=by
  induction u using Nat.recOnPosPrimePosCoprime with
  | zero=>simp at ho
  | one=>simp at hw
  | prime_pow p e hp he=>
    rw [primeFactors_prime_pow he.ne' hp,card_singleton] at hw;omega
  | coprime x y hx hy hc _ _=>
    rw [hc.card_divisors_mul] at ht
    have h1:=two38 hx
    have h2:=two38 hy
    have h3:=Nat.mul_le_mul_left x.divisors.card h2
    have h4:=Nat.mul_le_mul_right y.divisors.card h1
    have h5:=ho.of_dvd_nat (dvd_mul_right x y)
    have h6:=ho.of_dvd_nat (dvd_mul_left y x)
    rw [F_mul hc]
    by_cases h7:x.divisors.card≤2
    · exact four_mul38 (fOdd38 h5 h7) (fLow38 h6 (by omega))
    have h8:y.divisors.card≤2:=by
      by_contra! h8
      have:=Nat.mul_le_mul (show 3≤x.divisors.card by omega) (show 3≤y.divisors.card by omega)
      omega
    rw [mul_comm]
    exact four_mul38 (fOdd38 h6 h8) (fLow38 h5 (by omega))

theorem Ray38.four (v:Ray38 k 3 u) (hk:3≤k):(4:ℤ)∣F u:=by
  have hh:(4:ℤ)∣F (3*u)-S (3*u):=(show (2:ℤ)^2∣2^(k+1) from pow_dvd_pow _ (by omega)).trans
     (dyadic_obstruction k v.hit.odd v.hit.eq)
  have hf:F 3=7:=by simpa using pponeF17 ep3
  have hs:S 3=4:=by simpa using pponeS17 ep3
  rw [F_mul v.cop,S_mul v.cop,hf,hs] at hh
  omega


end
#print axioms two38
#print axioms fOdd38
#print axioms four_mul38
#print axioms fLow38
#print axioms fMany38
#print axioms Ray38.four

/-! ### Near -/
section
set_option maxHeartbeats 3200000


variable {k m p q u:ℕ}

theorem Close38.single (v:Close38 k m p) (hk:3≤k) (hp:p.Prime):
    ∃ u,Ray38 k p u ∧ (M18 k:ℤ)*(S u-u)≤u:=by
  have hodd:=Nat.odd_iff.mp (v.odd.of_dvd_nat v.dvd)
  have h2:=v.two
  have h3:p*(p+1)≤M18 k:=by
    rcases v.small with h|⟨rfl,h⟩|⟨h,h'⟩
    · omega
    · have h4:p=3:=by omega
      subst p;decide
    exact (Nat.mul_le_mul (show p≤k+1 by omega) (show p+1≤k+2 by omega)).trans (table38 h)
  obtain ⟨u,hu⟩:=v.dvd
  have hc:p.Coprime u:=hp.coprime_iff_not_dvd.mpr (fun hd=>
    (v.repeat (hu.symm ▸ mul_dvd_mul_left p hd)).not_ge h3)
  have hb:1<u:=by
    have h1:=v.toHit18.five38
    rw [hu,hc.card_divisors_mul,hp.divisors,card_insert_of_notMem (by simp [hp.ne_one.symm]),card_singleton] at h1
    by_contra! h4
    rcases Nat.eq_zero_or_pos u with rfl|hu'
    · simp at h1
    rw [show u=1 by omega] at h1
    simp at h1
  refine ⟨u,⟨hp,hu ▸ v.toHit18,hc,hb⟩,?_⟩
  have ht:=v.close
  have hs:S p=1+(p:ℤ):=by simpa using pponeS17 hp
  rw [hu,S_mul hc,hs,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0<(p:ℤ)*(p+1) by positivity)
  linarith only [ht]

theorem Ray38.shortlist (v:Ray38 k p u) (hk:3≤k) (hpk:p≤k)
    (h:(M18 k:ℤ)*(S u-u)≤u) : k=5 ∧ p=3:=by
  have hq:=v.small hpk h
  have h0:=v.base.1
  have h1:=v.base.2.1
  have h2:=v.hit.pmin v.prime (dvd_mul_right _ _)
  have h3:=Nat.odd_iff.mp (v.hit.odd.of_dvd_nat (dvd_mul_right p u))
  have hp:=v.prime
  have h4:=v.positive
  have h5:=v.cap h (margin38 h0)
  have h6: p=3 ∨ p=5 ∨ p=7:=by
    have h7:=hp.two_le
    have h8:p≠9:=by intro h8;subst p;exact (by decide:¬(9:ℕ).Prime) hp
    omega
  rcases h6 with rfl|rfl|rfl
  · have hh:=v.four hk
    have h7:4<u.divisors.card:=by by_contra! hb;exact fLow38 v.base.2.2 hb hh
    rcases (show k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl <;> norm_num [M18,E18] at h5 <;> omega
  · rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega) with rfl|rfl|rfl|rfl|rfl <;> norm_num [M18,E18] at h4 h5 <;> omega
  rcases (show k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl <;> norm_num [M18,E18] at h4 h5 <;> omega

theorem Ray38.one (v:Ray38 5 3 u) (h:(M18 5:ℤ)*(S u-u)≤u) :
    u.primeFactors.card≤1:=by
  by_contra! hw
  have h1:=v.cap h (margin2_38 v.big hw).le
  norm_num [M18,E18] at h1
  exact fMany38 v.base.2.2 (by omega) hw (v.four (by decide))


end
#print axioms Close38.single
#print axioms Ray38.shortlist
#print axioms Ray38.one

/-! ### Solo -/
section
set_option maxHeartbeats 3200000


variable {k m p q u e:ℕ}

theorem Ray38.block (v:Ray38 5 3 u) (h:(M18 5:ℤ)*(S u-u)≤u) :False:=by
  obtain ⟨q,e,hq,he⟩:=one_block6 v.big (v.one h)
  subst u
  have hz:=v.positive
  rw [divisors_prime_pow hq,card_map,card_range] at hz
  norm_num at hz
  have hi:4≤e+1:=by omega
  have h0:=H_coeff hq (e+1)
  have h1:=S_geom hq (e+1)
  have h2:=v.id
  norm_num [E18,M18] at h2 h
  have hp:P (q^(e+1))=(q:ℤ)^(e+1)*(q^(e+1)).divisors.card:=by
    rw [P,Nat.cast_pow]
  rw [hp] at h0
  have hl:63≤q:=by
    have heq:=S_step hq e
    have h3:=mul_le_mul_of_nonneg_left (sigma_base6 (Nat.pow_pos hq.pos (n:=e)))
      (by decide:0≤(63:ℤ))
    have h4:((63:ℤ)*(q:ℤ)^e)≤q^(e+1):=by
      push_cast at h3
      linarith only [h,h3,heq]
    rw [pow_succ (q:ℤ) e,mul_comm ((q:ℤ)^e)] at h4
    exact_mod_cast le_of_mul_le_mul_right h4 (by have:=hq.pos;positivity)
  have h5:2247*H (q^(e+1))+252*S (q^(e+1))=
       57*(q:ℤ)^(e+1)*(q^(e+1)).divisors.card:=by linarith only [h2]
  rw [pow_succ _ (e+1)] at h1
  have hd:(q:ℤ)^(e+1)∣252*((q:ℤ)-1)-2247:=by
    refine ⟨((252*((q:ℤ)-1)-2247)*q+
      2247*((q:ℤ)-1)*(q^(e+1)).divisors.card-
      57*((q:ℤ)-1)^2*(q^(e+1)).divisors.card),?_⟩
    linarith only [congrArg (fun t:ℤ=>((q:ℤ)-1)^2*t) h5,
      congrArg (fun t:ℤ=>((q:ℤ)-1)*t) h0,
      congrArg (fun t:ℤ=>(252*((q:ℤ)-1)-2247)*t) h1]
  have h6:=Int.le_of_dvd (show 0<252*((q:ℤ)-1)-2247 by omega) hd
  have h7:(q:ℤ)^4≤(q:ℤ)^(e+1):=pow_le_pow_right₀ (by omega) hi
  have h8:(252:ℤ)≤(q:ℤ)^3:=by
    exact le_trans (by decide: (252:ℤ)≤63^3) (pow_le_pow_left₀ (by decide) (by omega) _)
  linarith only [h6,h7,mul_le_mul_of_nonneg_right h8 (Int.natCast_nonneg q)]


end
#print axioms Ray38.block

/-! ### Main -/
section
set_option maxHeartbeats 3200000


variable {k m p q u d:ℕ}

theorem Close38.no_prime (v:Close38 k m p) (hk:3≤k) (hp:p.Prime):False:=by
  obtain ⟨u,r,hr⟩:=v.single hk hp
  have hpk:p≤k:=by
    have ho:=Nat.odd_iff.mp (v.odd.of_dvd_nat v.dvd)
    rcases v.small with h|h|h <;> omega
  obtain ⟨rfl,rfl⟩:=r.shortlist hk hpk hr
  exact r.block hr

theorem Hit18.each38 (v:Hit18 k m) (hk:3≤k) (hd:1<d) (hx:d∣m):
    2*(d+1)*((2^k*m:ℕ):ℤ)<(d:ℤ)*S (2^k*m):=by
  obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hd.ne'
  have hp0:=hp.pos
  have h0:=Nat.le_of_dvd (show 0<d by omega) hpd
  have h1:2*(p+1)*((2^k*m:ℕ):ℤ)<(p:ℤ)*S (2^k*m):=by
    by_contra! hl
    exact (v.close38 (by omega) hp.one_lt (hpd.trans hx) hl).no_prime hk hp
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg p)
  linarith only [mul_lt_mul_of_pos_right h1 (show 0<(d:ℤ) by omega),
    mul_le_mul_of_nonneg_left (show (p:ℤ)≤d by omega) (Int.natCast_nonneg (2^k*m))]

theorem Hit18.raised38 (v:Hit18 k m) (hk:11≤k) (hp:p.Prime) (hd:p∣m):
    ((p:ℤ)+1)*(cube38 k+1)*m<p*(cube38 k:ℤ)*S m:=by
  have h0:=v.pos
  have h1:=hp.pos
  have h2:0<cube38 k:=by unfold cube38;positivity
  have h3:0<M18 k:=M18.pos k
  have h4:0<E18 k:=E18.pos k
  by_cases hpk:p≤k
  · by_cases hr:p*p∣m
    · have ht:=v.triangle38 hp.one_lt hr
      have hh:p*(p+1)≤cube38 k:=by
        unfold cube38
        nlinarith only [Nat.mul_le_mul hpk (Nat.add_le_add_right hpk 1),
          Nat.mul_le_mul_right (k+2) (show k*(k+1)≤(k+1)^2 by nlinarith),
          Nat.le_mul_of_pos_right (k*(k+1)) (show 0<k+2 by omega)]
      have he:(p:ℤ)*(p+1)≤cube38 k:=by exact_mod_cast hh
      apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg p)
      linarith only [mul_lt_mul_of_pos_right ht (Int.natCast_pos.mpr h2),
        mul_le_mul_of_nonneg_right he (Int.natCast_nonneg m)]
    obtain ⟨u,hu⟩:=hd
    have hc:p.Coprime u:=hp.coprime_iff_not_dvd.mpr
      (fun hl=>hr (hu.symm ▸ mul_dvd_mul_left p hl))
    have hb:1<u:=by
      have ht:=v.five38
      rw [hu,hc.card_divisors_mul,hp.divisors,card_insert_of_notMem (by simp [hp.ne_one.symm]),card_singleton] at ht
      by_contra! h
      rcases Nat.eq_zero_or_pos u with rfl|hu'
      · simp at ht
      rw [show u=1 by omega] at ht
      simp at ht
    have r:Ray38 k p u:=⟨hp,hu ▸ v,hc,hb⟩
    have hs:S p=1+(p:ℤ):=by simpa using pponeS17 hp
    rw [hu,S_mul hc,hs,Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_right (r.sparse hk hpk)
      (show 0<(p:ℤ)*(p+1) by positivity)]
  have h5:(E18 k:ℤ)=k*(M18 k:ℤ)+(k+1):=by rw [E18.split];push_cast;rfl
  have h6:(k:ℤ)+1≤M18 k:=by
    exact_mod_cast (Nat.le_mul_of_pos_right (k+1) (show 0<k+2 by omega)).trans (table38 (by omega))
  have h7:(E18 k:ℤ)≤(M18 k:ℤ)*(k+1):=by linarith only [h5,h6]
  have h8:(k:ℤ)+1+k+1≤M18 k:=by
    have hh:((k:ℤ)+1)*(k+2)≤M18 k:=by exact_mod_cast table38 (by omega)
    nlinarith only [hh, Int.natCast_nonneg k]
  have h9:2*((k:ℤ)+1)*(k+2)≤cube38 k:=by
    unfold cube38;push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (show (k:ℤ)+1≤((k:ℤ)+1)^2 by nlinarith) (show 0≤(k:ℤ)+2 by positivity),Int.natCast_nonneg k]
  have ha:((k:ℤ)+2)*(E18 k:ℤ)≤(M18 k:ℤ)*cube38 k-(k+1)*(cube38 k:ℤ):=by
    linarith only [mul_le_mul_of_nonneg_left h7 (show 0≤(k:ℤ)+2 by positivity),
      mul_le_mul_of_nonneg_left h9 (Int.natCast_nonneg (M18 k)),
      mul_le_mul_of_nonneg_right h8 (Int.natCast_nonneg (cube38 k))]
  have ha':((k:ℤ)+2)*(cube38 k+1)*E18 k≤((k:ℤ)+1)*cube38 k*(E18 k+M18 k):=by
    linarith only [ha,congrArg (fun i:ℤ=>i*cube38 k) h5]
  have hb:((k:ℤ)+2)*(cube38 k+1)*m<((k:ℤ)+1)*cube38 k*S m:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg (E18 k))
    linarith only [mul_lt_mul_of_pos_left v.lower (show 0<((k:ℤ)+1)*cube38 k by positivity),
      mul_le_mul_of_nonneg_right ha' (Int.natCast_nonneg m)]
  apply lt_of_mul_lt_mul_right _ (show 0≤(k:ℤ)+1 by positivity)
  linarith only [mul_lt_mul_of_pos_left hb (Int.natCast_pos.mpr h1),
    mul_le_mul_of_nonneg_right (show (k:ℤ)+1≤p by omega)
      (show 0≤((cube38 k:ℤ)+1)*m by positivity)]


end
#print axioms Close38.no_prime
#print axioms Hit18.each38
#print axioms Hit18.raised38

end OeisA245212
