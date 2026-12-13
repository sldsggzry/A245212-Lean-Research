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

import Mathlib.Algebra.Polynomial.Roots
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
For reference only, the original unrestricted statement remains open:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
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

namespace IndependentR06
set_option maxHeartbeats 3400000
/- The following pure-sieve preliminaries are retained from Independent-R05. -/
theorem support_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h


theorem S_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem cop_not_dvd {l : ℕ} {x : ℤ} (hl : l.Prime) (h : ¬(l:ℤ) ∣ x) :
    IsCoprime (l:ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact (hl.coprime_iff_not_dvd.mpr (by rwa [← Int.natCast_dvd])).gcd_eq_one

theorem block_dvd {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    F (p^n.factorization p) ∣ F n ∧ S (p^n.factorization p) ∣ S n := by
  have hpr := (Nat.mem_primeFactors.mp hp).1
  let e := n.factorization p
  let y := n / p^e
  have hc : (p^e).Coprime y := (Nat.coprime_ordCompl hpr hn.ne').pow_left _
  have he : p^e*y = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  exact ⟨⟨F y,by rw [← F_mul hc,he]⟩,⟨S y,by rw [← S_mul hc,he]⟩⟩

def survivors (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => ∀ q ∈ Q, x%q ∉ B q)

variable {N n e : ℕ} {Q A : Finset ℕ}

/-! ### Exact Chinese-remainder count and interval remainder -/

def period (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, q
def volume (B : ℕ → Finset ℕ) (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, (B q).card

def joint (N : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => ∀ q ∈ Q, x%q ∈ B q)

structure Valid (Q : Finset ℕ) (B : ℕ → Finset ℕ) : Prop where
  prime : ∀ q ∈ Q, q.Prime
  valid : ∀ q ∈ Q, B q ⊆ Finset.range q

variable {B : ℕ → Finset ℕ}

theorem Valid.restrict (v : Valid Q B) (ha : A ⊆ Q) : Valid A B :=
  ⟨fun q h => v.prime q (ha h), fun q h => v.valid q (ha h)⟩

theorem Valid.pos (v : Valid Q B) : 0 < period Q :=
  Finset.prod_pos (fun q h => (v.prime q h).pos)

theorem divides {p : ℕ} (hp : p ∈ Q) : p ∣ period Q :=
  Finset.dvd_prod_of_mem (fun a => a) hp

theorem joint_mem (x : ℕ) : x ∈ joint N B Q ↔ x < N ∧ ∀ q ∈ Q, x%q ∈ B q := by
  simp only [joint,Finset.mem_filter,Finset.mem_range]

theorem crt_count (v : Valid Q B) : (joint (period Q) B Q).card = volume B Q := by
  induction Q using Finset.induction_on with
  | empty => simp [joint,period,volume]
  | @insert q T hq ih =>
    have hsub : T ⊆ insert q T := Finset.subset_insert _ _
    have vt := v.restrict hsub
    have hpr := v.prime q (Finset.mem_insert_self _ _)
    have hc : q.Coprime (period T) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes hpr (vt.prime p hp)).mpr (by rintro rfl; contradiction)
    have hp : period (insert q T) = q*period T := Finset.prod_insert hq
    have hv : volume B (insert q T) = (B q).card * (joint (period T) B T).card := by
      rw [ih vt]
      exact Finset.prod_insert hq
    rw [hp,hv,← Finset.card_product]
    apply Finset.card_bij (fun a _ => (a%q,a%period T))
    · intro a ha
      have h := ((joint_mem a).mp ha).2
      refine Finset.mem_product.mpr ⟨h q (Finset.mem_insert_self _ _),?_⟩
      apply (joint_mem _).mpr
      refine ⟨Nat.mod_lt _ vt.pos,?_⟩
      intro r hr
      rw [Nat.mod_mod_of_dvd _ (divides hr)]
      exact h r (hsub hr)
    · intro x hx y hy he
      have h₁ : x ≡ y [MOD q] := congrArg Prod.fst he
      have h₂ : x ≡ y [MOD period T] := congrArg Prod.snd he
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
        ((joint_mem x).mp hx).1 ((joint_mem y).mp hy).1
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hb',hb''⟩ := (joint_mem b).mp hb
      have ha' : a < q := Finset.mem_range.mp (v.valid q (Finset.mem_insert_self _ _) ha)
      let z := Nat.chineseRemainder hc a b
      have za : z.val % q = a := (show z.val % q = a % q from z.property.1).trans (Nat.mod_eq_of_lt ha')
      have zb : z.val % period T = b := (show z.val % period T = b % period T from z.property.2).trans (Nat.mod_eq_of_lt hb')
      refine ⟨z.val, (joint_mem _).mpr ⟨Nat.chineseRemainder_lt_mul hc a b hpr.ne_zero vt.pos.ne',?_⟩,
        Prod.ext za zb⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · rwa [za]
      · rw [← Nat.mod_mod_of_dvd _ (divides hr),zb]
        exact hb'' r hr

theorem joint_complete (v : Valid Q B) (k : ℕ) :
    (joint (period Q * k) B Q).card = k * volume B Q := by
  conv_rhs => rw [← crt_count v, ← Finset.card_range k, ← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a / period Q, a % period Q))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (joint_mem x).mp hx
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul v.pos).mpr (by rwa [mul_comm])
    · apply (joint_mem _).mpr
      refine ⟨Nat.mod_lt _ v.pos,?_⟩
      intro q hq
      rw [Nat.mod_mod_of_dvd _ (divides hq)]
      exact h₂ q hq
  · intro a _ b _ he
    have hd : a / period Q = b / period Q := congrArg Prod.fst he
    have hm : a % period Q = b % period Q := congrArg Prod.snd he
    exact (Nat.div_add_mod a (period Q)).symm.trans
      (by rw [hd,hm,Nat.div_add_mod])
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hb',hb''⟩ := (joint_mem b).mp hb
    have ha' : a < k := Finset.mem_range.mp ha
    have hz : (b+period Q*a)%period Q = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
    refine ⟨b+period Q*a, (joint_mem _).mpr ⟨?_,?_⟩,?_⟩
    · have := Nat.mul_le_mul_left (period Q) (show a+1 ≤ k by omega)
      rw [mul_add,mul_one] at this
      omega
    · intro q hq
      rw [← Nat.mod_mod_of_dvd _ (divides hq),hz]
      exact hb'' q hq
    · rw [Nat.add_mul_div_left _ _ v.pos,Nat.div_eq_of_lt hb',zero_add,hz]

theorem joint_mono {M N : ℕ} (h : M ≤ N) : (joint M B Q).card ≤ (joint N B Q).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := (joint_mem x).mp hx
  exact (joint_mem x).mpr ⟨h₁.trans_le h,h₂⟩

/-- The discrepancy in a residue box is at most its number of classes. -/
theorem joint_error (v : Valid Q B) (N : ℕ) :
    |(period Q:ℤ) * (joint N B Q).card - (N:ℤ) * volume B Q| ≤
      (period Q:ℤ) * volume B Q := by
  let k := N / period Q
  have hl : period Q*k ≤ N := Nat.mul_div_le _ _
  have hu : N ≤ period Q*(k+1) := (Nat.lt_mul_div_succ N v.pos).le
  have ha := joint_mono (B:=B) (Q:=Q) hl
  have hb := joint_mono (B:=B) (Q:=Q) hu
  rw [joint_complete v] at ha hb
  have h₁ := Nat.mul_le_mul_left (period Q) ha
  have h₂ := Nat.mul_le_mul_left (period Q) hb
  have h₃ := Nat.mul_le_mul_right (volume B Q) hl
  have h₄ := Nat.mul_le_mul_right (volume B Q) hu
  have hz₁ : (period Q:ℤ)*(k*volume B Q) ≤ (period Q:ℤ)*(joint N B Q).card :=
    by exact_mod_cast h₁
  have hz₂ : (period Q:ℤ)*(joint N B Q).card ≤ (period Q:ℤ)*((k+1)*volume B Q) :=
    by exact_mod_cast h₂
  have hz₃ : (period Q:ℤ)*k*volume B Q ≤ (N:ℤ)*volume B Q := by exact_mod_cast h₃
  have hz₄ : (N:ℤ)*volume B Q ≤ (period Q:ℤ)*(k+1)*volume B Q := by exact_mod_cast h₄
  rw [abs_le]
  constructor <;> linarith only [hz₁,hz₂,hz₃,hz₄]

/-! ### Bonferroni truncation, finite and exact -/

def multiplicity (Q : Finset ℕ) (B : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  (Q.filter (fun q => x%q ∈ B q)).card
def moment (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) (j : ℕ) : ℤ :=
  ∑ T ∈ Q.powersetCard j, ((joint N B T).card:ℤ)
def alt (k t : ℕ) : ℤ := ∑ j ∈ Finset.range (k+1), (-1:ℤ)^j * t.choose j
def trunc (k N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℤ)^j * moment N Q B j

theorem moment_count (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) (j : ℕ) :
    moment N Q B j = ∑ x ∈ Finset.range N, ((multiplicity Q B x).choose j:ℤ) := by
  unfold moment joint
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_boole,multiplicity,← Finset.card_powersetCard]
  congr 2
  ext T
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨fun z hz => Finset.mem_filter.mpr ⟨h₁ hz,h₃ z hz⟩,h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨fun z hz => (Finset.mem_filter.mp (h₁ hz)).1,h₂⟩,
      fun z hz => (Finset.mem_filter.mp (h₁ hz)).2⟩

theorem alt_succ (k t : ℕ) :
    alt k (t+1) = (-1:ℤ)^k * t.choose k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [Finset.sum_range_succ (n:=k+1),ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem alt_zero (k : ℕ) : alt k 0 = 1 := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [Finset.sum_range_succ (n:=k+1),ih,Nat.choose_zero_succ]
    simp

theorem alt_bounds {k : ℕ} (hk : Even k) (t : ℕ) :
    (if t=0 then 1 else 0 : ℤ) ≤ alt k t ∧
    alt k t ≤ (if t=0 then 1 else 0 : ℤ) + t.choose (k+1) := by
  cases t with
  | zero => simp [alt_zero]
  | succ t =>
    rw [alt_succ,hk.neg_one_pow,Nat.choose_succ_succ]
    simp

theorem survivor_count (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) :
    ((survivors N Q B).card:ℤ) =
      ∑ x ∈ Finset.range N, (if multiplicity Q B x = 0 then 1 else 0:ℤ) := by
  rw [Finset.sum_boole,survivors]
  congr 2
  ext x
  simp only [Finset.mem_filter,multiplicity,Finset.card_eq_zero,Finset.filter_eq_empty_iff]

theorem trunc_bounds {k : ℕ} (hk : Even k) (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) :
    ((survivors N Q B).card:ℤ) ≤ trunc k N Q B ∧
    trunc k N Q B ≤ (survivors N Q B).card + moment N Q B (k+1) := by
  have ht : trunc k N Q B = ∑ x ∈ Finset.range N, alt k (multiplicity Q B x) := by
    unfold trunc alt
    simp_rw [moment_count,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ht,survivor_count,moment_count,←Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun _ _ => (alt_bounds hk _).1),
    Finset.sum_le_sum (fun _ _ => (alt_bounds hk _).2)⟩

theorem survivor_complete (v : Valid Q B) :
    (survivors (period Q) Q B).card = ∏ q ∈ Q, (q - (B q).card) := by
  let Y := fun q => Finset.range q \ B q
  have vy : Valid Q Y := ⟨v.prime, fun _ _ _ h => (Finset.mem_sdiff.mp h).1⟩
  have hs : survivors (period Q) Q B = joint (period Q) Y Q := by
    ext x
    simp only [survivors,joint,Finset.mem_filter,Y,Finset.mem_sdiff,Finset.mem_range]
    exact and_congr_right (fun _ => ⟨fun h q hq =>
      ⟨Nat.mod_lt _ (v.prime q hq).pos,h q hq⟩,fun h q hq => (h q hq).2⟩)
  rw [hs,crt_count vy]
  apply Finset.prod_congr rfl
  intro q hq
  exact (Finset.card_sdiff_of_subset (v.valid q hq)).trans (by rw [Finset.card_range])

theorem complete_joint (v : Valid Q B) (h : A ⊆ Q) :
    (joint (period Q) B A).card = period (Q \ A) * volume B A := by
  have he : period Q = period A * period (Q \ A) := by
    rw [mul_comm]
    exact (Finset.prod_sdiff h).symm
  rw [he,joint_complete (v.restrict h)]

theorem joint_scaled (v : Valid Q B) (h : A ⊆ Q) (N : ℕ) :
    |(period Q:ℤ) * (joint N B A).card - (N:ℤ) * (joint (period Q) B A).card| ≤
      (period Q:ℤ) * volume B A := by
  have he : period Q = period (Q \ A) * period A := (Finset.prod_sdiff h).symm
  rw [complete_joint v h,he,Nat.cast_mul,Nat.cast_mul,
    show ((period (Q \ A):ℤ)*period A)*(joint N B A).card -
       (N:ℤ)*(period (Q \ A)*volume B A) = (period (Q \ A):ℤ) *
       ((period A:ℤ) * (joint N B A).card - (N:ℤ) * volume B A) by ring,
    abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (joint_error (v.restrict h) N) (Int.natCast_nonneg _)

/-! ### Pure upper sieve. No asymptotics or analytic hypotheses. -/

def layer (B : ℕ → Finset ℕ) (Q : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ T ∈ Q.powersetCard j, (volume B T:ℤ)

theorem moment_error (v : Valid Q B) (N j : ℕ) :
    |(period Q:ℤ)*moment N Q B j - (N:ℤ)*moment (period Q) Q B j| ≤
      (period Q:ℤ) * layer B Q j := by
  unfold moment layer
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum (fun T ht => joint_scaled v (Finset.mem_powersetCard.mp ht).1 N)

theorem trunc_error (v : Valid Q B) (N k : ℕ) :
    (period Q:ℤ)*trunc k N Q B - (N:ℤ)*trunc k (period Q) Q B ≤
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1), layer B Q j := by
  unfold trunc
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show (period Q:ℤ) * ((-1:ℤ)^j * moment N Q B j) -
       (N:ℤ) * ((-1:ℤ)^j * moment (period Q) Q B j) =
       (-1:ℤ)^j * ((period Q:ℤ)*moment N Q B j - (N:ℤ)*moment (period Q) Q B j) by ring]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact moment_error v N j

/-- In the usual rational form the three terms are N times the local density,
N times the first omitted elementary symmetric sum, and a pure rounding error.
Stated after clearing the common denominator period Q. -/
theorem pure_sieve {k : ℕ} (v : Valid Q B) (hk : Even k) (N : ℕ) :
    (period Q:ℤ) * (survivors N Q B).card ≤
      (N:ℤ) * ((↑(∏ q ∈ Q, (q - (B q).card)):ℤ) +
        ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume B T)) +
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1), layer B Q j := by
  have h₁ := (trunc_bounds hk N Q B).1
  have h₂ := (trunc_bounds hk (period Q) Q B).2
  have h₃ := trunc_error v N k
  have hm : moment (period Q) Q B (k+1) =
      ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume B T) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [complete_joint v (Finset.mem_powersetCard.mp ht).1, Nat.cast_mul]
  rw [survivor_complete v,hm] at h₂
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (period Q)),
    mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg N)]


/-! ### Numerical pure-sieve estimate in conventional rational notation -/
def symmSum (Q : Finset ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ T ∈ Q.powersetCard j, ∏ q ∈ T, f q

theorem symm_insert (f : ℕ → ℚ) (j : ℕ) {q : ℕ} (hq : q ∉ Q) :
    symmSum (insert q Q) f (j+1) = symmSum Q f (j+1) + f q * symmSum Q f j := by
  have hn (t : Finset ℕ) (ht : t ∈ Q.powersetCard j) : q ∉ t :=
    fun h => hq ((Finset.mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (Q.powersetCard (j+1)) ((Q.powersetCard j).image (insert q)) := by
    rw [Finset.disjoint_left]
    intro t ht hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hq ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have hi : Set.InjOn (insert q) (↑(Q.powersetCard j):Set (Finset ℕ)) := by
    intro x hx y hy he
    have hh := congrArg (fun t : Finset ℕ => t.erase q) he
    simpa only [Finset.erase_insert (hn x hx),Finset.erase_insert (hn y hy)] using hh
  unfold symmSum
  rw [Finset.powersetCard_succ_insert hq,Finset.sum_union hd,Finset.sum_image hi,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hn t ht))

theorem tangent_pow {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^(j+1) + (j+1:ℚ)*y*x^j ≤ (y+x)^(j+1) := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    have h₂ : 0 ≤ (j+1:ℚ)*y^2*x^j := by positivity
    rw [pow_succ (y+x) (j+1),pow_succ x (j+1)]
    push_cast
    simp only [pow_succ] at *
    linarith only [h,h₂]

theorem symm_bound (f : ℕ → ℚ) (hf : ∀ q ∈ Q, 0 ≤ f q) (j : ℕ) :
    (j.factorial:ℚ) * symmSum Q f j ≤ (∑ q ∈ Q, f q)^j := by
  induction Q using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [symmSum]
    | succ j =>
      have hzero : (∅:Finset ℕ).powersetCard (j+1) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
      simp [symmSum,hzero]
  | @insert p Q hp ih =>
    have hp' := hf p (Finset.mem_insert_self _ _)
    have hQ : ∀ q ∈ Q, 0 ≤ f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    cases j with
    | zero => simp [symmSum]
    | succ j =>
      rw [symm_insert f j hp,Finset.sum_insert hp]
      have h₁ := ih hQ (j+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih hQ j)
        (show 0 ≤ (j+1:ℚ)* f p by positivity)
      apply le_trans _ (tangent_pow (Finset.sum_nonneg hQ) hp' j)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁ ⊢
      linarith only [h₁,h₂]

def localRate (B : ℕ → Finset ℕ) (q : ℕ) : ℚ := ((B q).card:ℚ)/q
def density (Q : Finset ℕ) (B : ℕ → Finset ℕ) : ℚ := ∏ q ∈ Q, (1-localRate B q)
def loadSum (Q : Finset ℕ) (B : ℕ → Finset ℕ) : ℚ := ∑ q ∈ Q, localRate B q

theorem density_scale (v : Valid Q B) :
    (period Q:ℚ) * density Q B = (↑(∏ q ∈ Q, (q-(B q).card)):ℚ) := by
  unfold period density
  rw [Nat.cast_prod, Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (v.prime p hp).ne_zero
  rw [Nat.cast_sub (show (B p).card ≤ p by simpa using Finset.card_le_card (v.valid p hp)),localRate,
    mul_sub,mul_one,mul_div_cancel₀ _ hp']

theorem symm_scale (hq : ∀ q ∈ Q, q.Prime) (B : ℕ → Finset ℕ) (j : ℕ) :
    (period Q:ℚ)*symmSum Q (localRate B) j =
      ∑ T ∈ Q.powersetCard j, (period (Q \ T):ℚ) * volume B T := by
  rw [symmSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T ht
  have hh := (Finset.mem_powersetCard.mp ht).1
  have hv : 0 < period T := Finset.prod_pos (fun q hq' => (hq q (hh hq')).pos)
  have hm : period Q = period (Q \ T)*period T := (Finset.prod_sdiff hh).symm
  have hr : (∏ q ∈ T, localRate B q) = (volume B T:ℚ) / period T := by
    simp only [localRate,Finset.prod_div_distrib,volume,period,Nat.cast_prod]
  rw [hr,hm,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hv.ne')]

theorem rounding_bound {z k d : ℕ} (hQ : Q.card ≤ z) (hz : 0 < z) (hd : 0 < d) (hB : ∀ q ∈ Q, (B q).card ≤ d) :
    (∑ j ∈ Finset.range (k+1), ∑ T ∈ Q.powersetCard j, (volume B T:ℚ))
      ≤ (k+1:ℚ)*((d:ℚ)*z)^k := by
  have h₁ : (∑ q ∈ Q, ((B q).card:ℚ)) ≤ (d:ℚ)*z := by
    have h₂ := Finset.sum_le_sum (s:=Q) (f:=fun q => ((B q).card:ℚ))
      (g:=fun _ => (d:ℚ)) (fun q hq => by exact_mod_cast hB q hq)
    rw [Finset.sum_const,nsmul_eq_mul] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right (show (Q.card:ℚ) ≤ z by exact_mod_cast hQ) (Nat.cast_nonneg d)]
  have h₂ : (1:ℚ) ≤ (d:ℚ)*z := by
    exact_mod_cast (show 1 ≤ d*z from Nat.mul_pos hd hz)
  calc
    _ ≤ ∑ _j ∈ Finset.range (k+1), ((d:ℚ)*z)^k := by
      apply Finset.sum_le_sum
      intro j hj
      let f := fun q => ((B q).card:ℚ)
      have h₃ : (∑ T ∈ Q.powersetCard j, (volume B T:ℚ)) = symmSum Q f j := by
        simp only [symmSum,f,volume,Nat.cast_prod]
      rw [h₃]
      have hv : 0 ≤ symmSum Q f j :=
        Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      have hu := symm_bound (Q:=Q) f (fun _ _ => Nat.cast_nonneg _) j
      apply le_trans (le_mul_of_one_le_left hv (show (1:ℚ) ≤ j.factorial by
        exact_mod_cast Nat.factorial_pos j))
      apply le_trans hu
      apply le_trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) h₁ j)
      exact pow_le_pow_right₀ h₂ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]

/-- An explicit numerical bound on a short-block prime count. -/
def upper (N z k d : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : ℚ :=
  (N:ℚ)*(density Q B + loadSum Q B ^ (k+1) / ((k+1).factorial:ℚ)) +
  (k+1:ℚ)*((d:ℚ)*z)^k

theorem sieve_bound {k z d : ℕ} (h : Valid Q B) (hd : 0 < d) (hB : ∀ q ∈ Q, (B q).card ≤ d)
    (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z) (N : ℕ) :
    ((survivors N Q B).card:ℚ) ≤ upper N z k d Q B := by
  have hs := (Int.cast_le (R:=ℚ)).mpr (pure_sieve h hk N)
  unfold layer at hs
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sum] at hs
  rw [← density_scale h,← symm_scale h.prime B (k+1)] at hs
  have hp : (0:ℚ) < period Q := by
    exact_mod_cast (show 0 < period Q from Finset.prod_pos (fun q hq => (h.prime q hq).pos))
  have hv : symmSum Q (localRate B) (k+1) ≤
      loadSum Q B ^ (k+1) / ((k+1).factorial:ℚ) := by
    apply (le_div_iff₀ (show (0:ℚ)<(k+1).factorial by exact_mod_cast Nat.factorial_pos _)).mpr
    rw [mul_comm]
    exact symm_bound _ (fun _ _ => div_nonneg (by positivity) (by positivity)) _
  have he := rounding_bound (k:=k) hQ hz hd hB
  unfold upper
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs,mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (Nat.cast_nonneg N)),
    mul_le_mul_of_nonneg_left he hp.le]


/-! ### Sieve all blocks with d dividing their lengths at once -/
def barred (n d q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r =>
    r = 0 ∨ (¬(q:ℤ) ∣ S n) ∧ r ≠ 1 ∧ (r:ℤ)^(Nat.gcd d (q-1)) ≡ 1 [ZMOD (q:ℤ)])

def band (n d X : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => d ∣ n.factorization p+1 ∧ X≤p ∧ p<2*X)

theorem barred_valid (n d : ℕ) (h : ∀ q ∈ Q, q.Prime) : Valid Q (barred n d) :=
  ⟨h,fun _ _ => Finset.filter_subset _ _⟩

theorem avoid_roots {d p q : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hq : q.Prime) (hne : p ≠ q) (hd : d ∣ n.factorization p+1) :
    p%q ∉ barred n d q := by
  intro hh
  have hpr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨_,hz | ⟨hu,hr,hpow⟩⟩ := Finset.mem_filter.mp hh
  · exact hne ((hpr.dvd_iff_eq hq.ne_one).mp (Nat.dvd_of_mod_eq_zero hz))
  have hc : (p:ℤ) ≡ (↑(p%q:ℕ):ℤ) [ZMOD (q:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_mod p q).symm
  have hw : ¬(q:ℤ) ∣ (p:ℤ)-1 := by
    intro hv
    have hx : p ≡ 1 [MOD q] := Int.natCast_modEq_iff.mp
      (by simpa using (show (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] from (Int.modEq_iff_dvd.mpr hv).symm))
    exact hr ((show p%q=1%q from hx).trans (Nat.mod_eq_of_lt hq.one_lt))
  have ha : (p:ℤ)^(n.factorization p+1) ≡ 1 [ZMOD (q:ℤ)] := by
    obtain ⟨u,hu'⟩ := (Nat.gcd_dvd_left d (q-1)).trans hd
    rw [hu',pow_mul]
    simpa using ((hc.pow (Nat.gcd d (q-1))).trans hpow).pow u
  have hf := Int.modEq_iff_dvd.mp ha.symm
  rw [← S_geom hpr] at hf
  exact hu (((cop_not_dvd hq hw).dvd_of_dvd_mul_left hf).trans (block_dvd hn hp).2)

theorem grouped_sieve {k z d X : ℕ} (hn : 0 < n)
    (h : ∀ q ∈ Q, q.Prime) (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z)
    (hx : 0 < X) (ht : ∀ q ∈ Q, q < X) (hd : 0 < d)
    (hB : ∀ q ∈ Q, (barred n d q).card ≤ d) :
    (∑ p ∈ band n d X, 1/(p:ℚ)) ≤ upper (2*X) z k d Q (barred n d) / (X:ℚ) := by
  have hs : band n d X ⊆ survivors (2*X) Q (barred n d) := by
    intro p hp
    obtain ⟨hp,he,hx,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂,fun q hq =>
      avoid_roots hn hp (h q hq) ((ht q hq).trans_le hx).ne' he⟩
  have hx' : (0:ℚ) < X := by exact_mod_cast hx
  calc
    _ ≤ ∑ _p ∈ band n d X, 1/(X:ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hx'
      exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
    _ = ((band n d X).card:ℚ) / X := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hx'.le
      exact le_trans (by exact_mod_cast Finset.card_le_card hs) (sieve_bound
        (barred_valid _ _ h) hd hB hk hz hQ (2*X))

/-! ### Root counts, using a degree bound and counting the fibres of a power map -/
section Roots
variable {q g : ℕ} [Fact q.Prime]
open Polynomial

theorem is_u {x : ZMod q} (h : x ≠ 0) : IsUnit x := by
  have hc : ¬q ∣ x.val := by
    intro he
    exact h (by simpa using (ZMod.natCast_eq_zero_iff x.val q).mpr he)
  have hu := (ZMod.isUnit_iff_coprime x.val q).mpr
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hc).symm
  rwa [ZMod.natCast_zmod_val] at hu

theorem domain : IsDomain (ZMod q) where
  mul_left_cancel_of_ne_zero h := fun {_ _} he => (is_u h).mul_right_inj.mp he
  mul_right_cancel_of_ne_zero h := fun {_ _} he => (is_u h).mul_left_inj.mp he

def un (q g : ℕ) [Fact q.Prime] : Finset (ZMod q)ˣ :=
  Finset.univ.filter (fun x => x^g = 1)

theorem un_bound (hg : 0 < g) : (un q g).card ≤ g := by
  let : IsDomain (ZMod q) := domain (q:=q)
  let f : (ZMod q)[X] := X ^ g - C (1 : ZMod q)
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero hg _
  calc
    _ ≤ f.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun x : (ZMod q)ˣ => (x:ZMod q))
      · intro x hx
        have h := (Finset.mem_filter.mp (show x ∈ un q g from hx)).2
        change (x:ZMod q) ∈ f.roots.toFinset
        rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
        have hx' : (x:ZMod q)^g = 1 := by simpa using congrArg (fun u : (ZMod q)ˣ => (u:ZMod q)) h
        simp [f,hx']
      · intro a _ b _ e
        exact Units.ext e
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ = g := natDegree_X_pow_sub_C

theorem unit_fermat (x : (ZMod q)ˣ) : x^(q-1) = 1 := by
  let P := ∏ y : (ZMod q)ˣ, y
  have hz : (∏ y : (ZMod q)ˣ, x * y) = P :=
    Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : q.Prime)] at hz
  exact mul_right_cancel (b:=P) (hz.trans (one_mul P).symm)

theorem un_card (hg : 0 < g) (hd : g ∣ q - 1) : (un q g).card = g := by
  refine (un_bound hg).antisymm ?_
  let f : (ZMod q)ˣ → (ZMod q)ˣ := fun x => x^g
  have hh : ((Finset.univ : Finset (ZMod q)ˣ).image f) ⊆ un q ((q-1)/g) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change (y^g)^((q-1)/g)=1
      rw [← pow_mul,Nat.mul_div_cancel' hd,unit_fermat]⟩
  have hv : 0 < (q-1)/g := by
    apply Nat.div_pos (Nat.le_of_dvd _ hd) hg
    exact Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have hp : (Finset.univ : Finset (ZMod q)ˣ).card ≤
      (un q g).card * ((Finset.univ : Finset (ZMod q)ˣ).image f).card := by
    apply Finset.card_le_mul_card_image _ _
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.card_le_card_of_injOn (fun x : (ZMod q)ˣ => x * a⁻¹)
    · intro x hx
      have he : x^g=a^g := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [mul_pow,inv_pow,he,mul_inv_cancel]⟩
    · intro a' _ b' _ he
      exact mul_right_cancel he
  rw [Finset.card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : q.Prime)] at hp
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.mul_div_cancel' hd]
  exact hp.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card hh).trans (un_bound hv)))

end Roots

section Cardinality
variable {q d : ℕ} [Fact q.Prime]

def swapped (x : (ZMod q)ˣ) : ℕ := if x = 1 then 0 else (x:ZMod q).val

theorem swap_injective : Function.Injective (swapped (q:=q)) := by
  intro x y h
  unfold swapped at h
  split at h <;> split at h
  · exact ‹x=1›.trans ‹y=1›.symm
  · exact False.elim ((ZMod.val_ne_zero _).mpr y.ne_zero h.symm)
  · exact False.elim ((ZMod.val_ne_zero _).mpr x.ne_zero h)
  · exact Units.ext (ZMod.val_injective _ h)

omit [Fact q.Prime] in
theorem cast_pow_one (r g : ℕ) :
    ((r:ℤ)^g ≡ 1 [ZMOD (q:ℤ)]) ↔ (r:ZMod q)^g = 1 := by
  have h := (Int.natCast_modEq_iff (a:=r^g) (b:=1) (n:=q)).trans
    (ZMod.natCast_eq_natCast_iff (r^g) 1 q).symm
  simpa using h

theorem swap_image (hs : ¬(q:ℤ) ∣ S n) :
    (un q (Nat.gcd d (q-1))).image swapped = barred n d q := by
  ext r
  constructor
  · intro he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    unfold swapped
    split
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fact.out : q.Prime).pos, Or.inl rfl⟩
    next h =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        Or.inr ⟨hs,?_,(cast_pow_one _ _).mpr ?_⟩⟩
      · intro ha
        apply h
        apply Units.ext
        have := congrArg (fun k : ℕ => (k:ZMod q)) ha
        simpa using this
      · rw [ZMod.natCast_zmod_val]
        simpa using congrArg (fun u : (ZMod q)ˣ => (u:ZMod q)) (Finset.mem_filter.mp hx).2
  · intro he
    obtain ⟨hr,hz⟩ := Finset.mem_filter.mp he
    have hr' := Finset.mem_range.mp hr
    by_cases h : r=0
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_pow _⟩,
        by simp [swapped,h]⟩
    have hnz : (r:ZMod q) ≠ 0 := by
      intro e
      exact h ((ZMod.val_natCast_of_lt hr').symm.trans ((ZMod.val_eq_zero _).mpr e))
    obtain ⟨_,h₁,h₂⟩ := hz.resolve_left h
    let x : (ZMod q)ˣ := (is_u hnz).unit
    have hx : (x:ZMod q) = (r:ZMod q) := rfl
    have hx1 : x ≠ 1 := by
      intro he
      apply h₁
      rw [← ZMod.val_natCast_of_lt hr',← hx,he,Units.val_one]
      exact ZMod.val_one _
    apply Finset.mem_image.mpr
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val,hx,Units.val_one]
      exact (cast_pow_one _ _).mp h₂
    · rw [swapped,if_neg hx1,hx,ZMod.val_natCast_of_lt hr']

end Cardinality

theorem barred_card {d q : ℕ} (hd : 0 < d) (hq : q.Prime) :
    (barred n d q).card = if (q:ℤ) ∣ S n then 1 else Nat.gcd d (q-1) := by
  split
  next h =>
    have e : barred n d q = {0} := by
      ext a
      simp only [barred,Finset.mem_filter,Finset.mem_range,h,not_true_eq_false,
        false_and,or_false,Finset.mem_singleton]
      exact ⟨fun ha => ha.2,fun ha => ⟨by rw [ha]; exact hq.pos,ha⟩⟩
    rw [e,Finset.card_singleton]
  next h =>
    have : Fact q.Prime := ⟨hq⟩
    rw [← swap_image h,Finset.card_image_of_injective _ swap_injective]
    exact un_card (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_dvd_right _ _)

theorem length_class_bound {k z d X : ℕ} (hn : 0 < n)
    (h : ∀ q ∈ Q, q.Prime) (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z)
    (hx : 0 < X) (ht : ∀ q ∈ Q, q < X) (hd : 0 < d) :
    (∑ p ∈ band n d X, 1/(p:ℚ)) ≤ upper (2*X) z k d Q (barred n d) / (X:ℚ) := by
  apply grouped_sieve hn h hk hz hQ hx ht hd
  intro q hq
  rw [barred_card hd (h q hq)]
  split
  · exact hd
  · exact Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)

end IndependentR06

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
#print axioms IndependentR06.support_pos
#print axioms IndependentR06.S_geom
#print axioms IndependentR06.cop_not_dvd
#print axioms IndependentR06.block_dvd
#print axioms IndependentR06.Valid.restrict
#print axioms IndependentR06.Valid.pos
#print axioms IndependentR06.divides
#print axioms IndependentR06.joint_mem
#print axioms IndependentR06.crt_count
#print axioms IndependentR06.joint_complete
#print axioms IndependentR06.joint_mono
#print axioms IndependentR06.joint_error
#print axioms IndependentR06.moment_count
#print axioms IndependentR06.alt_succ
#print axioms IndependentR06.alt_zero
#print axioms IndependentR06.alt_bounds
#print axioms IndependentR06.survivor_count
#print axioms IndependentR06.trunc_bounds
#print axioms IndependentR06.survivor_complete
#print axioms IndependentR06.complete_joint
#print axioms IndependentR06.joint_scaled
#print axioms IndependentR06.moment_error
#print axioms IndependentR06.trunc_error
#print axioms IndependentR06.pure_sieve
#print axioms IndependentR06.symm_insert
#print axioms IndependentR06.tangent_pow
#print axioms IndependentR06.symm_bound
#print axioms IndependentR06.density_scale
#print axioms IndependentR06.symm_scale
#print axioms IndependentR06.rounding_bound
#print axioms IndependentR06.sieve_bound
#print axioms IndependentR06.barred_valid
#print axioms IndependentR06.avoid_roots
#print axioms IndependentR06.grouped_sieve
#print axioms IndependentR06.is_u
#print axioms IndependentR06.domain
#print axioms IndependentR06.un_bound
#print axioms IndependentR06.unit_fermat
#print axioms IndependentR06.un_card
#print axioms IndependentR06.swap_injective
#print axioms IndependentR06.cast_pow_one
#print axioms IndependentR06.swap_image
#print axioms IndependentR06.barred_card
#print axioms IndependentR06.length_class_bound

end OeisA245212
