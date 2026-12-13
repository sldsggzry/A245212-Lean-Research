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


/- Preliminaries retained from the R26 standalone handoff. -/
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

theorem P_le_F {n : ℕ} (hn : 0 < n) : P n ≤ F n := by
  rw [F_decompose hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by unfold P; positivity))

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


theorem p5_pos {b : ℕ} (hb : 0<b) : 0 < P b := (s5_pos hb).trans_le (S_le_P b)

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

theorem SF_zero17 (p : ℕ) : S (p^0)=1 ∧ F (p^0)=1 := by norm_num [S,F,P]

theorem stripN19 {s m : ℕ} (h : s.Coprime m) {x:ℤ} (hd : (s:ℤ)∣x*m) : (s:ℤ)∣x := by
  have hh:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_right hh))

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

theorem frobenius20 {p:ℕ} (hp:p.Prime) (x d:ℕ) :
    (x:ℤ)^(p^d) ≡ (x:ℤ) [ZMOD (p:ℤ)] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_mul]
    exact (ih.pow p).trans (Int.modEq_iff_dvd.mpr (binom20 hp x)).symm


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


/- Further totient and dyadic lemmas from the R26 handoff. -/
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

namespace IndependentR03

theorem cop_not_dvd {l : ℕ} {x : ℤ} (hl : l.Prime) (h : ¬(l:ℤ) ∣ x) :
    IsCoprime (l:ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact (hl.coprime_iff_not_dvd.mpr (by rwa [← Int.natCast_dvd])).gcd_eq_one

theorem S_zero_class {p : ℕ} {d : ℤ} (hp : p.Prime) (hc : d ∣ (p:ℤ))
    (e : ℕ) : S (p^e) ≡ 1 [ZMOD d] := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp]
    have h : (p:ℤ)^(e+1) ≡ 0 [ZMOD d] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_pow hc (by omega))
    simpa using ih.add h


/-! ### Equal minimum at each prime-power block for every odd test prime -/

def v (q : ℕ) (x : ℤ) : ℕ := x.natAbs.factorization q
def Triangle (a b c : ℕ) : Prop := min a b ≤ c ∧ min a c ≤ b ∧ min b c ≤ a

theorem vd {q : ℕ} (hq : q.Prime) {x : ℤ} (hx : 0 < x) (d : ℕ) :
    (q:ℤ)^d ∣ x ↔ d ≤ v q x := by
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx.ne')

theorem v_mul {x y : ℤ} (q : ℕ) (hx : 0 < x) (hy : 0 < y) :
    v q (x*y) = v q x + v q y := by
  rw [v,v,v, Int.natAbs_mul, Nat.factorization_mul
    (Int.natAbs_ne_zero.mpr hx.ne') (Int.natAbs_ne_zero.mpr hy.ne'), Finsupp.add_apply]

theorem line_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*F (p^e) + S (p^e) = p*P (p^e) := by
  have h := L_pp hp e
  unfold H L at h
  linarith only [h]

/-- The difficult corner q ∣ p−1: one cannot cancel p−1 modulo q.
Instead use the full q^d-clock at length e+1 and subtract the last summand. -/
theorem local_PS {q p e d : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime)
    (ht : (q:ℤ)^d ∣ P (p^e)) (hs : (q:ℤ)^d ∣ S (p^e)) :
    (q:ℤ)^d ∣ F (p^e) := by
  by_cases h : (q:ℤ) ∣ (p:ℤ)-1
  · have hc : q.Coprime p := by
      apply hq.coprime_iff_not_dvd.mpr
      intro he
      have hd := dvd_sub (Int.natCast_dvd_natCast.mpr he) h
      rw [sub_sub_cancel] at hd
      exact hq.not_dvd_one (by exact_mod_cast hd)
    have heq : q^d ∣ e+1 := by
      rw [P_pp hp] at ht
      have hv : q^d ∣ p^e*(e+1) := by exact_mod_cast ht
      exact ((hc.pow_left d).pow_right e).dvd_of_dvd_mul_left hv
    obtain ⟨u,hu⟩ := heq
    have hpu : (p:ℤ)^u ≡ 1 [ZMOD (q:ℤ)] := by
      have hv : (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr h).symm
      simpa using hv.pow u
    have hv := clock20 hp ho hc hpu d
    rw [Nat.mul_comm u, ← hu] at hv
    have hh := hv.f.sub hv.t
    rw [F_step hp, add_sub_cancel_right, sub_self, Int.modEq_zero_iff_dvd, Nat.cast_pow] at hh
    exact hh
  · apply (cop_not_dvd hq h).pow_left.dvd_of_dvd_mul_left
    rw [show ((p:ℤ)-1)*F (p^e) = p*P (p^e) - S (p^e) by linarith only [line_pp hp e]]
    exact dvd_sub (dvd_mul_of_dvd_right ht _) hs

theorem local_FS {q p e d : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hf : (q:ℤ)^d ∣ F (p^e)) (hs : (q:ℤ)^d ∣ S (p^e)) :
    (q:ℤ)^d ∣ P (p^e) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hu : ¬ (q:ℤ) ∣ p := by
    intro hu
    have h₁ := (S_zero_class hp hu e).dvd_iff.mp ((dvd_pow_self (q:ℤ) hd.ne').trans hs)
    exact hq.not_dvd_one (by exact_mod_cast h₁)
  apply (cop_not_dvd hq hu).pow_left.dvd_of_dvd_mul_left
  rw [← line_pp hp e]
  exact dvd_add (dvd_mul_of_dvd_right hf _) hs

theorem local_FP {q p e d : ℕ} (hp : p.Prime)
    (hf : (q:ℤ)^d ∣ F (p^e)) (ht : (q:ℤ)^d ∣ P (p^e)) :
    (q:ℤ)^d ∣ S (p^e) := by
  rw [show S (p^e) = p*P (p^e) - ((p:ℤ)-1)*F (p^e) by linarith only [line_pp hp e]]
  exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hf _)

theorem local_triangle {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ) :
    Triangle (v q (F (p^e))) (v q (S (p^e))) (v q (P (p^e))) := by
  have hx : 0 < p^e := Nat.pow_pos hp.pos
  have u := vd hq (f5_pos hx)
  have w := vd hq (s5_pos hx)
  have t := vd hq (p5_pos hx)
  exact ⟨(t _).mp (local_FS hq hp ((u _).mpr (min_le_left _ _)) ((w _).mpr (min_le_right _ _))),
    (w _).mp (local_FP hp ((u _).mpr (min_le_left _ _)) ((t _).mpr (min_le_right _ _))),
    (u _).mp (local_PS hq ho hp ((t _).mpr (min_le_right _ _)) ((w _).mpr (min_le_left _ _)))⟩

theorem hit_triangle {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) : Triangle (v q (F n)) (v q (S n)) (v q (P n)) := by
  have he : F n + S n = 2*P n := by
    have hd : D n = 0 := sub_eq_zero.mpr ha
    rw [D_eq hn] at hd
    linarith only [hd]
  have u := vd hq (f5_pos hn)
  have w := vd hq (s5_pos hn)
  have t := vd hq (p5_pos hn)
  refine ⟨?_,?_,?_⟩
  · apply (t _).mp
    have h2 : ¬(q:ℤ) ∣ 2 := by
      intro h
      have : q ∣ 2 := by exact_mod_cast h
      have := (Nat.dvd_prime Nat.prime_two).mp this
      have := Nat.odd_iff.mp ho
      have := hq.two_le
      omega
    apply (cop_not_dvd hq h2).pow_left.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_add ((u _).mpr (min_le_left _ _)) ((w _).mpr (min_le_right _ _))
  · apply (w _).mp
    rw [show S n = 2 * P n - F n by linarith only [he]]
    exact dvd_sub (dvd_mul_of_dvd_right ((t _).mpr (min_le_right _ _)) _) ((u _).mpr (min_le_left _ _))
  · apply (u _).mp
    rw [show F n = 2 * P n - S n by linarith only [he]]
    exact dvd_sub (dvd_mul_of_dvd_right ((t _).mpr (min_le_right _ _)) _) ((w _).mpr (min_le_left _ _))

/-- An odd prime either cancels its entire P-order in a block, or none.
A single factor in S suffices to force full cancellation. -/
theorem cover {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ)
    (hs : (q:ℤ) ∣ S (p^e)) : v q (P (p^e)) ≤ v q (S (p^e)) := by
  have hc : q.Coprime p := by
    apply hq.coprime_iff_not_dvd.mpr
    intro he
    have hv := (S_zero_class hp (Int.natCast_dvd_natCast.mpr he) e).dvd_iff.mp hs
    exact hq.not_dvd_one (by exact_mod_cast hv)
  have hx : 0 < p^e := Nat.pow_pos hp.pos
  let d := v q (P (p^e))
  have ht : (q:ℤ)^d ∣ P (p^e) := (vd hq (p5_pos hx) d).mpr le_rfl
  rw [P_pp hp] at ht
  have hv : q^d ∣ p^e*(e+1) := by exact_mod_cast ht
  obtain ⟨u,hu⟩ := ((hc.pow_left d).pow_right e).dvd_of_dvd_mul_left hv
  have hg : (p:ℤ)^(e+1) ≡ 1 [ZMOD (q:ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,← S_geom hp e]
    exact dvd_mul_of_dvd_right hs _
  have hpu : (p:ℤ)^u ≡ 1 [ZMOD (q:ℤ)] := by
    rw [hu,Nat.mul_comm, pow_mul] at hg
    have hf := frobenius20 hq (p^u) d
    rw [Nat.cast_pow] at hf
    exact hf.symm.trans hg
  have hclock := clock20 hp ho hc hpu d
  rw [Nat.mul_comm u, ← hu] at hclock
  have hw := Int.modEq_iff_dvd.mp hclock.s.symm
  rw [S_step hp] at hw
  have hmul : ((q^d:ℕ):ℤ) ∣ S (p^e)*p := by
    rwa [show S (p^e)*p = S (p^e) + (p:ℤ)^(e+1)-1 by linarith only [S_geom hp e]]
  apply (vd hq (s5_pos hx) d).mp
  rw [← Nat.cast_pow]
  exact stripN19 (hc.pow_left d) hmul

def paid (q b : ℕ) : ℕ := if (q:ℤ) ∣ S b then v q (P b) else 0
def rem (q : ℕ) (X : ℕ → ℤ) (b : ℕ) : ℕ := v q (X b) - paid q b
def total (q : ℕ) (X : ℕ → ℤ) (n : ℕ) : ℕ :=
  SupportSum19 (fun p e => rem q X (p^e)) n
def already (q n : ℕ) : ℕ := SupportSum19 (fun p e => paid q (p^e)) n

theorem paid_eq {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ) :
    paid q (p^e) = min (v q (P (p^e))) (v q (S (p^e))) := by
  unfold paid
  split_ifs with h
  · exact (min_eq_left (cover hq ho hp e h)).symm
  · have hs : v q (S (p^e)) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])
    omega

theorem paid_bounds {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ) :
    paid q (p^e) ≤ v q (F (p^e)) ∧ paid q (p^e) ≤ v q (S (p^e)) ∧
    paid q (p^e) ≤ v q (P (p^e)) := by
  have h := local_triangle hq ho hp e
  unfold Triangle at h
  rw [paid_eq hq ho hp]
  omega

/-- Every block has positive excess on at most one axis. -/
theorem disjoint {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ) :
    (rem q F (p^e) = 0 ∨ rem q S (p^e) = 0) ∧
    (rem q F (p^e) = 0 ∨ rem q P (p^e) = 0) ∧
    (rem q S (p^e) = 0 ∨ rem q P (p^e) = 0) := by
  have h := local_triangle hq ho hp e
  unfold Triangle at h
  unfold rem
  rw [paid_eq hq ho hp]
  omega

theorem account {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n) :
    v q (F n) = total q F n + already q n ∧
    v q (S n) = total q S n + already q n ∧
    v q (P n) = total q P n + already q n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [v,S,F,P,total,already,SupportSum19]
  | prime_pow p e hp he =>
    have h := paid_bounds hq ho hp e
    simp only [total,already,SupportSum19.pp _ hp he,rem]
    omega
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    specialize ix x0
    specialize iy y0
    rw [F_mul hc,S_mul hc,P_mul hc,v_mul q (f5_pos x0) (f5_pos y0),
      v_mul q (s5_pos x0) (s5_pos y0),v_mul q (p5_pos x0) (p5_pos y0)]
    simp only [total,already,SupportSum19.mul _ x0 y0 hc] at *
    omega

/-- Exact three-way budget at every odd prime, not only at primes of n. -/
theorem budget {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) :
    Triangle (total q F n) (total q S n) (total q P n) := by
  have ht := hit_triangle hq ho hn ha
  obtain ⟨u,vv,w⟩ := account hq ho hn
  rw [u,vv,w] at ht
  unfold Triangle at *
  omega

theorem has_supplier {q n : ℕ} {X : ℕ → ℤ} :
    0 < total q X n ↔ ∃ p ∈ n.primeFactors, 0 < rem q X (p^n.factorization p) := by
  unfold total SupportSum19
  constructor
  · intro h
    obtain ⟨p,hp,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨p,hp,Nat.pos_of_ne_zero hv⟩
  · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)

/-- If two axes have any uncancelled contribution, the third must have a
supplier at a THIRD DISTINCT prime. -/
theorem rainbow {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ))
    (h : 0 < total q F n ∧ 0 < total q S n ∨
         0 < total q F n ∧ 0 < total q P n ∨
         0 < total q S n ∧ 0 < total q P n) :
    ∃ x ∈ n.primeFactors, ∃ y ∈ n.primeFactors, ∃ z ∈ n.primeFactors,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      0 < rem q F (x^n.factorization x) ∧
      0 < rem q S (y^n.factorization y) ∧
      0 < rem q P (z^n.factorization z) := by
  have hb := budget hq ho hn ha
  unfold Triangle at hb
  obtain ⟨x,hx,xf⟩ := has_supplier.mp (show 0 < total q F n by omega)
  obtain ⟨y,hy,ys⟩ := has_supplier.mp (show 0 < total q S n by omega)
  obtain ⟨z,hz,zp⟩ := has_supplier.mp (show 0 < total q P n by omega)
  refine ⟨x,hx,y,hy,z,hz,?_,?_,?_,xf,ys,zp⟩
  · rintro rfl
    have := disjoint hq ho (Nat.mem_primeFactors.mp hx).1 (n.factorization x)
    omega
  · rintro rfl
    have := disjoint hq ho (Nat.mem_primeFactors.mp hx).1 (n.factorization x)
    omega
  · rintro rfl
    have := disjoint hq ho (Nat.mem_primeFactors.mp hy).1 (n.factorization y)
    omega

/-! ### A test at the largest support prime; no fixed modulus -/

theorem lift_power {q : ℕ} {x : ℤ} (hx : x ≡ 1 [ZMOD (q:ℤ)]) (d : ℕ) :
    (q:ℤ)^(d+1) ∣ x^(q^d)-1 := by
  induction d with
  | zero =>
    simpa using Int.modEq_iff_dvd.mp hx.symm
  | succ d ih =>
    let y := x^(q^d)
    have hy : y ≡ 1 [ZMOD (q:ℤ)] := by simpa [y] using hx.pow (q^d)
    have hz : (q:ℤ) ∣ ∑ i ∈ Finset.range q, (y^i-1) := by
      apply Finset.dvd_sum
      intro i _
      simpa using Int.modEq_iff_dvd.mp (hy.pow i).symm
    rw [Finset.sum_sub_distrib] at hz
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have hh := dvd_add hz (dvd_refl (q:ℤ))
    rw [sub_add_cancel] at hh
    rw [pow_succ q d, pow_mul, ← mul_geom_sum, pow_succ (q:ℤ) (d+1)]
    exact mul_dvd_mul ih hh

/-- For p not 1 mod q, whenever q divides S there is at least one
uncancelled q-factor on the S-axis, even if q divides the block length. -/
theorem S_excess {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (e : ℕ)
    (hu : ¬(q:ℤ) ∣ (p:ℤ)-1) (hs : (q:ℤ) ∣ S (p^e)) :
    v q (P (p^e)) < v q (S (p^e)) := by
  have hc : q.Coprime p := by
    apply hq.coprime_iff_not_dvd.mpr
    intro he
    have hv := (S_zero_class hp (Int.natCast_dvd_natCast.mpr he) e).dvd_iff.mp hs
    exact hq.not_dvd_one (by exact_mod_cast hv)
  have hx : 0 < p^e := Nat.pow_pos hp.pos
  let d := v q (P (p^e))
  have ht : (q:ℤ)^d ∣ P (p^e) := (vd hq (p5_pos hx) d).mpr le_rfl
  rw [P_pp hp] at ht
  have hv : q^d ∣ p^e*(e+1) := by exact_mod_cast ht
  obtain ⟨u,hu'⟩ := ((hc.pow_left d).pow_right e).dvd_of_dvd_mul_left hv
  have hg : (p:ℤ)^(e+1) ≡ 1 [ZMOD (q:ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,← S_geom hp e]
    exact dvd_mul_of_dvd_right hs _
  rw [hu',Nat.mul_comm, pow_mul] at hg
  have hf := frobenius20 hq (p^u) d
  rw [Nat.cast_pow] at hf
  have hpow := lift_power (hf.symm.trans hg) d
  change d+1 ≤ _
  apply (vd hq (s5_pos hx) _).mp
  apply (cop_not_dvd hq hu).pow_left.dvd_of_dvd_mul_left
  rw [S_geom hp e,hu',Nat.mul_comm,pow_mul]
  exact hpow

theorem no_F_excess {q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime) (e : ℕ)
    (hu : ¬(q:ℤ) ∣ (p:ℤ)-1) (ht : (q:ℤ) ∣ P (p^e)) :
    rem q F (p^e) = 0 := by
  have hx : 0 < p^e := Nat.pow_pos hp.pos
  have htp : 1 ≤ v q (P (p^e)) := (vd hq (p5_pos hx) 1).mp (by simpa using ht)
  have hv := local_triangle hq ho hp e
  unfold Triangle at hv
  unfold rem
  rw [paid_eq hq ho hp]
  by_cases hs : (q:ℤ) ∣ S (p^e)
  · have := S_excess hq hp e hu hs
    omega
  · have : v q (S (p^e)) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])
    omega

theorem p_is_supplier {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hd : q ∣ n) :
    0 < total q P n := by
  have hx : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩
  apply has_supplier.mpr
  refine ⟨q,hx,?_⟩
  let e := n.factorization q
  have he : 0 < e := support_pos hx
  have hu : ¬(q:ℤ) ∣ S (q^e) := by
    intro hs
    have hv := (S_zero_class hq (dvd_refl (q:ℤ)) e).dvd_iff.mp hs
    exact hq.not_dvd_one (by exact_mod_cast hv)
  change 0 < rem q P (q^e)
  rw [rem,paid,if_neg hu,Nat.sub_zero]
  apply (vd hq (p5_pos (Nat.pow_pos hq.pos (n:=e))) 1).mp
  rw [pow_one,P_pp hq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _

/-- Adaptive all-length obstruction. All other lengths are taken modulo a
prime of the input. They need not be even or multiples of q−1. -/
theorem active {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hd : q ∣ n)
    (hu : ∀ p ∈ n.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1)
    (hlen : ∀ p ∈ n.primeFactors, p ≠ q → q ∣ n.factorization p+1) :
    ∀ p ∈ n.primeFactors, ¬(p:ℤ)^(n.factorization p+1) ≡ 1 [ZMOD (q:ℤ)] := by
  have hft : total q F n = 0 := by
    unfold total SupportSum19
    apply Finset.sum_eq_zero
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    apply no_F_excess hq ho hpr _ (hu p hp)
    rw [P_pp hpr]
    by_cases h : p = q
    · subst p
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (support_pos hp).ne') _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast hlen p hp h) _
  have ht := p_is_supplier hq hn hd
  have hb := budget hq ho hn ha
  unfold Triangle at hb
  have hst : total q S n = 0 := by omega
  intro p hp hpow
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hv := Int.modEq_iff_dvd.mp hpow.symm
  rw [← S_geom hpr] at hv
  have hs := (cop_not_dvd hq (hu p hp)).dvd_of_dvd_mul_left hv
  have hpos : 0 < total q S n := by
    apply has_supplier.mpr
    refine ⟨p,hp,?_⟩
    rw [rem,paid,if_pos hs]
    exact Nat.sub_pos_of_lt (S_excess hq hpr _ (hu p hp) hs)
  omega

theorem largest {q n : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hd : q ∣ n)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q)
    (hlen : ∀ p ∈ n.primeFactors, p ≠ q → q ∣ n.factorization p+1) :
    ∀ p ∈ n.primeFactors, ¬(p:ℤ)^(n.factorization p+1) ≡ 1 [ZMOD (q:ℤ)] := by
  apply active hq ho hn ha hd _ hlen
  intro p hp hu
  have h₂ := (Nat.mem_primeFactors.mp hp).1.two_le
  have he := Int.le_of_dvd (show 0 < (p:ℤ)-1 by omega) hu
  have := hmax p hp
  omega

/-! ### From a local obstruction to a support-wide contradiction
The projection and the clock_unit lemma below are retained from Independent-R01. -/
def C (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, (1 - (p : ℤ))
def Q (b : ℕ) : ℤ := P b / (Int.gcd (P b) (S b) : ℤ)
def Clock (m : ℕ) (d : ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, d ∣ Q (p ^ m.factorization p)

theorem c_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    C (a*b) = C a * C b := by
  unfold C
  rw [primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]

theorem c_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) : C (p^e) = 1 - (p:ℤ) := by
  simp only [C, primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]

theorem clock_left {a b : ℕ} {d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (h : Clock (a*b) d) : Clock a d := by
  intro p hp
  have hpb : ¬p ∣ b := by
    intro hh
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hp).1, hh, hb.ne'⟩)
  have hmem : p ∈ (a*b).primeFactors := by
    rw [primeFactors_mul ha.ne' hb.ne']
    exact Finset.mem_union.mpr (.inl hp)
  have hh := h p hmem
  rwa [factorization_mul_apply_of_coprime hc, factorization_eq_zero_of_not_dvd hpb,
    add_zero] at hh

theorem local_line {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (1 - (p:ℤ)) * F (p^e) = S (p^e) - (p:ℤ)*P (p^e) := by
  have h := L_pp hp e
  unfold L H at h
  linarith only [h]

theorem split {m : ℕ} {d : ℤ} (hm : 1 < m) (h : Clock m d) :
    ∃ g X Y Z : ℤ, g ≠ 0 ∧ P m = g * X ∧ C m * F m = g * Y ∧ S m = g * Z ∧
       d ^ m.primeFactors.card ∣ X ∧ IsCoprime d Z ∧ Y ≡ Z [ZMOD d] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hd := h p (by rw [primeFactors_prime_pow he.ne' hp]; simp)
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hd
    let b := p^e
    let g : ℤ := Int.gcd (P b) (S b)
    let X := P b / g
    let Z := S b / g
    have hP : 0 < P b := by
      unfold b
      rw [P_pp hp]
      have := hp.pos
      positivity
    have hg := Int.gcd_pos_of_ne_zero_left (S b) hP.ne'
    have hx : g * X = P b := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hz : g * Z = S b := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hcop : IsCoprime X Z :=
      Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
    refine ⟨g, X, Z - p*X, Z, by unfold g; positivity, hx.symm, ?_, hz.symm, ?_,
      hcop.of_isCoprime_of_dvd_left hd, ?_⟩
    · rw [c_pp hp he, local_line hp]
      rw [mul_sub, mul_left_comm g (p:ℤ), hz, hx]
    · rw [primeFactors_prime_pow he.ne' hp, Finset.card_singleton, pow_one]
      exact hd
    · rw [Int.modEq_iff_dvd, sub_sub_cancel]
      exact dvd_mul_of_dvd_right hd _
  | coprime a b ha hb hc ia ib =>
    obtain ⟨g, x, y, z, hg, hx, hy, hz, hd, hu, he⟩ :=
      ia ha (clock_left (by omega) (by omega) hc h)
    obtain ⟨G, X, Y, Z, hG, hX, hY, hZ, hD, hU, hE⟩ :=
      ib hb (clock_left (by omega) (by omega) hc.symm (mul_comm a b ▸ h))
    refine ⟨g * G, x * X, y * Y, z * Z, mul_ne_zero hg hG, ?_, ?_, ?_, ?_,
      hu.mul_right hU, he.mul hE⟩
    · rw [P_mul hc, hx, hX]; ring
    · rw [c_mul (by omega) (by omega) hc, F_mul hc, mul_mul_mul_comm (C a), hy, hY]; ring
    · rw [S_mul hc, hz, hZ]; ring
    · rw [primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint
        hc.disjoint_primeFactors, pow_add]
      exact mul_dvd_mul hd hD

theorem hit_eq {n : ℕ} (hn : 0 < n) (hit : a n = (σ 1 n : ℤ)) :
    2 * P n = F n + S n := by
  have hd : D n = 0 := sub_eq_zero.mpr hit
  rw [D_eq hn] at hd
  linarith only [hd]

/-- Projection of a whole unitary block. The modulus may be chosen after n is given. -/
theorem projection {m b : ℕ} {d : ℤ} (hm : 1 < m) (hb : 0 < b) (hc : b.Coprime m)
    (h : Clock m d) (hit : a (b*m) = (σ 1 (b*m) : ℤ)) :
    d ∣ F b + C m * S b := by
  obtain ⟨g, X, Y, Z, hg, hx, hy, hz, hd, hu, he⟩ := split hm h
  have head := hit_eq (by positivity) hit
  rw [P_mul hc, F_mul hc, S_mul hc] at head
  have eq : F b * Y + C m * S b * Z = 2 * C m * P b * X := by
    apply mul_left_cancel₀ hg
    calc
      _ = C m * (F b * F m + S b * S m) := by
        rw [hz]; linarith only [congrArg (fun t : ℤ => F b * t) hy]
      _ = _ := by rw [← head, hx]; ring
  have hcard : 0 < m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact Finset.card_pos.mpr ⟨p, mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  have hdX : d ∣ X := (dvd_pow_self d hcard.ne').trans hd
  apply hu.dvd_of_dvd_mul_right
  rw [add_mul]
  exact ((he.mul_left (F b)).add_right (C m * S b * Z)).dvd_iff.mp
    (by rw [eq]; exact dvd_mul_of_dvd_right hdX _)

theorem support {n : ℕ} {d : ℤ} (hn : 1 < n) (h : Clock n d)
    (hit : a n = (σ 1 n : ℤ)) : d ∣ 1 + C n := by
  have hx := projection hn Nat.one_pos (Nat.coprime_one_left n) h (by simpa using hit)
  have hF : F 1 = 1 := by simp [F, P]
  have hS : S 1 = 1 := by simp [S]
  rwa [hF, hS, mul_one] at hx

theorem clock_unit {b : ℕ} {d : ℤ} (hp : d ∣ P b) (hs : IsCoprime d (S b)) :
    d ∣ Q b := by
  have h := hs.of_isCoprime_of_dvd_right (Int.gcd_dvd_right (P b) (S b))
  apply h.dvd_of_dvd_mul_left
  rw [Q, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  exact hp


def Radical (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, (p:ℤ)

theorem active_power {q n d : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 1 < n)
    (ha : a n = (σ 1 n:ℤ)) (hd : q ∣ n)
    (hu : ∀ p ∈ n.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1)
    (hd0 : 0 < d) (hd1 : d ≤ n.factorization q)
    (hlen : ∀ p ∈ n.primeFactors, p ≠ q → q^d ∣ n.factorization p+1) :
    (q:ℤ)^d ∣ 1 + C n := by
  have ht := active hq ho (by omega) ha hd hu (fun p hp he =>
    (dvd_pow_self _ hd0.ne').trans (hlen p hp he))
  apply support hn _ ha
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  apply clock_unit
  · rw [P_pp hpr]
    by_cases he : p = q
    · subst p
      exact dvd_mul_of_dvd_left (pow_dvd_pow (q:ℤ) hd1) _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast hlen p hp he) _
  · apply IsCoprime.pow_left
    apply cop_not_dvd hq
    intro hs
    apply ht p hp
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,← S_geom hpr]
    exact dvd_mul_of_dvd_right hs _

theorem size_cut {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    2 ≤ (C m).natAbs ∧ (C m).natAbs < (Radical m).natAbs ∧
    (1+C m).natAbs < (Radical m).natAbs := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    rw [c_pp hp he, Radical, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]
    have hp' := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_pow_self p he.ne'))
    have := hp.two_le
    omega
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    obtain ⟨xa,xb,_⟩ := ix hx (ho.of_dvd_nat (dvd_mul_right _ _))
    obtain ⟨ya,yb,_⟩ := iy hy (ho.of_dvd_nat (dvd_mul_left _ _))
    have hr : Radical (x*y) = Radical x*Radical y := by
      unfold Radical
      rw [Nat.primeFactors_mul x0.ne' y0.ne', Finset.prod_union hc.disjoint_primeFactors]
    rw [hr,c_mul x0 y0 hc,Int.natAbs_mul,Int.natAbs_mul]
    have hs := Int.natAbs_add_le 1 (C x*C y)
    rw [Int.natAbs_mul, Int.natAbs_one] at hs
    have hu : 2*2 ≤ (C x).natAbs * (C y).natAbs := Nat.mul_le_mul xa ya
    have hv := Nat.mul_le_mul (show (C x).natAbs+1 ≤ (Radical x).natAbs from xb)
      (show (C y).natAbs+1 ≤ (Radical y).natAbs from yb)
    constructor
    · omega
    constructor <;> nlinarith only [hs,hu,hv,xa,ya]

/-- No odd solution above one can fully synchronize its block lengths
against the other primes of a support with no p = 1 mod q edges. -/
theorem no_closed_odd {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : ∀ q ∈ n.primeFactors, ∀ p ∈ n.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1)
    (hlen : ∀ q ∈ n.primeFactors, ∀ p ∈ n.primeFactors, p ≠ q → q ∣ n.factorization p+1) :
    a n ≠ (σ 1 n:ℤ) := by
  intro ha
  have hd : Radical n ∣ 1 + C n := by
    unfold Radical
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      change IsCoprime (i:ℤ) (j:ℤ)
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast,Int.natAbs_natCast]
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hi).1
        (Nat.mem_primeFactors.mp hj).1).mpr hij).gcd_eq_one
    · intro q hq
      obtain ⟨hpr,dv,_⟩ := Nat.mem_primeFactors.mp hq
      have hv := active_power hpr (ho.of_dvd_nat dv) hn ha dv (hu q hq) (d:=1)
        (by decide) (support_pos hq) (by simpa using hlen q hq)
      simpa using hv
  obtain ⟨hl,_,hs⟩ := size_cut hn ho
  have hpos : 0 < (1+C n).natAbs := by omega
  exact hs.not_ge (Nat.le_of_dvd hpos (Int.natAbs_dvd_natAbs.mpr hd))

/-- Mixed lengths example. Since 2 has order 3 mod 7, the 2-block alone
can witness failure, with all other lengths merely divisible by 7. -/
theorem seven_family {n : ℕ} (hn : 0 < n) (h₂ : 2 ∣ n) (h₇ : 7 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, ¬(7:ℤ) ∣ (p:ℤ)-1)
    (hlen : ∀ p ∈ n.primeFactors, p ≠ 7 → 7 ∣ n.factorization p+1)
    (ht : 3 ∣ n.factorization 2+1) : a n ≠ (σ 1 n:ℤ) := by
  intro ha
  have hu' : ∀ p ∈ n.primeFactors, ¬(↑(7:ℕ):ℤ) ∣ (p:ℤ)-1 := by simpa using hu
  have he := active (q:=7) (by decide) (by decide) hn ha h₇ hu' hlen 2
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₂,hn.ne'⟩)
  apply he
  obtain ⟨u,hu⟩ := ht
  rw [hu,pow_mul]
  have hh : (↑(2:ℕ):ℤ)^3 ≡ 1 [ZMOD (↑(7:ℕ):ℤ)] := by decide
  simpa using hh.pow u

end IndependentR03

namespace IndependentR04
open IndependentR03

/-! ### Gap between the limiting Euler product and 2 -/

def Phi (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, ((p:ℤ)-1)
def gap (m : ℕ) : ℤ := Radical m - 2*Phi m

theorem rad_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    Radical (x*y) = Radical x * Radical y := by
  rw [Radical,Radical,Radical,Nat.primeFactors_mul hx.ne' hy.ne',
    Finset.prod_union hc.disjoint_primeFactors]

theorem phi_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    Phi (x*y) = Phi x * Phi y := by
  rw [Phi,Phi,Phi,Nat.primeFactors_mul hx.ne' hy.ne',
    Finset.prod_union hc.disjoint_primeFactors]

theorem rad_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Radical (p^e) = p := by
  simp only [Radical, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]

theorem phi_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Phi (p^e) = (p:ℤ)-1 := by
  simp only [Phi, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]

theorem rad_pos (m : ℕ) : 0 < Radical m := by
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos

theorem phi_pos (m : ℕ) : 0 < Phi m := by
  apply Finset.prod_pos
  intro p hp
  exact sub_pos.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt)

theorem rad_odd {m : ℕ} (ho : Odd m) : Odd (Radical m) := by
  apply Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) (by simp)
  intro p hp
  have hv := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
  rw [Int.odd_iff]
  omega

theorem phi_signed (m : ℕ) : C m = Phi m ∨ C m = -Phi m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [C,Phi]
  | one => simp [C,Phi]
  | prime_pow p e hp he => right; rw [c_pp hp he,phi_pp hp he]; ring
  | coprime x y hx hy hc ix iy =>
    rw [c_mul (by omega) (by omega) hc,phi_mul (by omega) (by omega) hc]
    rcases ix with h|h <;> rcases iy with j|j <;> simp [h,j]

theorem phi_identity {m : ℕ} (hm : 0 < m) :
    Radical m * m.totient = Phi m * (m:ℤ) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [Radical,Phi]
  | prime_pow p e hp he =>
    rw [rad_pp hp he,phi_pp hp he]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_sub hp.one_le,
      Nat.cast_one,Nat.cast_pow,Nat.cast_pow,pow_succ]
    ring
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    rw [rad_mul x0 y0 hc, phi_mul x0 y0 hc,Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul]
    rw [mul_mul_mul_comm,ix x0,iy y0]
    ring

theorem odd_gap {m : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ)) :
    0 < gap m ∧ Odd (gap m) := by
  have h₁ : 2*m.totient ≤ m := le_of_not_gt (fun ht => (odd_totient_strict ho hm ht).ne ha.symm)
  have h₂ : (2:ℤ)*m.totient ≤ m := by exact_mod_cast h₁
  have hg : 0 ≤ gap m := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ)<m by omega)
    unfold gap
    linarith only [mul_le_mul_of_nonneg_left h₂ (rad_pos m).le,phi_identity (m:=m) (by omega)]
  have hod : Odd (gap m) := by
    rw [Int.odd_iff,gap]
    have := Int.odd_iff.mp (rad_odd ho)
    omega
  exact ⟨by have := Int.odd_iff.mp hod; omega,hod⟩

theorem phi_F {m : ℕ} (hm : 0 < m) : Phi m * F m ≤ Radical m * P m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [Phi,Radical,F,P]
  | prime_pow p e hp he =>
    rw [rad_pp hp he,phi_pp hp he]
    linarith only [line_pp hp e,s5_pos hm]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    rw [rad_mul x0 y0 hc,phi_mul x0 y0 hc,F_mul hc,P_mul hc,mul_mul_mul_comm,
        mul_mul_mul_comm (Radical x)]
    exact mul_le_mul (ix x0) (iy y0) (mul_pos (phi_pos y) (f5_pos y0)).le
      (mul_pos (rad_pos x) (p5_pos x0)).le

/-- Scale B relative to the least weighted block length (p−1)(e_p+1).
The common multiplier L is allowed so that fractional lower bounds are exact. -/
def Wide (B L : ℤ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, B ≤ L*((p:ℤ)-1)*(m.factorization p+1:ℤ)

theorem wide_left {B L : ℤ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h : Wide B L (x*y)) : Wide B L x := by
  intro p hp
  have hpb : ¬p ∣ y := by
    intro hh
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hh, hy.ne'⟩)
  have hmem : p ∈ (x*y).primeFactors := by
    rw [Nat.primeFactors_mul hx.ne' hy.ne']
    exact Finset.mem_union.mpr (.inl hp)
  have hh := h p hmem
  rwa [Nat.factorization_mul_apply_of_coprime hc,
    Nat.factorization_eq_zero_of_not_dvd hpb,add_zero] at hh

theorem weighted {B L : ℤ} {m : ℕ} (hm : 0 < m) (hb : 0 < B) (hl : 0 < L)
    (hw : Wide B L m) :
    B * (Radical m * P m - Phi m * F m) ≤
       L * m.primeFactors.card * Radical m * P m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [Phi,Radical,F,P]
  | prime_pow p e hp he =>
    have h₁ := hw p (by simp [Nat.primeFactors_prime_pow he.ne' hp])
    rw [hp.factorization_pow,Finsupp.single_eq_same] at h₁
    rw [rad_pp hp he,phi_pp hp he,Nat.primeFactors_prime_pow he.ne' hp,
      Finset.card_singleton,Nat.cast_one]
    rw [show (p:ℤ)*P (p^e)-((p:ℤ)-1)*F (p^e)=S (p^e) by linarith only [line_pp hp e]]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (s5_pos hm).le
    have h₃ := congrArg (fun t:ℤ => L*((e:ℤ)+1)*t) (S_geom hp e)
    rw [P_pp hp]
    simp only [pow_succ] at h₃
    linarith only [h₂,h₃,show 0 < L*((e:ℤ)+1) by positivity]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    have h₁ := ix x0 (wide_left x0 y0 hc hw)
    have h₂ := iy y0 (wide_left y0 x0 hc.symm (by rw [Nat.mul_comm]; exact hw))
    have gx := sub_nonneg.mpr (phi_F x0)
    have gy := sub_nonneg.mpr (phi_F y0)
    rw [rad_mul x0 y0 hc,phi_mul x0 y0 hc,P_mul hc,F_mul hc,
      Nat.primeFactors_mul x0.ne' y0.ne',Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos (rad_pos y) (p5_pos y0)).le,
      mul_le_mul_of_nonneg_right h₂ (mul_pos (rad_pos x) (p5_pos x0)).le,
      mul_nonneg hb.le (mul_nonneg gx gy)]

theorem hit_upper {B L : ℤ} {m : ℕ} (hm : 0 < m) (ha : a m = (σ 1 m:ℤ))
    (hb : 0 < B) (hl : 0 < L) (hw : Wide B L m) :
    B * gap m < L * m.primeFactors.card * Radical m := by
  apply lt_of_mul_lt_mul_right _ (p5_pos hm).le
  have h := hit_eq hm ha
  unfold gap
  linarith only [weighted hm hb hl hw,congrArg (fun t : ℤ => B*Phi m*t) h,
    mul_pos (mul_pos hb (phi_pos m)) (s5_pos hm)]

/-! ### The congruence gap. This step only tests the largest odd prime,
not all smaller primes, so edges p ≡ 1 mod q among small primes are harmless. -/

theorem gap_mod {m : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    {D : ℤ} (hr : D ∣ Radical m) (hc : D ∣ 1 + C m) : D-2 ≤ gap m := by
  obtain ⟨hg,hodd⟩ := odd_gap hm ho ha
  rcases phi_signed m with he|he
  · rw [he] at hc
    have h₁ : D ∣ gap m - 2 := by
      rw [show gap m - 2 = Radical m - 2*(1+Phi m) by unfold gap; ring]
      exact dvd_sub hr (dvd_mul_of_dvd_right hc 2)
    have hv := Int.odd_iff.mp hodd
    have hnz : gap m - 2 ≠ 0 := by omega
    have ha' : 0 < (↑(gap m - 2).natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hnz
    have := Int.le_of_dvd ha' (Int.dvd_natAbs.mpr h₁)
    omega
  · rw [he] at hc
    have h₁ : D ∣ gap m + 2 := by
      rw [show gap m + 2 = Radical m + 2*(1 + -Phi m) by unfold gap; ring]
      exact dvd_add hr (dvd_mul_of_dvd_right hc 2)
    have := Int.le_of_dvd (show 0 < gap m + 2 by omega) h₁
    omega

theorem q_gap {m q : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    (hq : q ∈ m.primeFactors) (hu : ∀ p ∈ m.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1)
    (hlen : ∀ p ∈ m.primeFactors, p ≠ q → q ∣ m.factorization p+1) :
    (q:ℤ)-2 ≤ gap m := by
  have h₁ : (q:ℤ) ∣ Radical m := Finset.dvd_prod_of_mem (fun i : ℕ => (i:ℤ)) hq
  obtain ⟨hpr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have hv := active_power hpr (ho.of_dvd_nat dv) hm ha dv hu (d:=1)
    (by decide) (support_pos hq) (by simpa using hlen)
  exact gap_mod hm ho ha h₁ (by simpa using hv)

theorem odd_count {m q : ℕ} (ho : Odd m) (hmax : ∀ p ∈ m.primeFactors, p ≤ q) :
    2*m.primeFactors.card+1 ≤ q ∨ q=0 := by
  have hh (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p ∧ p%2=1 ∧ p≤q := by
    obtain ⟨hpr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hp₂ := Nat.odd_iff.mp (ho.of_dvd_nat dv)
    exact ⟨by have := hpr.two_le;omega,hp₂,hmax p hp⟩
  have h : m.primeFactors.card ≤ (Finset.range ((q-1)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p-3)/2)
    · intro p hp
      have := hh p hp
      exact Finset.mem_range.mpr (by change (p-3)/2 < _; omega)
    · intro p hp r hr he
      have hp' := hh p hp
      have hr' := hh r hr
      dsimp only at he
      omega
  rw [Finset.card_range] at h
  omega

theorem odd_two {m : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ)) :
    2 ≤ m.primeFactors.card := by
  have hg := (odd_gap hm ho ha).1
  have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  by_contra! hh
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show m.primeFactors.card = 1 by omega)
  have ht : p ∈ m.primeFactors := by simp [hp]
  have hpr := (Nat.mem_primeFactors.mp ht).1.two_le
  rw [gap,Radical,Phi,hp,Finset.prod_singleton,Finset.prod_singleton] at hg
  omega

theorem at_max {m q : ℕ} (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hlen : ∀ p ∈ m.primeFactors, p ≠ q → q ∣ m.factorization p+1) :
    (q:ℤ)-2 ≤ gap m ∧ 3*(m.primeFactors.card:ℤ) ≤ 2*gap m := by
  have hm := Nat.nonempty_primeFactors.mp (show m.primeFactors.Nonempty from ⟨q,hq⟩)
  have hq' := (Nat.mem_primeFactors.mp hq).1.two_le
  have hn := odd_count ho hmax
  have h₂ := odd_two hm ho ha
  have h₁ : (q:ℤ)-2 ≤ gap m := by
    apply q_gap hm ho ha hq _ hlen
    intro p hp hu
    have hpr := (Nat.mem_primeFactors.mp hp).1.two_le
    have he := Int.le_of_dvd (show 0 < (p:ℤ)-1 by omega) hu
    have := hmax p hp
    omega
  exact ⟨h₁,by omega⟩

/-- If all the *other* lengths have the largest support prime as a factor,
some weighted length must be strictly smaller than r·rad(m)/(q−2). -/
theorem short_weighted {m q : ℕ} (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hlen : ∀ p ∈ m.primeFactors, p ≠ q → q ∣ m.factorization p+1) :
    ∃ p ∈ m.primeFactors, ((q:ℤ)-2)*((p:ℤ)-1)*(m.factorization p+1:ℤ) <
      m.primeFactors.card * Radical m := by
  have hm := Nat.nonempty_primeFactors.mp (show m.primeFactors.Nonempty from ⟨q,hq⟩)
  have hq' := (Nat.mem_primeFactors.mp hq).1.two_le
  have hn := odd_count ho hmax
  have h₂ := odd_two hm ho ha
  have h₁ := (at_max ho ha hq hmax hlen).1
  by_contra! h
  have hp : 0 < m.primeFactors.card * Radical m :=
    mul_pos (show (0:ℤ)<m.primeFactors.card by omega) (rad_pos m)
  have hh := hit_upper (m:=m) (by omega) ha hp (show 0 < (q:ℤ)-2 by omega) h
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hp.le]

/-- Infinite-class theorem. Only the largest prime must divide all other
lengths. No synchronized divisibility among smaller primes is required. -/
theorem odd_short {m q : ℕ} (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hlen : ∀ p ∈ m.primeFactors, p ≠ q → q ∣ m.factorization p+1) :
    ∃ p ∈ m.primeFactors, (p:ℤ)*(m.factorization p+1:ℤ) < Radical m := by
  have hm := Nat.nonempty_primeFactors.mp (show m.primeFactors.Nonempty from ⟨q,hq⟩)
  have h₁ := (at_max ho ha hq hmax hlen).2
  by_contra! h
  have hw : Wide (2*Radical m) 3 m := by
    intro p hp
    have ht := (Nat.mem_primeFactors.mp hp).1.two_le
    have hu := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
    have hp' : (2:ℤ)*p ≤ 3*((p:ℤ)-1) := by omega
    linarith only [h p hp, mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ (m.factorization p+1:ℤ) by positivity)]
  have hh := hit_upper (m:=m) (by omega) ha (mul_pos (by decide) (rad_pos m))
    (by decide) hw
  linarith only [hh,mul_le_mul_of_nonneg_right h₁ (rad_pos m).le]

/-! ### The even branch. A short elementary proof of k < 2p is included
to avoid importing the rest of the R26 line. -/

theorem factor_floor {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (2*(p:ℤ)+1)*P (p^e) ≤ 2*p*F (p^e) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have h₁ := P_le_F (show 0 < p^t from Nat.pow_pos hp.pos)
  have hp' : (0:ℤ)<p := by exact_mod_cast hp.pos
  rw [F_step hp,P_pp hp]
  rw [P_pp hp] at h₁
  push_cast
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp'.le,
    show 0 ≤ (p:ℤ)^t * p * t by positivity]

theorem k_cut {k m p : ℕ} (ho : Odd m) (ha : a (2^k*m) = (σ 1 (2^k*m):ℤ))
    (hp : p ∈ m.primeFactors) : k < 2*p := by
  obtain ⟨hpr,_,hm0⟩ := Nat.mem_primeFactors.mp hp
  have hm := Nat.pos_of_ne_zero hm0
  let e := m.factorization p
  let y := m / p^e
  have he : 0 < e := support_pos hp
  have hx : 0 < p^e := Nat.pow_pos hpr.pos
  have hm' : p^e*y = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hpy : (p^e).Coprime y := (Nat.coprime_ordCompl hpr hm0).pow_left _
  have hy : 0 < y := by
    by_contra! h
    have : y = 0 := Nat.eq_zero_of_le_zero h
    rw [this,mul_zero] at hm'
    omega
  have hi : (2*(p:ℤ)+1)*P m ≤ 2*p*F m := by
    rw [← hm',P_mul hpy,F_mul hpy]
    have h₂ := mul_le_mul (factor_floor hpr he) (P_le_F hy) (p5_pos hy).le
      (mul_nonneg (by positivity) (f5_pos hx).le)
    linarith only [h₂]
  have hc := (Nat.coprime_two_left.mpr ho).pow_left k
  have hpos : 0 < 2^k*m := by positivity
  have hh : F (2^k)*F m < 2 * P (2^k)*P m := by
    have hh := hit_eq hpos ha
    have hs := s5_pos hpos
    rw [P_mul hc,F_mul hc] at hh
    linarith only [hh,hs]
  have hp' : (0:ℤ)<p := by exact_mod_cast hpr.pos
  have hf := f5_pos (show 0 < 2^k by positivity)
  have h₁ : (2*(p:ℤ)+1)*F (2^k) < 2*p*2*P (2^k) := by
    apply lt_of_mul_lt_mul_right _ (p5_pos hm).le
    linarith only [mul_lt_mul_of_pos_left hh hp',mul_le_mul_of_nonneg_left hi hf.le]
  rw [F_two,P_pp Nat.prime_two,pow_succ] at h₁
  norm_num at h₁
  by_contra! he'
  have hk : 2*(p:ℤ) ≤ k := by exact_mod_cast he'
  linarith only [h₁,hp',mul_le_mul_of_nonneg_right hk (show 0 ≤ (2:ℤ)^k by positivity)]

theorem even_escape {k m : ℕ} (ho : Odd m) (hm : 1 < m)
    (ha : a (2^k*m) = (σ 1 (2^k*m):ℤ)) :
    ∃ p ∈ m.primeFactors, ¬p ∣ k+1 := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hm
  have hk := k_cut ho ha hp
  obtain ⟨hpr,dp,hm0⟩ := Nat.mem_primeFactors.mp hp
  let e := m.factorization p
  let y := m / p^e
  have he : 0 < e := support_pos hp
  have hm' : p^e*y = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hpy : p.Coprime y := Nat.coprime_ordCompl hpr hm0
  have hy : 1 < y := by
    by_contra! hy
    have h := Nat.le_one_iff_eq_zero_or_eq_one.mp hy
    rcases h with h|h
    · rw [h,mul_zero] at hm'; omega
    · rw [h,mul_one] at hm'
      exact exclude_one_odd_prime k hpr (ho.of_dvd_nat dp) he (by rw [hm']; exact ha)
  obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hy
  obtain ⟨hqr,dq,_⟩ := Nat.mem_primeFactors.mp hq
  have dqm : q ∣ m := dq.trans (by rw [← hm']; exact dvd_mul_left _ _)
  have hcop : p.Coprime q := hpy.of_dvd_right dq
  have hq₃ : 3 ≤ q := by
    have := Nat.odd_iff.mp (ho.of_dvd_nat dqm)
    have := hqr.two_le
    omega
  by_contra! h
  have hd := hcop.mul_dvd_of_dvd_of_dvd (h p hp)
    (h q (Nat.mem_primeFactors.mpr ⟨hqr,dqm,hm0⟩))
  have hi := Nat.le_of_dvd (show 0 < k+1 by omega) hd
  have := Nat.mul_le_mul_left p hq₃
  have := hpr.pos
  omega

/-! ### Unrestricted necessary condition; no fixed modulus or support size -/

theorem rad_length {n p : ℕ} (hp : p ∈ n.primeFactors)
    (h : ∀ q ∈ n.primeFactors, p ≠ q → q ∣ n.factorization p+1) :
    Radical n ≤ (p:ℤ)*(n.factorization p+1:ℤ) := by
  have hd : Radical n ∣ (p:ℤ)*(n.factorization p+1:ℤ) := by
    unfold Radical
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      change IsCoprime (i:ℤ) (j:ℤ)
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast,Int.natAbs_natCast]
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hi).1
        (Nat.mem_primeFactors.mp hj).1).mpr hij).gcd_eq_one
    · intro q hq
      by_cases he : p = q
      · subst q; exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (by exact_mod_cast h q hq he) _
  have ht := (Nat.mem_primeFactors.mp hp).1.pos
  exact Int.le_of_dvd (by positivity) hd

/-- Compared with no_closed_odd, the no-edge condition is completely gone.
Every possible counterexample must have a pair of genuinely distinct
support primes q,p (q odd) with q NOT dividing the block length at p. -/
theorem counterexample_escapes (n : ℕ) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hne : ¬∃ k : ℕ, n = 2 ^ k) :
    ∃ q ∈ n.primeFactors, Odd q ∧ ∃ p ∈ n.primeFactors, p ≠ q ∧ ¬q ∣ n.factorization p+1 := by
  by_cases hodd : Odd n
  · have hn' : 1 < n := by
      by_contra! h
      exact hne ⟨0,by simp;omega⟩
    have hnon := Nat.nonempty_primeFactors.mpr hn'
    let q := n.primeFactors.max' hnon
    have hq : q ∈ n.primeFactors := Finset.max'_mem _ hnon
    have hmax : ∀ p ∈ n.primeFactors, p ≤ q := fun p hp => Finset.le_max' _ p hp
    by_contra! h
    have hl (v : ℕ) (hv : v ∈ n.primeFactors) :
        ∀ p ∈ n.primeFactors, p ≠ v → v ∣ n.factorization p+1 :=
      h v hv (hodd.of_dvd_nat (Nat.mem_primeFactors.mp hv).2.1)
    obtain ⟨p,hp,hshort⟩ := odd_short hodd ha hq hmax (hl q hq)
    exact hshort.not_ge (rad_length hp (fun i hi he => hl i hi p hp he))
  · obtain ⟨k,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      exact hodd (by simpa [this] using ho)
    have hm : 1 < m := by
      by_contra! h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h
      · simp [h] at hn
      · exact hne ⟨k,by simp [h]⟩
    obtain ⟨p,hp,hd⟩ := even_escape ho hm ha
    obtain ⟨hpr,dp,_⟩ := Nat.mem_primeFactors.mp hp
    have op := ho.of_dvd_nat dp
    have hm₂ : ¬2 ∣ m := by have := Nat.odd_iff.mp ho; omega
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_of_dvd_right dp _,hn.ne'⟩,op,2,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_left
        (dvd_pow_self 2 hk.ne') _,hn.ne'⟩,by have := Nat.odd_iff.mp op;omega,?_⟩
    rw [Nat.factorization_mul_apply_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left k),
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm₂,add_zero]
    exact hd

/-- Infinite family excluded by counterexample_escapes; this is a consequence,
not the original conjecture. All support sizes and all 2-adic orders allowed. -/
theorem sync_power (n : ℕ) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ))
    (hs : ∀ q ∈ n.primeFactors, Odd q → ∀ p ∈ n.primeFactors,
      p ≠ q → q ∣ n.factorization p+1) : ∃ k : ℕ, n = 2^k := by
  by_contra h
  obtain ⟨q,hq,ho,p,hp,he,hd⟩ := counterexample_escapes n hn ha h
  exact hd (hs q hq ho p hp he)

/-- Independent of synchronization. The exact radical gap controls the
smallest weighted length for every odd solution other than 1. -/
theorem absolute_short {m : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ)) :
    ∃ p ∈ m.primeFactors, gap m*((p:ℤ)-1)*(m.factorization p+1:ℤ) <
      m.primeFactors.card * Radical m := by
  have hc := (odd_two hm ho ha)
  by_contra! h
  have hp : 0 < m.primeFactors.card * Radical m :=
    mul_pos (show (0:ℤ)<m.primeFactors.card by omega) (rad_pos m)
  have hh := hit_upper (m:=m) (by omega) ha hp (odd_gap hm ho ha).1 h
  linarith only [hh]

/-- The synchronized part of the support divides a small expression in the
gap, without assuming synchronization at any prime outside that part. -/
theorem partial_divisor {m : ℕ} (hm : 1 < m) (ho : Odd m) (ha : a m = (σ 1 m:ℤ))
    (u : Finset ℕ) (hu : u ⊆ m.primeFactors)
    (hs : ∀ q ∈ u, ∀ p ∈ m.primeFactors, p ≠ q → q ∣ m.factorization p+1) :
    (∏ q ∈ u, (q:ℤ)) ∣ gap m * (gap m - 2) ∨
    (∏ q ∈ u, (q:ℤ)) ∣ gap m * (gap m + 2) := by
  have hd : (∏ q ∈ u, (q:ℤ)) ∣ gap m * (Radical m - 2*(C m + 1)) := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      change IsCoprime (i:ℤ) (j:ℤ)
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast,Int.natAbs_natCast]
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp (hu hi)).1
        (Nat.mem_primeFactors.mp (hu hj)).1).mpr hij).gcd_eq_one
    · intro q hq
      have hqr : (q:ℤ) ∣ Radical m := Finset.dvd_prod_of_mem (fun i : ℕ => (i:ℤ)) (hu hq)
      by_cases h : ∀ p ∈ m.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1
      · obtain ⟨hpr,dv,_⟩ := Nat.mem_primeFactors.mp (hu hq)
        have hv := active_power hpr (ho.of_dvd_nat dv) hm ha dv h (d:=1)
          (by decide) (support_pos (hu hq)) (by simpa using hs q hq)
        rw [pow_one,add_comm] at hv
        exact dvd_mul_of_dvd_right (dvd_sub hqr (dvd_mul_of_dvd_right hv _)) _
      · push Not at h
        obtain ⟨p,hp,h₁⟩ := h
        have hv : (q:ℤ) ∣ Phi m := h₁.trans (Finset.dvd_prod_of_mem
          (fun i : ℕ => (i:ℤ)-1) hp)
        exact dvd_mul_of_dvd_left (dvd_sub hqr (dvd_mul_of_dvd_right hv 2)) _
  rcases phi_signed m with h|h
  · left
    rwa [show Radical m - 2*(C m+1) = gap m-2 by unfold gap;rw [h];ring] at hd
  · right
    have hr : (∏ q ∈ u, (q:ℤ)) ∣ Radical m :=
      Finset.prod_dvd_prod_of_subset _ _ _ hu
    have h₁ := dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr 2) (gap m)) hd
    rw [show gap m * (gap m + 2) = gap m * (2 * Radical m) -
          gap m * (Radical m - 2*(C m + 1)) by rw [h]; unfold gap; ring]
    exact h₁

end IndependentR04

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
#print axioms S_le_P
#print axioms P_le_F
#print axioms support_pos
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms p5_pos
#print axioms SupportSum19.mul
#print axioms SupportSum19.pp
#print axioms SF_zero17
#print axioms stripN19
#print axioms S_geom
#print axioms H_coeff
#print axioms binom20
#print axioms frobenius20
#print axioms append20
#print axioms repeatedly20
#print axioms lift20
#print axioms Quiet20.mul
#print axioms two_to_three20
#print axioms clock20
#print axioms IndependentR03.cop_not_dvd
#print axioms IndependentR03.S_zero_class
#print axioms IndependentR03.vd
#print axioms IndependentR03.v_mul
#print axioms IndependentR03.line_pp
#print axioms IndependentR03.local_PS
#print axioms IndependentR03.local_FS
#print axioms IndependentR03.local_FP
#print axioms IndependentR03.local_triangle
#print axioms IndependentR03.hit_triangle
#print axioms IndependentR03.cover
#print axioms IndependentR03.paid_eq
#print axioms IndependentR03.paid_bounds
#print axioms IndependentR03.disjoint
#print axioms IndependentR03.account
#print axioms IndependentR03.budget
#print axioms IndependentR03.has_supplier
#print axioms IndependentR03.rainbow
#print axioms IndependentR03.lift_power
#print axioms IndependentR03.S_excess
#print axioms IndependentR03.no_F_excess
#print axioms IndependentR03.p_is_supplier
#print axioms IndependentR03.active
#print axioms IndependentR03.largest
#print axioms IndependentR03.c_mul
#print axioms IndependentR03.c_pp
#print axioms IndependentR03.clock_left
#print axioms IndependentR03.local_line
#print axioms IndependentR03.split
#print axioms IndependentR03.hit_eq
#print axioms IndependentR03.projection
#print axioms IndependentR03.support
#print axioms IndependentR03.clock_unit
#print axioms IndependentR03.active_power
#print axioms IndependentR03.size_cut
#print axioms IndependentR03.no_closed_odd
#print axioms IndependentR03.seven_family
#print axioms pp_defect
#print axioms exclude_one_odd_prime
#print axioms L_pos
#print axioms E_prime_pow
#print axioms E_coprime_pos
#print axioms E_nonneg
#print axioms positive_of_totient
#print axioms odd_totient_strict
#print axioms IndependentR04.rad_mul
#print axioms IndependentR04.phi_mul
#print axioms IndependentR04.rad_pp
#print axioms IndependentR04.phi_pp
#print axioms IndependentR04.rad_pos
#print axioms IndependentR04.phi_pos
#print axioms IndependentR04.rad_odd
#print axioms IndependentR04.phi_signed
#print axioms IndependentR04.phi_identity
#print axioms IndependentR04.odd_gap
#print axioms IndependentR04.phi_F
#print axioms IndependentR04.wide_left
#print axioms IndependentR04.weighted
#print axioms IndependentR04.hit_upper
#print axioms IndependentR04.gap_mod
#print axioms IndependentR04.q_gap
#print axioms IndependentR04.odd_count
#print axioms IndependentR04.odd_two
#print axioms IndependentR04.at_max
#print axioms IndependentR04.short_weighted
#print axioms IndependentR04.odd_short
#print axioms IndependentR04.factor_floor
#print axioms IndependentR04.k_cut
#print axioms IndependentR04.even_escape
#print axioms IndependentR04.rad_length
#print axioms IndependentR04.counterexample_escapes
#print axioms IndependentR04.sync_power
#print axioms IndependentR04.absolute_short
#print axioms IndependentR04.partial_divisor

end OeisA245212
