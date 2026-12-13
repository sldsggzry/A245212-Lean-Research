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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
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


namespace IndependentR13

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


/-! ### The exceptional q | p−1 blocks: quadratic expansion with controlled denominators -/
theorem power_gt {k q : ℕ} (hq : 3 ≤ q) (hk : 4 ≤ k) :
    k < q^(k-2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left hq 2
    norm_num at h ⊢
    omega
  | succ k hk ih =>
    rw [show k+1-2=k-2+1 by omega,pow_succ]
    have h := Nat.mul_le_mul_left (q^(k-2)) hq
    omega

theorem bin_payment {q h k : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hh : 0 < h)
    (hk : 4 ≤ k) (hkh : k ≤ h) :
    h.factorization q ≤ (h.choose k).factorization q + (k-3) := by
  have hv : k.factorization q ≤ k-3 := by
    by_contra! he
    have hf := (hq.pow_dvd_iff_le_factorization (show k ≠ 0 by omega)).mpr
      (show k-2 ≤ k.factorization q by omega)
    exact (power_gt h3 hk).not_ge (Nat.le_of_dvd (by omega) hf)
  have hd : h ∣ h.choose k * k := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  have hp := Nat.choose_pos hkh
  have h₁ := Nat.factorization_le_iff_dvd hh.ne' (Nat.mul_ne_zero hp.ne'
    (show k ≠ 0 by omega))
  have h₂ := h₁.mpr hd q
  rw [Nat.factorization_mul hp.ne' (show k ≠ 0 by omega),Finsupp.add_apply] at h₂
  omega

theorem high_terms {q h k : ℕ} {w : ℤ} (hq : q.Prime) (h3 : 3 ≤ q) (hh : 0 < h)
    (hw : (q:ℤ) ∣ w) (hk : 4 ≤ k) (hkh : k ≤ h) :
    (q:ℤ)^(h.factorization q + 1) * w^2 ∣ w^k * (h.choose k:ℤ) := by
  have hpay := bin_payment hq h3 hh hk hkh
  have hco := (hq.pow_dvd_iff_le_factorization (Nat.choose_pos hkh).ne').mpr le_rfl
  have hd : (q:ℤ) ^ ((k-2)+(h.choose k).factorization q) ∣ w^(k-2) * (h.choose k:ℤ) := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hw _) (by exact_mod_cast hco)
  have h₁ : (q:ℤ)^(h.factorization q + 1) ∣ w^(k-2)*(h.choose k:ℤ) :=
    (pow_dvd_pow (q:ℤ) (by omega)).trans hd
  have hf := mul_dvd_mul h₁ (dvd_refl (w^2))
  rw [mul_right_comm (w^(k-2)),← pow_add,Nat.sub_add_cancel (by omega)] at hf
  exact hf

theorem choose₃ {h : ℕ} (hh : 3 ≤ h) :
    6*(h.choose 3:ℤ) = h*((h:ℤ)-1)*((h:ℤ)-2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [add_comm 3 m]
  have c₃ : (m+3)*((m+2).choose 2)=(m+3).choose 3*3 :=
    Nat.add_one_mul_choose_eq (m+2) 2
  have c₂ : (m+2)*(m+1)=(m+2).choose 2*2 := by
    simpa using Nat.add_one_mul_choose_eq (m+1) 1
  have c₃' := congrArg (fun x : ℕ => (x:ℤ)) c₃
  have c₂' := congrArg (fun x : ℕ => (x:ℤ)) c₂
  push_cast at *
  linarith only [c₃',congrArg (fun x => ((m:ℤ)+3)*x) c₂']

theorem choose₂ {h : ℕ} (hh : 0 < h) :
    2*(h.choose 2:ℤ) = h*((h:ℤ)-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have c₂ : (m+1)*m=(m+1).choose 2*2 := by simpa using Nat.add_one_mul_choose_eq m 1
  have c₂' := congrArg (fun x : ℕ => (x:ℤ)) c₂
  push_cast at *
  linarith only [c₂']

theorem move_tail {q h : ℕ} {w : ℤ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hh : 3 ≤ h) (hw : (q:ℤ) ∣ w) :
    (q:ℤ)^(h.factorization q + 1) * w^2 ∣
      (w+1)^h - (1+w*h+w^2*(h.choose 2:ℤ)+w^3*(h.choose 3:ℤ)) := by
  let f := fun k : ℕ => w^k*(h.choose k:ℤ)
  have he : (w+1)^h = ∑ i ∈ Finset.range (h+1), f i := by
    simpa only [one_pow,mul_one] using add_pow w (1:ℤ) h
  have hc : ∑ i ∈ Finset.range 4, f i = 1+w*h+w^2*(h.choose 2:ℤ)+w^3*(h.choose 3:ℤ) := by
    simp [Finset.sum_range_succ,f]
  rw [he,← hc,← Finset.sum_range_add_sum_Ico f (show 4 ≤ h+1 by omega),add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  exact high_terms hq h3 (by omega) hw h₁ (by omega)

theorem congr_1S {p q : ℕ} (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    S (p^e) ≡ ((e+1:ℕ):ℤ) [ZMOD (q:ℤ)] := by
  have hg : (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr hw).symm
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp]
    simpa using ih.add (hg.pow (e+1))

theorem charged_expansion {p q e : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q ∣ e+1) :
    2*F (p^e) ≡ ((e+1:ℕ):ℤ)*(((e+1:ℕ):ℤ)+1) - 2*((e+1).choose 3:ℤ)*((p:ℤ)-1)
      [ZMOD (q:ℤ)^((e+1).factorization q + 1)] := by
  let h := e+1
  let w := (p:ℤ)-1
  let M := (q:ℤ)^(h.factorization q + 1)
  have hh : 3 ≤ h := h3.trans (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have hn : 0 < h := Nat.succ_pos _
  have ht : M * w^2 ∣ (w+1)^h - (1+w*h+w^2*(h.choose 2:ℤ)+w^3*(h.choose 3:ℤ)) :=
    move_tail hq h3 hh hw
  have hx : w+1=(p:ℤ) := by unfold w;ring
  have hg : w*S (p^e)=(p:ℤ)^h-1 := S_geom hp _
  have hf : w*F (p^e)+S (p^e)=(h:ℤ)*(p:ℤ)^h := by
    rw [line_pp hp,P_pp hp]
    unfold h
    rw [pow_succ];push_cast;ring
  have h₀ : (q:ℤ) ∣ (h:ℤ) := by exact_mod_cast hd
  have hs : (q:ℤ) ∣ S (p^e) :=
    (congr_1S hp hw e).dvd_iff.mpr h₀
  have hqpow : (q:ℤ)^(h.factorization q) ∣ (h:ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hM : M ∣ (h:ℤ)*(S (p^e) - h) := by
    unfold M
    rw [pow_succ]
    exact mul_dvd_mul hqpow (dvd_sub hs h₀)
  have hnon : w^2 ≠ 0 := pow_ne_zero _ (by unfold w;have := hp.one_lt;omega)
  rw [hx] at ht
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  apply (Int.mul_dvd_mul_iff_right hnon).mp
  obtain ⟨c,hc⟩ := ht
  obtain ⟨u,hu⟩ := hM
  change M * w^2 ∣ (2*F (p^e) - ((h:ℤ)*(h+1)-2*(h.choose 3:ℤ)*w))*w^2
  refine ⟨2*(u-c),?_⟩
  have hb := choose₂ hn
  linear_combination 2*w*hf - (2*(h:ℤ)*w+2)*hg - 2*hc + 2*w^2*hu - w^2*hb

theorem reduced5 {p q e : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q ∣ e+1) :
    2*F (p^e) ≡ ((e+1:ℕ):ℤ) [ZMOD (q:ℤ)^((e+1).factorization q + 1)] := by
  let h := e+1
  have hh : 3 ≤ h := (show 3 ≤ q by omega).trans (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have hh0 : 0 < h := by omega
  have h₀ : (q:ℤ) ∣ (h:ℤ) := by exact_mod_cast hd
  have hqpow : (q:ℤ)^(h.factorization q) ∣ (h:ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization hh0.ne').mpr le_rfl
  have h3 : ¬q ∣ 3 := fun he => by have := Nat.le_of_dvd (by decide : 0 < 3) he;omega
  have hcop : IsCoprime ((q:ℤ)^(h.factorization q)) 3 := by
    exact (cop_not_dvd hq (by exact_mod_cast h3)).pow_left
  have hcx : (q:ℤ)^(h.factorization q) ∣ 2*(h.choose 3:ℤ) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← mul_assoc,show (3:ℤ)*2=6 by decide,choose₃ hh]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqpow _) _
  refine (charged_expansion hq (by omega) hp hw hd).trans ?_
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  change (q:ℤ)^(h.factorization q + 1) ∣
    (h:ℤ)*(h+1)-2*(h.choose 3:ℤ)*((p:ℤ)-1) - h
  rw [sub_right_comm,mul_add,mul_one,add_sub_cancel_right,pow_succ]
  exact dvd_sub (mul_dvd_mul hqpow h₀) (mul_dvd_mul hcx hw)

theorem reduced3 {p e : ℕ} {t : ℤ} (hp : p.Prime) (hw : (p:ℤ)-1=3*t) (hd : 3 ∣ e+1) :
    2*F (p^e) ≡ ((e+1:ℕ):ℤ)*(1+t) [ZMOD (3:ℤ)^((e+1).factorization 3 + 1)] := by
  let h := e+1
  have ht : Nat.Prime 3 := by decide
  have hh : 3 ≤ h := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hh0 : 0 < h := by omega
  have hqpow : (3:ℤ)^(h.factorization 3) ∣ (h:ℤ) := by
    exact_mod_cast (ht.pow_dvd_iff_le_factorization hh0.ne').mpr le_rfl
  refine (charged_expansion ht le_rfl hp ⟨t,hw⟩ hd).trans ?_
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  change (3:ℤ)^(h.factorization 3 + 1) ∣
    (h:ℤ)*(h+1)-2*(h.choose 3:ℤ)*((p:ℤ)-1) - h*(1+t)
  have hr : (h:ℤ)*(h+1)-2*(h.choose 3:ℤ)*((p:ℤ)-1)-h*(1+t) =
    (h:ℤ)*(h+(3*h-h*h-3)*t) := by
    rw [hw]
    linear_combination -t*(choose₃ hh)
  rw [hr,pow_succ]
  have h₃ : (3:ℤ) ∣ h := by exact_mod_cast hd
  exact mul_dvd_mul hqpow (dvd_add h₃ (dvd_mul_of_dvd_left
    (dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left h₃ _)) (dvd_refl _)) _))

theorem same_order {p q e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) :
    v q (P (p^e)) = (e+1).factorization q := by
  have h : ¬(q:ℤ) ∣ (p:ℤ) := by
    intro he
    have h₁ : (q:ℤ) ∣ 1 := by simpa using dvd_sub he hw
    exact hq.not_dvd_one (by exact_mod_cast h₁)
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  rw [P_pp hp,v_mul q (by positivity) (by positivity),v]
  have hv : ¬q ∣ ((p:ℤ)^e).natAbs := by
    rw [← Int.natCast_dvd]
    exact fun hd => h (by exact_mod_cast (hq.dvd_of_dvd_pow (show q ∣ p^e by exact_mod_cast hd)))
  rw [Nat.factorization_eq_zero_of_not_dvd hv,zero_add]
  rw [← Nat.cast_add_one,v,Int.natAbs_natCast]

theorem no_S_one {p q : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    rem q S (p^e) = 0 := by
  by_cases hs : (q:ℤ) ∣ S (p^e)
  · have hfv := (paid_bounds hq ho hp e).1
    rw [paid,if_pos hs] at hfv
    have hx := Nat.pow_pos hp.pos (n:=e)
    let a := v q (P (p^e))
    have hf : (q:ℤ)^a ∣ F (p^e) := (vd hq (f5_pos hx) _).mpr hfv
    have ht : (q:ℤ)^a ∣ P (p^e) := (vd hq (p5_pos hx) _).mpr le_rfl
    rw [rem,paid,if_pos hs]
    by_contra! h₀
    have h1 : a+1 ≤ v q (S (p^e)) := by unfold a;omega
    have h2 := (vd hq (s5_pos hx) _).mpr h1
    have h3 : (q:ℤ)^(a+1) ∣ P (p^e) := by
      rw [pow_succ] at h2 ⊢
      have he := line_pp hp e
      rw [show P (p^e) = S (p^e)+(F (p^e)-P (p^e))*((p:ℤ)-1) by linarith only [he]]
      exact dvd_add h2 (mul_dvd_mul (dvd_sub hf ht) hw)
    have he := (vd hq (p5_pos hx) _).mp h3
    exact Nat.not_succ_le_self a he
  · have hv : v q (S (p^e)) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])
    simp [rem,hv]

theorem normalized_F {q p e : ℕ} {t : ℤ} (hq : q.Prime) (ho : Odd q)
    (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q ∣ e+1)
    (he : 2*F (p^e) ≡ ((e+1:ℕ):ℤ)*t [ZMOD (q:ℤ)^((e+1).factorization q + 1)]) :
    0 < rem q F (p^e) ↔ (q:ℤ) ∣ t := by
  let h := e+1
  let a := h.factorization q
  have hn : 0 < h := Nat.succ_pos _
  have hs : (q:ℤ) ∣ S (p^e) :=
    (congr_1S hp hw e).dvd_iff.mpr (by exact_mod_cast hd)
  have hc : IsCoprime ((q:ℤ)^(a+1)) 2 := by
    apply IsCoprime.pow_left
    apply cop_not_dvd hq
    have : ¬q ∣ 2 := by
      intro hy
      have h2 := (Nat.dvd_prime Nat.prime_two).mp hy |>.resolve_left hq.ne_one
      have := hq.even_iff.mpr h2
      exact (Nat.not_even_iff_odd.mpr ho) this
    exact_mod_cast this
  have hz : (q:ℤ) ^ a ∣ (h:ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  rw [rem,paid,if_pos hs,same_order hq hp hw,Nat.sub_pos_iff_lt]
  change a+1 ≤ v q (F (p^e)) ↔ _
  rw [← vd hq (f5_pos (Nat.pow_pos hp.pos)) _]
  constructor
  · intro hv
    have hr := he.dvd_iff.mp (dvd_mul_of_dvd_right hv 2)
    obtain ⟨y,hy⟩ := hz
    change (q:ℤ)^(a+1) ∣ (h:ℤ)*t at hr
    rw [hy,pow_succ,mul_assoc] at hr
    have hpos : (0:ℤ) < q := by exact_mod_cast hq.pos
    have hf := (Int.mul_dvd_mul_iff_left (pow_ne_zero a hpos.ne')).mp hr
    by_cases hq' : (q:ℤ) ∣ y
    · have hbad : (q:ℤ)^(a+1) ∣ (h:ℤ) := by rw [hy,pow_succ];exact mul_dvd_mul (dvd_refl _) hq'
      have : a+1 ≤ a := (hq.pow_dvd_iff_le_factorization hn.ne').mp (by exact_mod_cast hbad)
      omega
    · exact (cop_not_dvd hq hq').dvd_of_dvd_mul_left hf
  · intro ht
    exact hc.dvd_of_dvd_mul_left (he.dvd_iff.mpr (by rw [pow_succ];exact mul_dvd_mul hz ht))

theorem stable_F {q p : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hp : p.Prime) (e : ℕ)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q ∣ e+1) :
    rem q F (p^e) = 0 := by
  have ho : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  have he := reduced5 hq h5 hp hw hd
  rw [← mul_one ((e+1:ℕ):ℤ)] at he
  have ht := normalized_F hq ho hp hw hd he
  have hx : ¬(q:ℤ) ∣ 1 := by exact_mod_cast hq.not_dvd_one
  omega

theorem exceptional_F {p e : ℕ} (hp : p.Prime)
    (hw : (3:ℤ) ∣ (p:ℤ)-1) (hd : 3 ∣ e+1) :
    0 < rem 3 F (p^e) ↔ p%9=7 := by
  obtain ⟨t,ht⟩ := hw
  have h := normalized_F Nat.prime_three (by decide) hp (show (3:ℤ) ∣ (p:ℤ)-1 from ⟨t,ht⟩)
    hd (reduced3 hp ht hd)
  omega

theorem active5 {q n : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hd : q ∣ n)
    (hlen : ∀ p ∈ n.primeFactors, p ≠ q → q ∣ n.factorization p+1) :
    ∀ p ∈ n.primeFactors, ¬(q:ℤ) ∣ (p:ℤ)-1 →
        ¬(p:ℤ)^(n.factorization p+1) ≡ 1 [ZMOD (q:ℤ)] := by
  have ho : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  have hft : total q F n = 0 := by
    unfold total SupportSum19
    apply Finset.sum_eq_zero
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    by_cases hw : (q:ℤ) ∣ (p:ℤ)-1
    · have he : p ≠ q := by
        intro h
        subst p
        have h₁ : (q:ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (q:ℤ)) hw
        exact hq.not_dvd_one (by exact_mod_cast h₁)
      exact stable_F hq h5 hpr _ hw (hlen p hp he)
    apply no_F_excess hq ho hpr _ hw
    rw [P_pp hpr]
    by_cases h : p = q
    · subst p
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (support_pos hp).ne') _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast hlen p hp h) _
  have ht := p_is_supplier hq hn hd
  have hb := budget hq ho hn ha
  unfold Triangle at hb
  have hst : total q S n = 0 := by omega
  intro p hp hw hpow
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hv := Int.modEq_iff_dvd.mp hpow.symm
  rw [← S_geom hpr] at hv
  have hs := (cop_not_dvd hq hw).dvd_of_dvd_mul_left hv
  have hpos : 0 < total q S n := by
    apply has_supplier.mpr
    refine ⟨p,hp,?_⟩
    rw [rem,paid,if_pos hs]
    exact Nat.sub_pos_of_lt (S_excess hq hpr _ hw hs)
  omega

/-! ### Exact characterization of the two non-P columns at 3 -/
theorem congr_1F {p : ℕ} (hp : p.Prime)
    (hw : (3:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    2*F (p^e) ≡ ((e:ℤ)+1)*(e+2) [ZMOD 3] := by
  have hg : (p:ℤ) ≡ 1 [ZMOD 3] := (Int.modEq_iff_dvd.mpr hw).symm
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    rw [F_step hp,P_pp hp,mul_add]
    have hh := ih.add (((hg.pow (e+1)).mul_right (((e+1:ℕ):ℤ)+1)).mul_left 2)
    convert hh using 1
    push_cast
    ring

theorem uncharged_F {p e : ℕ} (hp : p.Prime) (hs : ¬(3:ℤ) ∣ S (p^e)) :
    0 < rem 3 F (p^e) ↔ (3:ℤ) ∣ 2*F (p^e) := by
  simp only [rem,paid,Nat.cast_ofNat,if_neg hs,Nat.sub_zero]
  change 1 ≤ v 3 (F (p^e)) ↔ _
  rw [← vd Nat.prime_three (f5_pos (Nat.pow_pos hp.pos)) _]
  norm_num
  omega

theorem minus_block {p e : ℕ} (hp : p.Prime)
    (hw : p%3=2) (he : Even e) :
    ¬(3:ℤ) ∣ S (p^e) ∧ (0 < rem 3 F (p^e) ↔ e%3=1) := by
  have h₀ : (p:ℤ) ≡ -1 [ZMOD 3] := by unfold Int.ModEq;omega
  have hv : (p:ℤ)^(e+1) ≡ -1 [ZMOD 3] := by
    simpa [pow_succ,he.neg_one_pow] using h₀.pow (e+1)
  have hj := (h₀.sub (Int.ModEq.refl (1:ℤ))).mul_right (S (p^e))
  rw [S_geom hp] at hj
  have hk := (hj.symm.trans (hv.sub (Int.ModEq.refl 1)))
  have hh := (h₀.sub (Int.ModEq.refl (1:ℤ))).mul_right (F (p^e))
  have hf : ((p:ℤ)-1)*F (p^e)+S (p^e)=(p:ℤ)^(e+1)*(e+1:ℤ) := by
    rw [line_pp hp,P_pp hp,pow_succ]
    ring
  have hu := hv.mul_right ((e:ℤ)+1)
  rw [← hf] at hu
  have ht := (hh.add (Int.ModEq.refl (S (p^e)))).symm.trans hu
  unfold Int.ModEq at hk ht
  have hs : ¬(3:ℤ)∣ S (p^e) := by omega
  rw [uncharged_F hp hs]
  omega

theorem one_block {p e : ℕ} (hp : p.Prime) (hw : p%3=1) :
    0 < rem 3 F (p^e) ↔ e%3=1 ∨ (e%3=2 ∧ p%9=7) := by
  have hu : (3:ℤ) ∣ (p:ℤ)-1 := by omega
  by_cases hd : 3 ∣ e+1
  · rw [exceptional_F hp hu hd];omega
  have hs : ¬(3:ℤ) ∣ S (p^e) := by
    intro h
    have hx := (congr_1S (q:=3) hp hu e).dvd_iff.mp h
    omega
  rw [uncharged_F hp hs,(congr_1F hp hu e).dvd_iff]
  have hf : ¬(3:ℤ) ∣ (e:ℤ)+1 := by omega
  have hc := cop_not_dvd (l:=3) Nat.prime_three hf
  constructor
  · intro h
    have hh := hc.dvd_of_dvd_mul_left h
    omega
  · intro h
    exact dvd_mul_of_dvd_right (by omega) _

def suppliesS (p e : ℕ) : Prop := p%3=2 ∧ Odd e

def suppliesF (p e : ℕ) : Prop :=
  (p%3=1 ∧ (e%3=1 ∨ (e%3=2 ∧ p%9=7))) ∨
  (p%3=2 ∧ Even e ∧ e%3=1)

theorem classify3 {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (0 < rem 3 S (p^e) ↔ suppliesS p e) ∧ (0 < rem 3 F (p^e) ↔ suppliesF p e) := by
  unfold suppliesS suppliesF
  have hq := Nat.prime_three
  have ho : Odd 3 := by decide
  have h0 (h : ¬(3:ℤ)∣ S (p^e)) : rem 3 S (p^e)=0 := by
    have hh : v 3 (S (p^e))=0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [← Int.natCast_dvd];exact_mod_cast h)
    simp [rem,hh]
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h
  · have hd : (3:ℤ) ∣ p := by omega
    have hs := h0 (by
      intro he
      have hh := (S_zero_class hp hd e).dvd_iff.mp he
      omega)
    have hf := no_F_excess hq ho hp e (by omega)
      (by rw [P_pp hp];exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne' |> dvd_trans
        (show ((3:ℕ):ℤ) ∣ (p:ℤ) by omega)) _)
    omega
  · have hs := no_S_one hq ho hp (by omega) e
    have hf := one_block (e:=e) hp h
    omega
  · rcases Nat.even_or_odd e with h'|h'
    · obtain ⟨hs,hf⟩ := minus_block hp h h'
      have := h0 hs
      have ho' := Nat.not_odd_iff_even.mpr h'
      simp [h,h',ho',this,hf]
    · have hu : ¬((3:ℕ):ℤ) ∣ (p:ℤ)-1 := by omega
      have hv : (p:ℤ) ≡ -1 [ZMOD ((3:ℕ):ℤ)] := by unfold Int.ModEq;omega
      have hv' : (p:ℤ)^(e+1) ≡ 1 [ZMOD ((3:ℕ):ℤ)] := by
        simpa [pow_succ,h'.neg_one_pow] using hv.pow (e+1)
      have hg := Int.modEq_iff_dvd.mp hv'.symm
      rw [← S_geom hp] at hg
      have hs := (cop_not_dvd hq hu).dvd_of_dvd_mul_left hg
      have hs' : 0 < rem 3 S (p^e) := by
        rw [rem,paid,if_pos hs]
        exact Nat.sub_pos_of_lt (S_excess hq hp _ hu hs)
      have hf := (disjoint hq ho hp e).1
      have he' := Nat.not_even_iff_odd.mpr h'
      have hh : rem 3 F (p^e)=0 := hf.resolve_right hs'.ne'
      simp [h,h',he',hs',hh]

theorem transfer3 {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (hd : 3 ∣ n) :
    (∃ p ∈ n.primeFactors, suppliesS p (n.factorization p)) ↔
    (∃ p ∈ n.primeFactors, suppliesF p (n.factorization p)) := by
  have hp := p_is_supplier Nat.prime_three hn hd
  have hb := budget Nat.prime_three (by decide) hn ha
  unfold Triangle at hb
  have hx : 0 < total 3 S n ↔ 0 < total 3 F n := by omega
  rw [has_supplier,has_supplier] at hx
  have ht (p : ℕ) (h : p ∈ n.primeFactors) :=
    classify3 (Nat.mem_primeFactors.mp h).1 (support_pos h)
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,hq'⟩ := hx.mp ⟨p,hp,(ht p hp).1.mpr h⟩
    exact ⟨q,hq,(ht q hq).2.mp hq'⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,hq'⟩ := hx.mpr ⟨p,hp,(ht p hp).2.mpr h⟩
    exact ⟨q,hq,(ht q hq).1.mp hq'⟩

/-- No odd exponent at a prime congruent to 2 mod 3. This covers every square. -/
theorem restricted3 {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (hd : 3 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)) :
    ∀ p ∈ n.primeFactors, p ≠ 3 →
      (n.factorization p)%3 ≠ 1 ∧ (p%9=7 → (n.factorization p)%3=0) := by
  have hs : ¬∃ p ∈ n.primeFactors, suppliesS p (n.factorization p) := by
    rintro ⟨p,hp,h,h'⟩
    exact (Nat.not_even_iff_odd.mpr h') (hu p hp h)
  have hf := (transfer3 hn ha hd).not.mp hs
  intro p hp h3
  have hno : ¬suppliesF p (n.factorization p) := fun h => hf ⟨p,hp,h⟩
  have hm : ¬3 ∣ p := fun h => h3 (((Nat.dvd_prime (Nat.mem_primeFactors.mp hp).1).mp h
     |>.resolve_left (by decide)).symm)
  unfold suppliesF at hno
  by_cases h : p%3=2
  · have hh := hu p hp h
    simp only [hh,true_and] at hno
    omega
  · omega

/-! ### A mixed multiplicative moment -/
theorem congr_doubleF {q p : ℕ} (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    2*F (p^e) ≡ ((e:ℤ)+1)*(e+2) [ZMOD 2*q] := by
  have h : (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr hw).symm
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    rw [F_step hp,P_pp hp,mul_add]
    have hx : 2*((p:ℤ)^(e+1)*(((e+1:ℕ):ℤ)+1)) ≡
        2*(((e+1:ℕ):ℤ)+1) [ZMOD 2*q] := by
      have h' := (h.pow (e+1)).mul_right (((e+1:ℕ):ℤ)+1)
      rw [one_pow,one_mul,Int.modEq_iff_dvd] at h'
      rw [Int.modEq_iff_dvd,← mul_sub]
      exact mul_dvd_mul (dvd_refl _) h'
    convert ih.add hx using 1
    push_cast;ring


/-- Reindexing by one gives the complementary edge h+1. -/
theorem shift_edge {q p e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) {t : ℤ}
    (he : 2*F (p^(e+1)) ≡ ((e+2:ℕ):ℤ)*t [ZMOD (q:ℤ)^((e+2).factorization q+1)]) :
    2*F (p^e) ≡ ((e+2:ℕ):ℤ)*(t-2) [ZMOD (q:ℤ)^((e+2).factorization q+1)] := by
  have hw1 : (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr hw).symm
  have h1 : (q:ℤ) ∣ (p:ℤ)^(e+1)-1 := Int.modEq_iff_dvd.mp
    (by simpa using (hw1.pow (e+1)).symm : (1:ℤ) ≡ (p:ℤ)^(e+1) [ZMOD (q:ℤ)])
  have h2 : (q:ℤ)^((e+2).factorization q) ∣ ((e+2:ℕ):ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization (show e+2≠0 by omega)).mpr le_rfl
  have hd := dvd_mul_of_dvd_right (mul_dvd_mul h2 h1) (2:ℤ)
  rw [← pow_succ] at hd
  rw [Int.modEq_iff_dvd,F_step hp,P_pp hp] at he
  rw [Int.modEq_iff_dvd]
  have hi := dvd_add he hd
  rw [show ((e+2:ℕ):ℤ)*(t-2)-2*F (p^e) =
      ((e+2:ℕ):ℤ)*t-2*(F (p^e)+(p:ℤ)^(e+1)*(((e+1:ℕ):ℤ)+1)) +
      2*(((e+2:ℕ):ℤ)*((p:ℤ)^(e+1)-1)) by push_cast;ring]
  exact hi

theorem edge5 {q p e : ℕ} (hq : q.Prime) (h5 : 5≤q) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q ∣ e+2) :
    2*F (p^e) ≡ -((e+2:ℕ):ℤ) [ZMOD (q:ℤ)^((e+2).factorization q+1)] := by
  have h := reduced5 hq h5 hp (e:=e+1) hw hd
  rw [← mul_one ((e+1+1:ℕ):ℤ)] at h
  simpa using shift_edge hq hp hw h

theorem edge3 {p e : ℕ} (hp : p.Prime) {t : ℤ} (hw : (p:ℤ)-1=3*t) (hd : 3 ∣ e+2) :
    2*F (p^e) ≡ ((e+2:ℕ):ℤ)*(t-1) [ZMOD (3:ℤ)^((e+2).factorization 3+1)] := by
  have h := shift_edge Nat.prime_three hp ⟨t,hw⟩ (reduced3 hp (e:=e+1) hw hd)
  rwa [show 1+t-2=t-1 by ring] at h

theorem order_mod {q d : ℕ} {x : ℤ} (hq : q.Prime) (hq2 : 2<q) (hx : 0<x)
    (hd : 0<d) (he : 2*x ≡ (d:ℤ) [ZMOD (q:ℤ)^(d.factorization q+1)] ∨
       2*x ≡ -(d:ℤ) [ZMOD (q:ℤ)^(d.factorization q+1)]) :
    v q x = d.factorization q := by
  let b := d.factorization q
  have h : (q:ℤ)^b ∣ (d:ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl
  have h' : ¬ (q:ℤ)^(b+1) ∣ (d:ℤ) := by
    intro h''
    have : b+1 ≤ b := (hq.pow_dvd_iff_le_factorization hd.ne').mp (by exact_mod_cast h'')
    omega
  have h₂ : ¬ (q:ℤ) ∣ 2 := by
    have h0 : ¬ q ∣ 2 := fun h0 => by have := Nat.le_of_dvd (by decide) h0; omega
    exact_mod_cast h0
  have hc : IsCoprime ((q:ℤ)^b) 2 := (cop_not_dvd hq h₂).pow_left
  apply le_antisymm
  · by_contra! ht
    have hu := dvd_mul_of_dvd_right ((vd hq hx (b+1)).mpr ht) (2:ℤ)
    rcases he with he|he
    · exact h' (he.dvd_iff.mp hu)
    · exact h' (dvd_neg.mp (he.dvd_iff.mp hu))
  · apply (vd hq hx b).mp
    apply hc.dvd_of_dvd_mul_left
    have hb : (q:ℤ)^b ∣ (q:ℤ)^(b+1) := pow_dvd_pow _ (by omega)
    rcases he with he|he
    · exact (he.of_dvd hb).dvd_iff.mpr h
    · exact (he.of_dvd hb).dvd_iff.mpr (dvd_neg.mpr h)

theorem two_edge_exact {q p : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    v q (F (p^e)) = (e+1).factorization q + (e+2).factorization q := by
  have hx := f5_pos (Nat.pow_pos hp.pos (n:=e))
  by_cases h1 : q ∣ e+1
  · have h2 : ¬ q ∣ e+2 := by
      intro h
      have hs := Nat.dvd_sub h h1
      apply hq.not_dvd_one
      simpa using hs
    rw [Nat.factorization_eq_zero_of_not_dvd h2,add_zero]
    exact order_mod hq (by omega) hx (by omega) (Or.inl (reduced5 hq h5 hp hw h1))
  rw [Nat.factorization_eq_zero_of_not_dvd h1,zero_add]
  by_cases h2 : q ∣ e+2
  · exact order_mod hq (by omega) hx (by omega) (Or.inr (edge5 hq h5 hp hw h2))
  rw [Nat.factorization_eq_zero_of_not_dvd h2]
  by_contra! ht
  have h := (vd hq hx 1).mpr (by omega)
  rw [pow_one] at h
  have h' := (congr_doubleF hp hw e).dvd_iff.mp (mul_dvd_mul (dvd_refl _) h)
  have h'' : q ∣ (e+1)*(e+2) := by
    have hq' := dvd_trans (dvd_mul_left (q:ℤ) 2) h'
    exact_mod_cast hq'
  exact h2 ((hq.dvd_mul.mp h'').resolve_left h1)

def cost (q p e : ℕ) : ℕ :=
  if (q:ℤ) ∣ (p:ℤ)-1 then (e+1).factorization q + (e+2).factorization q else 0


theorem mod_lower {q d : ℕ} {x t : ℤ} (hq : q.Prime) (hq2 : 2<q) (hx : 0<x)
    (hd : 0<d) (he : 2*x ≡ (d:ℤ)*t [ZMOD (q:ℤ)^(d.factorization q+1)]) :
    d.factorization q ≤ v q x := by
  let b := d.factorization q
  have h : (q:ℤ)^b ∣ (d:ℤ) := by
    exact_mod_cast (hq.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl
  have h₂ : ¬ (q:ℤ) ∣ 2 := by
    have h0 : ¬ q ∣ 2 := fun h0 => by have := Nat.le_of_dvd (by decide) h0; omega
    exact_mod_cast h0
  have hc : IsCoprime ((q:ℤ)^b) 2 := (cop_not_dvd hq h₂).pow_left
  apply (vd hq hx b).mp
  apply hc.dvd_of_dvd_mul_left
  have hb : (q:ℤ)^b ∣ (q:ℤ)^(b+1) := pow_dvd_pow _ (by omega)
  exact (he.of_dvd hb).dvd_iff.mpr (dvd_mul_of_dvd_left h _)

theorem two_edge {q p : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    (e+1).factorization q + (e+2).factorization q ≤ v q (F (p^e)) := by
  by_cases h5 : 5 ≤ q
  · exact (two_edge_exact hq h5 hp hw e).ge
  have h4 : q≠4 := by intro h;subst q;exact (by decide : ¬ Nat.Prime 4) hq
  have hq3 : q=3 := by omega
  subst q
  obtain ⟨t,ht⟩ := hw
  have hx := f5_pos (Nat.pow_pos hp.pos (n:=e))
  by_cases h1 : 3 ∣ e+1
  · have h2 : ¬ 3 ∣ e+2 := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd h2,add_zero]
    exact mod_lower hq h3 hx (by omega) (reduced3 hp ht h1)
  rw [Nat.factorization_eq_zero_of_not_dvd h1,zero_add]
  by_cases h2 : 3 ∣ e+2
  · exact mod_lower hq h3 hx (by omega) (edge3 hp ht h2)
  rw [Nat.factorization_eq_zero_of_not_dvd h2]
  exact Nat.zero_le _

theorem price {q n : ℕ} (hq : q.Prime) (h5 : 3 ≤ q) (hn : 0 < n) :
    SupportSum19 (cost q) n ≤ v q (F n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [SupportSum19]
  | prime_pow p e hp he =>
    rw [SupportSum19.pp _ hp he,cost]
    split
    · exact two_edge hq h5 hp (by assumption) e
    · omega
  | coprime x y hx hy hc ix iy =>
    have h0 : 0<x := by omega
    have h1 : 0<y := by omega
    rw [SupportSum19.mul _ h0 h1 hc,F_mul hc,v_mul q (f5_pos h0) (f5_pos h1)]
    exact Nat.add_le_add (ix h0) (iy h1)

def sites (q n : ℕ) : Finset ℕ := n.primeFactors.filter fun p => (q:ℤ) ∣ (p:ℤ)-1
def wild (q n : ℕ) : Finset ℕ := (sites q n).filter fun p =>
    ¬q ∣ n.factorization p+1 ∧ ¬q ∣ n.factorization p+2
def busy (q n : ℕ) : Finset ℕ := (sites q n).filter fun p =>
    q ∣ n.factorization p+1 ∨ q ∣ n.factorization p+2

theorem price_count {q n : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hn : 0 < n) :
    (busy q n).card ≤ v q (F n) := by
  apply le_trans _ (price hq h3 hn)
  unfold SupportSum19
  have hs : busy q n ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  apply le_trans _ (Finset.sum_le_sum_of_subset hs (f:=fun p=>cost q p (n.factorization p)))
  calc
    _ = ∑ _p ∈ busy q n, (1:ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      have hw := (Finset.mem_filter.mp hm).2
      rw [cost,if_pos hw]
      rcases he with h|h
      · have := hq.factorization_pos_of_dvd (show n.factorization p+1≠0 by omega) h
        omega
      · have := hq.factorization_pos_of_dvd (show n.factorization p+2≠0 by omega) h
        omega

def leaks (q n y : ℕ) : Finset ℕ := sites q y \ n.primeFactors

theorem sites_cover {q n y s : ℕ} (hn : n≠0) (hy : 0<y) (hi : s*σ 1 n = y*n) :
    sites q (σ 1 n) ⊆ leaks q n y ∪ wild q n ∪ busy q n := by
  intro p hp
  obtain ⟨h₁,hw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h₁
  have h2 := dvd_mul_of_dvd_right hd s
  rw [hi] at h2
  rw [Finset.mem_union,Finset.mem_union]
  by_cases h : p∣n
  · have hm : p∈sites q n :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,h,hn⟩,hw⟩
    by_cases he : q ∣ n.factorization p+1 ∨ q ∣ n.factorization p+2
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm,he⟩)
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm,not_or.mp he⟩))
  · have h' := (hpr.dvd_mul.mp h2).resolve_right h
    exact Or.inl (Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,h',hy.ne'⟩,hw⟩,
       fun hp' => h (Nat.mem_primeFactors.mp hp').2.1⟩))

theorem sum_relation {q n y s : ℕ} (hn : 0<n) (hy : 0<y) (hs : 0<s)
    (hi : s*σ 1 n = y*n) :
    v q (S n) + s.factorization q = y.factorization q + n.factorization q := by
  have hσ : 0 < σ 1 n := by exact_mod_cast s5_pos hn
  have hh := congrArg (fun a : ℕ => a.factorization q) hi
  simp only [Nat.factorization_mul hs.ne' hσ.ne', Nat.factorization_mul hy.ne' hn.ne',
    Finsupp.add_apply] at hh
  rw [v,Int.natAbs_natCast]
  omega

theorem balance {q n y s : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hn : 0<n) (hy : 0<y) (hs : 0<s)
    (ha : a n = (σ 1 n:ℤ)) (hi : s*σ 1 n = y*n)
    (hne : y.factorization q ≠ n.divisors.card.factorization q + s.factorization q) :
    v q (F n) ≤ v q (S n) := by
  have ho := hq.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := hit_triangle hq ho hn ha
  have hv := sum_relation (q:=q) hn hy hs hi
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have hp : v q (P n)=n.factorization q+n.divisors.card.factorization q := by
    rw [P,v_mul q (by positivity) (by positivity),v,v,Int.natAbs_natCast,Int.natAbs_natCast]
  omega

theorem support_two_edge {q n y s : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hn : 0<n) (hy : 0<y) (hs : 0<s)
    (ha : a n = (σ 1 n:ℤ)) (hi : s*σ 1 n = y*n)
    (hne : y.factorization q ≠ n.divisors.card.factorization q + s.factorization q) :
    (sites q (σ 1 n)).card + s.factorization q ≤
      (leaks q n y).card + (wild q n).card + y.factorization q + n.factorization q := by
  have h0 := Finset.card_le_card (sites_cover (q:=q) hn.ne' hy hi)
  have h1 := Finset.card_union_le (leaks q n y ∪ wild q n) (busy q n)
  have h2 := Finset.card_union_le (leaks q n y) (wild q n)
  have h3' := price_count hq h3 hn
  have h4 := balance hq h3 hn hy hs ha hi hne
  have h5 := sum_relation (q:=q) hn hy hs hi
  omega

theorem pay_or_tie {q n y s : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hn : 0<n) (hy : 0<y) (hs : 0<s)
    (ha : a n = (σ 1 n:ℤ)) (hi : s*σ 1 n = y*n) :
    n.divisors.card.factorization q ≤ y.factorization q ∨
    (sites q (σ 1 n)).card + s.factorization q ≤
      (leaks q n y).card + (wild q n).card + y.factorization q + n.factorization q := by
  by_cases ht : y.factorization q = n.divisors.card.factorization q + s.factorization q
  · left;omega
  · exact Or.inr (support_two_edge hq h3 hn hy hs ha hi ht)

/-- Projective coordinates after stripping arbitrary common valuation.
The coefficients can be scaled by a unit without computing its inverse. -/
def Pair (q n : ℕ) (f s : ℤ) : Prop :=
  ∃ d u c : ℤ, d ≠ 0 ∧ ¬(q:ℤ)∣u ∧ d∣P n ∧
    (q∣n → (q:ℤ)*d∣P n) ∧
    (q:ℤ)*d∣c*F n-d*u*f ∧ (q:ℤ)*d∣c*S n-d*u*s

theorem Pair.mul_aux {q d e u v c w A B f g : ℤ}
    (ha : q*d∣c*A-d*u*f) (hb : q*e∣w*B-e*v*g) :
    q*(d*e)∣c*w*(A*B)-(d*e)*(u*v)*(f*g) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x*v*g+y*u*f+q*x*y,?_⟩
  linear_combination w*B*hx + (d*u*f+q*d*x)*hy

theorem Pair.mul {q a b : ℕ} {f s F' S' : ℤ} (hq : q.Prime) (hc : a.Coprime b)
    (ha : Pair q a f s) (hb : Pair q b F' S') : Pair q (a*b) (f*F') (s*S') := by
  obtain ⟨d,u,c,hd,hu,hP,hP',hf,hs⟩ := ha
  obtain ⟨e,v,w,he,hv,hQ,hQ',hF,hS⟩ := hb
  refine ⟨d*e,u*v,c*w,mul_ne_zero hd he,?_,?_,?_,?_,?_⟩
  · exact fun h => hv ((cop_not_dvd hq hu).dvd_of_dvd_mul_left h)
  · rw [P_mul hc];exact mul_dvd_mul hP hQ
  · intro h
    rw [P_mul hc]
    rcases hq.dvd_mul.mp h with h|h
    · rw [← mul_assoc];exact mul_dvd_mul (hP' h) hQ
    · rw [mul_left_comm];exact mul_dvd_mul hP (hQ' h)
  · rw [F_mul hc];exact Pair.mul_aux hf hF
  · rw [S_mul hc];exact Pair.mul_aux hs hS

theorem Pair.project {q a x : ℕ} {f s : ℤ} (hq : q.Prime) (hc : a.Coprime x)
    (hn : 0<a*x) (h : Pair q a f s) (hdiv : q∣a)
    (hit : OeisA245212.a (a*x) = (σ 1 (a*x) : ℤ)) :
    (q:ℤ) ∣ f*F x+s*S x := by
  obtain ⟨d,u,c,hd,hu,hP,hP',hf,hs⟩ := h
  have hh : F a * F x + S a * S x = 2*(P a*P x) := by
    have hx := D_eq hn
    rw [show D (a*x)=0 by exact sub_eq_zero.mpr hit,F_mul hc,S_mul hc,P_mul hc] at hx
    linarith only [hx]
  have ht := dvd_mul_of_dvd_left (hP' hdiv) (2*c*P x)
  have hg := dvd_add (dvd_mul_of_dvd_left hf (F x)) (dvd_mul_of_dvd_left hs (S x))
  have hv : (q:ℤ)*d ∣ u*(f*F x+s*S x)*d := by
    rw [show u*(f*F x+s*S x)*d = P a*(2*c*P x) -
      ((c*F a-d*u*f)*F x + (c*S a-d*u*s)*S x) by linear_combination c*hh]
    exact dvd_sub ht hg
  exact (cop_not_dvd hq hu).dvd_of_dvd_mul_left ((Int.mul_dvd_mul_iff_right hd).mp hv)

theorem Pair.hit {q n : ℕ} {f s : ℤ} (hq : q.Prime) (hn : 0<n)
    (h : Pair q n f s) (hd : q∣n) (ha : a n = (σ 1 n : ℤ)) :
    (q:ℤ) ∣ f+s := by
  have h1 := Pair.project hq (Nat.coprime_one_right n) (by simpa using hn) h hd (by simpa using ha)
  simpa [F,P,S] using h1

theorem one_unit {q : ℕ} (hq : q.Prime) : ¬ (q:ℤ) ∣ 1 := by exact_mod_cast hq.not_dvd_one

theorem owner {q n : ℕ} (_hq : q.Prime) (hd : q∣n) : (q:ℤ)∣P n := by
  unfold P; exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

theorem raw_pair {q n : ℕ} {f s c : ℤ} (hq : q.Prime)
    (hf : c*F n ≡ f [ZMOD q]) (hs : c*S n ≡ s [ZMOD q]) : Pair q n f s := by
  refine ⟨1,1,c,one_ne_zero,one_unit hq,one_dvd _,?_,?_,?_⟩
  · intro h;simpa using owner hq h
  · simpa using Int.modEq_iff_dvd.mp hf.symm
  · simpa using Int.modEq_iff_dvd.mp hs.symm

theorem clear_pair {q n : ℕ} (hq : q.Prime)
    (hf : F n ≡ 1 [ZMOD q]) (hs : S n ≡ 1 [ZMOD q]) : Pair q n 1 1 :=
  raw_pair (c:=1) hq (by simpa using hf) (by simpa using hs)

theorem self_pair {q : ℕ} (hq : q.Prime) (e : ℕ) : Pair q (q^e) 1 1 := by
  have hf : F (q^e) ≡ 1 [ZMOD (q:ℤ)] := by
    induction e with
    | zero => norm_num [F,P]
    | succ e ih =>
      rw [F_step hq]
      have h : P (q^(e+1)) ≡ 0 [ZMOD (q:ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (owner hq (dvd_pow_self _ (by omega)))
      simpa using ih.add h
  exact clear_pair hq hf (S_zero_class hq (dvd_refl _) e)

theorem strip_unit {q : ℕ} {x : ℤ} (hq : q.Prime) (hx : 0 < x) :
    ∃ u : ℤ, x = (q:ℤ)^(v q x)*u ∧ ¬(q:ℤ)∣u := by
  obtain ⟨u,hu⟩ := (vd hq hx (v q x)).mpr le_rfl
  refine ⟨u,hu,?_⟩
  intro h
  have hf : (q:ℤ)^(v q x+1) ∣ x := by
    rw [pow_succ];exact (mul_dvd_mul (dvd_refl _) h).trans (dvd_of_eq hu.symm)
  exact Nat.not_succ_le_self _ ((vd hq hx _).mp hf)

theorem zero_pair {q p : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hp : p.Prime) (e : ℕ)
    (hw : ¬ (q:ℤ) ∣ (p:ℤ)-1) (hs : (q:ℤ) ∣ S (p^e)) : Pair q (p^e) 1 0 := by
  have ho := hq.eq_two_or_odd'.resolve_left (by omega)
  have hn := Nat.pow_pos hp.pos (n:=e)
  have ht := local_triangle hq ho hp e
  unfold Triangle at ht
  have he := S_excess hq hp e hw hs
  have heq : v q (F (p^e)) = v q (P (p^e)) := by omega
  obtain ⟨u,hu,hne⟩ := strip_unit hq (f5_pos hn)
  have hq0 : (0:ℤ)<q := by exact_mod_cast hq.pos
  refine ⟨(q:ℤ)^(v q (F (p^e))),u,1,by positivity,hne,
    (vd hq (p5_pos hn) _).mpr heq.le,?_,?_,?_⟩
  · intro h
    have hd : (q:ℤ) ∣ (p:ℤ) := by exact_mod_cast hq.dvd_of_dvd_pow h
    exact (one_unit hq ((S_zero_class hp hd e).dvd_iff.mp hs)).elim
  · rw [one_mul,mul_one,← hu,sub_self];exact dvd_zero _
  · rw [one_mul,mul_zero,sub_zero,mul_comm,← pow_succ]
    exact (vd hq (s5_pos hn) _).mpr (by omega)

theorem simple_pair {q p : ℕ} (_hq : q.Prime) (hp : p.Prime) (e : ℕ)
    (hd : q ∣ e+1) (hs : ¬ (q:ℤ) ∣ S (p^e)) : Pair q (p^e) 1 (1-(p:ℤ)) := by
  have ht : (q:ℤ) ∣ P (p^e) := by
    rw [P_pp hp];exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hf : ¬ (q:ℤ)∣F (p^e) := by
    intro h
    apply hs
    rw [show S (p^e)=p*P (p^e)-((p:ℤ)-1)*F (p^e) by linarith only [line_pp hp e]]
    exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right h _)
  refine ⟨1,F (p^e),1,one_ne_zero,hf,one_dvd _,?_,?_,?_⟩
  · intro _;simpa using ht
  · simp
  · rw [one_mul,one_mul,mul_one,
      show S (p^e)-F (p^e)*(1-p)=p*P (p^e) by linarith only [line_pp hp e]]
    exact dvd_mul_of_dvd_right ht _

theorem charged_pair {q p e : ℕ} {t : ℤ} (hq : q.Prime) (h3 : 3≤q) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : q∣e+1)
    (hf : 2*F (p^e) ≡ ((e+1:ℕ):ℤ)*t [ZMOD (q:ℤ)^((e+1).factorization q+1)]) :
    Pair q (p^e) t 2 := by
  let a := (e+1).factorization q
  let h := ((e+1:ℕ):ℤ)
  have hh : 0<h := by unfold h;positivity
  have ha : v q h=a := by unfold v h a;rw [Int.natAbs_natCast]
  obtain ⟨u,hu,hne⟩ := strip_unit hq hh
  rw [ha] at hu
  have hp0 := Nat.pow_pos hp.pos (n:=e)
  have hq0 : (0:ℤ)<q := by exact_mod_cast hq.pos
  have ho := hq.eq_two_or_odd'.resolve_left (by omega)
  have hS : (q:ℤ) ∣ S (p^e) :=
    (congr_1S hp hw e).dvd_iff.mpr (by exact_mod_cast hd)
  have hP := same_order (e:=e) hq hp hw
  have hP' : (q:ℤ)^a ∣ P (p^e) := (vd hq (p5_pos hp0) _).mpr hP.ge
  have hF : (q:ℤ)^a ∣ F (p^e) := by
    have ht := (paid_bounds hq ho hp e).1
    rw [paid,if_pos hS,hP] at ht
    exact (vd hq (f5_pos hp0) _).mpr ht
  have hs : (q:ℤ) * (q:ℤ)^a ∣ S (p^e) - h := by
    have hpe : (q:ℤ) ∣ (p:ℤ)^e - 1 := by
      have hw' : (1:ℤ) ≡ (p:ℤ) [ZMOD q] := Int.modEq_iff_dvd.mpr hw
      simpa using Int.modEq_iff_dvd.mp (hw'.pow e)
    have h₁ := mul_dvd_mul hw (dvd_sub hP' hF)
    have h₂ := mul_dvd_mul hpe (show (q:ℤ)^a ∣ h from ⟨u,hu⟩)
    rw [show S (p^e)-h=((p:ℤ)-1)*(P (p^e)-F (p^e)) + ((p:ℤ)^e-1)*h by
          have hpp : P (p^e)=(p:ℤ)^e*h := by rw [P_pp hp];unfold h;push_cast;rfl
          linear_combination line_pp hp e + hpp]
    exact dvd_add h₁ h₂
  refine ⟨(q:ℤ)^a,u,2,by positivity,hne,hP',?_,?_,?_⟩
  · intro hq'
    have he := hq.dvd_of_dvd_pow hq'
    have hd' : (q:ℤ) ∣ (p:ℤ) := by exact_mod_cast he
    exact (one_unit hq (by simpa using dvd_sub hd' hw)).elim
  · rw [← hu,mul_comm (q:ℤ),← pow_succ]
    exact Int.modEq_iff_dvd.mp hf.symm
  · rw [← hu,mul_comm h,← mul_sub]
    exact dvd_mul_of_dvd_right hs _

theorem one_pair {q p e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hw : (q:ℤ) ∣ (p:ℤ)-1) (hd : ¬ q∣e+1) :
    Pair q (p^e) (e+2:ℤ) 2 := by
  have hh : ¬(q:ℤ)∣(e+1:ℤ) := by exact_mod_cast hd
  refine ⟨1,(e+1:ℤ),2,one_ne_zero,hh,one_dvd _,?_,?_,?_⟩
  · intro h;simpa using owner hq h
  · rw [one_mul,mul_one]
    exact (dvd_mul_left (q:ℤ) 2).trans (Int.modEq_iff_dvd.mp (congr_doubleF hp hw e).symm)
  · rw [one_mul,mul_one,mul_comm ((e:ℤ)+1),← mul_sub]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (congr_1S hp hw e).symm) _

theorem Pair.cast {q n : ℕ} {f f' s s' : ℤ}
    (h : Pair q n f s) (h₁ : f ≡ f' [ZMOD q]) (h₂ : s ≡ s' [ZMOD q]) :
    Pair q n f' s' := by
  obtain ⟨d,u,c,hd,hu,hP,hP',hf,hs⟩ := h
  refine ⟨d,u,c,hd,hu,hP,hP',?_,?_⟩
  · have h' := dvd_mul_of_dvd_left (mul_dvd_mul (Int.modEq_iff_dvd.mp h₁) (dvd_refl d)) u
    rw [show c*F n-d*u*f'=(c*F n-d*u*f)-(f'-f)*d*u by ring]
    exact dvd_sub hf h'
  · have h' := dvd_mul_of_dvd_left (mul_dvd_mul (Int.modEq_iff_dvd.mp h₂) (dvd_refl d)) u
    rw [show c*S n-d*u*s'=(c*S n-d*u*s)-(s'-s)*d*u by ring]
    exact dvd_sub hs h'

theorem minus_pair {q p : ℕ} (hq : q.Prime) (h3 : 3≤q) (hp : p.Prime) (e : ℕ)
    (hw : (q:ℤ) ∣ (p:ℤ)+1) (he : Even e) : Pair q (p^e) (e+2:ℤ) 2 := by
  have h₀ : (p:ℤ) ≡ -1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr
    (by rw [sub_neg_eq_add];exact hw : (q:ℤ) ∣ (p:ℤ)-(-1))).symm
  have hv : (p:ℤ)^(e+1) ≡ -1 [ZMOD (q:ℤ)] := by
    simpa [pow_succ,he.neg_one_pow] using h₀.pow (e+1)
  have hj := (h₀.sub (Int.ModEq.refl (1:ℤ))).mul_right (S (p^e))
  rw [S_geom hp] at hj
  have hk := hj.symm.trans (hv.sub (Int.ModEq.refl 1))
  have hh := (h₀.sub (Int.ModEq.refl (1:ℤ))).mul_right (F (p^e))
  have hf : ((p:ℤ)-1)*F (p^e)+S (p^e)=(p:ℤ)^(e+1)*(e+1:ℤ) := by
    rw [line_pp hp,P_pp hp,pow_succ];ring
  have hu := hv.mul_right ((e:ℤ)+1)
  rw [← hf] at hu
  have ht := (hh.add (Int.ModEq.refl (S (p^e)))).symm.trans hu
  have hq2 : ¬ (q:ℤ) ∣ 2 := by
    have h0 : ¬q∣2 := fun h0 => by have := Nat.le_of_dvd (by decide) h0;omega
    exact_mod_cast h0
  have hS : (q:ℤ)∣S (p^e)-1 := by
    apply (cop_not_dvd hq hq2).dvd_of_dvd_mul_left
    rw [show 2*(S (p^e)-1) = -1-1-(-1-1)*S (p^e) by ring]
    exact Int.modEq_iff_dvd.mp hk
  apply raw_pair (c:=2) hq
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,show 2*F (p^e)-(e+2:ℤ) =
      (-1)*((e:ℤ)+1)-((-1-1)*F (p^e)+S (p^e)) + (S (p^e)-1) by ring]
    exact dvd_add (Int.modEq_iff_dvd.mp ht) hS
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,show 2*S (p^e)-2 = 2*(S (p^e)-1) by ring]
    exact dvd_mul_of_dvd_right hS _

theorem poly_pair {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (e : ℕ) :
    Pair q (p^e) (((e+1:ℤ)*(p-1:ℤ)-1)*p^(e+1)+1)
      (((p:ℤ)-1)*((p:ℤ)^(e+1)-1)) := by
  apply raw_pair (c:=((p:ℤ)-1)^2) hq
  · have hf : ((p:ℤ)-1)*F (p^e)+S (p^e)=(p:ℤ)^(e+1)*(e+1:ℤ) := by
      rw [line_pp hp,P_pp hp,pow_succ];ring
    apply (show ∀ a b : ℤ, a=b → a ≡ b [ZMOD (q:ℤ)] from fun _ _ h => h ▸ Int.ModEq.refl _)
    linear_combination ((p:ℤ)-1)*hf - S_geom hp e
  · apply (show ∀ a b : ℤ, a=b → a ≡ b [ZMOD (q:ℤ)] from fun _ _ h => h ▸ Int.ModEq.refl _)
    rw [← S_geom hp e];ring

def tile (q p e : ℕ) : ℤ × ℤ :=
  if p=q then (1,1)
  else if (q:ℤ) ∣ (p:ℤ)-1 then
    if q=3 ∧ 3 ∣ e+1 then (1+((p:ℤ)-1)/3,2) else ((e:ℤ)+2,2)
  else if (q:ℤ) ∣ (p:ℤ)+1 ∧ Even e then ((e:ℤ)+2,2)
  else if (q:ℤ) ∣ S (p^e) then (1,0)
  else if q ∣ e+1 then (1,1-(p:ℤ))
  else (((e+1:ℤ)*(p-1:ℤ)-1)*p^(e+1)+1,((p:ℤ)-1)*((p:ℤ)^(e+1)-1))

theorem tile_pair {q p : ℕ} (hq : q.Prime) (h3 : 3≤q) (hp : p.Prime) (e : ℕ) :
    Pair q (p^e) (tile q p e).1 (tile q p e).2 := by
  unfold tile
  split
  · subst p; exact self_pair hq e
  split
  case isTrue hw =>
    split
    case isTrue h =>
      obtain ⟨rfl,hd⟩ := h
      exact charged_pair hq h3 hp hw hd (reduced3 hp (t:=((p:ℤ)-1)/3) (by omega) hd)
    case isFalse h =>
      by_cases hd : q ∣ e+1
      · have h4 : q≠4 := by intro h;subst q;exact (by decide : ¬ Nat.Prime 4) hq
        have hq3 : q≠3 := by intro hq3;subst q; exact h ⟨rfl,hd⟩
        have h5 : 5≤q := by omega
        have hf := reduced5 hq h5 hp hw hd
        rw [← mul_one ((e+1:ℕ):ℤ)] at hf
        have hh : (1:ℤ) ≡ (e:ℤ)+2 [ZMOD q] := by
          rw [Int.modEq_iff_dvd,show (e:ℤ)+2-1=e+1 by ring]
          exact_mod_cast hd
        exact (charged_pair hq h3 hp hw hd hf).cast hh (Int.ModEq.refl _)
      · exact one_pair hq hp hw hd
  case isFalse hw =>
    split
    case isTrue h => exact minus_pair hq h3 hp e h.1 h.2
    case isFalse h =>
      split
      case isTrue hs => exact zero_pair hq h3 hp e hw hs
      case isFalse hs =>
        split
        case isTrue hd => exact simple_pair hq hp e hd hs
        case isFalse hd => exact poly_pair hq hp e

def mult (g : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, g p (n.factorization p)

theorem mult_mul (g : ℕ → ℕ → ℤ) {x y : ℕ} (hc : x.Coprime y) :
    mult g (x*y) = mult g x * mult g y := by
  unfold mult
  rw [hc.primeFactors_mul,Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have ht := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
    have hv : y.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul_apply_of_coprime hc,hv,add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have ht := Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
    have hv : x.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul_apply_of_coprime hc,hv,zero_add]

def X (q : ℕ) := mult (fun p e => (tile q p e).1)
def Y (q : ℕ) := mult (fun p e => (tile q p e).2)

theorem compose {q n : ℕ} (hq : q.Prime) (h3 : 3≤q) (hn : 0<n) :
    Pair q n (X q n) (Y q n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have h : Pair q 1 1 1 := clear_pair hq (by norm_num [F,P]) (by norm_num [S])
    simpa [X,Y,mult] using h
  | prime_pow p e hp he =>
    simpa only [X,Y,mult,Nat.primeFactors_prime_pow he.ne' hp,Finset.prod_singleton,
      hp.factorization_pow,Finsupp.single_eq_same] using tile_pair hq h3 hp e
  | coprime x y hx hy hc ix iy =>
    rw [X,Y,mult_mul _ hc,mult_mul _ hc]
    exact Pair.mul hq hc (ix (by omega)) (iy (by omega))

theorem projection {q b x : ℕ} (hq : q.Prime) (h3 : 3≤q) (hb : 0<b) (hx : 0<x)
    (hc : b.Coprime x) (hd : q∣b) (ha : a (b*x) = (σ 1 (b*x):ℤ)) :
    (q:ℤ) ∣ X q b * F x + Y q b * S x :=
  Pair.project hq hc (Nat.mul_pos hb hx) (compose hq h3 hb) hd ha

theorem normalized_prime {q n : ℕ} (hq : q.Prime) (h3 : 3≤q) (hn : 0<n)
    (hd : q∣n) (ha : a n = (σ 1 n:ℤ)) : (q:ℤ) ∣ X q n + Y q n :=
  Pair.hit hq hn (compose hq h3 hn) hd ha

def flip3 (p e : ℕ) : ℕ := if p≠3 ∧ e%3=2 ∧ p%9≠4 then 1 else 0

theorem tile3 {p e : ℕ} (hp : p.Prime)
    (ho : p%3=2 → Even e)
    (he : p≠3 → e%3≠1 ∧ (p%9=7 → e%3=0)) :
    ¬ (3:ℤ) ∣ (tile 3 p e).2 ∧
    (tile 3 p e).1 ≡ (-1:ℤ)^flip3 p e * (tile 3 p e).2 [ZMOD 3] := by
  by_cases h : p=3
  · simp [tile,flip3,h]
  have hnd : ¬3∣p := fun hd => h (((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm)
  obtain ⟨he1,he7⟩ := he h
  by_cases hw : (3:ℤ) ∣ (p:ℤ)-1
  · simp only [tile,if_neg h,Nat.cast_ofNat,if_pos hw,true_and]
    by_cases hd : 3 ∣ e+1
    · have h2 : e%3=2 := by omega
      rw [if_pos hd,flip3]
      split <;> norm_num [Int.ModEq] <;> omega
    · have h2 : e%3≠2 := by omega
      norm_num [hd,flip3,h2,Int.ModEq];omega
  · have hp2 : p%3=2 := by omega
    have h' : (3:ℤ) ∣ (p:ℤ)+1 ∧ Even e := ⟨by omega,ho hp2⟩
    simp only [tile,if_neg h,Nat.cast_ofNat,if_neg hw,if_pos h',flip3]
    split <;> norm_num [Int.ModEq] <;> omega

theorem parity_mult {t : Finset ℕ} {x y : ℕ → ℤ} {c : ℕ → ℕ}
    (h : ∀ p ∈ t, ¬ (3:ℤ)∣y p ∧ x p ≡ (-1:ℤ)^c p * y p [ZMOD 3]) :
    ¬(3:ℤ) ∣ (∏ p ∈ t, y p) ∧
    (∏ p ∈ t, x p) ≡ (-1:ℤ)^(∑ p ∈ t, c p) * (∏ p ∈ t, y p) [ZMOD 3] := by
  induction t using Finset.induction_on with
  | empty => norm_num
  | @insert p t hp ih =>
    specialize ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    obtain ⟨h₁,h₂⟩ := h p (Finset.mem_insert_self p _)
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Finset.sum_insert hp,pow_add]
    refine ⟨fun hh => ih.1 ((cop_not_dvd Nat.prime_three h₁).dvd_of_dvd_mul_left hh),?_⟩
    rw [mul_mul_mul_comm]
    exact h₂.mul ih.2

theorem parity3 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n:ℤ)) (hd : 3∣n)
    (ho : ∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)) :
    Odd (SupportSum19 flip3 n) := by
  have h := restricted3 hn ha hd ho
  have h₁ : ¬(3:ℤ)∣Y 3 n ∧ X 3 n ≡ (-1:ℤ)^(SupportSum19 flip3 n) * Y 3 n [ZMOD 3] :=
    parity_mult fun p hp => tile3 (Nat.mem_primeFactors.mp hp).1 (ho p hp) (h p hp)
  have h₂ := normalized_prime Nat.prime_three le_rfl hn hd ha
  by_contra! he
  have he' : Even (SupportSum19 flip3 n) := Nat.not_odd_iff_even.mp he
  have hx := h₁.2
  rw [he'.neg_one_pow,one_mul,Int.modEq_iff_dvd] at hx
  exact h₁.1 (by omega)

theorem parity3_witness {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n:ℤ)) (hd : 3∣n)
    (ho : ∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)) :
    ∃ p ∈ n.primeFactors, p≠3 ∧ (n.factorization p)%3=2 ∧ p%9≠4 := by
  obtain ⟨k,hk⟩ := parity3 hn ha hd ho
  have h : SupportSum19 flip3 n ≠ 0 := by omega
  unfold SupportSum19 at h
  obtain ⟨p,hp,hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p,hp,?_⟩
  by_contra he
  exact hp' (by rw [flip3,if_neg he])

def token (q p e : ℕ) : ℤ :=
  if p=q ∨ ¬ q∣e+1 then 1 else
  if (q:ℤ) ∣ (p:ℤ)-1 then 2 else
  if (q:ℤ) ∣ S (p^e) then 0 else 1-p

theorem one_token {q p e : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hp : p.Prime)
    (he : p=q ∨ q∣e+1 ∨ Quiet20 q (p^e)) : Pair q (p^e) 1 (token q p e) := by
  rw [token]
  by_cases heq : p=q
  · subst p; rw [if_pos (Or.inl rfl)];exact self_pair hq _
  by_cases hd : q ∣ e+1
  · rw [if_neg (not_or.mpr ⟨heq,not_not.mpr hd⟩)]
    split
    case isTrue hw =>
      have hf := reduced5 hq h5 hp hw hd
      rw [← mul_one ((e+1:ℕ):ℤ)] at hf
      exact charged_pair hq (by omega) hp hw hd hf
    case isFalse hw =>
      split
      case isTrue hs => exact zero_pair hq (by omega) hp e hw hs
      case isFalse hs => exact simple_pair hq hp e hd hs
  · rw [if_pos (Or.inr hd)]
    have h := (he.resolve_left heq).resolve_left hd
    exact clear_pair hq h.f h.s

theorem token_prod {q n : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hn : 0<n)
    (he : ∀ p ∈ n.primeFactors, p=q ∨ q∣n.factorization p+1 ∨ Quiet20 q (p^n.factorization p)) :
    Pair q n 1 (mult (token q) n) := by
  have hh : ∀ t : Finset ℕ, t ⊆ n.primeFactors →
      Pair q (∏ p ∈ t, p^n.factorization p) 1 (∏ p ∈ t, token q p (n.factorization p)) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact clear_pair hq (by norm_num [F,P]) (by norm_num [S])
    | @insert p t hp ih =>
      have hm := Finset.insert_subset_iff.mp ht
      have hp' := (Nat.mem_primeFactors.mp hm.1).1
      have hc : (p^n.factorization p).Coprime (∏ j ∈ t, j^n.factorization j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        have hj' := (Nat.mem_primeFactors.mp (hm.2 hj)).1
        have hne : p≠j := fun h => hp (h.symm ▸ hj)
        exact (((Nat.coprime_primes hp' hj').mpr hne).pow_left _).pow_right _
      rw [Finset.prod_insert hp,Finset.prod_insert hp]
      simpa only [one_mul] using Pair.mul hq hc (one_token hq h5 hp' (he p hm.1)) (ih hm.2)
  have h := hh n.primeFactors (Finset.Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at h
  exact h

theorem mixed_project {q b x : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hb : 0<b)
    (hx : 0<x) (hc : b.Coprime x) (hd : q∣b) (ha : a (b*x) = (σ 1 (b*x) : ℤ))
    (he : ∀ p ∈ b.primeFactors, p=q ∨ q∣b.factorization p+1 ∨ Quiet20 q (p^b.factorization p)) :
    (q:ℤ) ∣ F x + mult (token q) b * S x := by
  simpa only [one_mul] using Pair.project hq hc (Nat.mul_pos hb hx) (token_prod hq h5 hb he) hd ha

theorem mixed_full {q n : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hn : 0<n)
    (hd : q∣n) (ha : a n = (σ 1 n : ℤ))
    (he : ∀ p ∈ n.primeFactors, p=q ∨ q∣n.factorization p+1 ∨ Quiet20 q (p^n.factorization p)) :
    (q:ℤ) ∣ 1 + mult (token q) n ∧
      ∀ p ∈ n.primeFactors, token q p (n.factorization p) ≠ 0 := by
  have ht := Pair.hit hq hn (token_prod hq h5 hn he) hd ha
  refine ⟨ht,?_⟩
  intro p hp h
  unfold mult at ht
  rw [Finset.prod_eq_zero hp h,add_zero] at ht
  exact (one_unit hq) ht

theorem unit_or_two {q : ℕ} {g : ℕ → ℤ} {t : Finset ℕ}
    (h : ∀ p ∈ t, g p ≡ 1 [ZMOD q] ∨ g p ≡ 2 [ZMOD q]) :
    ∃ k : ℕ, (∏ p ∈ t, g p) ≡ (2:ℤ)^k [ZMOD q] := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p t hp ih =>
    obtain ⟨k,hk⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    rw [Finset.prod_insert hp]
    rcases h p (Finset.mem_insert_self p _) with h'|h'
    · exact ⟨k,by simpa using h'.mul hk⟩
    · exact ⟨k+1,by rw [pow_succ,mul_comm ((2:ℤ)^k)];exact h'.mul hk⟩

theorem odd_order_obstruction {q n d : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hn : 0<n)
    (hd : q∣n) (ha : a n = (σ 1 n : ℤ))
    (ho : Odd d) (hu : (2:ℤ)^d ≡ 1 [ZMOD q])
    (he : ∀ p ∈ n.primeFactors, p=q ∨ q∣n.factorization p+1 ∨ Quiet20 q (p^n.factorization p)) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ q∣n.factorization p+1 ∧
      ¬ (q:ℤ)∣(p:ℤ)-1 ∧ ¬ (q:ℤ)∣(p:ℤ)+1 := by
  obtain ⟨h₁,h₂⟩ := mixed_full hq h5 hn hd ha he
  by_contra hbad
  have hh : ∀ p ∈ n.primeFactors,
      token q p (n.factorization p) ≡ 1 [ZMOD q] ∨
      token q p (n.factorization p) ≡ 2 [ZMOD q] := by
    intro p hp
    have ht := h₂ p hp
    unfold token at ht ⊢
    split
    case isTrue h => exact Or.inl (Int.ModEq.refl _)
    case isFalse h =>
      rw [if_neg h] at ht
      obtain ⟨h₃,h₄⟩ := not_or.mp h
      split
      case isTrue hw => exact Or.inr (Int.ModEq.refl _)
      case isFalse hw =>
        rw [if_neg hw] at ht
        split
        case isTrue hs => exact (ht (if_pos hs)).elim
        case isFalse hs =>
          have h' : (q:ℤ)∣(p:ℤ)+1 := by
            by_contra h'
            exact hbad ⟨p,hp,h₃,not_not.mp h₄,hw,h'⟩
          right
          rw [Int.modEq_iff_dvd,show 2-(1-(p:ℤ))=(p:ℤ)+1 by ring]
          exact h'
  obtain ⟨k,hk⟩ := unit_or_two hh
  have hp : (-1:ℤ) ≡ mult (token q) n [ZMOD q] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    exact h₁
  have ht := (hp.trans hk).pow d
  rw [ho.neg_one_pow,← pow_mul,mul_comm k,pow_mul] at ht
  have hx := ht.trans (hu.pow k)
  rw [one_pow,Int.modEq_iff_dvd] at hx
  have hq' : q∣2 := by norm_num at hx;exact_mod_cast hx
  have := Nat.le_of_dvd (by decide) hq'
  omega

end IndependentR13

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
#print axioms IndependentR13.cop_not_dvd
#print axioms IndependentR13.S_zero_class
#print axioms IndependentR13.vd
#print axioms IndependentR13.v_mul
#print axioms IndependentR13.line_pp
#print axioms IndependentR13.local_PS
#print axioms IndependentR13.local_FS
#print axioms IndependentR13.local_FP
#print axioms IndependentR13.local_triangle
#print axioms IndependentR13.hit_triangle
#print axioms IndependentR13.cover
#print axioms IndependentR13.paid_eq
#print axioms IndependentR13.paid_bounds
#print axioms IndependentR13.disjoint
#print axioms IndependentR13.account
#print axioms IndependentR13.budget
#print axioms IndependentR13.has_supplier
#print axioms IndependentR13.rainbow
#print axioms IndependentR13.lift_power
#print axioms IndependentR13.S_excess
#print axioms IndependentR13.no_F_excess
#print axioms IndependentR13.p_is_supplier
#print axioms IndependentR13.power_gt
#print axioms IndependentR13.bin_payment
#print axioms IndependentR13.high_terms
#print axioms IndependentR13.choose₃
#print axioms IndependentR13.choose₂
#print axioms IndependentR13.move_tail
#print axioms IndependentR13.congr_1S
#print axioms IndependentR13.charged_expansion
#print axioms IndependentR13.reduced5
#print axioms IndependentR13.reduced3
#print axioms IndependentR13.same_order
#print axioms IndependentR13.no_S_one
#print axioms IndependentR13.normalized_F
#print axioms IndependentR13.stable_F
#print axioms IndependentR13.exceptional_F
#print axioms IndependentR13.active5
#print axioms IndependentR13.congr_1F
#print axioms IndependentR13.uncharged_F
#print axioms IndependentR13.minus_block
#print axioms IndependentR13.one_block
#print axioms IndependentR13.classify3
#print axioms IndependentR13.transfer3
#print axioms IndependentR13.restricted3
#print axioms IndependentR13.congr_doubleF
#print axioms IndependentR13.shift_edge
#print axioms IndependentR13.edge5
#print axioms IndependentR13.edge3
#print axioms IndependentR13.order_mod
#print axioms IndependentR13.two_edge_exact
#print axioms IndependentR13.mod_lower
#print axioms IndependentR13.two_edge
#print axioms IndependentR13.price
#print axioms IndependentR13.price_count
#print axioms IndependentR13.sites_cover
#print axioms IndependentR13.sum_relation
#print axioms IndependentR13.balance
#print axioms IndependentR13.support_two_edge
#print axioms IndependentR13.pay_or_tie
#print axioms IndependentR13.Pair.mul_aux
#print axioms IndependentR13.Pair.mul
#print axioms IndependentR13.Pair.project
#print axioms IndependentR13.Pair.hit
#print axioms IndependentR13.one_unit
#print axioms IndependentR13.owner
#print axioms IndependentR13.raw_pair
#print axioms IndependentR13.clear_pair
#print axioms IndependentR13.self_pair
#print axioms IndependentR13.strip_unit
#print axioms IndependentR13.zero_pair
#print axioms IndependentR13.simple_pair
#print axioms IndependentR13.charged_pair
#print axioms IndependentR13.one_pair
#print axioms IndependentR13.Pair.cast
#print axioms IndependentR13.minus_pair
#print axioms IndependentR13.poly_pair
#print axioms IndependentR13.tile_pair
#print axioms IndependentR13.mult_mul
#print axioms IndependentR13.compose
#print axioms IndependentR13.projection
#print axioms IndependentR13.normalized_prime
#print axioms IndependentR13.tile3
#print axioms IndependentR13.parity_mult
#print axioms IndependentR13.parity3
#print axioms IndependentR13.parity3_witness
#print axioms IndependentR13.one_token
#print axioms IndependentR13.token_prod
#print axioms IndependentR13.mixed_project
#print axioms IndependentR13.mixed_full
#print axioms IndependentR13.unit_or_two
#print axioms IndependentR13.odd_order_obstruction

end OeisA245212
