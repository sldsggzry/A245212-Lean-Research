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


namespace IndependentR10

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
theorem poly17 (x : ℚ) (hx : 11 ≤ x) :
    x^6 * (9*(x-1))^17 ≤ (x^3+x^2+x+1)^2 * (9*(x-1)-1)^17 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  ring_nf
  positivity

def I (n : ℕ) : ℚ := (S n:ℚ) / (n:ℚ)
def R (n : ℕ) : ℚ := (F n:ℚ) / ((n.divisors.card:ℚ) * (S n:ℚ))
def M (n : ℕ) : ℚ := (I n)^2 * (R n)^17

theorem ir_pos {n : ℕ} (hn : 0 < n) : 0 < I n ∧ 0 < R n ∧ 0 < M n := by
  have hs := s5_pos hn
  have hf := f5_pos hn
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  unfold M I R
  exact ⟨by positivity,by positivity,by positivity⟩

theorem ir_mul {x y : ℕ} (hc : x.Coprime y) :
    I (x*y) = I x * I y ∧ R (x*y) = R x * R y ∧ M (x*y) = M x * M y := by
  have hi : I (x*y)=I x*I y := by
    unfold I
    rw [S_mul hc,Int.cast_mul,Nat.cast_mul]
    ring
  have hr : R (x*y)=R x*R y := by
    unfold R
    rw [S_mul hc,F_mul hc,hc.card_divisors_mul]
    push_cast
    ring
  exact ⟨hi,hr,by unfold M;rw [hi,hr];ring⟩

theorem M_prod {n : ℕ} (hn : 0 < n) :
    M n = ∏ p ∈ n.primeFactors, M (p^n.factorization p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [M,I,R,S,F,P]
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp,Finset.prod_singleton,hp.factorization_pow,
        Finsupp.single_eq_same]
  | coprime a b ha hb hc ia ib =>
    rw [(ir_mul hc).2.2,ia (by omega),ib (by omega),hc.primeFactors_mul,
        Finset.prod_union hc.disjoint_primeFactors]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have ht := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      have hv : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (by rwa [Nat.support_factorization])
      rw [Nat.factorization_mul_apply_of_coprime hc,hv,add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      have ht := Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
      have hv : a.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (by rwa [Nat.support_factorization])
      rw [Nat.factorization_mul_apply_of_coprime hc,hv,zero_add]

theorem hit_rat {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) : I n = 7/3 ∧ R n + 1/(n.divisors.card:ℚ) = 6/7 := by
  have hs : (0:ℚ) < S n := by exact_mod_cast s5_pos hn
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have hi' : 3*(S n:ℚ)=7*n := by exact_mod_cast hi
  have hd := D_eq hn
  rw [show D n = 0 by exact sub_eq_zero.mpr ha] at hd
  have hf : 2*(n:ℚ)*n.divisors.card-(F n:ℚ)-(S n:ℚ)=0 := by
    have hg := congrArg (fun z : ℤ => (z:ℚ)) hd
    unfold P at hg
    rw [Int.cast_zero,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat] at hg
    linarith only [hg]
  constructor
  · unfold I
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith only [hi']
  · unfold R
    field_simp
    linarith only [hf,congrArg (fun x => x*(n.divisors.card:ℚ)) hi']

theorem hit_upper {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) : M n < (7/3:ℚ)^2*(6/7)^17 := by
  obtain ⟨hi',hr⟩ := hit_rat hn ha hi
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have hr' : R n < 6/7 := by linarith only [hr,show (0:ℚ)<1/(n.divisors.card:ℚ) by positivity]
  rw [M,hi']
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr' (ir_pos hn).2.1.le (by decide)) (by norm_num)

theorem R_le {n : ℕ} (hn : 0 < n) : R n ≤ 1 := by
  have hs : (0:ℚ)<S n := by exact_mod_cast s5_pos hn
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have h : F n ≤ (n.divisors.card:ℤ)*S n := by
    unfold F S
    rw [ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hf := Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.mem_divisors.mp hd).1)
    unfold P
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (Int.natCast_nonneg _)
  rw [R,div_le_one (by positivity)]
  exact_mod_cast h

theorem I_min {n : ℕ} (hn : 0 < n) : 1 ≤ I n := by
  rw [I,one_le_div (by positivity)]
  have h : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f:=id) (fun i _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)
  exact_mod_cast h

theorem I_strict {n : ℕ} (hn : 1 < n) : 1 < I n := by
  have hn0 : 0 < n := by omega
  rw [I,one_lt_div (by positivity)]
  have h : n < σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hs : ({1,n}:Finset ℕ) ⊆ n.divisors := by
      intro d hd
      rw [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with h|h
      · rw [h];exact Nat.mem_divisors.mpr ⟨one_dvd _,hn0.ne'⟩
      · rw [h];exact Nat.mem_divisors.mpr ⟨dvd_refl _,hn0.ne'⟩
    have hv := Finset.sum_le_sum_of_subset (f:=id) hs
    simp [hn.ne,id] at hv
    omega
  exact_mod_cast h

theorem I_growth {p : ℕ} (hp : p.Prime) (e : ℕ) : I (p^e) < I (p^(e+1)) := by
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  rw [I,I,S_step hp,Nat.cast_pow,Nat.cast_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),Int.cast_add,Int.cast_pow,Int.cast_natCast (R:=ℚ) p]
  have hg : ((p:ℚ)-1)*(S (p^e):ℚ)=(p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
  rw [pow_succ (p:ℚ)]
  rw [pow_succ] at hg
  nlinarith only [congrArg (fun z => (p:ℚ)^e*z) hg,pow_pos hp0 e]

theorem I_mono {p a e : ℕ} (hp : p.Prime) (he : a ≤ e) :
    I (p^a) ≤ I (p^e) := by
  induction e, he using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih => exact ih.trans (I_growth hp e).le

theorem I3_lower {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    ((p:ℚ)^3+p^2+p+1)/p^3 ≤ I (p^e) := by
  apply le_trans _ (I_mono hp he)
  rw [I,S_step hp 2,S_step hp 1,S_step hp 0,(SF_zero17 p).1]
  push_cast
  apply le_of_eq
  ring

theorem R_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    R (p^e) = 1 - 1 / (((e:ℚ)+1)*(p-1:ℚ)) + 1/(((p:ℚ)-1)*S (p^e)) := by
  have hs : (0:ℚ) < S (p^e) := by exact_mod_cast s5_pos (Nat.pow_pos hp.pos)
  have hpp : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have h₁ : ((p:ℤ)-1)*F (p^e) = ((p:ℤ)-1)*(e+1:ℤ)*S (p^e)-S (p^e)+(e+1:ℤ) := by
    have hh := line_pp hp e
    rw [P_pp hp] at hh
    have hg := S_geom hp e
    rw [pow_succ] at hg
    linarith only [hh,congrArg (fun a => a*((e:ℤ)+1)) hg]
  have h₂ : ((p:ℚ)-1)*(F (p^e):ℚ) =
      ((p:ℚ)-1)*(e+1:ℚ)*S (p^e)-S (p^e)+(e+1:ℚ) := by exact_mod_cast h₁
  rw [R, Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,Nat.cast_succ]
  have h0 : (0:ℚ)<p-1 := by linarith
  field_simp
  linarith only [h₂]

theorem R_lower {p e b : ℕ} (hp : p.Prime) (h : b ≤ e) :
    1 - 1/(((b:ℚ)+1)*(p-1:ℚ)) ≤ R (p^e) := by
  have hs : (0:ℚ) < S (p^e) := by exact_mod_cast s5_pos (Nat.pow_pos hp.pos)
  have hpp : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℚ)<p-1 := by linarith
  rw [R_pp hp]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h) h0.le)

theorem M_lower {n : ℕ} {x y : ℚ} (_hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : x ≤ I n) (hr : y ≤ R n) : x^2 * y^17 ≤ M n :=
  mul_le_mul (pow_le_pow_left₀ hx hi _) (pow_le_pow_left₀ hy hr _)
    (pow_nonneg hy _) (sq_nonneg _)

theorem distant {p e : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (he : 8 ≤ e) :
    1 ≤ M (p^e) := by
  have h : (11:ℚ) ≤ p := by exact_mod_cast hp11
  have hu : (0:ℚ)<p := by linarith
  have hv : (0:ℚ)<p-1 := by linarith
  have hx : (0:ℚ)<9*(p-1)-1 := by linarith
  have hh : (9*((p:ℚ)-1)-1)/(9*(p-1:ℚ)) ≤ R (p^e) := by
    rw [sub_div,div_self (by positivity)]
    have hw := R_lower hp he
    norm_num at hw ⊢
    exact hw
  apply le_trans _ (M_lower (Nat.pow_pos hp.pos) (by positivity) (by positivity)
    (I3_lower hp (show 3 ≤ e by omega)) hh)
  rw [div_pow,div_pow,_root_.div_mul_div_comm,one_le_div (by positivity),← pow_mul]
  exact poly17 _ h

theorem near7 {e : ℕ} (he : 12 ≤ e) : 1 ≤ M (7^e) := by
  have hp : Nat.Prime 7 := by decide
  apply le_trans _ (M_lower (Nat.pow_pos hp.pos) (by norm_num) (by norm_num)
    (I3_lower hp (show 3 ≤ e by omega)) (R_lower hp he))
  norm_num

def L3 : ℚ := (121/81:ℚ)^2*(547/605:ℚ)^17
def L3' : ℚ := (121/81:ℚ)^2*(17/18:ℚ)^17
def L5 : ℚ := (156/125:ℚ)^2*(35/36:ℚ)^17
def L11 : ℚ := (12/11:ℚ)^2*(129/130:ℚ)^17

theorem at3 {e : ℕ} (he : 4 ≤ e) (hd : 4 ∣ e) :
    L3 ≤ M (3^e) ∧ (e ≠ 4 → L3' ≤ M (3^e)) := by
  have hp := Nat.prime_three
  have hv : (121/81:ℚ) ≤ I (3^e) := by
    refine le_trans ?_ (I_mono hp he)
    rw [I,S_step hp 3,S_step hp 2,S_step hp 1,S_step hp 0,(SF_zero17 3).1]
    norm_num
  by_cases hu : e=4
  · subst e
    refine ⟨M_lower (Nat.pow_pos hp.pos) (by norm_num) (by norm_num) hv ?_,by simp⟩
    rw [R_pp hp,S_step hp 3,S_step hp 2,S_step hp 1,S_step hp 0,(SF_zero17 3).1]
    norm_num
  · have hh : 8 ≤ e := by omega
    have ht : (17/18:ℚ) ≤ R (3^e) := le_trans (by norm_num) (R_lower hp hh)
    have h' : L3' ≤ M (3^e) := M_lower (Nat.pow_pos hp.pos) (by norm_num) (by norm_num) hv ht
    exact ⟨(show L3 ≤ L3' by norm_num [L3,L3']).trans h',fun _ => h'⟩

theorem at5 {e : ℕ} (he : 8 ≤ e) : L5 ≤ M (5^e) := by
  have hp : Nat.Prime 5 := by decide
  have hi : (156/125:ℚ) ≤ I (5^e) :=
    le_trans (by norm_num) (I3_lower hp (show 3 ≤ e by omega))
  have hr : (35/36:ℚ) ≤ R (5^e) := le_trans (by norm_num) (R_lower hp he)
  exact M_lower (Nat.pow_pos hp.pos) (by norm_num) (by norm_num) hi hr

theorem at11 {e : ℕ} (he : 12 ≤ e) : L11 ≤ M (11^e) := by
  have hp : Nat.Prime 11 := by decide
  have hi : (12/11:ℚ) ≤ I (11^e) :=
    le_trans (by norm_num) (I3_lower hp (show 3 ≤ e by omega))
  have hr : (129/130:ℚ) ≤ R (11^e) := le_trans (by norm_num) (R_lower hp he)
  exact M_lower (Nat.pow_pos hp.pos) (by norm_num) (by norm_num) hi hr
/-! ### Odd case of the abundance 7/3 -/
theorem block_dvd {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    F (p^n.factorization p) ∣ F n ∧ S (p^n.factorization p) ∣ S n := by
  have hpr := (Nat.mem_primeFactors.mp hp).1
  let e := n.factorization p
  let y := n / p^e
  have hc : (p^e).Coprime y := (Nat.coprime_ordCompl hpr hn.ne').pow_left _
  have he : p^e*y = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  exact ⟨⟨F y,by rw [← F_mul hc,he]⟩,⟨S y,by rw [← S_mul hc,he]⟩⟩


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

theorem fourth {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) (ho : Odd n) :
    ∀ p ∈ n.primeFactors, 4 ∣ n.factorization p := by
  have hd := D_eq hn
  rw [show D n=0 from sub_eq_zero.mpr ha] at hd
  have hno : ¬(2:ℤ) ∣ S n := by rw [Nat.odd_iff] at ho;omega
  have hnf : ¬(2:ℤ) ∣ F n := by omega
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hpo := ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1
  have hw : ((2:ℕ):ℤ) ∣ (p:ℤ)-1 := by rw [Nat.odd_iff] at hpo;omega
  have hsc := congr_1S hpr hw (n.factorization p)
  have hfc := congr_doubleF hpr hw (n.factorization p)
  have hs : ¬(2:ℤ) ∣ S (p^n.factorization p) := fun h => hno (h.trans (block_dvd hn hp).2)
  have hf : ¬(2:ℤ) ∣ F (p^n.factorization p) := fun h => hnf (h.trans (block_dvd hn hp).1)
  unfold Int.ModEq at hsc hfc
  clear hn ha hi ho hd hno hnf
  have he : (2:ℤ) ∣ (n.factorization p:ℤ) := by omega
  obtain ⟨t,ht⟩ := he
  rw [ht,show ((2:ℤ)*t+1)*(2*t+2)=4*(t*t+t)+2*t+2 by ring] at hfc
  omega

theorem no_S5 {p e : ℕ} (hp : p.Prime) (hd : 4 ∣ e) : rem 5 S (p^e) = 0 := by
  have hq : Nat.Prime 5 := by decide
  by_cases h : ((5:ℕ):ℤ) ∣ (p:ℤ)-1
  · exact no_S_one hq (by decide) hp h _
  have hw : (p:ℤ)^(e+1) ≡ p [ZMOD 5] := by
    obtain ⟨t,rfl⟩ := hd
    induction t with
    | zero => simp
    | succ t ih =>
      have ht : (p:ℤ)^5 ≡ p [ZMOD 5] := by simpa using frobenius20 hq p 1
      rw [show 4*(t+1)+1=4*t+1+4 by omega,pow_add]
      exact (ih.mul_right _).trans (by rw [mul_comm,← pow_succ];exact ht)
  have hs : ¬(5:ℤ) ∣ S (p^e) := by
    intro hd
    have hg := dvd_mul_of_dvd_right hd ((p:ℤ)-1)
    rw [S_geom hp] at hg
    unfold Int.ModEq at hw
    omega
  have hh : v 5 (S (p^e))=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rw [← Int.natCast_dvd];exact_mod_cast hs)
  simp [rem,hh]

theorem supply5 {p : ℕ} (h : p.Prime) (hw : ((5:ℕ):ℤ) ∣ (p:ℤ)-1) :
    0 < rem 5 F (p^8) := by
  have hq : Nat.Prime 5 := by decide
  have hs' : ¬((5:ℕ):ℤ) ∣ S (p^8) := (congr_1S h hw 8).dvd_iff.not.mpr (by decide)
  have hf : ((5:ℕ):ℤ) ∣ F (p^8) := by
    have h₁ := (congr_doubleF h hw 8).dvd_iff.mpr (by decide)
    omega
  rw [rem,paid,if_neg hs',Nat.sub_zero]
  exact (vd hq (f5_pos (Nat.pow_pos h.pos)) 1).mp (by rw [pow_one];exact hf)

theorem no_11_eight {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hs : ∀ p ∈ n.primeFactors, 4 ∣ n.factorization p) (h5 : 5 ∣ n)
    (h11 : 11 ∈ n.primeFactors) : n.factorization 11 ≠ 8 := by
  have hq : Nat.Prime 5 := by decide
  have h1 : total 5 S n = 0 := by
    unfold total SupportSum19
    apply Finset.sum_eq_zero
    intro p hp
    exact no_S5 (Nat.mem_primeFactors.mp hp).1 (hs p hp)
  have ht := p_is_supplier hq hn h5
  have hb := budget hq (by decide) hn ha
  unfold Triangle at hb
  have hx : ¬0 < total 5 F n := by omega
  intro he
  apply hx
  apply has_supplier.mpr
  refine ⟨11,h11,?_⟩
  rw [he]
  exact supply5 (by decide) (by decide)

theorem need3 {n : ℕ} (hn : 0 < n) (hi : 3*S n = 7*(n:ℤ)) : 3 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by omega,hn.ne'⟩

theorem force11 {n : ℕ} (hn : 0 < n) (hi : 3*S n = 7*(n:ℤ)) (h : n.factorization 3=4) :
    11 ∈ n.primeFactors := by
  have hs := (block_dvd hn (need3 hn hi)).2
  rw [h,S_step Nat.prime_three 3,S_step Nat.prime_three 2,S_step Nat.prime_three 1,
      S_step Nat.prime_three 0,(SF_zero17 3).1] at hs
  norm_num at hs
  exact Nat.mem_primeFactors.mpr ⟨by decide,by omega,hn.ne'⟩

theorem odd_gap {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) (ho : Odd n) :
    ∀ p ∈ n.primeFactors, p ≠ 3 →
      8 ≤ n.factorization p ∧ (p=7 → 12 ≤ n.factorization p) := by
  have hd := fourth hn ha hi ho
  have hu : ∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p) := by
    intro p hp _
    exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (hd p hp))
  intro p hp h3
  have hr := restricted3 hn ha (Nat.mem_primeFactors.mp (need3 hn hi)).2.1 hu p hp h3
  have ht := hd p hp
  have hx := support_pos hp
  omega

theorem outside {n p : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) (ho : Odd n) (hp : p ∈ n.primeFactors) (h3 : p ≠ 3)
    (h5 : p ≠ 5) : 1 ≤ M (p^n.factorization p) := by
  obtain ⟨h8,h7⟩ := odd_gap hn ha hi ho p hp h3
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hpo := ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1
  have h11 : p=7 ∨ 11 ≤ p := by
    have ht := hpr.two_le
    have hm : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hpr)
    rw [Nat.odd_iff] at hpo
    omega
  rcases h11 with rfl|h11
  · exact near7 (h7 rfl)
  · exact distant hpr h11 h8

theorem prefix_M {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) (ho : Odd n) (U : Finset ℕ)
    (h : U ⊆ n.primeFactors) (h3 : 3 ∈ U) (h5 : 5 ∈ n.primeFactors → 5 ∈ U) :
    (∏ p ∈ U, M (p^n.factorization p)) < (7/3:ℚ)^2*(6/7)^17 := by
  have hh := hit_upper hn ha hi
  rw [M_prod hn] at hh
  refine lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le h ?_ ?_) hh
  · exact fun p hp => (ir_pos (Nat.pow_pos (Nat.mem_primeFactors.mp (h hp)).1.pos)).2.2.le
  · intro p hp hu
    exact outside hn ha hi ho hp (fun he => hu (he ▸ h3))
      (fun he => hu (he ▸ h5 (he ▸ hp)))

theorem odd_impossible {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 3*S n = 7*(n:ℤ)) (ho : Odd n) : False := by
  have h3 := need3 hn hi
  have hd := fourth hn ha hi ho
  have h4 := hd 3 h3
  have h3p := support_pos h3
  obtain ⟨h3c,h3l⟩ := at3 (by omega) h4
  have hp3 := (ir_pos (n:=3^n.factorization 3) (by positivity)).2.2
  have hu := prefix_M hn ha hi ho
  by_cases h5 : 5 ∈ n.primeFactors
  · have h5c := at5 (odd_gap hn ha hi ho 5 h5 (by decide)).1
    have hp5 := (ir_pos (n:=5^n.factorization 5) (by positivity)).2.2
    by_cases he : n.factorization 3 = 4
    · have h11 := force11 hn hi he
      have hne := no_11_eight hn ha hd (Nat.mem_primeFactors.mp h5).2.1 h11
      have h12 : 12 ≤ n.factorization 11 := by
        have ht := hd 11 h11
        have hw := (odd_gap hn ha hi ho 11 h11 (by decide)).1
        omega
      have h11c := at11 h12
      have ht := hu {3,5,11} (by
        intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl <;> assumption) (by simp) (fun _ => by simp)
      rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton] at ht
      apply (show (7/3:ℚ)^2*(6/7)^17 ≤ L3*(L5*L11) by norm_num [L3,L5,L11]).not_gt
      refine lt_of_le_of_lt ?_ ht
      exact mul_le_mul h3c (mul_le_mul h5c h11c (by norm_num [L11]) hp5.le)
        (by norm_num [L5,L11]) hp3.le
    · have ht := hu {3,5} (by
        intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl <;> assumption) (by simp) (fun _ => by simp)
      rw [Finset.prod_insert (by decide),Finset.prod_singleton] at ht
      apply (show (7/3:ℚ)^2*(6/7)^17 ≤ L3'*L5 by norm_num [L3',L5]).not_gt
      exact lt_of_le_of_lt (mul_le_mul (h3l he) h5c (by norm_num [L5]) hp3.le) ht
  · have ht := hu {3} (by simp [h3]) (by simp) (fun h => (h5 h).elim)
    rw [Finset.prod_singleton] at ht
    exact (show (7/3:ℚ)^2*(6/7)^17 ≤ L3 by norm_num [L3]).not_gt (lt_of_le_of_lt h3c ht)

/-! ### Even case of the abundance 7/3 -/
theorem I2 {k : ℕ} (hk : 2 ≤ k) : 7/4 ≤ I (2^k) := by
  apply le_trans _ (I_mono Nat.prime_two hk)
  rw [I,S_two];norm_num

theorem I31 : I (3^1) = 4/3 := by
  rw [I,S_step Nat.prime_three 0,(SF_zero17 _).1]
  norm_num

theorem I3_upper (e : ℕ) : I (3^e) < 3/2 := by
  rw [I,div_lt_div_iff₀ (by positivity) (by norm_num),Nat.cast_pow]
  have hs : (2:ℚ)*S (3^e)=3*(3:ℚ)^e-1 := by
    have hg := S_geom Nat.prime_three e
    rw [pow_succ] at hg
    norm_num at hg
    exact_mod_cast (show 2*S (3^e)=3*(3:ℤ)^e-1 by linarith only [hg])
  norm_num at hs ⊢
  linarith only [hs]

theorem I21 : I (2^1) = 3/2 := by rw [I,S_two];norm_num
theorem R21 : R (2^1) = 5/6 := by rw [R_pp Nat.prime_two,S_two];norm_num

theorem I_two_three {k e : ℕ} (hk : 2 ≤ k) (he : 1 ≤ e) :
    7/3 ≤ I (2^k)*I (3^e) := by
  have hv := I_mono Nat.prime_three he
  rw [I31] at hv
  exact le_trans (by norm_num) (mul_le_mul (I2 hk) hv (by norm_num)
    (ir_pos (n:=2^k) (by positivity)).1.le)

theorem S3_lower {e : ℕ} (he : 1 ≤ e) : 2*((e:ℤ)+1) ≤ S (3^e) := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [S_step Nat.prime_three 0,(SF_zero17 _).1]
    norm_num
  | succ e _ ih =>
    rw [S_step Nat.prime_three e,Nat.cast_succ]
    have hh : (3:ℤ) ≤ ((3:ℕ):ℤ)^(e+1) := by
      rw [pow_succ]
      have ht : (1:ℤ) ≤ ((3:ℕ):ℤ)^e := one_le_pow₀ (by norm_num)
      norm_num at *
      omega
    omega

theorem R3_upper {e : ℕ} (he : 1 ≤ e) : R (3^e) ≤ 1-1/(4*((e:ℚ)+1)) := by
  rw [R_pp Nat.prime_three]
  have hs : 2*((e:ℚ)+1) ≤ (S (3^e):ℚ) := by exact_mod_cast S3_lower he
  have hp : (0:ℚ) < (e:ℚ)+1 := by positivity
  have ht : (1:ℚ)/((((3:ℕ):ℚ)-1) * (S (3^e):ℚ)) ≤ 1/(4*((e:ℚ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    norm_num at hs ⊢;linarith only [hs]
  have hv : 1/(((e:ℚ)+1)*(((3:ℕ):ℚ)-1)) = 2*(1/(4*((e:ℚ)+1))) := by
    norm_num;ring
  rw [hv]
  linarith only [ht]

theorem card_two {x : ℕ} (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have hv : ({1,x}:Finset ℕ) ⊆ x.divisors := by
    intro d hd
    rw [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with h|h
    · rw [h];exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · rw [h];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  simpa [hx.ne] using Finset.card_le_card hv

theorem one_even {e x : ℕ} (he : 1 ≤ e) (hx : 0 < x)
    (h2 : (2^1).Coprime (3^e*x)) (h3 : (3^e).Coprime x)
    (hi : I (2^1*(3^e*x)) = 7/3)
    (hr : R (2^1*(3^e*x)) + 1/(((2^1*(3^e*x):ℕ).divisors.card):ℚ)=6/7) : False := by
  rw [(ir_mul h2).1,(ir_mul h3).1,I21] at hi
  have hx1 : 1 < x := by
    by_contra! h
    have hx' : I x=1 := by rw [show x=1 by omega];norm_num [I,S]
    rw [hx',mul_one] at hi
    linarith only [hi,I3_upper e]
  have hcard : (4:ℚ)*((e:ℚ)+1) ≤ (((2^1*(3^e*x):ℕ).divisors.card):ℚ) := by
    rw [h2.card_divisors_mul,h3.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two,
      Nat.divisors_prime_pow Nat.prime_three,Finset.card_map,Finset.card_map,Finset.card_range,
      Finset.card_range]
    have hh : (2:ℚ) ≤ x.divisors.card := by exact_mod_cast card_two hx1
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hh (show (0:ℚ)≤e+1 by positivity)]
  have hr1 := one_div_le_one_div_of_le (by positivity) hcard
  have hr2 : 1/(4*((e:ℚ)+1)) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by have h : (1:ℚ)≤e := by exact_mod_cast he
        linarith)
  rw [(ir_mul h2).2.1,(ir_mul h3).2.1,R21] at hr
  have hle : R (3^e)*R x ≤ R (3^e) :=
    mul_le_of_le_one_right (ir_pos (n:=3^e) (by positivity)).2.1.le (R_le hx)
  linarith only [hle, R3_upper he, hr,hr1,hr2]

theorem two_even {k e x : ℕ} (hk : 2 ≤ k) (he : 1 ≤ e) (hx : 0 < x)
    (h2 : (2^k).Coprime (3^e*x)) (h3 : (3^e).Coprime x)
    (ha : a (2^k*(3^e*x)) = S (2^k*(3^e*x))) (hi : I (2^k*(3^e*x)) = 7/3) : False := by
  rw [(ir_mul h2).1,(ir_mul h3).1,← mul_assoc] at hi
  have hx1 : x=1 := by
    by_contra h
    have hh : I (2^k)*I (3^e) < I (2^k)*I (3^e)*I x :=
      lt_mul_of_one_lt_right (lt_of_lt_of_le (by norm_num) (I_two_three hk he))
        (I_strict (by omega))
    rw [hi] at hh
    exact (I_two_three hk he).not_gt hh
  have hij : I (2^k)*I (3^e)=7/3 := by
    rw [hx1,show I 1=1 by norm_num [I,S],mul_one] at hi
    exact hi
  have hk2 : k=2 := by
    by_contra h
    have hh := mul_lt_mul_of_pos_right ((I_growth Nat.prime_two 2).trans_le
        (I_mono Nat.prime_two (show 2+1 ≤ k by omega)))
        (ir_pos (n:=3^e) (by positivity)).1
    rw [hij] at hh
    exact (I_two_three le_rfl he).not_gt hh
  have he1 : e=1 := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left ((I_growth Nat.prime_three 1).trans_le
      (I_mono Nat.prime_three (show 1+1≤e by omega))) (ir_pos (n:=2^k) (by positivity)).1
    rw [hij] at hh
    exact (I_two_three hk le_rfl).not_gt hh
  rw [hk2,he1,hx1] at ha
  exact (by decide : a 12 ≠ S 12) ha

/-- Entire rational-abundance slice excluded. This is not the unrestricted conjecture. -/
theorem no_seven_thirds {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) :
    3*S n ≠ 7*(n:ℤ) := by
  intro hi
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  subst n
  by_cases hk : k=0
  · exact odd_impossible hn ha hi (by simpa [hk] using hm)
  obtain ⟨hi',hr⟩ := hit_rat hn ha hi
  have h3 : 3 ∣ (2^k*m) := (Nat.mem_primeFactors.mp (need3 hn hi)).2.1
  have h3' : 3 ∣ m := Nat.prime_three.dvd_mul.mp h3 |>.resolve_left
    (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hn;omega)
  let e := m.factorization 3
  let x := m/3^e
  have he : 1 ≤ e := Nat.prime_three.factorization_pos_of_dvd hm0.ne' h3'
  have hmx : 3^e*x=m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hmx;omega)
  have hc3 : (3^e).Coprime x := (Nat.coprime_ordCompl Nat.prime_three hm0.ne').pow_left e
  have hc2 : (2^k).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left k
  rw [← hmx] at hc2 hi' hr ha
  by_cases h : k=1
  · subst k
    exact one_even he hx hc2 hc3 hi' hr
  · exact two_even (by omega) he hx hc2 hc3 ha hi'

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
    have hi := mul_le_mul_of_nonneg_right (fp5_average hp e) (p5_pos (Nat.pow_pos hp.pos (n:=e))).le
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


def J (n : ℕ) : ℚ := I n * R n ^ 2
def Q (n : ℕ) : ℚ := I n ^ 3 * R n ^ 8
def W (n : ℕ) : ℕ := v 2 (S n)

theorem jq_mul {x y : ℕ} (hc : x.Coprime y) :
    J (x*y) = J x * J y ∧ Q (x*y) = Q x * Q y := by
  obtain ⟨hi,hr,_⟩ := ir_mul hc
  exact ⟨by unfold J;rw [hi,hr];ring,by unfold Q;rw [hi,hr];ring⟩

theorem J_min {n : ℕ} (hn : 0 < n) : 1 ≤ J n := by
  have hs : (0:ℚ) < S n := by exact_mod_cast s5_pos hn
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have h : (S n:ℚ) * ((n:ℚ) * n.divisors.card)^2 ≤ (n:ℚ) * (F n:ℚ)^2 := by
    exact_mod_cast abundancy_square5 hn
  unfold J I R
  field_simp
  have hn' : (0:ℚ)<n := by positivity
  exact le_of_mul_le_mul_left (by linarith only [h]) hn'

theorem hit_IR {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) : I n * R n < 2 := by
  have hs : (0:ℚ) < S n := by exact_mod_cast s5_pos hn
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have hd := D_eq hn
  rw [show D n = 0 by exact sub_eq_zero.mpr ha] at hd
  have hf : 2*((n:ℚ)*n.divisors.card)-(F n:ℚ)-(S n:ℚ)=0 := by exact_mod_cast hd.symm
  unfold I R
  field_simp
  linarith only [hf,hs]

theorem high_bounds {n : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (hi : 10/3 ≤ I n) :
    J n < 6/5 ∧ Q n < 62208/100000 := by
  obtain ⟨hI,hR,_⟩ := ir_pos hn
  have h := hit_IR hn ha
  constructor
  · have h1 := pow_lt_pow_left₀ h (mul_pos hI hR).le (by decide : (2:ℕ) ≠ 0)
    have h2 := mul_le_mul_of_nonneg_right hi (show 0 ≤ J n by unfold J; positivity)
    unfold J at h2 ⊢
    linarith only [h1,h2]
  · have h1 := pow_lt_pow_left₀ h (mul_pos hI hR).le (by decide : (8:ℕ) ≠ 0)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hi 5)
      (show 0 ≤ Q n by unfold Q; positivity)
    unfold Q at h2 ⊢
    linarith only [h1,h2]

theorem J_two {k : ℕ} (hk : 3 ≤ k) : 6/5 ≤ J (2^k) := by
  by_cases h : k=3
  · subst k
    rw [J,I,R_pp Nat.prime_two,S_two]
    norm_num
  have hi : 15/8 ≤ I (2^k) := by
    apply le_trans _ (I_mono Nat.prime_two hk)
    rw [I,S_two]
    norm_num
  have hr : 4/5 ≤ R (2^k) := by
    apply le_trans _ (R_lower Nat.prime_two (show 4 ≤ k by omega))
    norm_num
  rw [J]
  apply le_trans _ (mul_le_mul hi (pow_le_pow_left₀ (by norm_num) hr 2)
    (by norm_num) (ir_pos (show 0<2^k by positivity)).1.le)
  norm_num

theorem polyQ₂ (x : ℚ) (hx : 3 ≤ x) :
    3^8 * x^6 * (x^2+x+1)^5 ≤ (3*x^2+2*x+1)^8 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem polyQ₃ (x : ℚ) (hx : 3 ≤ x) :
    x^6 * (4*(x-1))^8 ≤ (x^2+x+1)^3 * (4*(x-1)-1)^8 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem polyQ₁ (x : ℚ) (hx : 13 ≤ x) :
    93*256 * x^3 * (x+1)^5 ≤ 100*(2*x+1)^8 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem I_pp₂ {p : ℕ} (hp : p.Prime) : I (p^2) = ((p:ℚ)^2+p+1)/p^2 := by
  rw [I,S_step hp 1,S_step hp 0,(SF_zero17 p).1]
  push_cast
  ring

theorem Q_pp₂ {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : 1 ≤ Q (p^2) := by
  have h : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hu : (0:ℚ)<p := by linarith
  have hr : R (p^2) = (3*(p:ℚ)^2+2*p+1)/(3*(p^2+p+1)) := by
    rw [R, Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,
      S_step hp 1,S_step hp 0,(SF_zero17 p).1,F_step hp 1,F_step hp 0,(SF_zero17 p).2,P_pp hp 1,P_pp hp 2]
    push_cast
    ring
  rw [Q,I_pp₂ hp,hr]
  field_simp
  linarith only [polyQ₂ _ h]

theorem Q_pp₃ {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 3 ≤ e) : 1 ≤ Q (p^e) := by
  have h : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hu : (0:ℚ)<p := by linarith
  have hv : (0:ℚ)<p-1 := by linarith
  have hx : (0:ℚ)<4*(p-1)-1 := by linarith
  have hh : (4*((p:ℚ)-1)-1)/(4*(p-1:ℚ)) ≤ R (p^e) := by
    rw [sub_div,div_self (by positivity)]
    have hw := R_lower hp he
    norm_num at hw ⊢
    exact hw
  have hi := I_mono hp (show 2 ≤ e by omega)
  rw [I_pp₂ hp] at hi
  rw [Q]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 3)
    (pow_le_pow_left₀ (by positivity) hh 8) (by positivity)
      (pow_nonneg (ir_pos (Nat.pow_pos hp.pos)).1.le 3))
  rw [div_pow,div_pow,_root_.div_mul_div_comm,one_le_div (by positivity),← pow_mul]
  exact polyQ₃ _ h

theorem Q_pp₁ {p : ℕ} (hp : p.Prime) :
    Q (p^1) = (2*(p:ℚ)+1)^8/(256*p^3*(p+1)^5) := by
  have hu : (0:ℚ)<p := by exact_mod_cast hp.pos
  rw [Q,I,R, Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,
      S_step hp 0,(SF_zero17 p).1,F_step hp 0,(SF_zero17 p).2,P_pp hp 1]
  push_cast
  field_simp
  ring

theorem Q_far {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) : 93/100 ≤ Q (p^1) := by
  have h : (13:ℚ) ≤ p := by exact_mod_cast hp13
  have hu : (0:ℚ)<p := by linarith
  rw [Q_pp₁ hp]
  field_simp
  linarith only [polyQ₁ _ h]

structure Safe (m : ℕ) : Prop where
  coarse : (86/100:ℚ)^W m ≤ Q m
  clean : W m = 1 → ¬5 ∣ m → 93/100 ≤ Q m
  two : W m = 2 → (86/100:ℚ)*(93/100) ≤ Q m

theorem Safe.unit {m : ℕ} (hq : 1 ≤ Q m) : Safe m := by
  constructor
  · exact le_trans (pow_le_one₀ (by norm_num) (by norm_num)) hq
  · intro _ _; linarith
  · intro _; linarith

theorem W_first {p : ℕ} (hp : p.Prime) (ho : Odd p) : 1 ≤ W (p^1) := by
  rw [W,← vd Nat.prime_two (s5_pos (Nat.pow_pos hp.pos)) 1,S_step hp 0,(SF_zero17 p).1]
  obtain ⟨x,hx⟩ := ho
  rw [hx]
  exact ⟨(x:ℤ)+1,by push_cast;ring⟩

theorem W_first₂ {p : ℕ} (hp : p.Prime) (h : p=3 ∨ p=7 ∨ p=11) : 2 ≤ W (p^1) := by
  rw [W,← vd Nat.prime_two (s5_pos (Nat.pow_pos hp.pos)) 2,S_step hp 0,(SF_zero17 p).1]
  rcases h with h|h|h <;> subst p <;> norm_num

theorem Safe.first {p : ℕ} (hp : p.Prime) (ho : Odd p) : Safe (p^1) := by
  have hw := W_first hp ho
  by_cases h : p=3 ∨ p=7 ∨ p=11
  · have hw2 := W_first₂ hp h
    have hq : (86/100:ℚ)*(93/100) ≤ Q (p^1) := by
      rw [Q_pp₁ hp]
      rcases h with h|h|h <;> subst p <;> norm_num
    constructor
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw2).trans
        (by linarith only [hq])
    · intro h';omega
    · exact fun _ => hq
  by_cases h5 : p=5
  · have hq : 86/100 ≤ Q (p^1) := by rw [Q_pp₁ hp,h5];norm_num
    constructor
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans
        (by linarith only [hq])
    · intro _ h';rw [h5,pow_one] at h';exact (h' (dvd_refl _)).elim
    · intro _;linarith only [hq]
  have h13 : 13 ≤ p := by
    by_contra! ht
    have h9 : p ≠ 9 := by intro h9; subst p; exact (by decide : ¬ Nat.Prime 9) hp
    have h2 := hp.two_le
    obtain ⟨x,hx⟩ := ho
    omega
  have hq := Q_far hp h13
  constructor
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans
      (by linarith only [hq])
  · exact fun _ _ => hq
  · intro _;linarith only [hq]

theorem Safe.pp {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) : Safe (p^e) := by
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    obtain ⟨x,hx⟩ := ho
    omega
  by_cases h : e=1
  · subst e;exact Safe.first hp ho
  by_cases h : e=2
  · subst e;exact Safe.unit (Q_pp₂ hp hp3)
  · exact Safe.unit (Q_pp₃ hp hp3 (by omega))

theorem W_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    W (x*y) = W x + W y := by
  unfold W
  rw [S_mul hc,v_mul 2 (s5_pos hx) (s5_pos hy)]

theorem Safe.base {m : ℕ} (h : Safe m) (hw : W m = 0) : 1 ≤ Q m := by
  simpa [hw] using h.coarse

theorem Safe.single {m : ℕ} (h : Safe m) (hw : W m = 1) : 86/100 ≤ Q m := by
  simpa [hw] using h.coarse

theorem Safe.mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (a : Safe x) (b : Safe y) : Safe (x*y) := by
  have hm := W_mul hx hy hc
  have hq := (jq_mul hc).2
  constructor
  · rw [hq,hm,pow_add]
    exact mul_le_mul a.coarse b.coarse (by positivity)
      (le_trans (by positivity) a.coarse)
  · intro hw h5
    rw [hq]
    by_cases hx0 : W x=0
    · have hy1 : W y=1 := by omega
      have hy' := b.clean hy1 (fun h => h5 (dvd_mul_of_dvd_right h _))
      exact le_trans (by norm_num) (mul_le_mul (a.base hx0) hy' (by norm_num)
        (by linarith only [a.base hx0]))
    · have hy0 : W y=0 := by omega
      have hx' := a.clean (by omega) (fun h => h5 (dvd_mul_of_dvd_left h _))
      exact le_trans (by norm_num) (mul_le_mul hx' (b.base hy0)
        (by norm_num) (by linarith only [hx']))
  · intro hw
    rw [hq]
    by_cases hx0 : W x=0
    · exact le_trans (by norm_num) (mul_le_mul (a.base hx0) (b.two (by omega))
        (by norm_num) (by linarith only [a.base hx0]))
    by_cases hy0 : W y=0
    · exact le_trans (by norm_num) (mul_le_mul (a.two (by omega)) (b.base hy0)
        (by norm_num) (by linarith only [a.two (by omega)]))
    have hx1 : W x = 1 := by omega
    have hy1 : W y = 1 := by omega
    by_cases h5 : 5 ∣ x
    · have h5y : ¬ 5 ∣ y := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
        (hc.of_dvd_left h5)
      exact mul_le_mul (a.single hx1) (b.clean hy1 h5y)
        (by norm_num) (by linarith only [a.single hx1])
    · rw [mul_comm (86/100:ℚ)]
      exact mul_le_mul (a.clean hx1 h5) (b.single hy1)
        (by norm_num) (by linarith only [a.single hx1])

theorem safe_odd {m : ℕ} (hm : 0 < m) (ho : Odd m) : Safe m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => apply Safe.unit; norm_num [Q,I,R,S,F,P]
  | prime_pow p e hp he =>
    exact Safe.pp hp (ho.of_dvd_nat (dvd_pow_self _ he.ne')) he
  | coprime x y hx hy hc ix iy =>
    obtain ⟨hxo,hyo⟩ := Nat.odd_mul.mp ho
    exact Safe.mul (by omega) (by omega) hc (ix (by omega) hxo) (iy (by omega) hyo)

theorem Safe.small {m : ℕ} (h : Safe m) (hw : W m ≤ 2) : (86/100:ℚ)*(93/100) ≤ Q m := by
  by_cases h0 : W m = 0
  · linarith only [h.base h0]
  by_cases h1 : W m = 1
  · linarith only [h.single h1]
  exact h.two (by omega)

theorem Safe.medium {m : ℕ} (h : Safe m) (hw : W m ≤ 3) : (86/100:ℚ)^3 ≤ Q m :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans h.coarse

theorem high_structure {k m : ℕ} (ho : Odd m) (ha : a (2^k*m) = (σ 1 (2^k*m):ℤ))
    (hi : 10/3 ≤ I (2^k*m)) :
    k ≤ 2 ∧ k+2 ≤ W m ∧ (2:ℤ)^(k+2) ∣ S (2^k*m) := by
  have hm : 0 < m := by obtain ⟨x,hx⟩ := ho;omega
  have hn : 0 < 2^k*m := by positivity
  have hc := (Nat.coprime_two_left.mpr ho).pow_left k
  obtain ⟨hj,hq⟩ := high_bounds hn ha hi
  rw [(jq_mul hc).1] at hj
  rw [(jq_mul hc).2] at hq
  have hk : k ≤ 2 := by
    by_contra! hk
    have h := mul_le_mul (J_two hk) (J_min hm) (by norm_num)
      (by linarith only [J_two hk])
    linarith only [h,hj]
  have hw : k+2 ≤ W m := by
    by_contra! hw
    have h := safe_odd hm ho
    by_cases hk2 : k=2
    · have hq2 : 98/100 ≤ Q (2^k) := by
        subst k
        rw [Q,I,R_pp Nat.prime_two,S_two]
        norm_num
      have hb := mul_le_mul hq2 (h.medium (by omega)) (by norm_num)
        (by linarith only [hq2])
      linarith only [hb,hq]
    · have hq2 : 784/1000 ≤ Q (2^k) := by
        rcases (by omega : k=0 ∨ k=1) with h0|h0
        · subst k; norm_num [Q,I,R,S,F,P]
        · subst k; rw [Q,I21,R21];norm_num
      have hb := mul_le_mul hq2 (h.small (by omega)) (by norm_num)
        (by linarith only [hq2])
      linarith only [hb,hq]
  refine ⟨hk,hw,?_⟩
  rw [S_mul hc]
  exact dvd_mul_of_dvd_right ((vd Nat.prime_two (s5_pos hm) (k+2)).mpr hw) _

theorem high_numerator {n : ℕ} {y d : ℤ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hi : 10/3 ≤ I n) (hid : d*S n = y*(n:ℤ)) : (4:ℤ) ∣ y := by
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  subst n
  have hs := (high_structure hm ha hi).2.2
  have h : (2:ℤ)^k * 4 ∣ (2:ℤ)^k * (y*m) := by
    have hx := dvd_mul_of_dvd_right hs d
    rw [hid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at hx
    rw [show y*(2^k*(m:ℤ)) = 2^k*(y*m) by ring] at hx
    exact hx
  have hp : (0:ℤ)<2^k := by positivity
  have hh : (4:ℤ) ∣ y*m := (mul_dvd_mul_iff_left hp.ne').mp h
  exact stripN19 ((Nat.coprime_two_left.mpr hm).pow_left 2) hh

theorem high_3 {n : ℕ} {y : ℤ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hy : 10 ≤ y) (hi : 3*S n = y*(n:ℤ)) : (4:ℤ) ∣ y := by
  apply high_numerator hn ha _ hi
  rw [I,div_le_div_iff₀ (by norm_num) (by positivity)]
  have ht : (10:ℤ)*n ≤ 3*S n := by
    rw [hi]
    exact mul_le_mul_of_nonneg_right hy (Int.natCast_nonneg _)
  rw [mul_comm (S n:ℚ)]
  exact_mod_cast ht

theorem thirds_window {n : ℕ} {y : ℤ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hlo : 6 < y) (hhi : y < 12) (hi : 3*S n = y*(n:ℤ)) : y=8 ∨ y=9 := by
  have h7 : y ≠ 7 := by intro h;subst y;exact no_seven_thirds hn ha hi
  by_cases h : 10 ≤ y
  · have h4 := high_3 hn ha h hi
    omega
  · omega

theorem proper_thirds {n : ℕ} {y : ℤ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hlo : 6 < y) (hhi : y < 12) (hred : ¬(3:ℤ) ∣ y)
    (hi : 3*S n = y*(n:ℤ)) : y=8 := by
  rcases thirds_window hn ha hlo hhi hi with h|h
  · exact h
  · subst y;exact (hred (by norm_num)).elim

end IndependentR10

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
#print axioms IndependentR10.cop_not_dvd
#print axioms IndependentR10.S_zero_class
#print axioms IndependentR10.vd
#print axioms IndependentR10.v_mul
#print axioms IndependentR10.line_pp
#print axioms IndependentR10.local_PS
#print axioms IndependentR10.local_FS
#print axioms IndependentR10.local_FP
#print axioms IndependentR10.local_triangle
#print axioms IndependentR10.hit_triangle
#print axioms IndependentR10.cover
#print axioms IndependentR10.paid_eq
#print axioms IndependentR10.paid_bounds
#print axioms IndependentR10.disjoint
#print axioms IndependentR10.account
#print axioms IndependentR10.budget
#print axioms IndependentR10.has_supplier
#print axioms IndependentR10.rainbow
#print axioms IndependentR10.lift_power
#print axioms IndependentR10.S_excess
#print axioms IndependentR10.no_F_excess
#print axioms IndependentR10.p_is_supplier
#print axioms IndependentR10.power_gt
#print axioms IndependentR10.bin_payment
#print axioms IndependentR10.high_terms
#print axioms IndependentR10.choose₃
#print axioms IndependentR10.choose₂
#print axioms IndependentR10.move_tail
#print axioms IndependentR10.congr_1S
#print axioms IndependentR10.charged_expansion
#print axioms IndependentR10.reduced5
#print axioms IndependentR10.reduced3
#print axioms IndependentR10.same_order
#print axioms IndependentR10.no_S_one
#print axioms IndependentR10.normalized_F
#print axioms IndependentR10.stable_F
#print axioms IndependentR10.exceptional_F
#print axioms IndependentR10.active5
#print axioms IndependentR10.congr_1F
#print axioms IndependentR10.uncharged_F
#print axioms IndependentR10.minus_block
#print axioms IndependentR10.one_block
#print axioms IndependentR10.classify3
#print axioms IndependentR10.transfer3
#print axioms IndependentR10.restricted3
#print axioms IndependentR10.poly17
#print axioms IndependentR10.ir_pos
#print axioms IndependentR10.ir_mul
#print axioms IndependentR10.M_prod
#print axioms IndependentR10.hit_rat
#print axioms IndependentR10.hit_upper
#print axioms IndependentR10.R_le
#print axioms IndependentR10.I_min
#print axioms IndependentR10.I_strict
#print axioms IndependentR10.I_growth
#print axioms IndependentR10.I_mono
#print axioms IndependentR10.I3_lower
#print axioms IndependentR10.R_pp
#print axioms IndependentR10.R_lower
#print axioms IndependentR10.M_lower
#print axioms IndependentR10.distant
#print axioms IndependentR10.near7
#print axioms IndependentR10.at3
#print axioms IndependentR10.at5
#print axioms IndependentR10.at11
#print axioms IndependentR10.block_dvd
#print axioms IndependentR10.congr_doubleF
#print axioms IndependentR10.fourth
#print axioms IndependentR10.no_S5
#print axioms IndependentR10.supply5
#print axioms IndependentR10.no_11_eight
#print axioms IndependentR10.need3
#print axioms IndependentR10.force11
#print axioms IndependentR10.odd_gap
#print axioms IndependentR10.outside
#print axioms IndependentR10.prefix_M
#print axioms IndependentR10.odd_impossible
#print axioms IndependentR10.I2
#print axioms IndependentR10.I31
#print axioms IndependentR10.I3_upper
#print axioms IndependentR10.I21
#print axioms IndependentR10.R21
#print axioms IndependentR10.I_two_three
#print axioms IndependentR10.S3_lower
#print axioms IndependentR10.R3_upper
#print axioms IndependentR10.card_two
#print axioms IndependentR10.one_even
#print axioms IndependentR10.two_even
#print axioms IndependentR10.no_seven_thirds
#print axioms IndependentR10.fp5_average
#print axioms IndependentR10.abundancy_square5
#print axioms IndependentR10.jq_mul
#print axioms IndependentR10.J_min
#print axioms IndependentR10.hit_IR
#print axioms IndependentR10.high_bounds
#print axioms IndependentR10.J_two
#print axioms IndependentR10.polyQ₂
#print axioms IndependentR10.polyQ₃
#print axioms IndependentR10.polyQ₁
#print axioms IndependentR10.I_pp₂
#print axioms IndependentR10.Q_pp₂
#print axioms IndependentR10.Q_pp₃
#print axioms IndependentR10.Q_pp₁
#print axioms IndependentR10.Q_far
#print axioms IndependentR10.Safe.unit
#print axioms IndependentR10.W_first
#print axioms IndependentR10.W_first₂
#print axioms IndependentR10.Safe.first
#print axioms IndependentR10.Safe.pp
#print axioms IndependentR10.W_mul
#print axioms IndependentR10.Safe.base
#print axioms IndependentR10.Safe.single
#print axioms IndependentR10.Safe.mul
#print axioms IndependentR10.safe_odd
#print axioms IndependentR10.Safe.small
#print axioms IndependentR10.Safe.medium
#print axioms IndependentR10.high_structure
#print axioms IndependentR10.high_numerator
#print axioms IndependentR10.high_3
#print axioms IndependentR10.thirds_window
#print axioms IndependentR10.proper_thirds

end OeisA245212
