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


namespace IndependentR14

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

def G (e : ℕ) (p : ℤ) : ℤ := ∑ j ∈ Finset.range (e+1), p^j
def W (e : ℕ) (p : ℤ) : ℤ := ∑ j ∈ Finset.range (e+1), p^j*(j+1:ℤ)

theorem local_eval {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^e) = G e p ∧ F (p^e) = W e p := by
  induction e with
  | zero => norm_num [S,F,P,G,W]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp,ih.1,ih.2]
    unfold G W
    rw [Finset.sum_range_succ (n:=e+1),Finset.sum_range_succ (n:=e+1)]
    exact ⟨rfl,rfl⟩

theorem congruent {p x d : ℤ} (h : p ≡ x [ZMOD d]) (e : ℕ) :
    G e p ≡ G e x [ZMOD d] ∧ W e p ≡ W e x [ZMOD d] := by
  constructor
  · rw [Int.modEq_iff_dvd,G,G,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun j _ => Int.modEq_iff_dvd.mp (h.pow j))
  · rw [Int.modEq_iff_dvd,W,W,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun j _ => Int.modEq_iff_dvd.mp ((h.pow j).mul_right _))

def rootChoice (n q u w : ℕ) : ℕ := if total q S n ≤ total q F n then u else w

def target (N n e : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p ∈ n.primeFactors ∧ n.factorization p=e ∧ p ∉ Q)

def badFamily (n : ℕ) (A : Finset ℕ) (u w : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  if q ∈ A then {0,rootChoice n q (u q) (w q)} else {0}

def survivors (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => ∀ q ∈ Q, x%q ∉ B q)

structure Input (n e : ℕ) (Q A : Finset ℕ) (u w : ℕ → ℕ) : Prop where
  prime : ∀ q ∈ Q, q.Prime
  subset : A ⊆ Q
  test : ∀ q ∈ A, Odd q ∧ ¬ q ∣ n ∧ e+1<q
  gs : ∀ q ∈ A, 0 < u q ∧ u q < q ∧ (q:ℤ) ∣ G e (u q)
  fw : ∀ q ∈ A, 0 < w q ∧ w q < q ∧ (q:ℤ) ∣ W e (w q)

variable {N n e : ℕ} {Q A : Finset ℕ} {u w : ℕ → ℕ}

theorem Input.roots (h : Input n e Q A u w) (q : ℕ) (hq : q ∈ A) :
    0 < rootChoice n q (u q) (w q) ∧ rootChoice n q (u q) (w q) < q := by
  unfold rootChoice
  split_ifs
  · exact ⟨(h.gs q hq).1,(h.gs q hq).2.1⟩
  · exact ⟨(h.fw q hq).1,(h.fw q hq).2.1⟩

theorem Input.sizes (h : Input n e Q A u w) (q : ℕ) (_hq : q ∈ Q) :
    (badFamily n A u w q).card = if q ∈ A then 2 else 1 := by
  by_cases ha : q ∈ A
  · have hv := (h.roots q ha).1.ne
    simp [badFamily,ha,hv]
  · simp [badFamily,ha]

theorem Input.valid (h : Input n e Q A u w) (q : ℕ) (hq : q ∈ Q) :
    badFamily n A u w q ⊆ Finset.range q := by
  intro x hx
  rw [Finset.mem_range]
  unfold badFamily at hx
  split_ifs at hx with ha
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (h.prime q hq).pos
    · exact (h.roots q ha).2
  · rw [Finset.mem_singleton.mp hx]
    exact (h.prime q hq).pos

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

def numberOfResidues (A : Finset ℕ) (q : ℕ) : ℕ := if q ∈ A then 2 else 1
def localVolume (A T : Finset ℕ) : ℕ := ∏ q ∈ T, numberOfResidues A q

theorem volume_eq (h : Input n e Q A u w) {T : Finset ℕ} (ht : T ⊆ Q) :
    volume (badFamily n A u w) T = localVolume A T :=
  Finset.prod_congr rfl (fun q hq => h.sizes q (ht hq))

theorem finite_root_sieve {k : ℕ} (h : Input n e Q A u w)
    (hk : Even k) (N : ℕ) :
    (period Q:ℤ) * (survivors N Q (badFamily n A u w)).card ≤
      (N:ℤ) * ((↑(∏ q ∈ Q, (q - numberOfResidues A q)):ℤ) +
        ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * localVolume A T)) +
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1),
        ∑ T ∈ Q.powersetCard j, (localVolume A T:ℤ) := by
  have hv : Valid Q (badFamily n A u w) := ⟨h.prime,h.valid⟩
  have hs := pure_sieve hv hk N
  have hp : (∏ q ∈ Q, (q - (badFamily n A u w q).card)) =
            ∏ q ∈ Q, (q - numberOfResidues A q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [h.sizes q hq,numberOfResidues]
  have hm : (∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume (badFamily n A u w) T)) =
      ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * localVolume A T) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [volume_eq h (Finset.mem_powersetCard.mp ht).1]
  have hl (j : ℕ) : layer (badFamily n A u w) Q j =
      ∑ T ∈ Q.powersetCard j, (localVolume A T:ℤ) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [volume_eq h (Finset.mem_powersetCard.mp ht).1]
  simp_rw [hp,hm,hl] at hs
  exact hs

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

def localRate (A : Finset ℕ) (q : ℕ) : ℚ := (numberOfResidues A q:ℚ)/q
def density (Q A : Finset ℕ) : ℚ := ∏ q ∈ Q, (1-localRate A q)
def loadSum (Q A : Finset ℕ) : ℚ := ∑ q ∈ Q, localRate A q

theorem res_le_two (A : Finset ℕ) (q : ℕ) : numberOfResidues A q ≤ 2 := by
  unfold numberOfResidues
  split_ifs <;> omega

theorem density_scale (hq : ∀ q ∈ Q, q.Prime) (A : Finset ℕ) :
    (period Q:ℚ) * density Q A = (↑(∏ q ∈ Q, (q-numberOfResidues A q)):ℚ) := by
  unfold period density
  rw [Nat.cast_prod, Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (hq p hp).ne_zero
  rw [Nat.cast_sub ((res_le_two A p).trans (hq p hp).two_le),localRate,
    mul_sub,mul_one,mul_div_cancel₀ _ hp']

theorem symm_scale (hq : ∀ q ∈ Q, q.Prime) (A : Finset ℕ) (j : ℕ) :
    (period Q:ℚ)*symmSum Q (localRate A) j =
      ∑ T ∈ Q.powersetCard j, (period (Q \ T):ℚ) * localVolume A T := by
  rw [symmSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T ht
  have hh := (Finset.mem_powersetCard.mp ht).1
  have hv : 0 < period T := Finset.prod_pos (fun q hq' => (hq q (hh hq')).pos)
  have hm : period Q = period (Q \ T)*period T := (Finset.prod_sdiff hh).symm
  have hr : (∏ q ∈ T, localRate A q) = (localVolume A T:ℚ) / period T := by
    simp only [localRate,Finset.prod_div_distrib,localVolume,period,Nat.cast_prod]
  rw [hr,hm,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hv.ne')]

theorem rounding_bound {z k : ℕ} (hQ : Q.card ≤ z) (hz : 0 < z) (A : Finset ℕ) :
    (∑ j ∈ Finset.range (k+1), ∑ T ∈ Q.powersetCard j, (localVolume A T:ℚ))
      ≤ (k+1:ℚ)*(2*z:ℚ)^k := by
  have h₁ : (∑ q ∈ Q, (numberOfResidues A q:ℚ)) ≤ 2*(z:ℚ) := by
    have h₂ := Finset.sum_le_sum (s:=Q) (f:=fun q => (numberOfResidues A q:ℚ))
      (g:=fun _ => (2:ℚ)) (fun q _ => by exact_mod_cast res_le_two A q)
    rw [Finset.sum_const,nsmul_eq_mul] at h₂
    linarith only [h₂,show (Q.card:ℚ) ≤ z by exact_mod_cast hQ]
  have h₂ : (1:ℚ) ≤ 2*z := by
    exact_mod_cast (show 1 ≤ 2*z by omega)
  calc
    _ ≤ ∑ _j ∈ Finset.range (k+1), (2*z:ℚ)^k := by
      apply Finset.sum_le_sum
      intro j hj
      let f := fun q => (numberOfResidues A q:ℚ)
      have h₃ : (∑ T ∈ Q.powersetCard j, (localVolume A T:ℚ)) = symmSum Q f j := by
        simp only [symmSum,f,localVolume,Nat.cast_prod]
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
def upper (N z k : ℕ) (Q A : Finset ℕ) : ℚ :=
  (N:ℚ)*(density Q A + loadSum Q A ^ (k+1) / ((k+1).factorial:ℚ)) +
  (k+1:ℚ)*(2*z:ℚ)^k

theorem sieve_bound {k z : ℕ} (h : Input n e Q A u w)
    (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z) (N : ℕ) :
    ((survivors N Q (badFamily n A u w)).card:ℚ) ≤ upper N z k Q A := by
  have hs := (Int.cast_le (R:=ℚ)).mpr (finite_root_sieve h hk N)
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sum] at hs
  rw [← density_scale h.prime A,← symm_scale h.prime A (k+1)] at hs
  have hp : (0:ℚ) < period Q := by
    exact_mod_cast (show 0 < period Q from Finset.prod_pos (fun q hq => (h.prime q hq).pos))
  have hv : symmSum Q (localRate A) (k+1) ≤
      loadSum Q A ^ (k+1) / ((k+1).factorial:ℚ) := by
    apply (le_div_iff₀ (show (0:ℚ)<(k+1).factorial by exact_mod_cast Nat.factorial_pos _)).mpr
    rw [mul_comm]
    exact symm_bound _ (fun _ _ => div_nonneg (by positivity) (by positivity)) _
  have he := rounding_bound (k:=k) hQ hz A
  unfold upper
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs,mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (Nat.cast_nonneg N)),
    mul_le_mul_of_nonneg_left he hp.le]

def band (n e X : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => n.factorization p=e ∧ X≤p ∧ p<2*X)


def loss (n q : ℕ) := min (total q S n) (total q P n)
def exceptions (N n e q u w : ℕ) (Q : Finset ℕ) :=
  (target N n e Q).filter fun p => p%q = rootChoice n q u w
def charge (n : ℕ) (A : Finset ℕ) := ∑ q ∈ A, loss n q

theorem precise {n q : ℕ} (hn : 0<n) (hq : q.Prime) (ho : Odd q)
    (hd : ¬q∣n) :
    loss n q + already q n = min ((σ 1 n).factorization q) (n.divisors.card.factorization q) := by
  obtain ⟨_,hs,ht⟩ := account hq ho hn
  have ht' : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  rw [v,S,Int.natAbs_natCast] at hs
  rw [P,v_mul q (by positivity) (by positivity),v,v,Int.natAbs_natCast,Int.natAbs_natCast,
      Nat.factorization_eq_zero_of_not_dvd hd,zero_add] at ht
  unfold loss
  omega

theorem exact_count {q n : ℕ} {t : Finset ℕ} {X : ℕ → ℤ}
    (hq : q.Prime) (hsub : t ⊆ n.primeFactors)
    (hpay : ∀ p ∈ t, ¬ (q:ℤ) ∣ P (p^n.factorization p))
    (hpay' : ∀ p ∈ t, (q:ℤ) ∣ X (p^n.factorization p))
    (hpos : ∀ p ∈ t, 0 < X (p^n.factorization p)) :
    t.card ≤ total q X n := by
  unfold total SupportSum19
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [show t.card=∑ _x ∈ t, (1:ℕ) by simp]
  apply Finset.sum_le_sum
  intro p hp
  have ht : v q (P (p^n.factorization p))=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rw [← Int.natCast_dvd]; exact hpay p hp)
  have h : 1 ≤ v q (X (p^n.factorization p)) :=
    (vd hq (hpos p hp) 1).mp (by simpa using hpay' p hp)
  simpa [rem,paid,ht] using h

theorem ex_bound {q : ℕ} (hn : 0<n) (ha : a n = (σ 1 n:ℤ))
    (h : Input n e Q A u w) (hq : q ∈ A) :
    (exceptions N n e q (u q) (w q) Q).card ≤ loss n q := by
  let t := exceptions N n e q (u q) (w q) Q
  have hp := h.prime q (h.subset hq)
  obtain ⟨ho,hnd,he⟩ := h.test q hq
  have hsub : t ⊆ n.primeFactors := by
    intro p h'
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2.1
  have hex : ∀ p ∈ t, n.factorization p=e := by
    intro p h'
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2.2.1
  have hpay : ∀ p ∈ t, ¬ (q:ℤ) ∣ P (p^n.factorization p) := by
    intro p h'
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hsub h')
    rw [hex p h',P_pp hpr]
    intro he'
    have hd' : q ∣ p^e*(e+1) := by exact_mod_cast he'
    rcases hp.dvd_mul.mp hd' with h₁|h₂
    · exact hnd ((hp.dvd_of_dvd_pow h₁).trans hd)
    · exact he.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h₂)
  have hcon : ∀ p ∈ t, (p:ℤ) ≡ rootChoice n q (u q) (w q) [ZMOD q] := by
    intro p h'
    have hh := (Finset.mem_filter.mp h').2
    exact Int.natCast_modEq_iff.mpr (hh.trans (Nat.mod_eq_of_lt (h.roots q hq).2).symm)
  have ht := budget hp ho hn ha
  unfold Triangle at ht
  unfold loss
  by_cases hsf : total q S n ≤ total q F n
  · have hS : t.card ≤ total q S n := by
      apply exact_count hp hsub hpay
      · intro p h'
        have hh := hcon p h'
        rw [rootChoice,if_pos hsf] at hh
        rw [hex p h',(local_eval (Nat.mem_primeFactors.mp (hsub h')).1 e).1]
        exact (congruent hh e).1.dvd_iff.mpr (h.gs q hq).2.2
      · exact fun p h' => s5_pos (Nat.pow_pos (Nat.mem_primeFactors.mp (hsub h')).1.pos)
    exact hS.trans (by omega)
  · have hF : t.card ≤ total q F n := by
      apply exact_count hp hsub hpay
      · intro p h'
        have hh := hcon p h'
        rw [rootChoice,if_neg hsf] at hh
        rw [hex p h',(local_eval (Nat.mem_primeFactors.mp (hsub h')).1 e).2]
        exact (congruent hh e).2.dvd_iff.mpr (h.fw q hq).2.2
      · exact fun p h' => f5_pos (Nat.pow_pos (Nat.mem_primeFactors.mp (hsub h')).1.pos)
    exact hF.trans (by omega)

theorem sift_refund (hn : 0<n) (ha : a n = (σ 1 n:ℤ)) (h : Input n e Q A u w) (N : ℕ) :
    (target N n e Q).card ≤ (survivors N Q (badFamily n A u w)).card + charge n A := by
  let t := fun q => exceptions N n e q (u q) (w q) Q
  have hsub : target N n e Q ⊆ survivors N Q (badFamily n A u w) ∪ A.biUnion t := by
    intro p hp
    obtain ⟨hN,hp',_,hnq⟩ := Finset.mem_filter.mp hp
    by_cases hd : p ∈ A.biUnion t
    · exact Finset.mem_union_right _ hd
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hN,?_⟩
    intro q hq
    have hu : ¬p%q=0 := by
      intro hz
      have heq := ((Nat.mem_primeFactors.mp hp').1.dvd_iff_eq (h.prime q hq).ne_one).mp
        (Nat.dvd_of_mod_eq_zero hz)
      exact hnq (heq.symm ▸ hq)
    unfold badFamily
    split
    case isTrue hq' =>
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hu,fun hz => hd (Finset.mem_biUnion.mpr ⟨q,hq',Finset.mem_filter.mpr ⟨hp,hz⟩⟩)⟩
    case isFalse hq' => simpa using hu
  have hb : (A.biUnion t).card ≤ charge n A := by
    exact (Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun q hq => ex_bound hn ha h hq)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hb _))

theorem sieve_refund {k z : ℕ} (hn : 0<n) (ha : a n = (σ 1 n:ℤ))
    (h : Input n e Q A u w) (hk : Even k) (hz : 0<z) (hQ : Q.card ≤ z) (N : ℕ) :
    ((target N n e Q).card:ℚ) ≤ upper N z k Q A + (charge n A:ℚ) := by
  apply le_trans _ (add_le_add (sieve_bound h hk hz hQ N) (le_refl (charge n A:ℚ)))
  exact_mod_cast sift_refund hn ha h N

theorem sieve_band {k z X : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (h : Input n e Q A u w) (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z)
    (hx : 0 < X) (ht : ∀ q ∈ Q, q < X) :
    (∑ p ∈ band n e X, 1/(p:ℚ)) ≤ (upper (2*X) z k Q A + (charge n A:ℚ)) / (X:ℚ) := by
  have hs : band n e X ⊆ target (2*X) n e Q := by
    intro p hp
    obtain ⟨hp,he,hx,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂,hp,he,fun hq => (ht p hq).not_ge hx⟩
  have hx' : (0:ℚ) < X := by exact_mod_cast hx
  calc
    _ ≤ ∑ _p ∈ band n e X, 1/(X:ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hx'
      exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
    _ = ((band n e X).card:ℚ) / X := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hx'.le
      exact le_trans (by exact_mod_cast Finset.card_le_card hs) (sieve_refund hn ha h hk hz hQ (2*X))


theorem charge_poly {n z d : ℕ} {A : Finset ℕ} (ha : A.card ≤ z)
    (hz : ∀ q ∈ A, q ≤ z) (h : ∀ q ∈ A, loss n q ≤ q^d) :
    charge n A ≤ z^(d+1) := by
  have h₁ : charge n A ≤ A.card • z^d :=
    Finset.sum_le_card_nsmul A (loss n) _ fun q hq =>
      (h q hq).trans (Nat.pow_le_pow_left (hz q hq) d)
  rw [smul_eq_mul] at h₁
  rw [pow_succ',mul_comm]
  exact h₁.trans (by rw [mul_comm];exact Nat.mul_le_mul_left _ ha)

theorem external_cost {q n y s : ℕ} (hn : 0<n) (hy : 0<y) (hs : 0<s)
    (hi : s*σ 1 n=y*n) (hq : q.Prime) (ho : Odd q) (hd : ¬q∣n) (hsn : s∣n) :
    loss n q + already q n = min (y.factorization q) (n.divisors.card.factorization q) := by
  have hσ : 0<σ 1 n := by exact_mod_cast s5_pos hn
  have h := congrArg (fun x : ℕ => x.factorization q) hi
  simp only [Nat.factorization_mul hs.ne' hσ.ne',Nat.factorization_mul hy.ne' hn.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,
    Nat.factorization_eq_zero_of_not_dvd (show ¬q∣s from fun h => hd (h.trans hsn)),
    zero_add,add_zero] at h
  rw [precise hn hq ho hd,h]

def loose (n q : ℕ) := n.primeFactors.filter fun p =>
    q ∣ n.factorization p+1 ∧ ¬(q:ℤ) ∣ S (p^n.factorization p)

theorem loose_exact {n q : ℕ} (hq : q.Prime) (hd : ¬q∣n) :
    total q P n = ∑ p ∈ loose n q, (n.factorization p+1).factorization q := by
  unfold total SupportSum19 loose
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp',hpn,_⟩ := Nat.mem_primeFactors.mp hp
  have hh : ¬ q ∣ p^n.factorization p := fun h => hd ((hq.dvd_of_dvd_pow h).trans hpn)
  have hv : v q (P (p^n.factorization p)) = (n.factorization p+1).factorization q := by
    rw [P_pp hp',← Nat.cast_add_one,← Nat.cast_pow,← Nat.cast_mul,v,Int.natAbs_natCast,
      Nat.factorization_mul (pow_ne_zero _ hp'.ne_zero) (Nat.succ_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hh,zero_add]
  dsimp only
  rw [rem,paid,hv]
  by_cases hs : (q:ℤ) ∣ S (p^n.factorization p)
  · simp [hs]
  by_cases he : q ∣ n.factorization p+1
  · simp [hs,he]
  · simp [hs,he,Nat.factorization_eq_zero_of_not_dvd he]

theorem concentration_price {n q b d : ℕ} (hq : q.Prime) (hd : ¬q∣n)
    (hlarge : b*d < loss n q) :
    b < (loose n q).card ∨
      ∃ p ∈ loose n q, q^(d+1) ∣ n.factorization p+1 := by
  by_cases hb : b < (loose n q).card
  · exact Or.inl hb
  right
  by_contra! h
  have ht : total q P n ≤ b*d := by
    rw [loose_exact hq hd]
    apply le_trans (Finset.sum_le_card_nsmul _ _ d ?_)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro p hp
      have hh := h p hp
      rw [hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)] at hh
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hh)
  unfold loss at hlarge
  omega

theorem extreme {q n j : ℕ} (hq : q.Prime) (hd : ¬q∣n)
    (hlarge : q^(2*j) < loss n q) :
    q^j < (loose n q).card ∨
      ∃ p ∈ loose n q, q^(q^j+1) ∣ n.factorization p+1 := by
  apply concentration_price hq hd
  rwa [← pow_add,← two_mul]

end IndependentR14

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
#print axioms IndependentR14.cop_not_dvd
#print axioms IndependentR14.S_zero_class
#print axioms IndependentR14.vd
#print axioms IndependentR14.v_mul
#print axioms IndependentR14.line_pp
#print axioms IndependentR14.local_PS
#print axioms IndependentR14.local_FS
#print axioms IndependentR14.local_FP
#print axioms IndependentR14.local_triangle
#print axioms IndependentR14.hit_triangle
#print axioms IndependentR14.cover
#print axioms IndependentR14.paid_eq
#print axioms IndependentR14.paid_bounds
#print axioms IndependentR14.disjoint
#print axioms IndependentR14.account
#print axioms IndependentR14.budget
#print axioms IndependentR14.local_eval
#print axioms IndependentR14.congruent
#print axioms IndependentR14.Input.roots
#print axioms IndependentR14.Input.sizes
#print axioms IndependentR14.Input.valid
#print axioms IndependentR14.Valid.restrict
#print axioms IndependentR14.Valid.pos
#print axioms IndependentR14.divides
#print axioms IndependentR14.joint_mem
#print axioms IndependentR14.crt_count
#print axioms IndependentR14.joint_complete
#print axioms IndependentR14.joint_mono
#print axioms IndependentR14.joint_error
#print axioms IndependentR14.moment_count
#print axioms IndependentR14.alt_succ
#print axioms IndependentR14.alt_zero
#print axioms IndependentR14.alt_bounds
#print axioms IndependentR14.survivor_count
#print axioms IndependentR14.trunc_bounds
#print axioms IndependentR14.survivor_complete
#print axioms IndependentR14.complete_joint
#print axioms IndependentR14.joint_scaled
#print axioms IndependentR14.moment_error
#print axioms IndependentR14.trunc_error
#print axioms IndependentR14.pure_sieve
#print axioms IndependentR14.volume_eq
#print axioms IndependentR14.finite_root_sieve
#print axioms IndependentR14.symm_insert
#print axioms IndependentR14.tangent_pow
#print axioms IndependentR14.symm_bound
#print axioms IndependentR14.res_le_two
#print axioms IndependentR14.density_scale
#print axioms IndependentR14.symm_scale
#print axioms IndependentR14.rounding_bound
#print axioms IndependentR14.sieve_bound
#print axioms IndependentR14.precise
#print axioms IndependentR14.exact_count
#print axioms IndependentR14.ex_bound
#print axioms IndependentR14.sift_refund
#print axioms IndependentR14.sieve_refund
#print axioms IndependentR14.sieve_band
#print axioms IndependentR14.charge_poly
#print axioms IndependentR14.external_cost
#print axioms IndependentR14.loose_exact
#print axioms IndependentR14.concentration_price
#print axioms IndependentR14.extreme

end OeisA245212
