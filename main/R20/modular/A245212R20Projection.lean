import A245212Supply19
import A245212R20Period
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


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

#print axioms raw20
#print axioms projection20
#print axioms cancel_unit20
#print axioms H_unit20
#print axioms residue20
#print axioms residue_short20
#print axioms Quiet20.obstruction
end OeisA245212
