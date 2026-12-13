import A245212Supply19
import A245212R20Grid
import A245212R20Axis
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

#print axioms decline20
#print axioms Grid20.up
#print axioms Grid20.diagonal
#print axioms Grid20.sameFirst
#print axioms Grid20.tilt
#print axioms Grid20.wing
end OeisA245212
