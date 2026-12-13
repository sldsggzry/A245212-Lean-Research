import A245212Radical22
import A245212R23Core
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

#print axioms Resonance23.U
#print axioms Resonance23.yDiv
#print axioms Resonance23.algebra
end OeisA245212
