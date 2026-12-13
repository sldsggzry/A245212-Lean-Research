import A245212Tips25
import A245212R26Scale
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

#print axioms Resonance23.use26
end OeisA245212
