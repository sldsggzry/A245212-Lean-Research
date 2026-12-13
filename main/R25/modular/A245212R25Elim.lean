import A245212Hybrid24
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


/-- Clear the square tail with the auxiliary integer L, rather than
estimating q by the height of every other prime-power block. -/
theorem affine_elimination25 {Y J y E F₀ S₀ A B q:ℤ}
    (hY:0<Y) (hy:0<y) (hE:0<E) (hF:0<F₀) (hA:0<A) (hB:0<B) (hq:0<q)
    (h0:y^2*E=y*S₀-3*F₀) (h1:y^2*A=(Y*J+1)*F₀) (h2:y*B=(Y-1)*S₀)
    (h3:q^2*E=A*(2*q+1)+B*(q+1)) :
    Y≤2*E*y*S₀ ∧ q*E≤2*A+B+E := by
  let L:=q*E-(2*A+B)
  have h4:q*L=A+B:=by unfold L;linarith only [h3]
  have hl:0<L:=pos_of_mul_pos_right (h4.trans_gt (add_pos hA hB)) hq.le
  have hle:L<E:=by
    apply lt_of_mul_lt_mul_left _ hq.le
    have hw:q*E=L+(2*A+B):=by unfold L;ring
    linarith only [h4,hw,hA,hl]
  refine ⟨?_,by unfold L at hle;omega⟩
  let c:=2*F₀-y*S₀
  let d:=F₀-y*S₀
  let R:=L*c+y^2*L^2-E*d
  let M:=E*(J*F₀+y*S₀)-L*(2*J*F₀+y*S₀)
  have h5:E*(A+B)=L*(2*A+B)+L^2:=by
    rw [←h4];unfold L;ring
  have h6:M*Y=R:=by
    unfold M R c d
    linarith only [congrArg (fun z:ℤ=>y^2*z) h5,
       congrArg (fun z:ℤ=>(E-2*L)*z) h1,congrArg (fun z:ℤ=>(E-L)*y*z) h2]
  have h7:c<0:=by
    unfold c;linarith only [h0,hF,mul_pos (sq_pos_of_pos hy) hE]
  have h8:0<R:=by
    have ha:=mul_lt_mul_of_neg_right hle h7
    have hcd:d<c:=by unfold d c;omega
    have hb:=mul_lt_mul_of_pos_left hcd hE
    unfold R;linarith only [ha,hb,mul_nonneg (sq_nonneg y) (sq_nonneg L)]
  have h9:1≤M:=by have:=pos_of_mul_pos_left (h6.trans_gt h8) hY.le;omega
  refine ((le_mul_of_one_le_left hY.le h9).trans_eq h6).trans ?_
  have h10:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hle.le 2) (sq_nonneg y)
  have h11:=mul_neg_of_pos_of_neg hl h7
  unfold R d
  linarith only [h11,h10,congrArg (fun z:ℤ=>E*z) h0,mul_pos hE hF]

#print axioms affine_elimination25
end OeisA245212
