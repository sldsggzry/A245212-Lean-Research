import A245212Supply19
import A245212R20Projection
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


theorem obstruction20 {n p e x:ℕ} (v:Split17 n p e x) (he:0<e) (ha:a n=(σ 1 n:ℤ)) :
    (p:ℤ)^e∣F x-((p:ℤ)-1)*S x := by
  have hn:0<n:=by rw [v.eq];exact Nat.mul_pos (Nat.pow_pos v.pr.pos) v.pos
  have h1:=equation19 hn ha
  rw [v.s,v.f,v.eq,P_mul (v.cop.pow_left _)] at h1
  have h2:=H_coeff v.pr e
  unfold H at h2
  have h3 : (F x-((p:ℤ)-1)*S x)*H (p^e)=(2*P x-F x-S x)*P (p^e):=by
    unfold H;linarith only [h1,congrArg (fun z:ℤ=>S x*z) h2]
  apply cancel_unit20 v.pr (H_unit20 v.pr he)
  rw [h3,P_pp v.pr]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

#print axioms obstruction20
end OeisA245212
