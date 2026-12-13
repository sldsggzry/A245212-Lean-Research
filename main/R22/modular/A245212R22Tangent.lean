import A245212Box21
import A245212R22Identity
import A245212R22Rise
import A245212R22Force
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.tangent (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) (hz:z22 s e x=0) :
    ∑ i∈s,gain22 s e x i≤0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf v.pk.le
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  have h3:=v.cancel ha
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain22 s e x i=k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain22 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,h3,h4]

#print axioms Block22.tangent
end OeisA245212
