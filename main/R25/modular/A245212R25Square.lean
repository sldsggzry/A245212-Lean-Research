import A245212Hybrid24
import A245212R25Tip
import A245212R25Elim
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


variable {p e x q:ℕ}

theorem Tip25.eliminate (w:Tip25 p e x q 1) :
    Y25 p e≤2*E25 p e x 3*b22 p*S x ∧
    (q:ℤ)*E25 p e x 3≤6*P (p^e*x) := by
  have h0:=w.v.const25
  norm_num at h0
  have h:=w.tail
  have h1:F (q^1)=2*q+1:=by
    rw [show 1=0+1 by decide,F_step w.hq 0,P_pp w.hq]
    norm_num [show F 1=1 by norm_num [F,P]];ring
  have h2:S (q^1)=(q:ℤ)+1:=by
    rw [show 1=0+1 by decide,S_step w.hq 0]
    norm_num [show S 1=1 by simp [S]];ring
  rw [h1,h2] at h
  have hx:0<p^e*x:=by have:=w.pos;omega
  have hY:0<Y25 p e:=pow_pos (Int.natCast_pos.mpr w.v.pr.pos) _
  have he:0<E25 p e x 3:=w.v.est25.1
  obtain ⟨hy,hq⟩:=affine_elimination25 hY w.v.bp he (f5_pos w.v.xpos)
    (f5_pos hx) (s5_pos hx) (Int.natCast_pos.mpr w.hq.pos)
    h0 w.v.linear25.1 w.v.linear25.2 h
  refine ⟨hy,?_⟩
  have hb:E25 p e x 3<S (p^e*x):=w.v.est25.2.2.trans_le w.v.floor25.2
  have hw:F (p^e*x)≤2*P (p^e*x):=by
    unfold E25 gap23 at he
    norm_num at he
    linarith only [he,s5_pos hx]
  linarith only [hq,hb,hw,S_le_P (p^e*x)]

theorem Tip25.square (w:Tip25 p e x q 1) :
    p^(e+1)≤32*x^2 ∧ q≤48*(e+1)*x.divisors.card*x^2 := by
  obtain ⟨h1,h2⟩:=w.eliminate
  obtain ⟨he,hb,_⟩:=w.v.est25
  have hs:=w.v.values.2.2.1
  have hf:=s5_pos w.v.xpos
  have hp:=Int.natCast_pos.mpr w.v.pr.pos
  have h3:Y25 p e≤2*(S x)^2:=by
    linarith only [h1,mul_le_mul_of_nonneg_right hb.le hf.le]
  constructor
  · have h4:Y25 p e≤32*(x:ℤ)^2:=by
      linarith only [h3,pow_le_pow_left₀ hf.le hs.le 2]
    unfold Y25 at h4
    exact_mod_cast h4
  have h5:(p:ℤ)^e≤8*E25 p e x 3*x:=by
    apply le_of_mul_le_mul_right _ hp
    rw [Y25,pow_succ,b22] at h1
    have hh:=mul_le_mul_of_nonneg_left hs.le (mul_pos he hp).le
    linarith only [h1,hh,mul_pos he hf]
  have hh:=(mul_le_mul_of_nonneg_right h5
     (show 0≤((e:ℤ)+1)*P x by have:=p5_pos w.v.xpos;positivity))
  rw [P_mul (w.v.cop.pow_left e),P_pp w.v.pr] at h2
  have hq:(q:ℤ)≤48*((e:ℤ)+1)*x.divisors.card*(x:ℤ)^2:=by
    apply le_of_mul_le_mul_right _ he
    unfold P at h2 hh
    linarith only [h2,hh]
  exact_mod_cast hq

#print axioms Tip25.eliminate
#print axioms Tip25.square
end OeisA245212
