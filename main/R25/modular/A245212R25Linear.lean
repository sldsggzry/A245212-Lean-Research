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


variable {p e x t:ℕ}

def Y25 (p e:ℕ) : ℤ := (p:ℤ)^(e+1)
def J25 (p e:ℕ) : ℤ := b22 p*((e:ℤ)+1)-1
def E25 (p e x t:ℕ) := gap23 (p^e*x) t

theorem Resonance23.linear25 (v:Resonance23 p (e+1) t x) :
    b22 p^2*F (p^e*x)=(Y25 p e*J25 p e+1)*F x ∧
    b22 p*S (p^e*x)=(Y25 p e-1)*S x := by
  rw [F_mul (v.cop.pow_left e),S_mul (v.cop.pow_left e),←mul_assoc,←mul_assoc (b22 p)]
  unfold Y25 J25 b22
  rw [F_exact21 v.pr,S_geom v.pr]
  exact ⟨rfl,rfl⟩

theorem Resonance23.const25 (v:Resonance23 p (e+1) t x) :
    b22 p^2*E25 p e x t=b22 p*S x-(t:ℤ)*F x := by
  obtain ⟨h1,h2⟩:=v.linear25
  have h3:=v.eq
  push_cast at h3
  have h4:=congrArg (fun z:ℤ=>(p:ℤ)^e*z) h3
  have hf:=congrArg (fun z:ℤ=>(t:ℤ)*z) h1
  have hs:=congrArg (fun z:ℤ=>b22 p*z) h2
  unfold Y25 at hf hs
  unfold J25 at hf
  rw [pow_succ (p:ℤ) e] at hf hs
  unfold E25 gap23
  rw [P_mul (v.cop.pow_left e),P_pp v.pr]
  linarith only [h4,hf,hs]

theorem Resonance23.est25 (v:Resonance23 p (e+1) t x) :
    0<E25 p e x t ∧ b22 p*E25 p e x t<S x ∧ E25 p e x t<S x := by
  have he:=v.const25
  have hp:=v.bp
  have h1:=pos_of_mul_pos_right (he.trans_gt (sub_pos.mpr v.slope)) (sq_nonneg (b22 p))
  have h2:b22 p*E25 p e x t<S x:=by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he,mul_pos (show 0<(t:ℤ) by have:=v.far;omega) (f5_pos v.xpos)]
  exact ⟨h1,h2,(le_mul_of_one_le_left h1.le (by omega)).trans_lt h2⟩

theorem Resonance23.floor25 (v:Resonance23 p (e+1) t x) :
    Y25 p e*S x ≤ F (p^e*x) ∧ S x ≤ S (p^e*x) := by
  rw [F_mul (v.cop.pow_left e),S_mul (v.cop.pow_left e)]
  have hpos:=Nat.pow_pos v.pr.pos (n:=e)
  have hw:=P_le_F hpos
  rw [P_pp v.pr] at hw
  have h1:Y25 p e≤F (p^e):=by
    rw [Y25,pow_succ]
    exact (mul_le_mul_of_nonneg_left (by have:=v.large24;omega) (by positivity)).trans hw
  exact ⟨mul_le_mul h1 (fs5 v.xpos) (s5_pos v.xpos).le (f5_pos hpos).le,
     le_mul_of_one_le_left (s5_pos v.xpos).le (show 1≤S (p^e) by have:=s5_pos hpos;omega)⟩

#print axioms Resonance23.linear25
#print axioms Resonance23.const25
#print axioms Resonance23.est25
#print axioms Resonance23.floor25
end OeisA245212
