import A245212Quartet26
import A245212R27Blocks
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


variable {p h t k l e:ℕ}

theorem Duo27.nums (b:Duo27 p h t k l e) :
    (numF26 l e k:ℤ)=((l:ℤ)-1)^2*F (2^k*l^e) ∧
    (numS26 l e k:ℤ)=((l:ℤ)-1)^2*S (2^k*l^e) ∧
    (numT26 l e k:ℤ)=((l:ℤ)-1)^2*(2*P (2^k*l^e)) := by
  have hl:=b.pr.one_le
  have hl':1≤(l-1)*(e+1):=Nat.mul_pos (Nat.sub_pos_of_lt b.pr.one_lt) (Nat.succ_pos e)
  have hh:1≤2^(k+1):=Nat.pow_pos (by decide)
  have h0:1≤l*l^e:=Nat.mul_pos b.pr.pos b.pos
  obtain ⟨hP,hF,hS⟩:=b.split
  obtain ⟨hi,hs,_⟩:=b.regular
  unfold A26 at hF
  unfold X26 at hP hF hS
  unfold I26 at hi
  unfold numF26 numS26 numT26
  push_cast [Nat.cast_sub hl',Nat.cast_sub hl,Nat.cast_sub hh,Nat.cast_sub h0]
  rw [hP,hF,hS]
  refine ⟨?_,?_,by ring⟩
  · linarith only [congrArg (fun z:ℤ=>((k:ℤ)*2^(k+1)+1)*z) hi]
  · linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(2^(k+1)-1)*z) hs]


theorem Resonance23.gate27 {x:ℕ} (v:Resonance23 p h t x) :
    2*u23 x<S x ∧ 2*delta23 p x<S x ∧
    ∃ w:ℕ, 0<w ∧ b22 p*S x-t*F x=t*b22 p*delta23 p x*w := by
  obtain ⟨w,d,hw,hd,h1,h2,_,_,_,h3⟩:=v.algebra
  have h4:=le_mul_of_one_le_left (mul_pos v.bp (Int.natCast_pos.mpr hd)).le
    (show 1≤(w:ℤ) by omega)
  have h5:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by have:=v.far;omega) v.U.2.le
  refine ⟨v.lower27,by linarith only [h2,h3,h4,h5],w,hw,?_⟩
  apply mul_left_cancel₀ (Int.natCast_pos.mpr v.pr.pos).ne'
  have h6:=v.gap
  rw [h1,Nat.cast_mul] at h6
  have h7:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
  rw [h7];linarith only [h6]

#print axioms Duo27.nums
#print axioms Resonance23.gate27
end OeisA245212
