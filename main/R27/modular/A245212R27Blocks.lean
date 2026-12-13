import A245212Quartet26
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


structure Duo27 (p h t k l e:ℕ) : Prop where
  v:Resonance23 p h t (2^k*l^e)
  pr:l.Prime
  odd:Odd l
  hk:0<k
  he:0<e

variable {p h t k l e:ℕ}

theorem Resonance23.lower27 {x:ℕ} (v:Resonance23 p h t x) :
    2*u23 x<S x := by
  have h2:=v.values.2.1
  rw [all_divisors v.xpos,mul_assoc] at h2
  change (t:ℤ)*u23 x<S x at h2
  exact (mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by have:=v.far;omega) v.U.1.le).trans_lt h2

theorem Duo27.lp (b:Duo27 p h t k l e) : 3≤l:=by
  have:=b.pr.two_le
  have:=Nat.odd_iff.mp b.odd
  omega

theorem Duo27.pos (b:Duo27 p h t k l e) : 0<l^e:=Nat.pow_pos b.pr.pos

theorem Duo27.split (b:Duo27 p h t k l e) :
    2*P (2^k*l^e)=((k:ℤ)+1)*((e:ℤ)+1)*X26 k*l^e ∧
    F (2^k*l^e)=A26 k*F (l^e) ∧
    S (2^k*l^e)=(X26 k-1)*S (l^e) := by
  have hc:=(Nat.coprime_two_left.mpr (b.odd.pow (n:=e))).pow_left k
  rw [P_mul hc,F_mul hc,S_mul hc,P_pp Nat.prime_two,P_pp b.pr,F_two,S_two]
  unfold A26 X26;push_cast
  exact ⟨by rw [pow_succ (2:ℤ) k];ring,by ring,rfl⟩

theorem Duo27.regular (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)^2*F (l^e)=I26 l e*l^e+1 ∧
    ((l:ℤ)-1)*S (l^e)=(l:ℤ)*l^e-1 ∧
    F (l^e)-S (l^e)=l*H (l^e) := by
  exact ⟨(F_exact21 b.pr e).trans (by rw [pow_succ,I26];ring),
    (S_geom b.pr e).trans (by rw [pow_succ];ring),L_pp b.pr e⟩

theorem Duo27.digit (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)*l*H (l^e)=((e:ℤ)*(l-1)-1)*S (l^e)+(e+1:ℤ) := by
  have h1:=b.regular.2.1
  have h2:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h2 ⊢
  linarith only [congrArg (fun z:ℤ=>(e+1:ℤ)*z) h1,h2,
    congrArg (fun z:ℤ=>(l:ℤ)*z) h2]

theorem Duo27.positive (b:Duo27 p h t k l e) : 0<H (l^e) := by
  obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero b.he.ne'
  rw [H,hd,F_step b.pr,add_sub_cancel_right]
  exact f5_pos (Nat.pow_pos b.pr.pos)

theorem Duo27.cross (b:Duo27 p h t k l e) :
    S (2^k*l^e)-u23 (2^k*l^e)=(((k:ℤ)+1-l)*X26 k+l)*H (l^e) := by
  obtain ⟨h1,h2,h3⟩:=b.split
  have h4:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h4 ⊢
  unfold u23
  rw [h1,h2,h3]
  unfold A26
  linarith only [h4,congrArg (fun z:ℤ=>X26 k*z) h4]

theorem Duo27.short (b:Duo27 p h t k l e) : (l:ℤ)<X26 k := by
  have ha:=b.v.abundant
  rw [b.split.2.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at ha
  have hu:(2:ℤ)*↑(2:ℕ)^k=X26 k:=by unfold X26;push_cast;rw [pow_succ];ring
  rw [←mul_assoc,hu] at ha
  have hr:=b.regular.2.1
  have h1:=mul_lt_mul_of_pos_left ha (show 0<(l:ℤ)-1 by have:=b.lp;omega)
  have h2:=congrArg (fun z:ℤ=>(X26 k-1)*z) hr
  have hw:1≤X26 k:=one_le_pow₀ (by decide)
  apply lt_of_mul_lt_mul_right _ (show 0≤(l:ℤ)^e by positivity)
  linarith only [h1,h2,hw]

theorem Duo27.start (b:Duo27 p h t k l e) : l≤k+1 := by
  have h0:=b.v.low.1
  rw [all_divisors b.v.xpos,mul_assoc] at h0
  have h1:0<S (2^k*l^e)-u23 (2^k*l^e):=sub_pos.mpr h0
  rw [b.cross] at h1
  have h2:=pos_of_mul_pos_left h1 b.positive.le
  by_contra! hh
  have h3:=mul_le_mul_of_nonneg_right (show (k:ℤ)+1-l≤-1 by omega)
    (show 0≤X26 k by unfold X26;positivity)
  linarith only [h2,h3,b.short]

#print axioms Resonance23.lower27
#print axioms Duo27.lp
#print axioms Duo27.pos
#print axioms Duo27.split
#print axioms Duo27.regular
#print axioms Duo27.digit
#print axioms Duo27.positive
#print axioms Duo27.cross
#print axioms Duo27.short
#print axioms Duo27.start
end OeisA245212
