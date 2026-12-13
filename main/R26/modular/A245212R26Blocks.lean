import A245212Tips25
import A245212R26ScaleUse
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


structure Bi26 (p h k l e:ℕ) : Prop where
  v:Resonance23 p h 2 (2^k*l^e)
  pr:l.Prime
  odd:Odd l
  hk:0<k
  he:2≤e
  even:Even e

variable {p h k l e:ℕ}

def X26 (k:ℕ) : ℤ := 2^(k+1)
def I26 (l e:ℕ) : ℤ := (l:ℤ)*(((l:ℤ)-1)*((e:ℤ)+1)-1)
def A26 (k:ℕ) : ℤ := k*X26 k+1

theorem Bi26.lp (b:Bi26 p h k l e) : 3≤l:=by
  have:=b.pr.two_le
  have:=Nat.odd_iff.mp b.odd
  omega

theorem Bi26.pos (b:Bi26 p h k l e) : 0<l^e:=Nat.pow_pos b.pr.pos

theorem Bi26.split (b:Bi26 p h k l e) :
    2*P (2^k*l^e)=((k:ℤ)+1)*((e:ℤ)+1)*X26 k*l^e ∧
    F (2^k*l^e)=A26 k*F (l^e) ∧
    S (2^k*l^e)=(X26 k-1)*S (l^e) := by
  have hc:=(Nat.coprime_two_left.mpr (b.odd.pow (n:=e))).pow_left k
  rw [P_mul hc,F_mul hc,S_mul hc,P_pp Nat.prime_two,P_pp b.pr,F_two,S_two]
  unfold A26 X26;push_cast
  exact ⟨by rw [pow_succ (2:ℤ) k];ring,by ring,rfl⟩

theorem Bi26.regular (b:Bi26 p h k l e) :
    ((l:ℤ)-1)^2*F (l^e)=I26 l e*l^e+1 ∧
    ((l:ℤ)-1)*S (l^e)=(l:ℤ)*l^e-1 ∧
    F (l^e)-S (l^e)=l*H (l^e) := by
  exact ⟨(F_exact21 b.pr e).trans (by rw [pow_succ,I26];ring),
    (S_geom b.pr e).trans (by rw [pow_succ];ring),L_pp b.pr e⟩

theorem Bi26.digit (b:Bi26 p h k l e) :
    ((l:ℤ)-1)*l*H (l^e)=((e:ℤ)*(l-1)-1)*S (l^e)+(e+1:ℤ) := by
  have h1:=b.regular.2.1
  have h2:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h2 ⊢
  linarith only [congrArg (fun z:ℤ=>(e+1:ℤ)*z) h1,h2,
    congrArg (fun z:ℤ=>(l:ℤ)*z) h2]

theorem Bi26.positive (b:Bi26 p h k l e) : 0<H (l^e) := by
  have hl:=b.lp
  have h0:=mul_le_mul (show (2:ℤ)≤e by have:=b.he;omega)
    (show (2:ℤ)≤(l:ℤ)-1 by omega) (by omega) (by omega)
  have h1:=mul_pos (show 0<(e:ℤ)*(l-1)-1 by omega) (s5_pos b.pos)
  have h2:=b.digit
  exact pos_of_mul_pos_right (show 0<((l:ℤ)-1)*l*H (l^e) by omega) (by
    exact mul_nonneg (by omega) (by omega))

theorem Bi26.cross (b:Bi26 p h k l e) :
    S (2^k*l^e)-u23 (2^k*l^e)=(((k:ℤ)+1-l)*X26 k+l)*H (l^e) := by
  obtain ⟨h1,h2,h3⟩:=b.split
  have h4:=b.regular.2.2
  unfold H at *
  rw [P_pp b.pr] at h4 ⊢
  unfold u23
  rw [h1,h2,h3]
  unfold A26
  linarith only [h4,congrArg (fun z:ℤ=>X26 k*z) h4]

theorem Bi26.short (b:Bi26 p h k l e) : (l:ℤ)<X26 k := by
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

theorem Bi26.start (b:Bi26 p h k l e) : l≤k+1 := by
  have h0:=b.v.low.1
  rw [all_divisors b.v.xpos,mul_assoc] at h0
  have h1:0<S (2^k*l^e)-u23 (2^k*l^e):=sub_pos.mpr h0
  rw [b.cross] at h1
  have h2:=pos_of_mul_pos_left h1 b.positive.le
  by_contra! hh
  have h3:=mul_le_mul_of_nonneg_right (show (k:ℤ)+1-l≤-1 by omega)
    (show 0≤X26 k by unfold X26;positivity)
  linarith only [h2,h3,b.short]

#print axioms Bi26.lp
#print axioms Bi26.pos
#print axioms Bi26.split
#print axioms Bi26.regular
#print axioms Bi26.digit
#print axioms Bi26.positive
#print axioms Bi26.cross
#print axioms Bi26.short
#print axioms Bi26.start
end OeisA245212
