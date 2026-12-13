import A245212Cascade23
import A245212R24Forbid
import A245212R24Scale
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.nozero24 (v:State23 s u e x)
    (h:Fit24 (num23 s u e x) A B C) (ht:Strict24 (num23 s u e x) A B C)
    (hw:s.Nonempty ∨ u.Nonempty) :
    z24 s e x (tau22 u e) A B C≠0:=by
  intro hz
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    have hh:=v.res24_lt h (Or.inl (hw.resolve_left (by simp)))
    simp only [res24,z24,prod_empty,mul_one] at hz hh
    linarith only [hz,hh]
  have r:=v.near
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=r.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf (mul_nonneg
    (show 0≤(A:ℤ)*tau22 u e by positivity) r.pk.le)
  have h2:=mul_le_mul_of_nonneg_left hl (mul_nonneg (Int.natCast_nonneg B) r.pc.le)
  have h3:=v.res24_le h
  have h6:=v.rise24 hs ht hz
  unfold res24 at h3
  unfold z24 at hz
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  rw [h5] at h1
  linarith only [h1,h2,h3,h4,h6]

def potential24 (L C x:ℕ) (s:Finset ℕ) := L*C*x*(tot22 s)^2

def breach24 (s u:Finset ℕ) (e:ℕ→ℕ) (V:ℕ) :=
  (∃ p∈s,p^(e p+1)≤V) ∨ (∃ p∈u,p≤V)

theorem State23.step24 (v:State23 s u e x)
    (h:Fit24 (num23 s u e x) A B C) (ht:Strict24 (num23 s u e x) A B C)
    (hw:s.Nonempty ∨ u.Nonempty) {L:ℕ}
    (hc:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    (hg:((potential24 L C x s:ℤ)+1)*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    breach24 s u e (potential24 L C x s) := by
  unfold breach24
  by_contra! hb
  obtain ⟨hl,hr⟩:=hb
  let m:=potential24 L C x s+1
  have hy:∀ i∈s,(m:ℤ)≤y22 e i:=by
    intro i hi
    unfold y22
    exact_mod_cast (show m≤ i^(e i+1) from hl i hi)
  have hu:∀ i∈u,(m:ℤ)≤ i:=by
    intro i hi
    exact_mod_cast (show m≤ i from hr i hi)
  have hgm:(m:ℤ)*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x):=by
    simpa [m] using hg
  have hh:=v.floor24 h (v.nozero24 h ht hw) (Int.natCast_nonneg m) hy hu hgm
  rw [v.near.d] at hh
  have hh':m≤(s.card+u.card+2)*C*tau22 u e*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    :=by exact_mod_cast hh
  rw [v.tau] at hc
  have hw:=Nat.mul_le_mul_right (C*x*(tot22 s)^2) hc
  unfold m potential24 at hh'
  linarith only [hh',hw]

#print axioms State23.nozero24
#print axioms State23.step24
end OeisA245212
