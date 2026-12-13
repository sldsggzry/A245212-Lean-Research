import A245212Cascade23
import A245212R24Weighted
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


theorem State23.horizon (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    {m:ℤ} (hm:0≤m) (hu:∀ i∈u,m≤ i)
    (hg:m*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    m*res24 s e x (tau22 u e) A B C ≤
    ((u.card:ℤ)+2)*C*tau22 u e*d22 s e x*∏ i∈s,y22 e i := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=loss24_eq (A:=A) (B:=B) (C:=C) v.cop v.far.tc
  have hms:∀ p∈(size22 u e).primeFactors,m≤p:=by rwa [v.far.primes]
  have h2:=mul_le_mul_of_nonneg_left (tailF23 hm hz hms)
    (mul_nonneg (Int.natCast_nonneg A) (f5_pos hy).le)
  have h3:=mul_le_mul_of_nonneg_left (tailS23 hz hms)
    (mul_nonneg (Int.natCast_nonneg B) (s5_pos hy).le)
  rw [v.far.primes] at h2 h3
  have h4:=h.slack
  have h5:m*loss24 (size22 s e*x) (tau22 u e) A B C ≤
      ((u.card:ℤ)+2)*C*2*P (size22 s e*x)*tau22 u e:=by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hz)
    have h6:=mul_nonneg (Int.natCast_nonneg u.card) h4
    unfold num23 at hg h6
    unfold slack24 at hg h6 h1
    rw [P_mul v.cop,F_mul v.cop,S_mul v.cop,
      show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at hg h6 h1
    rw [show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at h2
    linarith only [h2,h3,congrArg (fun z:ℤ=>m*z) h1,hg,h6]
  rw [v.near.res_eq24,mul_assoc (((u.card:ℤ)+2)*C*tau22 u e),v.near.lhs]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0≤(rad22 s:ℤ)*(tot22 s:ℤ)^2 by positivity)]

theorem State23.weightC (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C) :
    (B:ℤ)*c22 s x ≤ (C:ℤ)*tau22 u e*d22 s e x := by
  have hc:B≤C*tau22 u e:=h.bc.trans (Nat.le_mul_of_pos_right _ v.far.tau_pos)
  exact mul_le_mul (by exact_mod_cast hc) v.near.cLe v.near.pc.le (by positivity)

#print axioms State23.horizon
#print axioms State23.weightC
end OeisA245212
