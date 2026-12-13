import A245212Radical22
import A245212R23State
import A245212R23Far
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


def gap23 (y t:ℕ) := 2*P y*t - F y*t - S y
def res23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*d22 s e x*∏ i∈s,y22 e i -
  (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1) - c22 s x*∏ i∈s,(y22 e i-1)

def z23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*k22 s x*∏ i∈s,u22 e i + c22 s x - (t:ℤ)*d22 s e x

theorem gap_eq23 {y z:ℕ} (hy:0<y) (hz:0<z) (hc:y.Coprime z)
    (ha:a (y*z)=(σ 1 (y*z):ℤ)) (ht:z.divisors.card=t) :
    (z:ℤ)*gap23 y t=F y*(F z-P z)+S y*(S z-z) := by
  have h:=equation19 (Nat.mul_pos hy hz) ha
  rw [F_mul hc,S_mul hc,P_mul hc] at h
  subst t;unfold gap23 P at *
  linarith only [h]

theorem Block22.resEq (v:Block22 s e x) (t:ℕ) :
    res23 s e x t=(rad22 s:ℤ)*(tot22 s:ℤ)^2*gap23 (size22 s e*x) t:=by
  unfold res23 gap23
  linarith only [congrArg (fun z:ℤ=>(t:ℤ)*z) v.lhs,
    congrArg (fun z:ℤ=>(t:ℤ)*z) v.rightF,v.rightS]

theorem State23.res (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) :
    0≤res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  rw [v.near.resEq]
  refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right ?_ (Int.natCast_pos.mpr hz))
  rw [h1]
  exact add_nonneg (mul_nonneg (f5_pos hy).le (sub_nonneg.mpr (P_le_F hz)))
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.strict (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hu:u.Nonempty) : 0<res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have h2:1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have h3:=H_pos h2
  rw [v.near.resEq]
  have h4:=v.near.pr
  have h5:=v.near.tot_pos
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ (Int.natCast_nonneg (size22 u e)))
  rw [h1]
  exact add_pos_of_pos_of_nonneg (mul_pos (f5_pos hy) h3)
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.far_bound (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    {M:ℤ} (hM:0≤M) (hm:∀ p∈u,M≤p) :
    M*res23 s e x (tau22 u e) ≤
      (u.card:ℤ)*tau22 u e*d22 s e x*∏ i∈s,y22 e i := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have hms:∀ p∈(size22 u e).primeFactors,M≤p:=by rwa [v.far.primes]
  have h2:=mul_le_mul_of_nonneg_left (tailF23 hM hz hms) (f5_pos hy).le
  have h3:=mul_le_mul_of_nonneg_left (tailS23 hz hms) (s5_pos hy).le
  rw [v.far.primes] at h2 h3
  have h4:=equation19 v.pos ha
  rw [num23,P_mul v.cop,F_mul v.cop,S_mul v.cop,
    show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at h4
  have h5:M*gap23 (size22 s e*x) (tau22 u e) ≤
      (u.card:ℤ)*2*P (size22 s e*x)*tau22 u e:=by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hz)
    linarith only [h2,h3,congrArg (fun z:ℤ=>M*z) h1,congrArg (fun z:ℤ=>(u.card:ℤ)*z) h4]
  rw [v.near.resEq,mul_assoc ((u.card:ℤ)*tau22 u e),v.near.lhs]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0≤(rad22 s:ℤ)*(tot22 s:ℤ)^2 by positivity)]

#print axioms gap_eq23
#print axioms Block22.resEq
#print axioms State23.res
#print axioms State23.strict
#print axioms State23.far_bound
end OeisA245212
