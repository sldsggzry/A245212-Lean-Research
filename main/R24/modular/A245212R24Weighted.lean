import A245212Cascade23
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


def slack24 (n A B C:ℕ) := 2*(C:ℤ)*P n-(A:ℤ)*F n-(B:ℤ)*S n

structure Fit24 (n A B C:ℕ) : Prop where
  pa:0<A
  bc:B≤C
  pc:0<C
  slack:0≤slack24 n A B C

def res24 (s:Finset ℕ) (e:ℕ→ℕ) (x t A B C:ℕ) :=
  (C:ℤ)*t*d22 s e x*∏ i∈s,y22 e i -
  (A:ℤ)*t*k22 s x*∏ i∈s,(w22 e i+1) - (B:ℤ)*c22 s x*∏ i∈s,(y22 e i-1)

def z24 (s:Finset ℕ) (e:ℕ→ℕ) (x t A B C:ℕ) :=
  (A:ℤ)*t*k22 s x*∏ i∈s,u22 e i + (B:ℤ)*c22 s x - (C:ℤ)*t*d22 s e x

def loss24 (y t A B C:ℕ) := 2*(C:ℤ)*P y*t - (A:ℤ)*F y*t - (B:ℤ)*S y

theorem loss24_eq {y z:ℕ} (hc:y.Coprime z) (ht:z.divisors.card=t) :
    (z:ℤ)*loss24 y t A B C =
    (A:ℤ)*F y*(F z-P z)+(B:ℤ)*S y*(S z-z)+slack24 (y*z) A B C:=by
  subst t
  rw [slack24,F_mul hc,S_mul hc,P_mul hc,loss24]
  unfold P
  ring

theorem Block22.res_eq24 (v:Block22 s e x) (t A B C:ℕ) :
    res24 s e x t A B C=(rad22 s:ℤ)*(tot22 s:ℤ)^2*loss24 (size22 s e*x) t A B C:=by
  unfold res24 loss24
  linarith only [congrArg (fun z:ℤ=>(C:ℤ)*t*z) v.lhs, congrArg (fun z:ℤ=>(A:ℤ)*t*z) v.rightF,
    congrArg (fun z:ℤ=>(B:ℤ)*z) v.rightS]

theorem State23.res24_le (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C) :
    0≤res24 s e x (tau22 u e) A B C := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  rw [v.near.res_eq24]
  refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right ?_ (Int.natCast_pos.mpr hz))
  rw [loss24_eq v.cop v.far.tc]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (f5_pos hy).le) (sub_nonneg.mpr (P_le_F hz)))
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (s5_pos hy).le) (sub_nonneg.mpr (sigma_base6 hz)))) h.slack

theorem State23.res24_lt (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    (hh:u.Nonempty ∨ 0<slack24 (num23 s u e x) A B C) :
    0<res24 s e x (tau22 u e) A B C := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  rw [v.near.res_eq24]
  have h4:=v.near.pr;have h5:=v.near.tot_pos
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ (Int.natCast_nonneg (size22 u e)))
  rw [loss24_eq v.cop v.far.tc]
  have h1:=mul_pos (Int.natCast_pos.mpr h.pa) (f5_pos hy)
  have h2:=mul_nonneg (mul_nonneg (Int.natCast_nonneg B) (s5_pos hy).le)
    (sub_nonneg.mpr (sigma_base6 hz))
  rcases hh with hu|hh
  · have h3:=H_pos (show 1<size22 u e by rw [←Nat.nonempty_primeFactors,v.far.primes];exact hu)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h1 h3) h2) h.slack
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h1.le (sub_nonneg.mpr (P_le_F hz))) h2) hh

#print axioms loss24_eq
#print axioms Block22.res_eq24
#print axioms State23.res24_le
#print axioms State23.res24_lt
end OeisA245212
