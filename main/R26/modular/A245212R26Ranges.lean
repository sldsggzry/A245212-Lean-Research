import A245212Tips25
import A245212R26Spread
import A245212R26Joint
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


variable {p h k l e:ℕ}

theorem exp26 {d n t:ℕ} (hd:2*d≤t+1) (h:t^d<2^t) (hn:t≤n) : n^d<2^n := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [pow_succ 2,mul_comm (2^n)]
    exact (doubling21 n d (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem Bi26.edge (b:Bi26 p h k l e) (hz:k+1=l) : l<7 ∧ e<32 := by
  obtain ⟨hs,hh⟩:=b.flat hz
  have h0:=b.oddOnly
  rw [hz] at h0
  have hl:=b.lp
  by_cases hg:7≤l
  · have h1:18≤l^2:=(by decide:18≤7^2).trans (Nat.pow_le_pow_left hg 2)
    have h2:2^l≤l^l:=Nat.pow_le_pow_left (by omega) _
    have h3:e+1≤l^l:=(show e+1≤2^l from hh).trans h2
    have h4:l^e≤l^(11+6*l):=by
      apply h0.trans
      calc
        _ ≤ l^2*l^3*(l^l)^2*l^6*(l^l)^4 := by gcongr
        _ = _ := by simp only [←pow_mul,←pow_add];congr 1;ring
    have h5:= (Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h4
    have hl':22+12*l<2^l:=by
      clear * - hg
      induction l, hg using Nat.le_induction with
      | base => decide
      | succ l h ih => rw [pow_succ];omega
    omega
  have h7:l≤5:=by have:=Nat.odd_iff.mp b.odd;omega
  exact ⟨by omega,hh.trans_le (Nat.pow_le_pow_right (by decide) h7)⟩

theorem Bi26.mid (b:Bi26 p h k l e) (hz:l<k+1) : k+1≤2*l ∧ e+1≤l := by
  have he:=b.he
  have hs:=b.spread
  have h1:=Nat.mul_le_mul_left (k+1-l) he
  have h2:=Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)
  have h3:=Nat.odd_iff.mp b.odd
  have h4:=Nat.even_iff.mp b.even
  omega

theorem Bi26.bound (b:Bi26 p h k l e) (hz:l<k+1) (hh:128≤l) :
    e≤14 ∧ l<560 := by
  obtain ⟨h1,h2⟩:=b.mid hz
  have hl:0<l:=by omega
  have hc:2*l≤l^3:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2≤2^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2))
  have hb:k+1+l^2*(e+1)≤2*l^3:=by
    have h0:=Nat.mul_le_mul_left (l^2) h2
    rw [←pow_succ,show 2+1=3 by decide] at h0;omega
  have h3:min (2^(k+1)) (l^e)≤l^15:=by
    apply b.joint.trans
    calc
      _ ≤ 18*(2*l)^2*l^2*l^6*(2*l^3) := by gcongr
      _ = 144*l^13 := by ring
      _ ≤ l^2*l^13 := Nat.mul_le_mul_right _
        ((show 144≤128^2 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^15 := by ring
  have h4:l^15<2^(k+1):=(exp26 (t:=128) (by decide) (by decide) hh).trans_le
    (Nat.pow_le_pow_right (by decide) hz.le)
  have h5:l^e≤l^15:=(min_le_iff.mp h3).resolve_left h4.not_ge
  have h6:=(Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h5
  have he:e≤14:=by have:=Nat.even_iff.mp b.even;omega
  refine ⟨he,?_⟩
  have h7:2^l≤l^61:=by
    refine ((Nat.pow_le_pow_right (by decide:0<2) hz.le).trans b.binary).trans ?_
    calc
      _ ≤ 72*(2*l)^2*15^3*(l^14)^4 := by gcongr;omega
      _ = 972000*l^58 := by ring
      _ ≤ l^3*l^58 := Nat.mul_le_mul_right _
        ((show 972000≤128^3 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^61 := by ring
  by_contra! hu
  exact h7.not_gt (exp26 (t:=560) (by decide) (by decide) hu)

#print axioms exp26
#print axioms Bi26.edge
#print axioms Bi26.mid
#print axioms Bi26.bound
end OeisA245212
