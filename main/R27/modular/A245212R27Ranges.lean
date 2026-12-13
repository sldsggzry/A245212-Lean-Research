import A245212Quartet26
import A245212R27Spread
import A245212R27Joint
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

theorem Duo27.edge (b:Duo27 p h t k l e) (hz:k+1=l) : l<7 ∧ e<32 := by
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

theorem Duo27.mid (b:Duo27 p h t k l e) (hz:l<k+1) : k+1≤2*l ∧ e+1≤2*l := by
  have he:=b.he
  have hs:=b.spread
  have h1:=Nat.mul_le_mul_left (k+1-l) he
  have h2:=Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)
  have h3:=Nat.odd_iff.mp b.odd

  omega

theorem Duo27.bound (b:Duo27 p h t k l e) (hz:l<k+1) (hh:128≤l) :
    e≤15 ∧ l<608 := by
  obtain ⟨h1,h2⟩:=b.mid hz
  have hl:0<l:=by omega
  have hc:2*l≤l^3:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2≤2^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2))
  have hb:k+1+l^2*(e+1)≤3*l^3:=by
    linarith only [h1,hc,Nat.mul_le_mul_left (l^2) h2]
  have h3:min (2^(k+1)) (l^e)≤l^15:=by
    apply b.joint.trans
    calc
      _ ≤ 18*(2*l)^2*(2*l)^2*l^6*(3*l^3) := by gcongr
      _ = 864*l^13 := by ring
      _ ≤ l^2*l^13 := Nat.mul_le_mul_right _
        ((show 864≤128^2 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^15 := by ring
  have h4:l^15<2^(k+1):=(exp26 (t:=128) (by decide) (by decide) hh).trans_le
    (Nat.pow_le_pow_right (by decide) hz.le)
  have h5:l^e≤l^15:=(min_le_iff.mp h3).resolve_left h4.not_ge
  have h6:=(Nat.pow_le_pow_iff_right (show 1<l by omega)).mp h5
  refine ⟨h6,?_⟩
  have h7:2^l≤l^65:=by
    refine ((Nat.pow_le_pow_right (by decide:0<2) hz.le).trans b.binary).trans ?_
    calc
      _ ≤ 72*(2*l)^2*16^3*(l^15)^4 := by gcongr;omega
      _ = 1179648*l^62 := by ring
      _ ≤ l^3*l^62 := Nat.mul_le_mul_right _
        ((show 1179648≤128^3 by decide).trans (Nat.pow_le_pow_left hh _))
      _ = l^65 := by ring
  by_contra! hu
  exact h7.not_gt (exp26 (t:=608) (by decide) (by decide) hu)

theorem Duo27.filter (b:Duo27 p h t k l e) :
    2^l≤288*l^2*(e+1)^3*(l^e)^4 := by
  have h0:k+1≤2*l:=by
    rcases eq_or_lt_of_le b.start with he|he
    · omega
    · exact (b.mid he).1
  refine ((Nat.pow_le_pow_right (by decide:0<2) b.start).trans b.binary).trans ?_
  calc
    _ ≤ 72*(2*l)^2*(e+1)^3*(l^e)^4 := by gcongr
    _ = _ := by ring

#print axioms Duo27.edge
#print axioms Duo27.mid
#print axioms Duo27.bound
#print axioms Duo27.filter
end OeisA245212
