import A245212Quartet26
import A245212R28Bounds
import A245212R28Formulas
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


variable {p l r i j k:ℕ}

theorem Trio28.firstOK (v:Trio28 p l r i j k) : i+1≤first28 p l r := by
  have hu:0<mass28 p l r:=Nat.mul_pos (Nat.sub_pos_of_lt v.hp.one_lt)
    (Nat.mul_pos (Nat.sub_pos_of_lt v.hl.one_lt) (Nat.sub_pos_of_lt v.hr.one_lt))
  unfold first28
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt v.critical) hu)).mpr
  have hd:=(Nat.cast_sub v.critical.le (R:=ℤ))
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Nat.cast_mul,hd]
  simp only [mass28,Nat.cast_mul,Nat.cast_add,Nat.cast_one,castb28 v.hp,castb28 v.hl,castb28 v.hr]
  simpa [mul_assoc] using v.first

theorem Trio28.raw (v:Trio28 p l r i j k) :
    (top28 p l r i:ℤ)=Top28 p l r i ∧ (sub28 p l r i:ℤ)=Sub28 p l r i := by
  simp only [top28,sub28,Nat.cast_mul,cf28 v.hp,cp28 v.hp,castb28 v.hl,castb28 v.hr,
    Top28,Sub28,Nat.cast_ofNat]
  constructor <;> trivial

theorem Trio28.secondOK (v:Trio28 p l r i j k) (hn:top28 p l r i≠sub28 p l r i) :
    j+1≤second28 p l r i := by
  unfold second28
  dsimp only
  by_cases hs:top28 p l r i≤sub28 p l r i
  · rw [if_pos (Nat.ble_eq.mpr hs)]
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (lt_of_le_of_ne hs hn))).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_sub hs]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,v.raw.1,v.raw.2,castb28 v.hl,
      castb28 v.hr,Nat.cast_ofNat]
    have h0:Top28 p l r i≤Sub28 p l r i:=by rw [←v.raw.1,←v.raw.2];exact_mod_cast hs
    exact v.other h0
  · rw [if_neg (fun hh=>hs (Nat.le_of_ble_eq_true hh))]
    have hh:=lt_of_not_ge hs
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt hh)
      (Nat.mul_pos (Nat.sub_pos_of_lt v.hl.one_lt) (Nat.sub_pos_of_lt v.hr.one_lt)))).mpr
    apply Int.ofNat_le.mp
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hh.le,v.raw.1,v.raw.2,
      castb28 v.hl,castb28 v.hr]
    simpa [mul_assoc] using v.second

#print axioms Trio28.firstOK
#print axioms Trio28.raw
#print axioms Trio28.secondOK
end OeisA245212
