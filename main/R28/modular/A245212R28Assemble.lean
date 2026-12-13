import A245212Quartet26
import A245212R28Limits
import A245212R28SE
import A245212R28Certified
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

theorem Trio28.visit (v:Trio28 p l r i j k) : visit28 p l r=true := by
  obtain ⟨hp,hl,hr⟩:=v.codes
  obtain ⟨x,hx,hxp⟩:=read28 p hp
  obtain ⟨y,hy,hyl⟩:=read28 l hl
  obtain ⟨z,hz,hzr⟩:=read28 r hr
  have hc:=certified28
  unfold grid28 at hc
  rw [hxp,hyl,hzr]
  have hc1:=band26_sound hc hx
  have hc2:=band26_sound hc1 hy
  have hc3:=band26_sound hc2 hz
  exact hc3

theorem noBeq28 {a b:ℕ} (h:a≠b) : Nat.beq a b=false:=by
  cases he:Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.beq_eq.mp he)).elim

theorem Trio28.impossible (v:Trio28 p l r i j k) : False := by
  have hv:=v.visit
  rw [visit28,noBeq28 v.pl,noBeq28 v.pr,noBeq28 v.lr,
    show Nat.ble (p*l*r) (2*mass28 p l r)=false by
      cases h:Nat.ble (p*l*r) (2*mass28 p l r) with
      | false => rfl
      | true => exact (v.critical.not_ge (Nat.le_of_ble_eq_true h)).elim] at hv
  change band26 (fun a=>line28 p l r (a+1)) (first28 p l r)=true at hv
  have hi:=band26_sound hv (show i-1<first28 p l r by have:=v.firstOK;omega)
  rw [show i-1+1=i by have:=v.i0;omega,line28,Bool.and_eq_true] at hi
  obtain ⟨hd,hw⟩:=hi
  have hn:top28 p l r i ≠ sub28 p l r i:=by
    intro he
    rw [Nat.beq_eq.mpr he] at hd
    contradiction
  have hh:=v.secondOK hn
  have hij:=v.ij
  have hleaf:=band26_sound hw (show j-i<second28 p l r i+1-i by omega)
  rw [Nat.add_sub_of_le hij] at hleaf
  exact v.leaf hleaf

#print axioms Trio28.visit
#print axioms noBeq28
#print axioms Trio28.impossible
end OeisA245212
