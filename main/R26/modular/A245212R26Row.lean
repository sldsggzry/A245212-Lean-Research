import A245212Tips25
import A245212R26Probe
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


theorem band26_sound {f:ℕ→Bool} {n j:ℕ} (hb:band26 f n=true) (hj:j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [band26,Bool.and_eq_true] at hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hn
    · exact hb.1
    · exact ih hb.2 hn

theorem cover26 {i j n:ℕ} (hc:area26 i n=true) (hl:i≤j) (hu:j< i+n) :
    plane26 (2*j+3)=true := by
  have hh:plane26 (2*(i+(j-i))+3)=true:=band26_sound (f:=fun u=>plane26 (2*(i+u)+3)) hc (by omega:j-i<n)
  rwa [Nat.add_sub_of_le hl] at hh

theorem row26_sound {G C T U y:ℕ} (hr:row26 G C T=true)
    (hU:U=T-G) (h0:0<U) (h1:2*U<C) (h2:G<y*U) (h3:2*(y*U-G)<C)
    (h4:y∣2*G) (h5:2*y*(y*U-G)∣y*C-2*G) : False := by
  have hlo:G/U<y:=(Nat.div_lt_iff_lt_mul h0).mpr h2
  have hhi:y≤(2*G+C)/(2*U):=(Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_left_comm];omega)
  have hb:Nat.ble C (2*U)=false:=by
    cases hbc:Nat.ble C (2*U) with
    | false => rfl
    | true => exact (h1.not_ge (Nat.le_of_ble_eq_true hbc)).elim
  unfold row26 at hr
  dsimp only at hr
  rw [←hU,hb,show Nat.beq U 0=false by
    cases he:Nat.beq U 0 with
    | false => rfl
    | true => exact (h0.ne' (Nat.beq_eq.mp he)).elim] at hr
  change band26 (fun a=>test26 G C U (G/U+1+a)) ((2*G+C)/(2*U)-G/U)=true at hr
  have ht:=band26_sound hr (show y-(G/U+1)<(2*G+C)/(2*U)-G/U by omega)
  rw [Nat.add_sub_of_le (by omega:G/U+1≤y),test26,
    show Nat.beq (Nat.mod (2*G) y) 0=true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h4),
    show Nat.beq (Nat.mod (y*C-2*G) (2*y*(y*U-G))) 0=true from
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h5)] at ht
  contradiction

#print axioms band26_sound
#print axioms cover26
#print axioms row26_sound
end OeisA245212
