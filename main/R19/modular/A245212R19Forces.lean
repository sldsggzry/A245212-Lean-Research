import A245212Denominator18
import A245212R19Priority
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

theorem Six19.no25 {m : ℕ} (h : Six19 m) : ¬(25:ℤ)∣160*(m:ℤ):=by
  intro hd
  have hm : (25:ℕ)∣160*m:=by exact_mod_cast hd
  have hh : 5∣32*m:=by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<5)).mp
    rw [←Nat.mul_assoc];exact hm
  exact h.no5 ((ep5.dvd_mul.mp hh).resolve_left (by decide))

theorem Six19.no11high {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    ¬Part17 m (11^4) := by
  intro hx
  obtain ⟨t,hc,ht⟩:=h.force19 h7
  obtain ⟨x,ha,hx⟩:=hx.remove19 (by decide) (by decide) ht
  have hp : Nat.Prime 11:=by decide
  have hp' : Nat.Prime 19:=by decide
  have hs11 : S (11^4)=16105:=by
    rw [S_step hp 3,S_step hp 2,S_step hp 1,pponeS17 hp];norm_num
  have hh : (25:ℤ)∣S m:=by
    rw [ht,S_mul hc,pponeS17 hp',hx,S_mul ha,hs11,←mul_assoc]
    exact dvd_mul_of_dvd_left (by norm_num) _
  exact h.no25 (by rw [←h.sm];exact dvd_mul_of_dvd_right hh _)

theorem Six19.tau {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    ¬25∣m.divisors.card := by
  rintro ⟨x,hx⟩
  have h37:=h.force37 h7
  have hp : Nat.Prime 37:=by decide
  have hf : (25:ℤ)∣F m:=(by rw [pponeF17 hp];norm_num : (25:ℤ)∣F (37^1)).trans h37.fd
  apply h.no25
  have hx' : (25:ℤ)∣(m.divisors.card:ℤ):=by exact_mod_cast (⟨x,hx⟩ : 25∣m.divisors.card)
  have hd:=dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx' 896) (m:ℤ))
    (dvd_mul_of_dvd_right hf 769)
  rw [h.formula,show (896:ℤ)*m.divisors.card*m-(896*(m.divisors.card:ℤ)-160)*m=160*m by ring] at hd
  exact hd

theorem Six19.not5exp {m p : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) (hp : p.Prime)
    (hx : Part17 m (p^5)) : False :=
  (h.first (by decide : Nat.Prime 19) (h.force19 h7)).2 ((by decide : 3∣5+1).trans (hx.td hp))
#print axioms Six19.no25
#print axioms Six19.no11high
#print axioms Six19.tau
#print axioms Six19.not5exp
end OeisA245212
