import A245212Denominator18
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

structure Six19 (m : ℕ) extends Hit18 6 m where
  sm : 127*S m=160*(m:ℤ)

theorem Six19.ival {m : ℕ} (h : Six19 m) : i17 m=160/127 := by
  have hc : Covered18 6 m 160:=⟨h.toHit18,by norm_num [M18];exact h.sm⟩
  simpa [M18] using hc.val

theorem Six19.rmax {m u : ℕ} (h : Six19 m) (hu : 0<u) (v : ℕ) :
    r17 u v m<(896/769)^u/(160/127)^v := by
  have hh:=h.toHit18.ratio hu v
  rw [h.ival,f17_pp Nat.prime_two,F_two] at hh
  norm_num at hh;exact hh

theorem Six19.formula {m : ℕ} (h : Six19 m) :
    769*F m=(896*(m.divisors.card:ℤ)-160)*m := by
  have hh:=h.toHit18.line
  norm_num [M18,E18,H,P] at hh
  linarith only [hh,h.sm]

theorem Six19.keepS {m : ℕ} (h : Six19 m) : ¬(64:ℤ)∣S m := by
  have ho:=Nat.odd_iff.mp h.odd
  have hh:=h.sm
  omega

theorem Six19.keepF {m : ℕ} (h : Six19 m) : ¬(64:ℤ)∣F m := by
  have ho:=Nat.odd_iff.mp h.odd
  have hh:=h.formula
  ring_nf at hh
  omega

theorem Six19.no3 {m : ℕ} (h : Six19 m) : ¬3∣m := by
  intro hd;have :=h.toHit18.pmin ep3 hd;omega

theorem Six19.no3S {m : ℕ} (h : Six19 m) : ¬(3:ℤ)∣S m := by
  have hs:=h.sm; have hn:=h.no3;omega

theorem Six19.no3F {m : ℕ} (h : Six19 m) (ht : 3∣m.divisors.card) : ¬(3:ℤ)∣F m := by
  have hn:=h.no3
  have hh:=h.formula
  obtain ⟨a,ha⟩:=ht
  rw [ha] at hh;push_cast at hh;ring_nf at hh
  omega

theorem Six19.no5 {m : ℕ} (h : Six19 m) : ¬5∣m := by
  intro hd
  obtain ⟨b,t,ht⟩:=split17 h.toHit18.pos ep5
  have hb:=ht.powpos hd
  rcases (show b=1 ∨ b=2 ∨ 3≤b by omega) with rfl|rfl|h3
  · exact h.no3S ((show (3:ℤ)∣S (5^1) by rw [ep5_1.1];decide).trans ht.left.sd)
  · have hs:=h.sm
    rw [ht.s,ep5_2.1] at hs
    obtain ⟨b,y,hy⟩:=split17 ht.pos ep31
    have h1:=hy.powpos (ht.from_prime ep31 (by decide) (by omega))
    have hi:=(twomin17 ht hy le_rfl h1).trans_eq h.ival
    rw [i17_pp,i17_pp,ep5_2.1,ep31_1.1] at hi;norm_num at hi
  · have hh:=h.toHit18.fm
    have hx : 1≤f17 t:=by
      rw [f17,one_le_div (by exact_mod_cast p5_pos ht.pos)]
      exact_mod_cast P_le_F ht.pos
    have hf : f17 (5^3)≤f17 m:=by
      rw [ht.eq,f17_mul (ht.cop.pow_left _)]
      exact (f17_mono ep5 h3).trans (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep5.pos)).le hx)
    have hu:=(mul_le_mul_of_nonneg_left hf (f17_pos (by decide : 0<2^6)).le).trans_lt hh
    rw [f17_pp Nat.prime_two,f17_pp ep5,ep5_3.2,F_two] at hu;norm_num at hu

theorem Six19.p7 {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) : 7≤p := by
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hd)
  have h2:=hp.two_le
  have h3 : p≠3:=by rintro rfl;exact h.no3 hd
  have h5 : p≠5:=by rintro rfl;exact h.no5 hd
  omega

theorem Six19.has127 {m : ℕ} (h : Six19 m) : 127∣m := by have :=h.sm;omega

theorem Six19.no11sq {m : ℕ} (h : Six19 m) : ¬Part17 m (11^2) := by
  rintro ⟨t,ht,he⟩
  have hs:=h.sm
  have hp : Nat.Prime 11:=by decide
  have hs11 : S (11^2)=133:=by
    rw [S_step hp 1,pponeS17 hp];norm_num
  rw [he,S_mul ht,hs11] at hs
  have ht' : 0<t:=by have:=h.toHit18.pos;norm_num at he;omega
  obtain ⟨a,x,hx⟩:=split17 ht' ep7
  have ha:=hx.powpos (by norm_num at he;omega)
  have hp' : Nat.Prime 19:=by decide
  obtain ⟨b,y,hy⟩:=split17 hx.pos hp'
  have hb:=hy.powpos (hx.from_prime hp' (by decide) (by norm_num at he;omega))
  have hlow:=twomin17 hx hy ha hb
  have hi:=h.ival
  rw [he,i17_mul ht,i17_pp,hs11] at hi
  rw [i17_pp,i17_pp,ep7_1.1,pponeS17 hp'] at hlow
  norm_num at hi hlow;linarith

theorem Six19.first {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hx : Part17 m (p^1)) :
    p%3=1 ∧ ¬3∣m.divisors.card := by
  have h3 : ¬3∣p:=fun ht=>h.no3 (ht.trans (hx.pd (by decide)))
  have hs : ¬(3:ℤ)∣S (p^1):=fun ht=>h.no3S (ht.trans hx.sd)
  rw [pponeS17 hp] at hs
  have h1 : p%3=1:=by omega
  refine ⟨h1,?_⟩
  intro hd
  exact h.no3F hd ((show (3:ℤ)∣F (p^1) by rw [pponeF17 hp];exact ⟨2*((p:ℤ)/3)+1,by omega⟩).trans hx.fd)

theorem Six19.second {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hx : Part17 m (p^2)) :
    17≤p ∧ p≠19 := by
  have hl:=h.p7 hp (hx.pd (by decide))
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have hs : ¬(3:ℤ)∣S (p^2):=fun ht=>h.no3S (ht.trans hx.sd)
  rw [S_step hp 1,pponeS17 hp] at hs
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have h11 : p≠11:=by rintro rfl;exact h.no11sq hx
  have h15 : p≠15:=by rintro rfl;exact (by decide : ¬Nat.Prime 15) hp
  constructor
  · by_contra! h0
    rcases (show p=7 ∨ p=13 by omega) with rfl|rfl <;> norm_num at hs
  · rintro rfl;norm_num at hs
#print axioms Six19.ival
#print axioms Six19.rmax
#print axioms Six19.formula
#print axioms Six19.keepS
#print axioms Six19.keepF
#print axioms Six19.no3
#print axioms Six19.no3S
#print axioms Six19.no3F
#print axioms Six19.no5
#print axioms Six19.p7
#print axioms Six19.has127
#print axioms Six19.no11sq
#print axioms Six19.first
#print axioms Six19.second
end OeisA245212
