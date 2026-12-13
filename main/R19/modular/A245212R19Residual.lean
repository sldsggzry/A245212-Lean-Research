import A245212Denominator18
import A245212R19Transfer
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

theorem Six19.fiveT {m : ℕ} (h : Six19 m) : 5∣m.divisors.card := by
  have hh : (5:ℤ)∣F m := (show (5:ℤ)∣F (7^1) by rw [ep7_1.2];decide).trans h.hasSeven.fd
  have he:=dvd_mul_of_dvd_right hh 769
  rw [h.formula] at he
  have ht : (5:ℤ)∣896*(m.divisors.card:ℤ)-160:=stripN19 (ep5.coprime_iff_not_dvd.mpr h.no5) he
  have hh' : (5:ℤ)∣(m.divisors.card:ℤ):=by
    obtain ⟨u,hu⟩:=ht
    exact ⟨u-179*m.divisors.card+32,by linarith only [hu]⟩
  exact_mod_cast hh'

theorem Six19.fourT {m : ℕ} (h : Six19 m) : 4∣m.divisors.card := by
  obtain ⟨x,rfl,hx⟩:=h.tail
  have ho:=(Nat.odd_mul.mp h.odd).2
  have hs:=hx.sx
  have hp : (2:ℤ)∣P x:=by have:=odd_legacy18 ho;omega
  unfold P at hp
  have hd : 2∣x*x.divisors.card:=by exact_mod_cast hp
  have ht :=(Nat.coprime_two_left.mpr ho).dvd_of_dvd_mul_left hd
  have hg : (7:ℕ).divisors.card=2:=by
    conv => lhs;arg 1;arg 1;rw [←pow_one 7]
    rw [Nat.divisors_prime_pow ep7,Finset.card_map,Finset.card_range]
  rw [hx.cop.card_divisors_mul,hg]
  exact mul_dvd_mul (dvd_refl 2) ht

theorem Six19.progression {m : ℕ} (h : Six19 m) : m.divisors.card%540=140 := by
  have ha:=h.three27
  have hb:=h.fiveT
  have hc:=h.fourT
  have ha' : (27:ℤ)∣(m.divisors.card:ℤ)-5:=by omega
  obtain ⟨u,hu⟩:=ha'
  obtain ⟨v,hv⟩:=show (5:ℤ)∣(m.divisors.card:ℤ) by exact_mod_cast hb
  obtain ⟨w,hw⟩:=show (4:ℤ)∣(m.divisors.card:ℤ) by exact_mod_cast hc
  have hd : (540:ℤ)∣(m.divisors.card:ℤ)-140:=
    ⟨-4*u+2*v-w-1,by linarith only [hu,hv,hw]⟩
  clear hu hv hw ha hb hc
  omega

theorem Tail19.oddX {x : ℕ} (h : Tail19 x) : Odd x := (Nat.odd_mul.mp h.toSix19.odd).2

theorem Tail19.ival {x : ℕ} (h : Tail19 x) : i17 x=140/127 := by
  rw [i17,div_eq_div_iff (by have:=h.poss;positivity) (by norm_num),mul_comm]
  exact_mod_cast h.sx

theorem Tail19.inherit {x p e : ℕ} (h : Tail19 x) (hx : Part17 x (p^e)) :
    Part17 (7*x) (p^e) :=
  (show Part17 (7*x) x from ⟨7,h.cop.symm,Nat.mul_comm _ _⟩).trans hx

theorem Tail19.no11 {x : ℕ} (h : Tail19 x) : ¬11∣x := by
  intro hd
  have hp : Nat.Prime 11:=by decide
  obtain ⟨e,y,hx⟩:=split17 h.poss hp
  have he:=hx.powpos hd
  have hl : 4≤e:=by
    by_contra! hh
    rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl
    · have hs:=(h.toSix19.first hp (h.inherit hx.left)).1;norm_num at hs
    · exact h.toSix19.after2 hp (h.inherit hx.left)
    · exact h.toSix19.no11cube (h.inherit hx.left)
  have hu:=h.toSix19.has127
  have hx127:=hx.from_prime p127_19 (by decide)
    ((p127_19.dvd_mul.mp hu).resolve_left (by decide))
  have hm:=mul_le_mul (i17_mono hp hl) (pmin17 hx.pos p127_19 hx127)
    (i17_pos (Nat.pow_pos p127_19.pos)).le (i17_pos (Nat.pow_pos hp.pos)).le
  rw [←hx.i,h.ival,i17_pp,i17_pp,pponeS17 p127_19,S_step hp 3,S_step hp 2,S_step hp 1,pponeS17 hp] at hm
  norm_num at hm
#print axioms Six19.fiveT
#print axioms Six19.fourT
#print axioms Six19.progression
#print axioms Tail19.oddX
#print axioms Tail19.ival
#print axioms Tail19.inherit
#print axioms Tail19.no11
end OeisA245212
