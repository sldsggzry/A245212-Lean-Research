import A245212Round7
import A245212R17Outer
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

theorem Eq17.two_prefix {m : ℕ} (h : Eq17 2 m) :
    ∃ c x a y, Split17 m 7 c x ∧ Split17 x 3 a y ∧ 2≤c ∧ Even c ∧ a≤1 := by
  have hs:=h.sm
  norm_num at hs
  have h7d : 7∣m := by omega
  obtain ⟨c,x,h7⟩:=split17 h.pos ep7
  have hc:=h7.powpos h7d
  have he : Even c := by
    rcases Nat.even_or_odd c with he|he
    · exact he
    have h8 : (8:ℤ)∣S m := (oddplus17 ep7 c he).trans h7.left.sd
    exact (dynS17 h h8).elim
  have h2 : 2≤c:=by obtain ⟨u,hu⟩:=he;omega
  obtain ⟨a,y,h3⟩:=split17 h7.pos ep3
  refine ⟨c,x,a,y,h7,h3,h2,he,?_⟩
  have hi:=h.im
  norm_num at hi
  by_cases ha : 3≤a
  · have hi':=(twomin17 h7 h3 h2 ha).trans_eq hi
    rw [i17_pp,i17_pp,ep7_2.1,ep3_3.1] at hi'
    norm_num at hi'
  by_contra! hh
  have ha2 : a=2 := by omega
  subst a
  rw [h7.s,h3.s,ep3_2.1] at hs
  have p13 : Nat.Prime 13:=by decide
  have h13 : 13∣y := h3.from_prime p13 (by decide) (h7.from_prime p13 (by decide)
    (by ring_nf at hs;omega))
  have ht:=mul_le_mul (i17_mono ep3 (le_refl 2)) (pmin17 h3.pos p13 h13)
    (i17_pos (Nat.pow_pos p13.pos)).le (i17_pos (Nat.pow_pos ep3.pos)).le
  rw [←h3.i] at ht
  have hu:=mul_le_mul (i17_mono ep7 h2) ht (mul_nonneg (i17_pos (Nat.pow_pos ep3.pos)).le
    (i17_pos (Nat.pow_pos p13.pos)).le) (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←h7.i,hi,i17_pp,i17_pp,i17_pp,ep7_2.1,ep3_2.1,pponeS17 p13] at hu
  norm_num at hu

theorem Eq17.two_mod {m : ℕ} (h : Eq17 2 m) (ht : 3∣m.divisors.card) :
    (¬3∣m → ¬(9:ℤ)∣F m) ∧ (¬9∣m → ¬(27:ℤ)∣F m) := by
  obtain ⟨t,ht⟩:=ht
  have hf:=h.fm
  rw [ht] at hf
  norm_num at hf
  ring_nf at hf
  constructor
  · omega
  · intro hm hh
    have h3m : 3∣m := by omega
    obtain ⟨x,hx⟩:=h3m
    rw [hx] at hf hm hh
    push_cast at hf
    ring_nf at hf hh
    omega

theorem no9prefix17 {m c x a y : ℕ} (h7 : Split17 m 7 c x) (h3 : Split17 x 3 a y)
    (ha : a≤1) : ¬9∣m := by
  have hd : ¬9∣x := by
    have hc:=h3.clear
    rw [h3.eq]
    rcases (show a=0 ∨ a=1 by omega) with h|h <;> rw [h] <;> norm_num <;> omega
  have hcp : Nat.Coprime 9 (7^c) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 9 7)
  rw [h7.eq]
  exact fun hh => hd (hcp.dvd_mul_left.mp hh)

theorem AnyTwo17.up {x m : ℕ} (hh : AnyTwo17 x) (hc : Part17 m x) : 3∣m.divisors.card := by
  obtain ⟨p,hp,ht⟩:=hh
  exact (hc.trans ht).td hp

theorem AnyTwo17.even {x : ℕ} (hh : AnyTwo17 x) (ho : Odd x) : (2:ℤ)∣F x := by
  obtain ⟨p,hp,ht⟩:=hh
  exact (evenF17 hp (ho.of_dvd_nat (ht.pd (by decide))) 0).trans ht.fd

theorem AnyTwo17.lift {x m : ℕ} (hh : AnyTwo17 x) (hc : Part17 m x) : AnyTwo17 m := by
  obtain ⟨p,hp,ht⟩:=hh
  exact ⟨p,hp,hc.trans ht⟩

theorem Eq17.two_seven {m c x : ℕ} (h : Eq17 2 m)
    (h7 : Split17 m 7 c x) (hc : 2≤c) (he : Even c) (h9 : ¬9∣m) :
    4≤c ∧ (AnyTwo17 x → c=4 ∨ 10≤c) := by
  have h2 : c≠2 := by
    rintro rfl
    have hn:= (h.two_mod (h7.left.td ep7)).2 h9
    apply hn
    exact dvd_trans (by rw [ep7_2.2];norm_num) h7.left.fd
  obtain ⟨q,hq⟩:=he
  refine ⟨by omega,fun hh => ?_⟩
  have h8 : c≠8 := by
    rintro rfl
    have hn:= (h.two_mod (hh.up h7.right)).2 h9
    exact hn (dvd_trans (by rw [ep7_8.2];norm_num) h7.left.fd)
  have h6 : c≠6 := by
    intro h6
    have hx:=hh.even (h.odd.of_dvd_nat h7.right.dvd)
    have hn : ¬(8:ℤ)∣F m:=dynF17 h
    rw [h7.f,h6,ep7_6.2] at hn
    omega
  omega
#print axioms Eq17.two_prefix
#print axioms Eq17.two_mod
#print axioms no9prefix17
#print axioms AnyTwo17.up
#print axioms AnyTwo17.even
#print axioms AnyTwo17.lift
#print axioms Eq17.two_seven
end OeisA245212
