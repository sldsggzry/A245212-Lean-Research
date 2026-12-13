import A245212Round7
import A245212R17OneHead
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

theorem Eq17.one_bad_four {m x t : ℕ} (h : Eq17 1 m) (h3 : Split17 m 3 2 x)
    (h5 : Split17 x 5 4 t) : False := by
  have hs:=h.sm
  rw [h3.s,h5.s,ep3_2.1,ep5_4.1] at hs
  norm_num at hs
  have p11 : Nat.Prime 11:=by decide
  have p13 : Nat.Prime 13:=by decide
  have h11 : 11∣t := h5.from_prime p11 (by decide) (h3.from_prime p11 (by decide) (by omega))
  have h13 : 13∣t := h5.from_prime p13 (by decide) (h3.from_prime p13 (by decide) (by omega))
  obtain ⟨d,y,ht⟩:=split17 h5.pos p11
  have hl:=i17_mono p11 (show 1≤d from ht.powpos h11)
  have hr:=pmin17 ht.pos p13 (ht.from_prime p13 (by decide) h13)
  have hty := mul_le_mul hl hr (i17_pos (Nat.pow_pos p13.pos)).le
    (i17_pos (Nat.pow_pos p11.pos)).le
  rw [←ht.i] at hty
  rw [i17_pp,i17_pp,pponeS17 p11,pponeS17 p13] at hty
  have hi:=h.im
  rw [h3.i,h5.i,i17_pp,i17_pp,ep3_2.1,ep5_4.1] at hi
  norm_num at hty hi;linarith

theorem Eq17.one_square {m x : ℕ} (h : Eq17 1 m) (h3 : Split17 m 3 2 x) : False := by
  have hf : ¬(4:ℤ)∣F m := dynF17 h
  have hs : ¬(4:ℤ)∣S m := dynS17 h
  have hfx : ¬(2:ℤ)∣F x := by rw [h3.f,ep3_2.2] at hf;omega
  have hL : Large17 x 5 := by
    intro p hp hd
    have h2:=hp.two_le
    have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
    have hh : p≠3 := fun he => h3.clear (he ▸ hd)
    omega
  by_cases h5m : 5∣m
  · obtain ⟨b,t,h5⟩:=split17 h3.pos ep5
    have h5p:=h5.powpos (h3.from_prime ep5 (by decide) h5m)
    have h5c:=h3.right.trans h5.left
    have htc:=h3.right.trans h5.right
    have hlt : Large17 t 5:=fun p hp hd => hL p hp (hd.trans h5.right.dvd)
    have hft : ¬(2:ℤ)∣F t :=fun hh => hfx (hh.trans h5.right.fd)
    have hr:=h.r1
    rw [h3.d,h5.d] at hr
    rcases (show b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ 6≤b by omega) with rfl|rfl|rfl|rfl|rfl|hb
    · exact h.one_no5 h5c
    · exact hfx ((evenF17 ep5 (by decide) 0).trans h5.left.fd)
    · exact hs ((fourS17 ep5 (by decide) 0).trans h5c.sd)
    · exact h.one_bad_four h3 h5
    · have hst : ¬(2:ℤ)∣S t := by rw [h3.s,h5.s,ep3_2.1,ep5_5.1] at hs;omega
      have hq:=h.one_gain (i:=0) (j:=0) h5.pos htc hlt (by simpa using hst) (by simpa using hft)
      have hq' := mul_le_mul (gain4_5_5 le_rfl) hq (by norm_num)
        (r17_pos 4 3 (Nat.pow_pos ep5.pos (n:=5))).le
      have hh:=mul_le_mul rate4_3_2 hq' (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
      exact (hh.trans_lt hr).not_ge (by norm_num)
    · have hst : ¬(4:ℤ)∣S t :=fun hh => hs (hh.trans htc.sd)
      have hq:=h.one_gain (i:=1) (j:=0) h5.pos htc hlt hst (by simpa using hft)
      have hq' := mul_le_mul (gain4_5_6 hb) hq (by norm_num)
        (r17_pos 4 3 (Nat.pow_pos ep5.pos (n:=b))).le
      have hh:=mul_le_mul rate4_3_2 hq' (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
      exact (hh.trans_lt hr).not_ge (by norm_num)
  · have hL' : Large17 x 7 := by
      intro p hp hd
      have hl:=hL p hp hd
      have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
      have hh : p≠5 := fun he => h5m (he ▸ hd.trans h3.right.dvd)
      omega
    have hq:=h.one_pure h3.pos h3.right hL' h5m hfx
    have hr:=h.g1
    rw [g17,h3.r 6 5] at hr
    have hh:=mul_le_mul rate6_3_2 hq (by norm_num) (r17_pos 6 5 (Nat.pow_pos ep3.pos)).le
    exact (hh.trans_lt hr).not_ge (by norm_num)

theorem one_no17 {m : ℕ} (h : Eq17 1 m) : False := by
  obtain ⟨a,t,h3⟩:=split17 h.pos ep3
  have hs : ¬(4:ℤ)∣S m := dynS17 h
  have hf : ¬(4:ℤ)∣F m := dynF17 h
  have he : Even a := by
    rcases Nat.even_or_odd a with he|he
    · exact he
    exact (hs ((oddplus17 ep3 a he).trans h3.left.sd)).elim
  have hL : Large17 t 5 := by
    intro p hp hd
    have h2:=hp.two_le
    have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hd.trans h3.right.dvd))
    have hh : p≠3 := fun he => h3.clear (he ▸ hd)
    omega
  by_cases ha : a=2
  · subst a;exact h.one_square h3
  have hh : a=0 ∨ 4≤a := by obtain ⟨q,hq⟩:=he;omega
  have hq:=h.one_gain (i:=1) (j:=1) h3.pos h3.right hL (fun hh => hs (hh.trans h3.right.sd))
    (fun hh => hf (hh.trans h3.right.fd))
  have hr:=h.r1
  rw [h3.d] at hr
  have hj:=mul_le_mul (gain3_low17 hh) hq (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
  exact (hj.trans_lt hr).not_ge (by norm_num)
#print axioms Eq17.one_bad_four
#print axioms Eq17.one_square
#print axioms one_no17
end OeisA245212
