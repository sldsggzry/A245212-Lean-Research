import A245212Round7
import A245212R17TwoThree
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

theorem Eq17.two_no_first {m x t : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 4 x)
    (h5 : Split17 x 5 1 t) (h3 : ¬3∣m) (ht : AnyTwo17 x) : First17 t 1 := by
  have hs:=h.sm
  rw [h7.s,h5.s,ep7_4.1,ep5_1.1] at hs
  norm_num at hs
  have hf:=(h.two_mod (ht.up h7.right)).1 h3
  rw [h7.f,h5.f,ep7_4.2,ep5_1.2] at hf
  have hst : ¬(3:ℤ)∣S t:=by omega
  have hft : ¬(3:ℤ)∣F t:=by omega
  intro p hp hx
  have hd : ¬3∣p:=fun hh =>h3 (hh.trans (((h7.right.trans h5.right).trans hx).pd (by decide)))
  have hs' : ¬(3:ℤ)∣S (p^1):=fun hh =>hst (hh.trans hx.sd)
  have hf' : ¬(3:ℤ)∣F (p^1):=fun hh =>hft (hh.trans hx.fd)
  rw [pponeS17 hp] at hs'
  rw [pponeF17 hp] at hf'
  have h0 : ∀ p : ℕ, 3∣p ∨ (3:ℤ)∣(1+p:ℤ) ∨ (3:ℤ)∣(1+2*p:ℤ) := by
    intro q
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with hq|hq|hq
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hq)
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  exact ((h0 p).elim hd (fun hh => hh.elim hs' hf')).elim

theorem Eq17.two_no_three {m c x : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : ¬3∣m) (hc : 4≤c) (hnt : AnyTwo17 x → c=4 ∨ 10≤c) : False := by
  obtain ⟨b,t,h5⟩:=split17 h7.pos ep5
  have htc:=h7.right.trans h5.right
  have hL:=large_eleven17 (h.odd.of_dvd_nat htc.dvd) (fun hh =>h3 (hh.trans htc.dvd))
    h5.clear (fun hh =>h7.clear (hh.trans h5.right.dvd))
  have hst : ¬(8:ℤ)∣S t:=fun hh =>dynS17 h (hh.trans htc.sd)
  have hft : ¬(8:ℤ)∣F t:=fun hh =>dynF17 h (hh.trans htc.fd)
  have hr:=h.r2
  rw [h7.d,h5.d] at hr
  rcases (show b=1 ∨ b=2 ∨ b=0 ∨ 3≤b by omega) with rfl|rfl|hb
  · have hst4 : ¬(4:ℤ)∣S t := by
      have hsx : ¬(8:ℤ)∣S x:=fun hh =>dynS17 h (hh.trans h7.right.sd)
      rw [h5.s,ep5_1.1] at hsx;omega
    by_cases hh : AnyTwo17 x
    · rcases hnt hh with h4|h10
      · subst c
        have hq:=tail_budget17 (A:=1) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
          hL (h.two_no_first h7 h5 h3 hh) (Or.inl le_rfl) (Or.inr hst4)
        have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hst4 hft hq
        have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
        have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
        exact (hu.trans_lt hr).not_ge (by norm_num)
      · have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
          hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
        have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hst4 hft hq
        have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
        have hu:=mul_le_mul (gain4_7_10 h10) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
        exact (hu.trans_lt hr).not_ge (by norm_num)
    · have hq:=tail_budget17 (A:=931/1000) (B:=1) h5.pos (by norm_num) (by norm_num)
        hL (normal17 hL) (Or.inr (fun ha => hh (ha.lift h5.right))) (Or.inl (by norm_num))
      have hx:=budget17 (r:=1) (s:=2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hst4 hft hq
      have ht:=mul_le_mul rate4_5_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
      have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
      exact (hu.trans_lt hr).not_ge (by norm_num)
  · have hft4 : ¬(4:ℤ)∣F t := by
      have hfx : ¬(8:ℤ)∣F x:=fun hh =>dynF17 h (hh.trans h7.right.fd)
      rw [h5.f,ep5_2.2] at hfx;omega
    have hf9:=(h.two_mod ((h7.right.trans h5.left).td ep5)).1 h3
    have hq:=tail_budget17 (A:=9459/10000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
      hL (boost17 hL (fun hh =>hf9 (hh.trans htc.fd))) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:=budget17 (r:=2) (s:=1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hst hft4 hq
    have ht:=mul_le_mul rate4_5_2 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)
  · have h5r : 9706/10000 ≤ d17 (5^b) := by
      rcases hb with rfl|hh
      · rw [pow_zero,d17,r17_one];norm_num
      rcases eq_or_lt_of_le hh with h3|h4
      · rw [←h3];exact rate4_5_3
      exact (by norm_num : (9706:ℚ)/10000≤1).trans (quartic17 ep5 (by decide) h4 (Or.inl le_rfl))
    have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h5.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:=budget17 (r:=2) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hst hft hq
    have ht:=mul_le_mul h5r hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep5.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)

theorem two_no17 {m : ℕ} (h : Eq17 2 m) : False := by
  obtain ⟨c,x,a,y,h7,h3,hc,he,ha⟩:=h.two_prefix
  have h9:=no9prefix17 h7 h3 ha
  obtain ⟨h4,hnt⟩:=h.two_seven h7 hc he h9
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · apply h.two_no_three h7 _ h4 hnt
    intro hd
    have hx:=h7.from_prime ep3 (by decide) hd
    have hpos:=h3.powpos hx
    omega
  · exact h.two_three h7 h3 h4 hnt h9
#print axioms Eq17.two_no_first
#print axioms Eq17.two_no_three
#print axioms two_no17
end OeisA245212
