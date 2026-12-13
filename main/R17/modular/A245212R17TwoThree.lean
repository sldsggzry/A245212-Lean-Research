import A245212Round7
import A245212R17TwoHead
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

theorem large_eleven17 {t : ℕ} (ho : Odd t) (h3 : ¬3∣t) (h5 : ¬5∣t) (h7 : ¬7∣t) :
    Large17 t 11 := by
  intro p hp hd
  have hp2:=hp.two_le
  have hop:=Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have ne3 : p≠3 :=fun he => h3 (he ▸ hd)
  have ne5 : p≠5 :=fun he => h5 (he ▸ hd)
  have ne7 : p≠7 :=fun he => h7 (he ▸ hd)
  omega

theorem Eq17.two_three_four {m x y : ℕ} (h : Eq17 2 m)
    (h7 : Split17 m 7 4 x) (h3 : Split17 x 3 1 y)
    (ht : AnyTwo17 x) (h9 : ¬9∣m) : False := by
  have hs : ¬(8:ℤ)∣S m :=dynS17 h
  have hx:=h.sm
  rw [h7.s,h3.s,ep7_4.1,ep3_1.1] at hs hx
  have h3m : 3∣m:=(h7.right.trans h3.left).pd (by decide)
  norm_num at hs hx
  have hy : Odd y:=h.odd.of_dvd_nat (h7.right.trans h3.right).dvd
  have h9s : 9∣σ 1 y:=by exact_mod_cast (by omega : (9:ℤ)∣S y)
  have h9f:=secondAll17 hy (by omega) h9s
  have hf:=(h.two_mod (ht.up h7.right)).2 h9
  rw [h7.f,h3.f,ep7_4.2,ep3_1.2] at hf
  omega

theorem Eq17.two_three_large {m c x y : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : Split17 x 3 1 y) (hc : 4≤c) : Large17 y 11 := by
  apply large_eleven17 (h.odd.of_dvd_nat (h7.right.trans h3.right).dvd)
    h3.clear _ (fun hh => h7.clear (hh.trans h3.right.dvd))
  intro h5
  have ht:=mul_le_mul (i17_mono ep3 (le_refl 1)) (pmin17 h3.pos ep5 h5)
    (i17_pos (Nat.pow_pos ep5.pos)).le (i17_pos (Nat.pow_pos ep3.pos)).le
  rw [←h3.i] at ht
  have hu:=mul_le_mul (i17_mono ep7 (show 2≤c by omega)) ht
    (mul_nonneg (i17_pos (Nat.pow_pos ep3.pos)).le (i17_pos (Nat.pow_pos ep5.pos)).le)
    (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←h7.i,h.im,i17_pp,i17_pp,i17_pp,ep7_2.1,ep3_1.1,ep5_1.1] at hu
  norm_num at hu

theorem Eq17.two_three {m c x y : ℕ} (h : Eq17 2 m) (h7 : Split17 m 7 c x)
    (h3 : Split17 x 3 1 y) (hc : 4≤c) (hnt : AnyTwo17 x → c=4 ∨ 10≤c)
    (h9 : ¬9∣m) : False := by
  have hL:=h.two_three_large h7 h3 hc
  have hsx : ¬(8:ℤ)∣S x:=fun hh => dynS17 h (hh.trans h7.right.sd)
  rw [h3.s,ep3_1.1] at hsx
  have hsy : ¬(2:ℤ)∣S y:=by omega
  have hfy : ¬(8:ℤ)∣F y:=fun hh => dynF17 h (hh.trans (h7.right.trans h3.right).fd)
  have hr:=h.r2
  rw [h7.d,h3.d] at hr
  by_cases hh : AnyTwo17 x
  · have h10 : 10≤c := (hnt hh).resolve_left
      (fun h4 => by subst c;exact h.two_three_four h7 h3 hh h9)
    have hq:=tail_budget17 (A:=931/1000) (B:=962/1000) h3.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inl le_rfl) (Or.inl (by norm_num))
    have hx:= budget17 (r:=0) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using hsy) hfy hq
    have ht:=mul_le_mul rate4_3_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
    have hu:=mul_le_mul (gain4_7_10 h10) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)
  · have hq:=tail_budget17 (A:=931/1000) (B:=1) h3.pos (by norm_num) (by norm_num)
      hL (normal17 hL) (Or.inr (fun ha => hh (ha.lift h3.right))) (Or.inl (by norm_num))
    have hx:=budget17 (r:=0) (s:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using hsy) hfy hq
    have ht:=mul_le_mul rate4_3_1 hx (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
    have hu:=mul_le_mul (gain4_7_4 hc) ht (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep7.pos)).le
    exact (hu.trans_lt hr).not_ge (by norm_num)
#print axioms large_eleven17
#print axioms Eq17.two_three_four
#print axioms Eq17.two_three_large
#print axioms Eq17.two_three
end OeisA245212
