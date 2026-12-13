import A245212Denominator18
import A245212R19Forces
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

def w6_19 (p : ℕ) : ℚ :=
  if p=19 then (9042/10000)/(9732/10000)^2 else if p=37 then 9485/9732 else 9681/9732

theorem price6_19 : Prices19 {19,37,61} w6_19 (9732/10000) 1 (9794/10000) := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> exact ⟨by decide,by norm_num [w6_19],by norm_num [w6_19]⟩
  all_goals norm_num

theorem Six19.hasSeven {m : ℕ} (h : Six19 m) : Part17 m (7^1) := by
  by_contra! h7
  have hb : Wallet19 6 5 {19,37,61} w6_19 (9732/10000) 1 (9794/10000) m:=by
    apply price6_19.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ 6≤e by omega) with rfl|rfl|rfl|rfl|rfl|he'
    · rcases h.firstCases h7 hp hx with rfl|rfl|rfl|rfl|rfl|rfl|hl
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=3) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num [w6_19]
      · exact price6_19.cheap le_rfl (i:=1) (by simpa using evenS17 hp ho 0)
          (by simpa using low61_73 hp hl)
    · exact (h.after2 hp hx).elim
    · rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · exact (h.no7high h7 le_rfl hx).elim
      · exact (h.no11cube hx).elim
      · apply price6_19.cheap le_rfl (i:=2) (by rw [val13_cube19.1];norm_num)
        rw [r17,f17_pp p13_19,i17_pp,val13_cube19.1,val13_cube19.2];norm_num
      · exact price6_19.cheap le_rfl (i:=2) (fourS17 hp ho 0)
          ((show ((9732:ℚ)/10000)^2≤9624/10000 by norm_num).trans (part6_3 hp hl))
    · refine ⟨0,0,1,by simp,by simp,by decide,?_⟩
      simp only [pow_zero,pow_one,one_mul]
      refine (mul_le_of_le_one_left (by norm_num) (price6_19.face p)).trans ?_
      rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · exact (h.no7high h7 (by decide) hx).elim
      · exact (h.no11high h7 hx).elim
      · rw [r17,f17_pp p13_19,i17_pp,val13_four19.1,val13_four19.2];norm_num
      · exact (show (9794:ℚ)/10000≤9828/10000 by norm_num).trans (part6_4 hp hl)
    · exact (h.not5exp h7 hp hx).elim
    · exact price6_19.basic (high6_6 hp (h.p7 hp hd) he')
  have hl:=price6_19.finish (I:=5) (J:=5) (L:=1) h.keepS h.keepF (h.tau h7) hb
  exact (hl.trans_lt (h.rmax (by decide) _)).not_ge
    (by norm_num [w6_19,Finset.prod_insert,Finset.prod_singleton])
#print axioms price6_19
#print axioms Six19.hasSeven
end OeisA245212
