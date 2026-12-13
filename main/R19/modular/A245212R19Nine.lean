import A245212Denominator18
import A245212R19Tickets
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

theorem Six19.low9 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    {T w s} (v : Prices19 T w s 1 1) (hs : s≤9667/10000)
    (h19 : Part17 m (19^1) → (if 19∈T then w 19 else 1)*s^2≤8822/10000)
    (h37 : Part17 m (37^1) → (if 37∈T then w 37 else 1)*s≤9362/10000)
    (h61 : (if 61∈T then w 61 else 1)*s≤9604/10000) :
    (∏ p∈T,w p)*s^5≤r17 9 7 m := by
  have hb : Wallet19 9 7 T w s 1 1 m:=by
    apply v.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|he'
    · rcases h.firstCases h7 hp hx with rfl|rfl|rfl|rfl|rfl|rfl|hl
      · apply Local19.Spay (i:=2) (by rw [pponeS17 hp];norm_num)
        exact (h19 hx).trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=3) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [pow_one];exact (h37 hx).trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · apply Local19.Spay (i:=1) (by rw [pponeS17 hp];norm_num)
        rw [pow_one];exact h61.trans (by rw [parone17 hp];norm_num)
      · apply v.cheap hs (i:=2) (by rw [pponeS17 hp];norm_num)
        rw [parone17 hp];norm_num
      · exact v.cheap hs (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using low91_73 hp hl)
    · exact (h.after2 hp hx).elim
    · rcases h.primeGap hp hd with rfl|rfl|rfl|hl
      · apply v.cheap hs (i:=3) (by rw [ep7_3.1];norm_num)
        rw [r17,f17_pp ep7,i17_pp,ep7_3.1,ep7_3.2];norm_num
      · exact (h.no11cube hx).elim
      · apply v.cheap hs (i:=2) (by rw [val13_cube19.1];norm_num)
        rw [r17,f17_pp p13_19,i17_pp,val13_cube19.1,val13_cube19.2];norm_num
      · exact v.cheap hs (i:=2) (fourS17 hp ho 0)
          ((show ((9667:ℚ)/10000)^2≤9749/10000 by norm_num).trans (part9_3 hp hl))
    · exact v.basic (h.nn9 hp hd he')
  simpa using v.no5 (I:=5) (J:=5) h.toHit18.pos h.keepS h.keepF hb

def w9_19 (p : ℕ) : ℚ :=
  if p=19 then (8822/10000)/(9667/10000)^2 else 9604/9667

theorem price9_19 : Prices19 {19,61} w9_19 (9667/10000) 1 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact ⟨by decide,by norm_num [w9_19],by norm_num [w9_19]⟩
  all_goals norm_num

theorem price9b_19 : Prices19 {37} (fun _=>9362/9604) (9604/10000) 1 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p;exact ⟨by decide,by norm_num,by norm_num⟩
  all_goals norm_num

theorem Six19.force19 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    Part17 m (19^1) := by
  by_contra! he
  have hh:=h.low9 h7 price9b_19 (by norm_num) (fun ht=>(he ht).elim)
    (by intro _;norm_num) (by norm_num)
  exact (hh.trans_lt (h.rmax (by decide) _)).not_ge (by norm_num)

theorem Six19.force37 {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1)) :
    Part17 m (37^1) := by
  by_contra! he
  have hh:=h.low9 h7 price9_19 (by norm_num) (by intro _;norm_num [w9_19])
    (fun ht=>(he ht).elim) (by norm_num [w9_19])
  exact (hh.trans_lt (h.rmax (by decide) _)).not_ge
    (by norm_num [w9_19,Finset.prod_insert,Finset.prod_singleton])
#print axioms Six19.low9
#print axioms price9_19
#print axioms price9b_19
#print axioms Six19.force19
#print axioms Six19.force37
end OeisA245212
