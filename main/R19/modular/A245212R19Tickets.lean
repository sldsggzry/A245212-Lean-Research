import A245212Denominator18
import A245212R19Square
import A245212R19Thirteen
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

theorem Local19.Spay {u v T w s f t p e i}
    (hd : (2:ℤ)^i∣S (p^e)) (hr : (if p∈T then w p else 1)*s^i≤r17 u v (p^e)) :
    Local19 u v T w s f t p e :=
  ⟨i,0,0,hd,by simp,by simp,by simpa using hr⟩

theorem Prices19.cheap {u v T w s f t p e i} (h : Prices19 T w s f t)
    {r : ℚ} (hc : s≤r) (hd : (2:ℤ)^i∣S (p^e)) (hr : r^i≤r17 u v (p^e)) :
    Local19 u v T w s f t p e := by
  have hs:=h.s0
  apply Local19.Spay hd
  exact (mul_le_of_le_one_left (pow_nonneg hs.le _) (h.face p)).trans
    ((pow_le_pow_left₀ hs.le hc i).trans hr)

theorem Six19.firstCases {m p : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    (hp : p.Prime) (hx : Part17 m (p^1)) :
    p=19 ∨ p=31 ∨ p=37 ∨ p=43 ∨ p=61 ∨ p=67 ∨ 73≤p := by
  have hl:=h.p7 hp (hx.pd (by decide))
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have h3:=(h.first hp hx).1
  have hn7 : p≠7:=by rintro rfl;exact h7 hx
  have hn13 : p≠13:=by rintro rfl;exact h.no13 hx
  have hn25 : p≠25:=by rintro rfl;exact (by decide : ¬Nat.Prime 25) hp
  have hn49 : p≠49:=by rintro rfl;exact (by decide : ¬Nat.Prime 49) hp
  have hn55 : p≠55:=by rintro rfl;exact (by decide : ¬Nat.Prime 55) hp
  omega

theorem Six19.primeGap {m p : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) :
    p=7 ∨ p=11 ∨ p=13 ∨ 17≤p := by
  have hl:=h.p7 hp hd
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hd)
  have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have h15 : p≠15:=by rintro rfl;exact (by decide : ¬Nat.Prime 15) hp
  omega

theorem Six19.no11cube {m : ℕ} (h : Six19 m) : ¬Part17 m (11^3) := by
  intro hx
  have hp : Nat.Prime 11:=by decide
  have hs : (3:ℤ)∣S (11^3):=by
    rw [S_step hp 2,S_step hp 1,pponeS17 hp];norm_num
  exact h.no3S (hs.trans hx.sd)

theorem val13_cube19 : S (13^3)=2380 ∧ F (13^3)=9322:=by
  rw [S_step p13_19 2,S_step p13_19 1,pponeS17 p13_19,F_step p13_19 2,F_step p13_19 1,
    pponeF17 p13_19,P_pp p13_19,P_pp p13_19];norm_num

theorem val13_four19 : S (13^4)=30941 ∧ F (13^4)=152127:=by
  rw [S_step p13_19 3,val13_cube19.1,F_step p13_19 3,val13_cube19.2,P_pp p13_19];norm_num

theorem Six19.nn9 {m p e : ℕ} (h : Six19 m) (hp : p.Prime) (hd : p∣m) (he : 4≤e) :
    1≤r17 9 7 (p^e) := by
  rcases h.primeGap hp hd with rfl|rfl|rfl|hl
  · rcases eq_or_lt_of_le he with ht|ht
    · rw [←ht,r17,f17_pp ep7,i17_pp,ep7_4.1,ep7_4.2];norm_num
    exact high9_5 hp le_rfl ht
  · exact high9_4 hp le_rfl he
  · exact high9_4 hp (by decide) he
  exact high9_4 hp (by omega) he
#print axioms Local19.Spay
#print axioms Prices19.cheap
#print axioms Six19.firstCases
#print axioms Six19.primeGap
#print axioms Six19.no11cube
#print axioms val13_cube19
#print axioms val13_four19
#print axioms Six19.nn9
end OeisA245212
