import A245212Denominator18
import A245212R19Wallet
import A245212R19Core
import A245212R19Poly
import A245212R19Affine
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

def w7_19 (p : ℕ) : ℚ := if p=17 then 9752/9866 else 9826/9866

theorem price7_19 : Prices19 {17,23} w7_19 1 (9866/10000) 1 := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact ⟨by decide,by norm_num [w7_19],by norm_num [w7_19]⟩
  all_goals norm_num

theorem Six19.noSecond {m : ℕ} (h : Six19 m) : ¬AnyTwo17 m := by
  rintro ⟨y,hy,hy2⟩
  have h3 : 3∣m.divisors.card:=hy2.td hy
  have hh : Wallet19 7 5 {17,23} w7_19 1 (9866/10000) 1 m:=by
    apply price7_19.combine h.toHit18.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    have hl:=h.p7 hp hd
    have h9 : p≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
    have hp2:=Nat.odd_iff.mp ho
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|he'
    · exact ((h.first hp hx).2 h3).elim
    · refine ⟨0,1,0,by simp,by simpa using evenF17 hp ho 0,by simp,?_⟩
      obtain ⟨h17,h19⟩:=h.second hp hx
      have h21 : p≠21:=by rintro rfl;exact (by decide : ¬Nat.Prime 21) hp
      have h25 : p≠25:=by rintro rfl;exact (by decide : ¬Nat.Prime 25) hp
      have h27 : p≠27:=by rintro rfl;exact (by decide : ¬Nat.Prime 27) hp
      rcases (show p=17 ∨ p=23 ∨ 29≤p by omega) with rfl|rfl|hl'
      · rw [two19 hp];norm_num [w7_19]
      · rw [two19 hp];norm_num [w7_19]
      · have ht:=price7_19.face p
        simp only [pow_zero,pow_one,one_mul,mul_one]
        exact (mul_le_of_le_one_left (by norm_num) ht).trans (low72_29 hp hl')
    · apply price7_19.basic
      rcases (show p=7 ∨ 11≤p by omega) with rfl|hl'
      · rw [r17,f17_pp ep7,i17_pp,ep7_3.1,ep7_3.2];norm_num
      exact high7_3 hp hl' le_rfl
    · exact price7_19.basic (high7_4 hp hl he')
  have hl:=price7_19.no5 (I:=5) (J:=5) h.toHit18.pos h.keepS h.keepF hh
  have hu:=h.rmax (by decide : 0<7) 5
  exact (hl.trans_lt hu).not_ge (by norm_num [w7_19,Finset.prod_insert,Finset.prod_singleton])

theorem Six19.after2 {m : ℕ} (h : Six19 m) {p : ℕ} (hp : p.Prime) (hx : Part17 m (p^2)) :
    False := h.noSecond ⟨p,hp,hx⟩
#print axioms price7_19
#print axioms Six19.noSecond
#print axioms Six19.after2
end OeisA245212
