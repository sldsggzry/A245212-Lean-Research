import A245212Integer17
import A245212R18Screen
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

theorem Covered18.one {m z : ℕ} (h : Covered18 1 m z) : False := by
  have hl:=h.low
  have hz : ¬2∣z:=h.notfull
  have hh:=h.high
  have ht:=h.oddmod hz
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl ht
  have hi : (z:ℚ)<8:=by linarith only [hh]
  have hi' : z<8:=by exact_mod_cast hi
  have he : z=7:=by omega
  have hd:=h.toHit18.lowerD (h.oddS hz)
  have hb:=h.toHit18.ratio (by decide : 0<4) 3
  rw [h.val,he,f17_pp Nat.prime_two,F_two] at hb
  exact (hd.trans_lt hb).not_ge (by norm_num [M18])

theorem Covered18.two {m z : ℕ} (h : Covered18 2 m z) : z=10 := by
  have hl:=h.low
  have hz : ¬4∣z:=h.notfull
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<14:=by linarith only [hh]
  have hi' : z<14:=by exact_mod_cast hi
  by_contra! ht
  have h0 : ¬2∣z:=by omega
  have h4:=h.oddmod h0
  norm_num [M18] at h4
  have he : z=11:=by omega
  subst z
  have hs:=h.oddS h0
  have hf:=h.toHit18.twin hs
  have hv:=h.value
  norm_num [M18] at hv
  have h7 : 7∣m:=by omega
  have hi:=h.val
  have h3 : ¬3∣m:=by
    intro hd
    obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep3
    have ha:=regular_one17 ep3 (by decide) (hx.powpos hd)
      (fun h1=>hs (h1.trans hx.left.sd)) (fun h1=>hf (h1.trans hx.left.fd))
    obtain ⟨b,u,hy⟩:=split17 hx.pos ep7
    have hb:=hy.powpos (hx.from_prime ep7 (by decide) h7)
    have hh:=(twomin17 hx hy ha hb).trans_eq hi
    rw [i17_pp,i17_pp,ep3_4.1,ep7_1.1] at hh
    norm_num [M18] at hh
  have hb:=h.toHit18.ratio (by decide : 0<4) 2
  rw [hi,f17_pp Nat.prime_two,F_two] at hb
  have hd:=slope18 h.odd h3 hs hf
  rw [hi] at hd
  exact (hd.trans_lt hb).not_ge (by norm_num [M18,lift18])

theorem Hit18.both35 {k m : ℕ} (h : Hit18 k m) (h3 : 3∣m) (h5 : 5∣m) :
    8/5 ≤ i17 m := by
  obtain ⟨a,t,hx⟩:=split17 h.pos ep3
  obtain ⟨b,u,hy⟩:=split17 hx.pos ep5
  have ha:=hx.powpos h3
  have hb:=hy.powpos (hx.from_prime ep5 (by decide) h5)
  refine le_trans ?_ (twomin17 hx hy ha hb)
  rw [i17_pp,i17_pp,ep3_1.1,ep5_1.1];norm_num

theorem Covered18.three {m z : ℕ} (h : Covered18 3 m z) : False := by
  have hl:=h.low
  have hz : ¬8∣z:=h.notfull
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<26:=by linarith only [hh]
  have hi' : z<26:=by exact_mod_cast hi
  have ho : ¬2∣z → (4:ℤ)∣(z:ℤ)-15:=h.oddmod
  have he : z=18 ∨ z=20 ∨ z=19 ∨ z=22 ∨ z=23:=by omega
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  rcases he with rfl|rfl|ht
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep5 (by omega)).trans_eq hi
    rw [i17_pp,ep5_1.1] at hx;norm_num at hx
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep3 (by omega)).trans_eq hi
    rw [i17_pp,ep3_1.1] at hx;norm_num at hx
  · have h35 : 3∣m ∧ 5∣m := by
      rcases ht with rfl|rfl|rfl <;>norm_num at hv <;>omega
    have hh:=(h.toHit18.both35 h35.1 h35.2).trans_eq hi
    rcases ht with rfl|rfl|rfl <;>norm_num at hh

theorem Hit18.smallCover {k m : ℕ} (h : Hit18 k m) (hk : k≤3) :
    External18 k m ∨ (k=2 ∧ 7*S m=10*(m:ℤ)) := by
  by_cases he : External18 k m
  · exact Or.inl he
  obtain ⟨z,hz⟩:=h.covered he
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact (hz.notfull (one_dvd _)).elim
  · exact hz.one.elim
  · have hh:=hz.value
    rw [hz.two] at hh
    exact Or.inr ⟨rfl,by norm_num [M18] at hh;exact hh⟩
  · exact hz.three.elim
#print axioms Covered18.one
#print axioms Covered18.two
#print axioms Hit18.both35
#print axioms Covered18.three
#print axioms Hit18.smallCover
end OeisA245212
