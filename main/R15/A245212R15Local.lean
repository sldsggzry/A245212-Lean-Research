import A245212R14All
import A245212R15Num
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

def sep15 (B T z : ℕ) := z≤B ∨ T<z
def hi15 (B T p h : ℕ) : Prop := p≤B ∧ T<p^h
def full15 (h : ℕ → ℕ) (p : ℕ) := exact15 p (h p)
def app15 (B T : ℕ) (h : ℕ → ℕ) (p : ℕ) : W15 :=
  if B<p then far15 (h p) else if T<p^(h p) then sat15 p (h p) else full15 h p

structure Cut15 (s : Finset ℕ) (h : ℕ → ℕ) (B T : ℕ) : Prop where
  val : Valid15 s h
  b : 2≤B
  t : B^3≤T
  lim : ∀ p ∈ s, h p≤B
  sep : ∀ p ∈ s, sep15 B T p ∧ sep15 B T (p^(h p))

theorem Cut15.tpos {s h B T} (c : Cut15 s h B T) : 0<T :=
  lt_of_lt_of_le (Nat.pow_pos (by have := c.b;omega)) c.t

theorem farTight15 {h : ℕ} (hh : 2≤h) :
    tight15 (far15 h) ∧ ratio15 (far15 h) h := by
  have hc : (2:ℚ)≤h := by exact_mod_cast hh
  have ht : (0:ℚ)<h := by linarith
  simp only [far15,tight15,ratio15]
  refine ⟨⟨le_rfl,by norm_num,one_div_pos.mpr ht,(div_le_iff₀ ht).mpr (by linarith)⟩,?_,?_⟩
  all_goals field_simp;linarith

theorem satTight15 {p h : ℕ} (hp : 2≤p) (hh : 3≤h) :
    tight15 (sat15 p h) ∧ ratio15 (sat15 p h) h := by
  obtain ⟨ht,_,hr⟩:=satBounds15 hp (show 2≤h by omega)
  have hc : (3:ℚ)≤h := by exact_mod_cast hh
  exact ⟨ht,(mul_le_mul_of_nonneg_right (by linarith : (3:ℚ)/2≤h-1) ht.2.2.1.le).trans hr,hr⟩

theorem Cut15.hi {s h B T p} (c : Cut15 s h B T) (hL : hi15 B T p (h p)) :
    3<h p := by
  by_contra! ht
  have hB := c.b
  exact hL.2.not_ge ((Nat.pow_le_pow_left hL.1 _).trans
    ((Nat.pow_le_pow_right (by omega) ht).trans c.t))

theorem Cut15.app {s h B T p} (_c : Cut15 s h B T) (hL : hi15 B T p (h p)) :
    app15 B T h p=sat15 p (h p) := by
  rw [app15,if_neg hL.1.not_gt,if_pos hL.2]

theorem Cut15.basic {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    tight15 (app15 B T h p) ∧ ratio15 (app15 B T h p) (h p) ∧
      num15 (app15 B T h p) ∧ (app15 B T h p).d ≤ B^3 := by
  obtain ⟨hq,hh⟩:=c.val p hp
  have hp2 := hq.two_le
  have hb := c.b
  have h1 := c.lim p hp
  have hb1 : B≤B^3 := by simpa using Nat.pow_le_pow_right (n:=B) (by omega) (by decide : 1≤3)
  by_cases ht : B<p
  · rw [app15,if_pos ht]
    exact ⟨(farTight15 hh).1,(farTight15 hh).2,farInt15 hh,h1.trans hb1⟩
  by_cases hl : T<p^(h p)
  · have hL := And.intro (le_of_not_gt ht) hl
    rw [c.app hL]
    have ht' := satTight15 hp2 (c.hi hL).le
    refine ⟨ht'.1,ht'.2,satInt15 hp2 hh,?_⟩
    change h p*(p-1)^2≤B^3
    rw [show B^3=B*B^2 by ring]
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by omega) _)
  · have hsmall := (c.sep p hp).2.resolve_right hl
    rw [app15,if_neg ht,if_neg hl,full15]
    obtain ⟨hu,hv,_⟩:=exactBounds15 hp2 hh
    refine ⟨hu,hv,exactInt15 hq hh,?_⟩
    have hsm : p^(h p-1)≤B := (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _)).trans hsmall
    change h p*p^(h p-1)≤B^3
    exact (Nat.mul_le_mul h1 hsm).trans (by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide))

theorem Cut15.near {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    |(full15 h p).f-(app15 B T h p).f|≤1/(T:ℚ) ∧
    |(full15 h p).s-(app15 B T h p).s|≤1/(T:ℚ) := by
  obtain ⟨hq,hh⟩:=c.val p hp
  have hp2 := hq.two_le
  obtain ⟨ht,_,hA,hX,hs,hb⟩:=exactBounds15 hp2 hh
  obtain ⟨h1,he,_,_⟩:=Xbounds15 hp2
  have hd : (0:ℚ)<p-1 := by linarith
  have ht0 : (0:ℚ)<T := by exact_mod_cast c.tpos
  have hh' : (2:ℚ)≤h p := by exact_mod_cast hh
  have hh0 : (0:ℚ)<h p := by linarith
  have hh1 : 1≤(h p:ℚ) := by linarith
  by_cases hz : B<p
  · have hfar := (c.sep p hp).1.resolve_left hz.not_ge
    have hfar' : (T:ℚ)+1≤p := by exact_mod_cast hfar
    have hv := one_div_le_one_div_of_le ht0 (show (T:ℚ)≤p-1 by linarith)
    simp only [app15,if_pos hz,far15,full15,abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr hs.le)]
    refine ⟨by linarith,?_⟩
    have haux : B15 p (h p)-1/(h p:ℚ)≤1/((p:ℚ)-1) := by
      unfold B15
      rw [← sub_div]
      exact (div_le_self (by linarith) hh1).trans (by linarith)
    linarith
  by_cases hl : T<p^(h p)
  · obtain ⟨hu,_⟩:=ubounds15 hp2 hh
    have hv : u15 p (h p) ≤ 1/(T:ℚ) :=
      one_div_le_one_div_of_le ht0 (by exact_mod_cast hl.le)
    have hpos : 0<B15 p (h p) := (satBounds15 hp2 hh).1.2.2.1
    have hle : B15 p (h p)≤1 := (satBounds15 hp2 hh).1.2.2.2
    have hm := mul_pos hpos hu
    have hw := (mul_le_of_le_one_left hu.le hle).trans hv
    rw [c.app ⟨le_of_not_gt hz,hl⟩]
    simp only [full15,sat15]
    rw [abs_of_nonneg (sub_nonneg.mpr hA.le),
      abs_of_nonpos (sub_nonpos.mpr hb.le)]
    simp only [exact15,add_sub_cancel_left]
    exact ⟨(div_le_self hm.le h1).trans hw, by linarith⟩
  · simp only [app15,if_neg hz,if_neg hl,sub_self,abs_zero]
    exact ⟨(one_div_pos.mpr ht0).le,(one_div_pos.mpr ht0).le⟩
#print axioms Cut15.tpos
#print axioms farTight15
#print axioms satTight15
#print axioms Cut15.hi
#print axioms Cut15.app
#print axioms Cut15.basic
#print axioms Cut15.near
end OeisA245212
