import A245212R14All
import A245212R15Extract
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

def top15 (p B : ℕ) : W15 :=
  if p≤B then ⟨X15 p,0,p-1⟩ else ⟨1,0,1⟩

theorem top_basic15 {p B T : ℕ} (hp : 3≤p) (hB : 2≤B) (hT : 0<T) (hc : sep15 B T p) :
    admiss15 B (top15 p B) ∧ (top15 p B).s=0 ∧
    (top15 p B).f≤X15 p ∧ X15 p-(top15 p B).f≤1/(T:ℚ) := by
  obtain ⟨hd,he,hx,hx'⟩:=Xbounds15 (show 2≤p by omega)
  have hb : B≤B^4 := by simpa using Nat.pow_le_pow_right (n:=B) (by omega) (by decide : 1≤4)
  have ht : (0:ℚ)<T := by exact_mod_cast hT
  unfold top15
  split_ifs with h
  · refine ⟨⟨by change 0≤X15 p;linarith,hx',le_rfl,by norm_num,
      ⟨by change 0<p-1;omega,p,0,?_,by simp⟩,by change p-1≤B^4;omega⟩,rfl,le_rfl,?_⟩
    · change X15 p * (↑(p-1:ℕ):ℚ)=p
      have h0 : (0:ℚ)<p-1 := by linarith
      rw [X15,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,div_mul_cancel₀ _ h0.ne']
    · change X15 p-X15 p≤1/(T:ℚ);rw [sub_self];positivity
  · have h' : T<p := hc.resolve_left h
    have h1 : (T:ℚ)+1≤p := by exact_mod_cast h'
    refine ⟨⟨by norm_num,by norm_num,le_rfl,by norm_num,⟨by decide,1,0,by simp,by simp⟩,
      by change 1≤B^4;omega⟩,rfl,hx.le,?_⟩
    change X15 p-1≤1/(T:ℚ)
    rw [he,add_sub_cancel_left]
    exact one_div_le_one_div_of_le ht (by linarith)

theorem Core15.upper {s h p H t T} (v : Core15 s h p H t) (ht : 0<T) (hu : T<H) :
    X15 p*ff15 s (full15 h)<2 ∧
    2-X15 p*ff15 s (full15 h)≤2/(T:ℚ) := by
  have hp := v.base
  have hh := v.large
  have h1 : (0:ℚ)<p-1 := by
    have h0 : (3:ℚ)≤p := by exact_mod_cast hp
    linarith
  have ht' := v.tpos
  have ht0 : (0:ℚ)<t := by exact_mod_cast ht'
  have hT : (0:ℚ)<T := by exact_mod_cast ht
  have hH : (T:ℚ) < (H:ℚ) := by exact_mod_cast hu
  have hh0 : (0:ℚ)<H := hT.trans hH
  have hslope : 0<ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1) := by
    rw [sub_pos,div_lt_div_iff₀ h1 ht0]
    simpa only [mul_comm] using v.slope
  have hs : ss15 s (full15 h)≤1 := by
    apply (Finset.prod_le_prod (g:=fun _ => (1:ℚ)) (fun i hi => (v.val.full i hi).2.2.1.le)
      (fun i hi => (v.val.full i hi).2.2.2)).trans
    simp
  have hs' : ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1) ≤ 1 := by
    have hf := div_pos (ff_pos15 v.val.full) h1
    have hs1 := div_le_self (ss_pos15 v.val.full).le (by exact_mod_cast ht' : (1:ℚ)≤t)
    linarith
  have hB : 0<B15 p H := (satBounds15 (show 2≤p by omega) (show 2≤H by omega)).1.2.2.1
  have hB' : B15 p H≤2/(T:ℚ) := by
    unfold B15
    exact (div_le_div_of_nonneg_right (Xbounds15 (show 2≤p by omega)).2.2.2 hh0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hT hH.le)
  have hid : 2-X15 p*ff15 s (full15 h) =
      B15 p H*(ss15 s (full15 h)/t - ff15 s (full15 h)/((p:ℚ)-1)) := by
    rw [←v.resonance]
    simp only [join15,core15,A15]; ring
  exact ⟨sub_pos.mp (hid.symm ▸ mul_pos hB hslope),hid.le.trans
    ((mul_le_of_le_one_right hB.le hs').trans hB')⟩

theorem Core15.high_false {s h p H t B T R} (v : Core15 s h p H t)
    (c : Cut15 s h B T) (hR : step15 s.card≤R) (hT : T=B^R)
    (hp : sep15 B T p) (hu : T<H) : False := by
  let C:=top15 p B
  have ht0 : (0:ℚ)<T := by exact_mod_cast c.tpos
  obtain ⟨hC,hCs,hCf,hCe⟩:=top_basic15 v.base c.b c.tpos hp
  obtain ⟨hlt,herr⟩:=v.upper c.tpos hu
  have hpos := ff_pos15 v.val.full
  have hx := (Xbounds15 (show 2≤p by have := v.base;omega)).2.2.1
  have hfle : ff15 s (full15 h)≤2 := by nlinarith
  have hbelow : C.f*ff15 s (full15 h)<2 :=
    (mul_le_mul_of_nonneg_right hCf hpos.le).trans_lt hlt
  have hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ) := by
    rw [join15,show C.s=0 from hCs,zero_mul,add_zero,abs_of_pos (sub_pos.mpr hbelow)]
    have he := mul_le_mul hCe hfle hpos.le (one_div_pos.mpr ht0).le
    have ht : (4:ℚ)≤8^(s.card+1) := by
      rw [pow_succ]
      have : (1:ℚ)≤8^s.card := one_le_pow₀ (by norm_num)
      linarith
    apply le_trans _ (div_le_div_of_nonneg_right ht ht0.le)
    change (X15 p-C.f)*ff15 s (full15 h)≤1/(T:ℚ)*2 at he
    have : (4:ℚ)/T=(2:ℚ)/T+1/(T:ℚ)*2 := by ring
    linarith only [this,he,herr]
  have he := c.freeze hC hR hT hm
  rw [join15,hCs,zero_mul,add_zero] at he
  have hle : ff15 s (app15 B T h)≤ff15 s (full15 h) :=
    Finset.prod_le_prod (fun _ hi => zero_le_one.trans (c.basic hi).1.1)
      (fun _ hi => (c.mid hi).2.2.2.2.1.trans (c.mid hi).2.1)
  exact hbelow.not_ge (he ▸ mul_le_mul_of_nonneg_left hle hC.1)
#print axioms top_basic15
#print axioms Core15.upper
#print axioms Core15.high_false
end OeisA245212
