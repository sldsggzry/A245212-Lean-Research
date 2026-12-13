import A245212Round7
import A245212R17Basic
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

theorem local_formula17 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℚ)-1)*((e:ℚ)+1)*(f17 (p^e)-1)=(e:ℚ)+1-i17 (p^e) := by
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  have h1 : ((p:ℤ)-1)*F (p^e)+S (p^e)=((e:ℤ)+1)*(p:ℤ)^(e+1) := by
    have hg := L_pp hp e
    unfold L H at hg
    rw [P_pp hp] at hg
    rw [pow_succ];linarith only [hg]
  have h2 : ((p:ℚ)-1)*F (p^e)+S (p^e)=((e:ℚ)+1)*(p:ℚ)^(e+1) := by exact_mod_cast h1
  rw [f17_pp hp,i17_pp]
  rw [pow_succ] at h2
  field_simp
  linarith only [h2]

theorem affine17 {p e : ℕ} (hp : p.Prime) {r : ℚ} (hr : 1≤r)
    (h : r*p ≤ (e+1:ℚ)*(p-1:ℚ)) :
    1+(r-1)/r*(i17 (p^e)-1) ≤ f17 (p^e) := by
  have h1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hr0 : 0<r := by linarith
  have hi := (lt_div_iff₀ (by linarith : (0:ℚ)<p-1)).mp (i17_lt hp e)
  have hk : r*i17 (p^e) ≤ (e+1:ℚ) := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℚ)<p-1)
    linarith only [h,mul_le_mul_of_nonneg_left hi.le hr0.le]
  have hp0 : (0:ℚ)<((p:ℚ)-1)*((e:ℚ)+1) := by
    exact mul_pos (by linarith) (by positivity)
  have hw : (p-1:ℚ)*(i17 (p^e)-1) ≤ 1 := by linarith only [hi]
  field_simp
  apply le_of_mul_le_mul_left _ hp0
  linarith only [congrArg (fun x : ℚ => r*x) (local_formula17 hp e),hk,
    mul_le_mul_of_nonneg_left hw (show 0≤(r-1)*(e+1:ℚ) from mul_nonneg (by linarith) (by positivity))]

theorem weighted17 {n : ℕ} (hn : 0<n) (hf : 1+3/4*(i17 n-1)≤f17 n) :
    1≤d17 n := by
  have hi:=i17_one hn
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [d17,r17,one_le_div (pow_pos (i17_pos hn) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 4)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf
    positivity
  · rw [←h];linarith

theorem quartic17 {p e : ℕ} (hp : p.Prime) (hl : 3≤p) (he : 4≤e)
    (h : 5≤p ∨ 5≤e) : 1≤d17 (p^e) := by
  apply weighted17 (Nat.pow_pos hp.pos)
  have hp3 : (3:ℚ)≤p := by exact_mod_cast hl
  have he4 : (4:ℚ)≤e := by exact_mod_cast he
  have hm : 4*(p:ℚ) ≤ (e+1:ℚ)*(p-1:ℚ) := by
    rcases h with h|h
    · have hh : (5:ℚ)≤p := by exact_mod_cast h
      nlinarith
    · have hh : (5:ℚ)≤e := by exact_mod_cast h
      nlinarith
  simpa only [show (4:ℚ)-1=3 by norm_num] using (affine17 hp (by norm_num) hm)

theorem sextic17 {p e : ℕ} (hp : p.Prime) (hl : 3≤p) (he : 8≤e) :
    1≤g17 (p^e) := by
  have hp3 : (3:ℚ)≤p := by exact_mod_cast hl
  have he8 : (8:ℚ)≤e := by exact_mod_cast he
  have hf := affine17 (e:=e) hp (by norm_num : (1:ℚ)≤6) (by nlinarith)
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [g17,r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf
    positivity
  · rw [←h];linarith

theorem quartic_rough17 {p : ℕ} (hp : p.Prime) (hl : 11≤p) (e : ℕ) :
    9/10 ≤ d17 (p^e) := by
  have hn : 0<p^e := Nat.pow_pos hp.pos
  have h11 : (11:ℚ)≤p := by exact_mod_cast hl
  have hi : i17 (p^e)≤10/9 := (i17_lt hp e).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  have hz := z17_min hn
  rw [z17,r17,one_le_div (pow_pos (i17_pos hn) _),pow_one] at hz
  rw [d17,r17,le_div_iff₀ (pow_pos (i17_pos hn) _)]
  have hs:=pow_le_pow_left₀ (i17_pos hn).le hz 2
  linarith only [hs,mul_le_mul_of_nonneg_right hi (sq_nonneg (i17 (p^e)))]

theorem sextic_five17 {p : ℕ} (hp : p.Prime) (hl : 7≤p) : 85/100 ≤ g17 (p^5) := by
  have hn : 0<p^5 := Nat.pow_pos hp.pos
  have h7 : (7:ℚ)≤p := by exact_mod_cast hl
  have hi : i17 (p^5)≤7/6 := (i17_lt hp 5).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  have hf:=affine17 (e:=5) hp (by norm_num : (1:ℚ)≤4) (by norm_num;linarith)
  have hf' : 19/20*i17 (p^5)≤f17 (p^5) := by linarith only [hi,hf]
  have hd:=quartic17 (e:=5) hp (by omega) (by decide) (Or.inr le_rfl)
  rw [d17,r17,one_le_div (pow_pos (i17_pos hn) _)] at hd
  rw [g17,r17,le_div_iff₀ (pow_pos (i17_pos hn) _)]
  have hi0:=i17_pos hn
  have hs:=pow_le_pow_left₀ (by positivity) hf' 2
  have hm:=mul_le_mul hd hs (by positivity) (by positivity)
  linarith only [hm,show 0≤ i17 (p^5)^5 by positivity]
#print axioms local_formula17
#print axioms affine17
#print axioms weighted17
#print axioms quartic17
#print axioms sextic17
#print axioms quartic_rough17
#print axioms sextic_five17
end OeisA245212
