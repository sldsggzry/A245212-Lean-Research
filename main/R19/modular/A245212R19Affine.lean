import A245212Denominator18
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

theorem high7_3 {p e : ℕ} (hp : p.Prime) (hl : 11≤p) (he : 3≤e) :
    1≤r17 7 5 (p^e) := by
  have hl' : (11:ℚ)≤p:=by exact_mod_cast hl
  have he' : (3:ℚ)≤e:=by exact_mod_cast he
  have hx : (7/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 7)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high7_4 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 4≤e) :
    1≤r17 7 5 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  have hx : (7/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 7)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high9_4 {p e : ℕ} (hp : p.Prime) (hl : 11≤p) (he : 4≤e) :
    1≤r17 9 7 (p^e) := by
  have hl' : (11:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  have hx : (9/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high9_5 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 5≤e) :
    1≤r17 9 7 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (5:ℚ)≤e:=by exact_mod_cast he
  have hx : (9/2:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem high6_6 {p e : ℕ} (hp : p.Prime) (hl : 7≤p) (he : 6≤e) :
    1≤r17 6 5 (p^e) := by
  have hl' : (7:ℚ)≤p:=by exact_mod_cast hl
  have he' : (6:ℚ)≤e:=by exact_mod_cast he
  have hx : (6/1:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,one_le_div (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part9_3 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9749/10000≤r17 9 7 (p^3) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (15/4:ℚ)*p≤((3:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=3) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=3))
  have hu : i17 (p^3) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9749:ℚ)/10000≤1-(2/5:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 9)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part6_3 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9624/10000≤r17 6 5 (p^3) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (15/4:ℚ)*p≤((3:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=3) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=3))
  have hu : i17 (p^3) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9624:ℚ)/10000≤1-(3/5:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

theorem part6_4 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9828/10000≤r17 6 5 (p^4) := by
  have hl' : (17:ℚ)≤p:=by exact_mod_cast hl
  have hx : (80/17:ℚ)*p≤((4:ℕ)+1:ℚ)*(p-1:ℚ):=by norm_num;linarith
  have hf:=affine17 (e:=4) hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=4))
  have hu : i17 (p^4) ≤ 17/16 := (i17_lt hp _).le.trans
    ((div_le_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  have hs : (9828:ℚ)/10000≤1-(11/40:ℚ)*t:=by linarith
  refine (mul_le_mul_of_nonneg_right hs (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 6)
  · rw [←h]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

#print axioms high7_3
#print axioms high7_4
#print axioms high9_4
#print axioms high9_5
#print axioms high6_6
#print axioms part9_3
#print axioms part6_3
#print axioms part6_4
end OeisA245212
