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

theorem r17sat {p : ℕ} (hp : p.Prime) (u v : ℕ) {e d : ℕ} (hed : e≤d) :
    (f17 (p^e))^u/(p/(p-1:ℚ))^v ≤ r17 u v (p^d) := by
  have hf:=f17_pos (Nat.pow_pos hp.pos (n:=e))
  have hi:=i17_pos (Nat.pow_pos hp.pos (n:=d))
  have hj:=i17_lt hp d
  rw [r17]
  rw [div_le_div_iff₀ (pow_pos (hi.trans hj) _) (pow_pos hi _)]
  exact mul_le_mul (pow_le_pow_left₀ hf.le (f17_mono hp hed) u) (pow_le_pow_left₀ hi.le hj.le v)
    (pow_pos hi _).le (pow_pos (f17_pos (Nat.pow_pos hp.pos)) _).le

theorem parone17 {p : ℕ} (hp : p.Prime) (u v : ℕ) :
    r17 u v (p^1)=((1+2*p:ℚ)/(p*2:ℚ))^u/(((1+p:ℚ)/p)^v) := by
  have hs : S (p^1)=1+(p:ℤ) := by
    rw [S_step hp 0];norm_num [S]
  have hf : F (p^1)=1+2*(p:ℤ) := by
    rw [F_step hp 0,P_pp hp 1];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem partwo17 {p : ℕ} (hp : p.Prime) :
    r17 4 3 (p^2)=((1+2*p+3*p^2:ℚ)/(p^2*3:ℚ))^4/(((1+p+p^2:ℚ)/p^2)^3) := by
  have hs : S (p^2)=1+(p:ℤ)+p^2 := by
    rw [S_step hp 1,S_step hp 0];norm_num [S]
  have hf : F (p^2)=1+2*(p:ℤ)+3*p^2 := by
    rw [F_step hp 1,F_step hp 0,P_pp hp 1,P_pp hp 2];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem loss_one11 {p : ℕ} (hp : p.Prime) (hl : 11≤p) :
    92/100 ≤ r17 4 3 (p^1) := by
  have h : (11:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_one13 {p : ℕ} (hp : p.Prime) (hl : 13≤p) :
    931/1000 ≤ r17 4 3 (p^1) := by
  have h : (13:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_one17 {p : ℕ} (hp : p.Prime) (hl : 17≤p) :
    9459/10000 ≤ r17 4 3 (p^1) := by
  have h : (17:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_two5 {p : ℕ} (hp : p.Prime) (hl : 5≤p) :
    906/1000 ≤ r17 4 3 (p^2) := by
  have h : (5:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [partwo17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_two11 {p : ℕ} (hp : p.Prime) (hl : 11≤p) :
    962/1000 ≤ r17 4 3 (p^2) := by
  have h : (11:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [partwo17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem loss_sx13 {p : ℕ} (hp : p.Prime) (hl : 13≤p) :
    85/100 ≤ r17 6 5 (p^1) := by
  have h : (13:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

#print axioms r17sat
#print axioms parone17
#print axioms partwo17
#print axioms loss_one11
#print axioms loss_one13
#print axioms loss_one17
#print axioms loss_two5
#print axioms loss_two11
#print axioms loss_sx13
end OeisA245212
