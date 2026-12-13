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

theorem two19 {p : ℕ} (hp : p.Prime) :
    r17 7 5 (p^2)=((1+2*p+3*p^2:ℚ)/(p^2*3:ℚ))^7/(((1+p+p^2:ℚ)/p^2)^5) := by
  have hs : S (p^2)=1+(p:ℤ)+p^2 := by
    rw [S_step hp 1,S_step hp 0];norm_num [S]
  have hf : F (p^2)=1+2*(p:ℤ)+3*p^2 := by
    rw [F_step hp 1,F_step hp 0,P_pp hp 1,P_pp hp 2];norm_num [F,P];ring
  rw [r17,f17_pp hp,i17_pp,hs,hf];norm_num

theorem low72_29 {p : ℕ} (hp : p.Prime) (hl : 29≤p) :
    9866/10000 ≤ r17 7 5 (p^2) := by
  have h : (29:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [two19 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity

theorem low91_73 {p : ℕ} (hp : p.Prime) (hl : 73≤p) :
    9667/10000 ≤ r17 9 7 (p^1) := by
  have h : (73:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity

theorem low61_73 {p : ℕ} (hp : p.Prime) (hl : 73≤p) :
    9732/10000 ≤ r17 6 5 (p^1) := by
  have h : (73:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf;positivity


#print axioms two19
#print axioms low72_29
#print axioms low91_73
#print axioms low61_73
end OeisA245212
