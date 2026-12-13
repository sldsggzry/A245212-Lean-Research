import A245212Support15
import A245212R16Peel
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

def small16 (Y n : ℕ) := 0<n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p≤Y

theorem pair_bank16 {U C} (b : Bank16 U C) (k : ℕ) :
    Bank16 (insert (6*k+7) (insert (6*k+5) U)) (C*((6:ℚ)*k+7)/(6*k+3:ℚ)) := by
  have hb := (b.add (show 3≤6*k+5 by omega)).add (show 3≤6*k+7 by omega)
  push_cast at hb
  convert hb using 1
  have he1 : (6:ℚ)*k+7-2=6*k+5 := by ring
  have he2 : (6:ℚ)*k+5-2=6*k+3 := by ring
  rw [he1,he2]
  field_simp

theorem sixth_full16 {U : Finset ℕ} {k : ℕ}
    (h : ∀ p : ℕ, p.Prime → p≤6*k+1 → p∈U) (hp : 2∈U) (hq : 3∈U) :
    ∀ p : ℕ, p.Prime → p≤6*(k+1)+1 → p∈insert (6*k+7) (insert (6*k+5) U) := by
  intro p hpr hle
  rw [Finset.mem_insert,Finset.mem_insert]
  by_cases hh : p≤6*k+1
  · exact Or.inr (Or.inr (h p hpr hh))
  by_cases h2 : 2 ∣ p
  · have he : 2=p := (Nat.dvd_prime hpr).mp h2 |>.resolve_left (by decide)
    exact Or.inr (Or.inr (he ▸ hp))
  by_cases h3 : 3 ∣ p
  · have he : 3=p := (Nat.dvd_prime hpr).mp h3 |>.resolve_left (by decide)
    exact Or.inr (Or.inr (he ▸ hq))
  omega

theorem pair_cube16 {k C : ℚ} (hk : 0≤k) (hc : C^3≤14^3*k^2) :
    (C*(6*k+7)/(6*k+3))^3 ≤ 14^3*(k+1)^2 := by
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(6*k+7)^3)).trans
  nlinarith [sq_nonneg k,show 0≤k^3 by positivity]

theorem some_bank16 (k : ℕ) (hk : 1≤k) :
    ∃ U C, (∀ p : ℕ, p.Prime → p≤6*k+1 → p∈U) ∧ Bank16 U C ∧ C^3≤14^3*(k:ℚ)^2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have b2 : Bank16 (insert 2 ∅) 2 := by
      have h := Bank16.base.peel Nat.prime_two (by norm_num [atom16]) (by norm_num [atom16])
      norm_num [atom16] at h
      exact h
    have b3 := b2.add (by decide : 3≤(3:ℕ))
    have b7 := pair_bank16 b3 0
    norm_num at b7
    refine ⟨_,_,?_,b7,by norm_num⟩
    intro p hpr hle
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have h2 : 2 ∣ p → p=2 := fun hh => ((Nat.dvd_prime hpr).mp hh |>.resolve_left (by decide)).symm
    have := hpr.two_le
    omega
  | succ k hk ih =>
    obtain ⟨U,C,hU,hB,hC⟩:=ih
    refine ⟨_,_,?_,pair_bank16 hB k,?_⟩
    · exact sixth_full16 hU (hU 2 Nat.prime_two (by omega)) (hU 3 Nat.prime_three (by omega))
    · push_cast
      exact pair_cube16 (by positivity) hC

theorem smooth_mass16 (j : ℕ) {A : Finset ℕ} (h : ∀ n∈A, small16 (6*8^j+1) n) :
    (∑ n∈A, W16 n) ≤ 14*4^j := by
  obtain ⟨U,C,hU,hB,hC⟩:=some_bank16 (8^j) (Nat.pow_pos (by decide))
  have hs : ∀ n∈A,smooth16 U n := fun n hn =>
    ⟨(h n hn).1,fun p hp hd => hU p hp ((h n hn).2 p hp hd)⟩
  apply (hB A hs).trans
  have hc : C^3≤(14*4^j)^3 := by
    push_cast at hC
    rw [mul_pow,←pow_mul,mul_comm j,pow_mul]
    rw [←pow_mul,mul_comm j,pow_mul] at hC
    norm_num at hC ⊢
    exact hC
  by_contra! hgt
  exact hc.not_gt (pow_lt_pow_left₀ hgt (by positivity) (by decide))
#print axioms pair_bank16
#print axioms sixth_full16
#print axioms pair_cube16
#print axioms some_bank16
#print axioms smooth_mass16
end OeisA245212
