import A245212Radical22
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


theorem tailS23 {M:ℤ} {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(S n-n) ≤ (n.primeFactors.card:ℤ)*S n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [S]
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp] at hm ⊢
    have h0:=hm p (mem_singleton_self _)
    have h1:=mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr (sigma_base6 hn))
    rw [card_singleton,Nat.cast_one,one_mul]
    have h2:=S_geom hp e
    rw [pow_succ] at h2
    push_cast at h1
    push_cast
    linarith only [h1,h2]
  | coprime x y hx hy hc ix iy =>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    rw [Nat.primeFactors_mul hx'.ne' hy'.ne'] at hm ⊢
    rw [card_union_of_disjoint hc.disjoint_primeFactors,Nat.cast_add,Nat.cast_mul,S_mul hc]
    have h1:=mul_le_mul_of_nonneg_right (ix hx' (fun p hp=>hm p (mem_union_left _ hp))) (s5_pos hy').le
    have h2:=mul_le_mul_of_nonneg_right (iy hy' (fun p hp=>hm p (mem_union_right _ hp))) (Int.natCast_nonneg x)
    have h3:=mul_le_mul_of_nonneg_right (sigma_base6 hx')
      (mul_nonneg (Int.natCast_nonneg y.primeFactors.card) (s5_pos hy').le)
    linarith only [h1,h2,h3]

theorem tailF23 {M:ℤ} (hM:0≤M) {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(F n-P n) ≤ (n.primeFactors.card:ℤ)*F n := by
  have hd : F n≤(n.divisors.card:ℤ)*S n := by
    rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hl:=Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hi))
    rw [P,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Int.natCast_nonneg _)
  apply le_of_mul_le_mul_right _ (s5_pos hn)
  rw [P]
  have h1:=mul_le_mul_of_nonneg_right (tailS23 hn hm) (f5_pos hn).le
  have h2:=mul_le_mul_of_nonneg_right hd (mul_nonneg hM (Int.natCast_nonneg n))
  linarith only [h1,h2]

#print axioms tailS23
#print axioms tailF23
end OeisA245212
