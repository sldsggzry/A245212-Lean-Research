import A245212Support15
import A245212R16Mass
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

theorem smooth_height16 {Y n : ℕ} (hn : small16 Y n) :
    n ≤ 2^(n.factorization 2) * Y^(J16 n) := by
  let a (p : ℕ) := if p=2 then n.factorization p else 0
  let b (p : ℕ) := if p=2 then 0 else n.factorization p
  have ha : (∑ p ∈ n.primeFactors,a p) ≤ n.factorization 2 := by
    unfold a
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  calc
    _ = ∏ p ∈ n.primeFactors,p^(n.factorization p) := (primeProduct15 hn.1).symm
    _ ≤ ∏ p ∈ n.primeFactors, 2^(a p)*Y^(b p) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨hpr,hd,_⟩:=Nat.mem_primeFactors.mp hp
      by_cases he : p=2
      · simp [a,b,he]
      · simp only [a,b,he,if_false,pow_zero,one_mul]
        exact Nat.pow_le_pow_left (hn.2 p hpr hd) _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)

def cutoff16 (j : ℕ) : ℕ := 2^(3*j*(j+2))

theorem smooth_deep16 {n j : ℕ} (hn : small16 (6*8^j+1) n)
    (hl : cutoff16 j<n) (hr : J16 n<j) : 2^(3*j) ∣ n := by
  suffices h : 3*j≤n.factorization 2 from (Nat.pow_dvd_pow 2 h).trans (Nat.ordProj_dvd n 2)
  by_contra! hh
  apply hl.not_ge
  calc
    _ ≤ _ := smooth_height16 hn
    _ ≤ 2^(3*j)*(8^(j+1))^j := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh.le)
      have hh' : 6*8^j+1 ≤ 8^(j+1) := by
        have ht : 0<8^j := Nat.pow_pos (by decide)
        rw [pow_succ];omega
      exact (Nat.pow_le_pow_left hh' _).trans (Nat.pow_le_pow_right (by positivity) hr.le)
    _ = cutoff16 j := by
      rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,cutoff16]
      congr 1
      ring

theorem deep_mass16 (j : ℕ) {A : Finset ℕ}
    (hA : ∀ n∈A, small16 (6*8^j+1) n) (hD : ∀ n∈A, 2^(3*j) ∣ n) :
    (∑ n∈A,(1:ℚ)/n) ≤ 14/2^j := by
  let f (n : ℕ) := n/2^(3*j)
  have he (n) (hn : n∈A) : 2^(3*j)*f n=n := Nat.mul_div_cancel' (hD n hn)
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro n hn m hm h
    exact ((he n hn).symm.trans (congrArg (fun u => 2^(3*j)*u) h)).trans (he m hm)
  have hf : ∀ b∈A.image f, small16 (6*8^j+1) b := by
    intro b hb
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
    exact (hA n hn).dvd (Nat.div_dvd_of_dvd (hD n hn))
  calc
    _ ≤ ∑ n∈A,W16 n := Finset.sum_le_sum (fun n hn => reciprocal_le16 (hA n hn).1)
    _ = ((1:ℚ)/2)^(3*j)*(∑ b∈A.image f,W16 b) := by
      rw [Finset.sum_image hi,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hb := (hf (f n) (Finset.mem_image_of_mem f hn)).1
      exact (congrArg W16 (he n hn).symm).trans
        ((W16_pp Nat.prime_two hb (3*j)).trans (by simp [atom16]))
    _ ≤ ((1:ℚ)/2)^(3*j)*(14*4^j) := mul_le_mul_of_nonneg_left (smooth_mass16 j hf) (by positivity)
    _ = 14/2^j := by
      rw [div_pow,one_pow,pow_mul,show (2:ℚ)^3=4*2 by norm_num,mul_pow]
      field_simp
#print axioms smooth_height16
#print axioms smooth_deep16
#print axioms deep_mass16
end OeisA245212
