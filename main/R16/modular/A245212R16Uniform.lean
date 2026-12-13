import A245212Support15
import A245212R16Height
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

theorem smooth_beyond16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hs : ∀ n∈A, small16 (6*8^j+1) n) (hl : ∀ n∈A, cutoff16 j<n) :
    (∑ n∈A,(1:ℚ)/n) ≤ (196:ℚ)/3/2^j := by
  classical
  let P := fun n => j≤J16 n
  have h1 := multiplicity_tail16 j (A:=A.filter P)
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 := deep_mass16 j (A:=A.filter (fun n => ¬P n))
    (fun n hn => hs n (Finset.mem_filter.mp hn).1) (fun n hn => smooth_deep16
      (hs n (Finset.mem_filter.mp hn).1) (hl n (Finset.mem_filter.mp hn).1)
      (lt_of_not_ge (Finset.mem_filter.mp hn).2))
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  apply (add_le_add h1 h2).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A uniform reciprocal tail with no support restriction. Applies to
the full solution set, including the powers of two. -/
theorem uniform_tail16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, cutoff16 j<n) :
    (∑ n∈A,(1:ℚ)/n) ≤ (308:ℚ)/3/2^j := by
  classical
  let P:=small16 (6*8^j+1)
  have h1 := smooth_beyond16 j (A:=A.filter P) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
    (fun n hn => (Finset.mem_filter.mp hn).2) (fun n hn => hl n (Finset.mem_filter.mp hn).1)
  have h2 := prime_tail16 j (A:=A.filter (fun n => ¬P n))
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h3 : (∑ n∈A with ¬P n, (1:ℚ)/n)≤(112:ℚ)/3/2^j := by
    refine le_trans ?_ h2
    exact Finset.sum_le_sum (fun n hn => reciprocal_le16 (hA n (Finset.mem_filter.mp hn).1).1)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  apply (add_le_add h1 h3).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A computable Cauchy modulus for the reciprocal sum. -/
theorem reciprocal_tail16 (k : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, 2^(3*(k+7)*(k+9))<n) :
    (∑ n∈A,(1:ℚ)/n) < 1/2^k := by
  refine (uniform_tail16 (k+7) hA hl).trans_lt ?_
  rw [pow_add,mul_comm ((2:ℚ)^k),←div_div]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- Explicit counting bound for all solutions up to X, without a support cutoff. -/
theorem count16 (j X : ℕ) (hx : cutoff16 j*2^j≤X) {A : Finset ℕ}
    (hA : ∀ n∈A, Hit16 n) (hu : ∀ n∈A,n≤X) : A.card * 2^j ≤ 104 * X := by
  let P := fun n => n≤cutoff16 j
  let B:=A.filter (fun n => ¬P n)
  have hb : (A.filter P).card ≤ cutoff16 j := by
    have hs : A.filter P ⊆ Finset.Icc 1 (cutoff16 j) := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(hA n (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
    simpa using Finset.card_le_card hs
  have hd := uniform_tail16 j (A:=B) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
    (fun n hn => lt_of_not_ge (Finset.mem_filter.mp hn).2)
  have hb' : (B.card:ℚ)≤X*(∑ n∈B,(1:ℚ)/n) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ ∈ B,(1:ℚ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have h : (0:ℚ)<n := by exact_mod_cast (hA n (Finset.mem_filter.mp hn).1).1
        rw [←mul_div_assoc,mul_one,one_le_div h]
        exact_mod_cast hu n (Finset.mem_filter.mp hn).1
  have hc : (B.card:ℚ)*2^j ≤ 103*X := by
    rw [←le_div_iff₀ (by positivity)]
    refine (hb'.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
    rw [←mul_div_assoc,mul_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hc' : B.card*2^j≤103*X := by exact_mod_cast hc
  rw [←Finset.card_filter_add_card_filter_not P,add_mul]
  exact (Nat.add_le_add ((Nat.mul_le_mul_right _ hb).trans hx) hc').trans (by omega)
#print axioms smooth_beyond16
#print axioms uniform_tail16
#print axioms reciprocal_tail16
#print axioms count16
end OeisA245212
