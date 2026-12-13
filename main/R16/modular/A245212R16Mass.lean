import A245212Support15
import A245212R16Shell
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

theorem window16 (d j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hu : ∀ n∈A, small16 (6*8^(j+d)+1) n) (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (112:ℚ)/3/2^j := by
  classical
  induction d generalizing j A with
  | zero =>
    have hh : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun n hn => hl n hn (hu n hn))
    rw [hh,Finset.sum_empty];positivity
  | succ d ih =>
    let P := small16 (6*8^(j+1)+1)
    have h1 := shell16 j (A:=A.filter P) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
      (fun n hn => (Finset.mem_filter.mp hn).2) (fun n hn => hl n (Finset.mem_filter.mp hn).1)
    have h2 := ih (j+1) (A:=A.filter (fun n => ¬P n)) (fun n hn => hA n (Finset.mem_filter.mp hn).1)
      (fun n hn => by rw [show j+1+d=j+d.succ by omega];exact hu n (Finset.mem_filter.mp hn).1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    rw [←Finset.sum_filter_add_sum_filter_not A P]
    apply (add_le_add h1 h2).trans
    rw [pow_succ];field_simp
    norm_num

/-- The shell estimate holds simultaneously over all upper endpoints.
Neither exponents nor the number of distinct primes have been bounded. -/
theorem prime_tail16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (112:ℚ)/3/2^j := by
  refine window16 (A.sup id) j hA ?_ hl
  intro n hn
  refine ⟨(hA n hn).1,?_⟩
  intro p hp hd
  have hle : p≤A.sup id :=
    (Nat.le_of_dvd (hA n hn).1 hd).trans (Finset.le_sup (f:=id) hn)
  have he := (Nat.lt_two_pow_self (n:=j+A.sup id)).trans_le
    (Nat.pow_le_pow_left (by decide : 2≤8) _)
  omega

theorem weighted_mass16 {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n) :
    (∑ n∈A,W16 n) ≤ (154:ℚ)/3 := by
  classical
  let P:=small16 (6*8^0+1)
  have h1 := smooth_mass16 0 (A:=A.filter P) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 := prime_tail16 0 (A:=A.filter (fun n => ¬P n))
    (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  exact (add_le_add h1 h2).trans (by norm_num)

theorem reciprocal_le16 {n : ℕ} (hn : 0<n) : (1:ℚ)/n≤W16 n := by
  unfold W16
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

theorem multiplicity_tail16 (r : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hl : ∀ n∈A, r≤J16 n) :
    (∑ n∈A, (1:ℚ)/n) ≤ (154:ℚ)/3/2^r := by
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  refine le_trans ?_ (weighted_mass16 hA)
  apply Finset.sum_le_sum
  intro n hn
  rw [div_mul_eq_mul_div,one_mul,W16]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hl n hn)) (by positivity)

/-- Effective tail using the old cap, included for comparison only. -/
theorem cap_tail16 (r : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hnd : ∀ n∈A, ¬∃ k : ℕ, n=2^k) (hl : ∀ n∈A, supportCap15 r<n) :
    (∑ n∈A, (1:ℚ)/n) ≤ (154:ℚ)/3/2^r := by
  apply multiplicity_tail16 r hA
  intro n hn
  have hneg : ¬n.primeFactors.card≤r := fun h => (hl n hn).not_ge
    (distinct_support_height15 (hA n hn).1 (hA n hn).2 (hnd n hn) h)
  have := J16_support n
  omega
#print axioms window16
#print axioms prime_tail16
#print axioms weighted_mass16
#print axioms reciprocal_le16
#print axioms multiplicity_tail16
#print axioms cap_tail16
end OeisA245212
