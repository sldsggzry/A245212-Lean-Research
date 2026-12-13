import A245212Support15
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

/-- Total multiplicity of odd primes only. -/
def J16 (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, if p=2 then 0 else n.factorization p

def W16 (n : ℕ) : ℚ := (2:ℚ)^(J16 n)/n
def atom16 (p : ℕ) : ℚ := if p=2 then 1/2 else 2/(p:ℚ)

theorem J16_one : J16 1=0 := by simp [J16]
theorem W16_one : W16 1=1 := by norm_num [W16,J16_one]

theorem W16_pos {n : ℕ} (hn : 0<n) : 0<W16 n := by unfold W16;positivity

theorem J16_prime {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    J16 (p*n)=(if p=2 then 0 else 1)+J16 n := by
  unfold J16
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne',hp.primeFactors,Finset.singleton_union]
  have hbase : (∑ q ∈ insert p n.primeFactors, if q=2 then 0 else n.factorization q) =
      ∑ q ∈ n.primeFactors, if q=2 then 0 else n.factorization q := by
    by_cases h : p ∈ n.primeFactors
    · rw [Finset.insert_eq_of_mem h]
    have hd : ¬p ∣ n := fun h' => h (Nat.mem_primeFactors.mpr ⟨hp,h',hn.ne'⟩)
    rw [Finset.sum_insert h,Nat.factorization_eq_zero_of_not_dvd hd,ite_self,zero_add]
  have hprime : (∑ q ∈ insert p n.primeFactors, if p=q then (if p=2 then 0 else 1:ℕ) else 0) =
      (if p=2 then 0 else 1) := by simp
  rw [←hbase,←hprime,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.factorization_mul hp.ne_zero hn.ne',hp.factorization,Finsupp.add_apply,Finsupp.single_apply]
  split_ifs <;> simp_all

theorem W16_prime {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    W16 (p*n)=atom16 p*W16 n := by
  rw [W16,J16_prime hp hn,Nat.cast_mul,pow_add,W16]
  by_cases hp2 : p=2
  · subst p;norm_num [atom16];ring
  · simp only [hp2,if_false,pow_one,atom16];ring

theorem W16_pp {p n : ℕ} (hp : p.Prime) (hn : 0<n) (e : ℕ) :
    W16 (p^e*n)=(atom16 p)^e*W16 n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,W16_prime hp (Nat.mul_pos (Nat.pow_pos hp.pos) hn),ih,pow_succ];ring

theorem J16_support (n : ℕ) : n.primeFactors.card ≤ J16 n+1 := by
  have hh : (n.primeFactors.erase 2).card≤J16 n := by
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, if p=2 then 0 else n.factorization p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hp
        rw [if_neg hne];exact support_pos hm
      _ ≤ J16 n := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  by_cases h : 2∈n.primeFactors
  · rw [Finset.card_erase_of_mem h] at hh;omega
  · rw [Finset.erase_eq_of_notMem h] at hh;omega
#print axioms J16_one
#print axioms W16_one
#print axioms W16_pos
#print axioms J16_prime
#print axioms W16_prime
#print axioms W16_pp
#print axioms J16_support
end OeisA245212
