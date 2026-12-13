import A245212Support15
import A245212R16Ray
import A245212R16Smooth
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

theorem small16.dvd {Y b n : ℕ} (hn : small16 Y n) (hb : b ∣ n) : small16 Y b :=
  ⟨Nat.pos_of_dvd_of_pos hb hn.1,fun p hp hd => hn.2 p hp (hd.trans hb)⟩

theorem carve16 {L n : ℕ} (hn : 0<n) (hx : ¬small16 (6*L+1) n) :
    ∃ b ∈ n.divisors, Ray16 L b n := by
  have hh : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 6*L+1<p := by
    by_contra! h
    exact hx ⟨hn,h⟩
  obtain ⟨p,hp,hd,hg⟩:=hh
  have he:= Nat.ordProj_mul_ordCompl_eq_self n p
  refine ⟨n/p^(n.factorization p),Nat.mem_divisors.mpr
    ⟨⟨p^(n.factorization p),he.symm.trans (Nat.mul_comm _ _)⟩,hn.ne'⟩,
    n.factorization p,support_pos (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩),
    p,hp,hg,Nat.coprime_ordCompl hp hn.ne',he.symm⟩

theorem shell16 (j : ℕ) {A : Finset ℕ} (hA : ∀ n∈A, Hit16 n)
    (hu : ∀ n∈A, small16 (6*8^(j+1)+1) n) (hl : ∀ n∈A, ¬small16 (6*8^j+1) n) :
    (∑ n∈A,W16 n) ≤ (56:ℚ)/3/2^j := by
  classical
  let L:ℕ:=8^j
  have hL : 0<L := Nat.pow_pos (by decide)
  let B:= A.biUnion (fun n => n.divisors)
  have hB (b) (hb : b∈B) : small16 (6*8^(j+1)+1) b := by
    obtain ⟨n,hn,hd⟩:=Finset.mem_biUnion.mp hb
    exact (hu n hn).dvd (Nat.mem_divisors.mp hd).1
  calc
    (∑ n∈A,W16 n) ≤ ∑ n∈A,∑ b∈B, if Ray16 L b n then W16 n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨b,hb,hr⟩:=carve16 (hA n hn).1 (hl n hn)
      have hbm : b∈B := Finset.mem_biUnion.mpr ⟨n,hn,hb⟩
      have hnon : ∀ x∈B, 0 ≤ if Ray16 L x n then W16 n else 0 := by
        intro x _
        split_ifs
        · exact (W16_pos (hA n hn).1).le
        · exact le_rfl
      have ht := Finset.single_le_sum hnon hbm
      rw [if_pos (show Ray16 L b n from hr)] at ht
      exact ht
    _ = ∑ b∈B, ∑ n∈A with Ray16 L b n, W16 n := by
      rw [Finset.sum_comm];simp only [Finset.sum_filter]
    _ ≤ ∑ b∈B, (1/(3*L:ℚ))*W16 b := by
      apply Finset.sum_le_sum
      intro b hb
      exact ray_mass16 hL (hB b hb).1
        (fun n hn => hA n (Finset.mem_filter.mp hn).1) (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ (1/(3*L:ℚ))*(14*4^(j+1)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (smooth_mass16 (j+1) hB) (by positivity)
    _ = (56:ℚ)/3/2^j := by
      unfold L;push_cast
      rw [pow_succ,show (8:ℚ)^j=4^j*2^j by rw [←mul_pow];norm_num]
      field_simp
      ring
#print axioms small16.dvd
#print axioms carve16
#print axioms shell16
end OeisA245212
