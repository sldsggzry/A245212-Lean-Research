import A245212R13All
import A245212R14Units

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem dry_mirrors14 {M n : ℕ} (hM : 0<M) (hn : 0<n) (h : Dry14 n) (r : ℕ) :
    ∃ b : ℕ, Odd b ∧ n.Coprime b ∧ (∃ u : ℕ, b=u^24) ∧ b.primeFactors.card=r ∧
      Mirror14 M n (n*b) ∧ Dry14 (n*b) ∧
      (0<r → ∃ q ∈ (n*b).primeFactors, ¬(q:ℤ) ∣ D (n*b)) := by
  induction r with
  | zero =>
    refine ⟨1,odd_one,Nat.coprime_one_right _,⟨1,by norm_num⟩,by simp,?_,by rw [mul_one];exact h,by omega⟩
    rw [mul_one]
    constructor <;> rfl
  | succ r ih =>
    obtain ⟨b,hb,hc,⟨u,hu⟩,hcard,hmir,hdr,_⟩:=ih
    have hb' : 0<b := by rw [Nat.odd_iff] at hb;omega
    have hnb := Nat.mul_pos hn hb'
    obtain ⟨p,hpl,hp⟩:=Nat.exists_infinite_primes (n*b+M*(n*b)+(F (n*b)+S (n*b)).natAbs+4)
    have hp3 : 3<p := by omega
    have hM' := Nat.mul_pos hM hnb
    have hcM := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM' (by omega : M*(n*b)<p))
    have hcn := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hnb (by omega : n*b<p))
    obtain ⟨e,he,h24,hh,_⟩:=mirror_step14 hp hp3 hnb hM' hcM hcn
    obtain ⟨hu',hD⟩:=dry_step14 hp hnb he (by omega) (by omega) hdr hh
    have hcp := (hcn.of_dvd_right (dvd_mul_right n b)).symm.pow_right e
    have hcb := (hcn.of_dvd_right (dvd_mul_left b n)).symm.pow_right e
    refine ⟨b*p^e,hb.mul (hp.odd_of_ne_two (by omega)).pow,hc.mul_right hcp,?_,?_,?_,?_,?_⟩
    · obtain ⟨v,hv⟩:=h24
      exact ⟨u*p^v,by rw [hu,hv,mul_pow,← pow_mul,mul_comm v]⟩
    · rw [Nat.primeFactors_mul hb'.ne' (Nat.pow_pos hp.pos).ne',
        Finset.card_union_of_disjoint hcb.disjoint_primeFactors,Nat.primeFactors_prime_pow he.ne' hp,
        Finset.card_singleton,hcard]
    · rw [← mul_assoc];exact hmir.trans (hh.reduce (dvd_mul_right _ _))
    · rw [← mul_assoc];exact hu'
    · intro _; rw [← mul_assoc];exact hD

theorem dry_pow14 (k : ℕ) : Dry14 (2^k) := by
  intro p hp
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp at hp
  · rw [Nat.primeFactors_prime_pow hk.ne' prime_two,Finset.mem_singleton] at hp
    subst p
    exact no_self14 prime_two k

/-- A rigorous limit of the combined sieve. For every fixed modulus,
even testing the full residue vector, signed projective coordinates,
and every prime's donor pattern still admits false positives. A
prime of the candidate itself detects the obstruction. -/
theorem unit_barrier14 {M : ℕ} (hM : 0<M) (k r : ℕ) :
    ∃ b : ℕ, Odd b ∧ (∃ u : ℕ, b=u^24) ∧ b.primeFactors.card=r+1 ∧
      Mirror14 M (2^k) (2^k*b) ∧ Dry14 (2^k*b) ∧
      (M:ℤ) ∣ D (2^k*b) ∧ 2*X14 (2^k*b) ≡ Y14 (2^k*b)+Z14 (2^k*b) [ZMOD 3] ∧
      (∃ p ∈ (2^k*b).primeFactors, ¬(p:ℤ) ∣ D (2^k*b)) ∧
      a (2^k*b) ≠ (σ 1 (2^k*b) : ℤ) := by
  have hn : 0<2^k := by positivity
  obtain ⟨b,hb,_,hpow,hcard,h,hd,hw⟩:=dry_mirrors14 hM hn (dry_pow14 k) (r+1)
  have hb0 : 0<b := by rw [Nat.odd_iff] at hb;omega
  have hw' := hw (by omega)
  refine ⟨b,hb,hpow,hcard,h,hd,?_,h.ternary hn (power_of_two k),hw',?_⟩
  · have h0 : D (2^k)=0 := sub_eq_zero.mpr (power_of_two k)
    exact (h.defect hn (Nat.mul_pos hn hb0)).dvd_iff.mpr (by rw [h0];exact dvd_zero _)
  · intro ha
    obtain ⟨p,_,hp⟩:=hw'
    exact hp (by rw [show D (2^k*b)=0 from sub_eq_zero.mpr ha];exact dvd_zero _)
#print axioms dry_mirrors14
#print axioms dry_pow14
#print axioms unit_barrier14
end OeisA245212
