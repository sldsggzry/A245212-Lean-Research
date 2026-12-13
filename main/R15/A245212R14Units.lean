import A245212R13All
import A245212R14Barrier
import A245212R14Transfer

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The branch of paired14 with no donors, including primes dividing tau. -/
def Dry14 (n : ℕ) := ∀ p ∈ n.primeFactors, (¬(p:ℤ) ∣ F n) ∧ (¬(p:ℤ) ∣ S n)

theorem Mirror14.reduce {M m n N : ℕ} (h : Mirror14 M n N) (hd : m ∣ M) :
    Mirror14 m n N := by
  have hc := Int.natCast_dvd_natCast.mpr hd
  exact ⟨h.number.of_dvd hd,h.tau.of_dvd hd,h.first.of_dvd hc,h.second.of_dvd hc,
    h.third.of_dvd hc,h.px,h.py,h.pz⟩

theorem selfUnits14 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p^e) ≡ 1 [ZMOD (p:ℤ)] ∧ S (p^e) ≡ 1 [ZMOD (p:ℤ)] := by
  induction e with
  | zero => norm_num [F,P,S,Int.ModEq]
  | succ e ih =>
    have hh : (p:ℤ) ≡ 0 [ZMOD (p:ℤ)] := by simp [Int.ModEq]
    have ht := hh.pow (e+1)
    rw [zero_pow (by omega)] at ht
    rw [F_step hp,P_pp hp,S_step hp]
    exact ⟨by simpa only [zero_mul,add_zero] using ih.1.add (ht.mul_right ((e+1:ℕ)+1:ℤ)),
      by simpa only [add_zero] using ih.2.add ht⟩

/-- The new prime lies beyond both old factors and their sum.
It witnesses the precise failure of the moving modulus. -/
theorem last_prime14 {p n e : ℕ} (hp : p.Prime) (hn : 0<n) (he : 0<e)
    (hb : n<p) (hs : F n+S n < (p:ℤ)) :
    (¬ (p:ℤ) ∣ F (n*p^e)) ∧ (¬ (p:ℤ) ∣ S (n*p^e)) ∧ (¬ (p:ℤ) ∣ D (n*p^e)) := by
  have hcp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hb)
  obtain ⟨hf,hg⟩:=selfUnits14 hp e
  have hF : F (n*p^e) ≡ F n [ZMOD (p:ℤ)] := by
    rw [F_mul (hcp.symm.pow_right _)]
    simpa only [mul_one] using hf.mul_left (F n)
  have hS : S (n*p^e) ≡ S n [ZMOD (p:ℤ)] := by
    rw [S_mul (hcp.symm.pow_right _)]
    simpa only [mul_one] using hg.mul_left (S n)
  have h₁ := f5_pos hn
  have h₂ := s5_pos hn
  have hsmall (x : ℤ) (hx : 0<x) (hy : x < (p:ℤ)) : ¬ (p:ℤ) ∣ x := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hx.ne') (by omega)
  refine ⟨fun hd => hsmall _ h₁ (by omega) (hF.dvd_iff.mp hd),
    fun hd => hsmall _ h₂ (by omega) (hS.dvd_iff.mp hd),?_⟩
  intro hD
  have hd : p ∣ n*p^e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') _
  have hP : (p:ℤ) ∣ 2*P (n*p^e) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _) _
  have ht := dvd_sub hP hD
  rw [D_eq (Nat.mul_pos hn (Nat.pow_pos hp.pos)),
    show ∀ x y z : ℤ, 2*x-(2*x-y-z)=y+z from fun _ _ _ => by ring] at ht
  exact hsmall _ (add_pos h₁ h₂) hs ((hF.add hS).dvd_iff.mp ht)

theorem dry_step14 {p n e M : ℕ} (hp : p.Prime) (hn : 0<n) (he : 0<e)
    (hb : n<p) (hs : F n+S n < (p:ℤ)) (h : Dry14 n) (hw : Mirror14 (M*n) n (n*p^e)) :
    Dry14 (n*p^e) ∧ ∃ q ∈ (n*p^e).primeFactors, ¬(q:ℤ) ∣ D (n*p^e) := by
  obtain ⟨hf,hg,hD⟩:=last_prime14 hp hn he hb hs
  have hset : (n*p^e).primeFactors = n.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul hn.ne' (Nat.pow_pos hp.pos).ne',Nat.primeFactors_prime_pow he.ne' hp]
  refine ⟨?_,p,by simp [hset],hD⟩
  intro q hq
  rw [hset,Finset.mem_union,Finset.mem_singleton] at hq
  rcases hq with hq|rfl
  · have hq' := hw.reduce (dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq).2.1 M)
    rw [hq'.second.dvd_iff,hq'.third.dvd_iff]
    exact h q hq
  · exact ⟨hf,hg⟩
#print axioms Mirror14.reduce
#print axioms selfUnits14
#print axioms last_prime14
#print axioms dry_step14
end OeisA245212
