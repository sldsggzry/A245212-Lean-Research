import A245212R13All
import A245212R14Neutral
import A245212R14Screen

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- A simultaneous modular shadow. No equality of integers is asserted. -/
structure Mirror14 (M n N : ℕ) : Prop where
  number : N ≡ n [MOD M]
  tau : N.divisors.card ≡ n.divisors.card [MOD M]
  first : P N ≡ P n [ZMOD (M:ℤ)]
  second : F N ≡ F n [ZMOD (M:ℤ)]
  third : S N ≡ S n [ZMOD (M:ℤ)]
  px : X14 N ≡ X14 n [ZMOD 3]
  py : Y14 N ≡ Y14 n [ZMOD 3]
  pz : Z14 N ≡ Z14 n [ZMOD 3]

theorem Mirror14.trans {M n u v : ℕ} (h : Mirror14 M n u) (k : Mirror14 M u v) :
    Mirror14 M n v :=
  ⟨k.number.trans h.number,k.tau.trans h.tau,k.first.trans h.first,k.second.trans h.second,k.third.trans h.third,
   k.px.trans h.px,k.py.trans h.py,k.pz.trans h.pz⟩

theorem Mirror14.defect {M n N : ℕ} (h : Mirror14 M n N) (hn : 0<n) (hN : 0<N) :
    D N ≡ D n [ZMOD (M:ℤ)] := by
  rw [D_eq hN,D_eq hn]
  exact ((h.first.mul_left 2).sub h.second).sub h.third

theorem Mirror14.ternary {M n N : ℕ} (h : Mirror14 M n N) (hn : 0<n)
    (ha : a n = (σ 1 n : ℤ)) : 2*X14 N ≡ Y14 N + Z14 N [ZMOD 3] :=
  ((h.px.mul_left 2).trans (signed_ternary14 hn ha)).trans (h.py.add h.pz).symm

theorem neutral_ternary14 {p e : ℕ} (hp : p.Prime) (hp3 : 3<p) (he : 24 ∣ e) :
    x14 p e ≡ 1 [ZMOD 3] ∧ y14 p e ≡ 1 [ZMOD 3] ∧ z14 p e ≡ 1 [ZMOD 3] := by
  have hn : ¬3 ∣ p :=
    fun hd => (show (3:ℕ)≠p by omega) ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide))
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
  · have ht := (coeffUnit14 ((e:ℤ)+1) ((p/3:ℕ):ℤ) (by omega)).symm
    simp only [x14,y14,z14,h,one_ne_zero,show (1:ℕ)≠2 by decide,false_and,↓reduceIte]
    exact ⟨Int.ModEq.refl _,ht.trans (by rw [Int.ModEq];omega),Int.ModEq.refl _⟩
  · have h2 : e%2=0 := by omega
    have hx : x14 p e=(e:ℤ)+1 := by simp [x14,h,h2]
    have hy : y14 p e= -((e:ℤ)+2) := by simp [y14,h,h2]
    have hz : z14 p e=1 := by simp [z14,h,h2]
    rw [hx,hy,hz]
    exact ⟨by rw [Int.ModEq];omega,by rw [Int.ModEq];omega,Int.ModEq.refl _⟩

theorem mirror_step14 {M p n : ℕ} (hp : p.Prime) (hp3 : 3<p)
    (hn : 0<n) (hM : 0<M) (hc : p.Coprime M) (hd : p.Coprime n) :
    ∃ e : ℕ, 0<e ∧ 24 ∣ e ∧ Mirror14 M n (n*p^e) ∧
      a (n*p^e) ≠ (σ 1 (n*p^e) : ℤ) := by
  obtain ⟨e,he,h24,he',hq,ha⟩:=neutral_choice14 hp hp3 hn hM hc hd
  obtain ⟨hu,hP,hF,hS⟩:=neutral_block14 hp he' hq
  obtain ⟨hx,hy,hz⟩:=neutral_ternary14 hp hp3 h24
  have ht := hd.symm.pow_right e
  have hpe : 0<p^e := Nat.pow_pos hp.pos
  refine ⟨e,he,h24,?_,ha⟩
  constructor
  · simpa only [mul_one] using hu.mul_left n
  · rw [ht.card_divisors_mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
    have hh : e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right M _).trans he')
    simpa only [zero_add,mul_one] using (hh.add_right 1).mul_left n.divisors.card
  · rw [P_mul ht]
    simpa only [mul_one] using hP.mul_left (P n)
  · rw [F_mul ht]
    simpa only [mul_one] using hF.mul_left (F n)
  · rw [S_mul ht]
    simpa only [mul_one] using hS.mul_left (S n)
  · rw [X14,SupportProd.mul _ hn hpe ht,SupportProd.pp _ hp he]
    simpa only [mul_one] using hx.mul_left (SupportProd x14 n)
  · rw [Y14,SupportProd.mul _ hn hpe ht,SupportProd.pp _ hp he]
    simpa only [mul_one] using hy.mul_left (SupportProd y14 n)
  · rw [Z14,SupportProd.mul _ hn hpe ht,SupportProd.pp _ hp he]
    simpa only [mul_one] using hz.mul_left (SupportProd z14 n)

/-- Every fixed modulus and every positive anchor have modular
look-alikes on unboundedly many new prime bases. They are rigorously
NON-solutions: one of two different exponents on the same prime ray
must miss equality. -/
theorem mirrors14 {M n : ℕ} (hM : 0<M) (hn : 0<n) (r : ℕ) :
    ∃ b : ℕ, Odd b ∧ n.Coprime b ∧ (∃ u : ℕ, b=u^24) ∧ b.primeFactors.card=r ∧
      Mirror14 M n (n*b) ∧ (0<r → a (n*b) ≠ (σ 1 (n*b) : ℤ)) := by
  induction r with
  | zero =>
    refine ⟨1,odd_one,Nat.coprime_one_right _,⟨1,by norm_num⟩,by simp,?_,by omega⟩
    rw [mul_one]
    constructor <;> rfl
  | succ r ih =>
    obtain ⟨b,hb,hc,⟨u,hu⟩,hcard,hmir,_⟩:=ih
    have hb' : 0<b := by rw [Nat.odd_iff] at hb;omega
    have hnb := Nat.mul_pos hn hb'
    obtain ⟨p,hpl,hp⟩:=Nat.exists_infinite_primes (n*b+M+4)
    have hp3 : 3<p := by omega
    have hcM := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM (by omega : M<p))
    have hcn := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hnb (by omega : n*b<p))
    obtain ⟨e,he,h24,hh,ha⟩:=mirror_step14 hp hp3 hnb hM hcM hcn
    have hcp := (hcn.of_dvd_right (dvd_mul_right n b)).symm.pow_right e
    have hcb := (hcn.of_dvd_right (dvd_mul_left b n)).symm.pow_right e
    refine ⟨b*p^e,hb.mul (hp.odd_of_ne_two (by omega)).pow,hc.mul_right hcp,?_,?_,?_,?_⟩
    · obtain ⟨v,hv⟩:=h24
      exact ⟨u*p^v,by rw [hu,hv,mul_pow,← pow_mul,mul_comm v]⟩
    · rw [Nat.primeFactors_mul hb'.ne' (Nat.pow_pos hp.pos).ne',
        Finset.card_union_of_disjoint hcb.disjoint_primeFactors,Nat.primeFactors_prime_pow he.ne' hp,
        Finset.card_singleton,hcard]
    · rw [← mul_assoc];exact hmir.trans hh
    · intro _; rw [← mul_assoc];exact ha

/-- Even starting with a genuine solution 2^k, the complete
conjunction of the signed ternary test and divisibility by any fixed
modulus admits non-solutions with arbitrarily large prime support. -/
theorem fixed_modulus_barrier14 {M : ℕ} (hM : 0<M) (k r : ℕ) :
    ∃ b : ℕ, Odd b ∧ (∃ u : ℕ, b=u^24) ∧ b.primeFactors.card=r+1 ∧
      (M:ℤ) ∣ D (2^k*b) ∧ 2*X14 (2^k*b) ≡ Y14 (2^k*b)+Z14 (2^k*b) [ZMOD 3] ∧
      a (2^k*b) ≠ (σ 1 (2^k*b) : ℤ) := by
  have hn : 0<2^k := by positivity
  obtain ⟨b,hb,_,hpow,hcard,h,ha⟩:=mirrors14 hM hn (r+1)
  have hb0 : 0<b := by rw [Nat.odd_iff] at hb;omega
  refine ⟨b,hb,hpow,hcard,?_,h.ternary hn (power_of_two k),ha (by omega)⟩
  have h0 : D (2^k)=0 := sub_eq_zero.mpr (power_of_two k)
  exact (h.defect hn (Nat.mul_pos hn hb0)).dvd_iff.mpr (by rw [h0];exact dvd_zero _)
#print axioms Mirror14.trans
#print axioms Mirror14.defect
#print axioms Mirror14.ternary
#print axioms neutral_ternary14
#print axioms mirror_step14
#print axioms mirrors14
#print axioms fixed_modulus_barrier14
end OeisA245212
