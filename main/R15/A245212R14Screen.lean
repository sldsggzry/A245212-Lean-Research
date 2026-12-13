import A245212R13All
import A245212R14Product

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The three kinds of residual zero in the projective test. -/
def hitX14 (p e : ℕ) : Prop := p%3=0 ∨ (p%3=2 ∧ e%6=2)
def hitY14 (p e : ℕ) : Prop :=
  (p%3=1 ∧ (e%3=1 ∨ (e%3=2 ∧ p%9=7))) ∨ (p%3=2 ∧ e%6=4)
def hitZ14 (p e : ℕ) : Prop := p%3=2 ∧ e%2=1
def Has14 (g : ℕ → ℕ → Prop) (n : ℕ) := ∃ p ∈ n.primeFactors, g p (n.factorization p)

theorem coeffZero14 {p : ℕ} (h : p%3=1) (e : ℕ) :
    (3:ℤ) ∣ coeff14 (e+1) (p/3:ℕ) ↔ e%3=1 ∨ (e%3=2 ∧ p%9=7) := by
  by_cases hn : (3:ℤ) ∣ (e:ℤ)+1
  · have hz : (e:ℤ)+1 ≡ 0 [ZMOD 3] := by rw [Int.ModEq];omega
    have hc := (((hz.pow 2).sub (Int.ModEq.refl 1)).mul_left ((p/3:ℕ):ℤ))
    have hh := (((hz.add (Int.ModEq.refl 1)).mul_left 2).add hc)
    unfold coeff14
    rw [hh.dvd_iff]
    norm_num
    omega
  · rw [← (coeffUnit14 _ _ hn).dvd_iff]
    omega

theorem markedX14 (p e : ℕ) : 3 ∣ x14 p e ↔ hitX14 p e := by
  unfold x14 hitX14
  split_ifs <;> omega

theorem markedY14 (p e : ℕ) : 3 ∣ y14 p e ↔ hitY14 p e := by
  unfold y14 hitY14
  by_cases h : p%3=1
  · rw [if_neg (by omega : ¬ p%3=0),if_pos h,coeffZero14 h]
    omega
  · split_ifs <;> omega

theorem markedZ14 (p e : ℕ) : 3 ∣ z14 p e ↔ hitZ14 p e := by
  unfold z14 hitZ14
  split_ifs <;> omega

theorem any3Prod14 (s : Finset ℕ) (f : ℕ → ℤ) :
    (3:ℤ) ∣ ∏ p ∈ s, f p ↔ ∃ p ∈ s, (3:ℤ) ∣ f p := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,div3mul14,ih,Finset.exists_mem_insert]

theorem coordinates14 (n : ℕ) :
    (3 ∣ X14 n ↔ Has14 hitX14 n) ∧
    (3 ∣ Y14 n ↔ Has14 hitY14 n) ∧ (3 ∣ Z14 n ↔ Has14 hitZ14 n) := by
  simp only [X14,Y14,Z14,SupportProd,any3Prod14,markedX14,markedY14,markedZ14,Has14]
  tauto

/-- Among the three residual zero types, exactly two are impossible. -/
theorem ternary_support14 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    (Has14 hitZ14 n → (Has14 hitY14 n ↔ Has14 hitX14 n)) ∧
    (Has14 hitY14 n → (Has14 hitZ14 n ↔ Has14 hitX14 n)) ∧
    (Has14 hitX14 n → (Has14 hitY14 n ↔ Has14 hitZ14 n)) := by
  have he : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at he
  obtain ⟨hx,hy,hz⟩:=coordinates14 n
  rw [←hx,←hy,←hz]
  exact (globalFrame14 hn).strip.balance (by omega)

theorem dyadic_projective14 (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    2*(x14 2 k * X14 m) ≡ y14 2 k * Y14 m + z14 2 k * Z14 m [ZMOD 3] := by
  have hm0 : 0<m := by rw [Nat.odd_iff] at hm;omega
  have h := signed_ternary14 (by positivity : 0<2^k*m) ha
  have ht : 0<2^k := by positivity
  have hc := (Nat.coprime_two_left.mpr hm).pow_left k
  unfold X14 Y14 Z14 at *
  rw [SupportProd.mul _ ht hm0 hc,SupportProd.mul _ ht hm0 hc,
      SupportProd.mul _ ht hm0 hc] at h
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    simpa only [pow_zero,show SupportProd x14 1=1 by simp [SupportProd],
      show SupportProd y14 1=1 by simp [SupportProd],
      show SupportProd z14 1=1 by simp [SupportProd],
      show x14 2 0=1 by decide,show y14 2 0= -2 by decide,
      show z14 2 0=1 by decide,one_mul,Int.ModEq] using
      (show 2*SupportProd x14 m ≡ -2*SupportProd y14 m + SupportProd z14 m [ZMOD 3] by
        simp only [SupportProd,Nat.primeFactors_one,pow_zero,Finset.prod_empty,one_mul] at h
        unfold SupportProd
        rw [Int.ModEq] at h ⊢;omega)
  · rw [SupportProd.pp _ prime_two hk,SupportProd.pp _ prime_two hk,
      SupportProd.pp _ prime_two hk] at h
    exact h

/-- Exact bidirectional replacement for the old one-way tau test:
the supporting prime must be 2 mod 3 and its exponent 2 mod 6. -/
theorem sharpened_companion14 {k m : ℕ} (hk : Odd k) (hm : Odd m)
    (h3 : ¬3 ∣ m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    Has14 hitY14 m ↔ ∃ p ∈ m.primeFactors, p%3=2 ∧ m.factorization p%6=2 := by
  have h:=dyadic_projective14 k hm ha
  rw [Nat.odd_iff] at hk
  have hx : x14 2 k= -1 := by simp [x14,hk]
  have hy : y14 2 k=1 := by simp [y14,hk]
  have hz : z14 2 k=0 := by simp [z14,hk]
  rw [hx,hy,hz,Int.ModEq] at h
  have he : 3 ∣ Y14 m ↔ 3 ∣ X14 m := by omega
  rw [← (coordinates14 m).2.1,he,(coordinates14 m).1]
  constructor
  · rintro ⟨p,hp,hp3|hh⟩
    · exact (h3 (dvd_trans (show 3 ∣ p by omega) (Nat.mem_primeFactors.mp hp).2.1)).elim
    · exact ⟨p,hp,hh⟩
  · rintro ⟨p,hp,hh⟩
    exact ⟨p,hp,Or.inr hh⟩

theorem higher_companion14 {k m q : ℕ} (hk : 7≤k) (ho : Odd k)
    (hm : Odd m) (hm1 : 1<m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ))
    (hq : q ∈ m.primeFactors) (he : m.factorization q%6=4) :
    ∃ p ∈ m.primeFactors, p≠q ∧ p%3=2 ∧ m.factorization p%6=2 := by
  have h3 : ¬3 ∣ m := fun h => (show 2*3≤k by omega).not_gt
    (exponent_bound hm hm1 ha prime_three h)
  have hq3 : ¬3 ∣ q := fun h => h3 (dvd_trans h (Nat.mem_primeFactors.mp hq).2.1)
  have hy : hitY14 q (m.factorization q) := by unfold hitY14;omega
  obtain ⟨p,hp,hp3,ht⟩ := (sharpened_companion14 ho hm h3 ha).mp ⟨q,hq,hy⟩
  exact ⟨p,hp,by intro h;subst p;omega,hp3,ht⟩
#print axioms coeffZero14
#print axioms markedX14
#print axioms markedY14
#print axioms markedZ14
#print axioms any3Prod14
#print axioms coordinates14
#print axioms ternary_support14
#print axioms dyadic_projective14
#print axioms sharpened_companion14
#print axioms higher_companion14
end OeisA245212
