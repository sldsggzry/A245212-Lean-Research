import A245212R13All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Separating a common factor from the three multiplicative functions.
T, J, K record exactly which residual terms vanish modulo 3. -/
def Strip14 (P₀ F₀ S₀ : ℤ) (T J K : Prop) : Prop :=
  ∃ d u f s : ℤ, d ≠ 0 ∧ P₀=d*u ∧ F₀=d*f ∧ S₀=d*s ∧
    (3 ∣ u ↔ T) ∧ (3 ∣ f ↔ J) ∧ (3 ∣ s ↔ K)

theorem div3mul14 (x y : ℤ) : 3 ∣ x*y ↔ 3 ∣ x ∨ 3 ∣ y := by
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod]
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with h|h|h <;> rcases hy with g|g|g <;> rw [h,g] <;> omega

theorem not3pow14 {p : ℕ} (h : ¬3 ∣ p) (e : ℕ) : ¬(3:ℤ) ∣ (p:ℤ)^e := by
  have hp : ¬3 ∣ p^e := fun he => h (prime_three.dvd_of_dvd_pow he)
  exact_mod_cast hp

theorem Strip14.mul {P₁ F₁ S₁ P₂ F₂ S₂ : ℤ} {T₁ J₁ K₁ T₂ J₂ K₂ : Prop}
    (h1 : Strip14 P₁ F₁ S₁ T₁ J₁ K₁) (h2 : Strip14 P₂ F₂ S₂ T₂ J₂ K₂) :
    Strip14 (P₁*P₂) (F₁*F₂) (S₁*S₂) (T₁∨T₂) (J₁∨J₂) (K₁∨K₂) := by
  obtain ⟨d,u,f,s,hd,rfl,rfl,rfl,ht,hf,hs⟩:=h1
  obtain ⟨b,v,g,t,hb,rfl,rfl,rfl,hv,hg,hw⟩:=h2
  exact ⟨d*b,u*v,f*g,s*t,mul_ne_zero hd hb,by ring,by ring,by ring,
    by rw [div3mul14,ht,hv],by rw [div3mul14,hf,hg],by rw [div3mul14,hs,hw]⟩

/-- For an equality, the residual divisibility predicates satisfy
the two-out-of-three implication in every direction. -/
theorem Strip14.balance {u f s : ℤ} {T J K : Prop} (h : Strip14 u f s T J K)
    (he : 2*u=f+s) :
    (K → (J ↔ T)) ∧ (J → (K ↔ T)) ∧ (T → (J ↔ K)) := by
  obtain ⟨d,x,y,z,hd,rfl,rfl,rfl,hx,hy,hz⟩:=h
  have hh : 2*x=y+z := mul_left_cancel₀ hd (by linarith only [he] : d*(2*x)=d*(y+z))
  rw [← hx,← hy,← hz]
  omega

/-- For any prime q, a common divisor of the local F and sigma
divides the local number of divisors, without a condition on q-1. -/
theorem local_common14 {p : ℕ} (hp : p.Prime) (e : ℕ) {d : ℤ}
    (hf : d ∣ F (p^e)) (hs : d ∣ S (p^e)) : d ∣ (e:ℤ)+1 := by
  have hc := H_coeff hp e
  unfold H at hc
  rw [P_pp hp] at hc
  have hg := S_geom hp e
  rw [pow_succ] at hg
  obtain ⟨a,ha⟩:=hf
  obtain ⟨b,hb⟩:=hs
  refine ⟨((p:ℤ)-1)*a+b-((e:ℤ)+1)*(p-1:ℤ)*b,?_⟩
  rw [ha,hb] at hc
  rw [hb] at hg
  linarith only [hc,congrArg (fun t:ℤ => ((e:ℤ)+1)*t) hg]

/-- Triple a block of N=e+1 powers. The new exponent is 3e+2. -/
theorem triple14 {p : ℕ} (hp : p.Prime) (e : ℕ) {a : ℤ}
    (ha : (p:ℤ)^(e+1)=1+3*a) :
    S (p^(3*e+2))=3*(1+3*a+3*a^2)*S (p^e) ∧
    F (p^(3*e+2))=3*(1+3*a+3*a^2)*F (p^e)+
      3*((e:ℤ)+1)*(1+5*a+6*a^2)*S (p^e) := by
  have ht : 3*e+2=e+(e+e+1)+1 := by omega
  rw [ht,S_block hp e (e+e+1),S_block hp e e,F_block hp e (e+e+1),F_block hp e e,S_block hp e e,ha]
  constructor <;> ring

theorem unitFactor14 (a : ℤ) : 1+3*a+3*a^2 ≡ 1 [ZMOD 3] := by
  rw [Int.ModEq];omega

theorem sumOne14 {p : ℕ} (hp : p.Prime) (h : p%3=1) (e : ℕ) :
    S (p^e) ≡ (e:ℤ)+1 [ZMOD 3] ∧
    F (p^e) ≡ 2*((e:ℤ)+1)*((e:ℤ)+2) [ZMOD 3] := by
  have hone : (p:ℤ) ≡ 1 [ZMOD 3] := by rw [Int.ModEq];omega
  induction e with
  | zero => norm_num [F,P,S,Int.ModEq]
  | succ e ih =>
    have hu := hone.pow (e+1)
    rw [one_pow] at hu
    rw [S_step hp,F_step hp,P_pp hp]
    push_cast
    refine ⟨ih.1.add hu, (ih.2.add (hu.mul_right ((e:ℤ)+1+1))).trans ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨(e:ℤ)+2,by ring⟩

theorem sumTwo14 {p : ℕ} (hp : p.Prime) (h : p%3=2) (e : ℕ) :
    (e%2=0 → S (p^e) ≡ 1 [ZMOD 3] ∧ F (p^e) ≡ -((e:ℤ)+2) [ZMOD 3]) ∧
    (e%2=1 → S (p^e) ≡ 0 [ZMOD 3] ∧ F (p^e) ≡ (e:ℤ)+1 [ZMOD 3]) := by
  have hu : (p:ℤ) ≡ -1 [ZMOD 3] := by rw [Int.ModEq];omega
  have hu' : (p:ℤ)-1 ≡ 1 [ZMOD 3] := by rw [Int.ModEq];omega
  have hf : ((p:ℤ)-1)*F (p^e) + S (p^e) = ((e:ℤ)+1)*(p:ℤ)^(e+1) := by
    have hc := H_coeff hp e
    unfold H at hc
    rw [P_pp hp] at hc
    rw [pow_succ]; linarith only [hc]
  have hg := S_geom hp e
  have hs := hu'.mul_right (S (p^e))
  have hh := hu'.mul_right (F (p^e))
  rw [hg,one_mul] at hs
  rw [one_mul] at hh
  constructor <;> intro he
  · have ht := hu.pow (e+1)
    rw [show (-1:ℤ)^(e+1)= -1 by
      rw [show e+1=2*(e/2)+1 by omega,pow_succ,pow_mul]; norm_num] at ht
    have hw := ht.mul_left ((e:ℤ)+1)
    rw [←hf] at hw
    rw [Int.ModEq] at hh hs hw ht
    constructor <;> rw [Int.ModEq] <;> omega
  · have ht := hu.pow (e+1)
    rw [show (-1:ℤ)^(e+1)= 1 by
      rw [show e+1=2*((e+1)/2) by omega,pow_mul];norm_num] at ht
    have hw := ht.mul_left ((e:ℤ)+1)
    rw [←hf] at hw
    rw [Int.ModEq] at hh hs hw ht
    constructor <;> rw [Int.ModEq] <;> omega
#print axioms div3mul14
#print axioms not3pow14
#print axioms Strip14.mul
#print axioms Strip14.balance
#print axioms local_common14
#print axioms triple14
#print axioms unitFactor14
#print axioms sumOne14
#print axioms sumTwo14
end OeisA245212
