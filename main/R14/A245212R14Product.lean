import A245212R13All
import A245212R14Lift

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Ternary projective coordinates, using only the prime and exponent
residues. The branch p=3 is kept, so no coprimality hypothesis on n
appears in the final statement. -/
def x14 (p e : ℕ) : ℤ :=
  if p%3=0 then 0 else if p%3=1 then 1 else if e%2=1 then -1 else e+1

def y14 (p e : ℕ) : ℤ :=
  if p%3=0 then 1 else if p%3=1 then coeff14 (e+1) (p/3:ℕ)
  else if e%2=1 then 1 else -((e:ℤ)+2)

def z14 (p e : ℕ) : ℤ := if p%3=2 ∧ e%2=1 then 0 else 1

def X14 := SupportProd x14
def Y14 := SupportProd y14
def Z14 := SupportProd z14

/-- d is an exact common factor. c scales the reduced residues and
is nonzero modulo 3. -/
def Frame14 (P₀ F₀ S₀ x y z : ℤ) : Prop :=
  ∃ d u f s c : ℤ, d≠0 ∧ ¬3 ∣ c ∧ P₀=d*u ∧ F₀=d*f ∧ S₀=d*s ∧
    u ≡ c*x [ZMOD 3] ∧ f ≡ c*y [ZMOD 3] ∧ s ≡ c*z [ZMOD 3]

theorem Frame14.mul {a b c i j k x y z l r t : ℤ}
    (h₁ : Frame14 a b c x y z) (h₂ : Frame14 i j k l r t) :
    Frame14 (a*i) (b*j) (c*k) (x*l) (y*r) (z*t) := by
  obtain ⟨d,u,f,s,v,hd,hv,rfl,rfl,rfl,hu,hf,hs⟩:=h₁
  obtain ⟨D,U,M,N,V,hD,hV,rfl,rfl,rfl,hU,hM,hN⟩:=h₂
  refine ⟨d*D,u*U,f*M,s*N,v*V,mul_ne_zero hd hD,by rw [div3mul14];tauto,
    by ring,by ring,by ring,?_,?_,?_⟩
  · rw [mul_mul_mul_comm v V]; exact hu.mul hU
  · rw [mul_mul_mul_comm v V]; exact hf.mul hM
  · rw [mul_mul_mul_comm v V]; exact hs.mul hN

theorem Frame14.strip {a b c x y z : ℤ} (h : Frame14 a b c x y z) :
    Strip14 a b c (3 ∣ x) (3 ∣ y) (3 ∣ z) := by
  obtain ⟨d,u,f,s,v,hd,hv,h₁,h₂,h₃,hu,hf,hs⟩:=h
  exact ⟨d,u,f,s,hd,h₁,h₂,h₃,
    by rw [hu.dvd_iff,div3mul14,or_iff_right hv],
    by rw [hf.dvd_iff,div3mul14,or_iff_right hv],
    by rw [hs.dvd_iff,div3mul14,or_iff_right hv]⟩

theorem Frame14.balance {a b c x y z : ℤ} (h : Frame14 a b c x y z) (he : 2*a=b+c) :
    2*x ≡ y+z [ZMOD 3] := by
  obtain ⟨d,u,f,s,v,hd,hv,rfl,rfl,rfl,hu,hf,hs⟩:=h
  have hq : 2*u=f+s := mul_left_cancel₀ hd (by linarith only [he] : d*(2*u)=d*(f+s))
  have hw := (hu.mul_left 2).symm
  rw [hq] at hw
  have hm := hw.trans (hf.add hs)
  rw [Int.modEq_iff_dvd,show v*y+v*z-2*(v*x)=v*(y+z-2*x) by ring,div3mul14] at hm
  exact Int.modEq_iff_dvd.mpr (hm.resolve_left hv)

theorem zeroBase14 {p : ℕ} (hp : p.Prime) (h : p%3=0) (e : ℕ) :
    F (p^e) ≡ 1 [ZMOD 3] ∧ S (p^e) ≡ 1 [ZMOD 3] := by
  induction e with
  | zero => norm_num [F,P,S,Int.ModEq]
  | succ e ih =>
    have hh : (p:ℤ) ≡ 0 [ZMOD 3] := by rw [Int.ModEq];omega
    have ht := hh.pow (e+1)
    rw [zero_pow (by omega)] at ht
    rw [F_step hp,P_pp hp,S_step hp]
    exact ⟨by simpa only [zero_mul,add_zero] using ih.1.add (ht.mul_right ((e+1:ℕ)+1:ℤ)),
      by simpa only [add_zero] using ih.2.add ht⟩

theorem primeFrame14 {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    Frame14 (P (p^e)) (F (p^e)) (S (p^e)) (x14 p e) (y14 p e) (z14 p e) := by
  rw [P_pp hp]
  unfold x14 y14 z14
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h
  · obtain ⟨hf,hs⟩:=zeroBase14 hp h e
    have hn : (p:ℤ) ≡ 0 [ZMOD 3] := by rw [Int.ModEq];omega
    have ht := hn.pow e
    rw [zero_pow he.ne'] at ht
    simp only [h,show (0:ℕ)≠2 by decide,false_and,↓reduceIte]
    refine ⟨1,(p:ℤ)^e*(e+1),F (p^e),S (p^e),1,by decide,by decide,by ring,by ring,by ring,?_,?_,?_⟩
    · simpa only [zero_mul,one_mul] using ht.mul_right ((e:ℤ)+1)
    · simpa only [one_mul] using hf
    · simpa only [one_mul] using hs
  · obtain ⟨d,u,f,s,hd,hu,ht,hf,hs,hfm,hsm⟩:=plusLift14 hp h
      (A:=((p/3:ℕ):ℤ)) (by omega) e
    have hn : (p:ℤ) ≡ 1 [ZMOD 3] := by rw [Int.ModEq];omega
    simp only [h,one_ne_zero,show (1:ℕ)≠2 by decide,false_and,↓reduceIte]
    refine ⟨d,(p:ℤ)^e*u,f,s,u,hd,hu,by rw [ht];ring,hf,hs,?_,hfm,?_⟩
    · simpa only [one_pow,one_mul,mul_one] using (hn.pow e).mul_right u
    · simpa only [mul_one] using hsm
  · have hn : (p:ℤ) ≡ -1 [ZMOD 3] := by rw [Int.ModEq];omega
    have ht:=hn.pow e
    simp only [h,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,true_and,↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one e with h2|h2
    · rw [show (-1:ℤ)^e=1 by rw [show e=2*(e/2) by omega,pow_mul];norm_num] at ht
      obtain ⟨hs,hf⟩:=(sumTwo14 hp h e).1 h2
      simp only [h2,zero_ne_one,↓reduceIte]
      refine ⟨1,(p:ℤ)^e*(e+1),F (p^e),S (p^e),1,by decide,by decide,by ring,by ring,by ring,
        ht.mul_right _,?_,?_⟩
      · simpa only [one_mul] using hf
      · simpa only [one_mul] using hs
    · rw [show (-1:ℤ)^e= -1 by
        rw [show e=2*(e/2)+1 by omega,pow_succ,pow_mul];norm_num] at ht
      obtain ⟨d,u,f,s,hd,hu,ht',hf,hs,hfm,hsm⟩:=minusLift14 hp h e h2
      simp only [h2,↓reduceIte]
      refine ⟨d,(p:ℤ)^e*u,f,s,u,hd,hu,by rw [ht'];ring,hf,hs,?_,?_,?_⟩
      · rw [mul_comm u];exact ht.mul_right u
      · simpa only [mul_one] using hfm
      · simpa only [mul_zero] using hsm

theorem globalFrame14 {n : ℕ} (hn : 0<n) :
    Frame14 (P n) (F n) (S n) (X14 n) (Y14 n) (Z14 n) := by
  unfold X14 Y14 Z14
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    simp only [SupportProd,Nat.primeFactors_one,Finset.prod_empty]
    refine ⟨1,1,1,1,1,by decide,by decide,?_,?_,?_,by decide,by decide,by decide⟩
    all_goals norm_num [P,F,S]
  | prime_pow p e hp he =>
    rw [SupportProd.pp _ hp he,SupportProd.pp _ hp he,SupportProd.pp _ hp he]
    exact primeFrame14 hp he
  | coprime x y hx hy hxy ix iy =>
    have hx' : 0<x := by omega
    have hy' : 0<y := by omega
    rw [P_mul hxy,F_mul hxy,S_mul hxy,SupportProd.mul _ hx' hy' hxy,
      SupportProd.mul _ hx' hy' hxy,SupportProd.mul _ hx' hy' hxy]
    exact (ix hx').mul (iy hy')

/-- A signed projective ternary test on the full prime support, valid
also when the unstripped equation reduces to 0=0 mod 3. -/
theorem signed_ternary14 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    2*X14 n ≡ Y14 n + Z14 n [ZMOD 3] := by
  have he : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at he
  exact (globalFrame14 hn).balance (by omega)
#print axioms Frame14.mul
#print axioms Frame14.strip
#print axioms Frame14.balance
#print axioms zeroBase14
#print axioms primeFrame14
#print axioms globalFrame14
#print axioms signed_ternary14
end OeisA245212
