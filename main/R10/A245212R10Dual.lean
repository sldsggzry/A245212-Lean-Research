import A245212R9All
import A245212R10Verify
import A245212R10Split

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- Signed small coefficients using only natural numbers. A negative
representative starts at the right endpoint, and accrues its deviation
as x decreases. -/
theorem one_residue10 {A b l x r : ℕ} (hb : b<A) (hl : l≤x) (hr : x≤r) :
    ∃ e, e≤spread10 A b l r ∧ b*x ≡ begin10 A b l r+e [MOD A] := by
  unfold begin10 spread10
  split
  · rename_i h
    rw [min_eq_left (by omega)]
    refine ⟨b*(x-l), Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _),?_⟩
    rw [← Nat.mul_add,Nat.add_sub_of_le hl]
  · rename_i h
    rw [min_eq_right (by omega)]
    refine ⟨(A-b)*(r-x),Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hl _),?_⟩
    have he : b*r+(A-b)*(r-x)=b*x+A*(r-x) := by
      have hh:=Nat.add_sub_of_le hr
      have hg:=Nat.sub_add_cancel hb.le
      linarith only [congrArg (fun t:ℕ => b*t) hh,congrArg (fun t:ℕ => t*(r-x)) hg]
    rw [he,Nat.ModEq,Nat.add_mul_mod_self_left]

/-- A two-coordinate nonzero-residue certificate. No assumption
about either coefficient being invertible or chosen well. -/
theorem dual10_fails {A b d p q P Q u v : ℕ} (hb : b<A) (hd : d<A)
    (hp : p≤u) (hp' : u≤P) (hq : q≤v) (hq' : v≤Q)
    (he : A ∣ b*u+d*v) : dual10 A b d p q P Q=false := by
  obtain ⟨e,he1,he2⟩:=one_residue10 hb hp hp'
  obtain ⟨f,hf1,hf2⟩:=one_residue10 hd hq hq'
  let s:=begin10 A b p P+begin10 A d q Q
  have hm : b*u+d*v ≡ s% A+e+f [MOD A] := by
    calc
      _ ≡ begin10 A b p P+e+(begin10 A d q Q+f) [MOD A] := he2.add hf2
      _ = s+e+f := by unfold s;ring
      _ ≡ s%A+e+f [MOD A] := by
        have hi : s ≡ s%A [MOD A] := by rw [Nat.ModEq,Nat.mod_mod]
        exact (hi.add_right e).add_right f
  have hdiv := (hm.dvd_iff (dvd_refl _)).mp he
  apply Bool.eq_false_iff.mpr
  intro hh
  change (0<s%A && s%A+spread10 A b p P+spread10 A d q Q<A)=true at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  have := Nat.le_of_dvd (show 0<s%A+e+f by omega) hdiv
  omega

/-- The mixed equation becomes linear in two positive polynomials.
The equality is not weakened: it still has the original leading term. -/
theorem mixed_transform10 {A V W t r : ℕ} (ht : 3≤t) (hr : 3≤r)
    (he : A*t^2*r=(3*V+W)*t^2+(4*V+W)*t*r+(2*V+W)*(t+r)+(V+W)) :
    A*t^2*r=(3*V+W)*pos10 t r+(4*V+W)*mix10 t r := by
  have hm : t+r+2≤t*r := by nlinarith
  have hl : mix10 t r+(t+r+2)=t*r := Nat.sub_add_cancel hm
  unfold pos10
  linarith only [he,congrArg (fun j : ℕ => (4*V+W)*j) hl]

theorem mix10_mono {i j t r : ℕ} (hi : 1 ≤ i) (hj : 1≤j) (ht : i≤t) (hr : j≤r) :
    pos10 i j≤pos10 t r ∧ mix10 i j≤mix10 t r := by
  have hh : i*j+(t+r+2)≤t*r+(i+j+2) := by
    have hm := Nat.mul_le_mul (Nat.sub_le_sub_right ht 1) (Nat.sub_le_sub_right hr 1)
    obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hi
    obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le hj
    obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le (hi.trans ht)
    obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (hj.trans hr)
    rw [ha,hb,hc,hd] at hm ⊢
    simp only [Nat.add_sub_cancel_left] at hm
    linarith only [hm]
  unfold pos10 mix10
  have :=Nat.pow_le_pow_left ht 2
  omega

/-- Scale the original equation by an arbitrary natural number and
reduce both coefficients modulo the same gap. -/
theorem duo_multiple10 {A B D t r u v : ℕ} (m : ℕ)
    (he : A*t^2*r=B*u+D*v) : A ∣ (m*B%A)*u+(m*D%A)*v := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mul_mod,Nat.mod_mul_mod,
    ← Nat.add_mod,mul_assoc,mul_assoc m D,← Nat.mul_add,← he]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _) _)
#print axioms one_residue10
#print axioms dual10_fails
#print axioms mixed_transform10
#print axioms mix10_mono
#print axioms duo_multiple10
end OeisA245212
