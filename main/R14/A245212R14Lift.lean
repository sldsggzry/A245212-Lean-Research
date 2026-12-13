import A245212R13All
import A245212R14Basis

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- N denotes e+1 and A=(p-1)/3. This polynomial retains the
residue when both local divisor sums vanish before cancellation. -/
def coeff14 (N A : ℤ) := 2*(N+1)+A*(N^2-1)

theorem coeffUnit14 (N A : ℤ) (hn : ¬3 ∣ N) :
    2*(N+1) ≡ coeff14 N A [ZMOD 3] := by
  have h : N^2 ≡ 1 [ZMOD 3] := by
    rcases (show N≡1 [ZMOD 3] ∨ N≡ -1 [ZMOD 3] by simp only [Int.ModEq];omega) with h|h
    · simpa only [one_pow] using h.pow 2
    · simpa only [show (-1:ℤ)^2=1 by decide] using h.pow 2
  have h' := ((h.sub (Int.ModEq.refl 1)).mul_left A)
  unfold coeff14
  simpa only [sub_self,mul_zero,add_zero] using ((Int.ModEq.refl (2*(N+1))).add h').symm

theorem coeffLift14 {s f u N A : ℤ} (hs : s ≡ N [ZMOD 3])
    (hf : f ≡ u * coeff14 N A [ZMOD 3]) :
    (1+3*(A*s)+3*(A*s)^2)*f + u*(1+5*(A*s)+6*(A*s)^2)*s ≡
      u*coeff14 (3*N) A [ZMOD 3] := by
  have hv := hs.mul_left A
  have hc := ((Int.ModEq.refl 1).add (hv.mul_left 5)).add ((hv.pow 2).mul_left 6)
  refine (((unitFactor14 _).mul hf).add ((hc.mul_left u).mul hs)).trans ?_
  rw [Int.modEq_iff_dvd]
  unfold coeff14
  exact ⟨u*(N+A*N^2-2*A^2*N^3), by ring⟩

/-- Exact cancellation in the branch p=1 mod 3. The common factor
constructed here is a power of 3; only nonvanishing is needed later. -/
theorem plusLift14 {p : ℕ} (hp : p.Prime) (h : p%3=1) {A : ℤ}
    (hA : (p:ℤ)=1+3*A) (e : ℕ) :
    ∃ d u f s : ℤ, d≠0 ∧ ¬3 ∣ u ∧ (e:ℤ)+1=d*u ∧
      F (p^e)=d*f ∧ S (p^e)=d*s ∧
      f ≡ u*coeff14 (e+1) A [ZMOD 3] ∧ s ≡ u [ZMOD 3] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases hn : (3:ℤ) ∣ (e:ℤ)+1
    · let t:=e/3
      have ht : e=3*t+2 := by unfold t;omega
      obtain ⟨d,u,f,s,hd,hu,hn',hf,hs,hfm,hsm⟩:=ih t (by omega)
      let a:=A*S (p^t)
      have ha : (p:ℤ)^(t+1)=1+3*a := by
        have hg:=S_geom hp t
        rw [hA] at hg ⊢
        unfold a
        linarith only [hg]
      obtain ⟨h1,h2⟩:=triple14 hp t ha
      let b:=1+3*a+3*a^2
      let c:=1+5*a+6*a^2
      refine ⟨3*d,u,b*f+u*c*S (p^t),b*s,mul_ne_zero (by decide) hd,hu,?_,?_,?_,?_,?_⟩
      · rw [ht];push_cast;linarith only [hn']
      · rw [ht,h2,hn',hf]
        unfold b c;ring
      · rw [ht,h1,hs]
        unfold b;ring
      · rw [show (e:ℤ)+1=3*((t:ℤ)+1) by omega]
        exact coeffLift14 (sumOne14 hp h t).1 hfm
      · simpa only [one_mul] using (unitFactor14 a).mul hsm
    · obtain ⟨hs,hf⟩:=sumOne14 hp h e
      refine ⟨1,(e:ℤ)+1,F (p^e),S (p^e),by decide,hn,by ring,by ring,by ring,?_,hs⟩
      rw [show 2*((e:ℤ)+1)*((e:ℤ)+2)=((e:ℤ)+1)*(2*((e:ℤ)+1+1)) by ring] at hf
      exact hf.trans ((coeffUnit14 _ _ hn).mul_left _)

/-- Exact cancellation when p=-1 mod 3 and the exponent is odd. -/
theorem minusLift14 {p : ℕ} (hp : p.Prime) (h : p%3=2) (e : ℕ) (he : e%2=1) :
    ∃ d u f s : ℤ, d≠0 ∧ ¬3 ∣ u ∧ (e:ℤ)+1=d*u ∧
      F (p^e)=d*f ∧ S (p^e)=d*s ∧
      f ≡ u [ZMOD 3] ∧ s ≡ 0 [ZMOD 3] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases hn : (3:ℤ) ∣ (e:ℤ)+1
    · let t:=e/3
      have ht : e=3*t+2 := by unfold t;omega
      have hp2 : t%2=1 := by omega
      obtain ⟨d,u,f,s,hd,hu,hn',hf,hs,hfm,hsm⟩:=ih t (by omega) hp2
      have h0 := ((sumTwo14 hp h t).2 hp2).1
      obtain ⟨z,hz⟩:=h0.dvd_iff.mpr (dvd_zero _)
      let a:=((p:ℤ)-1)*z
      have ha : (p:ℤ)^(t+1)=1+3*a := by
        have hg:=S_geom hp t
        rw [hz] at hg
        unfold a
        linarith only [hg]
      obtain ⟨h1,h2⟩:=triple14 hp t ha
      let b:=1+3*a+3*a^2
      let c:=1+5*a+6*a^2
      refine ⟨3*d,u,b*f+u*c*S (p^t),b*s,mul_ne_zero (by decide) hd,hu,?_,?_,?_,?_,?_⟩
      · rw [ht];push_cast;linarith only [hn']
      · rw [ht,h2,hn',hf]
        unfold b c;ring
      · rw [ht,h1,hs]
        unfold b;ring
      · simpa only [one_mul,mul_zero,add_zero] using ((unitFactor14 a).mul hfm).add (h0.mul_left (u*c))
      · simpa only [one_mul] using (unitFactor14 a).mul hsm
    · obtain ⟨hs,hf⟩:=(sumTwo14 hp h e).2 he
      exact ⟨1,(e:ℤ)+1,F (p^e),S (p^e),by decide,hn,by ring,by ring,by ring,hf,hs⟩
#print axioms coeffUnit14
#print axioms coeffLift14
#print axioms plusLift14
#print axioms minusLift14
end OeisA245212
