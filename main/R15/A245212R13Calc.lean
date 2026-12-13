import A245212R12All
import A245212R13Speed
import A245212R13Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The constant term in the quadratic is a multiple of any positive
root. This is only a necessary condition, which suffices for rejection. -/
theorem skip13 (M L K t : ℕ) (h : (Nat.beq (Nat.mod K t) 0).not=true) :
    M*t*t ≠ L*t+K := by
  intro he
  have hd : t ∣ K := (Nat.dvd_add_right (dvd_mul_left t L)).mp
    (by rw [←he];exact dvd_mul_left t (M*t))
  rw [show Nat.beq (Nat.mod K t) 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)] at h
  contradiction

theorem marchSpan13 (A B D E F n i : ℕ)
    (hp : B<A*(4*i+1))
    (h : march13 (4*A) (4*D) (4*E) n (A*(4*i+1)-B) (D*(4*i+1)+E) (E*(4*i+1)+F)=true) :
    Span9 (direct12 A B D E F) i (i+n) := by
  induction n generalizing i with
  | zero => intro j hj hj'; omega
  | succ n ih =>
    rw [march13,Bool.and_eq_true] at h
    obtain ⟨hh,hs⟩:=h
    intro j hl hu
    rcases eq_or_lt_of_le hl with rfl|hij
    · have hne := skip13 (A*(4*i+1)-B) (D*(4*i+1)+E) (E*(4*i+1)+F) (root12 A B D E (4*i+1)) hh
      unfold direct12
      simp [hne]
    have h1 : A*(4*i+1)-B+4*A=A*(4*(i+1)+1)-B := by
      rw [←Nat.sub_add_comm hp.le];congr 1;ring
    have h2 : D*(4*i+1)+E+4*D=D*(4*(i+1)+1)+E := by ring
    have h3 : E*(4*i+1)+F+4*E=E*(4*(i+1)+1)+F := by ring
    simp only [Nat.add_eq,h1,h2,h3] at hs
    exact ih (i+1) (hp.trans_le (Nat.mul_le_mul_left _ (by omega))) hs j hij (by omega)

theorem quickSpan13 (A B D E F n i : ℕ)
    (hp : B<A*(4*i+1)) (h : quick13 A B D E F n (4*i+1)=true) :
    Span9 (direct12 A B D E F) i (i+256*2^n) := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,mul_one]
    exact marchSpan13 A B D E F 256 i hp h
  | succ n ih =>
    rw [quick13,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩:=h
    have he : Nat.add (4*i+1) (Nat.shiftLeft 1024 n) = 4*(i+256*2^n)+1 := by
      change 4*i+1 + (1024 <<< n) = _
      rw [Nat.shiftLeft_eq];ring
    rw [he] at h2
    have hh := ih (i+256*2^n) (hp.trans_le (Nat.mul_le_mul_left _ (by omega))) h2
    rw [show i+256*2^(n+1)=i+256*2^n+256*2^n by rw [pow_succ];omega]
    exact span_join9 _ _ _ _ (ih i hp h1) hh

theorem walkOfSpan13 (A B D E F b d n j k : ℕ)
    (hs : Span9 (direct12 A B D E F) j (j+n)) :
    walk12 A B D E F b d k j n=true := by
  induction k generalizing j n with
  | zero => exact slice_of_span10 _ _ _ hs
  | succ k ih =>
    rcases le_or_gt n 32 with h|h
    · rw [walk12,if_pos h]
      exact slice_of_span10 _ _ _ hs
    apply walk_join12 _ _ _ _ _ _ _ _ _ _ h
    · apply ih;intro i hi hu;exact hs i hi (by omega)
    · apply ih;intro i hi hu;exact hs i (by omega) (by omega)

theorem coverPart13 (h x y j n k c A B D E F : ℕ)
    (he : A11 h x y=A ∧ B11 h x y=B ∧ D11 h x y=D ∧ E11 h x y=E ∧ F11 h x y=F)
    (hb : j+n≤c ∨ B<A*(4*c+1) ∧ root12 A B D E (4*c+1)≤4*c+1)
    (hs : Span9 (direct12 A B D E F) j c) : runPart13 h x y j n k=true := by
  unfold runPart13
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  apply walkOfSpan13
  intro i hl hu
  by_cases hi : i<c
  · exact hs i hl hi
  obtain ⟨hp,hr⟩:=hb.resolve_left (by omega)
  have hle : 4*c+1≤4*i+1 := by omega
  have hq : root12 A B D E (4*i+1)≤4*i+1 :=
    (root_antitone12 hle hp D E).trans (hr.trans hle)
  simp [direct12,hq]
#print axioms skip13
#print axioms marchSpan13
#print axioms quickSpan13
#print axioms walkOfSpan13
#print axioms coverPart13
end OeisA245212
