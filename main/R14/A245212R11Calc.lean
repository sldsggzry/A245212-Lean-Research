import A245212R10All
import A245212R11Verify
import A245212R11Speed
import A245212R11Join

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The denominator has positive first difference on the usable ray. -/
theorem delta11 (A D E t : ℕ) (hp : 0<bot10 A D E t) :
    2*D≤4*A*(t+1) ∧
    bot10 A D E t+(4*A*(t+1)-2*D)=bot10 A D E (t+2) := by
  have h := Nat.lt_of_sub_pos hp
  have hD : D<A*t := by
    by_contra! hh
    linarith only [h,Nat.mul_le_mul_right t hh,Nat.zero_le E]
  have h1 : 2*D≤4*A*(t+1) := by linarith only [hD,Nat.zero_le A]
  refine ⟨h1,?_⟩
  have hm : D*(t+2)+E ≤ A*(t+2)^2 := by linarith only [h,h1]
  unfold bot10
  have h2:=Nat.sub_add_cancel h.le
  have h3:=Nat.sub_add_cancel h1
  have h4:=Nat.sub_add_cancel hm
  linarith only [h2,h3,h4]

/-- A quadratic sweep verifies all individual nonzero remainders in
the half-open interval; its update uses only four additions. -/
theorem sweep_span11 (A B D E F n i : ℕ)
    (hp : 0<bot10 A D E (2*i+1))
    (h : sweep11 (8*B) (8*A) n (top10 B E F (2*i+1)) (bot10 A D E (2*i+1))
      (4*B*(2*i+1+1)+2*E) (4*A*(2*i+1+1)-2*D)=true) :
    Span9 (direct10 A B D E F) i (i+n) := by
  induction n generalizing i with
  | zero => intro j hl hu;omega
  | succ n ih =>
    rw [sweep11,Bool.and_eq_true] at h
    obtain ⟨hh,hs⟩:=h
    intro j hl hu
    rcases eq_or_lt_of_le hl with rfl|hij
    · change ((top10 B E F (2*i+1)%bot10 A D E (2*i+1) != 0 ||
        top10 B E F (2*i+1)/bot10 A D E (2*i+1)≤2*i+1 ||
        !candidate9 (2*i+1) || !candidate9
          (top10 B E F (2*i+1)/bot10 A D E (2*i+1)))=true)
      have ho : (top10 B E F (2*i+1)%bot10 A D E (2*i+1) != 0)=true := by
        rw [bne_iff_ne]
        intro h0
        have hid : Nat.beq (Nat.mod (top10 B E F (2*i+1)) (bot10 A D E (2*i+1))) 0 = true :=
          Nat.beq_eq.mpr h0
        rw [hid] at hh
        contradiction
      rw [ho,Bool.true_or,Bool.true_or,Bool.true_or]
    have hd:=delta11 A D E (2*i+1) hp
    have hA : 4*A*(2*i+1+1)-2*D+8*A=4*A*(2*(i+1)+1+1)-2*D := by
      rw [← Nat.sub_add_comm hd.1]
      congr 1
      ring
    have hB : top10 B E F (2*i+1)+(4*B*(2*i+1+1)+2*E)=top10 B E F (2*(i+1)+1) := by
      unfold top10;ring
    have hC : 4*B*(2*i+1+1)+2*E+8*B=4*B*(2*(i+1)+1+1)+2*E := by ring
    simp only [Nat.add_eq,hA,hB,hC,hd.2,show 2*i+1+2=2*(i+1)+1 by omega] at hs
    exact ih (i+1) (bot_pos10 (by omega) (Nat.succ_pos _) hp) hs j hij (by omega)

theorem fastSpan11 (A B D E F n i : ℕ)
    (hp : 0<bot10 A D E (2*i+1)) (h : fast11 A B D E F n (2*i+1)=true) :
    Span9 (direct10 A B D E F) i (i+256*2^n) := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,mul_one]
    apply sweep_span11 A B D E F 256 i hp
    rw [fast11] at h
    unfold switch11 at h
    simpa only [top10,bot10,sq,← mul_assoc] using h
  | succ n ih =>
    rw [fast11,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩:=h
    have he : Nat.add (2*i+1) (Nat.shiftLeft 512 n) = 2*(i+256*2^n)+1 := by
      change 2*i+1 + (512 <<< n) = _
      rw [Nat.shiftLeft_eq];ring
    rw [he] at h2
    have hh := ih (i+256*2^n) (bot_pos10 (by omega) (Nat.succ_pos _) hp) h2
    rw [show i+256*2^(n+1)=i+256*2^n+256*2^n by rw [pow_succ];omega]
    exact span_join9 _ _ _ _ (ih i hp h1) hh

theorem walkOfSpan11 (A B D E F b d n j k : ℕ)
    (hs : Span9 (direct10 A B D E F) j (j+n)) :
    walk10 A B D E F b d k j n=true := by
  induction k generalizing j n with
  | zero => exact slice_of_span10 _ _ _ hs
  | succ k ih =>
    rcases le_or_gt n 32 with h|h
    · rw [walk10,if_pos h]
      exact slice_of_span10 _ _ _ hs
    apply walk_join10 _ _ _ _ _ _ _ _ _ _ h
    · apply ih;intro i hi hu;exact hs i hi (by omega)
    · apply ih;intro i hi hu;exact hs i (by omega) (by omega)

/-- A verified interval of failed divisibilities followed by an entire
ray where every quotient is too small. -/
theorem coverToRun11 (h x y j n c A B D E F : ℕ)
    (he : A11 h x y=A ∧ B11 h x y=B ∧ D11 h x y=D ∧ E11 h x y=E ∧ F11 h x y=F)
    (hb : 0<bot10 A D E (2*c+1) ∧ last10 A B D E F (2*c+1)≤2*c+1)
    (hs : Span9 (direct10 A B D E F) j c) : runPart11 h x y j n 45=true := by
  unfold runPart11
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  apply walkOfSpan11
  intro i hl hu
  by_cases hi : i<c
  · exact hs i hl hi
  have hle : 2*c+1≤2*i+1 := by omega
  have hq : top10 B E F (2*i+1)/bot10 A D E (2*i+1)≤2*i+1 :=
    (last_antitone10 hle (Nat.succ_pos _) hb.1 B F).trans (hb.2.trans hle)
  simp [direct10,hq]

theorem spanHighOfBlock11 (h i x n : ℕ)
    (hp : 2*i+3=x ∧ (countY11 h x+63)/64=n)
    (hs : Span9 (yBlock11 h x) 0 n) : Span9 (testHigh11 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testHigh11]
  have hl : lineHigh11 h x=true := by
    unfold lineHigh11
    rw [Bool.or_eq_true]
    right
    rw [hp.2]
    exact all_intro9 (fun j ht => hs j (Nat.zero_le j) ht)
  simp only [hp.1,hl,Bool.or_true]

theorem spanHigh11 (h n : ℕ) (hp : xmax11 h=n) (hs : Span9 (testHigh11 h) 0 n) :
    Span9 highLayer11 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,highLayer11,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms delta11
#print axioms sweep_span11
#print axioms fastSpan11
#print axioms walkOfSpan11
#print axioms coverToRun11
#print axioms spanHighOfBlock11
#print axioms spanHigh11
end OeisA245212
