import A245212R12All
import A245212R13SqSpeed
import A245212R13SqJoin
import A245212R13SqPair
import A245212R13Calc

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem sqMarchSpan13 (A B C D E F n i : ℕ)
    (hp : 0<bot10 A B C (2*i+1))
    (h : sqMarch13 (8*A) (8*B) (8*C) n (bot10 A B C (2*i+1))
      (top10 B D E (2*i+1)) (top10 C E F (2*i+1))
      (4*A*(2*i+1+1)-2*B) (4*B*(2*i+1+1)+2*D) (4*C*(2*i+1+1)+2*E)=true) :
    Span9 (directSq13 A B C D E F) i (i+n) := by
  induction n generalizing i with
  | zero => intro j hj hj'; omega
  | succ n ih =>
    rw [sqMarch13,Bool.and_eq_true] at h
    obtain ⟨hh,hs⟩:=h
    intro j hl hu
    rcases eq_or_lt_of_le hl with rfl|hij
    · have hne := skip13 (bot10 A B C (2*i+1)) (top10 B D E (2*i+1))
        (top10 C E F (2*i+1)) (rootSq13 A B C D E (2*i+1)) hh
      unfold directSq13
      simp [hne]
    have hd:=delta11 A B C (2*i+1) hp
    have hA : 4*A*(2*i+1+1)-2*B+8*A=4*A*(2*(i+1)+1+1)-2*B := by
      rw [← Nat.sub_add_comm hd.1]
      congr 1
      ring
    have hB (U V W : ℕ) :
        top10 U V W (2*i+1)+(4*U*(2*i+1+1)+2*V)=top10 U V W (2*(i+1)+1) := by
      unfold top10;ring
    have hC (U V : ℕ) : 4*U*(2*i+1+1)+2*V+8*U =4*U*(2*(i+1)+1+1)+2*V := by ring
    simp only [Nat.add_eq,hA,hB,hC,hd.2,show 2*i+1+2=2*(i+1)+1 by omega] at hs
    exact ih (i+1) (bot_pos10 (by omega) (Nat.succ_pos _) hp) hs j hij (by omega)

theorem sqQuickSpan13 (A B C D E F n i : ℕ)
    (hp : 0<bot10 A B C (2*i+1)) (h : sqQuick13 A B C D E F n (2*i+1)=true) :
    Span9 (directSq13 A B C D E F) i (i+256*2^n) := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,mul_one]
    exact sqMarchSpan13 A B C D E F 256 i hp h
  | succ n ih =>
    rw [sqQuick13,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩:=h
    have he : Nat.add (2*i+1) (Nat.shiftLeft 512 n) = 2*(i+256*2^n)+1 := by
      change 2*i+1 + (512 <<< n) = _
      rw [Nat.shiftLeft_eq];ring
    rw [he] at h2
    have hh := ih (i+256*2^n) (bot_pos10 (by omega) (Nat.succ_pos _) hp) h2
    rw [show i+256*2^(n+1)=i+256*2^n+256*2^n by rw [pow_succ];omega]
    exact span_join9 _ _ _ _ (ih i hp h1) hh

theorem walkOfSpanSq13 (A B C D E F b d n j k : ℕ)
    (hs : Span9 (directSq13 A B C D E F) j (j+n)) :
    walkSq13 A B C D E F b d k j n=true := by
  induction k generalizing j n with
  | zero => exact slice_of_span10 _ _ _ hs
  | succ k ih =>
    rcases le_or_gt n 32 with h|h
    · rw [walkSq13,if_pos h]
      exact slice_of_span10 _ _ _ hs
    apply walk_joinSq13 _ _ _ _ _ _ _ _ _ _ _ h
    · apply ih;intro i hi hu;exact hs i hi (by omega)
    · apply ih;intro i hi hu;exact hs i (by omega) (by omega)

theorem sqCoverPart13 (h x y j n k c A B C D E F : ℕ)
    (he : ASq13 h x y=A ∧ BSq13 h x y=B ∧ CSq13 h x y=C ∧ DSq13 h x y=D ∧ ESq13 h x y=E ∧ FSq13 h x y=F)
    (hb : 0<bot10 A B C (2*c+1) ∧ rootSq13 A B C D E (2*c+1)≤2*c+1)
    (hs : Span9 (directSq13 A B C D E F) j c) : runPartSq13 h x y j n k=true := by
  unfold runPartSq13
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2]
  apply walkOfSpanSq13
  intro i hl hu
  by_cases hi : i<c
  · exact hs i hl hi
  have hle : 2*c+1≤2*i+1 := by omega
  have hq : rootSq13 A B C D E (2*i+1)≤2*i+1 :=
    (sqAntitone13 hle (Nat.succ_pos _) hb.1 D E).trans (hb.2.trans hle)
  simp [directSq13,hq]
#print axioms sqMarchSpan13
#print axioms sqQuickSpan13
#print axioms walkOfSpanSq13
#print axioms sqCoverPart13
end OeisA245212
