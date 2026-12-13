import A245212R11All
import A245212R12Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- The check is closed under joining its two halves. The disjunction
with the rectangle criterion only shortens the calculation. -/
theorem walk_join12 (A B D E F b d j n k : ℕ) (hn : 32<n)
    (hl : walk12 A B D E F b d k j (n/2)=true)
    (hr : walk12 A B D E F b d k (j+n/2) (n-n/2)=true) :
    walk12 A B D E F b d (k+1) j n=true := by
  rw [walk12,if_neg hn.not_ge,hl,hr,Bool.and_true,Bool.or_true]

theorem combineRun12 (h x y j n k : ℕ) (hn : 32<n)
    (hl : runPart12 h x y j (n/2) k=true)
    (hr : runPart12 h x y (j+n/2) (n-n/2) k=true) :
    runPart12 h x y j n (k+1)=true := by
  unfold runPart12 at hl hr ⊢
  exact walk_join12 _ _ _ _ _ _ _ _ _ _ hn hl hr

theorem spanYofT12 (h x j y a n : ℕ)
    (hp : 2*j+1=y ∧ loI12 h x y=a ∧ sizeI12 h x y=n)
    (ht : runPart12 h x y a n 45=true) :
    Span9 (testY12 h x) j (j+1) := by
  intro i hi hi'
  rw [show i=j by omega,testY12,hp.1]
  have he : runPart12 h x y (loI12 h x y) (sizeI12 h x y) 45=true := by
    rw [hp.2.1,hp.2.2]
    exact ht
  unfold yTest12
  rw [Bool.or_eq_true]
  exact Or.inr he

theorem spanXofY12 (h i x a n : ℕ)
    (hp : 4*i+5=x ∧ startY10 h x=a ∧ countY10 h x=n)
    (hs : Span9 (testY12 h x) a (a+n)) :
    Span9 (testX12 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testX12]
  have hl : line12 h x=true := by
    unfold line12
    rw [Bool.or_eq_true]
    right
    rw [hp.2.1,hp.2.2]
    exact slice_of_span10 _ _ _ hs
  simp only [hp.1,hl,Bool.or_true]

theorem spanLayer12 (h n : ℕ) (hp : xmax10 h=n) (hs : Span9 (testX12 h) 0 n) :
    Span9 layer12 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,layer12,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
theorem spanHighOfBlock12 (h i x n : ℕ)
    (hp : 4*i+5=x ∧ (countY10 h x+63)/64=n)
    (hs : Span9 (yBlock12 h x) 0 n) : Span9 (testHigh12 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testHigh12]
  have hl : lineHigh12 h x=true := by
    unfold lineHigh12
    rw [Bool.or_eq_true]
    right
    rw [hp.2]
    exact all_intro9 (fun j ht => hs j (Nat.zero_le j) ht)
  simp only [hp.1,hl,Bool.or_true]

theorem spanHigh12 (h n : ℕ) (hp : xmax10 h=n) (hs : Span9 (testHigh12 h) 0 n) :
    Span9 highLayer12 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,highLayer12,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms walk_join12
#print axioms combineRun12
#print axioms spanYofT12
#print axioms spanXofY12
#print axioms spanLayer12
#print axioms spanHighOfBlock12
#print axioms spanHigh12
end OeisA245212
