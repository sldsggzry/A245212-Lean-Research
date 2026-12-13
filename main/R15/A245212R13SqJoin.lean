import A245212R12All
import A245212R13SqVerify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- The check is closed under joining its two halves. The disjunction
with the rectangle criterion only shortens the calculation. -/
theorem walk_joinSq13 (A B C D E F b d j n k : ℕ) (hn : 32<n)
    (hl : walkSq13 A B C D E F b d k j (n/2)=true)
    (hr : walkSq13 A B C D E F b d k (j+n/2) (n-n/2)=true) :
    walkSq13 A B C D E F b d (k+1) j n=true := by
  rw [walkSq13,if_neg hn.not_ge,hl,hr,Bool.and_true,Bool.or_true]

theorem combineRunSq13 (h x y j n k : ℕ) (hn : 32<n)
    (hl : runPartSq13 h x y j (n/2) k=true)
    (hr : runPartSq13 h x y (j+n/2) (n-n/2) k=true) :
    runPartSq13 h x y j n (k+1)=true := by
  unfold runPartSq13 at hl hr ⊢
  exact walk_joinSq13 _ _ _ _ _ _ _ _ _ _ _ hn hl hr

theorem spanYofTSq13 (h x j y a n : ℕ)
    (hp : 2*j+1=y ∧ loISq13 h x y=a ∧ sizeISq13 h x y=n)
    (ht : runPartSq13 h x y a n 45=true) :
    Span9 (testYSq13 h x) j (j+1) := by
  intro i hi hi'
  rw [show i=j by omega,testYSq13,hp.1]
  have he : runPartSq13 h x y (loISq13 h x y) (sizeISq13 h x y) 45=true := by
    rw [hp.2.1,hp.2.2]
    exact ht
  unfold yTestSq13
  rw [Bool.or_eq_true]
  exact Or.inr he

theorem spanXofYSq13 (h i x a n : ℕ)
    (hp : 4*i+5=x ∧ startYSq13 h x=a ∧ countYSq13 h x=n)
    (hs : Span9 (testYSq13 h x) a (a+n)) :
    Span9 (testXSq13 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testXSq13]
  have hl : lineSq13 h x=true := by
    unfold lineSq13
    rw [Bool.or_eq_true]
    right
    rw [hp.2.1,hp.2.2]
    exact slice_of_span10 _ _ _ hs
  simp only [hp.1,hl,Bool.or_true]

theorem spanLayerSq13 (h n : ℕ) (hp : xmax10 h=n) (hs : Span9 (testXSq13 h) 0 n) :
    Span9 layerSq13 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,layerSq13,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
theorem spanHighOfBlockSq13 (h i x n : ℕ)
    (hp : 4*i+5=x ∧ (countYSq13 h x+63)/64=n)
    (hs : Span9 (yBlockSq13 h x) 0 n) : Span9 (testHighSq13 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testHighSq13]
  have hl : lineHighSq13 h x=true := by
    unfold lineHighSq13
    rw [Bool.or_eq_true]
    right
    rw [hp.2]
    exact all_intro9 (fun j ht => hs j (Nat.zero_le j) ht)
  simp only [hp.1,hl,Bool.or_true]

theorem spanHighSq13 (h n : ℕ) (hp : xmax10 h=n) (hs : Span9 (testHighSq13 h) 0 n) :
    Span9 highLayerSq13 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,highLayerSq13,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms walk_joinSq13
#print axioms combineRunSq13
#print axioms spanYofTSq13
#print axioms spanXofYSq13
#print axioms spanLayerSq13
#print axioms spanHighOfBlockSq13
#print axioms spanHighSq13
end OeisA245212
