import A245212R12All
import A245212R13Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem combineRun13 (h x y j n k : ℕ) (hn : 32<n)
    (hl : runPart13 h x y j (n/2) k=true)
    (hr : runPart13 h x y (j+n/2) (n-n/2) k=true) :
    runPart13 h x y j n (k+1)=true := by
  unfold runPart13 at hl hr ⊢
  exact walk_join12 _ _ _ _ _ _ _ _ _ _ hn hl hr

theorem spanYofT13 (h x j y a n : ℕ)
    (hp : 2*j+1=y ∧ loI13 h x y=a ∧ sizeI13 h x y=n)
    (ht : runPart13 h x y a n 45=true) :
    Span9 (testY13 h x) j (j+1) := by
  intro i hi hi'
  rw [show i=j by omega,testY13,hp.1]
  have he : runPart13 h x y (loI13 h x y) (sizeI13 h x y) 45=true := by
    rw [hp.2.1,hp.2.2]
    exact ht
  unfold yTest13
  rw [Bool.or_eq_true]
  exact Or.inr he

theorem spanXofY13 (h i x a n : ℕ)
    (hp : 2*i+3=x ∧ startY11 h x=a ∧ countY11 h x=n)
    (hs : Span9 (testY13 h x) a (a+n)) :
    Span9 (testX13 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testX13]
  have hl : line13 h x=true := by
    unfold line13
    rw [Bool.or_eq_true]
    right
    rw [hp.2.1,hp.2.2]
    exact slice_of_span10 _ _ _ hs
  simp only [hp.1,hl,Bool.or_true]

theorem spanLayer13 (h n : ℕ) (hp : xmax11 h=n) (hs : Span9 (testX13 h) 0 n) :
    Span9 layer13 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,layer13,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
theorem spanHighOfBlock13 (h i x n : ℕ)
    (hp : 2*i+3=x ∧ (countY11 h x+63)/64=n)
    (hs : Span9 (yBlock13 h x) 0 n) : Span9 (testHigh13 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testHigh13]
  have hl : lineHigh13 h x=true := by
    unfold lineHigh13
    rw [Bool.or_eq_true]
    right
    rw [hp.2]
    exact all_intro9 (fun j ht => hs j (Nat.zero_le j) ht)
  simp only [hp.1,hl,Bool.or_true]

theorem spanHigh13 (h n : ℕ) (hp : xmax11 h=n) (hs : Span9 (testHigh13 h) 0 n) :
    Span9 highLayer13 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,highLayer13,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms combineRun13
#print axioms spanYofT13
#print axioms spanXofY13
#print axioms spanLayer13
#print axioms spanHighOfBlock13
#print axioms spanHigh13
end OeisA245212
