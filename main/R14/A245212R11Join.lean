import A245212R10All
import A245212R11Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem combineRun11 (h x y j n k : ℕ) (hn : 32<n)
    (hl : runPart11 h x y j (n/2) k=true)
    (hr : runPart11 h x y (j+n/2) (n-n/2) k=true) :
    runPart11 h x y j n (k+1)=true := by
  unfold runPart11 at hl hr ⊢
  exact walk_join10 _ _ _ _ _ _ _ _ _ _ hn hl hr

theorem spanYofT11 (h x j y a n : ℕ)
    (hp : 2*j+1=y ∧ loI11 h x y=a ∧ sizeI11 h x y=n)
    (ht : runPart11 h x y a n 45=true) :
    Span9 (testY11 h x) j (j+1) := by
  intro i hi hi'
  rw [show i=j by omega,testY11,hp.1]
  have he : run11 h x y (loI11 h x y) (sizeI11 h x y)=true := by
    rw [hp.2.1,hp.2.2]
    exact ht
  unfold yTest11
  rw [Bool.or_eq_true]
  exact Or.inr he

theorem spanXofY11 (h i x a n : ℕ)
    (hp : 2*i+3=x ∧ startY11 h x=a ∧ countY11 h x=n)
    (hs : Span9 (testY11 h x) a (a+n)) :
    Span9 (testX11 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testX11]
  have hl : line11 h x=true := by
    unfold line11
    rw [Bool.or_eq_true]
    right
    rw [hp.2.1,hp.2.2]
    exact slice_of_span10 _ _ _ hs
  simp only [hp.1,hl,Bool.or_true]

theorem spanLayer11 (h n : ℕ) (hp : xmax11 h=n) (hs : Span9 (testX11 h) 0 n) :
    Span9 layer11 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,layer11,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms combineRun11
#print axioms spanYofT11
#print axioms spanXofY11
#print axioms spanLayer11
end OeisA245212
