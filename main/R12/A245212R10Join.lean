import A245212R9All
import A245212R10Verify
import A245212R10Split

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- The check is closed under joining its two halves. The disjunction
with the rectangle criterion only shortens the calculation. -/
theorem walk_join10 (A B D E F b d j n k : ℕ) (hn : 32<n)
    (hl : walk10 A B D E F b d k j (n/2)=true)
    (hr : walk10 A B D E F b d k (j+n/2) (n-n/2)=true) :
    walk10 A B D E F b d (k+1) j n=true := by
  rw [walk10,if_neg hn.not_ge,hl,hr,Bool.and_true,Bool.or_true]

theorem combineRun10 (h x y j n k : ℕ) (hn : 32<n)
    (hl : runPart10 h x y j (n/2) k=true)
    (hr : runPart10 h x y (j+n/2) (n-n/2) k=true) :
    runPart10 h x y j n (k+1)=true := by
  unfold runPart10 at hl hr ⊢
  exact walk_join10 _ _ _ _ _ _ _ _ _ _ hn hl hr

theorem spanYofT10 (h x j y a n : ℕ)
    (hp : 2*j+1=y ∧ loI10 h x y=a ∧ sizeI10 h x y=n)
    (ht : runPart10 h x y a n 45=true) :
    Span9 (testY10 h x) j (j+1) := by
  intro i hi hi'
  rw [show i=j by omega,testY10,hp.1]
  have he : run10 h x y (loI10 h x y) (sizeI10 h x y)=true := by
    rw [hp.2.1,hp.2.2]
    exact ht
  unfold yTest10
  rw [Bool.or_eq_true]
  exact Or.inr he

theorem slice_of_span10 (f : ℕ → Bool) (l n : ℕ) (hs : Span9 f l (l+n)) :
    slice9 f l n=true := by
  apply all_intro9
  intro i hi
  exact hs _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)

theorem spanXofY10 (h i x a n : ℕ)
    (hp : 4*i+5=x ∧ startY10 h x=a ∧ countY10 h x=n)
    (hs : Span9 (testY10 h x) a (a+n)) :
    Span9 (testX10 h) i (i+1) := by
  intro j hj hj'
  rw [show j=i by omega,testX10]
  have hl : line10 h x=true := by
    unfold line10
    rw [Bool.or_eq_true]
    right
    rw [hp.2.1,hp.2.2]
    exact slice_of_span10 _ _ _ hs
  simp only [hp.1,hl,Bool.or_true]

theorem spanLayer10 (h n : ℕ) (hp : xmax10 h=n) (hs : Span9 (testX10 h) 0 n) :
    Span9 layer10 h (h+1) := by
  intro i hi hi'
  rw [show i=h by omega,layer10,hp]
  exact all_intro9 (fun j hj => hs j (Nat.zero_le j) hj)
#print axioms walk_join10
#print axioms combineRun10
#print axioms spanYofT10
#print axioms slice_of_span10
#print axioms spanXofY10
#print axioms spanLayer10
end OeisA245212
