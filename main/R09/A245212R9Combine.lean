import A245212Round8
import A245212R9Verify
import A245212R9Slice
import A245212R9Foundation
import A245212R9Bridge
import A245212R9Gates

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- Half-open ranges. Combining checked pieces uses ordinary proof
terms; the kernel need not evaluate an entire large layer in one go. -/
def Span9 (f : ℕ → Bool) (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → f i=true

theorem all_intro9 {f : ℕ → Bool} {n : ℕ} (hp : ∀ i, i < n → f i=true) :
    rAll f n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rAll,Bool.and_eq_true]
    exact ⟨hp n (by omega),ih (fun i h => hp i (by omega))⟩

theorem span_checked9 (f : ℕ → Bool) (l n : ℕ) (hs : slice9 f l n = true) :
    Span9 f l (l+n) := by
  intro i hi hi'
  have hp := rAll_point (test:=fun j => f (l+j)) hs (show i-l<n by omega)
  rw [Nat.add_sub_of_le hi] at hp
  exact hp

theorem span_join9 (f : ℕ → Bool) (l b u : ℕ)
    (h1 : Span9 f l b) (h2 : Span9 f b u) : Span9 f l u := by
  intro i hl hu
  exact (lt_or_ge i b).elim (fun h => h1 i hl h) (fun h => h2 i h hu)

theorem span_line9 (h x : ℕ)
    (hp : Span9 (testBlock9 h x) (start9 h x) (start9 h x+count9 h x)) :
    line9 h x=true := by
  have hc : slice9 (testBlock9 h x) (start9 h x) (count9 h x)=true := by
    apply all_intro9
    intro i hi
    exact hp _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
  unfold line9
  rw [Bool.or_eq_true]
  exact Or.inr hc

theorem span_layer9 (h x l n : ℕ) (ho : elsewhere9 h x=true)
    (he : start9 h x=l ∧ count9 h x=n)
    (hs : Span9 (testBlock9 h x) l (l+n)) : Span9 layer9 h (h+1) := by
  have hx : line9 h x=true := span_line9 h x (by rw [he.1,he.2];exact hs)
  intro i hl hu
  rw [show i=h by omega]
  unfold layer9
  apply all_intro9
  intro j hj
  have ha := rAll_point (test:=fun t => let u:=2*t+3; u==x || !candidate9 u || line9 h u) ho hj
  by_cases ht : 2*j+3=x
  · simp only [ht,hx,Bool.or_true]
  · simpa only [show (2*j+3==x)=false from beq_eq_false_iff_ne.mpr ht,Bool.false_or] using ha

/-- Closed 2211 statement conditional only on the finite family of
kernel checks supplied by the final module. -/
theorem finish2211_9 (hall : Span9 layer9 25 618) {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y^2*z*w)) ≠ (σ 1 (2^k*(x^2*y^2*z*w)) : ℤ) := by
  by_cases hk : k<24 ∨ 617≤k
  · exact ordered_layers8 hk hx hy hz hw ox oy oz ow hxy hyz hzw
  intro he
  have hp := constraints_of_eq9 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw he
  have ht := hall (k+1) (by omega) (by omega)
  rw [layer9_fails hp] at ht
  contradiction
#print axioms all_intro9
#print axioms span_checked9
#print axioms span_join9
#print axioms span_line9
#print axioms span_layer9
#print axioms finish2211_9
end OeisA245212
