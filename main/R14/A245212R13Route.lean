import A245212R12All
import A245212R13Gates
import A245212R13Bridge
import A245212R13SqGates
import A245212R13SqBridge

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Global soundness of the two independently computed coverage
certificates. The k ranges outside the finite interval have already been
settled for all six orderings by the end-range theorem. -/
theorem covered2112_13 (l : Span9 layer13 13 201) (u : Span9 highLayer13 201 618)
    {k x y z w : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y*z*w^2)) ≠ (σ 1 (2^k*(x^2*y*z*w^2)) : ℤ) := by
  by_cases hk : k<12 ∨ 617≤k
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ordered2211_ends5 hk hx hw hy hz ox ow oy oz (hxy.trans (hyz.trans hzw)) hyz
        hxy.ne (hxy.trans hyz).ne (hyz.trans hzw).ne.symm hzw.ne.symm
  intro ha
  have p := constraints_of_eq13 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw ha
  rcases lt_or_ge (k+1) 201 with h|h
  · have ht := l (k+1) (by omega) h
    rw [(layer_fails13 p).1] at ht
    contradiction
  · have ht := u (k+1) h (by omega)
    rw [(layer_fails13 p).2] at ht
    contradiction

theorem covered1122_13 (l : Span9 layerSq13 13 201) (u : Span9 highLayerSq13 201 618)
    {k x y z w : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x*y*z^2*w^2)) ≠ (σ 1 (2^k*(x*y*z^2*w^2)) : ℤ) := by
  by_cases hk : k<12 ∨ 617≤k
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ordered2211_ends5 hk hz hw hx hy oz ow ox oy hzw hxy
        (hxy.trans hyz).ne.symm hyz.ne.symm (hxy.trans (hyz.trans hzw)).ne.symm
        (hyz.trans hzw).ne.symm
  intro ha
  have p := constraints_of_eqSq13 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw ha
  rcases lt_or_ge (k+1) 201 with h|h
  · have ht := l (k+1) (by omega) h
    rw [(layer_failsSq13 p).1] at ht
    contradiction
  · have ht := u (k+1) h (by omega)
    rw [(layer_failsSq13 p).2] at ht
    contradiction
#print axioms covered2112_13
#print axioms covered1122_13
end OeisA245212
