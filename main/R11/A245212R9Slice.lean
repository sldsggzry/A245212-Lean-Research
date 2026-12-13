import A245212Round8
import A245212R9Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def slice9 (f : ℕ → Bool) (offset n : ℕ) : Bool := rAll (fun i => f (offset+i)) n

def testBlock9 (h x : ℕ) : ℕ → Bool :=
  block9 h x (rLeft h (36*x^2)) (rAlpha h * rf 2 x) (rBeta h * rs 2 x) (period7 h)

def elsewhere9 (h y : ℕ) : Bool :=
  rAll (fun i => let x := 2*i+3; x==y || !candidate9 x || line9 h x) (rXCount h 4 36)
end OeisA245212
