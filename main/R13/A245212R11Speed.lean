import A245212R10All
import A245212R11Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def sweep11 (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0,_,_,_,_ => true
 | n+1,a,b,c,d => (Nat.beq (Nat.mod a b) 0).not && sweep11 p q n (Nat.add a c) (Nat.add b d) (Nat.add c p) (Nat.add d q)
def switch11 (a b c d e : ℕ) (t : ℕ) :=
 sweep11 (8*b) (8*a) 256 (b*t*t+e*t+c) (a*t*t-(d*t+e)) (4*b*(t+1)+2*e) (4*a*(t+1)-2*d)
def fast11 (A B D E F : ℕ) : ℕ → ℕ → Bool
 | 0, t => switch11 A B F D E t
 | n+1,t => fast11 A B D E F n t && fast11 A B D E F n (Nat.add t (Nat.shiftLeft 512 n))
end OeisA245212
