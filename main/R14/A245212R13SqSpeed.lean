import A245212R12All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Simultaneous second differences for the three quadratics in r.
Each step costs six additions, a quotient and a remainder. -/
def sqMarch13 (p q s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_,_ => true
  | n+1,M,L,K,a,b,c =>
    let t:=(Nat.div L M).succ
    (Nat.beq (Nat.mod K t) 0).not &&
      sqMarch13 p q s n (Nat.add M a) (Nat.add L b) (Nat.add K c)
        (Nat.add a p) (Nat.add b q) (Nat.add c s)

def sqQuick13 (A B C D E F : ℕ) : ℕ → ℕ → Bool
  | 0,r => sqMarch13 (8*A) (8*B) (8*C) 256 (bot10 A B C r) (top10 B D E r) (top10 C E F r)
            (4*A*(r+1)-2*B) (4*B*(r+1)+2*D) (4*C*(r+1)+2*E)
  | n+1,r => sqQuick13 A B C D E F n r && sqQuick13 A B C D E F n (Nat.add r (Nat.shiftLeft 512 n))

end OeisA245212
