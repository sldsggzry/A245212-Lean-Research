import A245212R12All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def march13 (p q s : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | n+1,M,L,K =>
    let t:=(Nat.div L M).succ
    (Nat.beq (Nat.mod K t) 0).not && march13 p q s n (Nat.add M p) (Nat.add L q) (Nat.add K s)

def quick13 (A B D E F : ℕ) : ℕ → ℕ → Bool
  | 0,r => march13 (4*A) (4*D) (4*E) 256 (A*r-B) (D*r+E) (E*r+F)
  | n+1,r => quick13 A B D E F n r && quick13 A B D E F n (Nat.add r (Nat.shiftLeft 1024 n))

end OeisA245212
