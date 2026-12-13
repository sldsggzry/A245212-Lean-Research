import A245212R12All
import A245212R13SqVerify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The entire exceptionally long 1122 row is rejected by one rectangle.
The left end still has the correct root order; a size test alone does
not reject it. No distinct-prime premise is required for this check. -/
theorem single_rectangle13 :
    let h:=189; let x:=97; let y:=33013;
    let A:=ASq13 h x y; let B:=BSq13 h x y; let C:=CSq13 h x y;
    let D:=DSq13 h x y; let E:=ESq13 h x y;
    let i:=loISq13 h x y; let n:=sizeISq13 h x y;
    let m:=weight13 A B C (2*i+1);
    i=78948556 ∧ n=157879530 ∧
    2*i+1<rootSq13 A B C D E (2*i+1) ∧
    panelSq13 A B C D E (m*B%A) (m*C%A) i n=true := by decide +kernel
#print axioms single_rectangle13
end OeisA245212
