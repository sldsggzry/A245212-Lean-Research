import A245212R10All
import A245212R11Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option Elab.async false
set_option maxHeartbeats 600000000
theorem proof11_53item0 : slice9 (testX11 53) 0 17 = true := by decide +kernel
theorem proof11_53item1 : slice9 (testY11 53 37) 607 1 = true := by decide +kernel
theorem proof11_53item2 : slice9 (testY11 53 37) 609 9 = true := by decide +kernel
theorem proof11_53item3 : slice9 (testY11 53 37) 619 487 = true := by decide +kernel
theorem proof11_53item4 : slice9 (testY11 53 37) 1106 672 = true := by decide +kernel
theorem proof11_53item5 : slice9 (testY11 53 37) 1778 1860 = true := by decide +kernel
theorem proof11_53item6 : slice9 (testX11 53) 18 4 = true := by decide +kernel
theorem proof11_53item7 : slice9 (testX11 53) 22 28 = true := by decide +kernel
theorem proof11_53item8 : slice9 (testX11 53) 50 59 = true := by decide +kernel
#print axioms proof11_53item0
#print axioms proof11_53item1
#print axioms proof11_53item2
#print axioms proof11_53item3
#print axioms proof11_53item4
#print axioms proof11_53item5
#print axioms proof11_53item6
#print axioms proof11_53item7
#print axioms proof11_53item8
end OeisA245212
