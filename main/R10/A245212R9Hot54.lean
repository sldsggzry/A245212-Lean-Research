import A245212Round8
import A245212R9Verify
import A245212R9Slice

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option Elab.async false
set_option maxHeartbeats 400000000
theorem cc54at39 : slice9 (testBlock9 54 37) 39 8 = true := by decide +kernel
theorem cc54at47 : slice9 (testBlock9 54 37) 47 8 = true := by decide +kernel
theorem cc54at55 : slice9 (testBlock9 54 37) 55 8 = true := by decide +kernel
theorem cc54at63 : slice9 (testBlock9 54 37) 63 8 = true := by decide +kernel
theorem cc54at71 : slice9 (testBlock9 54 37) 71 8 = true := by decide +kernel
theorem cc54at79 : slice9 (testBlock9 54 37) 79 8 = true := by decide +kernel
theorem cc54at87 : slice9 (testBlock9 54 37) 87 8 = true := by decide +kernel
theorem cc54at95 : slice9 (testBlock9 54 37) 95 3 = true := by decide +kernel
#print axioms cc54at39
#print axioms cc54at47
#print axioms cc54at55
#print axioms cc54at63
#print axioms cc54at71
#print axioms cc54at79
#print axioms cc54at87
#print axioms cc54at95
end OeisA245212
