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
theorem cc25at39 : slice9 (testBlock9 25 17) 39 8 = true := by decide +kernel
theorem cc25at47 : slice9 (testBlock9 25 17) 47 8 = true := by decide +kernel
theorem cc25at55 : slice9 (testBlock9 25 17) 55 8 = true := by decide +kernel
theorem cc25at63 : slice9 (testBlock9 25 17) 63 8 = true := by decide +kernel
theorem cc25at71 : slice9 (testBlock9 25 17) 71 8 = true := by decide +kernel
theorem cc25at79 : slice9 (testBlock9 25 17) 79 8 = true := by decide +kernel
theorem cc25at87 : slice9 (testBlock9 25 17) 87 8 = true := by decide +kernel
theorem cc25at95 : slice9 (testBlock9 25 17) 95 5 = true := by decide +kernel
#print axioms cc25at39
#print axioms cc25at47
#print axioms cc25at55
#print axioms cc25at63
#print axioms cc25at71
#print axioms cc25at79
#print axioms cc25at87
#print axioms cc25at95
end OeisA245212
