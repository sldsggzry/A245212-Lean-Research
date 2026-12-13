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
theorem cc86at71 : slice9 (testBlock9 86 59) 71 8 = true := by decide +kernel
theorem cc86at79 : slice9 (testBlock9 86 59) 79 8 = true := by decide +kernel
theorem cc86at87 : slice9 (testBlock9 86 59) 87 8 = true := by decide +kernel
theorem cc86at95 : slice9 (testBlock9 86 59) 95 8 = true := by decide +kernel
theorem cc86at103 : slice9 (testBlock9 86 59) 103 8 = true := by decide +kernel
theorem cc86at111 : slice9 (testBlock9 86 59) 111 8 = true := by decide +kernel
theorem cc86at119 : slice9 (testBlock9 86 59) 119 8 = true := by decide +kernel
theorem cc86at127 : slice9 (testBlock9 86 59) 127 8 = true := by decide +kernel
theorem cc86at135 : slice9 (testBlock9 86 59) 135 8 = true := by decide +kernel
theorem cc86at143 : slice9 (testBlock9 86 59) 143 8 = true := by decide +kernel
theorem cc86at151 : slice9 (testBlock9 86 59) 151 8 = true := by decide +kernel
theorem cc86at159 : slice9 (testBlock9 86 59) 159 8 = true := by decide +kernel
theorem cc86at167 : slice9 (testBlock9 86 59) 167 8 = true := by decide +kernel
theorem cc86at175 : slice9 (testBlock9 86 59) 175 3 = true := by decide +kernel
#print axioms cc86at71
#print axioms cc86at79
#print axioms cc86at87
#print axioms cc86at95
#print axioms cc86at103
#print axioms cc86at111
#print axioms cc86at119
#print axioms cc86at127
#print axioms cc86at135
#print axioms cc86at143
#print axioms cc86at151
#print axioms cc86at159
#print axioms cc86at167
#print axioms cc86at175
end OeisA245212
