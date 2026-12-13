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
theorem cc103at36 : slice9 (testBlock9 103 71) 36 52 = true := by decide +kernel
theorem cc103at88 : slice9 (testBlock9 103 71) 88 4 = true := by decide +kernel
theorem cc106at43 : slice9 (testBlock9 106 73) 43 52 = true := by decide +kernel
theorem cc106at95 : slice9 (testBlock9 106 73) 95 14 = true := by decide +kernel
theorem cc115at79 : slice9 (testBlock9 115 79) 79 52 = true := by decide +kernel
theorem cc115at131 : slice9 (testBlock9 115 79) 131 52 = true := by decide +kernel
theorem cc115at183 : slice9 (testBlock9 115 79) 183 17 = true := by decide +kernel
theorem cc121at141 : slice9 (testBlock9 121 83) 141 52 = true := by decide +kernel
theorem cc121at193 : slice9 (testBlock9 121 83) 193 52 = true := by decide +kernel
theorem cc121at245 : slice9 (testBlock9 121 83) 245 52 = true := by decide +kernel
theorem cc121at297 : slice9 (testBlock9 121 83) 297 52 = true := by decide +kernel
theorem cc121at349 : slice9 (testBlock9 121 83) 349 6 = true := by decide +kernel
theorem cc129at43 : slice9 (testBlock9 129 89) 43 52 = true := by decide +kernel
theorem cc129at95 : slice9 (testBlock9 129 89) 95 14 = true := by decide +kernel
#print axioms cc103at36
#print axioms cc103at88
#print axioms cc106at43
#print axioms cc106at95
#print axioms cc115at79
#print axioms cc115at131
#print axioms cc115at183
#print axioms cc121at141
#print axioms cc121at193
#print axioms cc121at245
#print axioms cc121at297
#print axioms cc121at349
#print axioms cc129at43
#print axioms cc129at95
end OeisA245212
