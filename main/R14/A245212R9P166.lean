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
theorem verified166 : slice9 layer9 166 4 = true := by decide +kernel
theorem verified170 : slice9 layer9 170 4 = true := by decide +kernel
theorem verified174 : slice9 layer9 174 4 = true := by decide +kernel
theorem verified178 : slice9 layer9 178 4 = true := by decide +kernel
theorem verified182 : slice9 layer9 182 4 = true := by decide +kernel
theorem verified186 : slice9 layer9 186 4 = true := by decide +kernel
theorem verified190 : slice9 layer9 190 4 = true := by decide +kernel
theorem verified194 : slice9 layer9 194 4 = true := by decide +kernel
theorem verified198 : slice9 layer9 198 4 = true := by decide +kernel
theorem verified202 : slice9 layer9 202 4 = true := by decide +kernel
theorem verified206 : slice9 layer9 206 4 = true := by decide +kernel
theorem verified210 : slice9 layer9 210 4 = true := by decide +kernel
theorem verified214 : slice9 layer9 214 4 = true := by decide +kernel
theorem verified218 : slice9 layer9 218 4 = true := by decide +kernel
theorem verified222 : slice9 layer9 222 4 = true := by decide +kernel
theorem verified226 : slice9 layer9 226 4 = true := by decide +kernel
theorem verified230 : slice9 layer9 230 4 = true := by decide +kernel
theorem verified234 : slice9 layer9 234 4 = true := by decide +kernel
theorem verified238 : slice9 layer9 238 4 = true := by decide +kernel
theorem verified242 : slice9 layer9 242 4 = true := by decide +kernel
theorem verified246 : slice9 layer9 246 4 = true := by decide +kernel
theorem verified250 : slice9 layer9 250 4 = true := by decide +kernel
theorem verified254 : slice9 layer9 254 4 = true := by decide +kernel
theorem verified258 : slice9 layer9 258 3 = true := by decide +kernel
#print axioms verified166
#print axioms verified170
#print axioms verified174
#print axioms verified178
#print axioms verified182
#print axioms verified186
#print axioms verified190
#print axioms verified194
#print axioms verified198
#print axioms verified202
#print axioms verified206
#print axioms verified210
#print axioms verified214
#print axioms verified218
#print axioms verified222
#print axioms verified226
#print axioms verified230
#print axioms verified234
#print axioms verified238
#print axioms verified242
#print axioms verified246
#print axioms verified250
#print axioms verified254
#print axioms verified258
end OeisA245212
