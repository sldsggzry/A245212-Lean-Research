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
theorem verified261 : slice9 layer9 261 9 = true := by decide +kernel
theorem verified270 : slice9 layer9 270 9 = true := by decide +kernel
theorem verified279 : slice9 layer9 279 9 = true := by decide +kernel
theorem verified288 : slice9 layer9 288 9 = true := by decide +kernel
theorem verified297 : slice9 layer9 297 9 = true := by decide +kernel
theorem verified306 : slice9 layer9 306 9 = true := by decide +kernel
theorem verified315 : slice9 layer9 315 9 = true := by decide +kernel
theorem verified324 : slice9 layer9 324 9 = true := by decide +kernel
theorem verified333 : slice9 layer9 333 9 = true := by decide +kernel
theorem verified342 : slice9 layer9 342 9 = true := by decide +kernel
theorem verified351 : slice9 layer9 351 9 = true := by decide +kernel
theorem verified360 : slice9 layer9 360 9 = true := by decide +kernel
theorem verified369 : slice9 layer9 369 9 = true := by decide +kernel
theorem verified378 : slice9 layer9 378 9 = true := by decide +kernel
theorem verified387 : slice9 layer9 387 9 = true := by decide +kernel
theorem verified396 : slice9 layer9 396 9 = true := by decide +kernel
theorem verified405 : slice9 layer9 405 7 = true := by decide +kernel
#print axioms verified261
#print axioms verified270
#print axioms verified279
#print axioms verified288
#print axioms verified297
#print axioms verified306
#print axioms verified315
#print axioms verified324
#print axioms verified333
#print axioms verified342
#print axioms verified351
#print axioms verified360
#print axioms verified369
#print axioms verified378
#print axioms verified387
#print axioms verified396
#print axioms verified405
end OeisA245212
