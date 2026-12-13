import A245212R9All
import A245212R10Verify
import A245212R10Split

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option Elab.async false
set_option maxHeartbeats 600000000
theorem hi120to123 : slice9 highLayer10 120 3 = true := by decide +kernel
theorem hi123to127 : slice9 highLayer10 123 4 = true := by decide +kernel
theorem hi127to131 : slice9 highLayer10 127 4 = true := by decide +kernel
theorem hi131to135 : slice9 highLayer10 131 4 = true := by decide +kernel
theorem hi135to138 : slice9 highLayer10 135 3 = true := by decide +kernel
theorem hi138to139 : slice9 highLayer10 138 1 = true := by decide +kernel
theorem hi139to140 : slice9 highLayer10 139 1 = true := by decide +kernel
theorem hi140to141 : slice9 highLayer10 140 1 = true := by decide +kernel
theorem hi141to142 : slice9 highLayer10 141 1 = true := by decide +kernel
theorem hi142to143 : slice9 highLayer10 142 1 = true := by decide +kernel
theorem hi143to148 : slice9 highLayer10 143 5 = true := by decide +kernel
theorem hi148to153 : slice9 highLayer10 148 5 = true := by decide +kernel
theorem hi153to158 : slice9 highLayer10 153 5 = true := by decide +kernel
theorem hi158to163 : slice9 highLayer10 158 5 = true := by decide +kernel
theorem hi163to166 : slice9 highLayer10 163 3 = true := by decide +kernel
#print axioms hi120to123
#print axioms hi123to127
#print axioms hi127to131
#print axioms hi131to135
#print axioms hi135to138
#print axioms hi138to139
#print axioms hi139to140
#print axioms hi140to141
#print axioms hi141to142
#print axioms hi142to143
#print axioms hi143to148
#print axioms hi148to153
#print axioms hi153to158
#print axioms hi158to163
#print axioms hi163to166
end OeisA245212
