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
theorem verified100 : slice9 layer9 100 1 = true := by decide +kernel
theorem verified101 : slice9 layer9 101 1 = true := by decide +kernel
theorem verified102 : slice9 layer9 102 1 = true := by decide +kernel
theorem other103 : elsewhere9 103 71 = true := by decide +kernel
theorem verified104 : slice9 layer9 104 1 = true := by decide +kernel
theorem verified105 : slice9 layer9 105 1 = true := by decide +kernel
theorem other106 : elsewhere9 106 73 = true := by decide +kernel
theorem verified107 : slice9 layer9 107 1 = true := by decide +kernel
theorem verified108 : slice9 layer9 108 1 = true := by decide +kernel
theorem verified109 : slice9 layer9 109 1 = true := by decide +kernel
theorem verified110 : slice9 layer9 110 1 = true := by decide +kernel
theorem verified111 : slice9 layer9 111 1 = true := by decide +kernel
theorem verified112 : slice9 layer9 112 1 = true := by decide +kernel
theorem verified113 : slice9 layer9 113 1 = true := by decide +kernel
theorem verified114 : slice9 layer9 114 1 = true := by decide +kernel
theorem other115 : elsewhere9 115 79 = true := by decide +kernel
theorem verified116 : slice9 layer9 116 1 = true := by decide +kernel
theorem verified117 : slice9 layer9 117 1 = true := by decide +kernel
theorem verified118 : slice9 layer9 118 1 = true := by decide +kernel
theorem verified119 : slice9 layer9 119 1 = true := by decide +kernel
theorem verified120 : slice9 layer9 120 1 = true := by decide +kernel
theorem other121 : elsewhere9 121 83 = true := by decide +kernel
theorem verified122 : slice9 layer9 122 1 = true := by decide +kernel
theorem verified123 : slice9 layer9 123 1 = true := by decide +kernel
theorem verified124 : slice9 layer9 124 1 = true := by decide +kernel
theorem verified125 : slice9 layer9 125 1 = true := by decide +kernel
theorem verified126 : slice9 layer9 126 1 = true := by decide +kernel
theorem verified127 : slice9 layer9 127 1 = true := by decide +kernel
theorem verified128 : slice9 layer9 128 1 = true := by decide +kernel
theorem other129 : elsewhere9 129 89 = true := by decide +kernel
#print axioms verified100
#print axioms verified101
#print axioms verified102
#print axioms other103
#print axioms verified104
#print axioms verified105
#print axioms other106
#print axioms verified107
#print axioms verified108
#print axioms verified109
#print axioms verified110
#print axioms verified111
#print axioms verified112
#print axioms verified113
#print axioms verified114
#print axioms other115
#print axioms verified116
#print axioms verified117
#print axioms verified118
#print axioms verified119
#print axioms verified120
#print axioms other121
#print axioms verified122
#print axioms verified123
#print axioms verified124
#print axioms verified125
#print axioms verified126
#print axioms verified127
#print axioms verified128
#print axioms other129
end OeisA245212
