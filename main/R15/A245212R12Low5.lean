import A245212R11All
import A245212R12Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option Elab.async false
set_option maxHeartbeats 600000000
theorem cert12_13item5 : slice9 (testX12 18) 0 18 = true := by decide +kernel
theorem cert12_13item21 : slice9 (testX12 24) 3 21 = true := by decide +kernel
theorem cert12_13item37 : runPart12 26 13 2039 121240 3633 39 = true := by decide +kernel
theorem cert12_13item53 : runPart12 26 13 2039 179378 14535 41 = true := by decide +kernel
theorem cert12_13item69 : runPart12 26 13 2053 72187 3048 40 = true := by decide +kernel
theorem cert12_13item85 : runPart12 26 13 2069 27060 3686 41 = true := by decide +kernel
theorem cert12_13item101 : runPart12 26 13 2083 17430 2749 41 = true := by decide +kernel
theorem cert12_13item117 : runPart12 26 13 2089 13252 2481 41 = true := by decide +kernel
theorem cert12_13item133 : runPart12 26 13 2111 13467 3669 42 = true := by decide +kernel
theorem cert12_13item149 : runPart12 26 13 2131 13906 5955 43 = true := by decide +kernel
theorem cert12_13item165 : slice9 (testY12 26 13) 1072 4 = true := by decide +kernel
theorem cert12_13item181 : runPart12 26 13 2203 8427 3609 43 = true := by decide +kernel
theorem cert12_13item197 : runPart12 26 13 2237 7159 3065 43 = true := by decide +kernel
theorem cert12_13item213 : runPart12 26 13 2267 9055 5430 44 = true := by decide +kernel
theorem cert12_13item229 : slice9 (testY12 26 13) 1169 1 = true := by decide +kernel
theorem cert12_13item245 : slice9 (testY12 26 13) 1220 3 = true := by decide +kernel
theorem cert12_13item261 : slice9 (testY12 26 13) 1296 8 = true := by decide +kernel
theorem cert12_13item277 : slice9 (testY12 26 13) 1401 17 = true := by decide +kernel
theorem cert12_13item293 : slice9 (testY12 26 13) 1610 16 = true := by decide +kernel
theorem cert12_13item309 : slice9 (testY12 26 13) 1854 26 = true := by decide +kernel
theorem cert12_13item325 : slice9 (testY12 26 13) 2483 121 = true := by decide +kernel
theorem cert12_13item341 : slice9 (testX12 33) 0 33 = true := by decide +kernel
theorem cert12_13item357 : slice9 (testX12 37) 0 8 = true := by decide +kernel
theorem cert12_13item373 : runPart12 41 29 97 35124 2241 40 = true := by decide +kernel
theorem cert12_13item389 : runPart12 42 37 67 16934 2307 41 = true := by decide +kernel
theorem cert12_13item405 : slice9 (testX12 46) 0 6 = true := by decide +kernel
theorem cert12_13item421 : runPart12 46 29 157 64838 38890 44 = true := by decide +kernel
theorem cert12_13item437 : runPart12 48 29 199 48890 2766 40 = true := by decide +kernel
theorem cert12_13item453 : slice9 (testY12 49 29) 261 251 = true := by decide +kernel
theorem cert12_13item469 : runPart12 50 41 89 135357 2618 38 = true := by decide +kernel
theorem cert12_13item485 : runPart12 50 41 89 177247 2618 38 = true := by decide +kernel
theorem cert12_13item501 : runPart12 50 41 89 219138 2618 38 = true := by decide +kernel
theorem cert12_13item517 : slice9 (testX12 50) 10 41 = true := by decide +kernel
theorem cert12_13item533 : runPart12 52 29 379 22704 9726 43 = true := by decide +kernel
theorem cert12_13item549 : slice9 (testY12 54 29) 316 4 = true := by decide +kernel
theorem cert12_13item565 : slice9 (testX12 55) 0 6 = true := by decide +kernel
theorem cert12_13item581 : slice9 (testY12 56 29) 812 6 = true := by decide +kernel
theorem cert12_13item597 : slice9 (testY12 56 29) 1884 511 = true := by decide +kernel
theorem cert12_13item613 : runPart12 57 29 6619 1536416 4370 35 = true := by decide +kernel
theorem cert12_13item629 : runPart12 57 29 6619 1606340 4370 35 = true := by decide +kernel
theorem cert12_13item645 : runPart12 57 29 6619 1676264 4370 35 = true := by decide +kernel
theorem cert12_13item661 : runPart12 57 29 6619 1746188 4370 35 = true := by decide +kernel
theorem cert12_13item677 : runPart12 57 29 6619 1816112 4370 35 = true := by decide +kernel
theorem cert12_13item693 : runPart12 57 29 6619 1886036 4370 35 = true := by decide +kernel
theorem cert12_13item709 : runPart12 57 29 6619 1955960 4370 35 = true := by decide +kernel
theorem cert12_13item725 : runPart12 57 29 6619 2025884 4370 35 = true := by decide +kernel
theorem cert12_13item741 : runPart12 57 29 6619 2139511 8740 36 = true := by decide +kernel
theorem cert12_13item757 : runPart12 57 29 6619 2279359 8740 36 = true := by decide +kernel
theorem cert12_13item773 : runPart12 57 29 6619 2524093 17481 37 = true := by decide +kernel
theorem cert12_13item789 : runPart12 57 29 6619 2961118 34962 38 = true := by decide +kernel
theorem cert12_13item805 : runPart12 57 29 6637 362598 4102 37 = true := by decide +kernel
theorem cert12_13item821 : runPart12 57 29 6637 428233 4103 37 = true := by decide +kernel
theorem cert12_13item837 : runPart12 57 29 6637 493869 4102 37 = true := by decide +kernel
theorem cert12_13item853 : runPart12 57 29 6637 596425 16409 39 = true := by decide +kernel
theorem cert12_13item869 : runPart12 57 29 6653 216241 2447 37 = true := by decide +kernel
theorem cert12_13item885 : runPart12 57 29 6653 262724 4893 38 = true := by decide +kernel
theorem cert12_13item901 : runPart12 57 29 6659 215530 17006 40 = true := by decide +kernel
theorem cert12_13item917 : runPart12 57 29 6661 218738 4074 38 = true := by decide +kernel
theorem cert12_13item933 : runPart12 57 29 6673 155389 3258 38 = true := by decide +kernel
theorem cert12_13item949 : runPart12 57 29 6679 129434 2962 38 = true := by decide +kernel
theorem cert12_13item965 : runPart12 57 29 6689 115032 2573 38 = true := by decide +kernel
theorem cert12_13item981 : runPart12 57 29 6691 122129 5016 39 = true := by decide +kernel
theorem cert12_13item997 : runPart12 57 29 6701 237366 142382 44 = true := by decide +kernel
theorem cert12_13item1013 : runPart12 57 29 6709 111621 8163 40 = true := by decide +kernel
theorem cert12_13item1029 : runPart12 57 29 6733 82976 13094 41 = true := by decide +kernel
theorem cert12_13item1045 : runPart12 57 29 6761 67503 10653 41 = true := by decide +kernel
theorem cert12_13item1061 : runPart12 57 29 6779 88879 38077 43 = true := by decide +kernel
theorem cert12_13item1077 : slice9 (testY12 57 29) 3397 4 = true := by decide +kernel
theorem cert12_13item1093 : runPart12 57 29 6829 68761 29458 43 = true := by decide +kernel
theorem cert12_13item1109 : slice9 (testY12 57 29) 3449 4 = true := by decide +kernel
theorem cert12_13item1125 : slice9 (testY12 57 29) 3560 4 = true := by decide +kernel
theorem cert12_13item1141 : runPart12 57 29 7577 24375 14621 44 = true := by decide +kernel
theorem cert12_13item1157 : slice9 (testY12 57 29) 4514 72 = true := by decide +kernel
theorem cert12_13item1173 : slice9 (testY12 57 29) 5976 249 = true := by decide +kernel
theorem cert12_13item1189 : slice9 (testX12 58) 0 8 = true := by decide +kernel
theorem cert12_13item1205 : slice9 (testX12 60) 0 12 = true := by decide +kernel
theorem cert12_13item1221 : slice9 (testX12 62) 9 54 = true := by decide +kernel
theorem cert12_13item1237 : slice9 (testY12 65 37) 299 616 = true := by decide +kernel
theorem cert12_13item1253 : slice9 (testX12 69) 12 58 = true := by decide +kernel
theorem cert12_13item1269 : slice9 (testY12 71 37) 927 3 = true := by decide +kernel
theorem cert12_13item1285 : slice9 (testY12 71 37) 1671 2040 = true := by decide +kernel
theorem cert12_13item1301 : runPart12 73 41 521 233616 140141 44 = true := by decide +kernel
theorem cert12_13item1317 : runPart12 74 41 607 482873 206885 43 = true := by decide +kernel
theorem cert12_13item1333 : slice9 (testY12 77 41) 574 16 = true := by decide +kernel
theorem cert12_13item1349 : runPart12 78 41 1601 447958 191929 43 = true := by decide +kernel
theorem cert12_13item1365 : runPart12 79 41 2593 852411 2460 35 = true := by decide +kernel
theorem cert12_13item1381 : runPart12 79 41 2593 1155001 314890 42 = true := by decide +kernel
theorem cert12_13item1397 : slice9 (testY12 80 41) 3280 1 = true := by decide +kernel
theorem cert12_13item1413 : runPart12 80 41 6563 4082174 2956 33 = true := by decide +kernel
theorem cert12_13item1429 : runPart12 80 41 6563 4129470 2956 33 = true := by decide +kernel
theorem cert12_13item1445 : runPart12 80 41 6563 4176766 2956 33 = true := by decide +kernel
theorem cert12_13item1461 : runPart12 80 41 6563 4224062 2956 33 = true := by decide +kernel
theorem cert12_13item1477 : runPart12 80 41 6563 4271358 2956 33 = true := by decide +kernel
theorem cert12_13item1493 : runPart12 80 41 6563 4333434 5912 34 = true := by decide +kernel
theorem cert12_13item1509 : runPart12 80 41 6563 4428026 11824 35 = true := by decide +kernel
theorem cert12_13item1525 : runPart12 80 41 6563 4652682 23648 36 = true := by decide +kernel
theorem cert12_13item1541 : runPart12 80 41 6563 5929672 378368 40 = true := by decide +kernel
theorem cert12_13item1557 : runPart12 80 41 6569 1042837 2959 35 = true := by decide +kernel
theorem cert12_13item1573 : runPart12 80 41 6571 817947 2367 35 = true := by decide +kernel
theorem cert12_13item1589 : runPart12 80 41 6571 860561 4735 36 = true := by decide +kernel
theorem cert12_13item1605 : runPart12 80 41 6577 517604 2962 36 = true := by decide +kernel
theorem cert12_13item1621 : runPart12 80 41 6577 564996 2962 36 = true := by decide +kernel
theorem cert12_13item1637 : runPart12 80 41 6577 647932 11848 38 = true := by decide +kernel
theorem cert12_13item1653 : runPart12 80 41 6659 146272 62671 43 = true := by decide +kernel
theorem cert12_13item1669 : slice9 (testY12 80 41) 4578 141 = true := by decide +kernel
theorem cert12_13item1685 : slice9 (testX12 82) 0 84 = true := by decide +kernel
theorem cert12_13item1701 : runPart12 90 89 127 579280 49634 40 = true := by decide +kernel
theorem cert12_13item1717 : slice9 (testX12 96) 26 72 = true := by decide +kernel
theorem cert12_13item1733 : slice9 (testY12 101 53) 1223 1429 = true := by decide +kernel
theorem cert12_13item1749 : slice9 (testY12 102 53) 1804 50 = true := by decide +kernel
theorem cert12_13item1765 : runPart12 103 53 7283 3106781 266206 40 = true := by decide +kernel
theorem cert12_13item1781 : slice9 (testY12 103 53) 5129 256 = true := by decide +kernel
theorem cert12_13item1797 : slice9 (testX12 108) 0 33 = true := by decide +kernel
theorem cert12_13item1813 : slice9 (testY12 115 61) 4552 68 = true := by decide +kernel
theorem cert12_13item1829 : slice9 (testX12 119) 0 14 = true := by decide +kernel
theorem cert12_13item1845 : slice9 (testY12 119 61) 11363 1385 = true := by decide +kernel
theorem cert12_13item1861 : slice9 (testX12 122) 63 62 = true := by decide +kernel
theorem cert12_13item1877 : slice9 (testX12 130) 36 97 = true := by decide +kernel
theorem cert12_13item1893 : slice9 (testX12 137) 0 17 = true := by decide +kernel
theorem cert12_13item1909 : slice9 (testX12 140) 18 51 = true := by decide +kernel
#print axioms cert12_13item5
#print axioms cert12_13item21
#print axioms cert12_13item37
#print axioms cert12_13item53
#print axioms cert12_13item69
#print axioms cert12_13item85
#print axioms cert12_13item101
#print axioms cert12_13item117
#print axioms cert12_13item133
#print axioms cert12_13item149
#print axioms cert12_13item165
#print axioms cert12_13item181
#print axioms cert12_13item197
#print axioms cert12_13item213
#print axioms cert12_13item229
#print axioms cert12_13item245
#print axioms cert12_13item261
#print axioms cert12_13item277
#print axioms cert12_13item293
#print axioms cert12_13item309
#print axioms cert12_13item325
#print axioms cert12_13item341
#print axioms cert12_13item357
#print axioms cert12_13item373
#print axioms cert12_13item389
#print axioms cert12_13item405
#print axioms cert12_13item421
#print axioms cert12_13item437
#print axioms cert12_13item453
#print axioms cert12_13item469
#print axioms cert12_13item485
#print axioms cert12_13item501
#print axioms cert12_13item517
#print axioms cert12_13item533
#print axioms cert12_13item549
#print axioms cert12_13item565
#print axioms cert12_13item581
#print axioms cert12_13item597
#print axioms cert12_13item613
#print axioms cert12_13item629
#print axioms cert12_13item645
#print axioms cert12_13item661
#print axioms cert12_13item677
#print axioms cert12_13item693
#print axioms cert12_13item709
#print axioms cert12_13item725
#print axioms cert12_13item741
#print axioms cert12_13item757
#print axioms cert12_13item773
#print axioms cert12_13item789
#print axioms cert12_13item805
#print axioms cert12_13item821
#print axioms cert12_13item837
#print axioms cert12_13item853
#print axioms cert12_13item869
#print axioms cert12_13item885
#print axioms cert12_13item901
#print axioms cert12_13item917
#print axioms cert12_13item933
#print axioms cert12_13item949
#print axioms cert12_13item965
#print axioms cert12_13item981
#print axioms cert12_13item997
#print axioms cert12_13item1013
#print axioms cert12_13item1029
#print axioms cert12_13item1045
#print axioms cert12_13item1061
#print axioms cert12_13item1077
#print axioms cert12_13item1093
#print axioms cert12_13item1109
#print axioms cert12_13item1125
#print axioms cert12_13item1141
#print axioms cert12_13item1157
#print axioms cert12_13item1173
#print axioms cert12_13item1189
#print axioms cert12_13item1205
#print axioms cert12_13item1221
#print axioms cert12_13item1237
#print axioms cert12_13item1253
#print axioms cert12_13item1269
#print axioms cert12_13item1285
#print axioms cert12_13item1301
#print axioms cert12_13item1317
#print axioms cert12_13item1333
#print axioms cert12_13item1349
#print axioms cert12_13item1365
#print axioms cert12_13item1381
#print axioms cert12_13item1397
#print axioms cert12_13item1413
#print axioms cert12_13item1429
#print axioms cert12_13item1445
#print axioms cert12_13item1461
#print axioms cert12_13item1477
#print axioms cert12_13item1493
#print axioms cert12_13item1509
#print axioms cert12_13item1525
#print axioms cert12_13item1541
#print axioms cert12_13item1557
#print axioms cert12_13item1573
#print axioms cert12_13item1589
#print axioms cert12_13item1605
#print axioms cert12_13item1621
#print axioms cert12_13item1637
#print axioms cert12_13item1653
#print axioms cert12_13item1669
#print axioms cert12_13item1685
#print axioms cert12_13item1701
#print axioms cert12_13item1717
#print axioms cert12_13item1733
#print axioms cert12_13item1749
#print axioms cert12_13item1765
#print axioms cert12_13item1781
#print axioms cert12_13item1797
#print axioms cert12_13item1813
#print axioms cert12_13item1829
#print axioms cert12_13item1845
#print axioms cert12_13item1861
#print axioms cert12_13item1877
#print axioms cert12_13item1893
#print axioms cert12_13item1909
end OeisA245212
