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
theorem cert12_13item8 : slice9 (testX12 21) 0 3 = true := by decide +kernel
theorem cert12_13item24 : slice9 (testY12 26 13) 1014 5 = true := by decide +kernel
theorem cert12_13item40 : runPart12 26 13 2039 132141 3634 39 = true := by decide +kernel
theorem cert12_13item56 : runPart12 26 13 2053 32563 3048 40 = true := by decide +kernel
theorem cert12_13item72 : slice9 (testY12 26 13) 1027 4 = true := by decide +kernel
theorem cert12_13item88 : runPart12 26 13 2069 38118 3686 41 = true := by decide +kernel
theorem cert12_13item104 : runPart12 26 13 2083 25677 2748 41 = true := by decide +kernel
theorem cert12_13item120 : runPart12 26 13 2089 20695 2481 41 = true := by decide +kernel
theorem cert12_13item136 : runPart12 26 13 2111 24474 14676 44 = true := by decide +kernel
theorem cert12_13item152 : runPart12 26 13 2137 7531 2820 42 = true := by decide +kernel
theorem cert12_13item168 : runPart12 26 13 2153 11557 4949 43 = true := by decide +kernel
theorem cert12_13item184 : runPart12 26 13 2207 4719 3534 43 = true := by decide +kernel
theorem cert12_13item200 : runPart12 26 13 2239 7097 3039 43 = true := by decide +kernel
theorem cert12_13item216 : runPart12 26 13 2269 8987 5390 44 = true := by decide +kernel
theorem cert12_13item232 : slice9 (testY12 26 13) 1175 3 = true := by decide +kernel
theorem cert12_13item248 : slice9 (testY12 26 13) 1233 3 = true := by decide +kernel
theorem cert12_13item264 : slice9 (testY12 26 13) 1323 6 = true := by decide +kernel
theorem cert12_13item280 : slice9 (testY12 26 13) 1443 11 = true := by decide +kernel
theorem cert12_13item296 : slice9 (testY12 26 13) 1656 8 = true := by decide +kernel
theorem cert12_13item312 : slice9 (testY12 26 13) 1923 21 = true := by decide +kernel
theorem cert12_13item328 : slice9 (testX12 26) 3 23 = true := by decide +kernel
theorem cert12_13item344 : runPart12 34 37 43 18345 2894 41 = true := by decide +kernel
theorem cert12_13item360 : slice9 (testX12 38) 0 9 = true := by decide +kernel
theorem cert12_13item376 : runPart12 41 29 97 41846 2240 40 = true := by decide +kernel
theorem cert12_13item392 : runPart12 42 37 67 23856 2308 41 = true := by decide +kernel
theorem cert12_13item408 : runPart12 46 29 157 30809 2430 40 = true := by decide +kernel
theorem cert12_13item424 : slice9 (testX12 47) 0 6 = true := by decide +kernel
theorem cert12_13item440 : runPart12 48 29 199 57188 2766 40 = true := by decide +kernel
theorem cert12_13item456 : slice9 (testX12 50) 0 6 = true := by decide +kernel
theorem cert12_13item472 : runPart12 50 41 89 143211 2618 38 = true := by decide +kernel
theorem cert12_13item488 : runPart12 50 41 89 185102 2618 38 = true := by decide +kernel
theorem cert12_13item504 : runPart12 50 41 89 226992 2618 38 = true := by decide +kernel
theorem cert12_13item520 : runPart12 51 29 313 10670 3998 42 = true := by decide +kernel
theorem cert12_13item536 : slice9 (testY12 52 29) 245 126 = true := by decide +kernel
theorem cert12_13item552 : runPart12 54 29 641 12883 7728 44 = true := by decide +kernel
theorem cert12_13item568 : runPart12 55 29 919 28787 7847 42 = true := by decide +kernel
theorem cert12_13item584 : runPart12 56 29 1637 46431 7327 41 = true := by decide +kernel
theorem cert12_13item600 : slice9 (testX12 56) 17 40 = true := by decide +kernel
theorem cert12_13item616 : runPart12 57 29 6619 1549527 4370 35 = true := by decide +kernel
theorem cert12_13item632 : runPart12 57 29 6619 1619451 4370 35 = true := by decide +kernel
theorem cert12_13item648 : runPart12 57 29 6619 1689375 4370 35 = true := by decide +kernel
theorem cert12_13item664 : runPart12 57 29 6619 1759299 4370 35 = true := by decide +kernel
theorem cert12_13item680 : runPart12 57 29 6619 1829223 4370 35 = true := by decide +kernel
theorem cert12_13item696 : runPart12 57 29 6619 1899147 4370 35 = true := by decide +kernel
theorem cert12_13item712 : runPart12 57 29 6619 1969071 4370 35 = true := by decide +kernel
theorem cert12_13item728 : runPart12 57 29 6619 2038995 4370 35 = true := by decide +kernel
theorem cert12_13item744 : runPart12 57 29 6619 2165732 8741 36 = true := by decide +kernel
theorem cert12_13item760 : runPart12 57 29 6619 2305580 8741 36 = true := by decide +kernel
theorem cert12_13item776 : runPart12 57 29 6619 2576536 17481 37 = true := by decide +kernel
theorem cert12_13item792 : runPart12 57 29 6619 3066004 34962 38 = true := by decide +kernel
theorem cert12_13item808 : runPart12 57 29 6637 374904 4102 37 = true := by decide +kernel
theorem cert12_13item824 : runPart12 57 29 6637 440540 4102 37 = true := by decide +kernel
theorem cert12_13item840 : runPart12 57 29 6637 506175 4102 37 = true := by decide +kernel
theorem cert12_13item856 : runPart12 57 29 6637 645651 16409 39 = true := by decide +kernel
theorem cert12_13item872 : runPart12 57 29 6653 223581 2446 37 = true := by decide +kernel
theorem cert12_13item888 : runPart12 57 29 6653 287189 19571 40 = true := by decide +kernel
theorem cert12_13item904 : runPart12 57 29 6659 317566 136048 43 = true := by decide +kernel
theorem cert12_13item920 : runPart12 57 29 6661 239107 8147 39 = true := by decide +kernel
theorem cert12_13item936 : runPart12 57 29 6673 165163 3258 38 = true := by decide +kernel
theorem cert12_13item952 : runPart12 57 29 6679 138320 2962 38 = true := by decide +kernel
theorem cert12_13item968 : runPart12 57 29 6689 122752 2574 38 = true := by decide +kernel
theorem cert12_13item984 : runPart12 57 29 6691 147209 40128 42 = true := by decide +kernel
theorem cert12_13item1000 : runPart12 57 29 6703 101592 4351 39 = true := by decide +kernel
theorem cert12_13item1016 : runPart12 57 29 6709 217742 130610 44 = true := by decide +kernel
theorem cert12_13item1032 : runPart12 57 29 6733 174634 104752 44 = true := by decide +kernel
theorem cert12_13item1048 : runPart12 57 29 6761 142071 85220 44 = true := by decide +kernel
theorem cert12_13item1064 : runPart12 57 29 6781 52563 2352 39 = true := by decide +kernel
theorem cert12_13item1080 : runPart12 57 29 6803 52869 8343 41 = true := by decide +kernel
theorem cert12_13item1096 : runPart12 57 29 6833 38610 115752 45 = true := by decide +kernel
theorem cert12_13item1112 : slice9 (testY12 57 29) 3473 1 = true := by decide +kernel
theorem cert12_13item1128 : slice9 (testY12 57 29) 3593 12 = true := by decide +kernel
theorem cert12_13item1144 : slice9 (testY12 57 29) 3845 31 = true := by decide +kernel
theorem cert12_13item1160 : slice9 (testY12 57 29) 4718 91 = true := by decide +kernel
theorem cert12_13item1176 : slice9 (testY12 57 29) 6768 303 = true := by decide +kernel
theorem cert12_13item1192 : slice9 (testX12 58) 9 3 = true := by decide +kernel
theorem cert12_13item1208 : slice9 (testX12 61) 0 9 = true := by decide +kernel
theorem cert12_13item1224 : slice9 (testY12 63 37) 278 430 = true := by decide +kernel
theorem cert12_13item1240 : slice9 (testX12 65) 10 56 = true := by decide +kernel
theorem cert12_13item1256 : slice9 (testY12 70 37) 663 155 = true := by decide +kernel
theorem cert12_13item1272 : runPart12 71 37 1861 109886 9414 40 = true := by decide +kernel
theorem cert12_13item1288 : slice9 (testY12 71 41) 323 581 = true := by decide +kernel
theorem cert12_13item1304 : slice9 (testX12 73) 10 65 = true := by decide +kernel
theorem cert12_13item1320 : slice9 (testY12 74 41) 426 940 = true := by decide +kernel
theorem cert12_13item1336 : slice9 (testY12 77 41) 804 149 = true := by decide +kernel
theorem cert12_13item1352 : slice9 (testY12 78 41) 809 67 = true := by decide +kernel
theorem cert12_13item1368 : runPart12 79 41 2593 859791 2460 35 = true := by decide +kernel
theorem cert12_13item1384 : slice9 (testY12 79 41) 1297 44 = true := by decide +kernel
theorem cert12_13item1400 : runPart12 80 41 6563 4043746 2956 33 = true := by decide +kernel
theorem cert12_13item1416 : runPart12 80 41 6563 4091042 2956 33 = true := by decide +kernel
theorem cert12_13item1432 : runPart12 80 41 6563 4138338 2956 33 = true := by decide +kernel
theorem cert12_13item1448 : runPart12 80 41 6563 4185634 2956 33 = true := by decide +kernel
theorem cert12_13item1464 : runPart12 80 41 6563 4232930 2956 33 = true := by decide +kernel
theorem cert12_13item1480 : runPart12 80 41 6563 4280226 2956 33 = true := by decide +kernel
theorem cert12_13item1496 : runPart12 80 41 6563 4351170 5912 34 = true := by decide +kernel
theorem cert12_13item1512 : runPart12 80 41 6563 4463498 11824 35 = true := by decide +kernel
theorem cert12_13item1528 : runPart12 80 41 6563 4723626 23648 36 = true := by decide +kernel
theorem cert12_13item1544 : runPart12 80 41 6563 10091715 6053881 44 = true := by decide +kernel
theorem cert12_13item1560 : runPart12 80 41 6569 1057630 5916 36 = true := by decide +kernel
theorem cert12_13item1576 : runPart12 80 41 6571 825049 2368 35 = true := by decide +kernel
theorem cert12_13item1592 : runPart12 80 41 6571 884236 9469 37 = true := by decide +kernel
theorem cert12_13item1608 : runPart12 80 41 6577 526490 2962 36 = true := by decide +kernel
theorem cert12_13item1624 : runPart12 80 41 6577 573882 2962 36 = true := by decide +kernel
theorem cert12_13item1640 : runPart12 80 41 6577 695324 23696 39 = true := by decide +kernel
theorem cert12_13item1656 : slice9 (testY12 80 41) 3344 15 = true := by decide +kernel
theorem cert12_13item1672 : slice9 (testY12 80 41) 4983 150 = true := by decide +kernel
theorem cert12_13item1688 : slice9 (testX12 84) 26 60 = true := by decide +kernel
theorem cert12_13item1704 : runPart12 90 89 127 926716 397069 43 = true := by decide +kernel
theorem cert12_13item1720 : slice9 (testX12 98) 0 21 = true := by decide +kernel
theorem cert12_13item1736 : slice9 (testX12 101) 68 35 = true := by decide +kernel
theorem cert12_13item1752 : slice9 (testY12 102 53) 2104 682 = true := by decide +kernel
theorem cert12_13item1768 : runPart12 103 53 7283 4970225 2129651 43 = true := by decide +kernel
theorem cert12_13item1784 : slice9 (testY12 103 53) 6228 2595 = true := by decide +kernel
theorem cert12_13item1800 : slice9 (testX12 109) 36 76 = true := by decide +kernel
theorem cert12_13item1816 : slice9 (testX12 116) 0 14 = true := by decide +kernel
theorem cert12_13item1832 : slice9 (testY12 119 61) 8741 49 = true := by decide +kernel
theorem cert12_13item1848 : slice9 (testY12 119 61) 18419 3750 = true := by decide +kernel
theorem cert12_13item1864 : slice9 (testX12 124) 0 69 = true := by decide +kernel
theorem cert12_13item1880 : slice9 (testX12 131) 87 47 = true := by decide +kernel
theorem cert12_13item1896 : slice9 (testX12 137) 18 22 = true := by decide +kernel
theorem cert12_13item1912 : slice9 (testX12 141) 44 101 = true := by decide +kernel
#print axioms cert12_13item8
#print axioms cert12_13item24
#print axioms cert12_13item40
#print axioms cert12_13item56
#print axioms cert12_13item72
#print axioms cert12_13item88
#print axioms cert12_13item104
#print axioms cert12_13item120
#print axioms cert12_13item136
#print axioms cert12_13item152
#print axioms cert12_13item168
#print axioms cert12_13item184
#print axioms cert12_13item200
#print axioms cert12_13item216
#print axioms cert12_13item232
#print axioms cert12_13item248
#print axioms cert12_13item264
#print axioms cert12_13item280
#print axioms cert12_13item296
#print axioms cert12_13item312
#print axioms cert12_13item328
#print axioms cert12_13item344
#print axioms cert12_13item360
#print axioms cert12_13item376
#print axioms cert12_13item392
#print axioms cert12_13item408
#print axioms cert12_13item424
#print axioms cert12_13item440
#print axioms cert12_13item456
#print axioms cert12_13item472
#print axioms cert12_13item488
#print axioms cert12_13item504
#print axioms cert12_13item520
#print axioms cert12_13item536
#print axioms cert12_13item552
#print axioms cert12_13item568
#print axioms cert12_13item584
#print axioms cert12_13item600
#print axioms cert12_13item616
#print axioms cert12_13item632
#print axioms cert12_13item648
#print axioms cert12_13item664
#print axioms cert12_13item680
#print axioms cert12_13item696
#print axioms cert12_13item712
#print axioms cert12_13item728
#print axioms cert12_13item744
#print axioms cert12_13item760
#print axioms cert12_13item776
#print axioms cert12_13item792
#print axioms cert12_13item808
#print axioms cert12_13item824
#print axioms cert12_13item840
#print axioms cert12_13item856
#print axioms cert12_13item872
#print axioms cert12_13item888
#print axioms cert12_13item904
#print axioms cert12_13item920
#print axioms cert12_13item936
#print axioms cert12_13item952
#print axioms cert12_13item968
#print axioms cert12_13item984
#print axioms cert12_13item1000
#print axioms cert12_13item1016
#print axioms cert12_13item1032
#print axioms cert12_13item1048
#print axioms cert12_13item1064
#print axioms cert12_13item1080
#print axioms cert12_13item1096
#print axioms cert12_13item1112
#print axioms cert12_13item1128
#print axioms cert12_13item1144
#print axioms cert12_13item1160
#print axioms cert12_13item1176
#print axioms cert12_13item1192
#print axioms cert12_13item1208
#print axioms cert12_13item1224
#print axioms cert12_13item1240
#print axioms cert12_13item1256
#print axioms cert12_13item1272
#print axioms cert12_13item1288
#print axioms cert12_13item1304
#print axioms cert12_13item1320
#print axioms cert12_13item1336
#print axioms cert12_13item1352
#print axioms cert12_13item1368
#print axioms cert12_13item1384
#print axioms cert12_13item1400
#print axioms cert12_13item1416
#print axioms cert12_13item1432
#print axioms cert12_13item1448
#print axioms cert12_13item1464
#print axioms cert12_13item1480
#print axioms cert12_13item1496
#print axioms cert12_13item1512
#print axioms cert12_13item1528
#print axioms cert12_13item1544
#print axioms cert12_13item1560
#print axioms cert12_13item1576
#print axioms cert12_13item1592
#print axioms cert12_13item1608
#print axioms cert12_13item1624
#print axioms cert12_13item1640
#print axioms cert12_13item1656
#print axioms cert12_13item1672
#print axioms cert12_13item1688
#print axioms cert12_13item1704
#print axioms cert12_13item1720
#print axioms cert12_13item1736
#print axioms cert12_13item1752
#print axioms cert12_13item1768
#print axioms cert12_13item1784
#print axioms cert12_13item1800
#print axioms cert12_13item1816
#print axioms cert12_13item1832
#print axioms cert12_13item1848
#print axioms cert12_13item1864
#print axioms cert12_13item1880
#print axioms cert12_13item1896
#print axioms cert12_13item1912
end OeisA245212
