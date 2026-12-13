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
theorem cert12_13item1 : slice9 (testX12 14) 0 14 = true := by decide +kernel
theorem cert12_13item17 : slice9 (testY12 24 13) 93 5 = true := by decide +kernel
theorem cert12_13item33 : runPart12 26 13 2039 106706 3633 39 = true := by decide +kernel
theorem cert12_13item49 : runPart12 26 13 2039 164844 3633 39 = true := by decide +kernel
theorem cert12_13item65 : runPart12 26 13 2053 59995 3048 40 = true := by decide +kernel
theorem cert12_13item81 : runPart12 26 13 2063 57687 34592 44 = true := by decide +kernel
theorem cert12_13item97 : runPart12 26 13 2081 29490 2852 41 = true := by decide +kernel
theorem cert12_13item113 : runPart12 26 13 2087 23952 2564 41 = true := by decide +kernel
theorem cert12_13item129 : runPart12 26 13 2099 24233 4274 42 = true := by decide +kernel
theorem cert12_13item145 : runPart12 26 13 2129 14171 6068 43 = true := by decide +kernel
theorem cert12_13item161 : runPart12 26 13 2143 7155 2679 42 = true := by decide +kernel
theorem cert12_13item177 : runPart12 26 13 2179 9669 4141 43 = true := by decide +kernel
theorem cert12_13item193 : runPart12 26 13 2221 7700 3297 43 = true := by decide +kernel
theorem cert12_13item209 : runPart12 26 13 2251 9639 5781 44 = true := by decide +kernel
theorem cert12_13item225 : slice9 (testY12 26 13) 1148 6 = true := by decide +kernel
theorem cert12_13item241 : slice9 (testY12 26 13) 1205 3 = true := by decide +kernel
theorem cert12_13item257 : slice9 (testY12 26 13) 1275 3 = true := by decide +kernel
theorem cert12_13item273 : slice9 (testY12 26 13) 1374 9 = true := by decide +kernel
theorem cert12_13item289 : slice9 (testY12 26 13) 1559 22 = true := by decide +kernel
theorem cert12_13item305 : slice9 (testY12 26 13) 1785 18 = true := by decide +kernel
theorem cert12_13item321 : slice9 (testY12 26 13) 2220 39 = true := by decide +kernel
theorem cert12_13item337 : slice9 (testY12 31 17) 138 203 = true := by decide +kernel
theorem cert12_13item353 : slice9 (testX12 35) 0 8 = true := by decide +kernel
theorem cert12_13item369 : runPart12 41 29 97 26162 2241 40 = true := by decide +kernel
theorem cert12_13item385 : slice9 (testX12 41) 7 35 = true := by decide +kernel
theorem cert12_13item401 : slice9 (testX12 44) 9 36 = true := by decide +kernel
theorem cert12_13item417 : runPart12 46 29 157 52684 2431 40 = true := by decide +kernel
theorem cert12_13item433 : runPart12 48 29 199 37826 2766 40 = true := by decide +kernel
theorem cert12_13item449 : slice9 (testX12 48) 21 28 = true := by decide +kernel
theorem cert12_13item465 : runPart12 50 41 89 124884 2618 38 = true := by decide +kernel
theorem cert12_13item481 : runPart12 50 41 89 166774 2618 38 = true := by decide +kernel
theorem cert12_13item497 : runPart12 50 41 89 208665 2618 38 = true := by decide +kernel
theorem cert12_13item513 : runPart12 50 41 89 253173 5237 39 = true := by decide +kernel
theorem cert12_13item529 : slice9 (testX12 52) 0 6 = true := by decide +kernel
theorem cert12_13item545 : runPart12 54 29 631 19124 3018 41 = true := by decide +kernel
theorem cert12_13item561 : runPart12 54 61 67 9382 4020 43 = true := by decide +kernel
theorem cert12_13item577 : slice9 (testY12 55 29) 1136 915 = true := by decide +kernel
theorem cert12_13item593 : slice9 (testY12 56 29) 1136 133 = true := by decide +kernel
theorem cert12_13item609 : runPart12 57 29 6619 1518935 4370 35 = true := by decide +kernel
theorem cert12_13item625 : runPart12 57 29 6619 1588859 4370 35 = true := by decide +kernel
theorem cert12_13item641 : runPart12 57 29 6619 1658783 4370 35 = true := by decide +kernel
theorem cert12_13item657 : runPart12 57 29 6619 1728707 4370 35 = true := by decide +kernel
theorem cert12_13item673 : runPart12 57 29 6619 1798631 4370 35 = true := by decide +kernel
theorem cert12_13item689 : runPart12 57 29 6619 1868555 4370 35 = true := by decide +kernel
theorem cert12_13item705 : runPart12 57 29 6619 1938479 4370 35 = true := by decide +kernel
theorem cert12_13item721 : runPart12 57 29 6619 2008403 4370 35 = true := by decide +kernel
theorem cert12_13item737 : runPart12 57 29 6619 2104549 8740 36 = true := by decide +kernel
theorem cert12_13item753 : runPart12 57 29 6619 2244397 8740 36 = true := by decide +kernel
theorem cert12_13item769 : runPart12 57 29 6619 2454169 17481 37 = true := by decide +kernel
theorem cert12_13item785 : runPart12 57 29 6619 2821270 34962 38 = true := by decide +kernel
theorem cert12_13item801 : slice9 (testY12 57 29) 3310 8 = true := by decide +kernel
theorem cert12_13item817 : runPart12 57 29 6637 411824 4103 37 = true := by decide +kernel
theorem cert12_13item833 : runPart12 57 29 6637 477460 4103 37 = true := by decide +kernel
theorem cert12_13item849 : runPart12 57 29 6637 563607 8204 38 = true := by decide +kernel
theorem cert12_13item865 : slice9 (testY12 57 29) 3319 7 = true := by decide +kernel
theorem cert12_13item881 : runPart12 57 29 6653 245599 2447 37 = true := by decide +kernel
theorem cert12_13item897 : runPart12 57 29 6659 194272 4252 38 = true := by decide +kernel
theorem cert12_13item913 : runPart12 57 29 6661 202443 4074 38 = true := by decide +kernel
theorem cert12_13item929 : runPart12 57 29 6673 142357 3258 38 = true := by decide +kernel
theorem cert12_13item945 : runPart12 57 29 6673 243355 104255 43 = true := by decide +kernel
theorem cert12_13item961 : runPart12 57 29 6679 316052 189580 44 = true := by decide +kernel
theorem cert12_13item977 : runPart12 57 29 6691 112097 2508 38 = true := by decide +kernel
theorem cert12_13item993 : runPart12 57 29 6701 108332 4450 39 = true := by decide +kernel
theorem cert12_13item1009 : runPart12 57 29 6709 91213 4082 39 = true := by decide +kernel
theorem cert12_13item1025 : slice9 (testY12 57 29) 3360 6 = true := by decide +kernel
theorem cert12_13item1041 : slice9 (testY12 57 29) 3369 11 = true := by decide +kernel
theorem cert12_13item1057 : runPart12 57 29 6779 50803 4759 40 = true := by decide +kernel
theorem cert12_13item1073 : runPart12 57 29 6793 55732 8795 41 = true := by decide +kernel
theorem cert12_13item1089 : runPart12 57 29 6829 39304 3682 40 = true := by decide +kernel
theorem cert12_13item1105 : slice9 (testY12 57 29) 3431 3 = true := by decide +kernel
theorem cert12_13item1121 : slice9 (testY12 57 29) 3519 9 = true := by decide +kernel
theorem cert12_13item1137 : slice9 (testY12 57 29) 3773 15 = true := by decide +kernel
theorem cert12_13item1153 : slice9 (testY12 57 29) 4263 60 = true := by decide +kernel
theorem cert12_13item1169 : slice9 (testY12 57 29) 5493 92 = true := by decide +kernel
theorem cert12_13item1185 : slice9 (testY12 57 29) 14801 77 = true := by decide +kernel
theorem cert12_13item1201 : slice9 (testX12 59) 0 9 = true := by decide +kernel
theorem cert12_13item1217 : runPart12 62 37 281 99301 27070 42 = true := by decide +kernel
theorem cert12_13item1233 : slice9 (testY12 64 53) 57 198 = true := by decide +kernel
theorem cert12_13item1249 : slice9 (testX12 67) 9 59 = true := by decide +kernel
theorem cert12_13item1265 : runPart12 70 41 359 175195 105095 44 = true := by decide +kernel
theorem cert12_13item1281 : slice9 (testY12 71 37) 1143 95 = true := by decide +kernel
theorem cert12_13item1297 : runPart12 73 41 521 102234 8759 40 = true := by decide +kernel
theorem cert12_13item1313 : runPart12 74 41 607 301848 12930 39 = true := by decide +kernel
theorem cert12_13item1329 : slice9 (testY12 76 41) 534 146 = true := by decide +kernel
theorem cert12_13item1345 : runPart12 78 41 1601 268025 11996 39 = true := by decide +kernel
theorem cert12_13item1361 : runPart12 79 41 2593 842571 2460 35 = true := by decide +kernel
theorem cert12_13item1377 : runPart12 79 41 2593 899152 19681 38 = true := by decide +kernel
theorem cert12_13item1393 : slice9 (testY12 79 41) 2256 2971 = true := by decide +kernel
theorem cert12_13item1409 : runPart12 80 41 6563 4070350 2956 33 = true := by decide +kernel
theorem cert12_13item1425 : runPart12 80 41 6563 4117646 2956 33 = true := by decide +kernel
theorem cert12_13item1441 : runPart12 80 41 6563 4164942 2956 33 = true := by decide +kernel
theorem cert12_13item1457 : runPart12 80 41 6563 4212238 2956 33 = true := by decide +kernel
theorem cert12_13item1473 : runPart12 80 41 6563 4259534 2956 33 = true := by decide +kernel
theorem cert12_13item1489 : runPart12 80 41 6563 4309786 5912 34 = true := by decide +kernel
theorem cert12_13item1505 : runPart12 80 41 6563 4404378 5912 34 = true := by decide +kernel
theorem cert12_13item1521 : runPart12 80 41 6563 4569914 11824 35 = true := by decide +kernel
theorem cert12_13item1537 : runPart12 80 41 6563 5267529 94592 38 = true := by decide +kernel
theorem cert12_13item1553 : runPart12 80 41 6569 1031003 2959 35 = true := by decide +kernel
theorem cert12_13item1569 : runPart12 80 41 6571 808478 2367 35 = true := by decide +kernel
theorem cert12_13item1585 : runPart12 80 41 6571 846357 2367 35 = true := by decide +kernel
theorem cert12_13item1601 : runPart12 80 41 6577 505756 2962 36 = true := by decide +kernel
theorem cert12_13item1617 : runPart12 80 41 6577 553148 2962 36 = true := by decide +kernel
theorem cert12_13item1633 : runPart12 80 41 6577 612388 5924 37 = true := by decide +kernel
theorem cert12_13item1649 : runPart12 80 41 6659 83601 7833 40 = true := by decide +kernel
theorem cert12_13item1665 : slice9 (testY12 80 41) 4061 120 = true := by decide +kernel
theorem cert12_13item1681 : slice9 (testY12 80 41) 9294 3750 = true := by decide +kernel
theorem cert12_13item1697 : runPart12 90 89 127 532749 3102 36 = true := by decide +kernel
theorem cert12_13item1713 : slice9 (testX12 94) 40 56 = true := by decide +kernel
theorem cert12_13item1729 : slice9 (testX12 100) 13 43 = true := by decide +kernel
theorem cert12_13item1745 : runPart12 102 53 3607 1085562 171351 41 = true := by decide +kernel
theorem cert12_13item1761 : runPart12 103 53 7283 2857212 16638 36 = true := by decide +kernel
theorem cert12_13item1777 : slice9 (testY12 103 53) 4410 170 = true := by decide +kernel
theorem cert12_13item1793 : slice9 (testX12 106) 0 44 = true := by decide +kernel
theorem cert12_13item1809 : slice9 (testX12 114) 0 23 = true := by decide +kernel
theorem cert12_13item1825 : slice9 (testY12 118 61) 8636 3750 = true := by decide +kernel
theorem cert12_13item1841 : slice9 (testY12 119 61) 9590 264 = true := by decide +kernel
theorem cert12_13item1857 : slice9 (testX12 120) 72 51 = true := by decide +kernel
theorem cert12_13item1873 : slice9 (testX12 128) 42 89 = true := by decide +kernel
theorem cert12_13item1889 : slice9 (testX12 135) 72 66 = true := by decide +kernel
theorem cert12_13item1905 : slice9 (testX12 140) 0 17 = true := by decide +kernel
theorem cert12_13item1921 : slice9 (testY12 142 73) 33124 1862 = true := by decide +kernel
#print axioms cert12_13item1
#print axioms cert12_13item17
#print axioms cert12_13item33
#print axioms cert12_13item49
#print axioms cert12_13item65
#print axioms cert12_13item81
#print axioms cert12_13item97
#print axioms cert12_13item113
#print axioms cert12_13item129
#print axioms cert12_13item145
#print axioms cert12_13item161
#print axioms cert12_13item177
#print axioms cert12_13item193
#print axioms cert12_13item209
#print axioms cert12_13item225
#print axioms cert12_13item241
#print axioms cert12_13item257
#print axioms cert12_13item273
#print axioms cert12_13item289
#print axioms cert12_13item305
#print axioms cert12_13item321
#print axioms cert12_13item337
#print axioms cert12_13item353
#print axioms cert12_13item369
#print axioms cert12_13item385
#print axioms cert12_13item401
#print axioms cert12_13item417
#print axioms cert12_13item433
#print axioms cert12_13item449
#print axioms cert12_13item465
#print axioms cert12_13item481
#print axioms cert12_13item497
#print axioms cert12_13item513
#print axioms cert12_13item529
#print axioms cert12_13item545
#print axioms cert12_13item561
#print axioms cert12_13item577
#print axioms cert12_13item593
#print axioms cert12_13item609
#print axioms cert12_13item625
#print axioms cert12_13item641
#print axioms cert12_13item657
#print axioms cert12_13item673
#print axioms cert12_13item689
#print axioms cert12_13item705
#print axioms cert12_13item721
#print axioms cert12_13item737
#print axioms cert12_13item753
#print axioms cert12_13item769
#print axioms cert12_13item785
#print axioms cert12_13item801
#print axioms cert12_13item817
#print axioms cert12_13item833
#print axioms cert12_13item849
#print axioms cert12_13item865
#print axioms cert12_13item881
#print axioms cert12_13item897
#print axioms cert12_13item913
#print axioms cert12_13item929
#print axioms cert12_13item945
#print axioms cert12_13item961
#print axioms cert12_13item977
#print axioms cert12_13item993
#print axioms cert12_13item1009
#print axioms cert12_13item1025
#print axioms cert12_13item1041
#print axioms cert12_13item1057
#print axioms cert12_13item1073
#print axioms cert12_13item1089
#print axioms cert12_13item1105
#print axioms cert12_13item1121
#print axioms cert12_13item1137
#print axioms cert12_13item1153
#print axioms cert12_13item1169
#print axioms cert12_13item1185
#print axioms cert12_13item1201
#print axioms cert12_13item1217
#print axioms cert12_13item1233
#print axioms cert12_13item1249
#print axioms cert12_13item1265
#print axioms cert12_13item1281
#print axioms cert12_13item1297
#print axioms cert12_13item1313
#print axioms cert12_13item1329
#print axioms cert12_13item1345
#print axioms cert12_13item1361
#print axioms cert12_13item1377
#print axioms cert12_13item1393
#print axioms cert12_13item1409
#print axioms cert12_13item1425
#print axioms cert12_13item1441
#print axioms cert12_13item1457
#print axioms cert12_13item1473
#print axioms cert12_13item1489
#print axioms cert12_13item1505
#print axioms cert12_13item1521
#print axioms cert12_13item1537
#print axioms cert12_13item1553
#print axioms cert12_13item1569
#print axioms cert12_13item1585
#print axioms cert12_13item1601
#print axioms cert12_13item1617
#print axioms cert12_13item1633
#print axioms cert12_13item1649
#print axioms cert12_13item1665
#print axioms cert12_13item1681
#print axioms cert12_13item1697
#print axioms cert12_13item1713
#print axioms cert12_13item1729
#print axioms cert12_13item1745
#print axioms cert12_13item1761
#print axioms cert12_13item1777
#print axioms cert12_13item1793
#print axioms cert12_13item1809
#print axioms cert12_13item1825
#print axioms cert12_13item1841
#print axioms cert12_13item1857
#print axioms cert12_13item1873
#print axioms cert12_13item1889
#print axioms cert12_13item1905
#print axioms cert12_13item1921
end OeisA245212
