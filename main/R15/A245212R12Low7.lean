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
theorem cert12_13item7 : slice9 (testX12 20) 0 20 = true := by decide +kernel
theorem cert12_13item23 : slice9 (testX12 26) 0 2 = true := by decide +kernel
theorem cert12_13item39 : runPart12 26 13 2039 128507 3634 39 = true := by decide +kernel
theorem cert12_13item55 : slice9 (testY12 26 13) 1020 6 = true := by decide +kernel
theorem cert12_13item71 : runPart12 26 13 2053 81332 48769 44 = true := by decide +kernel
theorem cert12_13item87 : runPart12 26 13 2069 34432 3686 41 = true := by decide +kernel
theorem cert12_13item103 : runPart12 26 13 2083 22928 2749 41 = true := by decide +kernel
theorem cert12_13item119 : runPart12 26 13 2089 18214 2481 41 = true := by decide +kernel
theorem cert12_13item135 : runPart12 26 13 2111 20805 3669 42 = true := by decide +kernel
theorem cert12_13item151 : slice9 (testY12 26 13) 1066 2 = true := by decide +kernel
theorem cert12_13item167 : runPart12 26 13 2153 9083 2474 42 = true := by decide +kernel
theorem cert12_13item183 : slice9 (testY12 26 13) 1102 1 = true := by decide +kernel
theorem cert12_13item199 : runPart12 26 13 2239 4058 3039 43 = true := by decide +kernel
theorem cert12_13item215 : runPart12 26 13 2269 6292 2695 43 = true := by decide +kernel
theorem cert12_13item231 : slice9 (testY12 26 13) 1173 2 = true := by decide +kernel
theorem cert12_13item247 : slice9 (testY12 26 13) 1229 4 = true := by decide +kernel
theorem cert12_13item263 : slice9 (testY12 26 13) 1310 13 = true := by decide +kernel
theorem cert12_13item279 : slice9 (testY12 26 13) 1428 15 = true := by decide +kernel
theorem cert12_13item295 : slice9 (testY12 26 13) 1635 21 = true := by decide +kernel
theorem cert12_13item311 : slice9 (testY12 26 13) 1898 25 = true := by decide +kernel
theorem cert12_13item327 : slice9 (testY12 26 13) 3111 1453 = true := by decide +kernel
theorem cert12_13item343 : runPart12 34 37 43 15452 2893 41 = true := by decide +kernel
theorem cert12_13item359 : slice9 (testX12 37) 17 21 = true := by decide +kernel
theorem cert12_13item375 : runPart12 41 29 97 39605 2241 40 = true := by decide +kernel
theorem cert12_13item391 : runPart12 42 37 67 21549 2307 41 = true := by decide +kernel
theorem cert12_13item407 : runPart12 46 29 157 28378 2431 40 = true := by decide +kernel
theorem cert12_13item423 : slice9 (testX12 46) 7 40 = true := by decide +kernel
theorem cert12_13item439 : runPart12 48 29 199 54422 2766 40 = true := by decide +kernel
theorem cert12_13item455 : slice9 (testX12 49) 12 38 = true := by decide +kernel
theorem cert12_13item471 : runPart12 50 41 89 140593 2618 38 = true := by decide +kernel
theorem cert12_13item487 : runPart12 50 41 89 182483 2619 38 = true := by decide +kernel
theorem cert12_13item503 : runPart12 50 41 89 224374 2618 38 = true := by decide +kernel
theorem cert12_13item519 : slice9 (testY12 51 29) 155 1 = true := by decide +kernel
theorem cert12_13item535 : slice9 (testY12 52 29) 190 55 = true := by decide +kernel
theorem cert12_13item551 : runPart12 54 29 641 9019 3864 43 = true := by decide +kernel
theorem cert12_13item567 : runPart12 55 29 919 20940 7847 42 = true := by decide +kernel
theorem cert12_13item583 : runPart12 56 29 1637 42767 3664 40 = true := by decide +kernel
theorem cert12_13item599 : slice9 (testX12 56) 7 10 = true := by decide +kernel
theorem cert12_13item615 : runPart12 57 29 6619 1545157 4370 35 = true := by decide +kernel
theorem cert12_13item631 : runPart12 57 29 6619 1615081 4370 35 = true := by decide +kernel
theorem cert12_13item647 : runPart12 57 29 6619 1685005 4370 35 = true := by decide +kernel
theorem cert12_13item663 : runPart12 57 29 6619 1754929 4370 35 = true := by decide +kernel
theorem cert12_13item679 : runPart12 57 29 6619 1824853 4370 35 = true := by decide +kernel
theorem cert12_13item695 : runPart12 57 29 6619 1894777 4370 35 = true := by decide +kernel
theorem cert12_13item711 : runPart12 57 29 6619 1964701 4370 35 = true := by decide +kernel
theorem cert12_13item727 : runPart12 57 29 6619 2034625 4370 35 = true := by decide +kernel
theorem cert12_13item743 : runPart12 57 29 6619 2156992 8740 36 = true := by decide +kernel
theorem cert12_13item759 : runPart12 57 29 6619 2296840 8740 36 = true := by decide +kernel
theorem cert12_13item775 : runPart12 57 29 6619 2559055 17481 37 = true := by decide +kernel
theorem cert12_13item791 : runPart12 57 29 6619 3031042 34962 38 = true := by decide +kernel
theorem cert12_13item807 : runPart12 57 29 6637 370802 4102 37 = true := by decide +kernel
theorem cert12_13item823 : runPart12 57 29 6637 436438 4102 37 = true := by decide +kernel
theorem cert12_13item839 : runPart12 57 29 6637 502073 4102 37 = true := by decide +kernel
theorem cert12_13item855 : runPart12 57 29 6637 629242 16409 39 = true := by decide +kernel
theorem cert12_13item871 : runPart12 57 29 6653 221134 2447 37 = true := by decide +kernel
theorem cert12_13item887 : runPart12 57 29 6653 277403 9786 39 = true := by decide +kernel
theorem cert12_13item903 : runPart12 57 29 6659 249542 68024 42 = true := by decide +kernel
theorem cert12_13item919 : runPart12 57 29 6661 230959 8148 39 = true := by decide +kernel
theorem cert12_13item935 : runPart12 57 29 6673 161905 3258 38 = true := by decide +kernel
theorem cert12_13item951 : runPart12 57 29 6679 135358 2962 38 = true := by decide +kernel
theorem cert12_13item967 : runPart12 57 29 6689 120179 2573 38 = true := by decide +kernel
theorem cert12_13item983 : runPart12 57 29 6691 137177 10032 40 = true := by decide +kernel
theorem cert12_13item999 : runPart12 57 29 6703 97241 4351 39 = true := by decide +kernel
theorem cert12_13item1015 : runPart12 57 29 6709 152437 65305 43 = true := by decide +kernel
theorem cert12_13item1031 : runPart12 57 29 6733 122258 52376 43 = true := by decide +kernel
theorem cert12_13item1047 : runPart12 57 29 6761 99461 42610 43 = true := by decide +kernel
theorem cert12_13item1063 : runPart12 57 29 6781 50211 2352 39 = true := by decide +kernel
theorem cert12_13item1079 : runPart12 57 29 6803 48697 4172 40 = true := by decide +kernel
theorem cert12_13item1095 : slice9 (testY12 57 29) 3415 1 = true := by decide +kernel
theorem cert12_13item1111 : slice9 (testY12 57 29) 3458 15 = true := by decide +kernel
theorem cert12_13item1127 : slice9 (testY12 57 29) 3579 14 = true := by decide +kernel
theorem cert12_13item1143 : slice9 (testY12 57 29) 3821 24 = true := by decide +kernel
theorem cert12_13item1159 : slice9 (testY12 57 29) 4659 59 = true := by decide +kernel
theorem cert12_13item1175 : slice9 (testY12 57 29) 6503 265 = true := by decide +kernel
theorem cert12_13item1191 : slice9 (testY12 58 37) 274 159 = true := by decide +kernel
theorem cert12_13item1207 : slice9 (testX12 60) 21 40 = true := by decide +kernel
theorem cert12_13item1223 : slice9 (testY12 63 37) 157 121 = true := by decide +kernel
theorem cert12_13item1239 : slice9 (testY12 65 41) 114 397 = true := by decide +kernel
theorem cert12_13item1255 : slice9 (testY12 70 37) 597 66 = true := by decide +kernel
theorem cert12_13item1271 : runPart12 71 37 1861 105179 4707 39 = true := by decide +kernel
theorem cert12_13item1287 : slice9 (testY12 71 41) 200 123 = true := by decide +kernel
theorem cert12_13item1303 : slice9 (testY12 73 41) 359 813 = true := by decide +kernel
theorem cert12_13item1319 : slice9 (testY12 74 41) 304 122 = true := by decide +kernel
theorem cert12_13item1335 : slice9 (testY12 77 41) 680 124 = true := by decide +kernel
theorem cert12_13item1351 : slice9 (testY12 78 41) 801 8 = true := by decide +kernel
theorem cert12_13item1367 : runPart12 79 41 2593 857331 2460 35 = true := by decide +kernel
theorem cert12_13item1383 : runPart12 79 41 2593 2099671 1259561 44 = true := by decide +kernel
theorem cert12_13item1399 : runPart12 80 41 6563 4040790 2956 33 = true := by decide +kernel
theorem cert12_13item1415 : runPart12 80 41 6563 4088086 2956 33 = true := by decide +kernel
theorem cert12_13item1431 : runPart12 80 41 6563 4135382 2956 33 = true := by decide +kernel
theorem cert12_13item1447 : runPart12 80 41 6563 4182678 2956 33 = true := by decide +kernel
theorem cert12_13item1463 : runPart12 80 41 6563 4229974 2956 33 = true := by decide +kernel
theorem cert12_13item1479 : runPart12 80 41 6563 4277270 2956 33 = true := by decide +kernel
theorem cert12_13item1495 : runPart12 80 41 6563 4345258 5912 34 = true := by decide +kernel
theorem cert12_13item1511 : runPart12 80 41 6563 4451674 11824 35 = true := by decide +kernel
theorem cert12_13item1527 : runPart12 80 41 6563 4699978 23648 36 = true := by decide +kernel
theorem cert12_13item1543 : runPart12 80 41 6563 7064775 3026940 43 = true := by decide +kernel
theorem cert12_13item1559 : runPart12 80 41 6569 1051713 5917 36 = true := by decide +kernel
theorem cert12_13item1575 : runPart12 80 41 6571 822682 2367 35 = true := by decide +kernel
theorem cert12_13item1591 : runPart12 80 41 6571 874766 9470 37 = true := by decide +kernel
theorem cert12_13item1607 : runPart12 80 41 6577 523528 2962 36 = true := by decide +kernel
theorem cert12_13item1623 : runPart12 80 41 6577 570920 2962 36 = true := by decide +kernel
theorem cert12_13item1639 : runPart12 80 41 6577 671628 23696 39 = true := by decide +kernel
theorem cert12_13item1655 : slice9 (testY12 80 41) 3330 14 = true := by decide +kernel
theorem cert12_13item1671 : slice9 (testY12 80 41) 4869 114 = true := by decide +kernel
theorem cert12_13item1687 : slice9 (testX12 84) 0 26 = true := by decide +kernel
theorem cert12_13item1703 : runPart12 90 89 127 728181 198535 42 = true := by decide +kernel
theorem cert12_13item1719 : slice9 (testX12 97) 23 76 = true := by decide +kernel
theorem cert12_13item1735 : slice9 (testX12 101) 13 55 = true := by decide +kernel
theorem cert12_13item1751 : slice9 (testY12 102 53) 1953 151 = true := by decide +kernel
theorem cert12_13item1767 : runPart12 103 53 7283 3905400 1064825 42 = true := by decide +kernel
theorem cert12_13item1783 : slice9 (testY12 103 53) 5741 487 = true := by decide +kernel
theorem cert12_13item1799 : slice9 (testX12 109) 0 36 = true := by decide +kernel
theorem cert12_13item1815 : slice9 (testX12 115) 56 62 = true := by decide +kernel
theorem cert12_13item1831 : slice9 (testY12 119 61) 8721 20 = true := by decide +kernel
theorem cert12_13item1847 : slice9 (testY12 119 61) 14719 3700 = true := by decide +kernel
theorem cert12_13item1863 : slice9 (testX12 123) 77 49 = true := by decide +kernel
theorem cert12_13item1879 : slice9 (testX12 131) 26 61 = true := by decide +kernel
theorem cert12_13item1895 : slice9 (testY12 137 73) 4882 213 = true := by decide +kernel
theorem cert12_13item1911 : slice9 (testX12 141) 0 44 = true := by decide +kernel
#print axioms cert12_13item7
#print axioms cert12_13item23
#print axioms cert12_13item39
#print axioms cert12_13item55
#print axioms cert12_13item71
#print axioms cert12_13item87
#print axioms cert12_13item103
#print axioms cert12_13item119
#print axioms cert12_13item135
#print axioms cert12_13item151
#print axioms cert12_13item167
#print axioms cert12_13item183
#print axioms cert12_13item199
#print axioms cert12_13item215
#print axioms cert12_13item231
#print axioms cert12_13item247
#print axioms cert12_13item263
#print axioms cert12_13item279
#print axioms cert12_13item295
#print axioms cert12_13item311
#print axioms cert12_13item327
#print axioms cert12_13item343
#print axioms cert12_13item359
#print axioms cert12_13item375
#print axioms cert12_13item391
#print axioms cert12_13item407
#print axioms cert12_13item423
#print axioms cert12_13item439
#print axioms cert12_13item455
#print axioms cert12_13item471
#print axioms cert12_13item487
#print axioms cert12_13item503
#print axioms cert12_13item519
#print axioms cert12_13item535
#print axioms cert12_13item551
#print axioms cert12_13item567
#print axioms cert12_13item583
#print axioms cert12_13item599
#print axioms cert12_13item615
#print axioms cert12_13item631
#print axioms cert12_13item647
#print axioms cert12_13item663
#print axioms cert12_13item679
#print axioms cert12_13item695
#print axioms cert12_13item711
#print axioms cert12_13item727
#print axioms cert12_13item743
#print axioms cert12_13item759
#print axioms cert12_13item775
#print axioms cert12_13item791
#print axioms cert12_13item807
#print axioms cert12_13item823
#print axioms cert12_13item839
#print axioms cert12_13item855
#print axioms cert12_13item871
#print axioms cert12_13item887
#print axioms cert12_13item903
#print axioms cert12_13item919
#print axioms cert12_13item935
#print axioms cert12_13item951
#print axioms cert12_13item967
#print axioms cert12_13item983
#print axioms cert12_13item999
#print axioms cert12_13item1015
#print axioms cert12_13item1031
#print axioms cert12_13item1047
#print axioms cert12_13item1063
#print axioms cert12_13item1079
#print axioms cert12_13item1095
#print axioms cert12_13item1111
#print axioms cert12_13item1127
#print axioms cert12_13item1143
#print axioms cert12_13item1159
#print axioms cert12_13item1175
#print axioms cert12_13item1191
#print axioms cert12_13item1207
#print axioms cert12_13item1223
#print axioms cert12_13item1239
#print axioms cert12_13item1255
#print axioms cert12_13item1271
#print axioms cert12_13item1287
#print axioms cert12_13item1303
#print axioms cert12_13item1319
#print axioms cert12_13item1335
#print axioms cert12_13item1351
#print axioms cert12_13item1367
#print axioms cert12_13item1383
#print axioms cert12_13item1399
#print axioms cert12_13item1415
#print axioms cert12_13item1431
#print axioms cert12_13item1447
#print axioms cert12_13item1463
#print axioms cert12_13item1479
#print axioms cert12_13item1495
#print axioms cert12_13item1511
#print axioms cert12_13item1527
#print axioms cert12_13item1543
#print axioms cert12_13item1559
#print axioms cert12_13item1575
#print axioms cert12_13item1591
#print axioms cert12_13item1607
#print axioms cert12_13item1623
#print axioms cert12_13item1639
#print axioms cert12_13item1655
#print axioms cert12_13item1671
#print axioms cert12_13item1687
#print axioms cert12_13item1703
#print axioms cert12_13item1719
#print axioms cert12_13item1735
#print axioms cert12_13item1751
#print axioms cert12_13item1767
#print axioms cert12_13item1783
#print axioms cert12_13item1799
#print axioms cert12_13item1815
#print axioms cert12_13item1831
#print axioms cert12_13item1847
#print axioms cert12_13item1863
#print axioms cert12_13item1879
#print axioms cert12_13item1895
#print axioms cert12_13item1911
end OeisA245212
