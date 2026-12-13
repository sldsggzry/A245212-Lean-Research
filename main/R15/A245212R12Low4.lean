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
theorem cert12_13item4 : slice9 (testX12 17) 0 17 = true := by decide +kernel
theorem cert12_13item20 : slice9 (testY12 24 13) 216 206 = true := by decide +kernel
theorem cert12_13item36 : runPart12 26 13 2039 117606 3634 39 = true := by decide +kernel
theorem cert12_13item52 : runPart12 26 13 2039 175744 3634 39 = true := by decide +kernel
theorem cert12_13item68 : runPart12 26 13 2053 69139 3048 40 = true := by decide +kernel
theorem cert12_13item84 : runPart12 26 13 2069 23374 3686 41 = true := by decide +kernel
theorem cert12_13item100 : runPart12 26 13 2083 14682 2748 41 = true := by decide +kernel
theorem cert12_13item116 : runPart12 26 13 2087 34208 20513 44 = true := by decide +kernel
theorem cert12_13item132 : runPart12 26 13 2111 9799 3668 42 = true := by decide +kernel
theorem cert12_13item148 : runPart12 26 13 2131 10929 2977 42 = true := by decide +kernel
theorem cert12_13item164 : runPart12 26 13 2143 17871 10716 44 = true := by decide +kernel
theorem cert12_13item180 : runPart12 26 13 2203 4819 3608 43 = true := by decide +kernel
theorem cert12_13item196 : runPart12 26 13 2237 4094 3065 43 = true := by decide +kernel
theorem cert12_13item212 : runPart12 26 13 2267 6340 2715 43 = true := by decide +kernel
theorem cert12_13item228 : slice9 (testY12 26 13) 1166 3 = true := by decide +kernel
theorem cert12_13item244 : slice9 (testY12 26 13) 1218 2 = true := by decide +kernel
theorem cert12_13item260 : slice9 (testY12 26 13) 1295 1 = true := by decide +kernel
theorem cert12_13item276 : slice9 (testY12 26 13) 1398 3 = true := by decide +kernel
theorem cert12_13item292 : slice9 (testY12 26 13) 1601 9 = true := by decide +kernel
theorem cert12_13item308 : slice9 (testY12 26 13) 1836 18 = true := by decide +kernel
theorem cert12_13item324 : slice9 (testY12 26 13) 2393 90 = true := by decide +kernel
theorem cert12_13item340 : slice9 (testX12 32) 0 32 = true := by decide +kernel
theorem cert12_13item356 : slice9 (testX12 36) 9 28 = true := by decide +kernel
theorem cert12_13item372 : runPart12 41 29 97 32884 2240 40 = true := by decide +kernel
theorem cert12_13item388 : runPart12 42 37 67 14626 2308 41 = true := by decide +kernel
theorem cert12_13item404 : slice9 (testX12 45) 14 32 = true := by decide +kernel
theorem cert12_13item420 : runPart12 46 29 157 59976 4862 41 = true := by decide +kernel
theorem cert12_13item436 : runPart12 48 29 199 46124 2766 40 = true := by decide +kernel
theorem cert12_13item452 : slice9 (testY12 49 29) 125 136 = true := by decide +kernel
theorem cert12_13item468 : runPart12 50 41 89 132739 2618 38 = true := by decide +kernel
theorem cert12_13item484 : runPart12 50 41 89 174629 2618 38 = true := by decide +kernel
theorem cert12_13item500 : runPart12 50 41 89 216520 2618 38 = true := by decide +kernel
theorem cert12_13item516 : slice9 (testY12 50 41) 45 156 = true := by decide +kernel
theorem cert12_13item532 : runPart12 52 29 379 17841 4863 42 = true := by decide +kernel
theorem cert12_13item548 : runPart12 54 29 631 40250 24144 44 = true := by decide +kernel
theorem cert12_13item564 : slice9 (testX12 54) 15 40 = true := by decide +kernel
theorem cert12_13item580 : slice9 (testX12 56) 0 6 = true := by decide +kernel
theorem cert12_13item596 : slice9 (testY12 56 29) 1584 300 = true := by decide +kernel
theorem cert12_13item612 : runPart12 57 29 6619 1532046 4370 35 = true := by decide +kernel
theorem cert12_13item628 : runPart12 57 29 6619 1601970 4370 35 = true := by decide +kernel
theorem cert12_13item644 : runPart12 57 29 6619 1671894 4370 35 = true := by decide +kernel
theorem cert12_13item660 : runPart12 57 29 6619 1741818 4370 35 = true := by decide +kernel
theorem cert12_13item676 : runPart12 57 29 6619 1811742 4370 35 = true := by decide +kernel
theorem cert12_13item692 : runPart12 57 29 6619 1881666 4370 35 = true := by decide +kernel
theorem cert12_13item708 : runPart12 57 29 6619 1951590 4370 35 = true := by decide +kernel
theorem cert12_13item724 : runPart12 57 29 6619 2021514 4370 35 = true := by decide +kernel
theorem cert12_13item740 : runPart12 57 29 6619 2130770 8741 36 = true := by decide +kernel
theorem cert12_13item756 : runPart12 57 29 6619 2270618 8741 36 = true := by decide +kernel
theorem cert12_13item772 : runPart12 57 29 6619 2506612 17481 37 = true := by decide +kernel
theorem cert12_13item788 : runPart12 57 29 6619 2926156 34962 38 = true := by decide +kernel
theorem cert12_13item804 : runPart12 57 29 6637 358496 4102 37 = true := by decide +kernel
theorem cert12_13item820 : runPart12 57 29 6637 424131 4102 37 = true := by decide +kernel
theorem cert12_13item836 : runPart12 57 29 6637 489767 4102 37 = true := by decide +kernel
theorem cert12_13item852 : runPart12 57 29 6637 588220 8205 38 = true := by decide +kernel
theorem cert12_13item868 : runPart12 57 29 6653 213795 2446 37 = true := by decide +kernel
theorem cert12_13item884 : runPart12 57 29 6653 257831 4893 38 = true := by decide +kernel
theorem cert12_13item900 : runPart12 57 29 6659 207027 8503 39 = true := by decide +kernel
theorem cert12_13item916 : runPart12 57 29 6661 214664 4074 38 = true := by decide +kernel
theorem cert12_13item932 : runPart12 57 29 6673 152131 3258 38 = true := by decide +kernel
theorem cert12_13item948 : runPart12 57 29 6679 126472 2962 38 = true := by decide +kernel
theorem cert12_13item964 : runPart12 57 29 6689 112458 2574 38 = true := by decide +kernel
theorem cert12_13item980 : runPart12 57 29 6691 119621 2508 38 = true := by decide +kernel
theorem cert12_13item996 : runPart12 57 29 6701 166175 71191 43 = true := by decide +kernel
theorem cert12_13item1012 : runPart12 57 29 6709 103458 8163 40 = true := by decide +kernel
theorem cert12_13item1028 : runPart12 57 29 6733 76429 6547 40 = true := by decide +kernel
theorem cert12_13item1044 : runPart12 57 29 6761 62177 5326 40 = true := by decide +kernel
theorem cert12_13item1060 : runPart12 57 29 6779 69841 19038 42 = true := by decide +kernel
theorem cert12_13item1076 : runPart12 57 29 6793 117296 70359 44 = true := by decide +kernel
theorem cert12_13item1092 : runPart12 57 29 6829 54032 14729 42 = true := by decide +kernel
theorem cert12_13item1108 : slice9 (testY12 57 29) 3441 8 = true := by decide +kernel
theorem cert12_13item1124 : slice9 (testY12 57 29) 3551 9 = true := by decide +kernel
theorem cert12_13item1140 : runPart12 57 29 7577 17064 7311 43 = true := by decide +kernel
theorem cert12_13item1156 : slice9 (testY12 57 29) 4443 71 = true := by decide +kernel
theorem cert12_13item1172 : slice9 (testY12 57 29) 5775 201 = true := by decide +kernel
theorem cert12_13item1188 : slice9 (testX12 57) 14 44 = true := by decide +kernel
theorem cert12_13item1204 : slice9 (testX12 59) 10 50 = true := by decide +kernel
theorem cert12_13item1220 : slice9 (testY12 62 37) 141 492 = true := by decide +kernel
theorem cert12_13item1236 : slice9 (testY12 65 37) 203 96 = true := by decide +kernel
theorem cert12_13item1252 : slice9 (testX12 69) 0 12 = true := by decide +kernel
theorem cert12_13item1268 : slice9 (testX12 71) 0 8 = true := by decide +kernel
theorem cert12_13item1284 : slice9 (testY12 71 37) 1499 172 = true := by decide +kernel
theorem cert12_13item1300 : runPart12 73 41 521 163546 70070 43 = true := by decide +kernel
theorem cert12_13item1316 : runPart12 74 41 607 379430 103443 42 = true := by decide +kernel
theorem cert12_13item1332 : slice9 (testX12 77) 0 9 = true := by decide +kernel
theorem cert12_13item1348 : runPart12 78 41 1601 351994 95964 42 = true := by decide +kernel
theorem cert12_13item1364 : runPart12 79 41 2593 849951 2460 35 = true := by decide +kernel
theorem cert12_13item1380 : runPart12 79 41 2593 997556 157445 41 = true := by decide +kernel
theorem cert12_13item1396 : slice9 (testX12 80) 0 9 = true := by decide +kernel
theorem cert12_13item1412 : runPart12 80 41 6563 4079218 2956 33 = true := by decide +kernel
theorem cert12_13item1428 : runPart12 80 41 6563 4126514 2956 33 = true := by decide +kernel
theorem cert12_13item1444 : runPart12 80 41 6563 4173810 2956 33 = true := by decide +kernel
theorem cert12_13item1460 : runPart12 80 41 6563 4221106 2956 33 = true := by decide +kernel
theorem cert12_13item1476 : runPart12 80 41 6563 4268402 2956 33 = true := by decide +kernel
theorem cert12_13item1492 : runPart12 80 41 6563 4327522 5912 34 = true := by decide +kernel
theorem cert12_13item1508 : runPart12 80 41 6563 4422114 5912 34 = true := by decide +kernel
theorem cert12_13item1524 : runPart12 80 41 6563 4629034 23648 36 = true := by decide +kernel
theorem cert12_13item1540 : runPart12 80 41 6563 5740488 189184 39 = true := by decide +kernel
theorem cert12_13item1556 : runPart12 80 41 6569 1039879 2958 35 = true := by decide +kernel
theorem cert12_13item1572 : runPart12 80 41 6571 815579 2368 35 = true := by decide +kernel
theorem cert12_13item1588 : runPart12 80 41 6571 855826 4735 36 = true := by decide +kernel
theorem cert12_13item1604 : runPart12 80 41 6577 514642 2962 36 = true := by decide +kernel
theorem cert12_13item1620 : runPart12 80 41 6577 562034 2962 36 = true := by decide +kernel
theorem cert12_13item1636 : runPart12 80 41 6577 636084 11848 38 = true := by decide +kernel
theorem cert12_13item1652 : runPart12 80 41 6659 114936 31336 42 = true := by decide +kernel
theorem cert12_13item1668 : slice9 (testY12 80 41) 4443 135 = true := by decide +kernel
theorem cert12_13item1684 : slice9 (testX12 81) 0 83 = true := by decide +kernel
theorem cert12_13item1700 : runPart12 90 89 127 554463 24817 39 = true := by decide +kernel
theorem cert12_13item1716 : slice9 (testX12 96) 0 26 = true := by decide +kernel
theorem cert12_13item1732 : slice9 (testY12 101 53) 1189 34 = true := by decide +kernel
theorem cert12_13item1748 : runPart12 102 53 3607 2285020 1370809 44 = true := by decide +kernel
theorem cert12_13item1764 : runPart12 103 53 7283 2973678 133103 39 = true := by decide +kernel
theorem cert12_13item1780 : slice9 (testY12 103 53) 4883 246 = true := by decide +kernel
theorem cert12_13item1796 : slice9 (testX12 107) 42 68 = true := by decide +kernel
theorem cert12_13item1812 : slice9 (testY12 115 61) 1026 3526 = true := by decide +kernel
theorem cert12_13item1828 : slice9 (testX12 118) 57 64 = true := by decide +kernel
theorem cert12_13item1844 : slice9 (testY12 119 61) 10658 705 = true := by decide +kernel
theorem cert12_13item1860 : slice9 (testX12 122) 0 63 = true := by decide +kernel
theorem cert12_13item1876 : slice9 (testX12 130) 0 36 = true := by decide +kernel
theorem cert12_13item1892 : slice9 (testX12 136) 57 82 = true := by decide +kernel
theorem cert12_13item1908 : slice9 (testY12 140 73) 9491 1123 = true := by decide +kernel
#print axioms cert12_13item4
#print axioms cert12_13item20
#print axioms cert12_13item36
#print axioms cert12_13item52
#print axioms cert12_13item68
#print axioms cert12_13item84
#print axioms cert12_13item100
#print axioms cert12_13item116
#print axioms cert12_13item132
#print axioms cert12_13item148
#print axioms cert12_13item164
#print axioms cert12_13item180
#print axioms cert12_13item196
#print axioms cert12_13item212
#print axioms cert12_13item228
#print axioms cert12_13item244
#print axioms cert12_13item260
#print axioms cert12_13item276
#print axioms cert12_13item292
#print axioms cert12_13item308
#print axioms cert12_13item324
#print axioms cert12_13item340
#print axioms cert12_13item356
#print axioms cert12_13item372
#print axioms cert12_13item388
#print axioms cert12_13item404
#print axioms cert12_13item420
#print axioms cert12_13item436
#print axioms cert12_13item452
#print axioms cert12_13item468
#print axioms cert12_13item484
#print axioms cert12_13item500
#print axioms cert12_13item516
#print axioms cert12_13item532
#print axioms cert12_13item548
#print axioms cert12_13item564
#print axioms cert12_13item580
#print axioms cert12_13item596
#print axioms cert12_13item612
#print axioms cert12_13item628
#print axioms cert12_13item644
#print axioms cert12_13item660
#print axioms cert12_13item676
#print axioms cert12_13item692
#print axioms cert12_13item708
#print axioms cert12_13item724
#print axioms cert12_13item740
#print axioms cert12_13item756
#print axioms cert12_13item772
#print axioms cert12_13item788
#print axioms cert12_13item804
#print axioms cert12_13item820
#print axioms cert12_13item836
#print axioms cert12_13item852
#print axioms cert12_13item868
#print axioms cert12_13item884
#print axioms cert12_13item900
#print axioms cert12_13item916
#print axioms cert12_13item932
#print axioms cert12_13item948
#print axioms cert12_13item964
#print axioms cert12_13item980
#print axioms cert12_13item996
#print axioms cert12_13item1012
#print axioms cert12_13item1028
#print axioms cert12_13item1044
#print axioms cert12_13item1060
#print axioms cert12_13item1076
#print axioms cert12_13item1092
#print axioms cert12_13item1108
#print axioms cert12_13item1124
#print axioms cert12_13item1140
#print axioms cert12_13item1156
#print axioms cert12_13item1172
#print axioms cert12_13item1188
#print axioms cert12_13item1204
#print axioms cert12_13item1220
#print axioms cert12_13item1236
#print axioms cert12_13item1252
#print axioms cert12_13item1268
#print axioms cert12_13item1284
#print axioms cert12_13item1300
#print axioms cert12_13item1316
#print axioms cert12_13item1332
#print axioms cert12_13item1348
#print axioms cert12_13item1364
#print axioms cert12_13item1380
#print axioms cert12_13item1396
#print axioms cert12_13item1412
#print axioms cert12_13item1428
#print axioms cert12_13item1444
#print axioms cert12_13item1460
#print axioms cert12_13item1476
#print axioms cert12_13item1492
#print axioms cert12_13item1508
#print axioms cert12_13item1524
#print axioms cert12_13item1540
#print axioms cert12_13item1556
#print axioms cert12_13item1572
#print axioms cert12_13item1588
#print axioms cert12_13item1604
#print axioms cert12_13item1620
#print axioms cert12_13item1636
#print axioms cert12_13item1652
#print axioms cert12_13item1668
#print axioms cert12_13item1684
#print axioms cert12_13item1700
#print axioms cert12_13item1716
#print axioms cert12_13item1732
#print axioms cert12_13item1748
#print axioms cert12_13item1764
#print axioms cert12_13item1780
#print axioms cert12_13item1796
#print axioms cert12_13item1812
#print axioms cert12_13item1828
#print axioms cert12_13item1844
#print axioms cert12_13item1860
#print axioms cert12_13item1876
#print axioms cert12_13item1892
#print axioms cert12_13item1908
end OeisA245212
