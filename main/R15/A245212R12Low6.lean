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
theorem cert12_13item6 : slice9 (testX12 19) 0 19 = true := by decide +kernel
theorem cert12_13item22 : slice9 (testX12 25) 0 25 = true := by decide +kernel
theorem cert12_13item38 : runPart12 26 13 2039 124873 3634 39 = true := by decide +kernel
theorem cert12_13item54 : runPart12 26 13 2039 193913 116277 44 = true := by decide +kernel
theorem cert12_13item70 : runPart12 26 13 2053 75235 6097 41 = true := by decide +kernel
theorem cert12_13item86 : runPart12 26 13 2069 30746 3686 41 = true := by decide +kernel
theorem cert12_13item102 : runPart12 26 13 2083 20179 2749 41 = true := by decide +kernel
theorem cert12_13item118 : runPart12 26 13 2089 15733 2481 41 = true := by decide +kernel
theorem cert12_13item134 : runPart12 26 13 2111 17136 3669 42 = true := by decide +kernel
theorem cert12_13item150 : runPart12 26 13 2131 19861 11910 44 = true := by decide +kernel
theorem cert12_13item166 : runPart12 26 13 2153 6609 2474 42 = true := by decide +kernel
theorem cert12_13item182 : runPart12 26 13 2203 12036 7218 44 = true := by decide +kernel
theorem cert12_13item198 : runPart12 26 13 2237 10224 6131 44 = true := by decide +kernel
theorem cert12_13item214 : runPart12 26 13 2269 3598 2694 43 = true := by decide +kernel
theorem cert12_13item230 : slice9 (testY12 26 13) 1170 3 = true := by decide +kernel
theorem cert12_13item246 : slice9 (testY12 26 13) 1223 6 = true := by decide +kernel
theorem cert12_13item262 : slice9 (testY12 26 13) 1304 6 = true := by decide +kernel
theorem cert12_13item278 : slice9 (testY12 26 13) 1418 10 = true := by decide +kernel
theorem cert12_13item294 : slice9 (testY12 26 13) 1626 9 = true := by decide +kernel
theorem cert12_13item310 : slice9 (testY12 26 13) 1880 18 = true := by decide +kernel
theorem cert12_13item326 : slice9 (testY12 26 13) 2604 507 = true := by decide +kernel
theorem cert12_13item342 : slice9 (testX12 34) 0 8 = true := by decide +kernel
theorem cert12_13item358 : slice9 (testX12 37) 8 9 = true := by decide +kernel
theorem cert12_13item374 : runPart12 41 29 97 37365 2240 40 = true := by decide +kernel
theorem cert12_13item390 : runPart12 42 37 67 19241 2308 41 = true := by decide +kernel
theorem cert12_13item406 : runPart12 46 29 157 25948 2430 40 = true := by decide +kernel
theorem cert12_13item422 : slice9 (testY12 46 29) 79 275 = true := by decide +kernel
theorem cert12_13item438 : runPart12 48 29 199 51656 2766 40 = true := by decide +kernel
theorem cert12_13item454 : slice9 (testX12 49) 7 5 = true := by decide +kernel
theorem cert12_13item470 : runPart12 50 41 89 137975 2618 38 = true := by decide +kernel
theorem cert12_13item486 : runPart12 50 41 89 179865 2618 38 = true := by decide +kernel
theorem cert12_13item502 : runPart12 50 41 89 221756 2618 38 = true := by decide +kernel
theorem cert12_13item518 : slice9 (testX12 51) 0 6 = true := by decide +kernel
theorem cert12_13item534 : runPart12 52 29 379 32430 19453 44 = true := by decide +kernel
theorem cert12_13item550 : runPart12 54 29 641 5155 3864 43 = true := by decide +kernel
theorem cert12_13item566 : slice9 (testY12 55 29) 456 3 = true := by decide +kernel
theorem cert12_13item582 : runPart12 56 29 1637 39104 3663 40 = true := by decide +kernel
theorem cert12_13item598 : slice9 (testY12 56 29) 2395 1260 = true := by decide +kernel
theorem cert12_13item614 : runPart12 57 29 6619 1540786 4371 35 = true := by decide +kernel
theorem cert12_13item630 : runPart12 57 29 6619 1610710 4371 35 = true := by decide +kernel
theorem cert12_13item646 : runPart12 57 29 6619 1680634 4371 35 = true := by decide +kernel
theorem cert12_13item662 : runPart12 57 29 6619 1750558 4371 35 = true := by decide +kernel
theorem cert12_13item678 : runPart12 57 29 6619 1820482 4371 35 = true := by decide +kernel
theorem cert12_13item694 : runPart12 57 29 6619 1890406 4371 35 = true := by decide +kernel
theorem cert12_13item710 : runPart12 57 29 6619 1960330 4371 35 = true := by decide +kernel
theorem cert12_13item726 : runPart12 57 29 6619 2030254 4371 35 = true := by decide +kernel
theorem cert12_13item742 : runPart12 57 29 6619 2148251 8741 36 = true := by decide +kernel
theorem cert12_13item758 : runPart12 57 29 6619 2288099 8741 36 = true := by decide +kernel
theorem cert12_13item774 : runPart12 57 29 6619 2541574 17481 37 = true := by decide +kernel
theorem cert12_13item790 : runPart12 57 29 6619 2996080 34962 38 = true := by decide +kernel
theorem cert12_13item806 : runPart12 57 29 6637 366700 4102 37 = true := by decide +kernel
theorem cert12_13item822 : runPart12 57 29 6637 432336 4102 37 = true := by decide +kernel
theorem cert12_13item838 : runPart12 57 29 6637 497971 4102 37 = true := by decide +kernel
theorem cert12_13item854 : runPart12 57 29 6637 612834 16408 39 = true := by decide +kernel
theorem cert12_13item870 : runPart12 57 29 6653 218688 2446 37 = true := by decide +kernel
theorem cert12_13item886 : runPart12 57 29 6653 267617 9786 39 = true := by decide +kernel
theorem cert12_13item902 : runPart12 57 29 6659 232536 17006 40 = true := by decide +kernel
theorem cert12_13item918 : runPart12 57 29 6661 222812 8147 39 = true := by decide +kernel
theorem cert12_13item934 : runPart12 57 29 6673 158647 3258 38 = true := by decide +kernel
theorem cert12_13item950 : runPart12 57 29 6679 132396 2962 38 = true := by decide +kernel
theorem cert12_13item966 : runPart12 57 29 6689 117605 2574 38 = true := by decide +kernel
theorem cert12_13item982 : runPart12 57 29 6691 127145 10032 40 = true := by decide +kernel
theorem cert12_13item998 : runPart12 57 29 6703 92890 4351 39 = true := by decide +kernel
theorem cert12_13item1014 : runPart12 57 29 6709 119784 32653 42 = true := by decide +kernel
theorem cert12_13item1030 : runPart12 57 29 6733 96070 26188 42 = true := by decide +kernel
theorem cert12_13item1046 : runPart12 57 29 6761 78156 21305 42 = true := by decide +kernel
theorem cert12_13item1062 : runPart12 57 29 6779 126956 76154 44 = true := by decide +kernel
theorem cert12_13item1078 : runPart12 57 29 6803 44526 4171 40 = true := by decide +kernel
theorem cert12_13item1094 : runPart12 57 29 6829 98219 58916 44 = true := by decide +kernel
theorem cert12_13item1110 : slice9 (testY12 57 29) 3453 5 = true := by decide +kernel
theorem cert12_13item1126 : slice9 (testY12 57 29) 3564 15 = true := by decide +kernel
theorem cert12_13item1142 : slice9 (testY12 57 29) 3789 32 = true := by decide +kernel
theorem cert12_13item1158 : slice9 (testY12 57 29) 4586 73 = true := by decide +kernel
theorem cert12_13item1174 : slice9 (testY12 57 29) 6225 278 = true := by decide +kernel
theorem cert12_13item1190 : slice9 (testY12 58 37) 96 178 = true := by decide +kernel
theorem cert12_13item1206 : slice9 (testX12 60) 12 9 = true := by decide +kernel
theorem cert12_13item1222 : slice9 (testX12 63) 0 8 = true := by decide +kernel
theorem cert12_13item1238 : slice9 (testY12 65 41) 113 1 = true := by decide +kernel
theorem cert12_13item1254 : slice9 (testX12 70) 0 8 = true := by decide +kernel
theorem cert12_13item1270 : runPart12 71 37 1861 100472 4707 39 = true := by decide +kernel
theorem cert12_13item1286 : slice9 (testY12 71 37) 3711 462 = true := by decide +kernel
theorem cert12_13item1302 : slice9 (testY12 73 41) 261 98 = true := by decide +kernel
theorem cert12_13item1318 : runPart12 74 41 607 689758 413771 44 = true := by decide +kernel
theorem cert12_13item1334 : slice9 (testY12 77 41) 590 90 = true := by decide +kernel
theorem cert12_13item1350 : runPart12 78 41 1601 639887 383857 44 = true := by decide +kernel
theorem cert12_13item1366 : runPart12 79 41 2593 854871 2460 35 = true := by decide +kernel
theorem cert12_13item1382 : runPart12 79 41 2593 1469891 629780 43 = true := by decide +kernel
theorem cert12_13item1398 : runPart12 80 41 6563 4037835 2955 33 = true := by decide +kernel
theorem cert12_13item1414 : runPart12 80 41 6563 4085130 2956 33 = true := by decide +kernel
theorem cert12_13item1430 : runPart12 80 41 6563 4132426 2956 33 = true := by decide +kernel
theorem cert12_13item1446 : runPart12 80 41 6563 4179722 2956 33 = true := by decide +kernel
theorem cert12_13item1462 : runPart12 80 41 6563 4227018 2956 33 = true := by decide +kernel
theorem cert12_13item1478 : runPart12 80 41 6563 4274314 2956 33 = true := by decide +kernel
theorem cert12_13item1494 : runPart12 80 41 6563 4339346 5912 34 = true := by decide +kernel
theorem cert12_13item1510 : runPart12 80 41 6563 4439850 11824 35 = true := by decide +kernel
theorem cert12_13item1526 : runPart12 80 41 6563 4676330 23648 36 = true := by decide +kernel
theorem cert12_13item1542 : runPart12 80 41 6563 6308040 756735 41 = true := by decide +kernel
theorem cert12_13item1558 : runPart12 80 41 6569 1045796 5917 36 = true := by decide +kernel
theorem cert12_13item1574 : runPart12 80 41 6571 820314 2368 35 = true := by decide +kernel
theorem cert12_13item1590 : runPart12 80 41 6571 865296 9470 37 = true := by decide +kernel
theorem cert12_13item1606 : runPart12 80 41 6577 520566 2962 36 = true := by decide +kernel
theorem cert12_13item1622 : runPart12 80 41 6577 567958 2962 36 = true := by decide +kernel
theorem cert12_13item1638 : runPart12 80 41 6577 659780 11848 38 = true := by decide +kernel
theorem cert12_13item1654 : runPart12 80 41 6659 208943 125342 44 = true := by decide +kernel
theorem cert12_13item1670 : slice9 (testY12 80 41) 4719 150 = true := by decide +kernel
theorem cert12_13item1686 : slice9 (testX12 83) 0 85 = true := by decide +kernel
theorem cert12_13item1702 : runPart12 90 89 127 628914 99267 41 = true := by decide +kernel
theorem cert12_13item1718 : slice9 (testX12 97) 0 23 = true := by decide +kernel
theorem cert12_13item1734 : slice9 (testY12 101 53) 2652 2702 = true := by decide +kernel
theorem cert12_13item1750 : slice9 (testY12 102 53) 1854 99 = true := by decide +kernel
theorem cert12_13item1766 : runPart12 103 53 7283 3372987 532413 41 = true := by decide +kernel
theorem cert12_13item1782 : slice9 (testY12 103 53) 5385 356 = true := by decide +kernel
theorem cert12_13item1798 : slice9 (testX12 108) 33 78 = true := by decide +kernel
theorem cert12_13item1814 : slice9 (testX12 115) 15 41 = true := by decide +kernel
theorem cert12_13item1830 : slice9 (testY12 119 61) 8712 9 = true := by decide +kernel
theorem cert12_13item1846 : slice9 (testY12 119 61) 12748 1971 = true := by decide +kernel
theorem cert12_13item1862 : slice9 (testX12 123) 0 77 = true := by decide +kernel
theorem cert12_13item1878 : slice9 (testX12 131) 0 26 = true := by decide +kernel
theorem cert12_13item1894 : slice9 (testY12 137 73) 1132 3750 = true := by decide +kernel
theorem cert12_13item1910 : slice9 (testX12 140) 69 75 = true := by decide +kernel
#print axioms cert12_13item6
#print axioms cert12_13item22
#print axioms cert12_13item38
#print axioms cert12_13item54
#print axioms cert12_13item70
#print axioms cert12_13item86
#print axioms cert12_13item102
#print axioms cert12_13item118
#print axioms cert12_13item134
#print axioms cert12_13item150
#print axioms cert12_13item166
#print axioms cert12_13item182
#print axioms cert12_13item198
#print axioms cert12_13item214
#print axioms cert12_13item230
#print axioms cert12_13item246
#print axioms cert12_13item262
#print axioms cert12_13item278
#print axioms cert12_13item294
#print axioms cert12_13item310
#print axioms cert12_13item326
#print axioms cert12_13item342
#print axioms cert12_13item358
#print axioms cert12_13item374
#print axioms cert12_13item390
#print axioms cert12_13item406
#print axioms cert12_13item422
#print axioms cert12_13item438
#print axioms cert12_13item454
#print axioms cert12_13item470
#print axioms cert12_13item486
#print axioms cert12_13item502
#print axioms cert12_13item518
#print axioms cert12_13item534
#print axioms cert12_13item550
#print axioms cert12_13item566
#print axioms cert12_13item582
#print axioms cert12_13item598
#print axioms cert12_13item614
#print axioms cert12_13item630
#print axioms cert12_13item646
#print axioms cert12_13item662
#print axioms cert12_13item678
#print axioms cert12_13item694
#print axioms cert12_13item710
#print axioms cert12_13item726
#print axioms cert12_13item742
#print axioms cert12_13item758
#print axioms cert12_13item774
#print axioms cert12_13item790
#print axioms cert12_13item806
#print axioms cert12_13item822
#print axioms cert12_13item838
#print axioms cert12_13item854
#print axioms cert12_13item870
#print axioms cert12_13item886
#print axioms cert12_13item902
#print axioms cert12_13item918
#print axioms cert12_13item934
#print axioms cert12_13item950
#print axioms cert12_13item966
#print axioms cert12_13item982
#print axioms cert12_13item998
#print axioms cert12_13item1014
#print axioms cert12_13item1030
#print axioms cert12_13item1046
#print axioms cert12_13item1062
#print axioms cert12_13item1078
#print axioms cert12_13item1094
#print axioms cert12_13item1110
#print axioms cert12_13item1126
#print axioms cert12_13item1142
#print axioms cert12_13item1158
#print axioms cert12_13item1174
#print axioms cert12_13item1190
#print axioms cert12_13item1206
#print axioms cert12_13item1222
#print axioms cert12_13item1238
#print axioms cert12_13item1254
#print axioms cert12_13item1270
#print axioms cert12_13item1286
#print axioms cert12_13item1302
#print axioms cert12_13item1318
#print axioms cert12_13item1334
#print axioms cert12_13item1350
#print axioms cert12_13item1366
#print axioms cert12_13item1382
#print axioms cert12_13item1398
#print axioms cert12_13item1414
#print axioms cert12_13item1430
#print axioms cert12_13item1446
#print axioms cert12_13item1462
#print axioms cert12_13item1478
#print axioms cert12_13item1494
#print axioms cert12_13item1510
#print axioms cert12_13item1526
#print axioms cert12_13item1542
#print axioms cert12_13item1558
#print axioms cert12_13item1574
#print axioms cert12_13item1590
#print axioms cert12_13item1606
#print axioms cert12_13item1622
#print axioms cert12_13item1638
#print axioms cert12_13item1654
#print axioms cert12_13item1670
#print axioms cert12_13item1686
#print axioms cert12_13item1702
#print axioms cert12_13item1718
#print axioms cert12_13item1734
#print axioms cert12_13item1750
#print axioms cert12_13item1766
#print axioms cert12_13item1782
#print axioms cert12_13item1798
#print axioms cert12_13item1814
#print axioms cert12_13item1830
#print axioms cert12_13item1846
#print axioms cert12_13item1862
#print axioms cert12_13item1878
#print axioms cert12_13item1894
#print axioms cert12_13item1910
end OeisA245212
