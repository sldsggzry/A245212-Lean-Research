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
theorem cert12_13item2 : slice9 (testX12 15) 0 15 = true := by decide +kernel
theorem cert12_13item18 : slice9 (testY12 24 13) 98 30 = true := by decide +kernel
theorem cert12_13item34 : runPart12 26 13 2039 110339 3634 39 = true := by decide +kernel
theorem cert12_13item50 : runPart12 26 13 2039 168477 3634 39 = true := by decide +kernel
theorem cert12_13item66 : runPart12 26 13 2053 63043 3048 40 = true := by decide +kernel
theorem cert12_13item82 : slice9 (testY12 26 13) 1032 2 = true := by decide +kernel
theorem cert12_13item98 : runPart12 26 13 2081 32342 5704 42 = true := by decide +kernel
theorem cert12_13item114 : runPart12 26 13 2087 26516 2564 41 = true := by decide +kernel
theorem cert12_13item130 : runPart12 26 13 2099 28507 17094 44 = true := by decide +kernel
theorem cert12_13item146 : runPart12 26 13 2129 20239 12137 44 = true := by decide +kernel
theorem cert12_13item162 : runPart12 26 13 2143 9834 2679 42 = true := by decide +kernel
theorem cert12_13item178 : runPart12 26 13 2179 13810 8281 44 = true := by decide +kernel
theorem cert12_13item194 : runPart12 26 13 2221 10997 6594 44 = true := by decide +kernel
theorem cert12_13item210 : slice9 (testY12 26 13) 1126 7 = true := by decide +kernel
theorem cert12_13item226 : slice9 (testY12 26 13) 1154 1 = true := by decide +kernel
theorem cert12_13item242 : slice9 (testY12 26 13) 1208 3 = true := by decide +kernel
theorem cert12_13item258 : slice9 (testY12 26 13) 1278 11 = true := by decide +kernel
theorem cert12_13item274 : slice9 (testY12 26 13) 1383 11 = true := by decide +kernel
theorem cert12_13item290 : slice9 (testY12 26 13) 1581 9 = true := by decide +kernel
theorem cert12_13item306 : slice9 (testY12 26 13) 1803 15 = true := by decide +kernel
theorem cert12_13item322 : slice9 (testY12 26 13) 2259 62 = true := by decide +kernel
theorem cert12_13item338 : slice9 (testY12 31 17) 341 187 = true := by decide +kernel
theorem cert12_13item354 : slice9 (testX12 35) 8 28 = true := by decide +kernel
theorem cert12_13item370 : runPart12 41 29 97 28403 2240 40 = true := by decide +kernel
theorem cert12_13item386 : slice9 (testX12 42) 0 8 = true := by decide +kernel
theorem cert12_13item402 : slice9 (testX12 45) 0 8 = true := by decide +kernel
theorem cert12_13item418 : runPart12 46 29 157 55115 2430 40 = true := by decide +kernel
theorem cert12_13item434 : runPart12 48 29 199 40592 2766 40 = true := by decide +kernel
theorem cert12_13item450 : slice9 (testX12 49) 0 6 = true := by decide +kernel
theorem cert12_13item466 : runPart12 50 41 89 127502 2618 38 = true := by decide +kernel
theorem cert12_13item482 : runPart12 50 41 89 169392 2618 38 = true := by decide +kernel
theorem cert12_13item498 : runPart12 50 41 89 211283 2618 38 = true := by decide +kernel
theorem cert12_13item514 : runPart12 50 41 89 258410 20946 41 = true := by decide +kernel
theorem cert12_13item530 : slice9 (testY12 52 29) 188 1 = true := by decide +kernel
theorem cert12_13item546 : runPart12 54 29 631 22142 6036 42 = true := by decide +kernel
theorem cert12_13item562 : runPart12 54 61 67 13402 8039 44 = true := by decide +kernel
theorem cert12_13item578 : slice9 (testX12 55) 7 5 = true := by decide +kernel
theorem cert12_13item594 : slice9 (testY12 56 29) 1269 96 = true := by decide +kernel
theorem cert12_13item610 : runPart12 57 29 6619 1523305 4371 35 = true := by decide +kernel
theorem cert12_13item626 : runPart12 57 29 6619 1593229 4371 35 = true := by decide +kernel
theorem cert12_13item642 : runPart12 57 29 6619 1663153 4371 35 = true := by decide +kernel
theorem cert12_13item658 : runPart12 57 29 6619 1733077 4371 35 = true := by decide +kernel
theorem cert12_13item674 : runPart12 57 29 6619 1803001 4371 35 = true := by decide +kernel
theorem cert12_13item690 : runPart12 57 29 6619 1872925 4371 35 = true := by decide +kernel
theorem cert12_13item706 : runPart12 57 29 6619 1942849 4371 35 = true := by decide +kernel
theorem cert12_13item722 : runPart12 57 29 6619 2012773 4371 35 = true := by decide +kernel
theorem cert12_13item738 : runPart12 57 29 6619 2113289 8741 36 = true := by decide +kernel
theorem cert12_13item754 : runPart12 57 29 6619 2253137 8741 36 = true := by decide +kernel
theorem cert12_13item770 : runPart12 57 29 6619 2471650 17481 37 = true := by decide +kernel
theorem cert12_13item786 : runPart12 57 29 6619 2856232 34962 38 = true := by decide +kernel
theorem cert12_13item802 : runPart12 57 29 6637 350292 4102 37 = true := by decide +kernel
theorem cert12_13item818 : runPart12 57 29 6637 415927 4102 37 = true := by decide +kernel
theorem cert12_13item834 : runPart12 57 29 6637 481563 4102 37 = true := by decide +kernel
theorem cert12_13item850 : runPart12 57 29 6637 571811 8205 38 = true := by decide +kernel
theorem cert12_13item866 : runPart12 57 29 6653 208903 2446 37 = true := by decide +kernel
theorem cert12_13item882 : runPart12 57 29 6653 248046 4892 38 = true := by decide +kernel
theorem cert12_13item898 : runPart12 57 29 6659 198524 4251 38 = true := by decide +kernel
theorem cert12_13item914 : runPart12 57 29 6661 206517 4073 38 = true := by decide +kernel
theorem cert12_13item930 : runPart12 57 29 6673 145615 3258 38 = true := by decide +kernel
theorem cert12_13item946 : runPart12 57 29 6673 347610 208510 44 = true := by decide +kernel
theorem cert12_13item962 : slice9 (testY12 57 29) 3340 4 = true := by decide +kernel
theorem cert12_13item978 : runPart12 57 29 6691 114605 2508 38 = true := by decide +kernel
theorem cert12_13item994 : runPart12 57 29 6701 112782 17798 41 = true := by decide +kernel
theorem cert12_13item1010 : runPart12 57 29 6709 95295 4081 39 = true := by decide +kernel
theorem cert12_13item1026 : runPart12 57 29 6733 69882 3273 39 = true := by decide +kernel
theorem cert12_13item1042 : runPart12 57 29 6761 56851 2663 39 = true := by decide +kernel
theorem cert12_13item1058 : runPart12 57 29 6779 55562 4760 40 = true := by decide +kernel
theorem cert12_13item1074 : runPart12 57 29 6793 64527 17590 42 = true := by decide +kernel
theorem cert12_13item1090 : runPart12 57 29 6829 42986 3682 40 = true := by decide +kernel
theorem cert12_13item1106 : slice9 (testY12 57 29) 3434 1 = true := by decide +kernel
theorem cert12_13item1122 : slice9 (testY12 57 29) 3528 6 = true := by decide +kernel
theorem cert12_13item1138 : runPart12 57 29 7577 9754 3655 42 = true := by decide +kernel
theorem cert12_13item1154 : slice9 (testY12 57 29) 4323 53 = true := by decide +kernel
theorem cert12_13item1170 : slice9 (testY12 57 29) 5585 98 = true := by decide +kernel
theorem cert12_13item1186 : slice9 (testX12 57) 7 2 = true := by decide +kernel
theorem cert12_13item1202 : slice9 (testY12 59 41) 74 25 = true := by decide +kernel
theorem cert12_13item1218 : runPart12 62 37 281 126371 54140 43 = true := by decide +kernel
theorem cert12_13item1234 : slice9 (testX12 64) 13 52 = true := by decide +kernel
theorem cert12_13item1250 : slice9 (testX12 68) 0 12 = true := by decide +kernel
theorem cert12_13item1266 : slice9 (testY12 70 41) 180 628 = true := by decide +kernel
theorem cert12_13item1282 : slice9 (testY12 71 37) 1238 121 = true := by decide +kernel
theorem cert12_13item1298 : runPart12 73 41 521 110993 17518 41 = true := by decide +kernel
theorem cert12_13item1314 : runPart12 74 41 607 314778 12931 39 = true := by decide +kernel
theorem cert12_13item1330 : slice9 (testY12 76 41) 680 1324 = true := by decide +kernel
theorem cert12_13item1346 : runPart12 78 41 1601 280021 23991 40 = true := by decide +kernel
theorem cert12_13item1362 : runPart12 79 41 2593 845031 2460 35 = true := by decide +kernel
theorem cert12_13item1378 : runPart12 79 41 2593 918833 39361 39 = true := by decide +kernel
theorem cert12_13item1394 : slice9 (testY12 79 41) 5227 604 = true := by decide +kernel
theorem cert12_13item1410 : runPart12 80 41 6563 4073306 2956 33 = true := by decide +kernel
theorem cert12_13item1426 : runPart12 80 41 6563 4120602 2956 33 = true := by decide +kernel
theorem cert12_13item1442 : runPart12 80 41 6563 4167898 2956 33 = true := by decide +kernel
theorem cert12_13item1458 : runPart12 80 41 6563 4215194 2956 33 = true := by decide +kernel
theorem cert12_13item1474 : runPart12 80 41 6563 4262490 2956 33 = true := by decide +kernel
theorem cert12_13item1490 : runPart12 80 41 6563 4315698 5912 34 = true := by decide +kernel
theorem cert12_13item1506 : runPart12 80 41 6563 4410290 5912 34 = true := by decide +kernel
theorem cert12_13item1522 : runPart12 80 41 6563 4581738 23648 36 = true := by decide +kernel
theorem cert12_13item1538 : runPart12 80 41 6563 5362121 189184 39 = true := by decide +kernel
theorem cert12_13item1554 : runPart12 80 41 6569 1033962 2958 35 = true := by decide +kernel
theorem cert12_13item1570 : runPart12 80 41 6571 810845 2367 35 = true := by decide +kernel
theorem cert12_13item1586 : runPart12 80 41 6571 848724 2367 35 = true := by decide +kernel
theorem cert12_13item1602 : runPart12 80 41 6577 508718 2962 36 = true := by decide +kernel
theorem cert12_13item1618 : runPart12 80 41 6577 556110 2962 36 = true := by decide +kernel
theorem cert12_13item1634 : runPart12 80 41 6577 618312 5924 37 = true := by decide +kernel
theorem cert12_13item1650 : runPart12 80 41 6659 91434 7834 40 = true := by decide +kernel
theorem cert12_13item1666 : slice9 (testY12 80 41) 4181 142 = true := by decide +kernel
theorem cert12_13item1682 : slice9 (testY12 80 41) 13044 1717 = true := by decide +kernel
theorem cert12_13item1698 : runPart12 90 89 127 535851 6204 37 = true := by decide +kernel
theorem cert12_13item1714 : slice9 (testX12 95) 0 24 = true := by decide +kernel
theorem cert12_13item1730 : slice9 (testX12 100) 56 46 = true := by decide +kernel
theorem cert12_13item1746 : runPart12 102 53 3607 1256913 342702 42 = true := by decide +kernel
theorem cert12_13item1762 : runPart12 103 53 7283 2873850 33276 37 = true := by decide +kernel
theorem cert12_13item1778 : slice9 (testY12 103 53) 4580 139 = true := by decide +kernel
theorem cert12_13item1794 : slice9 (testX12 106) 44 65 = true := by decide +kernel
theorem cert12_13item1810 : slice9 (testX12 114) 23 94 = true := by decide +kernel
theorem cert12_13item1826 : slice9 (testY12 118 61) 12386 1496 = true := by decide +kernel
theorem cert12_13item1842 : slice9 (testY12 119 61) 9854 219 = true := by decide +kernel
theorem cert12_13item1858 : slice9 (testX12 121) 0 48 = true := by decide +kernel
theorem cert12_13item1874 : slice9 (testX12 129) 0 63 = true := by decide +kernel
theorem cert12_13item1890 : slice9 (testX12 136) 0 21 = true := by decide +kernel
theorem cert12_13item1906 : slice9 (testY12 140 73) 2358 3383 = true := by decide +kernel
theorem cert12_13item1922 : slice9 (testX12 142) 18 41 = true := by decide +kernel
#print axioms cert12_13item2
#print axioms cert12_13item18
#print axioms cert12_13item34
#print axioms cert12_13item50
#print axioms cert12_13item66
#print axioms cert12_13item82
#print axioms cert12_13item98
#print axioms cert12_13item114
#print axioms cert12_13item130
#print axioms cert12_13item146
#print axioms cert12_13item162
#print axioms cert12_13item178
#print axioms cert12_13item194
#print axioms cert12_13item210
#print axioms cert12_13item226
#print axioms cert12_13item242
#print axioms cert12_13item258
#print axioms cert12_13item274
#print axioms cert12_13item290
#print axioms cert12_13item306
#print axioms cert12_13item322
#print axioms cert12_13item338
#print axioms cert12_13item354
#print axioms cert12_13item370
#print axioms cert12_13item386
#print axioms cert12_13item402
#print axioms cert12_13item418
#print axioms cert12_13item434
#print axioms cert12_13item450
#print axioms cert12_13item466
#print axioms cert12_13item482
#print axioms cert12_13item498
#print axioms cert12_13item514
#print axioms cert12_13item530
#print axioms cert12_13item546
#print axioms cert12_13item562
#print axioms cert12_13item578
#print axioms cert12_13item594
#print axioms cert12_13item610
#print axioms cert12_13item626
#print axioms cert12_13item642
#print axioms cert12_13item658
#print axioms cert12_13item674
#print axioms cert12_13item690
#print axioms cert12_13item706
#print axioms cert12_13item722
#print axioms cert12_13item738
#print axioms cert12_13item754
#print axioms cert12_13item770
#print axioms cert12_13item786
#print axioms cert12_13item802
#print axioms cert12_13item818
#print axioms cert12_13item834
#print axioms cert12_13item850
#print axioms cert12_13item866
#print axioms cert12_13item882
#print axioms cert12_13item898
#print axioms cert12_13item914
#print axioms cert12_13item930
#print axioms cert12_13item946
#print axioms cert12_13item962
#print axioms cert12_13item978
#print axioms cert12_13item994
#print axioms cert12_13item1010
#print axioms cert12_13item1026
#print axioms cert12_13item1042
#print axioms cert12_13item1058
#print axioms cert12_13item1074
#print axioms cert12_13item1090
#print axioms cert12_13item1106
#print axioms cert12_13item1122
#print axioms cert12_13item1138
#print axioms cert12_13item1154
#print axioms cert12_13item1170
#print axioms cert12_13item1186
#print axioms cert12_13item1202
#print axioms cert12_13item1218
#print axioms cert12_13item1234
#print axioms cert12_13item1250
#print axioms cert12_13item1266
#print axioms cert12_13item1282
#print axioms cert12_13item1298
#print axioms cert12_13item1314
#print axioms cert12_13item1330
#print axioms cert12_13item1346
#print axioms cert12_13item1362
#print axioms cert12_13item1378
#print axioms cert12_13item1394
#print axioms cert12_13item1410
#print axioms cert12_13item1426
#print axioms cert12_13item1442
#print axioms cert12_13item1458
#print axioms cert12_13item1474
#print axioms cert12_13item1490
#print axioms cert12_13item1506
#print axioms cert12_13item1522
#print axioms cert12_13item1538
#print axioms cert12_13item1554
#print axioms cert12_13item1570
#print axioms cert12_13item1586
#print axioms cert12_13item1602
#print axioms cert12_13item1618
#print axioms cert12_13item1634
#print axioms cert12_13item1650
#print axioms cert12_13item1666
#print axioms cert12_13item1682
#print axioms cert12_13item1698
#print axioms cert12_13item1714
#print axioms cert12_13item1730
#print axioms cert12_13item1746
#print axioms cert12_13item1762
#print axioms cert12_13item1778
#print axioms cert12_13item1794
#print axioms cert12_13item1810
#print axioms cert12_13item1826
#print axioms cert12_13item1842
#print axioms cert12_13item1858
#print axioms cert12_13item1874
#print axioms cert12_13item1890
#print axioms cert12_13item1906
#print axioms cert12_13item1922
end OeisA245212
