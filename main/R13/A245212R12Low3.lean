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
theorem cert12_13item3 : slice9 (testX12 16) 0 16 = true := by decide +kernel
theorem cert12_13item19 : slice9 (testY12 24 13) 128 88 = true := by decide +kernel
theorem cert12_13item35 : runPart12 26 13 2039 113973 3633 39 = true := by decide +kernel
theorem cert12_13item51 : runPart12 26 13 2039 172111 3633 39 = true := by decide +kernel
theorem cert12_13item67 : runPart12 26 13 2053 66091 3048 40 = true := by decide +kernel
theorem cert12_13item83 : runPart12 26 13 2069 19689 3685 41 = true := by decide +kernel
theorem cert12_13item99 : runPart12 26 13 2081 38046 22814 44 = true := by decide +kernel
theorem cert12_13item115 : runPart12 26 13 2087 29080 5128 42 = true := by decide +kernel
theorem cert12_13item131 : slice9 (testY12 26 13) 1050 5 = true := by decide +kernel
theorem cert12_13item147 : runPart12 26 13 2131 7952 2977 42 = true := by decide +kernel
theorem cert12_13item163 : runPart12 26 13 2143 12513 5358 43 = true := by decide +kernel
theorem cert12_13item179 : slice9 (testY12 26 13) 1090 11 = true := by decide +kernel
theorem cert12_13item195 : slice9 (testY12 26 13) 1111 7 = true := by decide +kernel
theorem cert12_13item211 : runPart12 26 13 2267 3626 2714 43 = true := by decide +kernel
theorem cert12_13item227 : slice9 (testY12 26 13) 1155 11 = true := by decide +kernel
theorem cert12_13item243 : slice9 (testY12 26 13) 1211 7 = true := by decide +kernel
theorem cert12_13item259 : slice9 (testY12 26 13) 1289 6 = true := by decide +kernel
theorem cert12_13item275 : slice9 (testY12 26 13) 1394 4 = true := by decide +kernel
theorem cert12_13item291 : slice9 (testY12 26 13) 1590 11 = true := by decide +kernel
theorem cert12_13item307 : slice9 (testY12 26 13) 1818 18 = true := by decide +kernel
theorem cert12_13item323 : slice9 (testY12 26 13) 2321 72 = true := by decide +kernel
theorem cert12_13item339 : slice9 (testX12 31) 4 27 = true := by decide +kernel
theorem cert12_13item355 : slice9 (testX12 36) 0 9 = true := by decide +kernel
theorem cert12_13item371 : runPart12 41 29 97 30643 2241 40 = true := by decide +kernel
theorem cert12_13item387 : runPart12 42 37 67 12319 2307 41 = true := by decide +kernel
theorem cert12_13item403 : slice9 (testX12 45) 8 6 = true := by decide +kernel
theorem cert12_13item419 : runPart12 46 29 157 57545 2431 40 = true := by decide +kernel
theorem cert12_13item435 : runPart12 48 29 199 43358 2766 40 = true := by decide +kernel
theorem cert12_13item451 : slice9 (testY12 49 29) 113 12 = true := by decide +kernel
theorem cert12_13item467 : runPart12 50 41 89 130120 2619 38 = true := by decide +kernel
theorem cert12_13item483 : runPart12 50 41 89 172010 2619 38 = true := by decide +kernel
theorem cert12_13item499 : runPart12 50 41 89 213901 2619 38 = true := by decide +kernel
theorem cert12_13item515 : runPart12 50 41 89 279356 167563 44 = true := by decide +kernel
theorem cert12_13item531 : runPart12 52 29 379 12978 4863 42 = true := by decide +kernel
theorem cert12_13item547 : runPart12 54 29 631 28178 12072 43 = true := by decide +kernel
theorem cert12_13item563 : slice9 (testY12 54 61) 34 117 = true := by decide +kernel
theorem cert12_13item579 : slice9 (testX12 55) 12 44 = true := by decide +kernel
theorem cert12_13item595 : slice9 (testY12 56 29) 1365 219 = true := by decide +kernel
theorem cert12_13item611 : runPart12 57 29 6619 1527676 4370 35 = true := by decide +kernel
theorem cert12_13item627 : runPart12 57 29 6619 1597600 4370 35 = true := by decide +kernel
theorem cert12_13item643 : runPart12 57 29 6619 1667524 4370 35 = true := by decide +kernel
theorem cert12_13item659 : runPart12 57 29 6619 1737448 4370 35 = true := by decide +kernel
theorem cert12_13item675 : runPart12 57 29 6619 1807372 4370 35 = true := by decide +kernel
theorem cert12_13item691 : runPart12 57 29 6619 1877296 4370 35 = true := by decide +kernel
theorem cert12_13item707 : runPart12 57 29 6619 1947220 4370 35 = true := by decide +kernel
theorem cert12_13item723 : runPart12 57 29 6619 2017144 4370 35 = true := by decide +kernel
theorem cert12_13item739 : runPart12 57 29 6619 2122030 8740 36 = true := by decide +kernel
theorem cert12_13item755 : runPart12 57 29 6619 2261878 8740 36 = true := by decide +kernel
theorem cert12_13item771 : runPart12 57 29 6619 2489131 17481 37 = true := by decide +kernel
theorem cert12_13item787 : runPart12 57 29 6619 2891194 34962 38 = true := by decide +kernel
theorem cert12_13item803 : runPart12 57 29 6637 354394 4102 37 = true := by decide +kernel
theorem cert12_13item819 : runPart12 57 29 6637 420029 4102 37 = true := by decide +kernel
theorem cert12_13item835 : runPart12 57 29 6637 485665 4102 37 = true := by decide +kernel
theorem cert12_13item851 : runPart12 57 29 6637 580016 8204 38 = true := by decide +kernel
theorem cert12_13item867 : runPart12 57 29 6653 211349 2446 37 = true := by decide +kernel
theorem cert12_13item883 : runPart12 57 29 6653 252938 4893 38 = true := by decide +kernel
theorem cert12_13item899 : runPart12 57 29 6659 202775 4252 38 = true := by decide +kernel
theorem cert12_13item915 : runPart12 57 29 6661 210590 4074 38 = true := by decide +kernel
theorem cert12_13item931 : runPart12 57 29 6673 148873 3258 38 = true := by decide +kernel
theorem cert12_13item947 : slice9 (testY12 57 29) 3337 2 = true := by decide +kernel
theorem cert12_13item963 : runPart12 57 29 6689 109885 2573 38 = true := by decide +kernel
theorem cert12_13item979 : runPart12 57 29 6691 117113 2508 38 = true := by decide +kernel
theorem cert12_13item995 : runPart12 57 29 6701 130580 35595 42 = true := by decide +kernel
theorem cert12_13item1011 : runPart12 57 29 6709 99376 4082 39 = true := by decide +kernel
theorem cert12_13item1027 : runPart12 57 29 6733 73155 3274 39 = true := by decide +kernel
theorem cert12_13item1043 : runPart12 57 29 6761 59514 2663 39 = true := by decide +kernel
theorem cert12_13item1059 : runPart12 57 29 6779 60322 9519 41 = true := by decide +kernel
theorem cert12_13item1075 : runPart12 57 29 6793 82117 35179 43 = true := by decide +kernel
theorem cert12_13item1091 : runPart12 57 29 6829 46668 7364 41 = true := by decide +kernel
theorem cert12_13item1107 : slice9 (testY12 57 29) 3435 6 = true := by decide +kernel
theorem cert12_13item1123 : slice9 (testY12 57 29) 3534 17 = true := by decide +kernel
theorem cert12_13item1139 : runPart12 57 29 7577 13409 3655 42 = true := by decide +kernel
theorem cert12_13item1155 : slice9 (testY12 57 29) 4376 67 = true := by decide +kernel
theorem cert12_13item1171 : slice9 (testY12 57 29) 5683 92 = true := by decide +kernel
theorem cert12_13item1187 : slice9 (testX12 57) 9 5 = true := by decide +kernel
theorem cert12_13item1203 : slice9 (testY12 59 41) 99 236 = true := by decide +kernel
theorem cert12_13item1219 : runPart12 62 37 281 180511 108281 44 = true := by decide +kernel
theorem cert12_13item1235 : slice9 (testX12 65) 0 8 = true := by decide +kernel
theorem cert12_13item1251 : slice9 (testX12 68) 12 57 = true := by decide +kernel
theorem cert12_13item1267 : slice9 (testX12 70) 10 62 = true := by decide +kernel
theorem cert12_13item1283 : slice9 (testY12 71 37) 1359 140 = true := by decide +kernel
theorem cert12_13item1299 : runPart12 73 41 521 128511 35035 42 = true := by decide +kernel
theorem cert12_13item1315 : runPart12 74 41 607 327709 51721 41 = true := by decide +kernel
theorem cert12_13item1331 : slice9 (testX12 76) 10 68 = true := by decide +kernel
theorem cert12_13item1347 : runPart12 78 41 1601 304012 47982 41 = true := by decide +kernel
theorem cert12_13item1363 : runPart12 79 41 2593 847491 2460 35 = true := by decide +kernel
theorem cert12_13item1379 : runPart12 79 41 2593 958194 39362 39 = true := by decide +kernel
theorem cert12_13item1395 : slice9 (testX12 79) 10 71 = true := by decide +kernel
theorem cert12_13item1411 : runPart12 80 41 6563 4076262 2956 33 = true := by decide +kernel
theorem cert12_13item1427 : runPart12 80 41 6563 4123558 2956 33 = true := by decide +kernel
theorem cert12_13item1443 : runPart12 80 41 6563 4170854 2956 33 = true := by decide +kernel
theorem cert12_13item1459 : runPart12 80 41 6563 4218150 2956 33 = true := by decide +kernel
theorem cert12_13item1475 : runPart12 80 41 6563 4265446 2956 33 = true := by decide +kernel
theorem cert12_13item1491 : runPart12 80 41 6563 4321610 5912 34 = true := by decide +kernel
theorem cert12_13item1507 : runPart12 80 41 6563 4416202 5912 34 = true := by decide +kernel
theorem cert12_13item1523 : runPart12 80 41 6563 4605386 23648 36 = true := by decide +kernel
theorem cert12_13item1539 : runPart12 80 41 6563 5551305 189183 39 = true := by decide +kernel
theorem cert12_13item1555 : runPart12 80 41 6569 1036920 2959 35 = true := by decide +kernel
theorem cert12_13item1571 : runPart12 80 41 6571 813212 2367 35 = true := by decide +kernel
theorem cert12_13item1587 : runPart12 80 41 6571 851091 4735 36 = true := by decide +kernel
theorem cert12_13item1603 : runPart12 80 41 6577 511680 2962 36 = true := by decide +kernel
theorem cert12_13item1619 : runPart12 80 41 6577 559072 2962 36 = true := by decide +kernel
theorem cert12_13item1635 : runPart12 80 41 6577 624236 11848 38 = true := by decide +kernel
theorem cert12_13item1651 : runPart12 80 41 6659 99268 15668 41 = true := by decide +kernel
theorem cert12_13item1667 : slice9 (testY12 80 41) 4323 120 = true := by decide +kernel
theorem cert12_13item1683 : slice9 (testX12 80) 10 72 = true := by decide +kernel
theorem cert12_13item1699 : runPart12 90 89 127 542055 12408 38 = true := by decide +kernel
theorem cert12_13item1715 : slice9 (testX12 95) 24 73 = true := by decide +kernel
theorem cert12_13item1731 : slice9 (testX12 101) 0 12 = true := by decide +kernel
theorem cert12_13item1747 : runPart12 102 53 3607 1599615 685405 43 = true := by decide +kernel
theorem cert12_13item1763 : runPart12 103 53 7283 2907126 66552 38 = true := by decide +kernel
theorem cert12_13item1779 : slice9 (testY12 103 53) 4719 164 = true := by decide +kernel
theorem cert12_13item1795 : slice9 (testX12 107) 0 42 = true := by decide +kernel
theorem cert12_13item1811 : slice9 (testX12 115) 0 14 = true := by decide +kernel
theorem cert12_13item1827 : slice9 (testX12 118) 15 42 = true := by decide +kernel
theorem cert12_13item1843 : slice9 (testY12 119 61) 10073 585 = true := by decide +kernel
theorem cert12_13item1859 : slice9 (testX12 121) 48 76 = true := by decide +kernel
theorem cert12_13item1875 : slice9 (testX12 129) 63 69 = true := by decide +kernel
theorem cert12_13item1891 : slice9 (testX12 136) 21 36 = true := by decide +kernel
theorem cert12_13item1907 : slice9 (testY12 140 73) 5741 3750 = true := by decide +kernel
theorem cert12_13item1923 : slice9 (testX12 142) 59 87 = true := by decide +kernel
#print axioms cert12_13item3
#print axioms cert12_13item19
#print axioms cert12_13item35
#print axioms cert12_13item51
#print axioms cert12_13item67
#print axioms cert12_13item83
#print axioms cert12_13item99
#print axioms cert12_13item115
#print axioms cert12_13item131
#print axioms cert12_13item147
#print axioms cert12_13item163
#print axioms cert12_13item179
#print axioms cert12_13item195
#print axioms cert12_13item211
#print axioms cert12_13item227
#print axioms cert12_13item243
#print axioms cert12_13item259
#print axioms cert12_13item275
#print axioms cert12_13item291
#print axioms cert12_13item307
#print axioms cert12_13item323
#print axioms cert12_13item339
#print axioms cert12_13item355
#print axioms cert12_13item371
#print axioms cert12_13item387
#print axioms cert12_13item403
#print axioms cert12_13item419
#print axioms cert12_13item435
#print axioms cert12_13item451
#print axioms cert12_13item467
#print axioms cert12_13item483
#print axioms cert12_13item499
#print axioms cert12_13item515
#print axioms cert12_13item531
#print axioms cert12_13item547
#print axioms cert12_13item563
#print axioms cert12_13item579
#print axioms cert12_13item595
#print axioms cert12_13item611
#print axioms cert12_13item627
#print axioms cert12_13item643
#print axioms cert12_13item659
#print axioms cert12_13item675
#print axioms cert12_13item691
#print axioms cert12_13item707
#print axioms cert12_13item723
#print axioms cert12_13item739
#print axioms cert12_13item755
#print axioms cert12_13item771
#print axioms cert12_13item787
#print axioms cert12_13item803
#print axioms cert12_13item819
#print axioms cert12_13item835
#print axioms cert12_13item851
#print axioms cert12_13item867
#print axioms cert12_13item883
#print axioms cert12_13item899
#print axioms cert12_13item915
#print axioms cert12_13item931
#print axioms cert12_13item947
#print axioms cert12_13item963
#print axioms cert12_13item979
#print axioms cert12_13item995
#print axioms cert12_13item1011
#print axioms cert12_13item1027
#print axioms cert12_13item1043
#print axioms cert12_13item1059
#print axioms cert12_13item1075
#print axioms cert12_13item1091
#print axioms cert12_13item1107
#print axioms cert12_13item1123
#print axioms cert12_13item1139
#print axioms cert12_13item1155
#print axioms cert12_13item1171
#print axioms cert12_13item1187
#print axioms cert12_13item1203
#print axioms cert12_13item1219
#print axioms cert12_13item1235
#print axioms cert12_13item1251
#print axioms cert12_13item1267
#print axioms cert12_13item1283
#print axioms cert12_13item1299
#print axioms cert12_13item1315
#print axioms cert12_13item1331
#print axioms cert12_13item1347
#print axioms cert12_13item1363
#print axioms cert12_13item1379
#print axioms cert12_13item1395
#print axioms cert12_13item1411
#print axioms cert12_13item1427
#print axioms cert12_13item1443
#print axioms cert12_13item1459
#print axioms cert12_13item1475
#print axioms cert12_13item1491
#print axioms cert12_13item1507
#print axioms cert12_13item1523
#print axioms cert12_13item1539
#print axioms cert12_13item1555
#print axioms cert12_13item1571
#print axioms cert12_13item1587
#print axioms cert12_13item1603
#print axioms cert12_13item1619
#print axioms cert12_13item1635
#print axioms cert12_13item1651
#print axioms cert12_13item1667
#print axioms cert12_13item1683
#print axioms cert12_13item1699
#print axioms cert12_13item1715
#print axioms cert12_13item1731
#print axioms cert12_13item1747
#print axioms cert12_13item1763
#print axioms cert12_13item1779
#print axioms cert12_13item1795
#print axioms cert12_13item1811
#print axioms cert12_13item1827
#print axioms cert12_13item1843
#print axioms cert12_13item1859
#print axioms cert12_13item1875
#print axioms cert12_13item1891
#print axioms cert12_13item1907
#print axioms cert12_13item1923
end OeisA245212
