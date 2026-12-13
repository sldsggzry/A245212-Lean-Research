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
theorem cert12_13item0 : slice9 (testX12 13) 0 13 = true := by decide +kernel
theorem cert12_13item16 : slice9 (testX12 24) 0 2 = true := by decide +kernel
theorem cert12_13item32 : runPart12 26 13 2039 103072 3634 39 = true := by decide +kernel
theorem cert12_13item48 : runPart12 26 13 2039 161210 3634 39 = true := by decide +kernel
theorem cert12_13item64 : runPart12 26 13 2053 56947 3048 40 = true := by decide +kernel
theorem cert12_13item80 : runPart12 26 13 2063 53363 4324 41 = true := by decide +kernel
theorem cert12_13item96 : runPart12 26 13 2081 26639 2851 41 = true := by decide +kernel
theorem cert12_13item112 : runPart12 26 13 2087 21388 2564 41 = true := by decide +kernel
theorem cert12_13item128 : runPart12 26 13 2099 19960 4273 42 = true := by decide +kernel
theorem cert12_13item144 : runPart12 26 13 2129 11137 3034 42 = true := by decide +kernel
theorem cert12_13item160 : runPart12 26 13 2141 18173 10897 44 = true := by decide +kernel
theorem cert12_13item176 : runPart12 26 13 2179 5529 4140 43 = true := by decide +kernel
theorem cert12_13item192 : runPart12 26 13 2221 4403 3297 43 = true := by decide +kernel
theorem cert12_13item208 : runPart12 26 13 2251 6749 2890 43 = true := by decide +kernel
theorem cert12_13item224 : slice9 (testY12 26 13) 1146 2 = true := by decide +kernel
theorem cert12_13item240 : slice9 (testY12 26 13) 1199 6 = true := by decide +kernel
theorem cert12_13item256 : slice9 (testY12 26 13) 1274 1 = true := by decide +kernel
theorem cert12_13item272 : slice9 (testY12 26 13) 1365 9 = true := by decide +kernel
theorem cert12_13item288 : slice9 (testY12 26 13) 1541 18 = true := by decide +kernel
theorem cert12_13item304 : slice9 (testY12 26 13) 1770 15 = true := by decide +kernel
theorem cert12_13item320 : slice9 (testY12 26 13) 2168 52 = true := by decide +kernel
theorem cert12_13item336 : slice9 (testY12 31 17) 120 18 = true := by decide +kernel
theorem cert12_13item352 : slice9 (testX12 34) 9 25 = true := by decide +kernel
theorem cert12_13item368 : runPart12 41 29 97 23922 2240 40 = true := by decide +kernel
theorem cert12_13item384 : slice9 (testY12 41 29) 49 170 = true := by decide +kernel
theorem cert12_13item400 : slice9 (testX12 44) 0 9 = true := by decide +kernel
theorem cert12_13item416 : runPart12 46 29 157 50254 2430 40 = true := by decide +kernel
theorem cert12_13item432 : runPart12 48 29 199 35060 2766 40 = true := by decide +kernel
theorem cert12_13item448 : slice9 (testX12 48) 7 14 = true := by decide +kernel
theorem cert12_13item464 : runPart12 50 41 89 122266 2618 38 = true := by decide +kernel
theorem cert12_13item480 : runPart12 50 41 89 164156 2618 38 = true := by decide +kernel
theorem cert12_13item496 : runPart12 50 41 89 206047 2618 38 = true := by decide +kernel
theorem cert12_13item512 : runPart12 50 41 89 247937 5236 39 = true := by decide +kernel
theorem cert12_13item528 : slice9 (testX12 51) 12 40 = true := by decide +kernel
theorem cert12_13item544 : runPart12 54 29 631 16107 3017 41 = true := by decide +kernel
theorem cert12_13item560 : runPart12 54 61 67 5363 4019 43 = true := by decide +kernel
theorem cert12_13item576 : slice9 (testY12 55 29) 888 248 = true := by decide +kernel
theorem cert12_13item592 : slice9 (testY12 56 29) 1013 123 = true := by decide +kernel
theorem cert12_13item608 : runPart12 57 29 6619 1514565 4370 35 = true := by decide +kernel
theorem cert12_13item624 : runPart12 57 29 6619 1584489 4370 35 = true := by decide +kernel
theorem cert12_13item640 : runPart12 57 29 6619 1654413 4370 35 = true := by decide +kernel
theorem cert12_13item656 : runPart12 57 29 6619 1724337 4370 35 = true := by decide +kernel
theorem cert12_13item672 : runPart12 57 29 6619 1794261 4370 35 = true := by decide +kernel
theorem cert12_13item688 : runPart12 57 29 6619 1864185 4370 35 = true := by decide +kernel
theorem cert12_13item704 : runPart12 57 29 6619 1934109 4370 35 = true := by decide +kernel
theorem cert12_13item720 : runPart12 57 29 6619 2004033 4370 35 = true := by decide +kernel
theorem cert12_13item736 : runPart12 57 29 6619 2095808 8741 36 = true := by decide +kernel
theorem cert12_13item752 : runPart12 57 29 6619 2235656 8741 36 = true := by decide +kernel
theorem cert12_13item768 : runPart12 57 29 6619 2436688 17481 37 = true := by decide +kernel
theorem cert12_13item784 : runPart12 57 29 6619 2786308 34962 38 = true := by decide +kernel
theorem cert12_13item800 : runPart12 57 29 6619 3730282 2237568 44 = true := by decide +kernel
theorem cert12_13item816 : runPart12 57 29 6637 407722 4102 37 = true := by decide +kernel
theorem cert12_13item832 : runPart12 57 29 6637 473358 4102 37 = true := by decide +kernel
theorem cert12_13item848 : runPart12 57 29 6637 555402 8205 38 = true := by decide +kernel
theorem cert12_13item864 : runPart12 57 29 6637 875377 525086 44 = true := by decide +kernel
theorem cert12_13item880 : runPart12 57 29 6653 243153 2446 37 = true := by decide +kernel
theorem cert12_13item896 : runPart12 57 29 6659 190021 4251 38 = true := by decide +kernel
theorem cert12_13item912 : runPart12 57 29 6661 198369 4074 38 = true := by decide +kernel
theorem cert12_13item928 : runPart12 57 29 6673 139100 3257 38 = true := by decide +kernel
theorem cert12_13item944 : runPart12 57 29 6673 217291 26064 41 = true := by decide +kernel
theorem cert12_13item960 : runPart12 57 29 6679 221262 94790 43 = true := by decide +kernel
theorem cert12_13item976 : runPart12 57 29 6691 109589 2508 38 = true := by decide +kernel
theorem cert12_13item992 : runPart12 57 29 6701 103883 4449 39 = true := by decide +kernel
theorem cert12_13item1008 : runPart12 57 29 6709 87132 4081 39 = true := by decide +kernel
theorem cert12_13item1024 : runPart12 57 29 6719 197397 118406 44 = true := by decide +kernel
theorem cert12_13item1040 : runPart12 57 29 6737 169078 101420 44 = true := by decide +kernel
theorem cert12_13item1056 : slice9 (testY12 57 29) 3382 7 = true := by decide +kernel
theorem cert12_13item1072 : runPart12 57 29 6793 51335 4397 40 = true := by decide +kernel
theorem cert12_13item1088 : runPart12 57 29 6827 99110 59451 44 = true := by decide +kernel
theorem cert12_13item1104 : slice9 (testY12 57 29) 3421 10 = true := by decide +kernel
theorem cert12_13item1120 : slice9 (testY12 57 29) 3509 10 = true := by decide +kernel
theorem cert12_13item1136 : slice9 (testY12 57 29) 3753 20 = true := by decide +kernel
theorem cert12_13item1152 : slice9 (testY12 57 29) 4194 69 = true := by decide +kernel
theorem cert12_13item1168 : slice9 (testY12 57 29) 5415 78 = true := by decide +kernel
theorem cert12_13item1184 : slice9 (testY12 57 29) 11051 3750 = true := by decide +kernel
theorem cert12_13item1200 : slice9 (testX12 58) 13 46 = true := by decide +kernel
theorem cert12_13item1216 : runPart12 62 37 281 85766 13535 41 = true := by decide +kernel
theorem cert12_13item1232 : runPart12 64 53 113 77572 46533 44 = true := by decide +kernel
theorem cert12_13item1248 : slice9 (testY12 67 37) 380 883 = true := by decide +kernel
theorem cert12_13item1264 : runPart12 70 41 359 122648 52547 43 = true := by decide +kernel
theorem cert12_13item1280 : slice9 (testY12 71 37) 1043 100 = true := by decide +kernel
theorem cert12_13item1296 : runPart12 73 41 521 97855 4379 39 = true := by decide +kernel
theorem cert12_13item1312 : runPart12 74 41 607 295383 6465 38 = true := by decide +kernel
theorem cert12_13item1328 : slice9 (testY12 76 41) 445 89 = true := by decide +kernel
theorem cert12_13item1344 : runPart12 78 41 1601 265026 2999 37 = true := by decide +kernel
theorem cert12_13item1360 : runPart12 79 41 2593 840111 2460 35 = true := by decide +kernel
theorem cert12_13item1376 : runPart12 79 41 2593 889312 9840 37 = true := by decide +kernel
theorem cert12_13item1392 : slice9 (testY12 79 41) 2069 187 = true := by decide +kernel
theorem cert12_13item1408 : runPart12 80 41 6563 4067394 2956 33 = true := by decide +kernel
theorem cert12_13item1424 : runPart12 80 41 6563 4114690 2956 33 = true := by decide +kernel
theorem cert12_13item1440 : runPart12 80 41 6563 4161986 2956 33 = true := by decide +kernel
theorem cert12_13item1456 : runPart12 80 41 6563 4209282 2956 33 = true := by decide +kernel
theorem cert12_13item1472 : runPart12 80 41 6563 4256578 2956 33 = true := by decide +kernel
theorem cert12_13item1488 : runPart12 80 41 6563 4303874 5912 34 = true := by decide +kernel
theorem cert12_13item1504 : runPart12 80 41 6563 4398466 5912 34 = true := by decide +kernel
theorem cert12_13item1520 : runPart12 80 41 6563 4558090 11824 35 = true := by decide +kernel
theorem cert12_13item1536 : runPart12 80 41 6563 5172937 94592 38 = true := by decide +kernel
theorem cert12_13item1552 : runPart12 80 41 6569 1028045 2958 35 = true := by decide +kernel
theorem cert12_13item1568 : runPart12 80 41 6569 2525019 1514724 44 = true := by decide +kernel
theorem cert12_13item1584 : runPart12 80 41 6571 843989 2368 35 = true := by decide +kernel
theorem cert12_13item1600 : slice9 (testY12 80 41) 3286 2 = true := by decide +kernel
theorem cert12_13item1616 : runPart12 80 41 6577 550186 2962 36 = true := by decide +kernel
theorem cert12_13item1632 : runPart12 80 41 6577 606464 5924 37 = true := by decide +kernel
theorem cert12_13item1648 : slice9 (testY12 80 41) 3318 11 = true := by decide +kernel
theorem cert12_13item1664 : slice9 (testY12 80 41) 3938 123 = true := by decide +kernel
theorem cert12_13item1680 : slice9 (testY12 80 41) 7194 2100 = true := by decide +kernel
theorem cert12_13item1696 : runPart12 90 89 127 529647 3102 36 = true := by decide +kernel
theorem cert12_13item1712 : slice9 (testX12 94) 0 40 = true := by decide +kernel
theorem cert12_13item1728 : slice9 (testY12 100 53) 1220 2756 = true := by decide +kernel
theorem cert12_13item1744 : runPart12 102 53 3607 999886 85676 40 = true := by decide +kernel
theorem cert12_13item1760 : runPart12 103 53 7283 2848893 8319 35 = true := by decide +kernel
theorem cert12_13item1776 : slice9 (testY12 103 53) 4286 124 = true := by decide +kernel
theorem cert12_13item1792 : slice9 (testX12 105) 63 45 = true := by decide +kernel
theorem cert12_13item1808 : slice9 (testX12 113) 24 92 = true := by decide +kernel
theorem cert12_13item1824 : slice9 (testY12 118 61) 4886 3750 = true := by decide +kernel
theorem cert12_13item1840 : slice9 (testY12 119 61) 9434 156 = true := by decide +kernel
theorem cert12_13item1856 : slice9 (testX12 120) 0 72 = true := by decide +kernel
theorem cert12_13item1872 : slice9 (testX12 128) 0 42 = true := by decide +kernel
theorem cert12_13item1888 : slice9 (testX12 135) 0 72 = true := by decide +kernel
theorem cert12_13item1904 : slice9 (testX12 139) 72 70 = true := by decide +kernel
theorem cert12_13item1920 : slice9 (testY12 142 73) 29374 3750 = true := by decide +kernel
#print axioms cert12_13item0
#print axioms cert12_13item16
#print axioms cert12_13item32
#print axioms cert12_13item48
#print axioms cert12_13item64
#print axioms cert12_13item80
#print axioms cert12_13item96
#print axioms cert12_13item112
#print axioms cert12_13item128
#print axioms cert12_13item144
#print axioms cert12_13item160
#print axioms cert12_13item176
#print axioms cert12_13item192
#print axioms cert12_13item208
#print axioms cert12_13item224
#print axioms cert12_13item240
#print axioms cert12_13item256
#print axioms cert12_13item272
#print axioms cert12_13item288
#print axioms cert12_13item304
#print axioms cert12_13item320
#print axioms cert12_13item336
#print axioms cert12_13item352
#print axioms cert12_13item368
#print axioms cert12_13item384
#print axioms cert12_13item400
#print axioms cert12_13item416
#print axioms cert12_13item432
#print axioms cert12_13item448
#print axioms cert12_13item464
#print axioms cert12_13item480
#print axioms cert12_13item496
#print axioms cert12_13item512
#print axioms cert12_13item528
#print axioms cert12_13item544
#print axioms cert12_13item560
#print axioms cert12_13item576
#print axioms cert12_13item592
#print axioms cert12_13item608
#print axioms cert12_13item624
#print axioms cert12_13item640
#print axioms cert12_13item656
#print axioms cert12_13item672
#print axioms cert12_13item688
#print axioms cert12_13item704
#print axioms cert12_13item720
#print axioms cert12_13item736
#print axioms cert12_13item752
#print axioms cert12_13item768
#print axioms cert12_13item784
#print axioms cert12_13item800
#print axioms cert12_13item816
#print axioms cert12_13item832
#print axioms cert12_13item848
#print axioms cert12_13item864
#print axioms cert12_13item880
#print axioms cert12_13item896
#print axioms cert12_13item912
#print axioms cert12_13item928
#print axioms cert12_13item944
#print axioms cert12_13item960
#print axioms cert12_13item976
#print axioms cert12_13item992
#print axioms cert12_13item1008
#print axioms cert12_13item1024
#print axioms cert12_13item1040
#print axioms cert12_13item1056
#print axioms cert12_13item1072
#print axioms cert12_13item1088
#print axioms cert12_13item1104
#print axioms cert12_13item1120
#print axioms cert12_13item1136
#print axioms cert12_13item1152
#print axioms cert12_13item1168
#print axioms cert12_13item1184
#print axioms cert12_13item1200
#print axioms cert12_13item1216
#print axioms cert12_13item1232
#print axioms cert12_13item1248
#print axioms cert12_13item1264
#print axioms cert12_13item1280
#print axioms cert12_13item1296
#print axioms cert12_13item1312
#print axioms cert12_13item1328
#print axioms cert12_13item1344
#print axioms cert12_13item1360
#print axioms cert12_13item1376
#print axioms cert12_13item1392
#print axioms cert12_13item1408
#print axioms cert12_13item1424
#print axioms cert12_13item1440
#print axioms cert12_13item1456
#print axioms cert12_13item1472
#print axioms cert12_13item1488
#print axioms cert12_13item1504
#print axioms cert12_13item1520
#print axioms cert12_13item1536
#print axioms cert12_13item1552
#print axioms cert12_13item1568
#print axioms cert12_13item1584
#print axioms cert12_13item1600
#print axioms cert12_13item1616
#print axioms cert12_13item1632
#print axioms cert12_13item1648
#print axioms cert12_13item1664
#print axioms cert12_13item1680
#print axioms cert12_13item1696
#print axioms cert12_13item1712
#print axioms cert12_13item1728
#print axioms cert12_13item1744
#print axioms cert12_13item1760
#print axioms cert12_13item1776
#print axioms cert12_13item1792
#print axioms cert12_13item1808
#print axioms cert12_13item1824
#print axioms cert12_13item1840
#print axioms cert12_13item1856
#print axioms cert12_13item1872
#print axioms cert12_13item1888
#print axioms cert12_13item1904
#print axioms cert12_13item1920
end OeisA245212
