import A245212Round8
import A245212R9Verify
import A245212R9Slice
import A245212R9Foundation
import A245212R9Bridge
import A245212R9Gates
import A245212R9Combine
import A245212R9Hot25
import A245212R9Hot54
import A245212R9Hot60
import A245212R9Hot86
import A245212R9Hot89
import A245212R9H100
import A245212R9Hot130
import A245212R9H130
import A245212R9Hot165
import A245212R9P25
import A245212R9P61
import A245212R9S100
import A245212R9S130
import A245212R9P166
import A245212R9P261
import A245212R9P412

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-! The interval endpoints below are half-open. The larger single
lines are split into contiguous runs of 128-odd-number blocks. A
numerical equality for each line's start and count is checked by the
kernel, so the external choice of a split point cannot omit a value. -/

theorem linecert25 : Span9 layer9 25 26 :=
  span_layer9 25 17 39 61 other25 (by decide +kernel)
    (span_join9 (testBlock9 25 17) 39 71 100
    (span_join9 (testBlock9 25 17) 39 55 71
    (span_join9 (testBlock9 25 17) 39 47 55
    (span_checked9 (testBlock9 25 17) 39 8 cc25at39)
    (span_checked9 (testBlock9 25 17) 47 8 cc25at47))
    (span_join9 (testBlock9 25 17) 55 63 71
    (span_checked9 (testBlock9 25 17) 55 8 cc25at55)
    (span_checked9 (testBlock9 25 17) 63 8 cc25at63)))
    (span_join9 (testBlock9 25 17) 71 87 100
    (span_join9 (testBlock9 25 17) 71 79 87
    (span_checked9 (testBlock9 25 17) 71 8 cc25at71)
    (span_checked9 (testBlock9 25 17) 79 8 cc25at79))
    (span_join9 (testBlock9 25 17) 87 95 100
    (span_checked9 (testBlock9 25 17) 87 8 cc25at87)
    (span_checked9 (testBlock9 25 17) 95 5 cc25at95))))

theorem linecert54 : Span9 layer9 54 55 :=
  span_layer9 54 37 39 59 other54 (by decide +kernel)
    (span_join9 (testBlock9 54 37) 39 71 98
    (span_join9 (testBlock9 54 37) 39 55 71
    (span_join9 (testBlock9 54 37) 39 47 55
    (span_checked9 (testBlock9 54 37) 39 8 cc54at39)
    (span_checked9 (testBlock9 54 37) 47 8 cc54at47))
    (span_join9 (testBlock9 54 37) 55 63 71
    (span_checked9 (testBlock9 54 37) 55 8 cc54at55)
    (span_checked9 (testBlock9 54 37) 63 8 cc54at63)))
    (span_join9 (testBlock9 54 37) 71 87 98
    (span_join9 (testBlock9 54 37) 71 79 87
    (span_checked9 (testBlock9 54 37) 71 8 cc54at71)
    (span_checked9 (testBlock9 54 37) 79 8 cc54at79))
    (span_join9 (testBlock9 54 37) 87 95 98
    (span_checked9 (testBlock9 54 37) 87 8 cc54at87)
    (span_checked9 (testBlock9 54 37) 95 3 cc54at95))))

theorem linecert60 : Span9 layer9 60 61 :=
  span_layer9 60 41 326 490 other60 (by decide +kernel)
    (span_join9 (testBlock9 60 41) 326 574 816
    (span_join9 (testBlock9 60 41) 326 446 574
    (span_join9 (testBlock9 60 41) 326 382 446
    (span_join9 (testBlock9 60 41) 326 350 382
    (span_join9 (testBlock9 60 41) 326 334 350
    (span_checked9 (testBlock9 60 41) 326 8 cc60at326)
    (span_join9 (testBlock9 60 41) 334 342 350
    (span_checked9 (testBlock9 60 41) 334 8 cc60at334)
    (span_checked9 (testBlock9 60 41) 342 8 cc60at342)))
    (span_join9 (testBlock9 60 41) 350 366 382
    (span_join9 (testBlock9 60 41) 350 358 366
    (span_checked9 (testBlock9 60 41) 350 8 cc60at350)
    (span_checked9 (testBlock9 60 41) 358 8 cc60at358))
    (span_join9 (testBlock9 60 41) 366 374 382
    (span_checked9 (testBlock9 60 41) 366 8 cc60at366)
    (span_checked9 (testBlock9 60 41) 374 8 cc60at374))))
    (span_join9 (testBlock9 60 41) 382 414 446
    (span_join9 (testBlock9 60 41) 382 398 414
    (span_join9 (testBlock9 60 41) 382 390 398
    (span_checked9 (testBlock9 60 41) 382 8 cc60at382)
    (span_checked9 (testBlock9 60 41) 390 8 cc60at390))
    (span_join9 (testBlock9 60 41) 398 406 414
    (span_checked9 (testBlock9 60 41) 398 8 cc60at398)
    (span_checked9 (testBlock9 60 41) 406 8 cc60at406)))
    (span_join9 (testBlock9 60 41) 414 430 446
    (span_join9 (testBlock9 60 41) 414 422 430
    (span_checked9 (testBlock9 60 41) 414 8 cc60at414)
    (span_checked9 (testBlock9 60 41) 422 8 cc60at422))
    (span_join9 (testBlock9 60 41) 430 438 446
    (span_checked9 (testBlock9 60 41) 430 8 cc60at430)
    (span_checked9 (testBlock9 60 41) 438 8 cc60at438)))))
    (span_join9 (testBlock9 60 41) 446 510 574
    (span_join9 (testBlock9 60 41) 446 478 510
    (span_join9 (testBlock9 60 41) 446 462 478
    (span_join9 (testBlock9 60 41) 446 454 462
    (span_checked9 (testBlock9 60 41) 446 8 cc60at446)
    (span_checked9 (testBlock9 60 41) 454 8 cc60at454))
    (span_join9 (testBlock9 60 41) 462 470 478
    (span_checked9 (testBlock9 60 41) 462 8 cc60at462)
    (span_checked9 (testBlock9 60 41) 470 8 cc60at470)))
    (span_join9 (testBlock9 60 41) 478 494 510
    (span_join9 (testBlock9 60 41) 478 486 494
    (span_checked9 (testBlock9 60 41) 478 8 cc60at478)
    (span_checked9 (testBlock9 60 41) 486 8 cc60at486))
    (span_join9 (testBlock9 60 41) 494 502 510
    (span_checked9 (testBlock9 60 41) 494 8 cc60at494)
    (span_checked9 (testBlock9 60 41) 502 8 cc60at502))))
    (span_join9 (testBlock9 60 41) 510 542 574
    (span_join9 (testBlock9 60 41) 510 526 542
    (span_join9 (testBlock9 60 41) 510 518 526
    (span_checked9 (testBlock9 60 41) 510 8 cc60at510)
    (span_checked9 (testBlock9 60 41) 518 8 cc60at518))
    (span_join9 (testBlock9 60 41) 526 534 542
    (span_checked9 (testBlock9 60 41) 526 8 cc60at526)
    (span_checked9 (testBlock9 60 41) 534 8 cc60at534)))
    (span_join9 (testBlock9 60 41) 542 558 574
    (span_join9 (testBlock9 60 41) 542 550 558
    (span_checked9 (testBlock9 60 41) 542 8 cc60at542)
    (span_checked9 (testBlock9 60 41) 550 8 cc60at550))
    (span_join9 (testBlock9 60 41) 558 566 574
    (span_checked9 (testBlock9 60 41) 558 8 cc60at558)
    (span_checked9 (testBlock9 60 41) 566 8 cc60at566))))))
    (span_join9 (testBlock9 60 41) 574 694 816
    (span_join9 (testBlock9 60 41) 574 630 694
    (span_join9 (testBlock9 60 41) 574 598 630
    (span_join9 (testBlock9 60 41) 574 582 598
    (span_checked9 (testBlock9 60 41) 574 8 cc60at574)
    (span_join9 (testBlock9 60 41) 582 590 598
    (span_checked9 (testBlock9 60 41) 582 8 cc60at582)
    (span_checked9 (testBlock9 60 41) 590 8 cc60at590)))
    (span_join9 (testBlock9 60 41) 598 614 630
    (span_join9 (testBlock9 60 41) 598 606 614
    (span_checked9 (testBlock9 60 41) 598 8 cc60at598)
    (span_checked9 (testBlock9 60 41) 606 8 cc60at606))
    (span_join9 (testBlock9 60 41) 614 622 630
    (span_checked9 (testBlock9 60 41) 614 8 cc60at614)
    (span_checked9 (testBlock9 60 41) 622 8 cc60at622))))
    (span_join9 (testBlock9 60 41) 630 662 694
    (span_join9 (testBlock9 60 41) 630 646 662
    (span_join9 (testBlock9 60 41) 630 638 646
    (span_checked9 (testBlock9 60 41) 630 8 cc60at630)
    (span_checked9 (testBlock9 60 41) 638 8 cc60at638))
    (span_join9 (testBlock9 60 41) 646 654 662
    (span_checked9 (testBlock9 60 41) 646 8 cc60at646)
    (span_checked9 (testBlock9 60 41) 654 8 cc60at654)))
    (span_join9 (testBlock9 60 41) 662 678 694
    (span_join9 (testBlock9 60 41) 662 670 678
    (span_checked9 (testBlock9 60 41) 662 8 cc60at662)
    (span_checked9 (testBlock9 60 41) 670 8 cc60at670))
    (span_join9 (testBlock9 60 41) 678 686 694
    (span_checked9 (testBlock9 60 41) 678 8 cc60at678)
    (span_checked9 (testBlock9 60 41) 686 8 cc60at686)))))
    (span_join9 (testBlock9 60 41) 694 758 816
    (span_join9 (testBlock9 60 41) 694 726 758
    (span_join9 (testBlock9 60 41) 694 710 726
    (span_join9 (testBlock9 60 41) 694 702 710
    (span_checked9 (testBlock9 60 41) 694 8 cc60at694)
    (span_checked9 (testBlock9 60 41) 702 8 cc60at702))
    (span_join9 (testBlock9 60 41) 710 718 726
    (span_checked9 (testBlock9 60 41) 710 8 cc60at710)
    (span_checked9 (testBlock9 60 41) 718 8 cc60at718)))
    (span_join9 (testBlock9 60 41) 726 742 758
    (span_join9 (testBlock9 60 41) 726 734 742
    (span_checked9 (testBlock9 60 41) 726 8 cc60at726)
    (span_checked9 (testBlock9 60 41) 734 8 cc60at734))
    (span_join9 (testBlock9 60 41) 742 750 758
    (span_checked9 (testBlock9 60 41) 742 8 cc60at742)
    (span_checked9 (testBlock9 60 41) 750 8 cc60at750))))
    (span_join9 (testBlock9 60 41) 758 790 816
    (span_join9 (testBlock9 60 41) 758 774 790
    (span_join9 (testBlock9 60 41) 758 766 774
    (span_checked9 (testBlock9 60 41) 758 8 cc60at758)
    (span_checked9 (testBlock9 60 41) 766 8 cc60at766))
    (span_join9 (testBlock9 60 41) 774 782 790
    (span_checked9 (testBlock9 60 41) 774 8 cc60at774)
    (span_checked9 (testBlock9 60 41) 782 8 cc60at782)))
    (span_join9 (testBlock9 60 41) 790 806 816
    (span_join9 (testBlock9 60 41) 790 798 806
    (span_checked9 (testBlock9 60 41) 790 8 cc60at790)
    (span_checked9 (testBlock9 60 41) 798 8 cc60at798))
    (span_join9 (testBlock9 60 41) 806 814 816
    (span_checked9 (testBlock9 60 41) 806 8 cc60at806)
    (span_checked9 (testBlock9 60 41) 814 2 cc60at814)))))))

theorem run25through60 : Span9 layer9 25 61 :=
  (span_join9 layer9 25 43 61
    (span_join9 layer9 25 34 43
    (span_join9 layer9 25 29 34
    (span_join9 layer9 25 27 29
    (span_join9 layer9 25 26 27
    linecert25
    (span_checked9 layer9 26 1 verified26))
    (span_join9 layer9 27 28 29
    (span_checked9 layer9 27 1 verified27)
    (span_checked9 layer9 28 1 verified28)))
    (span_join9 layer9 29 31 34
    (span_join9 layer9 29 30 31
    (span_checked9 layer9 29 1 verified29)
    (span_checked9 layer9 30 1 verified30))
    (span_join9 layer9 31 32 34
    (span_checked9 layer9 31 1 verified31)
    (span_join9 layer9 32 33 34
    (span_checked9 layer9 32 1 verified32)
    (span_checked9 layer9 33 1 verified33)))))
    (span_join9 layer9 34 38 43
    (span_join9 layer9 34 36 38
    (span_join9 layer9 34 35 36
    (span_checked9 layer9 34 1 verified34)
    (span_checked9 layer9 35 1 verified35))
    (span_join9 layer9 36 37 38
    (span_checked9 layer9 36 1 verified36)
    (span_checked9 layer9 37 1 verified37)))
    (span_join9 layer9 38 40 43
    (span_join9 layer9 38 39 40
    (span_checked9 layer9 38 1 verified38)
    (span_checked9 layer9 39 1 verified39))
    (span_join9 layer9 40 41 43
    (span_checked9 layer9 40 1 verified40)
    (span_join9 layer9 41 42 43
    (span_checked9 layer9 41 1 verified41)
    (span_checked9 layer9 42 1 verified42))))))
    (span_join9 layer9 43 52 61
    (span_join9 layer9 43 47 52
    (span_join9 layer9 43 45 47
    (span_join9 layer9 43 44 45
    (span_checked9 layer9 43 1 verified43)
    (span_checked9 layer9 44 1 verified44))
    (span_join9 layer9 45 46 47
    (span_checked9 layer9 45 1 verified45)
    (span_checked9 layer9 46 1 verified46)))
    (span_join9 layer9 47 49 52
    (span_join9 layer9 47 48 49
    (span_checked9 layer9 47 1 verified47)
    (span_checked9 layer9 48 1 verified48))
    (span_join9 layer9 49 50 52
    (span_checked9 layer9 49 1 verified49)
    (span_join9 layer9 50 51 52
    (span_checked9 layer9 50 1 verified50)
    (span_checked9 layer9 51 1 verified51)))))
    (span_join9 layer9 52 56 61
    (span_join9 layer9 52 54 56
    (span_join9 layer9 52 53 54
    (span_checked9 layer9 52 1 verified52)
    (span_checked9 layer9 53 1 verified53))
    (span_join9 layer9 54 55 56
    linecert54
    (span_checked9 layer9 55 1 verified55)))
    (span_join9 layer9 56 58 61
    (span_join9 layer9 56 57 58
    (span_checked9 layer9 56 1 verified56)
    (span_checked9 layer9 57 1 verified57))
    (span_join9 layer9 58 59 61
    (span_checked9 layer9 58 1 verified58)
    (span_join9 layer9 59 60 61
    (span_checked9 layer9 59 1 verified59)
    linecert60))))))

theorem linecert86 : Span9 layer9 86 87 :=
  span_layer9 86 59 71 107 other86 (by decide +kernel)
    (span_join9 (testBlock9 86 59) 71 127 178
    (span_join9 (testBlock9 86 59) 71 95 127
    (span_join9 (testBlock9 86 59) 71 79 95
    (span_checked9 (testBlock9 86 59) 71 8 cc86at71)
    (span_join9 (testBlock9 86 59) 79 87 95
    (span_checked9 (testBlock9 86 59) 79 8 cc86at79)
    (span_checked9 (testBlock9 86 59) 87 8 cc86at87)))
    (span_join9 (testBlock9 86 59) 95 111 127
    (span_join9 (testBlock9 86 59) 95 103 111
    (span_checked9 (testBlock9 86 59) 95 8 cc86at95)
    (span_checked9 (testBlock9 86 59) 103 8 cc86at103))
    (span_join9 (testBlock9 86 59) 111 119 127
    (span_checked9 (testBlock9 86 59) 111 8 cc86at111)
    (span_checked9 (testBlock9 86 59) 119 8 cc86at119))))
    (span_join9 (testBlock9 86 59) 127 151 178
    (span_join9 (testBlock9 86 59) 127 135 151
    (span_checked9 (testBlock9 86 59) 127 8 cc86at127)
    (span_join9 (testBlock9 86 59) 135 143 151
    (span_checked9 (testBlock9 86 59) 135 8 cc86at135)
    (span_checked9 (testBlock9 86 59) 143 8 cc86at143)))
    (span_join9 (testBlock9 86 59) 151 167 178
    (span_join9 (testBlock9 86 59) 151 159 167
    (span_checked9 (testBlock9 86 59) 151 8 cc86at151)
    (span_checked9 (testBlock9 86 59) 159 8 cc86at159))
    (span_join9 (testBlock9 86 59) 167 175 178
    (span_checked9 (testBlock9 86 59) 167 8 cc86at167)
    (span_checked9 (testBlock9 86 59) 175 3 cc86at175)))))

theorem linecert89 : Span9 layer9 89 90 :=
  span_layer9 89 61 108 165 other89 (by decide +kernel)
    (span_join9 (testBlock9 89 61) 108 188 273
    (span_join9 (testBlock9 89 61) 108 148 188
    (span_join9 (testBlock9 89 61) 108 124 148
    (span_join9 (testBlock9 89 61) 108 116 124
    (span_checked9 (testBlock9 89 61) 108 8 cc89at108)
    (span_checked9 (testBlock9 89 61) 116 8 cc89at116))
    (span_join9 (testBlock9 89 61) 124 132 148
    (span_checked9 (testBlock9 89 61) 124 8 cc89at124)
    (span_join9 (testBlock9 89 61) 132 140 148
    (span_checked9 (testBlock9 89 61) 132 8 cc89at132)
    (span_checked9 (testBlock9 89 61) 140 8 cc89at140))))
    (span_join9 (testBlock9 89 61) 148 164 188
    (span_join9 (testBlock9 89 61) 148 156 164
    (span_checked9 (testBlock9 89 61) 148 8 cc89at148)
    (span_checked9 (testBlock9 89 61) 156 8 cc89at156))
    (span_join9 (testBlock9 89 61) 164 172 188
    (span_checked9 (testBlock9 89 61) 164 8 cc89at164)
    (span_join9 (testBlock9 89 61) 172 180 188
    (span_checked9 (testBlock9 89 61) 172 8 cc89at172)
    (span_checked9 (testBlock9 89 61) 180 8 cc89at180)))))
    (span_join9 (testBlock9 89 61) 188 228 273
    (span_join9 (testBlock9 89 61) 188 204 228
    (span_join9 (testBlock9 89 61) 188 196 204
    (span_checked9 (testBlock9 89 61) 188 8 cc89at188)
    (span_checked9 (testBlock9 89 61) 196 8 cc89at196))
    (span_join9 (testBlock9 89 61) 204 212 228
    (span_checked9 (testBlock9 89 61) 204 8 cc89at204)
    (span_join9 (testBlock9 89 61) 212 220 228
    (span_checked9 (testBlock9 89 61) 212 8 cc89at212)
    (span_checked9 (testBlock9 89 61) 220 8 cc89at220))))
    (span_join9 (testBlock9 89 61) 228 252 273
    (span_join9 (testBlock9 89 61) 228 236 252
    (span_checked9 (testBlock9 89 61) 228 8 cc89at228)
    (span_join9 (testBlock9 89 61) 236 244 252
    (span_checked9 (testBlock9 89 61) 236 8 cc89at236)
    (span_checked9 (testBlock9 89 61) 244 8 cc89at244)))
    (span_join9 (testBlock9 89 61) 252 260 273
    (span_checked9 (testBlock9 89 61) 252 8 cc89at252)
    (span_join9 (testBlock9 89 61) 260 268 273
    (span_checked9 (testBlock9 89 61) 260 8 cc89at260)
    (span_checked9 (testBlock9 89 61) 268 5 cc89at268))))))

theorem run61through99 : Span9 layer9 61 100 :=
  (span_join9 layer9 61 80 100
    (span_join9 layer9 61 70 80
    (span_join9 layer9 61 65 70
    (span_join9 layer9 61 63 65
    (span_join9 layer9 61 62 63
    (span_checked9 layer9 61 1 verified61)
    (span_checked9 layer9 62 1 verified62))
    (span_join9 layer9 63 64 65
    (span_checked9 layer9 63 1 verified63)
    (span_checked9 layer9 64 1 verified64)))
    (span_join9 layer9 65 67 70
    (span_join9 layer9 65 66 67
    (span_checked9 layer9 65 1 verified65)
    (span_checked9 layer9 66 1 verified66))
    (span_join9 layer9 67 68 70
    (span_checked9 layer9 67 1 verified67)
    (span_join9 layer9 68 69 70
    (span_checked9 layer9 68 1 verified68)
    (span_checked9 layer9 69 1 verified69)))))
    (span_join9 layer9 70 75 80
    (span_join9 layer9 70 72 75
    (span_join9 layer9 70 71 72
    (span_checked9 layer9 70 1 verified70)
    (span_checked9 layer9 71 1 verified71))
    (span_join9 layer9 72 73 75
    (span_checked9 layer9 72 1 verified72)
    (span_join9 layer9 73 74 75
    (span_checked9 layer9 73 1 verified73)
    (span_checked9 layer9 74 1 verified74))))
    (span_join9 layer9 75 77 80
    (span_join9 layer9 75 76 77
    (span_checked9 layer9 75 1 verified75)
    (span_checked9 layer9 76 1 verified76))
    (span_join9 layer9 77 78 80
    (span_checked9 layer9 77 1 verified77)
    (span_join9 layer9 78 79 80
    (span_checked9 layer9 78 1 verified78)
    (span_checked9 layer9 79 1 verified79))))))
    (span_join9 layer9 80 90 100
    (span_join9 layer9 80 85 90
    (span_join9 layer9 80 82 85
    (span_join9 layer9 80 81 82
    (span_checked9 layer9 80 1 verified80)
    (span_checked9 layer9 81 1 verified81))
    (span_join9 layer9 82 83 85
    (span_checked9 layer9 82 1 verified82)
    (span_join9 layer9 83 84 85
    (span_checked9 layer9 83 1 verified83)
    (span_checked9 layer9 84 1 verified84))))
    (span_join9 layer9 85 87 90
    (span_join9 layer9 85 86 87
    (span_checked9 layer9 85 1 verified85)
    linecert86)
    (span_join9 layer9 87 88 90
    (span_checked9 layer9 87 1 verified87)
    (span_join9 layer9 88 89 90
    (span_checked9 layer9 88 1 verified88)
    linecert89))))
    (span_join9 layer9 90 95 100
    (span_join9 layer9 90 92 95
    (span_join9 layer9 90 91 92
    (span_checked9 layer9 90 1 verified90)
    (span_checked9 layer9 91 1 verified91))
    (span_join9 layer9 92 93 95
    (span_checked9 layer9 92 1 verified92)
    (span_join9 layer9 93 94 95
    (span_checked9 layer9 93 1 verified93)
    (span_checked9 layer9 94 1 verified94))))
    (span_join9 layer9 95 97 100
    (span_join9 layer9 95 96 97
    (span_checked9 layer9 95 1 verified95)
    (span_checked9 layer9 96 1 verified96))
    (span_join9 layer9 97 98 100
    (span_checked9 layer9 97 1 verified97)
    (span_join9 layer9 98 99 100
    (span_checked9 layer9 98 1 verified98)
    (span_checked9 layer9 99 1 verified99)))))))

theorem linecert103 : Span9 layer9 103 104 :=
  span_layer9 103 71 36 56 other103 (by decide +kernel)
    (span_join9 (testBlock9 103 71) 36 88 92
    (span_checked9 (testBlock9 103 71) 36 52 cc103at36)
    (span_checked9 (testBlock9 103 71) 88 4 cc103at88))

theorem linecert106 : Span9 layer9 106 107 :=
  span_layer9 106 73 43 66 other106 (by decide +kernel)
    (span_join9 (testBlock9 106 73) 43 95 109
    (span_checked9 (testBlock9 106 73) 43 52 cc106at43)
    (span_checked9 (testBlock9 106 73) 95 14 cc106at95))

theorem linecert115 : Span9 layer9 115 116 :=
  span_layer9 115 79 79 121 other115 (by decide +kernel)
    (span_join9 (testBlock9 115 79) 79 131 200
    (span_checked9 (testBlock9 115 79) 79 52 cc115at79)
    (span_join9 (testBlock9 115 79) 131 183 200
    (span_checked9 (testBlock9 115 79) 131 52 cc115at131)
    (span_checked9 (testBlock9 115 79) 183 17 cc115at183)))

theorem linecert121 : Span9 layer9 121 122 :=
  span_layer9 121 83 141 214 other121 (by decide +kernel)
    (span_join9 (testBlock9 121 83) 141 245 355
    (span_join9 (testBlock9 121 83) 141 193 245
    (span_checked9 (testBlock9 121 83) 141 52 cc121at141)
    (span_checked9 (testBlock9 121 83) 193 52 cc121at193))
    (span_join9 (testBlock9 121 83) 245 297 355
    (span_checked9 (testBlock9 121 83) 245 52 cc121at245)
    (span_join9 (testBlock9 121 83) 297 349 355
    (span_checked9 (testBlock9 121 83) 297 52 cc121at297)
    (span_checked9 (testBlock9 121 83) 349 6 cc121at349))))

theorem linecert129 : Span9 layer9 129 130 :=
  span_layer9 129 89 43 66 other129 (by decide +kernel)
    (span_join9 (testBlock9 129 89) 43 95 109
    (span_checked9 (testBlock9 129 89) 43 52 cc129at43)
    (span_checked9 (testBlock9 129 89) 95 14 cc129at95))

theorem run100through129 : Span9 layer9 100 130 :=
  (span_join9 layer9 100 115 130
    (span_join9 layer9 100 107 115
    (span_join9 layer9 100 103 107
    (span_join9 layer9 100 101 103
    (span_checked9 layer9 100 1 verified100)
    (span_join9 layer9 101 102 103
    (span_checked9 layer9 101 1 verified101)
    (span_checked9 layer9 102 1 verified102)))
    (span_join9 layer9 103 105 107
    (span_join9 layer9 103 104 105
    linecert103
    (span_checked9 layer9 104 1 verified104))
    (span_join9 layer9 105 106 107
    (span_checked9 layer9 105 1 verified105)
    linecert106)))
    (span_join9 layer9 107 111 115
    (span_join9 layer9 107 109 111
    (span_join9 layer9 107 108 109
    (span_checked9 layer9 107 1 verified107)
    (span_checked9 layer9 108 1 verified108))
    (span_join9 layer9 109 110 111
    (span_checked9 layer9 109 1 verified109)
    (span_checked9 layer9 110 1 verified110)))
    (span_join9 layer9 111 113 115
    (span_join9 layer9 111 112 113
    (span_checked9 layer9 111 1 verified111)
    (span_checked9 layer9 112 1 verified112))
    (span_join9 layer9 113 114 115
    (span_checked9 layer9 113 1 verified113)
    (span_checked9 layer9 114 1 verified114)))))
    (span_join9 layer9 115 122 130
    (span_join9 layer9 115 118 122
    (span_join9 layer9 115 116 118
    linecert115
    (span_join9 layer9 116 117 118
    (span_checked9 layer9 116 1 verified116)
    (span_checked9 layer9 117 1 verified117)))
    (span_join9 layer9 118 120 122
    (span_join9 layer9 118 119 120
    (span_checked9 layer9 118 1 verified118)
    (span_checked9 layer9 119 1 verified119))
    (span_join9 layer9 120 121 122
    (span_checked9 layer9 120 1 verified120)
    linecert121)))
    (span_join9 layer9 122 126 130
    (span_join9 layer9 122 124 126
    (span_join9 layer9 122 123 124
    (span_checked9 layer9 122 1 verified122)
    (span_checked9 layer9 123 1 verified123))
    (span_join9 layer9 124 125 126
    (span_checked9 layer9 124 1 verified124)
    (span_checked9 layer9 125 1 verified125)))
    (span_join9 layer9 126 128 130
    (span_join9 layer9 126 127 128
    (span_checked9 layer9 126 1 verified126)
    (span_checked9 layer9 127 1 verified127))
    (span_join9 layer9 128 129 130
    (span_checked9 layer9 128 1 verified128)
    linecert129)))))

theorem linecert130 : Span9 layer9 130 131 :=
  span_layer9 130 89 1821 2734 other130 (by decide +kernel)
    (span_join9 (testBlock9 130 89) 1821 3173 4555
    (span_join9 (testBlock9 130 89) 1821 2497 3173
    (span_join9 (testBlock9 130 89) 1821 2133 2497
    (span_join9 (testBlock9 130 89) 1821 1977 2133
    (span_join9 (testBlock9 130 89) 1821 1873 1977
    (span_checked9 (testBlock9 130 89) 1821 52 cc130at1821)
    (span_join9 (testBlock9 130 89) 1873 1925 1977
    (span_checked9 (testBlock9 130 89) 1873 52 cc130at1873)
    (span_checked9 (testBlock9 130 89) 1925 52 cc130at1925)))
    (span_join9 (testBlock9 130 89) 1977 2029 2133
    (span_checked9 (testBlock9 130 89) 1977 52 cc130at1977)
    (span_join9 (testBlock9 130 89) 2029 2081 2133
    (span_checked9 (testBlock9 130 89) 2029 52 cc130at2029)
    (span_checked9 (testBlock9 130 89) 2081 52 cc130at2081))))
    (span_join9 (testBlock9 130 89) 2133 2289 2497
    (span_join9 (testBlock9 130 89) 2133 2185 2289
    (span_checked9 (testBlock9 130 89) 2133 52 cc130at2133)
    (span_join9 (testBlock9 130 89) 2185 2237 2289
    (span_checked9 (testBlock9 130 89) 2185 52 cc130at2185)
    (span_checked9 (testBlock9 130 89) 2237 52 cc130at2237)))
    (span_join9 (testBlock9 130 89) 2289 2393 2497
    (span_join9 (testBlock9 130 89) 2289 2341 2393
    (span_checked9 (testBlock9 130 89) 2289 52 cc130at2289)
    (span_checked9 (testBlock9 130 89) 2341 52 cc130at2341))
    (span_join9 (testBlock9 130 89) 2393 2445 2497
    (span_checked9 (testBlock9 130 89) 2393 52 cc130at2393)
    (span_checked9 (testBlock9 130 89) 2445 52 cc130at2445)))))
    (span_join9 (testBlock9 130 89) 2497 2809 3173
    (span_join9 (testBlock9 130 89) 2497 2653 2809
    (span_join9 (testBlock9 130 89) 2497 2549 2653
    (span_checked9 (testBlock9 130 89) 2497 52 cc130at2497)
    (span_join9 (testBlock9 130 89) 2549 2601 2653
    (span_checked9 (testBlock9 130 89) 2549 52 cc130at2549)
    (span_checked9 (testBlock9 130 89) 2601 52 cc130at2601)))
    (span_join9 (testBlock9 130 89) 2653 2705 2809
    (span_checked9 (testBlock9 130 89) 2653 52 cc130at2653)
    (span_join9 (testBlock9 130 89) 2705 2757 2809
    (span_checked9 (testBlock9 130 89) 2705 52 cc130at2705)
    (span_checked9 (testBlock9 130 89) 2757 52 cc130at2757))))
    (span_join9 (testBlock9 130 89) 2809 2965 3173
    (span_join9 (testBlock9 130 89) 2809 2861 2965
    (span_checked9 (testBlock9 130 89) 2809 52 cc130at2809)
    (span_join9 (testBlock9 130 89) 2861 2913 2965
    (span_checked9 (testBlock9 130 89) 2861 52 cc130at2861)
    (span_checked9 (testBlock9 130 89) 2913 52 cc130at2913)))
    (span_join9 (testBlock9 130 89) 2965 3069 3173
    (span_join9 (testBlock9 130 89) 2965 3017 3069
    (span_checked9 (testBlock9 130 89) 2965 52 cc130at2965)
    (span_checked9 (testBlock9 130 89) 3017 52 cc130at3017))
    (span_join9 (testBlock9 130 89) 3069 3121 3173
    (span_checked9 (testBlock9 130 89) 3069 52 cc130at3069)
    (span_checked9 (testBlock9 130 89) 3121 52 cc130at3121))))))
    (span_join9 (testBlock9 130 89) 3173 3849 4555
    (span_join9 (testBlock9 130 89) 3173 3485 3849
    (span_join9 (testBlock9 130 89) 3173 3329 3485
    (span_join9 (testBlock9 130 89) 3173 3225 3329
    (span_checked9 (testBlock9 130 89) 3173 52 cc130at3173)
    (span_join9 (testBlock9 130 89) 3225 3277 3329
    (span_checked9 (testBlock9 130 89) 3225 52 cc130at3225)
    (span_checked9 (testBlock9 130 89) 3277 52 cc130at3277)))
    (span_join9 (testBlock9 130 89) 3329 3381 3485
    (span_checked9 (testBlock9 130 89) 3329 52 cc130at3329)
    (span_join9 (testBlock9 130 89) 3381 3433 3485
    (span_checked9 (testBlock9 130 89) 3381 52 cc130at3381)
    (span_checked9 (testBlock9 130 89) 3433 52 cc130at3433))))
    (span_join9 (testBlock9 130 89) 3485 3641 3849
    (span_join9 (testBlock9 130 89) 3485 3537 3641
    (span_checked9 (testBlock9 130 89) 3485 52 cc130at3485)
    (span_join9 (testBlock9 130 89) 3537 3589 3641
    (span_checked9 (testBlock9 130 89) 3537 52 cc130at3537)
    (span_checked9 (testBlock9 130 89) 3589 52 cc130at3589)))
    (span_join9 (testBlock9 130 89) 3641 3745 3849
    (span_join9 (testBlock9 130 89) 3641 3693 3745
    (span_checked9 (testBlock9 130 89) 3641 52 cc130at3641)
    (span_checked9 (testBlock9 130 89) 3693 52 cc130at3693))
    (span_join9 (testBlock9 130 89) 3745 3797 3849
    (span_checked9 (testBlock9 130 89) 3745 52 cc130at3745)
    (span_checked9 (testBlock9 130 89) 3797 52 cc130at3797)))))
    (span_join9 (testBlock9 130 89) 3849 4213 4555
    (span_join9 (testBlock9 130 89) 3849 4005 4213
    (span_join9 (testBlock9 130 89) 3849 3901 4005
    (span_checked9 (testBlock9 130 89) 3849 52 cc130at3849)
    (span_join9 (testBlock9 130 89) 3901 3953 4005
    (span_checked9 (testBlock9 130 89) 3901 52 cc130at3901)
    (span_checked9 (testBlock9 130 89) 3953 52 cc130at3953)))
    (span_join9 (testBlock9 130 89) 4005 4109 4213
    (span_join9 (testBlock9 130 89) 4005 4057 4109
    (span_checked9 (testBlock9 130 89) 4005 52 cc130at4005)
    (span_checked9 (testBlock9 130 89) 4057 52 cc130at4057))
    (span_join9 (testBlock9 130 89) 4109 4161 4213
    (span_checked9 (testBlock9 130 89) 4109 52 cc130at4109)
    (span_checked9 (testBlock9 130 89) 4161 52 cc130at4161))))
    (span_join9 (testBlock9 130 89) 4213 4369 4555
    (span_join9 (testBlock9 130 89) 4213 4265 4369
    (span_checked9 (testBlock9 130 89) 4213 52 cc130at4213)
    (span_join9 (testBlock9 130 89) 4265 4317 4369
    (span_checked9 (testBlock9 130 89) 4265 52 cc130at4265)
    (span_checked9 (testBlock9 130 89) 4317 52 cc130at4317)))
    (span_join9 (testBlock9 130 89) 4369 4473 4555
    (span_join9 (testBlock9 130 89) 4369 4421 4473
    (span_checked9 (testBlock9 130 89) 4369 52 cc130at4369)
    (span_checked9 (testBlock9 130 89) 4421 52 cc130at4421))
    (span_join9 (testBlock9 130 89) 4473 4525 4555
    (span_checked9 (testBlock9 130 89) 4473 52 cc130at4473)
    (span_checked9 (testBlock9 130 89) 4525 30 cc130at4525)))))))

theorem linecert141 : Span9 layer9 141 142 :=
  span_layer9 141 97 76 117 other141 (by decide +kernel)
    (span_join9 (testBlock9 141 97) 76 128 193
    (span_checked9 (testBlock9 141 97) 76 52 cc141at76)
    (span_join9 (testBlock9 141 97) 128 180 193
    (span_checked9 (testBlock9 141 97) 128 52 cc141at128)
    (span_checked9 (testBlock9 141 97) 180 13 cc141at180)))

theorem linecert146 : Span9 layer9 146 147 :=
  span_layer9 146 101 37 58 other146 (by decide +kernel)
    (span_join9 (testBlock9 146 101) 37 89 95
    (span_checked9 (testBlock9 146 101) 37 52 cc146at37)
    (span_checked9 (testBlock9 146 101) 89 6 cc146at89))

theorem linecert147 : Span9 layer9 147 148 :=
  span_layer9 147 101 110 166 other147 (by decide +kernel)
    (span_join9 (testBlock9 147 101) 110 214 276
    (span_join9 (testBlock9 147 101) 110 162 214
    (span_checked9 (testBlock9 147 101) 110 52 cc147at110)
    (span_checked9 (testBlock9 147 101) 162 52 cc147at162))
    (span_join9 (testBlock9 147 101) 214 266 276
    (span_checked9 (testBlock9 147 101) 214 52 cc147at214)
    (span_checked9 (testBlock9 147 101) 266 10 cc147at266)))

theorem linecert149 : Span9 layer9 149 150 :=
  span_layer9 149 103 41 63 other149 (by decide +kernel)
    (span_join9 (testBlock9 149 103) 41 93 104
    (span_checked9 (testBlock9 149 103) 41 52 cc149at41)
    (span_checked9 (testBlock9 149 103) 93 11 cc149at93))

theorem linecert150 : Span9 layer9 150 151 :=
  span_layer9 150 103 136 205 other150 (by decide +kernel)
    (span_join9 (testBlock9 150 103) 136 240 341
    (span_join9 (testBlock9 150 103) 136 188 240
    (span_checked9 (testBlock9 150 103) 136 52 cc150at136)
    (span_checked9 (testBlock9 150 103) 188 52 cc150at188))
    (span_join9 (testBlock9 150 103) 240 292 341
    (span_checked9 (testBlock9 150 103) 240 52 cc150at240)
    (span_checked9 (testBlock9 150 103) 292 49 cc150at292)))

theorem linecert155 : Span9 layer9 155 156 :=
  span_layer9 155 107 50 77 other155 (by decide +kernel)
    (span_join9 (testBlock9 155 107) 50 102 127
    (span_checked9 (testBlock9 155 107) 50 52 cc155at50)
    (span_checked9 (testBlock9 155 107) 102 25 cc155at102))

theorem linecert156 : Span9 layer9 156 157 :=
  span_layer9 156 107 236 357 other156 (by decide +kernel)
    (span_join9 (testBlock9 156 107) 236 392 593
    (span_join9 (testBlock9 156 107) 236 288 392
    (span_checked9 (testBlock9 156 107) 236 52 cc156at236)
    (span_join9 (testBlock9 156 107) 288 340 392
    (span_checked9 (testBlock9 156 107) 288 52 cc156at288)
    (span_checked9 (testBlock9 156 107) 340 52 cc156at340)))
    (span_join9 (testBlock9 156 107) 392 496 593
    (span_join9 (testBlock9 156 107) 392 444 496
    (span_checked9 (testBlock9 156 107) 392 52 cc156at392)
    (span_checked9 (testBlock9 156 107) 444 52 cc156at444))
    (span_join9 (testBlock9 156 107) 496 548 593
    (span_checked9 (testBlock9 156 107) 496 52 cc156at496)
    (span_checked9 (testBlock9 156 107) 548 45 cc156at548))))

theorem linecert158 : Span9 layer9 158 159 :=
  span_layer9 158 109 56 85 other158 (by decide +kernel)
    (span_join9 (testBlock9 158 109) 56 108 141
    (span_checked9 (testBlock9 158 109) 56 52 cc158at56)
    (span_checked9 (testBlock9 158 109) 108 33 cc158at108))

theorem linecert159 : Span9 layer9 159 160 :=
  span_layer9 159 109 353 531 other159 (by decide +kernel)
    (span_join9 (testBlock9 159 109) 353 613 884
    (span_join9 (testBlock9 159 109) 353 457 613
    (span_join9 (testBlock9 159 109) 353 405 457
    (span_checked9 (testBlock9 159 109) 353 52 cc159at353)
    (span_checked9 (testBlock9 159 109) 405 52 cc159at405))
    (span_join9 (testBlock9 159 109) 457 509 613
    (span_checked9 (testBlock9 159 109) 457 52 cc159at457)
    (span_join9 (testBlock9 159 109) 509 561 613
    (span_checked9 (testBlock9 159 109) 509 52 cc159at509)
    (span_checked9 (testBlock9 159 109) 561 52 cc159at561))))
    (span_join9 (testBlock9 159 109) 613 769 884
    (span_join9 (testBlock9 159 109) 613 665 769
    (span_checked9 (testBlock9 159 109) 613 52 cc159at613)
    (span_join9 (testBlock9 159 109) 665 717 769
    (span_checked9 (testBlock9 159 109) 665 52 cc159at665)
    (span_checked9 (testBlock9 159 109) 717 52 cc159at717)))
    (span_join9 (testBlock9 159 109) 769 821 884
    (span_checked9 (testBlock9 159 109) 769 52 cc159at769)
    (span_join9 (testBlock9 159 109) 821 873 884
    (span_checked9 (testBlock9 159 109) 821 52 cc159at821)
    (span_checked9 (testBlock9 159 109) 873 11 cc159at873)))))

theorem linecert163 : Span9 layer9 163 164 :=
  span_layer9 163 113 35 54 other163 (by decide +kernel)
    (span_join9 (testBlock9 163 113) 35 87 89
    (span_checked9 (testBlock9 163 113) 35 52 cc163at35)
    (span_checked9 (testBlock9 163 113) 87 2 cc163at87))

theorem linecert164 : Span9 layer9 164 165 :=
  span_layer9 164 113 70 107 other164 (by decide +kernel)
    (span_join9 (testBlock9 164 113) 70 122 177
    (span_checked9 (testBlock9 164 113) 70 52 cc164at70)
    (span_join9 (testBlock9 164 113) 122 174 177
    (span_checked9 (testBlock9 164 113) 122 52 cc164at122)
    (span_checked9 (testBlock9 164 113) 174 3 cc164at174)))

theorem linecert165 : Span9 layer9 165 166 :=
  span_layer9 165 113 3039 4559 other165 (by decide +kernel)
    (span_join9 (testBlock9 165 113) 3039 5327 7598
    (span_join9 (testBlock9 165 113) 3039 4183 5327
    (span_join9 (testBlock9 165 113) 3039 3611 4183
    (span_join9 (testBlock9 165 113) 3039 3299 3611
    (span_join9 (testBlock9 165 113) 3039 3143 3299
    (span_join9 (testBlock9 165 113) 3039 3091 3143
    (span_checked9 (testBlock9 165 113) 3039 52 cc165at3039)
    (span_checked9 (testBlock9 165 113) 3091 52 cc165at3091))
    (span_join9 (testBlock9 165 113) 3143 3195 3299
    (span_checked9 (testBlock9 165 113) 3143 52 cc165at3143)
    (span_join9 (testBlock9 165 113) 3195 3247 3299
    (span_checked9 (testBlock9 165 113) 3195 52 cc165at3195)
    (span_checked9 (testBlock9 165 113) 3247 52 cc165at3247))))
    (span_join9 (testBlock9 165 113) 3299 3455 3611
    (span_join9 (testBlock9 165 113) 3299 3351 3455
    (span_checked9 (testBlock9 165 113) 3299 52 cc165at3299)
    (span_join9 (testBlock9 165 113) 3351 3403 3455
    (span_checked9 (testBlock9 165 113) 3351 52 cc165at3351)
    (span_checked9 (testBlock9 165 113) 3403 52 cc165at3403)))
    (span_join9 (testBlock9 165 113) 3455 3507 3611
    (span_checked9 (testBlock9 165 113) 3455 52 cc165at3455)
    (span_join9 (testBlock9 165 113) 3507 3559 3611
    (span_checked9 (testBlock9 165 113) 3507 52 cc165at3507)
    (span_checked9 (testBlock9 165 113) 3559 52 cc165at3559)))))
    (span_join9 (testBlock9 165 113) 3611 3871 4183
    (span_join9 (testBlock9 165 113) 3611 3715 3871
    (span_join9 (testBlock9 165 113) 3611 3663 3715
    (span_checked9 (testBlock9 165 113) 3611 52 cc165at3611)
    (span_checked9 (testBlock9 165 113) 3663 52 cc165at3663))
    (span_join9 (testBlock9 165 113) 3715 3767 3871
    (span_checked9 (testBlock9 165 113) 3715 52 cc165at3715)
    (span_join9 (testBlock9 165 113) 3767 3819 3871
    (span_checked9 (testBlock9 165 113) 3767 52 cc165at3767)
    (span_checked9 (testBlock9 165 113) 3819 52 cc165at3819))))
    (span_join9 (testBlock9 165 113) 3871 4027 4183
    (span_join9 (testBlock9 165 113) 3871 3923 4027
    (span_checked9 (testBlock9 165 113) 3871 52 cc165at3871)
    (span_join9 (testBlock9 165 113) 3923 3975 4027
    (span_checked9 (testBlock9 165 113) 3923 52 cc165at3923)
    (span_checked9 (testBlock9 165 113) 3975 52 cc165at3975)))
    (span_join9 (testBlock9 165 113) 4027 4079 4183
    (span_checked9 (testBlock9 165 113) 4027 52 cc165at4027)
    (span_join9 (testBlock9 165 113) 4079 4131 4183
    (span_checked9 (testBlock9 165 113) 4079 52 cc165at4079)
    (span_checked9 (testBlock9 165 113) 4131 52 cc165at4131))))))
    (span_join9 (testBlock9 165 113) 4183 4755 5327
    (span_join9 (testBlock9 165 113) 4183 4443 4755
    (span_join9 (testBlock9 165 113) 4183 4287 4443
    (span_join9 (testBlock9 165 113) 4183 4235 4287
    (span_checked9 (testBlock9 165 113) 4183 52 cc165at4183)
    (span_checked9 (testBlock9 165 113) 4235 52 cc165at4235))
    (span_join9 (testBlock9 165 113) 4287 4339 4443
    (span_checked9 (testBlock9 165 113) 4287 52 cc165at4287)
    (span_join9 (testBlock9 165 113) 4339 4391 4443
    (span_checked9 (testBlock9 165 113) 4339 52 cc165at4339)
    (span_checked9 (testBlock9 165 113) 4391 52 cc165at4391))))
    (span_join9 (testBlock9 165 113) 4443 4599 4755
    (span_join9 (testBlock9 165 113) 4443 4495 4599
    (span_checked9 (testBlock9 165 113) 4443 52 cc165at4443)
    (span_join9 (testBlock9 165 113) 4495 4547 4599
    (span_checked9 (testBlock9 165 113) 4495 52 cc165at4495)
    (span_checked9 (testBlock9 165 113) 4547 52 cc165at4547)))
    (span_join9 (testBlock9 165 113) 4599 4651 4755
    (span_checked9 (testBlock9 165 113) 4599 52 cc165at4599)
    (span_join9 (testBlock9 165 113) 4651 4703 4755
    (span_checked9 (testBlock9 165 113) 4651 52 cc165at4651)
    (span_checked9 (testBlock9 165 113) 4703 52 cc165at4703)))))
    (span_join9 (testBlock9 165 113) 4755 5015 5327
    (span_join9 (testBlock9 165 113) 4755 4859 5015
    (span_join9 (testBlock9 165 113) 4755 4807 4859
    (span_checked9 (testBlock9 165 113) 4755 52 cc165at4755)
    (span_checked9 (testBlock9 165 113) 4807 52 cc165at4807))
    (span_join9 (testBlock9 165 113) 4859 4911 5015
    (span_checked9 (testBlock9 165 113) 4859 52 cc165at4859)
    (span_join9 (testBlock9 165 113) 4911 4963 5015
    (span_checked9 (testBlock9 165 113) 4911 52 cc165at4911)
    (span_checked9 (testBlock9 165 113) 4963 52 cc165at4963))))
    (span_join9 (testBlock9 165 113) 5015 5171 5327
    (span_join9 (testBlock9 165 113) 5015 5067 5171
    (span_checked9 (testBlock9 165 113) 5015 52 cc165at5015)
    (span_join9 (testBlock9 165 113) 5067 5119 5171
    (span_checked9 (testBlock9 165 113) 5067 52 cc165at5067)
    (span_checked9 (testBlock9 165 113) 5119 52 cc165at5119)))
    (span_join9 (testBlock9 165 113) 5171 5223 5327
    (span_checked9 (testBlock9 165 113) 5171 52 cc165at5171)
    (span_join9 (testBlock9 165 113) 5223 5275 5327
    (span_checked9 (testBlock9 165 113) 5223 52 cc165at5223)
    (span_checked9 (testBlock9 165 113) 5275 52 cc165at5275)))))))
    (span_join9 (testBlock9 165 113) 5327 6471 7598
    (span_join9 (testBlock9 165 113) 5327 5899 6471
    (span_join9 (testBlock9 165 113) 5327 5587 5899
    (span_join9 (testBlock9 165 113) 5327 5431 5587
    (span_join9 (testBlock9 165 113) 5327 5379 5431
    (span_checked9 (testBlock9 165 113) 5327 52 cc165at5327)
    (span_checked9 (testBlock9 165 113) 5379 52 cc165at5379))
    (span_join9 (testBlock9 165 113) 5431 5483 5587
    (span_checked9 (testBlock9 165 113) 5431 52 cc165at5431)
    (span_join9 (testBlock9 165 113) 5483 5535 5587
    (span_checked9 (testBlock9 165 113) 5483 52 cc165at5483)
    (span_checked9 (testBlock9 165 113) 5535 52 cc165at5535))))
    (span_join9 (testBlock9 165 113) 5587 5743 5899
    (span_join9 (testBlock9 165 113) 5587 5639 5743
    (span_checked9 (testBlock9 165 113) 5587 52 cc165at5587)
    (span_join9 (testBlock9 165 113) 5639 5691 5743
    (span_checked9 (testBlock9 165 113) 5639 52 cc165at5639)
    (span_checked9 (testBlock9 165 113) 5691 52 cc165at5691)))
    (span_join9 (testBlock9 165 113) 5743 5795 5899
    (span_checked9 (testBlock9 165 113) 5743 52 cc165at5743)
    (span_join9 (testBlock9 165 113) 5795 5847 5899
    (span_checked9 (testBlock9 165 113) 5795 52 cc165at5795)
    (span_checked9 (testBlock9 165 113) 5847 52 cc165at5847)))))
    (span_join9 (testBlock9 165 113) 5899 6159 6471
    (span_join9 (testBlock9 165 113) 5899 6003 6159
    (span_join9 (testBlock9 165 113) 5899 5951 6003
    (span_checked9 (testBlock9 165 113) 5899 52 cc165at5899)
    (span_checked9 (testBlock9 165 113) 5951 52 cc165at5951))
    (span_join9 (testBlock9 165 113) 6003 6055 6159
    (span_checked9 (testBlock9 165 113) 6003 52 cc165at6003)
    (span_join9 (testBlock9 165 113) 6055 6107 6159
    (span_checked9 (testBlock9 165 113) 6055 52 cc165at6055)
    (span_checked9 (testBlock9 165 113) 6107 52 cc165at6107))))
    (span_join9 (testBlock9 165 113) 6159 6315 6471
    (span_join9 (testBlock9 165 113) 6159 6211 6315
    (span_checked9 (testBlock9 165 113) 6159 52 cc165at6159)
    (span_join9 (testBlock9 165 113) 6211 6263 6315
    (span_checked9 (testBlock9 165 113) 6211 52 cc165at6211)
    (span_checked9 (testBlock9 165 113) 6263 52 cc165at6263)))
    (span_join9 (testBlock9 165 113) 6315 6367 6471
    (span_checked9 (testBlock9 165 113) 6315 52 cc165at6315)
    (span_join9 (testBlock9 165 113) 6367 6419 6471
    (span_checked9 (testBlock9 165 113) 6367 52 cc165at6367)
    (span_checked9 (testBlock9 165 113) 6419 52 cc165at6419))))))
    (span_join9 (testBlock9 165 113) 6471 7043 7598
    (span_join9 (testBlock9 165 113) 6471 6731 7043
    (span_join9 (testBlock9 165 113) 6471 6575 6731
    (span_join9 (testBlock9 165 113) 6471 6523 6575
    (span_checked9 (testBlock9 165 113) 6471 52 cc165at6471)
    (span_checked9 (testBlock9 165 113) 6523 52 cc165at6523))
    (span_join9 (testBlock9 165 113) 6575 6627 6731
    (span_checked9 (testBlock9 165 113) 6575 52 cc165at6575)
    (span_join9 (testBlock9 165 113) 6627 6679 6731
    (span_checked9 (testBlock9 165 113) 6627 52 cc165at6627)
    (span_checked9 (testBlock9 165 113) 6679 52 cc165at6679))))
    (span_join9 (testBlock9 165 113) 6731 6887 7043
    (span_join9 (testBlock9 165 113) 6731 6783 6887
    (span_checked9 (testBlock9 165 113) 6731 52 cc165at6731)
    (span_join9 (testBlock9 165 113) 6783 6835 6887
    (span_checked9 (testBlock9 165 113) 6783 52 cc165at6783)
    (span_checked9 (testBlock9 165 113) 6835 52 cc165at6835)))
    (span_join9 (testBlock9 165 113) 6887 6939 7043
    (span_checked9 (testBlock9 165 113) 6887 52 cc165at6887)
    (span_join9 (testBlock9 165 113) 6939 6991 7043
    (span_checked9 (testBlock9 165 113) 6939 52 cc165at6939)
    (span_checked9 (testBlock9 165 113) 6991 52 cc165at6991)))))
    (span_join9 (testBlock9 165 113) 7043 7303 7598
    (span_join9 (testBlock9 165 113) 7043 7147 7303
    (span_join9 (testBlock9 165 113) 7043 7095 7147
    (span_checked9 (testBlock9 165 113) 7043 52 cc165at7043)
    (span_checked9 (testBlock9 165 113) 7095 52 cc165at7095))
    (span_join9 (testBlock9 165 113) 7147 7199 7303
    (span_checked9 (testBlock9 165 113) 7147 52 cc165at7147)
    (span_join9 (testBlock9 165 113) 7199 7251 7303
    (span_checked9 (testBlock9 165 113) 7199 52 cc165at7199)
    (span_checked9 (testBlock9 165 113) 7251 52 cc165at7251))))
    (span_join9 (testBlock9 165 113) 7303 7459 7598
    (span_join9 (testBlock9 165 113) 7303 7355 7459
    (span_checked9 (testBlock9 165 113) 7303 52 cc165at7303)
    (span_join9 (testBlock9 165 113) 7355 7407 7459
    (span_checked9 (testBlock9 165 113) 7355 52 cc165at7355)
    (span_checked9 (testBlock9 165 113) 7407 52 cc165at7407)))
    (span_join9 (testBlock9 165 113) 7459 7511 7598
    (span_checked9 (testBlock9 165 113) 7459 52 cc165at7459)
    (span_join9 (testBlock9 165 113) 7511 7563 7598
    (span_checked9 (testBlock9 165 113) 7511 52 cc165at7511)
    (span_checked9 (testBlock9 165 113) 7563 35 cc165at7563))))))))

theorem run130through165 : Span9 layer9 130 166 :=
  (span_join9 layer9 130 148 166
    (span_join9 layer9 130 139 148
    (span_join9 layer9 130 134 139
    (span_join9 layer9 130 132 134
    (span_join9 layer9 130 131 132
    linecert130
    (span_checked9 layer9 131 1 verified131))
    (span_join9 layer9 132 133 134
    (span_checked9 layer9 132 1 verified132)
    (span_checked9 layer9 133 1 verified133)))
    (span_join9 layer9 134 136 139
    (span_join9 layer9 134 135 136
    (span_checked9 layer9 134 1 verified134)
    (span_checked9 layer9 135 1 verified135))
    (span_join9 layer9 136 137 139
    (span_checked9 layer9 136 1 verified136)
    (span_join9 layer9 137 138 139
    (span_checked9 layer9 137 1 verified137)
    (span_checked9 layer9 138 1 verified138)))))
    (span_join9 layer9 139 143 148
    (span_join9 layer9 139 141 143
    (span_join9 layer9 139 140 141
    (span_checked9 layer9 139 1 verified139)
    (span_checked9 layer9 140 1 verified140))
    (span_join9 layer9 141 142 143
    linecert141
    (span_checked9 layer9 142 1 verified142)))
    (span_join9 layer9 143 145 148
    (span_join9 layer9 143 144 145
    (span_checked9 layer9 143 1 verified143)
    (span_checked9 layer9 144 1 verified144))
    (span_join9 layer9 145 146 148
    (span_checked9 layer9 145 1 verified145)
    (span_join9 layer9 146 147 148
    linecert146
    linecert147)))))
    (span_join9 layer9 148 157 166
    (span_join9 layer9 148 152 157
    (span_join9 layer9 148 150 152
    (span_join9 layer9 148 149 150
    (span_checked9 layer9 148 1 verified148)
    linecert149)
    (span_join9 layer9 150 151 152
    linecert150
    (span_checked9 layer9 151 1 verified151)))
    (span_join9 layer9 152 154 157
    (span_join9 layer9 152 153 154
    (span_checked9 layer9 152 1 verified152)
    (span_checked9 layer9 153 1 verified153))
    (span_join9 layer9 154 155 157
    (span_checked9 layer9 154 1 verified154)
    (span_join9 layer9 155 156 157
    linecert155
    linecert156))))
    (span_join9 layer9 157 161 166
    (span_join9 layer9 157 159 161
    (span_join9 layer9 157 158 159
    (span_checked9 layer9 157 1 verified157)
    linecert158)
    (span_join9 layer9 159 160 161
    linecert159
    (span_checked9 layer9 160 1 verified160)))
    (span_join9 layer9 161 163 166
    (span_join9 layer9 161 162 163
    (span_checked9 layer9 161 1 verified161)
    (span_checked9 layer9 162 1 verified162))
    (span_join9 layer9 163 164 166
    linecert163
    (span_join9 layer9 164 165 166
    linecert164
    linecert165))))))

theorem run166through260 : Span9 layer9 166 261 :=
  (span_join9 layer9 166 214 261
    (span_join9 layer9 166 190 214
    (span_join9 layer9 166 178 190
    (span_join9 layer9 166 170 178
    (span_checked9 layer9 166 4 verified166)
    (span_join9 layer9 170 174 178
    (span_checked9 layer9 170 4 verified170)
    (span_checked9 layer9 174 4 verified174)))
    (span_join9 layer9 178 182 190
    (span_checked9 layer9 178 4 verified178)
    (span_join9 layer9 182 186 190
    (span_checked9 layer9 182 4 verified182)
    (span_checked9 layer9 186 4 verified186))))
    (span_join9 layer9 190 202 214
    (span_join9 layer9 190 194 202
    (span_checked9 layer9 190 4 verified190)
    (span_join9 layer9 194 198 202
    (span_checked9 layer9 194 4 verified194)
    (span_checked9 layer9 198 4 verified198)))
    (span_join9 layer9 202 206 214
    (span_checked9 layer9 202 4 verified202)
    (span_join9 layer9 206 210 214
    (span_checked9 layer9 206 4 verified206)
    (span_checked9 layer9 210 4 verified210)))))
    (span_join9 layer9 214 238 261
    (span_join9 layer9 214 226 238
    (span_join9 layer9 214 218 226
    (span_checked9 layer9 214 4 verified214)
    (span_join9 layer9 218 222 226
    (span_checked9 layer9 218 4 verified218)
    (span_checked9 layer9 222 4 verified222)))
    (span_join9 layer9 226 230 238
    (span_checked9 layer9 226 4 verified226)
    (span_join9 layer9 230 234 238
    (span_checked9 layer9 230 4 verified230)
    (span_checked9 layer9 234 4 verified234))))
    (span_join9 layer9 238 250 261
    (span_join9 layer9 238 242 250
    (span_checked9 layer9 238 4 verified238)
    (span_join9 layer9 242 246 250
    (span_checked9 layer9 242 4 verified242)
    (span_checked9 layer9 246 4 verified246)))
    (span_join9 layer9 250 254 261
    (span_checked9 layer9 250 4 verified250)
    (span_join9 layer9 254 258 261
    (span_checked9 layer9 254 4 verified254)
    (span_checked9 layer9 258 3 verified258))))))

theorem run261through411 : Span9 layer9 261 412 :=
  (span_join9 layer9 261 333 412
    (span_join9 layer9 261 297 333
    (span_join9 layer9 261 279 297
    (span_join9 layer9 261 270 279
    (span_checked9 layer9 261 9 verified261)
    (span_checked9 layer9 270 9 verified270))
    (span_join9 layer9 279 288 297
    (span_checked9 layer9 279 9 verified279)
    (span_checked9 layer9 288 9 verified288)))
    (span_join9 layer9 297 315 333
    (span_join9 layer9 297 306 315
    (span_checked9 layer9 297 9 verified297)
    (span_checked9 layer9 306 9 verified306))
    (span_join9 layer9 315 324 333
    (span_checked9 layer9 315 9 verified315)
    (span_checked9 layer9 324 9 verified324))))
    (span_join9 layer9 333 369 412
    (span_join9 layer9 333 351 369
    (span_join9 layer9 333 342 351
    (span_checked9 layer9 333 9 verified333)
    (span_checked9 layer9 342 9 verified342))
    (span_join9 layer9 351 360 369
    (span_checked9 layer9 351 9 verified351)
    (span_checked9 layer9 360 9 verified360)))
    (span_join9 layer9 369 387 412
    (span_join9 layer9 369 378 387
    (span_checked9 layer9 369 9 verified369)
    (span_checked9 layer9 378 9 verified378))
    (span_join9 layer9 387 396 412
    (span_checked9 layer9 387 9 verified387)
    (span_join9 layer9 396 405 412
    (span_checked9 layer9 396 9 verified396)
    (span_checked9 layer9 405 7 verified405))))))

theorem run412through617 : Span9 layer9 412 618 :=
  (span_join9 layer9 412 514 618
    (span_join9 layer9 412 460 514
    (span_join9 layer9 412 436 460
    (span_join9 layer9 412 424 436
    (span_join9 layer9 412 418 424
    (span_checked9 layer9 412 6 verified412)
    (span_checked9 layer9 418 6 verified418))
    (span_join9 layer9 424 430 436
    (span_checked9 layer9 424 6 verified424)
    (span_checked9 layer9 430 6 verified430)))
    (span_join9 layer9 436 448 460
    (span_join9 layer9 436 442 448
    (span_checked9 layer9 436 6 verified436)
    (span_checked9 layer9 442 6 verified442))
    (span_join9 layer9 448 454 460
    (span_checked9 layer9 448 6 verified448)
    (span_checked9 layer9 454 6 verified454))))
    (span_join9 layer9 460 484 514
    (span_join9 layer9 460 472 484
    (span_join9 layer9 460 466 472
    (span_checked9 layer9 460 6 verified460)
    (span_checked9 layer9 466 6 verified466))
    (span_join9 layer9 472 478 484
    (span_checked9 layer9 472 6 verified472)
    (span_checked9 layer9 478 6 verified478)))
    (span_join9 layer9 484 496 514
    (span_join9 layer9 484 490 496
    (span_checked9 layer9 484 6 verified484)
    (span_checked9 layer9 490 6 verified490))
    (span_join9 layer9 496 502 514
    (span_checked9 layer9 496 6 verified496)
    (span_join9 layer9 502 508 514
    (span_checked9 layer9 502 6 verified502)
    (span_checked9 layer9 508 6 verified508))))))
    (span_join9 layer9 514 568 618
    (span_join9 layer9 514 538 568
    (span_join9 layer9 514 526 538
    (span_join9 layer9 514 520 526
    (span_checked9 layer9 514 6 verified514)
    (span_checked9 layer9 520 6 verified520))
    (span_join9 layer9 526 532 538
    (span_checked9 layer9 526 6 verified526)
    (span_checked9 layer9 532 6 verified532)))
    (span_join9 layer9 538 550 568
    (span_join9 layer9 538 544 550
    (span_checked9 layer9 538 6 verified538)
    (span_checked9 layer9 544 6 verified544))
    (span_join9 layer9 550 556 568
    (span_checked9 layer9 550 6 verified550)
    (span_join9 layer9 556 562 568
    (span_checked9 layer9 556 6 verified556)
    (span_checked9 layer9 562 6 verified562)))))
    (span_join9 layer9 568 592 618
    (span_join9 layer9 568 580 592
    (span_join9 layer9 568 574 580
    (span_checked9 layer9 568 6 verified568)
    (span_checked9 layer9 574 6 verified574))
    (span_join9 layer9 580 586 592
    (span_checked9 layer9 580 6 verified580)
    (span_checked9 layer9 586 6 verified586)))
    (span_join9 layer9 592 604 618
    (span_join9 layer9 592 598 604
    (span_checked9 layer9 592 6 verified592)
    (span_checked9 layer9 598 6 verified598))
    (span_join9 layer9 604 610 618
    (span_checked9 layer9 604 6 verified604)
    (span_join9 layer9 610 616 618
    (span_checked9 layer9 610 6 verified610)
    (span_checked9 layer9 616 2 verified616)))))))

theorem full_span9 : Span9 layer9 25 618 :=
  (span_join9 layer9 25 130 618
    (span_join9 layer9 25 61 130
    run25through60
    (span_join9 layer9 61 100 130
    run61through99
    run100through129))
    (span_join9 layer9 130 261 618
    (span_join9 layer9 130 166 261
    run130through165
    run166through260)
    (span_join9 layer9 261 412 618
    run261through411
    run412through617)))

/-- For every k, and without any bound on the primes, the ordering
2,2,1,1 is impossible. This does not exclude the other five orders. -/
theorem all_2211_9 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y^2*z*w)) ≠ (σ 1 (2^k*(x^2*y^2*z*w)) : ℤ) :=
  finish2211_9 full_span9 hx hy hz hw ox oy oz ow hxy hyz hzw

/-- Thus in the six-factor shape, at least one linear prime has
to lie below at least one of the squared primes. -/
theorem must_interlace9 {k p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hpq : p≠q) (hrs : r≠s) (hpr : p≠r) (hps : p≠s) (hqr : q≠r) (hqs : q≠s)
    (ha : a (2^k*(p^2*q^2*r*s)) = (σ 1 (2^k*(p^2*q^2*r*s)) : ℤ)) :
    min r s < max p q := by
  by_contra! hn
  rcases lt_or_gt_of_ne hpq with h|h <;> rcases lt_or_gt_of_ne hrs with g|g
  · exact all_2211_9 hp hq hr hs op oq orr os h (by omega) g ha
  · rw [mul_right_comm (p^2*q^2) r s] at ha
    exact all_2211_9 hp hq hs hr op oq os orr h (by omega) g ha
  · rw [mul_comm (p^2) (q^2)] at ha
    exact all_2211_9 hq hp hr hs oq op orr os h (by omega) g ha
  · rw [mul_right_comm (p^2*q^2) r s,mul_comm (p^2) (q^2)] at ha
    exact all_2211_9 hq hp hs hr oq op os orr h (by omega) g ha

theorem six_interlace9 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
      p≠q ∧ r≠s ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧
      r%4 = 1 ∧ s%4 = 1 ∧ min r s < max p q ∧ m=p^2*q^2*r*s := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,he⟩ :=
    six_shape5 k hm hm1 ha h6
  rw [he] at ha
  exact ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,
    must_interlace9 hp hq hr hs op oq orr os hpq hrs hpr hps hqr hqs ha,he⟩
#print axioms linecert25
#print axioms linecert54
#print axioms linecert60
#print axioms run25through60
#print axioms linecert86
#print axioms linecert89
#print axioms run61through99
#print axioms linecert103
#print axioms linecert106
#print axioms linecert115
#print axioms linecert121
#print axioms linecert129
#print axioms run100through129
#print axioms linecert130
#print axioms linecert141
#print axioms linecert146
#print axioms linecert147
#print axioms linecert149
#print axioms linecert150
#print axioms linecert155
#print axioms linecert156
#print axioms linecert158
#print axioms linecert159
#print axioms linecert163
#print axioms linecert164
#print axioms linecert165
#print axioms run130through165
#print axioms run166through260
#print axioms run261through411
#print axioms run412through617
#print axioms full_span9
#print axioms all_2211_9
#print axioms must_interlace9
#print axioms six_interlace9
end OeisA245212
