import A245212R9All
import A245212R10Verify
import A245212R10Split
import A245212R10Join
import A245212R10Dual
import A245212R10Monotone
import A245212R10Shape
import A245212R10Bridge
import A245212R10Gates
import A245212R10Fast13
import A245212R10Low26
import A245212R10Low27
import A245212R10Low41
import A245212R10Low51
import A245212R10Low57
import A245212R10Low58
import A245212R10Fast71
import A245212R10High83
import A245212R10High120
import A245212R10High166
import A245212R10High277
import A245212R10High414

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem lowLayer13 : Span9 layer10 13 14 :=
  spanLayer10 13 13 (by decide +kernel)
  (span_checked9 (testX10 13) 0 13 proof13item0)

theorem lowLayer14 : Span9 layer10 14 15 :=
  spanLayer10 14 14 (by decide +kernel)
  (span_checked9 (testX10 14) 0 14 proof13item1)

theorem lowLayer15 : Span9 layer10 15 16 :=
  spanLayer10 15 15 (by decide +kernel)
  (span_checked9 (testX10 15) 0 15 proof13item2)

theorem lowLayer16 : Span9 layer10 16 17 :=
  spanLayer10 16 16 (by decide +kernel)
  (span_checked9 (testX10 16) 0 16 proof13item3)

theorem lowLayer17 : Span9 layer10 17 18 :=
  spanLayer10 17 17 (by decide +kernel)
  (span_checked9 (testX10 17) 0 17 proof13item4)

theorem lowLayer18 : Span9 layer10 18 19 :=
  spanLayer10 18 18 (by decide +kernel)
  (span_checked9 (testX10 18) 0 18 proof13item5)

theorem lowLayer19 : Span9 layer10 19 20 :=
  spanLayer10 19 19 (by decide +kernel)
  (span_checked9 (testX10 19) 0 19 proof13item6)

theorem lowLayer20 : Span9 layer10 20 21 :=
  spanLayer10 20 20 (by decide +kernel)
  (span_checked9 (testX10 20) 0 20 proof13item7)

theorem lowLayer21 : Span9 layer10 21 22 :=
  spanLayer10 21 21 (by decide +kernel)
  (span_join9 (testX10 21) 0 3 21
    (span_checked9 (testX10 21) 0 3 proof13item8)
    (span_checked9 (testX10 21) 3 18 proof13item9))

theorem lowLayer22 : Span9 layer10 22 23 :=
  spanLayer10 22 22 (by decide +kernel)
  (span_join9 (testX10 22) 0 3 22
    (span_checked9 (testX10 22) 0 3 proof13item10)
    (span_checked9 (testX10 22) 3 19 proof13item11))

theorem lowLayer23 : Span9 layer10 23 24 :=
  spanLayer10 23 23 (by decide +kernel)
  (span_join9 (testX10 23) 0 2 23
    (span_checked9 (testX10 23) 0 2 proof13item12)
    (span_join9 (testX10 23) 2 3 23
    (spanXofY10 23 2 13 62 217 (by decide +kernel)
  (span_join9 (testY10 23 13) 62 96 279
    (span_checked9 (testY10 23 13) 62 34 proof13item13)
    (span_checked9 (testY10 23 13) 96 183 proof13item14)))
    (span_checked9 (testX10 23) 3 20 proof13item15)))

theorem lowLayer24 : Span9 layer10 24 25 :=
  spanLayer10 24 24 (by decide +kernel)
  (span_join9 (testX10 24) 0 2 24
    (span_checked9 (testX10 24) 0 2 proof13item16)
    (span_join9 (testX10 24) 2 3 24
    (spanXofY10 24 2 13 93 329 (by decide +kernel)
  (span_join9 (testY10 24 13) 93 111 422
    (span_join9 (testY10 24 13) 93 96 111
    (span_checked9 (testY10 24 13) 93 3 proof13item17)
    (span_checked9 (testY10 24 13) 96 15 proof13item18))
    (span_join9 (testY10 24 13) 111 156 422
    (span_checked9 (testY10 24 13) 111 45 proof13item19)
    (span_checked9 (testY10 24 13) 156 266 proof13item20))))
    (span_checked9 (testX10 24) 3 21 proof13item21)))

theorem lowLayer25 : Span9 layer10 25 26 :=
  spanLayer10 25 25 (by decide +kernel)
  (span_join9 (testX10 25) 0 2 25
    (span_checked9 (testX10 25) 0 2 proof13item22)
    (span_join9 (testX10 25) 2 3 25
    (spanXofY10 25 2 13 177 621 (by decide +kernel)
  (span_join9 (testY10 25 13) 177 191 798
    (span_join9 (testY10 25 13) 177 180 191
    (span_join9 (testY10 25 13) 177 179 180
    (span_checked9 (testY10 25 13) 177 2 proof13item23)
    (spanYofT10 25 13 179 359 14424 28822 (by decide +kernel)
  (combineRun10 25 13 359 14424 28822 44 (by decide)
   (combineRun10 25 13 359 14424 14411 43 (by decide)
   (combineRun10 25 13 359 14424 7205 42 (by decide)
   proof13item24
   proof13item25)
   proof13item26)
   proof13item27)))
    (span_join9 (testY10 25 13) 180 186 191
    (span_checked9 (testY10 25 13) 180 6 proof13item28)
    (span_checked9 (testY10 25 13) 186 5 proof13item29)))
    (span_join9 (testY10 25 13) 191 231 798
    (span_join9 (testY10 25 13) 191 204 231
    (span_checked9 (testY10 25 13) 191 13 proof13item30)
    (span_checked9 (testY10 25 13) 204 27 proof13item31))
    (span_join9 (testY10 25 13) 231 315 798
    (span_checked9 (testY10 25 13) 231 84 proof13item32)
    (span_join9 (testY10 25 13) 315 696 798
    (span_checked9 (testY10 25 13) 315 381 proof13item33)
    (span_checked9 (testY10 25 13) 696 102 proof13item34))))))
    (span_checked9 (testX10 25) 3 22 proof13item35)))

theorem lowLayer26 : Span9 layer10 26 27 :=
  spanLayer10 26 26 (by decide +kernel)
  (span_join9 (testX10 26) 0 2 26
    (span_checked9 (testX10 26) 0 2 proof26item0)
    (span_join9 (testX10 26) 2 3 26
    (spanXofY10 26 2 13 1014 3550 (by decide +kernel)
  (span_join9 (testY10 26 13) 1014 1211 4564
    (span_join9 (testY10 26 13) 1014 1106 1211
    (span_join9 (testY10 26 13) 1014 1057 1106
    (span_join9 (testY10 26 13) 1014 1040 1057
    (span_join9 (testY10 26 13) 1014 1027 1040
    (span_join9 (testY10 26 13) 1014 1020 1027
    (span_join9 (testY10 26 13) 1014 1019 1020
    (span_checked9 (testY10 26 13) 1014 5 proof26item1)
    (spanYofT10 26 13 1019 2039 206912 413468 (by decide +kernel)
  (combineRun10 26 13 2039 206912 413468 44 (by decide)
   (combineRun10 26 13 2039 206912 206734 43 (by decide)
   (combineRun10 26 13 2039 206912 103367 42 (by decide)
   (combineRun10 26 13 2039 206912 51683 41 (by decide)
   (combineRun10 26 13 2039 206912 25841 40 (by decide)
   (combineRun10 26 13 2039 206912 12920 39 (by decide)
   (combineRun10 26 13 2039 206912 6460 38 (by decide)
   proof26item2
   proof26item3)
   (combineRun10 26 13 2039 213372 6460 38 (by decide)
   proof26item4
   proof26item5))
   (combineRun10 26 13 2039 219832 12921 39 (by decide)
   (combineRun10 26 13 2039 219832 6460 38 (by decide)
   proof26item6
   proof26item7)
   (combineRun10 26 13 2039 226292 6461 38 (by decide)
   proof26item8
   proof26item9)))
   (combineRun10 26 13 2039 232753 25842 40 (by decide)
   (combineRun10 26 13 2039 232753 12921 39 (by decide)
   (combineRun10 26 13 2039 232753 6460 38 (by decide)
   proof26item10
   proof26item11)
   (combineRun10 26 13 2039 239213 6461 38 (by decide)
   proof26item12
   proof26item13))
   (combineRun10 26 13 2039 245674 12921 39 (by decide)
   (combineRun10 26 13 2039 245674 6460 38 (by decide)
   proof26item14
   proof26item15)
   (combineRun10 26 13 2039 252134 6461 38 (by decide)
   proof26item16
   proof26item17))))
   (combineRun10 26 13 2039 258595 51684 41 (by decide)
   (combineRun10 26 13 2039 258595 25842 40 (by decide)
   (combineRun10 26 13 2039 258595 12921 39 (by decide)
   (combineRun10 26 13 2039 258595 6460 38 (by decide)
   proof26item18
   proof26item19)
   (combineRun10 26 13 2039 265055 6461 38 (by decide)
   proof26item20
   proof26item21))
   (combineRun10 26 13 2039 271516 12921 39 (by decide)
   (combineRun10 26 13 2039 271516 6460 38 (by decide)
   proof26item22
   proof26item23)
   (combineRun10 26 13 2039 277976 6461 38 (by decide)
   proof26item24
   proof26item25)))
   (combineRun10 26 13 2039 284437 25842 40 (by decide)
   (combineRun10 26 13 2039 284437 12921 39 (by decide)
   (combineRun10 26 13 2039 284437 6460 38 (by decide)
   proof26item26
   proof26item27)
   (combineRun10 26 13 2039 290897 6461 38 (by decide)
   proof26item28
   proof26item29))
   (combineRun10 26 13 2039 297358 12921 39 (by decide)
   (combineRun10 26 13 2039 297358 6460 38 (by decide)
   proof26item30
   proof26item31)
   (combineRun10 26 13 2039 303818 6461 38 (by decide)
   proof26item32
   proof26item33)))))
   (combineRun10 26 13 2039 310279 103367 42 (by decide)
   (combineRun10 26 13 2039 310279 51683 41 (by decide)
   (combineRun10 26 13 2039 310279 25841 40 (by decide)
   (combineRun10 26 13 2039 310279 12920 39 (by decide)
   (combineRun10 26 13 2039 310279 6460 38 (by decide)
   proof26item34
   proof26item35)
   (combineRun10 26 13 2039 316739 6460 38 (by decide)
   proof26item36
   proof26item37))
   (combineRun10 26 13 2039 323199 12921 39 (by decide)
   (combineRun10 26 13 2039 323199 6460 38 (by decide)
   proof26item38
   proof26item39)
   (combineRun10 26 13 2039 329659 6461 38 (by decide)
   proof26item40
   proof26item41)))
   (combineRun10 26 13 2039 336120 25842 40 (by decide)
   (combineRun10 26 13 2039 336120 12921 39 (by decide)
   (combineRun10 26 13 2039 336120 6460 38 (by decide)
   proof26item42
   proof26item43)
   (combineRun10 26 13 2039 342580 6461 38 (by decide)
   proof26item44
   proof26item45))
   (combineRun10 26 13 2039 349041 12921 39 (by decide)
   (combineRun10 26 13 2039 349041 6460 38 (by decide)
   proof26item46
   proof26item47)
   (combineRun10 26 13 2039 355501 6461 38 (by decide)
   proof26item48
   proof26item49))))
   proof26item50))
   proof26item51)))
    (span_join9 (testY10 26 13) 1020 1026 1027
    (span_checked9 (testY10 26 13) 1020 6 proof26item52)
    (spanYofT10 26 13 1026 2053 86784 173418 (by decide +kernel)
  (combineRun10 26 13 2053 86784 173418 44 (by decide)
   (combineRun10 26 13 2053 86784 86709 43 (by decide)
   (combineRun10 26 13 2053 86784 43354 42 (by decide)
   (combineRun10 26 13 2053 86784 21677 41 (by decide)
   (combineRun10 26 13 2053 86784 10838 40 (by decide)
   proof26item53
   proof26item54)
   (combineRun10 26 13 2053 97622 10839 40 (by decide)
   proof26item55
   proof26item56))
   (combineRun10 26 13 2053 108461 21677 41 (by decide)
   (combineRun10 26 13 2053 108461 10838 40 (by decide)
   proof26item57
   proof26item58)
   (combineRun10 26 13 2053 119299 10839 40 (by decide)
   proof26item59
   proof26item60)))
   (combineRun10 26 13 2053 130138 43355 42 (by decide)
   (combineRun10 26 13 2053 130138 21677 41 (by decide)
   (combineRun10 26 13 2053 130138 10838 40 (by decide)
   proof26item61
   proof26item62)
   (combineRun10 26 13 2053 140976 10839 40 (by decide)
   proof26item63
   proof26item64))
   proof26item65))
   proof26item66))))
    (span_join9 (testY10 26 13) 1027 1032 1040
    (span_join9 (testY10 26 13) 1027 1031 1032
    (span_checked9 (testY10 26 13) 1027 4 proof26item67)
    (spanYofT10 26 13 1031 2063 61554 123003 (by decide +kernel)
  (combineRun10 26 13 2063 61554 123003 44 (by decide)
   (combineRun10 26 13 2063 61554 61501 43 (by decide)
   (combineRun10 26 13 2063 61554 30750 42 (by decide)
   (combineRun10 26 13 2063 61554 15375 41 (by decide)
   (combineRun10 26 13 2063 61554 7687 40 (by decide)
   proof26item68
   proof26item69)
   (combineRun10 26 13 2063 69241 7688 40 (by decide)
   proof26item70
   proof26item71))
   (combineRun10 26 13 2063 76929 15375 41 (by decide)
   (combineRun10 26 13 2063 76929 7687 40 (by decide)
   proof26item72
   proof26item73)
   (combineRun10 26 13 2063 84616 7688 40 (by decide)
   proof26item74
   proof26item75)))
   (combineRun10 26 13 2063 92304 30751 42 (by decide)
   (combineRun10 26 13 2063 92304 15375 41 (by decide)
   (combineRun10 26 13 2063 92304 7687 40 (by decide)
   proof26item76
   proof26item77)
   (combineRun10 26 13 2063 99991 7688 40 (by decide)
   proof26item78
   proof26item79))
   proof26item80))
   proof26item81)))
    (span_join9 (testY10 26 13) 1032 1034 1040
    (span_checked9 (testY10 26 13) 1032 2 proof26item82)
    (span_join9 (testY10 26 13) 1034 1035 1040
    (spanYofT10 26 13 1034 2069 52472 104855 (by decide +kernel)
  (combineRun10 26 13 2069 52472 104855 44 (by decide)
   (combineRun10 26 13 2069 52472 52427 43 (by decide)
   (combineRun10 26 13 2069 52472 26213 42 (by decide)
   (combineRun10 26 13 2069 52472 13106 41 (by decide)
   (combineRun10 26 13 2069 52472 6553 40 (by decide)
   proof26item83
   proof26item84)
   (combineRun10 26 13 2069 59025 6553 40 (by decide)
   proof26item85
   proof26item86))
   (combineRun10 26 13 2069 65578 13107 41 (by decide)
   (combineRun10 26 13 2069 65578 6553 40 (by decide)
   proof26item87
   proof26item88)
   (combineRun10 26 13 2069 72131 6554 40 (by decide)
   proof26item89
   proof26item90)))
   (combineRun10 26 13 2069 78685 26214 42 (by decide)
   (combineRun10 26 13 2069 78685 13107 41 (by decide)
   (combineRun10 26 13 2069 78685 6553 40 (by decide)
   proof26item91
   proof26item92)
   (combineRun10 26 13 2069 85238 6554 40 (by decide)
   proof26item93
   proof26item94))
   proof26item95))
   proof26item96))
    (span_checked9 (testY10 26 13) 1035 5 proof26item97)))))
    (span_join9 (testY10 26 13) 1040 1045 1057
    (span_join9 (testY10 26 13) 1040 1042 1045
    (span_join9 (testY10 26 13) 1040 1041 1042
    (spanYofT10 26 13 1040 2081 40596 81124 (by decide +kernel)
  (combineRun10 26 13 2081 40596 81124 44 (by decide)
   (combineRun10 26 13 2081 40596 40562 43 (by decide)
   (combineRun10 26 13 2081 40596 20281 42 (by decide)
   (combineRun10 26 13 2081 40596 10140 41 (by decide)
   proof26item98
   proof26item99)
   (combineRun10 26 13 2081 50736 10141 41 (by decide)
   proof26item100
   proof26item101))
   (combineRun10 26 13 2081 60877 20281 42 (by decide)
   (combineRun10 26 13 2081 60877 10140 41 (by decide)
   proof26item102
   proof26item103)
   proof26item104))
   proof26item105))
    (spanYofT10 26 13 1041 2083 39130 78194 (by decide +kernel)
  (combineRun10 26 13 2083 39130 78194 44 (by decide)
   (combineRun10 26 13 2083 39130 39097 43 (by decide)
   (combineRun10 26 13 2083 39130 19548 42 (by decide)
   (combineRun10 26 13 2083 39130 9774 41 (by decide)
   proof26item106
   proof26item107)
   (combineRun10 26 13 2083 48904 9774 41 (by decide)
   proof26item108
   proof26item109))
   (combineRun10 26 13 2083 58678 19549 42 (by decide)
   (combineRun10 26 13 2083 58678 9774 41 (by decide)
   proof26item110
   proof26item111)
   proof26item112))
   proof26item113)))
    (span_join9 (testY10 26 13) 1042 1043 1045
    (span_checked9 (testY10 26 13) 1042 1 proof26item114)
    (span_join9 (testY10 26 13) 1043 1044 1045
    (spanYofT10 26 13 1043 2087 36501 72941 (by decide +kernel)
  (combineRun10 26 13 2087 36501 72941 44 (by decide)
   (combineRun10 26 13 2087 36501 36470 43 (by decide)
   (combineRun10 26 13 2087 36501 18235 42 (by decide)
   (combineRun10 26 13 2087 36501 9117 41 (by decide)
   proof26item115
   proof26item116)
   (combineRun10 26 13 2087 45618 9118 41 (by decide)
   proof26item117
   proof26item118))
   (combineRun10 26 13 2087 54736 18235 42 (by decide)
   (combineRun10 26 13 2087 54736 9117 41 (by decide)
   proof26item119
   proof26item120)
   proof26item121))
   proof26item122))
    (spanYofT10 26 13 1044 2089 35318 70577 (by decide +kernel)
  (combineRun10 26 13 2089 35318 70577 44 (by decide)
   (combineRun10 26 13 2089 35318 35288 43 (by decide)
   (combineRun10 26 13 2089 35318 17644 42 (by decide)
   (combineRun10 26 13 2089 35318 8822 41 (by decide)
   proof26item123
   proof26item124)
   (combineRun10 26 13 2089 44140 8822 41 (by decide)
   proof26item125
   proof26item126))
   (combineRun10 26 13 2089 52962 17644 42 (by decide)
   (combineRun10 26 13 2089 52962 8822 41 (by decide)
   proof26item127
   proof26item128)
   proof26item129))
   proof26item130)))))
    (span_join9 (testY10 26 13) 1045 1050 1057
    (span_join9 (testY10 26 13) 1045 1049 1050
    (span_checked9 (testY10 26 13) 1045 4 proof26item131)
    (spanYofT10 26 13 1049 2099 30418 60783 (by decide +kernel)
  (combineRun10 26 13 2099 30418 60783 44 (by decide)
   (combineRun10 26 13 2099 30418 30391 43 (by decide)
   (combineRun10 26 13 2099 30418 15195 42 (by decide)
   (combineRun10 26 13 2099 30418 7597 41 (by decide)
   proof26item132
   proof26item133)
   (combineRun10 26 13 2099 38015 7598 41 (by decide)
   proof26item134
   proof26item135))
   (combineRun10 26 13 2099 45613 15196 42 (by decide)
   (combineRun10 26 13 2099 45613 7598 41 (by decide)
   proof26item136
   proof26item137)
   proof26item138))
   proof26item139)))
    (span_join9 (testY10 26 13) 1050 1055 1057
    (span_checked9 (testY10 26 13) 1050 5 proof26item140)
    (span_join9 (testY10 26 13) 1055 1056 1057
    (spanYofT10 26 13 1055 2111 26114 52185 (by decide +kernel)
  (combineRun10 26 13 2111 26114 52185 44 (by decide)
   (combineRun10 26 13 2111 26114 26092 43 (by decide)
   (combineRun10 26 13 2111 26114 13046 42 (by decide)
   (combineRun10 26 13 2111 26114 6523 41 (by decide)
   proof26item141
   proof26item142)
   (combineRun10 26 13 2111 32637 6523 41 (by decide)
   proof26item143
   proof26item144))
   (combineRun10 26 13 2111 39160 13046 42 (by decide)
   (combineRun10 26 13 2111 39160 6523 41 (by decide)
   proof26item145
   proof26item146)
   proof26item147))
   proof26item148))
    (spanYofT10 26 13 1056 2113 25517 50990 (by decide +kernel)
  (combineRun10 26 13 2113 25517 50990 44 (by decide)
   (combineRun10 26 13 2113 25517 25495 43 (by decide)
   (combineRun10 26 13 2113 25517 12747 42 (by decide)
   (combineRun10 26 13 2113 25517 6373 41 (by decide)
   proof26item149
   proof26item150)
   (combineRun10 26 13 2113 31890 6374 41 (by decide)
   proof26item151
   proof26item152))
   (combineRun10 26 13 2113 38264 12748 42 (by decide)
   (combineRun10 26 13 2113 38264 6374 41 (by decide)
   proof26item153
   proof26item154)
   proof26item155))
   proof26item156)))))))
    (span_join9 (testY10 26 13) 1057 1076 1106
    (span_join9 (testY10 26 13) 1057 1068 1076
    (span_join9 (testY10 26 13) 1057 1065 1068
    (span_join9 (testY10 26 13) 1057 1064 1065
    (span_checked9 (testY10 26 13) 1057 7 proof26item157)
    (spanYofT10 26 13 1064 2129 21596 43156 (by decide +kernel)
  (combineRun10 26 13 2129 21596 43156 44 (by decide)
   (combineRun10 26 13 2129 21596 21578 43 (by decide)
   (combineRun10 26 13 2129 21596 10789 42 (by decide)
   proof26item158
   proof26item159)
   proof26item160)
   proof26item161)))
    (span_join9 (testY10 26 13) 1065 1066 1068
    (spanYofT10 26 13 1065 2131 21193 42349 (by decide +kernel)
  (combineRun10 26 13 2131 21193 42349 44 (by decide)
   (combineRun10 26 13 2131 21193 21174 43 (by decide)
   (combineRun10 26 13 2131 21193 10587 42 (by decide)
   proof26item162
   proof26item163)
   proof26item164)
   proof26item165))
    (span_checked9 (testY10 26 13) 1066 2 proof26item166)))
    (span_join9 (testY10 26 13) 1068 1070 1076
    (span_join9 (testY10 26 13) 1068 1069 1070
    (spanYofT10 26 13 1068 2137 20072 40109 (by decide +kernel)
  (combineRun10 26 13 2137 20072 40109 44 (by decide)
   (combineRun10 26 13 2137 20072 20054 43 (by decide)
   (combineRun10 26 13 2137 20072 10027 42 (by decide)
   proof26item167
   proof26item168)
   proof26item169)
   proof26item170))
    (span_checked9 (testY10 26 13) 1069 1 proof26item171))
    (span_join9 (testY10 26 13) 1070 1071 1076
    (spanYofT10 26 13 1070 2141 19391 38749 (by decide +kernel)
  (combineRun10 26 13 2141 19391 38749 44 (by decide)
   (combineRun10 26 13 2141 19391 19374 43 (by decide)
   (combineRun10 26 13 2141 19391 9687 42 (by decide)
   proof26item172
   proof26item173)
   proof26item174)
   proof26item175))
    (span_join9 (testY10 26 13) 1071 1072 1076
    (spanYofT10 26 13 1071 2143 19069 38105 (by decide +kernel)
  (combineRun10 26 13 2143 19069 38105 44 (by decide)
   (combineRun10 26 13 2143 19069 19052 43 (by decide)
   (combineRun10 26 13 2143 19069 9526 42 (by decide)
   proof26item176
   proof26item177)
   proof26item178)
   proof26item179))
    (span_checked9 (testY10 26 13) 1072 4 proof26item180)))))
    (span_join9 (testY10 26 13) 1076 1090 1106
    (span_join9 (testY10 26 13) 1076 1080 1090
    (span_join9 (testY10 26 13) 1076 1077 1080
    (spanYofT10 26 13 1076 2153 17613 35195 (by decide +kernel)
  (combineRun10 26 13 2153 17613 35195 44 (by decide)
   (combineRun10 26 13 2153 17613 17597 43 (by decide)
   (combineRun10 26 13 2153 17613 8798 42 (by decide)
   proof26item181
   proof26item182)
   proof26item183)
   proof26item184))
    (span_checked9 (testY10 26 13) 1077 3 proof26item185))
    (span_join9 (testY10 26 13) 1080 1081 1090
    (spanYofT10 26 13 1080 2161 16607 33185 (by decide +kernel)
  (combineRun10 26 13 2161 16607 33185 44 (by decide)
   (combineRun10 26 13 2161 16607 16592 43 (by decide)
   (combineRun10 26 13 2161 16607 8296 42 (by decide)
   proof26item186
   proof26item187)
   proof26item188)
   proof26item189))
    (span_join9 (testY10 26 13) 1081 1089 1090
    (span_checked9 (testY10 26 13) 1081 8 proof26item190)
    (spanYofT10 26 13 1089 2179 14735 29447 (by decide +kernel)
  (combineRun10 26 13 2179 14735 29447 44 (by decide)
   (combineRun10 26 13 2179 14735 14723 43 (by decide)
   (combineRun10 26 13 2179 14735 7361 42 (by decide)
   proof26item191
   proof26item192)
   proof26item193)
   proof26item194)))))
    (span_join9 (testY10 26 13) 1090 1102 1106
    (span_join9 (testY10 26 13) 1090 1101 1102
    (span_checked9 (testY10 26 13) 1090 11 proof26item195)
    (spanYofT10 26 13 1101 2203 12843 25664 (by decide +kernel)
  (combineRun10 26 13 2203 12843 25664 44 (by decide)
   (combineRun10 26 13 2203 12843 12832 43 (by decide)
   (combineRun10 26 13 2203 12843 6416 42 (by decide)
   proof26item196
   proof26item197)
   proof26item198)
   proof26item199)))
    (span_join9 (testY10 26 13) 1102 1103 1106
    (span_checked9 (testY10 26 13) 1102 1 proof26item200)
    (span_join9 (testY10 26 13) 1103 1104 1106
    (spanYofT10 26 13 1103 2207 12577 25133 (by decide +kernel)
  (combineRun10 26 13 2207 12577 25133 44 (by decide)
   (combineRun10 26 13 2207 12577 12566 43 (by decide)
   (combineRun10 26 13 2207 12577 6283 42 (by decide)
   proof26item201
   proof26item202)
   proof26item203)
   proof26item204))
    (span_checked9 (testY10 26 13) 1104 2 proof26item205)))))))
    (span_join9 (testY10 26 13) 1106 1144 1211
    (span_join9 (testY10 26 13) 1106 1125 1144
    (span_join9 (testY10 26 13) 1106 1118 1125
    (span_join9 (testY10 26 13) 1106 1110 1118
    (span_join9 (testY10 26 13) 1106 1107 1110
    (spanYofT10 26 13 1106 2213 12200 24380 (by decide +kernel)
  (combineRun10 26 13 2213 12200 24380 44 (by decide)
   (combineRun10 26 13 2213 12200 12190 43 (by decide)
   proof26item206
   proof26item207)
   proof26item208))
    (span_checked9 (testY10 26 13) 1107 3 proof26item209))
    (span_join9 (testY10 26 13) 1110 1111 1118
    (spanYofT10 26 13 1110 2221 11734 23448 (by decide +kernel)
  (combineRun10 26 13 2221 11734 23448 44 (by decide)
   (combineRun10 26 13 2221 11734 11724 43 (by decide)
   proof26item210
   proof26item211)
   proof26item212))
    (span_checked9 (testY10 26 13) 1111 7 proof26item213)))
    (span_join9 (testY10 26 13) 1118 1120 1125
    (span_join9 (testY10 26 13) 1118 1119 1120
    (spanYofT10 26 13 1118 2237 10909 21801 (by decide +kernel)
  (combineRun10 26 13 2237 10909 21801 44 (by decide)
   (combineRun10 26 13 2237 10909 10900 43 (by decide)
   proof26item214
   proof26item215)
   proof26item216))
    (spanYofT10 26 13 1119 2239 10815 21612 (by decide +kernel)
  (combineRun10 26 13 2239 10815 21612 44 (by decide)
   (combineRun10 26 13 2239 10815 10806 43 (by decide)
   proof26item217
   proof26item218)
   proof26item219)))
    (span_join9 (testY10 26 13) 1120 1121 1125
    (span_checked9 (testY10 26 13) 1120 1 proof26item220)
    (span_join9 (testY10 26 13) 1121 1122 1125
    (spanYofT10 26 13 1121 2243 10632 21246 (by decide +kernel)
  (combineRun10 26 13 2243 10632 21246 44 (by decide)
   (combineRun10 26 13 2243 10632 10623 43 (by decide)
   proof26item221
   proof26item222)
   proof26item223))
    (span_checked9 (testY10 26 13) 1122 3 proof26item224)))))
    (span_join9 (testY10 26 13) 1125 1136 1144
    (span_join9 (testY10 26 13) 1125 1133 1136
    (span_join9 (testY10 26 13) 1125 1126 1133
    (spanYofT10 26 13 1125 2251 10285 20554 (by decide +kernel)
  (combineRun10 26 13 2251 10285 20554 44 (by decide)
   (combineRun10 26 13 2251 10285 10277 43 (by decide)
   proof26item225
   proof26item226)
   proof26item227))
    (span_checked9 (testY10 26 13) 1126 7 proof26item228))
    (span_join9 (testY10 26 13) 1133 1134 1136
    (spanYofT10 26 13 1133 2267 9662 19308 (by decide +kernel)
  (combineRun10 26 13 2267 9662 19308 44 (by decide)
   (combineRun10 26 13 2267 9662 9654 43 (by decide)
   proof26item229
   proof26item230)
   proof26item231))
    (span_join9 (testY10 26 13) 1134 1135 1136
    (spanYofT10 26 13 1134 2269 9590 19164 (by decide +kernel)
  (combineRun10 26 13 2269 9590 19164 44 (by decide)
   (combineRun10 26 13 2269 9590 9582 43 (by decide)
   proof26item232
   proof26item233)
   proof26item234))
    (span_checked9 (testY10 26 13) 1135 1 proof26item235))))
    (span_join9 (testY10 26 13) 1136 1140 1144
    (span_join9 (testY10 26 13) 1136 1137 1140
    (spanYofT10 26 13 1136 2273 9449 18884 (by decide +kernel)
  (combineRun10 26 13 2273 9449 18884 44 (by decide)
   (combineRun10 26 13 2273 9449 9442 43 (by decide)
   proof26item236
   proof26item237)
   proof26item238))
    (span_checked9 (testY10 26 13) 1137 3 proof26item239))
    (span_join9 (testY10 26 13) 1140 1141 1144
    (spanYofT10 26 13 1140 2281 9182 18348 (by decide +kernel)
  (combineRun10 26 13 2281 9182 18348 44 (by decide)
   (combineRun10 26 13 2281 9182 9174 43 (by decide)
   proof26item240
   proof26item241)
   proof26item242))
    (span_join9 (testY10 26 13) 1141 1143 1144
    (span_checked9 (testY10 26 13) 1141 2 proof26item243)
    (spanYofT10 26 13 1143 2287 8992 17968 (by decide +kernel)
  (combineRun10 26 13 2287 8992 17968 44 (by decide)
   (combineRun10 26 13 2287 8992 8984 43 (by decide)
   proof26item244
   proof26item245)
   proof26item246)))))))
    (span_join9 (testY10 26 13) 1144 1178 1211
    (span_join9 (testY10 26 13) 1144 1156 1178
    (span_join9 (testY10 26 13) 1144 1147 1156
    (span_join9 (testY10 26 13) 1144 1146 1147
    (span_checked9 (testY10 26 13) 1144 2 proof26item247)
    (spanYofT10 26 13 1146 2293 8810 17607 (by decide +kernel)
  (combineRun10 26 13 2293 8810 17607 44 (by decide)
   (combineRun10 26 13 2293 8810 8803 43 (by decide)
   proof26item248
   proof26item249)
   proof26item250)))
    (span_join9 (testY10 26 13) 1147 1154 1156
    (span_checked9 (testY10 26 13) 1147 7 proof26item251)
    (span_join9 (testY10 26 13) 1154 1155 1156
    (span_checked9 (testY10 26 13) 1154 1 proof26item252)
    (spanYofT10 26 13 1155 2311 8313 16612 (by decide +kernel)
  (combineRun10 26 13 2311 8313 16612 44 (by decide)
   (combineRun10 26 13 2311 8313 8306 43 (by decide)
   proof26item253
   proof26item254)
   proof26item255)))))
    (span_join9 (testY10 26 13) 1156 1170 1178
    (span_join9 (testY10 26 13) 1156 1169 1170
    (span_checked9 (testY10 26 13) 1156 13 proof26item256)
    (span_checked9 (testY10 26 13) 1169 1 proof26item257))
    (span_join9 (testY10 26 13) 1170 1173 1178
    (span_checked9 (testY10 26 13) 1170 3 proof26item258)
    (span_join9 (testY10 26 13) 1173 1175 1178
    (span_checked9 (testY10 26 13) 1173 2 proof26item259)
    (span_checked9 (testY10 26 13) 1175 3 proof26item260)))))
    (span_join9 (testY10 26 13) 1178 1194 1211
    (span_join9 (testY10 26 13) 1178 1188 1194
    (span_join9 (testY10 26 13) 1178 1185 1188
    (span_checked9 (testY10 26 13) 1178 7 proof26item261)
    (span_checked9 (testY10 26 13) 1185 3 proof26item262))
    (span_join9 (testY10 26 13) 1188 1190 1194
    (span_checked9 (testY10 26 13) 1188 2 proof26item263)
    (span_join9 (testY10 26 13) 1190 1191 1194
    (span_checked9 (testY10 26 13) 1190 1 proof26item264)
    (span_checked9 (testY10 26 13) 1191 3 proof26item265))))
    (span_join9 (testY10 26 13) 1194 1199 1211
    (span_join9 (testY10 26 13) 1194 1196 1199
    (span_checked9 (testY10 26 13) 1194 2 proof26item266)
    (span_checked9 (testY10 26 13) 1196 3 proof26item267))
    (span_join9 (testY10 26 13) 1199 1205 1211
    (span_checked9 (testY10 26 13) 1199 6 proof26item268)
    (span_join9 (testY10 26 13) 1205 1208 1211
    (span_checked9 (testY10 26 13) 1205 3 proof26item269)
    (span_checked9 (testY10 26 13) 1208 3 proof26item270))))))))
    (span_join9 (testY10 26 13) 1211 1458 4564
    (span_join9 (testY10 26 13) 1211 1304 1458
    (span_join9 (testY10 26 13) 1211 1260 1304
    (span_join9 (testY10 26 13) 1211 1229 1260
    (span_join9 (testY10 26 13) 1211 1220 1229
    (span_join9 (testY10 26 13) 1211 1218 1220
    (span_checked9 (testY10 26 13) 1211 7 proof26item271)
    (span_checked9 (testY10 26 13) 1218 2 proof26item272))
    (span_join9 (testY10 26 13) 1220 1223 1229
    (span_checked9 (testY10 26 13) 1220 3 proof26item273)
    (span_checked9 (testY10 26 13) 1223 6 proof26item274)))
    (span_join9 (testY10 26 13) 1229 1236 1260
    (span_join9 (testY10 26 13) 1229 1233 1236
    (span_checked9 (testY10 26 13) 1229 4 proof26item275)
    (span_checked9 (testY10 26 13) 1233 3 proof26item276))
    (span_join9 (testY10 26 13) 1236 1238 1260
    (span_checked9 (testY10 26 13) 1236 2 proof26item277)
    (span_join9 (testY10 26 13) 1238 1251 1260
    (span_checked9 (testY10 26 13) 1238 13 proof26item278)
    (span_checked9 (testY10 26 13) 1251 9 proof26item279)))))
    (span_join9 (testY10 26 13) 1260 1275 1304
    (span_join9 (testY10 26 13) 1260 1269 1275
    (span_join9 (testY10 26 13) 1260 1265 1269
    (span_checked9 (testY10 26 13) 1260 5 proof26item280)
    (span_checked9 (testY10 26 13) 1265 4 proof26item281))
    (span_join9 (testY10 26 13) 1269 1271 1275
    (span_checked9 (testY10 26 13) 1269 2 proof26item282)
    (span_join9 (testY10 26 13) 1271 1274 1275
    (span_checked9 (testY10 26 13) 1271 3 proof26item283)
    (span_checked9 (testY10 26 13) 1274 1 proof26item284))))
    (span_join9 (testY10 26 13) 1275 1289 1304
    (span_join9 (testY10 26 13) 1275 1278 1289
    (span_checked9 (testY10 26 13) 1275 3 proof26item285)
    (span_checked9 (testY10 26 13) 1278 11 proof26item286))
    (span_join9 (testY10 26 13) 1289 1295 1304
    (span_checked9 (testY10 26 13) 1289 6 proof26item287)
    (span_join9 (testY10 26 13) 1295 1296 1304
    (span_checked9 (testY10 26 13) 1295 1 proof26item288)
    (span_checked9 (testY10 26 13) 1296 8 proof26item289))))))
    (span_join9 (testY10 26 13) 1304 1355 1458
    (span_join9 (testY10 26 13) 1304 1335 1355
    (span_join9 (testY10 26 13) 1304 1323 1335
    (span_join9 (testY10 26 13) 1304 1310 1323
    (span_checked9 (testY10 26 13) 1304 6 proof26item290)
    (span_checked9 (testY10 26 13) 1310 13 proof26item291))
    (span_join9 (testY10 26 13) 1323 1329 1335
    (span_checked9 (testY10 26 13) 1323 6 proof26item292)
    (span_checked9 (testY10 26 13) 1329 6 proof26item293)))
    (span_join9 (testY10 26 13) 1335 1341 1355
    (span_join9 (testY10 26 13) 1335 1338 1341
    (span_checked9 (testY10 26 13) 1335 3 proof26item294)
    (span_checked9 (testY10 26 13) 1338 3 proof26item295))
    (span_join9 (testY10 26 13) 1341 1344 1355
    (span_checked9 (testY10 26 13) 1341 3 proof26item296)
    (span_join9 (testY10 26 13) 1344 1349 1355
    (span_checked9 (testY10 26 13) 1344 5 proof26item297)
    (span_checked9 (testY10 26 13) 1349 6 proof26item298)))))
    (span_join9 (testY10 26 13) 1355 1395 1458
    (span_join9 (testY10 26 13) 1355 1370 1395
    (span_join9 (testY10 26 13) 1355 1359 1370
    (span_checked9 (testY10 26 13) 1355 4 proof26item299)
    (span_checked9 (testY10 26 13) 1359 11 proof26item300))
    (span_join9 (testY10 26 13) 1370 1376 1395
    (span_checked9 (testY10 26 13) 1370 6 proof26item301)
    (span_join9 (testY10 26 13) 1376 1388 1395
    (span_checked9 (testY10 26 13) 1376 12 proof26item302)
    (span_checked9 (testY10 26 13) 1388 7 proof26item303))))
    (span_join9 (testY10 26 13) 1395 1409 1458
    (span_join9 (testY10 26 13) 1395 1400 1409
    (span_checked9 (testY10 26 13) 1395 5 proof26item304)
    (span_checked9 (testY10 26 13) 1400 9 proof26item305))
    (span_join9 (testY10 26 13) 1409 1425 1458
    (span_checked9 (testY10 26 13) 1409 16 proof26item306)
    (span_join9 (testY10 26 13) 1425 1443 1458
    (span_checked9 (testY10 26 13) 1425 18 proof26item307)
    (span_checked9 (testY10 26 13) 1443 15 proof26item308)))))))
    (span_join9 (testY10 26 13) 1458 1766 4564
    (span_join9 (testY10 26 13) 1458 1593 1766
    (span_join9 (testY10 26 13) 1458 1509 1593
    (span_join9 (testY10 26 13) 1458 1484 1509
    (span_join9 (testY10 26 13) 1458 1476 1484
    (span_checked9 (testY10 26 13) 1458 18 proof26item309)
    (span_checked9 (testY10 26 13) 1476 8 proof26item310))
    (span_join9 (testY10 26 13) 1484 1499 1509
    (span_checked9 (testY10 26 13) 1484 15 proof26item311)
    (span_checked9 (testY10 26 13) 1499 10 proof26item312)))
    (span_join9 (testY10 26 13) 1509 1539 1593
    (span_join9 (testY10 26 13) 1509 1524 1539
    (span_checked9 (testY10 26 13) 1509 15 proof26item313)
    (span_checked9 (testY10 26 13) 1524 15 proof26item314))
    (span_join9 (testY10 26 13) 1539 1554 1593
    (span_checked9 (testY10 26 13) 1539 15 proof26item315)
    (span_join9 (testY10 26 13) 1554 1581 1593
    (span_checked9 (testY10 26 13) 1554 27 proof26item316)
    (span_checked9 (testY10 26 13) 1581 12 proof26item317)))))
    (span_join9 (testY10 26 13) 1593 1671 1766
    (span_join9 (testY10 26 13) 1593 1626 1671
    (span_join9 (testY10 26 13) 1593 1608 1626
    (span_checked9 (testY10 26 13) 1593 15 proof26item318)
    (span_checked9 (testY10 26 13) 1608 18 proof26item319))
    (span_join9 (testY10 26 13) 1626 1650 1671
    (span_checked9 (testY10 26 13) 1626 24 proof26item320)
    (span_join9 (testY10 26 13) 1650 1659 1671
    (span_checked9 (testY10 26 13) 1650 9 proof26item321)
    (span_checked9 (testY10 26 13) 1659 12 proof26item322))))
    (span_join9 (testY10 26 13) 1671 1706 1766
    (span_join9 (testY10 26 13) 1671 1685 1706
    (span_checked9 (testY10 26 13) 1671 14 proof26item323)
    (span_checked9 (testY10 26 13) 1685 21 proof26item324))
    (span_join9 (testY10 26 13) 1706 1731 1766
    (span_checked9 (testY10 26 13) 1706 25 proof26item325)
    (span_join9 (testY10 26 13) 1731 1755 1766
    (span_checked9 (testY10 26 13) 1731 24 proof26item326)
    (span_checked9 (testY10 26 13) 1755 11 proof26item327))))))
    (span_join9 (testY10 26 13) 1766 2013 4564
    (span_join9 (testY10 26 13) 1766 1866 2013
    (span_join9 (testY10 26 13) 1766 1803 1866
    (span_join9 (testY10 26 13) 1766 1779 1803
    (span_checked9 (testY10 26 13) 1766 13 proof26item328)
    (span_checked9 (testY10 26 13) 1779 24 proof26item329))
    (span_join9 (testY10 26 13) 1803 1818 1866
    (span_checked9 (testY10 26 13) 1803 15 proof26item330)
    (span_join9 (testY10 26 13) 1818 1838 1866
    (span_checked9 (testY10 26 13) 1818 20 proof26item331)
    (span_checked9 (testY10 26 13) 1838 28 proof26item332))))
    (span_join9 (testY10 26 13) 1866 1926 2013
    (span_join9 (testY10 26 13) 1866 1898 1926
    (span_checked9 (testY10 26 13) 1866 32 proof26item333)
    (span_checked9 (testY10 26 13) 1898 28 proof26item334))
    (span_join9 (testY10 26 13) 1926 1958 2013
    (span_checked9 (testY10 26 13) 1926 32 proof26item335)
    (span_join9 (testY10 26 13) 1958 1994 2013
    (span_checked9 (testY10 26 13) 1958 36 proof26item336)
    (span_checked9 (testY10 26 13) 1994 19 proof26item337)))))
    (span_join9 (testY10 26 13) 2013 2261 4564
    (span_join9 (testY10 26 13) 2013 2108 2261
    (span_join9 (testY10 26 13) 2013 2049 2108
    (span_checked9 (testY10 26 13) 2013 36 proof26item338)
    (span_checked9 (testY10 26 13) 2049 59 proof26item339))
    (span_join9 (testY10 26 13) 2108 2141 2261
    (span_checked9 (testY10 26 13) 2108 33 proof26item340)
    (span_join9 (testY10 26 13) 2141 2220 2261
    (span_checked9 (testY10 26 13) 2141 79 proof26item341)
    (span_checked9 (testY10 26 13) 2220 41 proof26item342))))
    (span_join9 (testY10 26 13) 2261 2444 4564
    (span_join9 (testY10 26 13) 2261 2336 2444
    (span_checked9 (testY10 26 13) 2261 75 proof26item343)
    (span_checked9 (testY10 26 13) 2336 108 proof26item344))
    (span_join9 (testY10 26 13) 2444 2556 4564
    (span_checked9 (testY10 26 13) 2444 112 proof26item345)
    (span_join9 (testY10 26 13) 2556 2739 4564
    (span_checked9 (testY10 26 13) 2556 183 proof26item346)
    (span_checked9 (testY10 26 13) 2739 1825 proof26item347))))))))))
    (span_checked9 (testX10 26) 3 23 proof26item348)))

theorem lowLayer27 : Span9 layer10 27 28 :=
  spanLayer10 27 27 (by decide +kernel)
  (span_join9 (testX10 27) 0 6 27
    (span_checked9 (testX10 27) 0 6 proof27item0)
    (span_checked9 (testX10 27) 6 21 proof27item1))

theorem lowLayer28 : Span9 layer10 28 29 :=
  spanLayer10 28 28 (by decide +kernel)
  (span_join9 (testX10 28) 0 3 28
    (span_checked9 (testX10 28) 0 3 proof27item2)
    (span_join9 (testX10 28) 3 4 28
    (spanXofY10 28 3 17 53 186 (by decide +kernel)
  (span_join9 (testY10 28 17) 53 68 239
    (span_checked9 (testY10 28 17) 53 15 proof27item3)
    (span_checked9 (testY10 28 17) 68 171 proof27item4)))
    (span_checked9 (testX10 28) 4 24 proof27item5)))

theorem lowLayer29 : Span9 layer10 29 30 :=
  spanLayer10 29 29 (by decide +kernel)
  (span_join9 (testX10 29) 0 3 29
    (span_checked9 (testX10 29) 0 3 proof27item6)
    (span_join9 (testX10 29) 3 4 29
    (spanXofY10 29 3 17 65 231 (by decide +kernel)
  (span_join9 (testY10 29 17) 65 140 296
    (span_checked9 (testY10 29 17) 65 75 proof27item7)
    (span_checked9 (testY10 29 17) 140 156 proof27item8)))
    (span_checked9 (testX10 29) 4 25 proof27item9)))

theorem lowLayer30 : Span9 layer10 30 31 :=
  spanLayer10 30 30 (by decide +kernel)
  (span_join9 (testX10 30) 0 3 30
    (span_checked9 (testX10 30) 0 3 proof27item10)
    (span_join9 (testX10 30) 3 4 30
    (spanXofY10 30 3 17 85 298 (by decide +kernel)
  (span_join9 (testY10 30 17) 85 90 383
    (span_checked9 (testY10 30 17) 85 5 proof27item11)
    (span_join9 (testY10 30 17) 90 191 383
    (span_checked9 (testY10 30 17) 90 101 proof27item12)
    (span_checked9 (testY10 30 17) 191 192 proof27item13))))
    (span_checked9 (testX10 30) 4 26 proof27item14)))

theorem lowLayer31 : Span9 layer10 31 32 :=
  spanLayer10 31 31 (by decide +kernel)
  (span_join9 (testX10 31) 0 3 31
    (span_checked9 (testX10 31) 0 3 proof27item15)
    (span_join9 (testX10 31) 3 4 31
    (spanXofY10 31 3 17 117 411 (by decide +kernel)
  (span_join9 (testY10 31 17) 117 141 528
    (span_join9 (testY10 31 17) 117 120 141
    (span_checked9 (testY10 31 17) 117 3 proof27item16)
    (span_checked9 (testY10 31 17) 120 21 proof27item17))
    (span_join9 (testY10 31 17) 141 293 528
    (span_checked9 (testY10 31 17) 141 152 proof27item18)
    (span_checked9 (testY10 31 17) 293 235 proof27item19))))
    (span_checked9 (testX10 31) 4 27 proof27item20)))

theorem lowLayer32 : Span9 layer10 32 33 :=
  spanLayer10 32 32 (by decide +kernel)
  (span_join9 (testX10 32) 0 3 32
    (span_checked9 (testX10 32) 0 3 proof27item21)
    (span_join9 (testX10 32) 3 4 32
    (spanXofY10 32 3 17 181 636 (by decide +kernel)
  (span_join9 (testY10 32 17) 181 189 817
    (span_join9 (testY10 32 17) 181 183 189
    (span_checked9 (testY10 32 17) 181 2 proof27item22)
    (span_join9 (testY10 32 17) 183 184 189
    (spanYofT10 32 17 183 367 15344 30666 (by decide +kernel)
  (combineRun10 32 17 367 15344 30666 44 (by decide)
   (combineRun10 32 17 367 15344 15333 43 (by decide)
   (combineRun10 32 17 367 15344 7666 42 (by decide)
   proof27item23
   proof27item24)
   proof27item25)
   proof27item26))
    (span_checked9 (testY10 32 17) 184 5 proof27item27)))
    (span_join9 (testY10 32 17) 189 261 817
    (span_join9 (testY10 32 17) 189 198 261
    (span_checked9 (testY10 32 17) 189 9 proof27item28)
    (span_checked9 (testY10 32 17) 198 63 proof27item29))
    (span_join9 (testY10 32 17) 261 386 817
    (span_checked9 (testY10 32 17) 261 125 proof27item30)
    (span_checked9 (testY10 32 17) 386 431 proof27item31)))))
    (span_checked9 (testX10 32) 4 28 proof27item32)))

theorem lowLayer33 : Span9 layer10 33 34 :=
  spanLayer10 33 33 (by decide +kernel)
  (span_join9 (testX10 33) 0 4 33
    (span_join9 (testX10 33) 0 3 4
    (span_checked9 (testX10 33) 0 3 proof27item33)
    (spanXofY10 33 3 17 374 1310 (by decide +kernel)
  (span_join9 (testY10 33 17) 374 387 1684
    (span_join9 (testY10 33 17) 374 380 387
    (span_join9 (testY10 33 17) 374 376 380
    (span_join9 (testY10 33 17) 374 375 376
    (span_checked9 (testY10 33 17) 374 1 proof27item34)
    (spanYofT10 33 17 375 751 99122 198112 (by decide +kernel)
  (combineRun10 33 17 751 99122 198112 44 (by decide)
   (combineRun10 33 17 751 99122 99056 43 (by decide)
   (combineRun10 33 17 751 99122 49528 42 (by decide)
   (combineRun10 33 17 751 99122 24764 41 (by decide)
   (combineRun10 33 17 751 99122 12382 40 (by decide)
   (combineRun10 33 17 751 99122 6191 39 (by decide)
   proof27item35
   proof27item36)
   (combineRun10 33 17 751 105313 6191 39 (by decide)
   proof27item37
   proof27item38))
   (combineRun10 33 17 751 111504 12382 40 (by decide)
   (combineRun10 33 17 751 111504 6191 39 (by decide)
   proof27item39
   proof27item40)
   (combineRun10 33 17 751 117695 6191 39 (by decide)
   proof27item41
   proof27item42)))
   (combineRun10 33 17 751 123886 24764 41 (by decide)
   (combineRun10 33 17 751 123886 12382 40 (by decide)
   (combineRun10 33 17 751 123886 6191 39 (by decide)
   proof27item43
   proof27item44)
   (combineRun10 33 17 751 130077 6191 39 (by decide)
   proof27item45
   proof27item46))
   (combineRun10 33 17 751 136268 12382 40 (by decide)
   (combineRun10 33 17 751 136268 6191 39 (by decide)
   proof27item47
   proof27item48)
   (combineRun10 33 17 751 142459 6191 39 (by decide)
   proof27item49
   proof27item50))))
   (combineRun10 33 17 751 148650 49528 42 (by decide)
   (combineRun10 33 17 751 148650 24764 41 (by decide)
   (combineRun10 33 17 751 148650 12382 40 (by decide)
   (combineRun10 33 17 751 148650 6191 39 (by decide)
   proof27item51
   proof27item52)
   (combineRun10 33 17 751 154841 6191 39 (by decide)
   proof27item53
   proof27item54))
   (combineRun10 33 17 751 161032 12382 40 (by decide)
   (combineRun10 33 17 751 161032 6191 39 (by decide)
   proof27item55
   proof27item56)
   (combineRun10 33 17 751 167223 6191 39 (by decide)
   proof27item57
   proof27item58)))
   proof27item59))
   proof27item60)))
    (span_join9 (testY10 33 17) 376 378 380
    (span_checked9 (testY10 33 17) 376 2 proof27item61)
    (span_join9 (testY10 33 17) 378 379 380
    (spanYofT10 33 17 378 757 32045 64049 (by decide +kernel)
  (combineRun10 33 17 757 32045 64049 44 (by decide)
   (combineRun10 33 17 757 32045 32024 43 (by decide)
   (combineRun10 33 17 757 32045 16012 42 (by decide)
   (combineRun10 33 17 757 32045 8006 41 (by decide)
   proof27item62
   proof27item63)
   (combineRun10 33 17 757 40051 8006 41 (by decide)
   proof27item64
   proof27item65))
   (combineRun10 33 17 757 48057 16012 42 (by decide)
   (combineRun10 33 17 757 48057 8006 41 (by decide)
   proof27item66
   proof27item67)
   proof27item68))
   proof27item69))
    (span_checked9 (testY10 33 17) 379 1 proof27item70))))
    (span_join9 (testY10 33 17) 380 384 387
    (span_join9 (testY10 33 17) 380 381 384
    (spanYofT10 33 17 380 761 22174 44318 (by decide +kernel)
  (combineRun10 33 17 761 22174 44318 44 (by decide)
   (combineRun10 33 17 761 22174 22159 43 (by decide)
   (combineRun10 33 17 761 22174 11079 42 (by decide)
   proof27item71
   proof27item72)
   proof27item73)
   proof27item74))
    (span_checked9 (testY10 33 17) 381 3 proof27item75))
    (span_join9 (testY10 33 17) 384 385 387
    (spanYofT10 33 17 384 769 13802 27588 (by decide +kernel)
  (combineRun10 33 17 769 13802 27588 44 (by decide)
   (combineRun10 33 17 769 13802 13794 43 (by decide)
   (combineRun10 33 17 769 13802 6897 42 (by decide)
   proof27item76
   proof27item77)
   proof27item78)
   proof27item79))
    (span_join9 (testY10 33 17) 385 386 387
    (span_checked9 (testY10 33 17) 385 1 proof27item80)
    (spanYofT10 33 17 386 773 11639 23264 (by decide +kernel)
  (combineRun10 33 17 773 11639 23264 44 (by decide)
   (combineRun10 33 17 773 11639 11632 43 (by decide)
   proof27item81
   proof27item82)
   proof27item83))))))
    (span_join9 (testY10 33 17) 387 498 1684
    (span_join9 (testY10 33 17) 387 405 498
    (span_join9 (testY10 33 17) 387 398 405
    (span_checked9 (testY10 33 17) 387 11 proof27item84)
    (span_checked9 (testY10 33 17) 398 7 proof27item85))
    (span_join9 (testY10 33 17) 405 414 498
    (span_checked9 (testY10 33 17) 405 9 proof27item86)
    (span_join9 (testY10 33 17) 414 440 498
    (span_checked9 (testY10 33 17) 414 26 proof27item87)
    (span_checked9 (testY10 33 17) 440 58 proof27item88))))
    (span_join9 (testY10 33 17) 498 641 1684
    (span_join9 (testY10 33 17) 498 561 641
    (span_checked9 (testY10 33 17) 498 63 proof27item89)
    (span_checked9 (testY10 33 17) 561 80 proof27item90))
    (span_join9 (testY10 33 17) 641 755 1684
    (span_checked9 (testY10 33 17) 641 114 proof27item91)
    (span_join9 (testY10 33 17) 755 1019 1684
    (span_checked9 (testY10 33 17) 755 264 proof27item92)
    (span_checked9 (testY10 33 17) 1019 665 proof27item93))))))))
    (span_join9 (testX10 33) 4 9 33
    (span_checked9 (testX10 33) 4 5 proof27item94)
    (span_checked9 (testX10 33) 9 24 proof27item95)))

theorem lowLayer34 : Span9 layer10 34 35 :=
  spanLayer10 34 34 (by decide +kernel)
  (span_join9 (testX10 34) 0 8 34
    (span_checked9 (testX10 34) 0 8 proof27item96)
    (span_join9 (testX10 34) 8 9 34
    (spanXofY10 34 8 37 21 77 (by decide +kernel)
  (span_join9 (testY10 34 37) 21 22 98
    (spanYofT10 34 37 21 43 41186 82321 (by decide +kernel)
  (combineRun10 34 37 43 41186 82321 44 (by decide)
   (combineRun10 34 37 43 41186 41160 43 (by decide)
   (combineRun10 34 37 43 41186 20580 42 (by decide)
   (combineRun10 34 37 43 41186 10290 41 (by decide)
   proof27item97
   proof27item98)
   (combineRun10 34 37 43 51476 10290 41 (by decide)
   proof27item99
   proof27item100))
   (combineRun10 34 37 43 61766 20580 42 (by decide)
   (combineRun10 34 37 43 61766 10290 41 (by decide)
   proof27item101
   proof27item102)
   proof27item103))
   proof27item104))
    (span_checked9 (testY10 34 37) 22 76 proof27item105)))
    (span_checked9 (testX10 34) 9 25 proof27item106)))

theorem lowLayer35 : Span9 layer10 35 36 :=
  spanLayer10 35 36 (by decide +kernel)
  (span_join9 (testX10 35) 0 9 36
    (span_checked9 (testX10 35) 0 9 proof27item107)
    (span_checked9 (testX10 35) 9 27 proof27item108))

theorem lowLayer36 : Span9 layer10 36 37 :=
  spanLayer10 36 37 (by decide +kernel)
  (span_join9 (testX10 36) 0 12 37
    (span_checked9 (testX10 36) 0 12 proof27item109)
    (span_checked9 (testX10 36) 12 25 proof27item110))

theorem lowLayer37 : Span9 layer10 37 38 :=
  spanLayer10 37 38 (by decide +kernel)
  (span_join9 (testX10 37) 0 9 38
    (span_checked9 (testX10 37) 0 9 proof27item111)
    (span_checked9 (testX10 37) 9 29 proof27item112))

theorem lowLayer38 : Span9 layer10 38 39 :=
  spanLayer10 38 39 (by decide +kernel)
  (span_join9 (testX10 38) 0 12 39
    (span_checked9 (testX10 38) 0 12 proof27item113)
    (span_checked9 (testX10 38) 12 27 proof27item114))

theorem lowLayer39 : Span9 layer10 39 40 :=
  spanLayer10 39 40 (by decide +kernel)
  (span_join9 (testX10 39) 0 9 40
    (span_checked9 (testX10 39) 0 9 proof27item115)
    (span_checked9 (testX10 39) 9 31 proof27item116))

theorem lowLayer40 : Span9 layer10 40 41 :=
  spanLayer10 40 41 (by decide +kernel)
  (span_join9 (testX10 40) 0 9 41
    (span_checked9 (testX10 40) 0 9 proof27item117)
    (span_checked9 (testX10 40) 9 32 proof27item118))

theorem lowLayer41 : Span9 layer10 41 42 :=
  spanLayer10 41 42 (by decide +kernel)
  (span_join9 (testX10 41) 0 7 42
    (span_join9 (testX10 41) 0 6 7
    (span_checked9 (testX10 41) 0 6 proof41item0)
    (spanXofY10 41 6 29 48 171 (by decide +kernel)
  (span_join9 (testY10 41 29) 48 49 219
    (spanYofT10 41 29 48 97 63768 127468 (by decide +kernel)
  (combineRun10 41 29 97 63768 127468 44 (by decide)
   (combineRun10 41 29 97 63768 63734 43 (by decide)
   (combineRun10 41 29 97 63768 31867 42 (by decide)
   (combineRun10 41 29 97 63768 15933 41 (by decide)
   (combineRun10 41 29 97 63768 7966 40 (by decide)
   proof41item1
   proof41item2)
   (combineRun10 41 29 97 71734 7967 40 (by decide)
   proof41item3
   proof41item4))
   (combineRun10 41 29 97 79701 15934 41 (by decide)
   (combineRun10 41 29 97 79701 7967 40 (by decide)
   proof41item5
   proof41item6)
   (combineRun10 41 29 97 87668 7967 40 (by decide)
   proof41item7
   proof41item8)))
   (combineRun10 41 29 97 95635 31867 42 (by decide)
   (combineRun10 41 29 97 95635 15933 41 (by decide)
   (combineRun10 41 29 97 95635 7966 40 (by decide)
   proof41item9
   proof41item10)
   (combineRun10 41 29 97 103601 7967 40 (by decide)
   proof41item11
   proof41item12))
   proof41item13))
   proof41item14))
    (span_checked9 (testY10 41 29) 49 170 proof41item15))))
    (span_join9 (testX10 41) 7 14 42
    (span_checked9 (testX10 41) 7 7 proof41item16)
    (span_checked9 (testX10 41) 14 28 proof41item17)))

theorem lowLayer42 : Span9 layer10 42 43 :=
  spanLayer10 42 43 (by decide +kernel)
  (span_join9 (testX10 42) 0 7 43
    (span_join9 (testX10 42) 0 6 7
    (span_checked9 (testX10 42) 0 6 proof41item18)
    (spanXofY10 42 6 29 53 186 (by decide +kernel)
  (span_join9 (testY10 42 29) 53 128 239
    (span_checked9 (testY10 42 29) 53 75 proof41item19)
    (span_checked9 (testY10 42 29) 128 111 proof41item20))))
    (span_join9 (testX10 42) 7 8 43
    (span_checked9 (testX10 42) 7 1 proof41item21)
    (span_join9 (testX10 42) 8 9 43
    (spanXofY10 42 8 37 33 118 (by decide +kernel)
  (span_join9 (testY10 42 37) 33 34 151
    (spanYofT10 42 37 33 67 32839 65645 (by decide +kernel)
  (combineRun10 42 37 67 32839 65645 44 (by decide)
   (combineRun10 42 37 67 32839 32822 43 (by decide)
   (combineRun10 42 37 67 32839 16411 42 (by decide)
   (combineRun10 42 37 67 32839 8205 41 (by decide)
   proof41item22
   proof41item23)
   (combineRun10 42 37 67 41044 8206 41 (by decide)
   proof41item24
   proof41item25))
   (combineRun10 42 37 67 49250 16411 42 (by decide)
   (combineRun10 42 37 67 49250 8205 41 (by decide)
   proof41item26
   proof41item27)
   proof41item28))
   proof41item29))
    (span_checked9 (testY10 42 37) 34 117 proof41item30)))
    (span_checked9 (testX10 42) 9 34 proof41item31))))

theorem lowLayer43 : Span9 layer10 43 44 :=
  spanLayer10 43 44 (by decide +kernel)
  (span_join9 (testX10 43) 0 8 44
    (span_checked9 (testX10 43) 0 8 proof41item32)
    (span_join9 (testX10 43) 8 9 44
    (spanXofY10 43 8 37 35 125 (by decide +kernel)
  (span_join9 (testY10 43 37) 35 101 160
    (span_checked9 (testY10 43 37) 35 66 proof41item33)
    (span_checked9 (testY10 43 37) 101 59 proof41item34)))
    (span_checked9 (testX10 43) 9 35 proof41item35)))

theorem lowLayer44 : Span9 layer10 44 45 :=
  spanLayer10 44 45 (by decide +kernel)
  (span_join9 (testX10 44) 0 8 45
    (span_checked9 (testX10 44) 0 8 proof41item36)
    (span_join9 (testX10 44) 8 14 45
    (span_checked9 (testX10 44) 8 6 proof41item37)
    (span_checked9 (testX10 44) 14 31 proof41item38)))

theorem lowLayer45 : Span9 layer10 45 46 :=
  spanLayer10 45 46 (by decide +kernel)
  (span_join9 (testX10 45) 0 8 46
    (span_checked9 (testX10 45) 0 8 proof41item39)
    (span_join9 (testX10 45) 8 12 46
    (span_checked9 (testX10 45) 8 4 proof41item40)
    (span_checked9 (testX10 45) 12 34 proof41item41)))

theorem lowLayer46 : Span9 layer10 46 47 :=
  spanLayer10 46 47 (by decide +kernel)
  (span_join9 (testX10 46) 0 7 47
    (span_join9 (testX10 46) 0 6 7
    (span_checked9 (testX10 46) 0 6 proof41item42)
    (spanXofY10 46 6 29 78 276 (by decide +kernel)
  (span_join9 (testY10 46 29) 78 79 354
    (spanYofT10 46 29 78 157 69174 138282 (by decide +kernel)
  (combineRun10 46 29 157 69174 138282 44 (by decide)
   (combineRun10 46 29 157 69174 69141 43 (by decide)
   (combineRun10 46 29 157 69174 34570 42 (by decide)
   (combineRun10 46 29 157 69174 17285 41 (by decide)
   (combineRun10 46 29 157 69174 8642 40 (by decide)
   proof41item43
   proof41item44)
   (combineRun10 46 29 157 77816 8643 40 (by decide)
   proof41item45
   proof41item46))
   (combineRun10 46 29 157 86459 17285 41 (by decide)
   (combineRun10 46 29 157 86459 8642 40 (by decide)
   proof41item47
   proof41item48)
   (combineRun10 46 29 157 95101 8643 40 (by decide)
   proof41item49
   proof41item50)))
   (combineRun10 46 29 157 103744 34571 42 (by decide)
   (combineRun10 46 29 157 103744 17285 41 (by decide)
   (combineRun10 46 29 157 103744 8642 40 (by decide)
   proof41item51
   proof41item52)
   (combineRun10 46 29 157 112386 8643 40 (by decide)
   proof41item53
   proof41item54))
   proof41item55))
   proof41item56))
    (span_checked9 (testY10 46 29) 79 275 proof41item57))))
    (span_join9 (testX10 46) 7 12 47
    (span_checked9 (testX10 46) 7 5 proof41item58)
    (span_checked9 (testX10 46) 12 35 proof41item59)))

theorem lowLayer47 : Span9 layer10 47 48 :=
  spanLayer10 47 48 (by decide +kernel)
  (span_join9 (testX10 47) 0 8 48
    (span_checked9 (testX10 47) 0 8 proof41item60)
    (span_join9 (testX10 47) 8 12 48
    (span_checked9 (testX10 47) 8 4 proof41item61)
    (span_checked9 (testX10 47) 12 36 proof41item62)))

theorem lowLayer48 : Span9 layer10 48 49 :=
  spanLayer10 48 49 (by decide +kernel)
  (span_join9 (testX10 48) 0 7 49
    (span_join9 (testX10 48) 0 6 7
    (span_checked9 (testX10 48) 0 6 proof41item63)
    (spanXofY10 48 6 29 99 349 (by decide +kernel)
  (span_join9 (testY10 48 29) 99 100 448
    (spanYofT10 48 29 99 199 78717 157363 (by decide +kernel)
  (combineRun10 48 29 199 78717 157363 44 (by decide)
   (combineRun10 48 29 199 78717 78681 43 (by decide)
   (combineRun10 48 29 199 78717 39340 42 (by decide)
   (combineRun10 48 29 199 78717 19670 41 (by decide)
   (combineRun10 48 29 199 78717 9835 40 (by decide)
   proof41item64
   proof41item65)
   (combineRun10 48 29 199 88552 9835 40 (by decide)
   proof41item66
   proof41item67))
   (combineRun10 48 29 199 98387 19670 41 (by decide)
   (combineRun10 48 29 199 98387 9835 40 (by decide)
   proof41item68
   proof41item69)
   (combineRun10 48 29 199 108222 9835 40 (by decide)
   proof41item70
   proof41item71)))
   (combineRun10 48 29 199 118057 39341 42 (by decide)
   (combineRun10 48 29 199 118057 19670 41 (by decide)
   (combineRun10 48 29 199 118057 9835 40 (by decide)
   proof41item72
   proof41item73)
   (combineRun10 48 29 199 127892 9835 40 (by decide)
   proof41item74
   proof41item75))
   proof41item76))
   proof41item77))
    (span_checked9 (testY10 48 29) 100 348 proof41item78))))
    (span_join9 (testX10 48) 7 12 49
    (span_checked9 (testX10 48) 7 5 proof41item79)
    (span_checked9 (testX10 48) 12 37 proof41item80)))

theorem lowLayer49 : Span9 layer10 49 50 :=
  spanLayer10 49 50 (by decide +kernel)
  (span_join9 (testX10 49) 0 7 50
    (span_join9 (testX10 49) 0 6 7
    (span_checked9 (testX10 49) 0 6 proof41item81)
    (spanXofY10 49 6 29 113 399 (by decide +kernel)
  (span_join9 (testY10 49 29) 113 230 512
    (span_checked9 (testY10 49 29) 113 117 proof41item82)
    (span_checked9 (testY10 49 29) 230 282 proof41item83))))
    (span_join9 (testX10 49) 7 14 50
    (span_checked9 (testX10 49) 7 7 proof41item84)
    (span_checked9 (testX10 49) 14 36 proof41item85)))

theorem lowLayer50 : Span9 layer10 50 51 :=
  spanLayer10 50 51 (by decide +kernel)
  (span_join9 (testX10 50) 0 7 51
    (span_join9 (testX10 50) 0 6 7
    (span_checked9 (testX10 50) 0 6 proof41item86)
    (spanXofY10 50 6 29 132 462 (by decide +kernel)
  (span_join9 (testY10 50 29) 132 288 594
    (span_checked9 (testY10 50 29) 132 156 proof41item87)
    (span_checked9 (testY10 50 29) 288 306 proof41item88))))
    (span_join9 (testX10 50) 7 9 51
    (span_checked9 (testX10 50) 7 2 proof41item89)
    (span_join9 (testX10 50) 9 10 51
    (spanXofY10 50 9 41 44 157 (by decide +kernel)
  (span_join9 (testY10 50 41) 44 45 201
    (spanYofT10 50 41 44 89 298032 595806 (by decide +kernel)
  (combineRun10 50 41 89 298032 595806 44 (by decide)
   (combineRun10 50 41 89 298032 297903 43 (by decide)
   (combineRun10 50 41 89 298032 148951 42 (by decide)
   (combineRun10 50 41 89 298032 74475 41 (by decide)
   (combineRun10 50 41 89 298032 37237 40 (by decide)
   (combineRun10 50 41 89 298032 18618 39 (by decide)
   (combineRun10 50 41 89 298032 9309 38 (by decide)
   proof41item90
   proof41item91)
   (combineRun10 50 41 89 307341 9309 38 (by decide)
   proof41item92
   proof41item93))
   (combineRun10 50 41 89 316650 18619 39 (by decide)
   (combineRun10 50 41 89 316650 9309 38 (by decide)
   proof41item94
   proof41item95)
   (combineRun10 50 41 89 325959 9310 38 (by decide)
   proof41item96
   proof41item97)))
   (combineRun10 50 41 89 335269 37238 40 (by decide)
   (combineRun10 50 41 89 335269 18619 39 (by decide)
   (combineRun10 50 41 89 335269 9309 38 (by decide)
   proof41item98
   proof41item99)
   (combineRun10 50 41 89 344578 9310 38 (by decide)
   proof41item100
   proof41item101))
   (combineRun10 50 41 89 353888 18619 39 (by decide)
   (combineRun10 50 41 89 353888 9309 38 (by decide)
   proof41item102
   proof41item103)
   (combineRun10 50 41 89 363197 9310 38 (by decide)
   proof41item104
   proof41item105))))
   (combineRun10 50 41 89 372507 74476 41 (by decide)
   (combineRun10 50 41 89 372507 37238 40 (by decide)
   (combineRun10 50 41 89 372507 18619 39 (by decide)
   (combineRun10 50 41 89 372507 9309 38 (by decide)
   proof41item106
   proof41item107)
   (combineRun10 50 41 89 381816 9310 38 (by decide)
   proof41item108
   proof41item109))
   (combineRun10 50 41 89 391126 18619 39 (by decide)
   (combineRun10 50 41 89 391126 9309 38 (by decide)
   proof41item110
   proof41item111)
   (combineRun10 50 41 89 400435 9310 38 (by decide)
   proof41item112
   proof41item113)))
   (combineRun10 50 41 89 409745 37238 40 (by decide)
   (combineRun10 50 41 89 409745 18619 39 (by decide)
   (combineRun10 50 41 89 409745 9309 38 (by decide)
   proof41item114
   proof41item115)
   proof41item116)
   (combineRun10 50 41 89 428364 18619 39 (by decide)
   (combineRun10 50 41 89 428364 9309 38 (by decide)
   proof41item117
   proof41item118)
   proof41item119))))
   (combineRun10 50 41 89 446983 148952 42 (by decide)
   (combineRun10 50 41 89 446983 74476 41 (by decide)
   (combineRun10 50 41 89 446983 37238 40 (by decide)
   (combineRun10 50 41 89 446983 18619 39 (by decide)
   (combineRun10 50 41 89 446983 9309 38 (by decide)
   proof41item120
   proof41item121)
   proof41item122)
   (combineRun10 50 41 89 465602 18619 39 (by decide)
   (combineRun10 50 41 89 465602 9309 38 (by decide)
   proof41item123
   proof41item124)
   (combineRun10 50 41 89 474911 9310 38 (by decide)
   proof41item125
   proof41item126)))
   (combineRun10 50 41 89 484221 37238 40 (by decide)
   (combineRun10 50 41 89 484221 18619 39 (by decide)
   (combineRun10 50 41 89 484221 9309 38 (by decide)
   proof41item127
   proof41item128)
   (combineRun10 50 41 89 493530 9310 38 (by decide)
   proof41item129
   proof41item130))
   (combineRun10 50 41 89 502840 18619 39 (by decide)
   (combineRun10 50 41 89 502840 9309 38 (by decide)
   proof41item131
   proof41item132)
   (combineRun10 50 41 89 512149 9310 38 (by decide)
   proof41item133
   proof41item134))))
   proof41item135))
   proof41item136))
    (span_checked9 (testY10 50 41) 45 156 proof41item137)))
    (span_checked9 (testX10 50) 10 41 proof41item138))))

theorem lowLayer51 : Span9 layer10 51 52 :=
  spanLayer10 51 52 (by decide +kernel)
  (span_join9 (testX10 51) 0 7 52
    (span_join9 (testX10 51) 0 6 7
    (span_checked9 (testX10 51) 0 6 proof51item0)
    (spanXofY10 51 6 29 155 546 (by decide +kernel)
  (span_join9 (testY10 51 29) 155 245 701
    (span_checked9 (testY10 51 29) 155 90 proof51item1)
    (span_checked9 (testY10 51 29) 245 456 proof51item2))))
    (span_join9 (testX10 51) 7 12 52
    (span_checked9 (testX10 51) 7 5 proof51item3)
    (span_checked9 (testX10 51) 12 40 proof51item4)))

theorem lowLayer52 : Span9 layer10 52 53 :=
  spanLayer10 52 53 (by decide +kernel)
  (span_join9 (testX10 52) 0 7 53
    (span_join9 (testX10 52) 0 6 7
    (span_checked9 (testX10 52) 0 6 proof51item5)
    (spanXofY10 52 6 29 188 661 (by decide +kernel)
  (span_join9 (testY10 52 29) 188 273 849
    (span_checked9 (testY10 52 29) 188 85 proof51item6)
    (span_join9 (testY10 52 29) 273 441 849
    (span_checked9 (testY10 52 29) 273 168 proof51item7)
    (span_checked9 (testY10 52 29) 441 408 proof51item8)))))
    (span_join9 (testX10 52) 7 12 53
    (span_checked9 (testX10 52) 7 5 proof51item9)
    (span_checked9 (testX10 52) 12 41 proof51item10)))

theorem lowLayer53 : Span9 layer10 53 54 :=
  spanLayer10 53 54 (by decide +kernel)
  (span_join9 (testX10 53) 0 7 54
    (span_join9 (testX10 53) 0 6 7
    (span_checked9 (testX10 53) 0 6 proof51item11)
    (spanXofY10 53 6 29 236 829 (by decide +kernel)
  (span_join9 (testY10 53 29) 236 359 1065
    (span_checked9 (testY10 53 29) 236 123 proof51item12)
    (span_join9 (testY10 53 29) 359 548 1065
    (span_checked9 (testY10 53 29) 359 189 proof51item13)
    (span_checked9 (testY10 53 29) 548 517 proof51item14)))))
    (span_join9 (testX10 53) 7 12 54
    (span_checked9 (testX10 53) 7 5 proof51item15)
    (span_checked9 (testX10 53) 12 42 proof51item16)))

theorem lowLayer54 : Span9 layer10 54 55 :=
  spanLayer10 54 55 (by decide +kernel)
  (span_join9 (testX10 54) 0 7 55
    (span_join9 (testX10 54) 0 6 7
    (span_checked9 (testX10 54) 0 6 proof51item17)
    (spanXofY10 54 6 29 313 1097 (by decide +kernel)
  (span_join9 (testY10 54 29) 313 330 1410
    (span_join9 (testY10 54 29) 313 320 330
    (span_checked9 (testY10 54 29) 313 7 proof51item18)
    (span_checked9 (testY10 54 29) 320 10 proof51item19))
    (span_join9 (testY10 54 29) 330 498 1410
    (span_checked9 (testY10 54 29) 330 168 proof51item20)
    (span_join9 (testY10 54 29) 498 723 1410
    (span_checked9 (testY10 54 29) 498 225 proof51item21)
    (span_checked9 (testY10 54 29) 723 687 proof51item22))))))
    (span_join9 (testX10 54) 7 9 55
    (span_checked9 (testX10 54) 7 2 proof51item23)
    (span_join9 (testX10 54) 9 14 55
    (span_checked9 (testX10 54) 9 5 proof51item24)
    (span_checked9 (testX10 54) 14 41 proof51item25))))

theorem lowLayer55 : Span9 layer10 55 56 :=
  spanLayer10 55 56 (by decide +kernel)
  (span_join9 (testX10 55) 0 7 56
    (span_join9 (testX10 55) 0 6 7
    (span_checked9 (testX10 55) 0 6 proof51item26)
    (spanXofY10 55 6 29 456 1595 (by decide +kernel)
  (span_join9 (testY10 55 29) 456 686 2051
    (span_join9 (testY10 55 29) 456 525 686
    (span_checked9 (testY10 55 29) 456 69 proof51item27)
    (span_checked9 (testY10 55 29) 525 161 proof51item28))
    (span_join9 (testY10 55 29) 686 809 2051
    (span_checked9 (testY10 55 29) 686 123 proof51item29)
    (span_join9 (testY10 55 29) 809 1026 2051
    (span_checked9 (testY10 55 29) 809 217 proof51item30)
    (span_checked9 (testY10 55 29) 1026 1025 proof51item31))))))
    (span_join9 (testX10 55) 7 12 56
    (span_checked9 (testX10 55) 7 5 proof51item32)
    (span_checked9 (testX10 55) 12 44 proof51item33)))

theorem lowLayer56 : Span9 layer10 56 57 :=
  spanLayer10 56 57 (by decide +kernel)
  (span_join9 (testX10 56) 0 7 57
    (span_join9 (testX10 56) 0 6 7
    (span_checked9 (testX10 56) 0 6 proof51item34)
    (spanXofY10 56 6 29 812 2843 (by decide +kernel)
  (span_join9 (testY10 56 29) 812 1205 3655
    (span_join9 (testY10 56 29) 812 860 1205
    (span_join9 (testY10 56 29) 812 813 860
    (span_checked9 (testY10 56 29) 812 1 proof51item35)
    (span_join9 (testY10 56 29) 813 814 860
    (spanYofT10 56 29 813 1627 480425 960480 (by decide +kernel)
  (combineRun10 56 29 1627 480425 960480 44 (by decide)
   (combineRun10 56 29 1627 480425 480240 43 (by decide)
   (combineRun10 56 29 1627 480425 240120 42 (by decide)
   (combineRun10 56 29 1627 480425 120060 41 (by decide)
   (combineRun10 56 29 1627 480425 60030 40 (by decide)
   (combineRun10 56 29 1627 480425 30015 39 (by decide)
   (combineRun10 56 29 1627 480425 15007 38 (by decide)
   (combineRun10 56 29 1627 480425 7503 37 (by decide)
   proof51item36
   proof51item37)
   (combineRun10 56 29 1627 487928 7504 37 (by decide)
   proof51item38
   proof51item39))
   (combineRun10 56 29 1627 495432 15008 38 (by decide)
   (combineRun10 56 29 1627 495432 7504 37 (by decide)
   proof51item40
   proof51item41)
   proof51item42))
   (combineRun10 56 29 1627 510440 30015 39 (by decide)
   (combineRun10 56 29 1627 510440 15007 38 (by decide)
   proof51item43
   proof51item44)
   (combineRun10 56 29 1627 525447 15008 38 (by decide)
   proof51item45
   proof51item46)))
   (combineRun10 56 29 1627 540455 60030 40 (by decide)
   (combineRun10 56 29 1627 540455 30015 39 (by decide)
   proof51item47
   proof51item48)
   (combineRun10 56 29 1627 570470 30015 39 (by decide)
   proof51item49
   proof51item50)))
   (combineRun10 56 29 1627 600485 120060 41 (by decide)
   (combineRun10 56 29 1627 600485 60030 40 (by decide)
   (combineRun10 56 29 1627 600485 30015 39 (by decide)
   proof51item51
   proof51item52)
   (combineRun10 56 29 1627 630500 30015 39 (by decide)
   proof51item53
   proof51item54))
   (combineRun10 56 29 1627 660515 60030 40 (by decide)
   (combineRun10 56 29 1627 660515 30015 39 (by decide)
   proof51item55
   proof51item56)
   (combineRun10 56 29 1627 690530 30015 39 (by decide)
   proof51item57
   (combineRun10 56 29 1627 705537 15008 38 (by decide)
   proof51item58
   proof51item59)))))
   (combineRun10 56 29 1627 720545 240120 42 (by decide)
   (combineRun10 56 29 1627 720545 120060 41 (by decide)
   (combineRun10 56 29 1627 720545 60030 40 (by decide)
   (combineRun10 56 29 1627 720545 30015 39 (by decide)
   (combineRun10 56 29 1627 720545 15007 38 (by decide)
   proof51item60
   proof51item61)
   (combineRun10 56 29 1627 735552 15008 38 (by decide)
   proof51item62
   proof51item63))
   (combineRun10 56 29 1627 750560 30015 39 (by decide)
   (combineRun10 56 29 1627 750560 15007 38 (by decide)
   proof51item64
   proof51item65)
   (combineRun10 56 29 1627 765567 15008 38 (by decide)
   proof51item66
   proof51item67)))
   (combineRun10 56 29 1627 780575 60030 40 (by decide)
   (combineRun10 56 29 1627 780575 30015 39 (by decide)
   (combineRun10 56 29 1627 780575 15007 38 (by decide)
   proof51item68
   proof51item69)
   (combineRun10 56 29 1627 795582 15008 38 (by decide)
   proof51item70
   proof51item71))
   (combineRun10 56 29 1627 810590 30015 39 (by decide)
   (combineRun10 56 29 1627 810590 15007 38 (by decide)
   proof51item72
   proof51item73)
   (combineRun10 56 29 1627 825597 15008 38 (by decide)
   proof51item74
   proof51item75))))
   proof51item76))
   proof51item77))
    (span_checked9 (testY10 56 29) 814 46 proof51item78)))
    (span_join9 (testY10 56 29) 860 956 1205
    (span_checked9 (testY10 56 29) 860 96 proof51item79)
    (span_join9 (testY10 56 29) 956 1064 1205
    (span_checked9 (testY10 56 29) 956 108 proof51item80)
    (span_checked9 (testY10 56 29) 1064 141 proof51item81))))
    (span_join9 (testY10 56 29) 1205 1665 3655
    (span_join9 (testY10 56 29) 1205 1353 1665
    (span_checked9 (testY10 56 29) 1205 148 proof51item82)
    (span_join9 (testY10 56 29) 1353 1485 1665
    (span_checked9 (testY10 56 29) 1353 132 proof51item83)
    (span_checked9 (testY10 56 29) 1485 180 proof51item84)))
    (span_join9 (testY10 56 29) 1665 1971 3655
    (span_checked9 (testY10 56 29) 1665 306 proof51item85)
    (span_join9 (testY10 56 29) 1971 3239 3655
    (span_checked9 (testY10 56 29) 1971 1268 proof51item86)
    (span_checked9 (testY10 56 29) 3239 416 proof51item87)))))))
    (span_join9 (testX10 56) 7 9 57
    (span_checked9 (testX10 56) 7 2 proof51item88)
    (span_checked9 (testX10 56) 9 48 proof51item89)))

theorem lowLayer57 : Span9 layer10 57 58 :=
  spanLayer10 57 58 (by decide +kernel)
  (span_join9 (testX10 57) 0 7 58
    (span_join9 (testX10 57) 0 6 7
    (span_checked9 (testX10 57) 0 6 proof57item0)
    (spanXofY10 57 6 29 3307 11571 (by decide +kernel)
  (span_join9 (testY10 57 29) 3307 3834 14878
    (span_join9 (testY10 57 29) 3307 3345 3834
    (span_join9 (testY10 57 29) 3307 3329 3345
    (span_join9 (testY10 57 29) 3307 3318 3329
    (span_join9 (testY10 57 29) 3307 3309 3318
    (span_checked9 (testY10 57 29) 3307 2 proof57item1)
    (span_join9 (testY10 57 29) 3309 3310 3318
    (spanYofT10 57 29 3309 6619 3979569 7956130 (by decide +kernel)
  (combineRun10 57 29 6619 3979569 7956130 44 (by decide)
   (combineRun10 57 29 6619 3979569 3978065 43 (by decide)
   (combineRun10 57 29 6619 3979569 1989032 42 (by decide)
   (combineRun10 57 29 6619 3979569 994516 41 (by decide)
   (combineRun10 57 29 6619 3979569 497258 40 (by decide)
   (combineRun10 57 29 6619 3979569 248629 39 (by decide)
   (combineRun10 57 29 6619 3979569 124314 38 (by decide)
   (combineRun10 57 29 6619 3979569 62157 37 (by decide)
   (combineRun10 57 29 6619 3979569 31078 36 (by decide)
   (combineRun10 57 29 6619 3979569 15539 35 (by decide)
   (combineRun10 57 29 6619 3979569 7769 34 (by decide)
   proof57item2
   proof57item3)
   (combineRun10 57 29 6619 3987338 7770 34 (by decide)
   proof57item4
   proof57item5))
   (combineRun10 57 29 6619 3995108 15539 35 (by decide)
   (combineRun10 57 29 6619 3995108 7769 34 (by decide)
   proof57item6
   proof57item7)
   (combineRun10 57 29 6619 4002877 7770 34 (by decide)
   proof57item8
   proof57item9)))
   (combineRun10 57 29 6619 4010647 31079 36 (by decide)
   (combineRun10 57 29 6619 4010647 15539 35 (by decide)
   (combineRun10 57 29 6619 4010647 7769 34 (by decide)
   proof57item10
   proof57item11)
   (combineRun10 57 29 6619 4018416 7770 34 (by decide)
   proof57item12
   proof57item13))
   (combineRun10 57 29 6619 4026186 15540 35 (by decide)
   (combineRun10 57 29 6619 4026186 7770 34 (by decide)
   proof57item14
   proof57item15)
   proof57item16)))
   (combineRun10 57 29 6619 4041726 62157 37 (by decide)
   (combineRun10 57 29 6619 4041726 31078 36 (by decide)
   (combineRun10 57 29 6619 4041726 15539 35 (by decide)
   proof57item17
   proof57item18)
   (combineRun10 57 29 6619 4057265 15539 35 (by decide)
   proof57item19
   proof57item20))
   (combineRun10 57 29 6619 4072804 31079 36 (by decide)
   proof57item21
   proof57item22)))
   (combineRun10 57 29 6619 4103883 124315 38 (by decide)
   (combineRun10 57 29 6619 4103883 62157 37 (by decide)
   (combineRun10 57 29 6619 4103883 31078 36 (by decide)
   proof57item23
   proof57item24)
   proof57item25)
   (combineRun10 57 29 6619 4166040 62158 37 (by decide)
   proof57item26
   proof57item27)))
   (combineRun10 57 29 6619 4228198 248629 39 (by decide)
   (combineRun10 57 29 6619 4228198 124314 38 (by decide)
   proof57item28
   proof57item29)
   (combineRun10 57 29 6619 4352512 124315 38 (by decide)
   proof57item30
   proof57item31)))
   (combineRun10 57 29 6619 4476827 497258 40 (by decide)
   (combineRun10 57 29 6619 4476827 248629 39 (by decide)
   proof57item32
   proof57item33)
   (combineRun10 57 29 6619 4725456 248629 39 (by decide)
   proof57item34
   proof57item35)))
   (combineRun10 57 29 6619 4974085 994516 41 (by decide)
   (combineRun10 57 29 6619 4974085 497258 40 (by decide)
   (combineRun10 57 29 6619 4974085 248629 39 (by decide)
   proof57item36
   proof57item37)
   (combineRun10 57 29 6619 5222714 248629 39 (by decide)
   proof57item38
   proof57item39))
   (combineRun10 57 29 6619 5471343 497258 40 (by decide)
   (combineRun10 57 29 6619 5471343 248629 39 (by decide)
   proof57item40
   proof57item41)
   (combineRun10 57 29 6619 5719972 248629 39 (by decide)
   proof57item42
   proof57item43))))
   (combineRun10 57 29 6619 5968601 1989033 42 (by decide)
   (combineRun10 57 29 6619 5968601 994516 41 (by decide)
   (combineRun10 57 29 6619 5968601 497258 40 (by decide)
   (combineRun10 57 29 6619 5968601 248629 39 (by decide)
   proof57item44
   proof57item45)
   (combineRun10 57 29 6619 6217230 248629 39 (by decide)
   proof57item46
   proof57item47))
   (combineRun10 57 29 6619 6465859 497258 40 (by decide)
   (combineRun10 57 29 6619 6465859 248629 39 (by decide)
   proof57item48
   proof57item49)
   (combineRun10 57 29 6619 6714488 248629 39 (by decide)
   proof57item50
   proof57item51)))
   proof57item52))
   proof57item53))
    (span_checked9 (testY10 57 29) 3310 8 proof57item54)))
    (span_join9 (testY10 57 29) 3318 3326 3329
    (span_join9 (testY10 57 29) 3318 3319 3326
    (spanYofT10 57 29 3318 6637 933877 1867049 (by decide +kernel)
  (combineRun10 57 29 6637 933877 1867049 44 (by decide)
   (combineRun10 57 29 6637 933877 933524 43 (by decide)
   (combineRun10 57 29 6637 933877 466762 42 (by decide)
   (combineRun10 57 29 6637 933877 233381 41 (by decide)
   (combineRun10 57 29 6637 933877 116690 40 (by decide)
   (combineRun10 57 29 6637 933877 58345 39 (by decide)
   (combineRun10 57 29 6637 933877 29172 38 (by decide)
   (combineRun10 57 29 6637 933877 14586 37 (by decide)
   (combineRun10 57 29 6637 933877 7293 36 (by decide)
   proof57item55
   proof57item56)
   (combineRun10 57 29 6637 941170 7293 36 (by decide)
   proof57item57
   proof57item58))
   (combineRun10 57 29 6637 948463 14586 37 (by decide)
   proof57item59
   proof57item60))
   (combineRun10 57 29 6637 963049 29173 38 (by decide)
   proof57item61
   proof57item62))
   (combineRun10 57 29 6637 992222 58345 39 (by decide)
   proof57item63
   proof57item64))
   (combineRun10 57 29 6637 1050567 116691 40 (by decide)
   proof57item65
   proof57item66))
   (combineRun10 57 29 6637 1167258 233381 41 (by decide)
   (combineRun10 57 29 6637 1167258 116690 40 (by decide)
   proof57item67
   proof57item68)
   (combineRun10 57 29 6637 1283948 116691 40 (by decide)
   proof57item69
   proof57item70)))
   (combineRun10 57 29 6637 1400639 466762 42 (by decide)
   (combineRun10 57 29 6637 1400639 233381 41 (by decide)
   (combineRun10 57 29 6637 1400639 116690 40 (by decide)
   proof57item71
   proof57item72)
   (combineRun10 57 29 6637 1517329 116691 40 (by decide)
   proof57item73
   proof57item74))
   proof57item75))
   proof57item76))
    (span_checked9 (testY10 57 29) 3319 7 proof57item77))
    (span_join9 (testY10 57 29) 3326 3327 3329
    (spanYofT10 57 29 3326 6653 556934 1113448 (by decide +kernel)
  (combineRun10 57 29 6653 556934 1113448 44 (by decide)
   (combineRun10 57 29 6653 556934 556724 43 (by decide)
   (combineRun10 57 29 6653 556934 278362 42 (by decide)
   (combineRun10 57 29 6653 556934 139181 41 (by decide)
   (combineRun10 57 29 6653 556934 69590 40 (by decide)
   (combineRun10 57 29 6653 556934 34795 39 (by decide)
   (combineRun10 57 29 6653 556934 17397 38 (by decide)
   (combineRun10 57 29 6653 556934 8698 37 (by decide)
   proof57item78
   proof57item79)
   proof57item80)
   proof57item81)
   proof57item82)
   proof57item83)
   proof57item84)
   proof57item85)
   proof57item86))
    (span_checked9 (testY10 57 29) 3327 2 proof57item87))))
    (span_join9 (testY10 57 29) 3329 3337 3345
    (span_join9 (testY10 57 29) 3329 3331 3337
    (span_join9 (testY10 57 29) 3329 3330 3331
    (spanYofT10 57 29 3329 6659 483928 967490 (by decide +kernel)
  (combineRun10 57 29 6659 483928 967490 44 (by decide)
   (combineRun10 57 29 6659 483928 483745 43 (by decide)
   (combineRun10 57 29 6659 483928 241872 42 (by decide)
   (combineRun10 57 29 6659 483928 120936 41 (by decide)
   (combineRun10 57 29 6659 483928 60468 40 (by decide)
   (combineRun10 57 29 6659 483928 30234 39 (by decide)
   (combineRun10 57 29 6659 483928 15117 38 (by decide)
   (combineRun10 57 29 6659 483928 7558 37 (by decide)
   proof57item88
   proof57item89)
   proof57item90)
   proof57item91)
   proof57item92)
   proof57item93)
   proof57item94)
   proof57item95)
   proof57item96))
    (spanYofT10 57 29 3330 6661 463691 927032 (by decide +kernel)
  (combineRun10 57 29 6661 463691 927032 44 (by decide)
   (combineRun10 57 29 6661 463691 463516 43 (by decide)
   (combineRun10 57 29 6661 463691 231758 42 (by decide)
   (combineRun10 57 29 6661 463691 115879 41 (by decide)
   (combineRun10 57 29 6661 463691 57939 40 (by decide)
   (combineRun10 57 29 6661 463691 28969 39 (by decide)
   proof57item97
   proof57item98)
   proof57item99)
   proof57item100)
   proof57item101)
   proof57item102)
   proof57item103)))
    (span_join9 (testY10 57 29) 3331 3336 3337
    (span_checked9 (testY10 57 29) 3331 5 proof57item104)
    (spanYofT10 57 29 3336 6673 370840 741400 (by decide +kernel)
  (combineRun10 57 29 6673 370840 741400 44 (by decide)
   (combineRun10 57 29 6673 370840 370700 43 (by decide)
   (combineRun10 57 29 6673 370840 185350 42 (by decide)
   (combineRun10 57 29 6673 370840 92675 41 (by decide)
   (combineRun10 57 29 6673 370840 46337 40 (by decide)
   (combineRun10 57 29 6673 370840 23168 39 (by decide)
   proof57item105
   proof57item106)
   proof57item107)
   proof57item108)
   proof57item109)
   proof57item110)
   proof57item111))))
    (span_join9 (testY10 57 29) 3337 3340 3345
    (span_join9 (testY10 57 29) 3337 3339 3340
    (span_checked9 (testY10 57 29) 3337 2 proof57item112)
    (spanYofT10 57 29 3339 6679 337172 674091 (by decide +kernel)
  (combineRun10 57 29 6679 337172 674091 44 (by decide)
   (combineRun10 57 29 6679 337172 337045 43 (by decide)
   (combineRun10 57 29 6679 337172 168522 42 (by decide)
   (combineRun10 57 29 6679 337172 84261 41 (by decide)
   proof57item113
   proof57item114)
   proof57item115)
   proof57item116)
   proof57item117)))
    (span_join9 (testY10 57 29) 3340 3344 3345
    (span_checked9 (testY10 57 29) 3340 4 proof57item118)
    (spanYofT10 57 29 3344 6689 292952 585682 (by decide +kernel)
  (combineRun10 57 29 6689 292952 585682 44 (by decide)
   (combineRun10 57 29 6689 292952 292841 43 (by decide)
   (combineRun10 57 29 6689 292952 146420 42 (by decide)
   (combineRun10 57 29 6689 292952 73210 41 (by decide)
   proof57item119
   proof57item120)
   proof57item121)
   proof57item122)
   proof57item123))))))
    (span_join9 (testY10 57 29) 3345 3396 3834
    (span_join9 (testY10 57 29) 3345 3359 3396
    (span_join9 (testY10 57 29) 3345 3351 3359
    (span_join9 (testY10 57 29) 3345 3350 3351
    (span_checked9 (testY10 57 29) 3345 5 proof57item124)
    (span_checked9 (testY10 57 29) 3350 1 proof57item125))
    (span_join9 (testY10 57 29) 3351 3354 3359
    (span_checked9 (testY10 57 29) 3351 3 proof57item126)
    (span_checked9 (testY10 57 29) 3354 5 proof57item127)))
    (span_join9 (testY10 57 29) 3359 3368 3396
    (span_join9 (testY10 57 29) 3359 3366 3368
    (span_checked9 (testY10 57 29) 3359 7 proof57item128)
    (span_checked9 (testY10 57 29) 3366 2 proof57item129))
    (span_join9 (testY10 57 29) 3368 3381 3396
    (span_checked9 (testY10 57 29) 3368 13 proof57item130)
    (span_checked9 (testY10 57 29) 3381 15 proof57item131))))
    (span_join9 (testY10 57 29) 3396 3528 3834
    (span_join9 (testY10 57 29) 3396 3441 3528
    (span_join9 (testY10 57 29) 3396 3416 3441
    (span_checked9 (testY10 57 29) 3396 20 proof57item132)
    (span_checked9 (testY10 57 29) 3416 25 proof57item133))
    (span_join9 (testY10 57 29) 3441 3480 3528
    (span_checked9 (testY10 57 29) 3441 39 proof57item134)
    (span_checked9 (testY10 57 29) 3480 48 proof57item135)))
    (span_join9 (testY10 57 29) 3528 3705 3834
    (span_join9 (testY10 57 29) 3528 3609 3705
    (span_checked9 (testY10 57 29) 3528 81 proof57item136)
    (span_checked9 (testY10 57 29) 3609 96 proof57item137))
    (span_join9 (testY10 57 29) 3705 3773 3834
    (span_checked9 (testY10 57 29) 3705 68 proof57item138)
    (span_checked9 (testY10 57 29) 3773 61 proof57item139))))))
    (span_join9 (testY10 57 29) 3834 5543 14878
    (span_join9 (testY10 57 29) 3834 4481 5543
    (span_join9 (testY10 57 29) 3834 4109 4481
    (span_join9 (testY10 57 29) 3834 3926 4109
    (span_checked9 (testY10 57 29) 3834 92 proof57item140)
    (span_join9 (testY10 57 29) 3926 4008 4109
    (span_checked9 (testY10 57 29) 3926 82 proof57item141)
    (span_checked9 (testY10 57 29) 4008 101 proof57item142)))
    (span_join9 (testY10 57 29) 4109 4299 4481
    (span_join9 (testY10 57 29) 4109 4194 4299
    (span_checked9 (testY10 57 29) 4109 85 proof57item143)
    (span_checked9 (testY10 57 29) 4194 105 proof57item144))
    (span_join9 (testY10 57 29) 4299 4373 4481
    (span_checked9 (testY10 57 29) 4299 74 proof57item145)
    (span_checked9 (testY10 57 29) 4373 108 proof57item146))))
    (span_join9 (testY10 57 29) 4481 4941 5543
    (span_join9 (testY10 57 29) 4481 4709 4941
    (span_join9 (testY10 57 29) 4481 4593 4709
    (span_checked9 (testY10 57 29) 4481 112 proof57item147)
    (span_checked9 (testY10 57 29) 4593 116 proof57item148))
    (span_join9 (testY10 57 29) 4709 4821 4941
    (span_checked9 (testY10 57 29) 4709 112 proof57item149)
    (span_checked9 (testY10 57 29) 4821 120 proof57item150)))
    (span_join9 (testY10 57 29) 4941 5238 5543
    (span_join9 (testY10 57 29) 4941 5088 5238
    (span_checked9 (testY10 57 29) 4941 147 proof57item151)
    (span_checked9 (testY10 57 29) 5088 150 proof57item152))
    (span_join9 (testY10 57 29) 5238 5388 5543
    (span_checked9 (testY10 57 29) 5238 150 proof57item153)
    (span_checked9 (testY10 57 29) 5388 155 proof57item154)))))
    (span_join9 (testY10 57 29) 5543 6879 14878
    (span_join9 (testY10 57 29) 5543 6140 6879
    (span_join9 (testY10 57 29) 5543 5849 6140
    (span_join9 (testY10 57 29) 5543 5689 5849
    (span_checked9 (testY10 57 29) 5543 146 proof57item155)
    (span_checked9 (testY10 57 29) 5689 160 proof57item156))
    (span_join9 (testY10 57 29) 5849 5984 6140
    (span_checked9 (testY10 57 29) 5849 135 proof57item157)
    (span_checked9 (testY10 57 29) 5984 156 proof57item158)))
    (span_join9 (testY10 57 29) 6140 6461 6879
    (span_join9 (testY10 57 29) 6140 6309 6461
    (span_checked9 (testY10 57 29) 6140 169 proof57item159)
    (span_checked9 (testY10 57 29) 6309 152 proof57item160))
    (span_join9 (testY10 57 29) 6461 6668 6879
    (span_checked9 (testY10 57 29) 6461 207 proof57item161)
    (span_checked9 (testY10 57 29) 6668 211 proof57item162))))
    (span_join9 (testY10 57 29) 6879 8264 14878
    (span_join9 (testY10 57 29) 6879 7565 8264
    (span_join9 (testY10 57 29) 6879 7223 7565
    (span_checked9 (testY10 57 29) 6879 344 proof57item163)
    (span_checked9 (testY10 57 29) 7223 342 proof57item164))
    (span_join9 (testY10 57 29) 7565 7880 8264
    (span_checked9 (testY10 57 29) 7565 315 proof57item165)
    (span_checked9 (testY10 57 29) 7880 384 proof57item166)))
    (span_join9 (testY10 57 29) 8264 9048 14878
    (span_join9 (testY10 57 29) 8264 8666 9048
    (span_checked9 (testY10 57 29) 8264 402 proof57item167)
    (span_checked9 (testY10 57 29) 8666 382 proof57item168))
    (span_join9 (testY10 57 29) 9048 13124 14878
    (span_checked9 (testY10 57 29) 9048 4076 proof57item169)
    (span_checked9 (testY10 57 29) 13124 1754 proof57item170)))))))))
    (span_join9 (testX10 57) 7 9 58
    (span_checked9 (testX10 57) 7 2 proof57item171)
    (span_checked9 (testX10 57) 9 49 proof57item172)))

theorem lowLayer58 : Span9 layer10 58 59 :=
  spanLayer10 58 59 (by decide +kernel)
  (span_join9 (testX10 58) 0 12 59
    (span_join9 (testX10 58) 0 9 12
    (span_checked9 (testX10 58) 0 9 proof58item0)
    (span_checked9 (testX10 58) 9 3 proof58item1))
    (span_join9 (testX10 58) 12 14 59
    (span_checked9 (testX10 58) 12 2 proof58item2)
    (span_checked9 (testX10 58) 14 45 proof58item3)))

theorem lowLayer59 : Span9 layer10 59 60 :=
  spanLayer10 59 60 (by decide +kernel)
  (span_join9 (testX10 59) 0 9 60
    (span_checked9 (testX10 59) 0 9 proof58item4)
    (span_join9 (testX10 59) 9 38 60
    (span_checked9 (testX10 59) 9 29 proof58item5)
    (span_checked9 (testX10 59) 38 22 proof58item6)))

theorem lowLayer60 : Span9 layer10 60 61 :=
  spanLayer10 60 61 (by decide +kernel)
  (span_join9 (testX10 60) 0 9 61
    (span_checked9 (testX10 60) 0 9 proof58item7)
    (span_join9 (testX10 60) 9 21 61
    (span_checked9 (testX10 60) 9 12 proof58item8)
    (span_checked9 (testX10 60) 21 40 proof58item9)))

theorem lowLayer61 : Span9 layer10 61 62 :=
  spanLayer10 61 62 (by decide +kernel)
  (span_join9 (testX10 61) 0 8 62
    (span_checked9 (testX10 61) 0 8 proof58item10)
    (span_join9 (testX10 61) 8 9 62
    (spanXofY10 61 8 37 126 444 (by decide +kernel)
  (span_join9 (testY10 61 37) 126 251 570
    (span_checked9 (testY10 61 37) 126 125 proof58item11)
    (span_checked9 (testY10 61 37) 251 319 proof58item12)))
    (span_checked9 (testX10 61) 9 53 proof58item13)))

theorem lowLayer62 : Span9 layer10 62 63 :=
  spanLayer10 62 63 (by decide +kernel)
  (span_join9 (testX10 62) 0 8 63
    (span_checked9 (testX10 62) 0 8 proof58item14)
    (span_join9 (testX10 62) 8 9 63
    (spanXofY10 62 8 37 140 493 (by decide +kernel)
  (span_join9 (testY10 62 37) 140 239 633
    (span_checked9 (testY10 62 37) 140 99 proof58item15)
    (span_checked9 (testY10 62 37) 239 394 proof58item16)))
    (span_checked9 (testX10 62) 9 54 proof58item17)))

theorem lowLayer63 : Span9 layer10 63 64 :=
  spanLayer10 63 64 (by decide +kernel)
  (span_join9 (testX10 63) 0 9 64
    (span_join9 (testX10 63) 0 8 9
    (span_checked9 (testX10 63) 0 8 proof58item18)
    (spanXofY10 63 8 37 157 551 (by decide +kernel)
  (span_join9 (testY10 63 37) 157 306 708
    (span_checked9 (testY10 63 37) 157 149 proof58item19)
    (span_checked9 (testY10 63 37) 306 402 proof58item20))))
    (span_join9 (testX10 63) 9 23 64
    (span_checked9 (testX10 63) 9 14 proof58item21)
    (span_checked9 (testX10 63) 23 41 proof58item22)))

theorem lowLayer64 : Span9 layer10 64 65 :=
  spanLayer10 64 65 (by decide +kernel)
  (span_join9 (testX10 64) 0 8 65
    (span_checked9 (testX10 64) 0 8 proof58item23)
    (span_join9 (testX10 64) 8 9 65
    (spanXofY10 64 8 37 177 623 (by decide +kernel)
  (span_join9 (testY10 64 37) 177 315 800
    (span_checked9 (testY10 64 37) 177 138 proof58item24)
    (span_checked9 (testY10 64 37) 315 485 proof58item25)))
    (span_checked9 (testX10 64) 9 56 proof58item26)))

theorem lowLayer65 : Span9 layer10 65 66 :=
  spanLayer10 65 66 (by decide +kernel)
  (span_join9 (testX10 65) 0 9 66
    (span_join9 (testX10 65) 0 8 9
    (span_checked9 (testX10 65) 0 8 proof58item27)
    (spanXofY10 65 8 37 203 712 (by decide +kernel)
  (span_join9 (testY10 65 37) 203 340 915
    (span_checked9 (testY10 65 37) 203 137 proof58item28)
    (span_checked9 (testY10 65 37) 340 575 proof58item29))))
    (span_join9 (testX10 65) 9 38 66
    (span_checked9 (testX10 65) 9 29 proof58item30)
    (span_checked9 (testX10 65) 38 28 proof58item31)))

theorem lowLayer66 : Span9 layer10 66 67 :=
  spanLayer10 66 67 (by decide +kernel)
  (span_join9 (testX10 66) 0 8 67
    (span_checked9 (testX10 66) 0 8 proof58item32)
    (span_join9 (testX10 66) 8 9 67
    (spanXofY10 66 8 37 236 828 (by decide +kernel)
  (span_join9 (testY10 66 37) 236 384 1064
    (span_checked9 (testY10 66 37) 236 148 proof58item33)
    (span_checked9 (testY10 66 37) 384 680 proof58item34)))
    (span_checked9 (testX10 66) 9 58 proof58item35)))

theorem lowLayer67 : Span9 layer10 67 68 :=
  spanLayer10 67 68 (by decide +kernel)
  (span_join9 (testX10 67) 0 8 68
    (span_checked9 (testX10 67) 0 8 proof58item36)
    (span_join9 (testX10 67) 8 9 68
    (spanXofY10 67 8 37 280 983 (by decide +kernel)
  (span_join9 (testY10 67 37) 280 387 1263
    (span_checked9 (testY10 67 37) 280 107 proof58item37)
    (span_join9 (testY10 67 37) 387 546 1263
    (span_checked9 (testY10 67 37) 387 159 proof58item38)
    (span_checked9 (testY10 67 37) 546 717 proof58item39))))
    (span_checked9 (testX10 67) 9 59 proof58item40)))

theorem lowLayer68 : Span9 layer10 68 69 :=
  spanLayer10 68 69 (by decide +kernel)
  (span_join9 (testX10 68) 0 8 69
    (span_checked9 (testX10 68) 0 8 proof58item41)
    (span_join9 (testX10 68) 8 9 69
    (spanXofY10 68 8 37 343 1201 (by decide +kernel)
  (span_join9 (testY10 68 37) 343 491 1544
    (span_checked9 (testY10 68 37) 343 148 proof58item42)
    (span_join9 (testY10 68 37) 491 644 1544
    (span_checked9 (testY10 68 37) 491 153 proof58item43)
    (span_checked9 (testY10 68 37) 644 900 proof58item44))))
    (span_checked9 (testX10 68) 9 60 proof58item45)))

theorem lowLayer69 : Span9 layer10 69 70 :=
  spanLayer10 69 70 (by decide +kernel)
  (span_join9 (testX10 69) 0 8 70
    (span_checked9 (testX10 69) 0 8 proof58item46)
    (span_join9 (testX10 69) 8 9 70
    (spanXofY10 69 8 37 437 1533 (by decide +kernel)
  (span_join9 (testY10 69 37) 437 644 1970
    (span_join9 (testY10 69 37) 437 531 644
    (span_checked9 (testY10 69 37) 437 94 proof58item47)
    (span_checked9 (testY10 69 37) 531 113 proof58item48))
    (span_join9 (testY10 69 37) 644 798 1970
    (span_checked9 (testY10 69 37) 644 154 proof58item49)
    (span_checked9 (testY10 69 37) 798 1172 proof58item50))))
    (span_checked9 (testX10 69) 9 61 proof58item51)))

theorem lowLayer70 : Span9 layer10 70 71 :=
  spanLayer10 70 72 (by decide +kernel)
  (span_join9 (testX10 70) 0 9 72
    (span_join9 (testX10 70) 0 8 9
    (span_checked9 (testX10 70) 0 8 proof58item52)
    (spanXofY10 70 8 37 597 2093 (by decide +kernel)
  (span_join9 (testY10 70 37) 597 833 2690
    (span_join9 (testY10 70 37) 597 723 833
    (span_checked9 (testY10 70 37) 597 126 proof58item53)
    (span_checked9 (testY10 70 37) 723 110 proof58item54))
    (span_join9 (testY10 70 37) 833 989 2690
    (span_checked9 (testY10 70 37) 833 156 proof58item55)
    (span_join9 (testY10 70 37) 989 1125 2690
    (span_checked9 (testY10 70 37) 989 136 proof58item56)
    (span_checked9 (testY10 70 37) 1125 1565 proof58item57))))))
    (span_join9 (testX10 70) 9 38 72
    (span_checked9 (testX10 70) 9 29 proof58item58)
    (span_checked9 (testX10 70) 38 34 proof58item59)))

theorem lowLayer71 : Span9 layer10 71 72 :=
  spanLayer10 71 73 (by decide +kernel)
  (span_join9 (testX10 71) 0 8 73
    (span_checked9 (testX10 71) 0 8 proof71item0)
    (span_join9 (testX10 71) 8 9 73
    (spanXofY10 71 8 37 927 3246 (by decide +kernel)
  (span_join9 (testY10 71 37) 927 1451 4173
    (span_join9 (testY10 71 37) 927 1155 1451
    (span_join9 (testY10 71 37) 927 1026 1155
    (span_checked9 (testY10 71 37) 927 99 proof71item1)
    (span_checked9 (testY10 71 37) 1026 129 proof71item2))
    (span_join9 (testY10 71 37) 1155 1316 1451
    (span_checked9 (testY10 71 37) 1155 161 proof71item3)
    (span_checked9 (testY10 71 37) 1316 135 proof71item4)))
    (span_join9 (testY10 71 37) 1451 1769 4173
    (span_join9 (testY10 71 37) 1451 1629 1769
    (span_checked9 (testY10 71 37) 1451 178 proof71item5)
    (span_checked9 (testY10 71 37) 1629 140 proof71item6))
    (span_join9 (testY10 71 37) 1769 1916 4173
    (span_checked9 (testY10 71 37) 1769 147 proof71item7)
    (span_checked9 (testY10 71 37) 1916 2257 proof71item8)))))
    (span_checked9 (testX10 71) 9 64 proof71item9)))

theorem lowLayer72 : Span9 layer10 72 73 :=
  spanLayer10 72 74 (by decide +kernel)
  (span_join9 (testX10 72) 0 9 74
    (span_join9 (testX10 72) 0 8 9
    (span_checked9 (testX10 72) 0 8 proof71item10)
    (spanXofY10 72 8 37 1998 6994 (by decide +kernel)
  (span_join9 (testY10 72 37) 1998 2976 8992
    (span_join9 (testY10 72 37) 1998 2055 2976
    (span_join9 (testY10 72 37) 1998 2001 2055
    (span_join9 (testY10 72 37) 1998 2000 2001
    (span_checked9 (testY10 72 37) 1998 2 proof71item11)
    (spanYofT10 72 37 2000 4001 1827431 3653777 (by decide +kernel)
  (combineRun10 72 37 4001 1827431 3653777 44 (by decide)
   (combineRun10 72 37 4001 1827431 1826888 43 (by decide)
   (combineRun10 72 37 4001 1827431 913444 42 (by decide)
   (combineRun10 72 37 4001 1827431 456722 41 (by decide)
   (combineRun10 72 37 4001 1827431 228361 40 (by decide)
   (combineRun10 72 37 4001 1827431 114180 39 (by decide)
   (combineRun10 72 37 4001 1827431 57090 38 (by decide)
   (combineRun10 72 37 4001 1827431 28545 37 (by decide)
   (combineRun10 72 37 4001 1827431 14272 36 (by decide)
   (combineRun10 72 37 4001 1827431 7136 35 (by decide)
   proof71item12
   proof71item13)
   proof71item14)
   proof71item15)
   proof71item16)
   proof71item17)
   proof71item18)
   proof71item19)
   proof71item20)
   proof71item21)
   proof71item22)))
    (span_join9 (testY10 72 37) 2001 2002 2055
    (spanYofT10 72 37 2001 4003 1254725 2508706 (by decide +kernel)
  (combineRun10 72 37 4003 1254725 2508706 44 (by decide)
   (combineRun10 72 37 4003 1254725 1254353 43 (by decide)
   (combineRun10 72 37 4003 1254725 627176 42 (by decide)
   proof71item23
   proof71item24)
   proof71item25)
   proof71item26))
    (span_join9 (testY10 72 37) 2002 2010 2055
    (span_checked9 (testY10 72 37) 2002 8 proof71item27)
    (span_checked9 (testY10 72 37) 2010 45 proof71item28))))
    (span_join9 (testY10 72 37) 2055 2475 2976
    (span_join9 (testY10 72 37) 2055 2168 2475
    (span_checked9 (testY10 72 37) 2055 113 proof71item29)
    (span_join9 (testY10 72 37) 2168 2321 2475
    (span_checked9 (testY10 72 37) 2168 153 proof71item30)
    (span_checked9 (testY10 72 37) 2321 154 proof71item31)))
    (span_join9 (testY10 72 37) 2475 2618 2976
    (span_checked9 (testY10 72 37) 2475 143 proof71item32)
    (span_join9 (testY10 72 37) 2618 2823 2976
    (span_checked9 (testY10 72 37) 2618 205 proof71item33)
    (span_checked9 (testY10 72 37) 2823 153 proof71item34)))))
    (span_join9 (testY10 72 37) 2976 3968 8992
    (span_join9 (testY10 72 37) 2976 3441 3968
    (span_join9 (testY10 72 37) 2976 3134 3441
    (span_checked9 (testY10 72 37) 2976 158 proof71item35)
    (span_join9 (testY10 72 37) 3134 3284 3441
    (span_checked9 (testY10 72 37) 3134 150 proof71item36)
    (span_checked9 (testY10 72 37) 3284 157 proof71item37)))
    (span_join9 (testY10 72 37) 3441 3623 3968
    (span_checked9 (testY10 72 37) 3441 182 proof71item38)
    (span_join9 (testY10 72 37) 3623 3803 3968
    (span_checked9 (testY10 72 37) 3623 180 proof71item39)
    (span_checked9 (testY10 72 37) 3803 165 proof71item40))))
    (span_join9 (testY10 72 37) 3968 5003 8992
    (span_join9 (testY10 72 37) 3968 4286 5003
    (span_checked9 (testY10 72 37) 3968 318 proof71item41)
    (span_join9 (testY10 72 37) 4286 4640 5003
    (span_checked9 (testY10 72 37) 4286 354 proof71item42)
    (span_checked9 (testY10 72 37) 4640 363 proof71item43)))
    (span_join9 (testY10 72 37) 5003 5394 8992
    (span_checked9 (testY10 72 37) 5003 391 proof71item44)
    (span_join9 (testY10 72 37) 5394 8944 8992
    (span_checked9 (testY10 72 37) 5394 3550 proof71item45)
    (span_checked9 (testY10 72 37) 8944 48 proof71item46))))))))
    (span_join9 (testX10 72) 9 10 74
    (spanXofY10 72 9 41 227 795 (by decide +kernel)
  (span_join9 (testY10 72 41) 227 798 1022
    (span_checked9 (testY10 72 41) 227 571 proof71item47)
    (span_checked9 (testY10 72 41) 798 224 proof71item48)))
    (span_checked9 (testX10 72) 10 64 proof71item49)))

theorem lowLayer73 : Span9 layer10 73 74 :=
  spanLayer10 73 75 (by decide +kernel)
  (span_join9 (testX10 73) 0 17 75
    (span_checked9 (testX10 73) 0 17 proof71item50)
    (span_checked9 (testX10 73) 17 58 proof71item51))

theorem lowLayer74 : Span9 layer10 74 75 :=
  spanLayer10 74 76 (by decide +kernel)
  (span_join9 (testX10 74) 0 9 76
    (span_checked9 (testX10 74) 0 9 proof71item52)
    (span_join9 (testX10 74) 9 10 76
    (spanXofY10 74 9 41 303 1063 (by decide +kernel)
  (span_join9 (testY10 74 41) 303 323 1366
    (span_checked9 (testY10 74 41) 303 20 proof71item53)
    (span_checked9 (testY10 74 41) 323 1043 proof71item54)))
    (span_checked9 (testX10 74) 10 66 proof71item55)))

theorem lowLayer75 : Span9 layer10 75 76 :=
  spanLayer10 75 77 (by decide +kernel)
  (span_join9 (testX10 75) 0 9 77
    (span_checked9 (testX10 75) 0 9 proof71item56)
    (span_join9 (testX10 75) 9 10 77
    (spanXofY10 75 9 41 362 1266 (by decide +kernel)
  (span_join9 (testY10 75 41) 362 1538 1628
    (span_checked9 (testY10 75 41) 362 1176 proof71item57)
    (span_checked9 (testY10 75 41) 1538 90 proof71item58)))
    (span_checked9 (testX10 75) 10 67 proof71item59)))

theorem lowLayer76 : Span9 layer10 76 77 :=
  spanLayer10 76 78 (by decide +kernel)
  (span_join9 (testX10 76) 0 9 78
    (span_checked9 (testX10 76) 0 9 proof71item60)
    (span_join9 (testX10 76) 9 10 78
    (spanXofY10 76 9 41 445 1559 (by decide +kernel)
  (span_join9 (testY10 76 41) 445 1180 2004
    (span_checked9 (testY10 76 41) 445 735 proof71item61)
    (span_checked9 (testY10 76 41) 1180 824 proof71item62)))
    (span_checked9 (testX10 76) 10 68 proof71item63)))

theorem lowLayer77 : Span9 layer10 77 78 :=
  spanLayer10 77 79 (by decide +kernel)
  (span_join9 (testX10 77) 0 9 79
    (span_checked9 (testX10 77) 0 9 proof71item64)
    (span_join9 (testX10 77) 9 10 79
    (spanXofY10 77 9 41 574 2010 (by decide +kernel)
  (span_join9 (testY10 77 41) 574 690 2584
    (span_checked9 (testY10 77 41) 574 116 proof71item65)
    (span_join9 (testY10 77 41) 690 848 2584
    (span_checked9 (testY10 77 41) 690 158 proof71item66)
    (span_checked9 (testY10 77 41) 848 1736 proof71item67))))
    (span_checked9 (testX10 77) 10 69 proof71item68)))

theorem lowLayer78 : Span9 layer10 78 79 :=
  spanLayer10 78 80 (by decide +kernel)
  (span_join9 (testX10 78) 0 9 80
    (span_checked9 (testX10 78) 0 9 proof71item69)
    (span_join9 (testX10 78) 9 10 80
    (spanXofY10 78 9 41 799 2799 (by decide +kernel)
  (span_join9 (testY10 78 41) 799 1188 3598
    (span_join9 (testY10 78 41) 799 879 1188
    (span_checked9 (testY10 78 41) 799 80 proof71item70)
    (span_join9 (testY10 78 41) 879 1008 1188
    (span_checked9 (testY10 78 41) 879 129 proof71item71)
    (span_checked9 (testY10 78 41) 1008 180 proof71item72)))
    (span_join9 (testY10 78 41) 1188 1349 3598
    (span_checked9 (testY10 78 41) 1188 161 proof71item73)
    (span_join9 (testY10 78 41) 1349 1524 3598
    (span_checked9 (testY10 78 41) 1349 175 proof71item74)
    (span_checked9 (testY10 78 41) 1524 2074 proof71item75)))))
    (span_checked9 (testX10 78) 10 70 proof71item76)))

theorem lowLayer79 : Span9 layer10 79 80 :=
  spanLayer10 79 81 (by decide +kernel)
  (span_join9 (testX10 79) 0 9 81
    (span_checked9 (testX10 79) 0 9 proof71item77)
    (span_join9 (testX10 79) 9 10 81
    (spanXofY10 79 9 41 1296 4535 (by decide +kernel)
  (span_join9 (testY10 79 41) 1296 1869 5831
    (span_join9 (testY10 79 41) 1296 1394 1869
    (span_join9 (testY10 79 41) 1296 1297 1394
    (spanYofT10 79 41 1296 2593 2239891 4478573 (by decide +kernel)
  (combineRun10 79 41 2593 2239891 4478573 44 (by decide)
   (combineRun10 79 41 2593 2239891 2239286 43 (by decide)
   (combineRun10 79 41 2593 2239891 1119643 42 (by decide)
   (combineRun10 79 41 2593 2239891 559821 41 (by decide)
   (combineRun10 79 41 2593 2239891 279910 40 (by decide)
   (combineRun10 79 41 2593 2239891 139955 39 (by decide)
   (combineRun10 79 41 2593 2239891 69977 38 (by decide)
   (combineRun10 79 41 2593 2239891 34988 37 (by decide)
   proof71item78
   proof71item79)
   proof71item80)
   proof71item81)
   proof71item82)
   proof71item83)
   proof71item84)
   proof71item85)
   proof71item86))
    (span_checked9 (testY10 79 41) 1297 97 proof71item87))
    (span_join9 (testY10 79 41) 1394 1544 1869
    (span_checked9 (testY10 79 41) 1394 150 proof71item88)
    (span_join9 (testY10 79 41) 1544 1695 1869
    (span_checked9 (testY10 79 41) 1544 151 proof71item89)
    (span_checked9 (testY10 79 41) 1695 174 proof71item90))))
    (span_join9 (testY10 79 41) 1869 2366 5831
    (span_join9 (testY10 79 41) 1869 2024 2366
    (span_checked9 (testY10 79 41) 1869 155 proof71item91)
    (span_join9 (testY10 79 41) 2024 2220 2366
    (span_checked9 (testY10 79 41) 2024 196 proof71item92)
    (span_checked9 (testY10 79 41) 2220 146 proof71item93)))
    (span_join9 (testY10 79 41) 2366 2543 5831
    (span_checked9 (testY10 79 41) 2366 177 proof71item94)
    (span_join9 (testY10 79 41) 2543 5364 5831
    (span_checked9 (testY10 79 41) 2543 2821 proof71item95)
    (span_checked9 (testY10 79 41) 5364 467 proof71item96))))))
    (span_checked9 (testX10 79) 10 71 proof71item97)))

theorem lowLayer80 : Span9 layer10 80 81 :=
  spanLayer10 80 82 (by decide +kernel)
  (span_join9 (testX10 80) 0 9 82
    (span_checked9 (testX10 80) 0 9 proof71item98)
    (span_join9 (testX10 80) 9 10 82
    (spanXofY10 80 9 41 3280 11481 (by decide +kernel)
  (span_join9 (testY10 80 41) 3280 4895 14761
    (span_join9 (testY10 80 41) 3280 3660 4895
    (span_join9 (testY10 80 41) 3280 3288 3660
    (span_join9 (testY10 80 41) 3280 3281 3288
    (span_checked9 (testY10 80 41) 3280 1 proof71item99)
    (span_join9 (testY10 80 41) 3281 3282 3288
    (spanYofT10 80 41 3281 6563 10765645 21525546 (by decide +kernel)
  (combineRun10 80 41 6563 10765645 21525546 44 (by decide)
   (combineRun10 80 41 6563 10765645 10762773 43 (by decide)
   (combineRun10 80 41 6563 10765645 5381386 42 (by decide)
   (combineRun10 80 41 6563 10765645 2690693 41 (by decide)
   (combineRun10 80 41 6563 10765645 1345346 40 (by decide)
   (combineRun10 80 41 6563 10765645 672673 39 (by decide)
   (combineRun10 80 41 6563 10765645 336336 38 (by decide)
   (combineRun10 80 41 6563 10765645 168168 37 (by decide)
   (combineRun10 80 41 6563 10765645 84084 36 (by decide)
   (combineRun10 80 41 6563 10765645 42042 35 (by decide)
   (combineRun10 80 41 6563 10765645 21021 34 (by decide)
   (combineRun10 80 41 6563 10765645 10510 33 (by decide)
   proof71item100
   proof71item101)
   proof71item102)
   proof71item103)
   proof71item104)
   proof71item105)
   proof71item106)
   proof71item107)
   proof71item108)
   proof71item109)
   proof71item110)
   proof71item111)
   proof71item112))
    (span_checked9 (testY10 80 41) 3282 6 proof71item113)))
    (span_join9 (testY10 80 41) 3288 3359 3660
    (span_join9 (testY10 80 41) 3288 3289 3359
    (spanYofT10 80 41 3288 6577 1348441 2696165 (by decide +kernel)
  (combineRun10 80 41 6577 1348441 2696165 44 (by decide)
   (combineRun10 80 41 6577 1348441 1348082 43 (by decide)
   proof71item114
   proof71item115)
   proof71item116))
    (span_checked9 (testY10 80 41) 3289 70 proof71item117))
    (span_join9 (testY10 80 41) 3359 3498 3660
    (span_checked9 (testY10 80 41) 3359 139 proof71item118)
    (span_checked9 (testY10 80 41) 3498 162 proof71item119))))
    (span_join9 (testY10 80 41) 3660 4268 4895
    (span_join9 (testY10 80 41) 3660 3938 4268
    (span_join9 (testY10 80 41) 3660 3788 3938
    (span_checked9 (testY10 80 41) 3660 128 proof71item120)
    (span_checked9 (testY10 80 41) 3788 150 proof71item121))
    (span_join9 (testY10 80 41) 3938 4109 4268
    (span_checked9 (testY10 80 41) 3938 171 proof71item122)
    (span_checked9 (testY10 80 41) 4109 159 proof71item123)))
    (span_join9 (testY10 80 41) 4268 4568 4895
    (span_join9 (testY10 80 41) 4268 4403 4568
    (span_checked9 (testY10 80 41) 4268 135 proof71item124)
    (span_checked9 (testY10 80 41) 4403 165 proof71item125))
    (span_join9 (testY10 80 41) 4568 4730 4895
    (span_checked9 (testY10 80 41) 4568 162 proof71item126)
    (span_checked9 (testY10 80 41) 4730 165 proof71item127)))))
    (span_join9 (testY10 80 41) 4895 6288 14761
    (span_join9 (testY10 80 41) 4895 5606 6288
    (span_join9 (testY10 80 41) 4895 5228 5606
    (span_join9 (testY10 80 41) 4895 5069 5228
    (span_checked9 (testY10 80 41) 4895 174 proof71item128)
    (span_checked9 (testY10 80 41) 5069 159 proof71item129))
    (span_join9 (testY10 80 41) 5228 5418 5606
    (span_checked9 (testY10 80 41) 5228 190 proof71item130)
    (span_checked9 (testY10 80 41) 5418 188 proof71item131)))
    (span_join9 (testY10 80 41) 5606 5993 6288
    (span_join9 (testY10 80 41) 5606 5789 5993
    (span_checked9 (testY10 80 41) 5606 183 proof71item132)
    (span_checked9 (testY10 80 41) 5789 204 proof71item133))
    (span_join9 (testY10 80 41) 5993 6144 6288
    (span_checked9 (testY10 80 41) 5993 151 proof71item134)
    (span_checked9 (testY10 80 41) 6144 144 proof71item135))))
    (span_join9 (testY10 80 41) 6288 7415 14761
    (span_join9 (testY10 80 41) 6288 6708 7415
    (span_join9 (testY10 80 41) 6288 6483 6708
    (span_checked9 (testY10 80 41) 6288 195 proof71item136)
    (span_checked9 (testY10 80 41) 6483 225 proof71item137))
    (span_join9 (testY10 80 41) 6708 7043 7415
    (span_checked9 (testY10 80 41) 6708 335 proof71item138)
    (span_checked9 (testY10 80 41) 7043 372 proof71item139)))
    (span_join9 (testY10 80 41) 7415 8205 14761
    (span_join9 (testY10 80 41) 7415 7809 8205
    (span_checked9 (testY10 80 41) 7415 394 proof71item140)
    (span_checked9 (testY10 80 41) 7809 396 proof71item141))
    (span_join9 (testY10 80 41) 8205 10557 14761
    (span_checked9 (testY10 80 41) 8205 2352 proof71item142)
    (span_checked9 (testY10 80 41) 10557 4204 proof71item143)))))))
    (span_checked9 (testX10 80) 10 72 proof71item144)))

theorem lowLayer81 : Span9 layer10 81 82 :=
  spanLayer10 81 83 (by decide +kernel)
  (span_checked9 (testX10 81) 0 83 proof71item145)

theorem lowLayer82 : Span9 layer10 82 83 :=
  spanLayer10 82 84 (by decide +kernel)
  (span_checked9 (testX10 82) 0 84 proof71item146)

theorem lowComplete10 : Span9 layer10 13 83 :=
  (span_join9 layer10 13 48 83
    (span_join9 layer10 13 30 48
    (span_join9 layer10 13 21 30
    (span_join9 layer10 13 17 21
    (span_join9 layer10 13 15 17
    (span_join9 layer10 13 14 15
    lowLayer13
    lowLayer14)
    (span_join9 layer10 15 16 17
    lowLayer15
    lowLayer16))
    (span_join9 layer10 17 19 21
    (span_join9 layer10 17 18 19
    lowLayer17
    lowLayer18)
    (span_join9 layer10 19 20 21
    lowLayer19
    lowLayer20)))
    (span_join9 layer10 21 25 30
    (span_join9 layer10 21 23 25
    (span_join9 layer10 21 22 23
    lowLayer21
    lowLayer22)
    (span_join9 layer10 23 24 25
    lowLayer23
    lowLayer24))
    (span_join9 layer10 25 27 30
    (span_join9 layer10 25 26 27
    lowLayer25
    lowLayer26)
    (span_join9 layer10 27 28 30
    lowLayer27
    (span_join9 layer10 28 29 30
    lowLayer28
    lowLayer29)))))
    (span_join9 layer10 30 39 48
    (span_join9 layer10 30 34 39
    (span_join9 layer10 30 32 34
    (span_join9 layer10 30 31 32
    lowLayer30
    lowLayer31)
    (span_join9 layer10 32 33 34
    lowLayer32
    lowLayer33))
    (span_join9 layer10 34 36 39
    (span_join9 layer10 34 35 36
    lowLayer34
    lowLayer35)
    (span_join9 layer10 36 37 39
    lowLayer36
    (span_join9 layer10 37 38 39
    lowLayer37
    lowLayer38))))
    (span_join9 layer10 39 43 48
    (span_join9 layer10 39 41 43
    (span_join9 layer10 39 40 41
    lowLayer39
    lowLayer40)
    (span_join9 layer10 41 42 43
    lowLayer41
    lowLayer42))
    (span_join9 layer10 43 45 48
    (span_join9 layer10 43 44 45
    lowLayer43
    lowLayer44)
    (span_join9 layer10 45 46 48
    lowLayer45
    (span_join9 layer10 46 47 48
    lowLayer46
    lowLayer47))))))
    (span_join9 layer10 48 65 83
    (span_join9 layer10 48 56 65
    (span_join9 layer10 48 52 56
    (span_join9 layer10 48 50 52
    (span_join9 layer10 48 49 50
    lowLayer48
    lowLayer49)
    (span_join9 layer10 50 51 52
    lowLayer50
    lowLayer51))
    (span_join9 layer10 52 54 56
    (span_join9 layer10 52 53 54
    lowLayer52
    lowLayer53)
    (span_join9 layer10 54 55 56
    lowLayer54
    lowLayer55)))
    (span_join9 layer10 56 60 65
    (span_join9 layer10 56 58 60
    (span_join9 layer10 56 57 58
    lowLayer56
    lowLayer57)
    (span_join9 layer10 58 59 60
    lowLayer58
    lowLayer59))
    (span_join9 layer10 60 62 65
    (span_join9 layer10 60 61 62
    lowLayer60
    lowLayer61)
    (span_join9 layer10 62 63 65
    lowLayer62
    (span_join9 layer10 63 64 65
    lowLayer63
    lowLayer64)))))
    (span_join9 layer10 65 74 83
    (span_join9 layer10 65 69 74
    (span_join9 layer10 65 67 69
    (span_join9 layer10 65 66 67
    lowLayer65
    lowLayer66)
    (span_join9 layer10 67 68 69
    lowLayer67
    lowLayer68))
    (span_join9 layer10 69 71 74
    (span_join9 layer10 69 70 71
    lowLayer69
    lowLayer70)
    (span_join9 layer10 71 72 74
    lowLayer71
    (span_join9 layer10 72 73 74
    lowLayer72
    lowLayer73))))
    (span_join9 layer10 74 78 83
    (span_join9 layer10 74 76 78
    (span_join9 layer10 74 75 76
    lowLayer74
    lowLayer75)
    (span_join9 layer10 76 77 78
    lowLayer76
    lowLayer77))
    (span_join9 layer10 78 80 83
    (span_join9 layer10 78 79 80
    lowLayer78
    lowLayer79)
    (span_join9 layer10 80 81 83
    lowLayer80
    (span_join9 layer10 81 82 83
    lowLayer81
    lowLayer82)))))))

theorem highComplete10 : Span9 highLayer10 83 618 :=
  (span_join9 highLayer10 83 211 618
    (span_join9 highLayer10 83 120 211
    (span_join9 highLayer10 83 103 120
    (span_join9 highLayer10 83 96 103
    (span_join9 highLayer10 83 89 96
    (span_join9 highLayer10 83 85 89
    (span_checked9 highLayer10 83 2 hi83to85)
    (span_join9 highLayer10 85 87 89
    (span_checked9 highLayer10 85 2 hi85to87)
    (span_checked9 highLayer10 87 2 hi87to89)))
    (span_join9 highLayer10 89 93 96
    (span_join9 highLayer10 89 91 93
    (span_checked9 highLayer10 89 2 hi89to91)
    (span_checked9 highLayer10 91 2 hi91to93))
    (span_join9 highLayer10 93 95 96
    (span_checked9 highLayer10 93 2 hi93to95)
    (span_checked9 highLayer10 95 1 hi95to96))))
    (span_join9 highLayer10 96 99 103
    (span_join9 highLayer10 96 97 99
    (span_checked9 highLayer10 96 1 hi96to97)
    (span_join9 highLayer10 97 98 99
    (span_checked9 highLayer10 97 1 hi97to98)
    (span_checked9 highLayer10 98 1 hi98to99)))
    (span_join9 highLayer10 99 101 103
    (span_join9 highLayer10 99 100 101
    (span_checked9 highLayer10 99 1 hi99to100)
    (span_checked9 highLayer10 100 1 hi100to101))
    (span_join9 highLayer10 101 102 103
    (span_checked9 highLayer10 101 1 hi101to102)
    (span_checked9 highLayer10 102 1 hi102to103)))))
    (span_join9 highLayer10 103 111 120
    (span_join9 highLayer10 103 107 111
    (span_join9 highLayer10 103 104 107
    (span_checked9 highLayer10 103 1 hi103to104)
    (span_join9 highLayer10 104 106 107
    (span_checked9 highLayer10 104 2 hi104to106)
    (span_checked9 highLayer10 106 1 hi106to107)))
    (span_join9 highLayer10 107 109 111
    (span_join9 highLayer10 107 108 109
    (span_checked9 highLayer10 107 1 hi107to108)
    (span_checked9 highLayer10 108 1 hi108to109))
    (span_join9 highLayer10 109 110 111
    (span_checked9 highLayer10 109 1 hi109to110)
    (span_checked9 highLayer10 110 1 hi110to111))))
    (span_join9 highLayer10 111 116 120
    (span_join9 highLayer10 111 114 116
    (span_join9 highLayer10 111 112 114
    (span_checked9 highLayer10 111 1 hi111to112)
    (span_checked9 highLayer10 112 2 hi112to114))
    (span_join9 highLayer10 114 115 116
    (span_checked9 highLayer10 114 1 hi114to115)
    (span_checked9 highLayer10 115 1 hi115to116)))
    (span_join9 highLayer10 116 118 120
    (span_join9 highLayer10 116 117 118
    (span_checked9 highLayer10 116 1 hi116to117)
    (span_checked9 highLayer10 117 1 hi117to118))
    (span_join9 highLayer10 118 119 120
    (span_checked9 highLayer10 118 1 hi118to119)
    (span_checked9 highLayer10 119 1 hi119to120))))))
    (span_join9 highLayer10 120 166 211
    (span_join9 highLayer10 120 140 166
    (span_join9 highLayer10 120 131 140
    (span_join9 highLayer10 120 123 131
    (span_checked9 highLayer10 120 3 hi120to123)
    (span_join9 highLayer10 123 127 131
    (span_checked9 highLayer10 123 4 hi123to127)
    (span_checked9 highLayer10 127 4 hi127to131)))
    (span_join9 highLayer10 131 138 140
    (span_join9 highLayer10 131 135 138
    (span_checked9 highLayer10 131 4 hi131to135)
    (span_checked9 highLayer10 135 3 hi135to138))
    (span_join9 highLayer10 138 139 140
    (span_checked9 highLayer10 138 1 hi138to139)
    (span_checked9 highLayer10 139 1 hi139to140))))
    (span_join9 highLayer10 140 148 166
    (span_join9 highLayer10 140 142 148
    (span_join9 highLayer10 140 141 142
    (span_checked9 highLayer10 140 1 hi140to141)
    (span_checked9 highLayer10 141 1 hi141to142))
    (span_join9 highLayer10 142 143 148
    (span_checked9 highLayer10 142 1 hi142to143)
    (span_checked9 highLayer10 143 5 hi143to148)))
    (span_join9 highLayer10 148 158 166
    (span_join9 highLayer10 148 153 158
    (span_checked9 highLayer10 148 5 hi148to153)
    (span_checked9 highLayer10 153 5 hi153to158))
    (span_join9 highLayer10 158 163 166
    (span_checked9 highLayer10 158 5 hi158to163)
    (span_checked9 highLayer10 163 3 hi163to166)))))
    (span_join9 highLayer10 166 189 211
    (span_join9 highLayer10 166 175 189
    (span_join9 highLayer10 166 170 175
    (span_checked9 highLayer10 166 4 hi166to170)
    (span_join9 highLayer10 170 173 175
    (span_checked9 highLayer10 170 3 hi170to173)
    (span_checked9 highLayer10 173 2 hi173to175)))
    (span_join9 highLayer10 175 183 189
    (span_join9 highLayer10 175 179 183
    (span_checked9 highLayer10 175 4 hi175to179)
    (span_checked9 highLayer10 179 4 hi179to183))
    (span_join9 highLayer10 183 186 189
    (span_checked9 highLayer10 183 3 hi183to186)
    (span_checked9 highLayer10 186 3 hi186to189))))
    (span_join9 highLayer10 189 198 211
    (span_join9 highLayer10 189 193 198
    (span_join9 highLayer10 189 190 193
    (span_checked9 highLayer10 189 1 hi189to190)
    (span_checked9 highLayer10 190 3 hi190to193))
    (span_join9 highLayer10 193 196 198
    (span_checked9 highLayer10 193 3 hi193to196)
    (span_checked9 highLayer10 196 2 hi196to198)))
    (span_join9 highLayer10 198 205 211
    (span_join9 highLayer10 198 202 205
    (span_checked9 highLayer10 198 4 hi198to202)
    (span_checked9 highLayer10 202 3 hi202to205))
    (span_join9 highLayer10 205 208 211
    (span_checked9 highLayer10 205 3 hi205to208)
    (span_checked9 highLayer10 208 3 hi208to211)))))))
    (span_join9 highLayer10 211 306 618
    (span_join9 highLayer10 211 256 306
    (span_join9 highLayer10 211 232 256
    (span_join9 highLayer10 211 219 232
    (span_join9 highLayer10 211 213 219
    (span_checked9 highLayer10 211 2 hi211to213)
    (span_join9 highLayer10 213 216 219
    (span_checked9 highLayer10 213 3 hi213to216)
    (span_checked9 highLayer10 216 3 hi216to219)))
    (span_join9 highLayer10 219 225 232
    (span_join9 highLayer10 219 221 225
    (span_checked9 highLayer10 219 2 hi219to221)
    (span_checked9 highLayer10 221 4 hi221to225))
    (span_join9 highLayer10 225 229 232
    (span_checked9 highLayer10 225 4 hi225to229)
    (span_checked9 highLayer10 229 3 hi229to232))))
    (span_join9 highLayer10 232 244 256
    (span_join9 highLayer10 232 238 244
    (span_join9 highLayer10 232 235 238
    (span_checked9 highLayer10 232 3 hi232to235)
    (span_checked9 highLayer10 235 3 hi235to238))
    (span_join9 highLayer10 238 241 244
    (span_checked9 highLayer10 238 3 hi238to241)
    (span_checked9 highLayer10 241 3 hi241to244)))
    (span_join9 highLayer10 244 250 256
    (span_join9 highLayer10 244 247 250
    (span_checked9 highLayer10 244 3 hi244to247)
    (span_checked9 highLayer10 247 3 hi247to250))
    (span_join9 highLayer10 250 253 256
    (span_checked9 highLayer10 250 3 hi250to253)
    (span_checked9 highLayer10 253 3 hi253to256)))))
    (span_join9 highLayer10 256 277 306
    (span_join9 highLayer10 256 265 277
    (span_join9 highLayer10 256 259 265
    (span_checked9 highLayer10 256 3 hi256to259)
    (span_join9 highLayer10 259 262 265
    (span_checked9 highLayer10 259 3 hi259to262)
    (span_checked9 highLayer10 262 3 hi262to265)))
    (span_join9 highLayer10 265 268 277
    (span_join9 highLayer10 265 267 268
    (span_checked9 highLayer10 265 2 hi265to267)
    (span_checked9 highLayer10 267 1 hi267to268))
    (span_join9 highLayer10 268 274 277
    (span_checked9 highLayer10 268 6 hi268to274)
    (span_checked9 highLayer10 274 3 hi274to277))))
    (span_join9 highLayer10 277 291 306
    (span_join9 highLayer10 277 286 291
    (span_join9 highLayer10 277 282 286
    (span_checked9 highLayer10 277 5 hi277to282)
    (span_checked9 highLayer10 282 4 hi282to286))
    (span_join9 highLayer10 286 289 291
    (span_checked9 highLayer10 286 3 hi286to289)
    (span_checked9 highLayer10 289 2 hi289to291)))
    (span_join9 highLayer10 291 302 306
    (span_join9 highLayer10 291 297 302
    (span_checked9 highLayer10 291 6 hi291to297)
    (span_checked9 highLayer10 297 5 hi297to302))
    (span_join9 highLayer10 302 305 306
    (span_checked9 highLayer10 302 3 hi302to305)
    (span_checked9 highLayer10 305 1 hi305to306))))))
    (span_join9 highLayer10 306 472 618
    (span_join9 highLayer10 306 377 472
    (span_join9 highLayer10 306 337 377
    (span_join9 highLayer10 306 307 337
    (span_checked9 highLayer10 306 1 hi306to307)
    (span_join9 highLayer10 307 323 337
    (span_checked9 highLayer10 307 16 hi307to323)
    (span_checked9 highLayer10 323 14 hi323to337)))
    (span_join9 highLayer10 337 353 377
    (span_join9 highLayer10 337 338 353
    (span_checked9 highLayer10 337 1 hi337to338)
    (span_checked9 highLayer10 338 15 hi338to353))
    (span_join9 highLayer10 353 367 377
    (span_checked9 highLayer10 353 14 hi353to367)
    (span_checked9 highLayer10 367 10 hi367to377))))
    (span_join9 highLayer10 377 426 472
    (span_join9 highLayer10 377 404 426
    (span_join9 highLayer10 377 391 404
    (span_checked9 highLayer10 377 14 hi377to391)
    (span_checked9 highLayer10 391 13 hi391to404))
    (span_join9 highLayer10 404 414 426
    (span_checked9 highLayer10 404 10 hi404to414)
    (span_checked9 highLayer10 414 12 hi414to426)))
    (span_join9 highLayer10 426 450 472
    (span_join9 highLayer10 426 438 450
    (span_checked9 highLayer10 426 12 hi426to438)
    (span_checked9 highLayer10 438 12 hi438to450))
    (span_join9 highLayer10 450 461 472
    (span_checked9 highLayer10 450 11 hi450to461)
    (span_checked9 highLayer10 461 11 hi461to472)))))
    (span_join9 highLayer10 472 545 618
    (span_join9 highLayer10 472 505 545
    (span_join9 highLayer10 472 483 505
    (span_checked9 highLayer10 472 11 hi472to483)
    (span_join9 highLayer10 483 494 505
    (span_checked9 highLayer10 483 11 hi483to494)
    (span_checked9 highLayer10 494 11 hi494to505)))
    (span_join9 highLayer10 505 525 545
    (span_join9 highLayer10 505 515 525
    (span_checked9 highLayer10 505 10 hi505to515)
    (span_checked9 highLayer10 515 10 hi515to525))
    (span_join9 highLayer10 525 535 545
    (span_checked9 highLayer10 525 10 hi525to535)
    (span_checked9 highLayer10 535 10 hi535to545))))
    (span_join9 highLayer10 545 582 618
    (span_join9 highLayer10 545 564 582
    (span_join9 highLayer10 545 555 564
    (span_checked9 highLayer10 545 10 hi545to555)
    (span_checked9 highLayer10 555 9 hi555to564))
    (span_join9 highLayer10 564 573 582
    (span_checked9 highLayer10 564 9 hi564to573)
    (span_checked9 highLayer10 573 9 hi573to582)))
    (span_join9 highLayer10 582 600 618
    (span_join9 highLayer10 582 591 600
    (span_checked9 highLayer10 582 9 hi582to591)
    (span_checked9 highLayer10 591 9 hi591to600))
    (span_join9 highLayer10 600 609 618
    (span_checked9 highLayer10 600 9 hi600to609)
    (span_checked9 highLayer10 609 9 hi609to618))))))))
#print axioms lowLayer13
#print axioms lowLayer14
#print axioms lowLayer15
#print axioms lowLayer16
#print axioms lowLayer17
#print axioms lowLayer18
#print axioms lowLayer19
#print axioms lowLayer20
#print axioms lowLayer21
#print axioms lowLayer22
#print axioms lowLayer23
#print axioms lowLayer24
#print axioms lowLayer25
#print axioms lowLayer26
#print axioms lowLayer27
#print axioms lowLayer28
#print axioms lowLayer29
#print axioms lowLayer30
#print axioms lowLayer31
#print axioms lowLayer32
#print axioms lowLayer33
#print axioms lowLayer34
#print axioms lowLayer35
#print axioms lowLayer36
#print axioms lowLayer37
#print axioms lowLayer38
#print axioms lowLayer39
#print axioms lowLayer40
#print axioms lowLayer41
#print axioms lowLayer42
#print axioms lowLayer43
#print axioms lowLayer44
#print axioms lowLayer45
#print axioms lowLayer46
#print axioms lowLayer47
#print axioms lowLayer48
#print axioms lowLayer49
#print axioms lowLayer50
#print axioms lowLayer51
#print axioms lowLayer52
#print axioms lowLayer53
#print axioms lowLayer54
#print axioms lowLayer55
#print axioms lowLayer56
#print axioms lowLayer57
#print axioms lowLayer58
#print axioms lowLayer59
#print axioms lowLayer60
#print axioms lowLayer61
#print axioms lowLayer62
#print axioms lowLayer63
#print axioms lowLayer64
#print axioms lowLayer65
#print axioms lowLayer66
#print axioms lowLayer67
#print axioms lowLayer68
#print axioms lowLayer69
#print axioms lowLayer70
#print axioms lowLayer71
#print axioms lowLayer72
#print axioms lowLayer73
#print axioms lowLayer74
#print axioms lowLayer75
#print axioms lowLayer76
#print axioms lowLayer77
#print axioms lowLayer78
#print axioms lowLayer79
#print axioms lowLayer80
#print axioms lowLayer81
#print axioms lowLayer82
#print axioms lowComplete10
#print axioms highComplete10
end OeisA245212
