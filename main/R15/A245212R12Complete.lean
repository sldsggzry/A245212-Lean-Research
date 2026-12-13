import A245212R11All
import A245212R12Verify
import A245212R12Pair
import A245212R12Join
import A245212R12Shape
import A245212R12Bridge
import A245212R12Gates
import A245212R12Low0
import A245212R12Low1
import A245212R12Low2
import A245212R12Low3
import A245212R12Low4
import A245212R12Low5
import A245212R12Low6
import A245212R12Low7
import A245212R12Low8
import A245212R12Low9
import A245212R12Low10
import A245212R12Low11
import A245212R12Low12
import A245212R12Low13
import A245212R12Low14
import A245212R12Low15
import A245212R12High143
import A245212R12High183
import A245212R12High200
import A245212R12High276
import A245212R12High415

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option maxHeartbeats 60000000
theorem low12Level13 : Span9 layer12 13 14 :=
  spanLayer12 13 13 (by decide +kernel)
  (span_checked9 (testX12 13) 0 13 cert12_13item0)

theorem low12Level14 : Span9 layer12 14 15 :=
  spanLayer12 14 14 (by decide +kernel)
  (span_checked9 (testX12 14) 0 14 cert12_13item1)

theorem low12Level15 : Span9 layer12 15 16 :=
  spanLayer12 15 15 (by decide +kernel)
  (span_checked9 (testX12 15) 0 15 cert12_13item2)

theorem low12Level16 : Span9 layer12 16 17 :=
  spanLayer12 16 16 (by decide +kernel)
  (span_checked9 (testX12 16) 0 16 cert12_13item3)

theorem low12Level17 : Span9 layer12 17 18 :=
  spanLayer12 17 17 (by decide +kernel)
  (span_checked9 (testX12 17) 0 17 cert12_13item4)

theorem low12Level18 : Span9 layer12 18 19 :=
  spanLayer12 18 18 (by decide +kernel)
  (span_checked9 (testX12 18) 0 18 cert12_13item5)

theorem low12Level19 : Span9 layer12 19 20 :=
  spanLayer12 19 19 (by decide +kernel)
  (span_checked9 (testX12 19) 0 19 cert12_13item6)

theorem low12Level20 : Span9 layer12 20 21 :=
  spanLayer12 20 20 (by decide +kernel)
  (span_checked9 (testX12 20) 0 20 cert12_13item7)

theorem low12Level21 : Span9 layer12 21 22 :=
  spanLayer12 21 21 (by decide +kernel)
  (span_join9 (testX12 21) 0 3 21
    (span_checked9 (testX12 21) 0 3 cert12_13item8)
    (span_checked9 (testX12 21) 3 18 cert12_13item9))

theorem low12Level22 : Span9 layer12 22 23 :=
  spanLayer12 22 22 (by decide +kernel)
  (span_join9 (testX12 22) 0 3 22
    (span_checked9 (testX12 22) 0 3 cert12_13item10)
    (span_checked9 (testX12 22) 3 19 cert12_13item11))

theorem low12Level23 : Span9 layer12 23 24 :=
  spanLayer12 23 23 (by decide +kernel)
  (span_join9 (testX12 23) 0 2 23
    (span_checked9 (testX12 23) 0 2 cert12_13item12)
    (span_join9 (testX12 23) 2 3 23
    (spanXofY12 23 2 13 62 217 (by decide +kernel)
  (span_join9 (testY12 23 13) 62 114 279
    (span_checked9 (testY12 23 13) 62 52 cert12_13item13)
    (span_checked9 (testY12 23 13) 114 165 cert12_13item14)))
    (span_checked9 (testX12 23) 3 20 cert12_13item15)))

theorem low12Level24 : Span9 layer12 24 25 :=
  spanLayer12 24 24 (by decide +kernel)
  (span_join9 (testX12 24) 0 2 24
    (span_checked9 (testX12 24) 0 2 cert12_13item16)
    (span_join9 (testX12 24) 2 3 24
    (spanXofY12 24 2 13 93 329 (by decide +kernel)
  (span_join9 (testY12 24 13) 93 128 422
    (span_join9 (testY12 24 13) 93 98 128
    (span_checked9 (testY12 24 13) 93 5 cert12_13item17)
    (span_checked9 (testY12 24 13) 98 30 cert12_13item18))
    (span_join9 (testY12 24 13) 128 216 422
    (span_checked9 (testY12 24 13) 128 88 cert12_13item19)
    (span_checked9 (testY12 24 13) 216 206 cert12_13item20))))
    (span_checked9 (testX12 24) 3 21 cert12_13item21)))

theorem low12Level25 : Span9 layer12 25 26 :=
  spanLayer12 25 25 (by decide +kernel)
  (span_checked9 (testX12 25) 0 25 cert12_13item22)

theorem low12Level26 : Span9 layer12 26 27 :=
  spanLayer12 26 26 (by decide +kernel)
  (span_join9 (testX12 26) 0 2 26
    (span_checked9 (testX12 26) 0 2 cert12_13item23)
    (span_join9 (testX12 26) 2 3 26
    (spanXofY12 26 2 13 1014 3550 (by decide +kernel)
  (span_join9 (testY12 26 13) 1014 1233 4564
    (span_join9 (testY12 26 13) 1014 1110 1233
    (span_join9 (testY12 26 13) 1014 1064 1110
    (span_join9 (testY12 26 13) 1014 1041 1064
    (span_join9 (testY12 26 13) 1014 1031 1041
    (span_join9 (testY12 26 13) 1014 1020 1031
    (span_join9 (testY12 26 13) 1014 1019 1020
    (span_checked9 (testY12 26 13) 1014 5 cert12_13item24)
    (spanYofT12 26 13 1019 2039 77637 232553 (by decide +kernel)
  (combineRun12 26 13 2039 77637 232553 44 (by decide)
   (combineRun12 26 13 2039 77637 116276 43 (by decide)
   (combineRun12 26 13 2039 77637 58138 42 (by decide)
   (combineRun12 26 13 2039 77637 29069 41 (by decide)
   (combineRun12 26 13 2039 77637 14534 40 (by decide)
   (combineRun12 26 13 2039 77637 7267 39 (by decide)
   cert12_13item25
   cert12_13item26)
   (combineRun12 26 13 2039 84904 7267 39 (by decide)
   cert12_13item27
   cert12_13item28))
   (combineRun12 26 13 2039 92171 14535 40 (by decide)
   (combineRun12 26 13 2039 92171 7267 39 (by decide)
   cert12_13item29
   cert12_13item30)
   (combineRun12 26 13 2039 99438 7268 39 (by decide)
   cert12_13item31
   cert12_13item32)))
   (combineRun12 26 13 2039 106706 29069 41 (by decide)
   (combineRun12 26 13 2039 106706 14534 40 (by decide)
   (combineRun12 26 13 2039 106706 7267 39 (by decide)
   cert12_13item33
   cert12_13item34)
   (combineRun12 26 13 2039 113973 7267 39 (by decide)
   cert12_13item35
   cert12_13item36))
   (combineRun12 26 13 2039 121240 14535 40 (by decide)
   (combineRun12 26 13 2039 121240 7267 39 (by decide)
   cert12_13item37
   cert12_13item38)
   (combineRun12 26 13 2039 128507 7268 39 (by decide)
   cert12_13item39
   cert12_13item40))))
   (combineRun12 26 13 2039 135775 58138 42 (by decide)
   (combineRun12 26 13 2039 135775 29069 41 (by decide)
   (combineRun12 26 13 2039 135775 14534 40 (by decide)
   (combineRun12 26 13 2039 135775 7267 39 (by decide)
   cert12_13item41
   cert12_13item42)
   (combineRun12 26 13 2039 143042 7267 39 (by decide)
   cert12_13item43
   cert12_13item44))
   (combineRun12 26 13 2039 150309 14535 40 (by decide)
   (combineRun12 26 13 2039 150309 7267 39 (by decide)
   cert12_13item45
   cert12_13item46)
   (combineRun12 26 13 2039 157576 7268 39 (by decide)
   cert12_13item47
   cert12_13item48)))
   (combineRun12 26 13 2039 164844 29069 41 (by decide)
   (combineRun12 26 13 2039 164844 14534 40 (by decide)
   (combineRun12 26 13 2039 164844 7267 39 (by decide)
   cert12_13item49
   cert12_13item50)
   (combineRun12 26 13 2039 172111 7267 39 (by decide)
   cert12_13item51
   cert12_13item52))
   cert12_13item53)))
   cert12_13item54)))
    (span_join9 (testY12 26 13) 1020 1026 1031
    (span_checked9 (testY12 26 13) 1020 6 cert12_13item55)
    (span_join9 (testY12 26 13) 1026 1027 1031
    (spanYofT12 26 13 1026 2053 32563 97538 (by decide +kernel)
  (combineRun12 26 13 2053 32563 97538 44 (by decide)
   (combineRun12 26 13 2053 32563 48769 43 (by decide)
   (combineRun12 26 13 2053 32563 24384 42 (by decide)
   (combineRun12 26 13 2053 32563 12192 41 (by decide)
   (combineRun12 26 13 2053 32563 6096 40 (by decide)
   cert12_13item56
   cert12_13item57)
   (combineRun12 26 13 2053 38659 6096 40 (by decide)
   cert12_13item58
   cert12_13item59))
   (combineRun12 26 13 2053 44755 12192 41 (by decide)
   (combineRun12 26 13 2053 44755 6096 40 (by decide)
   cert12_13item60
   cert12_13item61)
   (combineRun12 26 13 2053 50851 6096 40 (by decide)
   cert12_13item62
   cert12_13item63)))
   (combineRun12 26 13 2053 56947 24385 42 (by decide)
   (combineRun12 26 13 2053 56947 12192 41 (by decide)
   (combineRun12 26 13 2053 56947 6096 40 (by decide)
   cert12_13item64
   cert12_13item65)
   (combineRun12 26 13 2053 63043 6096 40 (by decide)
   cert12_13item66
   cert12_13item67))
   (combineRun12 26 13 2053 69139 12193 41 (by decide)
   (combineRun12 26 13 2053 69139 6096 40 (by decide)
   cert12_13item68
   cert12_13item69)
   cert12_13item70)))
   cert12_13item71))
    (span_checked9 (testY12 26 13) 1027 4 cert12_13item72))))
    (span_join9 (testY12 26 13) 1031 1034 1041
    (span_join9 (testY12 26 13) 1031 1032 1034
    (spanYofT12 26 13 1031 2063 23096 69183 (by decide +kernel)
  (combineRun12 26 13 2063 23096 69183 44 (by decide)
   (combineRun12 26 13 2063 23096 34591 43 (by decide)
   (combineRun12 26 13 2063 23096 17295 42 (by decide)
   (combineRun12 26 13 2063 23096 8647 41 (by decide)
   cert12_13item73
   cert12_13item74)
   (combineRun12 26 13 2063 31743 8648 41 (by decide)
   cert12_13item75
   cert12_13item76))
   (combineRun12 26 13 2063 40391 17296 42 (by decide)
   (combineRun12 26 13 2063 40391 8648 41 (by decide)
   cert12_13item77
   cert12_13item78)
   (combineRun12 26 13 2063 49039 8648 41 (by decide)
   cert12_13item79
   cert12_13item80)))
   cert12_13item81))
    (span_checked9 (testY12 26 13) 1032 2 cert12_13item82))
    (span_join9 (testY12 26 13) 1034 1035 1041
    (spanYofT12 26 13 1034 2069 19689 58975 (by decide +kernel)
  (combineRun12 26 13 2069 19689 58975 44 (by decide)
   (combineRun12 26 13 2069 19689 29487 43 (by decide)
   (combineRun12 26 13 2069 19689 14743 42 (by decide)
   (combineRun12 26 13 2069 19689 7371 41 (by decide)
   cert12_13item83
   cert12_13item84)
   (combineRun12 26 13 2069 27060 7372 41 (by decide)
   cert12_13item85
   cert12_13item86))
   (combineRun12 26 13 2069 34432 14744 42 (by decide)
   (combineRun12 26 13 2069 34432 7372 41 (by decide)
   cert12_13item87
   cert12_13item88)
   cert12_13item89))
   cert12_13item90))
    (span_join9 (testY12 26 13) 1035 1040 1041
    (span_checked9 (testY12 26 13) 1035 5 cert12_13item91)
    (spanYofT12 26 13 1040 2081 15233 45627 (by decide +kernel)
  (combineRun12 26 13 2081 15233 45627 44 (by decide)
   (combineRun12 26 13 2081 15233 22813 43 (by decide)
   (combineRun12 26 13 2081 15233 11406 42 (by decide)
   (combineRun12 26 13 2081 15233 5703 41 (by decide)
   cert12_13item92
   cert12_13item93)
   (combineRun12 26 13 2081 20936 5703 41 (by decide)
   cert12_13item94
   cert12_13item95))
   (combineRun12 26 13 2081 26639 11407 42 (by decide)
   (combineRun12 26 13 2081 26639 5703 41 (by decide)
   cert12_13item96
   cert12_13item97)
   cert12_13item98))
   cert12_13item99))))))
    (span_join9 (testY12 26 13) 1041 1049 1064
    (span_join9 (testY12 26 13) 1041 1043 1049
    (span_join9 (testY12 26 13) 1041 1042 1043
    (spanYofT12 26 13 1041 2083 14682 43980 (by decide +kernel)
  (combineRun12 26 13 2083 14682 43980 44 (by decide)
   (combineRun12 26 13 2083 14682 21990 43 (by decide)
   (combineRun12 26 13 2083 14682 10995 42 (by decide)
   (combineRun12 26 13 2083 14682 5497 41 (by decide)
   cert12_13item100
   cert12_13item101)
   (combineRun12 26 13 2083 20179 5498 41 (by decide)
   cert12_13item102
   cert12_13item103))
   (combineRun12 26 13 2083 25677 10995 42 (by decide)
   (combineRun12 26 13 2083 25677 5497 41 (by decide)
   cert12_13item104
   cert12_13item105)
   cert12_13item106))
   cert12_13item107))
    (span_checked9 (testY12 26 13) 1042 1 cert12_13item108))
    (span_join9 (testY12 26 13) 1043 1044 1049
    (spanYofT12 26 13 1043 2087 13696 41025 (by decide +kernel)
  (combineRun12 26 13 2087 13696 41025 44 (by decide)
   (combineRun12 26 13 2087 13696 20512 43 (by decide)
   (combineRun12 26 13 2087 13696 10256 42 (by decide)
   (combineRun12 26 13 2087 13696 5128 41 (by decide)
   cert12_13item109
   cert12_13item110)
   (combineRun12 26 13 2087 18824 5128 41 (by decide)
   cert12_13item111
   cert12_13item112))
   (combineRun12 26 13 2087 23952 10256 42 (by decide)
   (combineRun12 26 13 2087 23952 5128 41 (by decide)
   cert12_13item113
   cert12_13item114)
   cert12_13item115))
   cert12_13item116))
    (span_join9 (testY12 26 13) 1044 1045 1049
    (spanYofT12 26 13 1044 2089 13252 39696 (by decide +kernel)
  (combineRun12 26 13 2089 13252 39696 44 (by decide)
   (combineRun12 26 13 2089 13252 19848 43 (by decide)
   (combineRun12 26 13 2089 13252 9924 42 (by decide)
   (combineRun12 26 13 2089 13252 4962 41 (by decide)
   cert12_13item117
   cert12_13item118)
   (combineRun12 26 13 2089 18214 4962 41 (by decide)
   cert12_13item119
   cert12_13item120))
   (combineRun12 26 13 2089 23176 9924 42 (by decide)
   (combineRun12 26 13 2089 23176 4962 41 (by decide)
   cert12_13item121
   cert12_13item122)
   cert12_13item123))
   cert12_13item124))
    (span_checked9 (testY12 26 13) 1045 4 cert12_13item125))))
    (span_join9 (testY12 26 13) 1049 1055 1064
    (span_join9 (testY12 26 13) 1049 1050 1055
    (spanYofT12 26 13 1049 2099 11413 34188 (by decide +kernel)
  (combineRun12 26 13 2099 11413 34188 44 (by decide)
   (combineRun12 26 13 2099 11413 17094 43 (by decide)
   (combineRun12 26 13 2099 11413 8547 42 (by decide)
   cert12_13item126
   cert12_13item127)
   (combineRun12 26 13 2099 19960 8547 42 (by decide)
   cert12_13item128
   cert12_13item129))
   cert12_13item130))
    (span_checked9 (testY12 26 13) 1050 5 cert12_13item131))
    (span_join9 (testY12 26 13) 1055 1056 1064
    (spanYofT12 26 13 1055 2111 9799 29351 (by decide +kernel)
  (combineRun12 26 13 2111 9799 29351 44 (by decide)
   (combineRun12 26 13 2111 9799 14675 43 (by decide)
   (combineRun12 26 13 2111 9799 7337 42 (by decide)
   cert12_13item132
   cert12_13item133)
   (combineRun12 26 13 2111 17136 7338 42 (by decide)
   cert12_13item134
   cert12_13item135))
   cert12_13item136))
    (span_join9 (testY12 26 13) 1056 1057 1064
    (spanYofT12 26 13 1056 2113 9574 28680 (by decide +kernel)
  (combineRun12 26 13 2113 9574 28680 44 (by decide)
   (combineRun12 26 13 2113 9574 14340 43 (by decide)
   (combineRun12 26 13 2113 9574 7170 42 (by decide)
   cert12_13item137
   cert12_13item138)
   (combineRun12 26 13 2113 16744 7170 42 (by decide)
   cert12_13item139
   cert12_13item140))
   cert12_13item141))
    (span_checked9 (testY12 26 13) 1057 7 cert12_13item142))))))
    (span_join9 (testY12 26 13) 1064 1080 1110
    (span_join9 (testY12 26 13) 1064 1070 1080
    (span_join9 (testY12 26 13) 1064 1066 1070
    (span_join9 (testY12 26 13) 1064 1065 1066
    (spanYofT12 26 13 1064 2129 8103 24273 (by decide +kernel)
  (combineRun12 26 13 2129 8103 24273 44 (by decide)
   (combineRun12 26 13 2129 8103 12136 43 (by decide)
   (combineRun12 26 13 2129 8103 6068 42 (by decide)
   cert12_13item143
   cert12_13item144)
   cert12_13item145)
   cert12_13item146))
    (spanYofT12 26 13 1065 2131 7952 23819 (by decide +kernel)
  (combineRun12 26 13 2131 7952 23819 44 (by decide)
   (combineRun12 26 13 2131 7952 11909 43 (by decide)
   (combineRun12 26 13 2131 7952 5954 42 (by decide)
   cert12_13item147
   cert12_13item148)
   cert12_13item149)
   cert12_13item150)))
    (span_join9 (testY12 26 13) 1066 1068 1070
    (span_checked9 (testY12 26 13) 1066 2 cert12_13item151)
    (span_join9 (testY12 26 13) 1068 1069 1070
    (spanYofT12 26 13 1068 2137 7531 22560 (by decide +kernel)
  (combineRun12 26 13 2137 7531 22560 44 (by decide)
   (combineRun12 26 13 2137 7531 11280 43 (by decide)
   (combineRun12 26 13 2137 7531 5640 42 (by decide)
   cert12_13item152
   cert12_13item153)
   cert12_13item154)
   cert12_13item155))
    (span_checked9 (testY12 26 13) 1069 1 cert12_13item156))))
    (span_join9 (testY12 26 13) 1070 1072 1080
    (span_join9 (testY12 26 13) 1070 1071 1072
    (spanYofT12 26 13 1070 2141 7276 21794 (by decide +kernel)
  (combineRun12 26 13 2141 7276 21794 44 (by decide)
   (combineRun12 26 13 2141 7276 10897 43 (by decide)
   (combineRun12 26 13 2141 7276 5448 42 (by decide)
   cert12_13item157
   cert12_13item158)
   cert12_13item159)
   cert12_13item160))
    (spanYofT12 26 13 1071 2143 7155 21432 (by decide +kernel)
  (combineRun12 26 13 2143 7155 21432 44 (by decide)
   (combineRun12 26 13 2143 7155 10716 43 (by decide)
   (combineRun12 26 13 2143 7155 5358 42 (by decide)
   cert12_13item161
   cert12_13item162)
   cert12_13item163)
   cert12_13item164)))
    (span_join9 (testY12 26 13) 1072 1076 1080
    (span_checked9 (testY12 26 13) 1072 4 cert12_13item165)
    (span_join9 (testY12 26 13) 1076 1077 1080
    (spanYofT12 26 13 1076 2153 6609 19795 (by decide +kernel)
  (combineRun12 26 13 2153 6609 19795 44 (by decide)
   (combineRun12 26 13 2153 6609 9897 43 (by decide)
   (combineRun12 26 13 2153 6609 4948 42 (by decide)
   cert12_13item166
   cert12_13item167)
   cert12_13item168)
   cert12_13item169))
    (span_checked9 (testY12 26 13) 1077 3 cert12_13item170)))))
    (span_join9 (testY12 26 13) 1080 1102 1110
    (span_join9 (testY12 26 13) 1080 1089 1102
    (span_join9 (testY12 26 13) 1080 1081 1089
    (spanYofT12 26 13 1080 2161 6231 18665 (by decide +kernel)
  (combineRun12 26 13 2161 6231 18665 44 (by decide)
   (combineRun12 26 13 2161 6231 9332 43 (by decide)
   (combineRun12 26 13 2161 6231 4666 42 (by decide)
   cert12_13item171
   cert12_13item172)
   cert12_13item173)
   cert12_13item174))
    (span_checked9 (testY12 26 13) 1081 8 cert12_13item175))
    (span_join9 (testY12 26 13) 1089 1090 1102
    (spanYofT12 26 13 1089 2179 5529 16562 (by decide +kernel)
  (combineRun12 26 13 2179 5529 16562 44 (by decide)
   (combineRun12 26 13 2179 5529 8281 43 (by decide)
   cert12_13item176
   cert12_13item177)
   cert12_13item178))
    (span_join9 (testY12 26 13) 1090 1101 1102
    (span_checked9 (testY12 26 13) 1090 11 cert12_13item179)
    (spanYofT12 26 13 1101 2203 4819 14435 (by decide +kernel)
  (combineRun12 26 13 2203 4819 14435 44 (by decide)
   (combineRun12 26 13 2203 4819 7217 43 (by decide)
   cert12_13item180
   cert12_13item181)
   cert12_13item182)))))
    (span_join9 (testY12 26 13) 1102 1104 1110
    (span_join9 (testY12 26 13) 1102 1103 1104
    (span_checked9 (testY12 26 13) 1102 1 cert12_13item183)
    (spanYofT12 26 13 1103 2207 4719 14136 (by decide +kernel)
  (combineRun12 26 13 2207 4719 14136 44 (by decide)
   (combineRun12 26 13 2207 4719 7068 43 (by decide)
   cert12_13item184
   cert12_13item185)
   cert12_13item186)))
    (span_join9 (testY12 26 13) 1104 1106 1110
    (span_checked9 (testY12 26 13) 1104 2 cert12_13item187)
    (span_join9 (testY12 26 13) 1106 1107 1110
    (spanYofT12 26 13 1106 2213 4578 13712 (by decide +kernel)
  (combineRun12 26 13 2213 4578 13712 44 (by decide)
   (combineRun12 26 13 2213 4578 6856 43 (by decide)
   cert12_13item188
   cert12_13item189)
   cert12_13item190))
    (span_checked9 (testY12 26 13) 1107 3 cert12_13item191)))))))
    (span_join9 (testY12 26 13) 1110 1166 1233
    (span_join9 (testY12 26 13) 1110 1134 1166
    (span_join9 (testY12 26 13) 1110 1121 1134
    (span_join9 (testY12 26 13) 1110 1118 1121
    (span_join9 (testY12 26 13) 1110 1111 1118
    (spanYofT12 26 13 1110 2221 4403 13188 (by decide +kernel)
  (combineRun12 26 13 2221 4403 13188 44 (by decide)
   (combineRun12 26 13 2221 4403 6594 43 (by decide)
   cert12_13item192
   cert12_13item193)
   cert12_13item194))
    (span_checked9 (testY12 26 13) 1111 7 cert12_13item195))
    (span_join9 (testY12 26 13) 1118 1119 1121
    (spanYofT12 26 13 1118 2237 4094 12261 (by decide +kernel)
  (combineRun12 26 13 2237 4094 12261 44 (by decide)
   (combineRun12 26 13 2237 4094 6130 43 (by decide)
   cert12_13item196
   cert12_13item197)
   cert12_13item198))
    (span_join9 (testY12 26 13) 1119 1120 1121
    (spanYofT12 26 13 1119 2239 4058 12156 (by decide +kernel)
  (combineRun12 26 13 2239 4058 12156 44 (by decide)
   (combineRun12 26 13 2239 4058 6078 43 (by decide)
   cert12_13item199
   cert12_13item200)
   cert12_13item201))
    (span_checked9 (testY12 26 13) 1120 1 cert12_13item202))))
    (span_join9 (testY12 26 13) 1121 1125 1134
    (span_join9 (testY12 26 13) 1121 1122 1125
    (spanYofT12 26 13 1121 2243 3989 11950 (by decide +kernel)
  (combineRun12 26 13 2243 3989 11950 44 (by decide)
   (combineRun12 26 13 2243 3989 5975 43 (by decide)
   cert12_13item203
   cert12_13item204)
   cert12_13item205))
    (span_checked9 (testY12 26 13) 1122 3 cert12_13item206))
    (span_join9 (testY12 26 13) 1125 1126 1134
    (spanYofT12 26 13 1125 2251 3859 11561 (by decide +kernel)
  (combineRun12 26 13 2251 3859 11561 44 (by decide)
   (combineRun12 26 13 2251 3859 5780 43 (by decide)
   cert12_13item207
   cert12_13item208)
   cert12_13item209))
    (span_join9 (testY12 26 13) 1126 1133 1134
    (span_checked9 (testY12 26 13) 1126 7 cert12_13item210)
    (spanYofT12 26 13 1133 2267 3626 10859 (by decide +kernel)
  (combineRun12 26 13 2267 3626 10859 44 (by decide)
   (combineRun12 26 13 2267 3626 5429 43 (by decide)
   cert12_13item211
   cert12_13item212)
   cert12_13item213))))))
    (span_join9 (testY12 26 13) 1134 1141 1166
    (span_join9 (testY12 26 13) 1134 1136 1141
    (span_join9 (testY12 26 13) 1134 1135 1136
    (spanYofT12 26 13 1134 2269 3598 10779 (by decide +kernel)
  (combineRun12 26 13 2269 3598 10779 44 (by decide)
   (combineRun12 26 13 2269 3598 5389 43 (by decide)
   cert12_13item214
   cert12_13item215)
   cert12_13item216))
    (span_checked9 (testY12 26 13) 1135 1 cert12_13item217))
    (span_join9 (testY12 26 13) 1136 1137 1141
    (spanYofT12 26 13 1136 2273 3546 10621 (by decide +kernel)
  (combineRun12 26 13 2273 3546 10621 44 (by decide)
   (combineRun12 26 13 2273 3546 5310 43 (by decide)
   cert12_13item218
   cert12_13item219)
   cert12_13item220))
    (span_join9 (testY12 26 13) 1137 1140 1141
    (span_checked9 (testY12 26 13) 1137 3 cert12_13item221)
    (spanYofT12 26 13 1140 2281 3445 10320 (by decide +kernel)
  cert12_13item222))))
    (span_join9 (testY12 26 13) 1141 1148 1166
    (span_join9 (testY12 26 13) 1141 1146 1148
    (span_checked9 (testY12 26 13) 1141 5 cert12_13item223)
    (span_checked9 (testY12 26 13) 1146 2 cert12_13item224))
    (span_join9 (testY12 26 13) 1148 1154 1166
    (span_checked9 (testY12 26 13) 1148 6 cert12_13item225)
    (span_join9 (testY12 26 13) 1154 1155 1166
    (span_checked9 (testY12 26 13) 1154 1 cert12_13item226)
    (span_checked9 (testY12 26 13) 1155 11 cert12_13item227))))))
    (span_join9 (testY12 26 13) 1166 1194 1233
    (span_join9 (testY12 26 13) 1166 1178 1194
    (span_join9 (testY12 26 13) 1166 1170 1178
    (span_join9 (testY12 26 13) 1166 1169 1170
    (span_checked9 (testY12 26 13) 1166 3 cert12_13item228)
    (span_checked9 (testY12 26 13) 1169 1 cert12_13item229))
    (span_join9 (testY12 26 13) 1170 1173 1178
    (span_checked9 (testY12 26 13) 1170 3 cert12_13item230)
    (span_join9 (testY12 26 13) 1173 1175 1178
    (span_checked9 (testY12 26 13) 1173 2 cert12_13item231)
    (span_checked9 (testY12 26 13) 1175 3 cert12_13item232))))
    (span_join9 (testY12 26 13) 1178 1188 1194
    (span_join9 (testY12 26 13) 1178 1185 1188
    (span_checked9 (testY12 26 13) 1178 7 cert12_13item233)
    (span_checked9 (testY12 26 13) 1185 3 cert12_13item234))
    (span_join9 (testY12 26 13) 1188 1190 1194
    (span_checked9 (testY12 26 13) 1188 2 cert12_13item235)
    (span_join9 (testY12 26 13) 1190 1191 1194
    (span_checked9 (testY12 26 13) 1190 1 cert12_13item236)
    (span_checked9 (testY12 26 13) 1191 3 cert12_13item237)))))
    (span_join9 (testY12 26 13) 1194 1211 1233
    (span_join9 (testY12 26 13) 1194 1199 1211
    (span_join9 (testY12 26 13) 1194 1196 1199
    (span_checked9 (testY12 26 13) 1194 2 cert12_13item238)
    (span_checked9 (testY12 26 13) 1196 3 cert12_13item239))
    (span_join9 (testY12 26 13) 1199 1205 1211
    (span_checked9 (testY12 26 13) 1199 6 cert12_13item240)
    (span_join9 (testY12 26 13) 1205 1208 1211
    (span_checked9 (testY12 26 13) 1205 3 cert12_13item241)
    (span_checked9 (testY12 26 13) 1208 3 cert12_13item242))))
    (span_join9 (testY12 26 13) 1211 1220 1233
    (span_join9 (testY12 26 13) 1211 1218 1220
    (span_checked9 (testY12 26 13) 1211 7 cert12_13item243)
    (span_checked9 (testY12 26 13) 1218 2 cert12_13item244))
    (span_join9 (testY12 26 13) 1220 1223 1233
    (span_checked9 (testY12 26 13) 1220 3 cert12_13item245)
    (span_join9 (testY12 26 13) 1223 1229 1233
    (span_checked9 (testY12 26 13) 1223 6 cert12_13item246)
    (span_checked9 (testY12 26 13) 1229 4 cert12_13item247))))))))
    (span_join9 (testY12 26 13) 1233 1541 4564
    (span_join9 (testY12 26 13) 1233 1344 1541
    (span_join9 (testY12 26 13) 1233 1278 1344
    (span_join9 (testY12 26 13) 1233 1265 1278
    (span_join9 (testY12 26 13) 1233 1238 1265
    (span_join9 (testY12 26 13) 1233 1236 1238
    (span_checked9 (testY12 26 13) 1233 3 cert12_13item248)
    (span_checked9 (testY12 26 13) 1236 2 cert12_13item249))
    (span_join9 (testY12 26 13) 1238 1251 1265
    (span_checked9 (testY12 26 13) 1238 13 cert12_13item250)
    (span_join9 (testY12 26 13) 1251 1260 1265
    (span_checked9 (testY12 26 13) 1251 9 cert12_13item251)
    (span_checked9 (testY12 26 13) 1260 5 cert12_13item252))))
    (span_join9 (testY12 26 13) 1265 1271 1278
    (span_join9 (testY12 26 13) 1265 1269 1271
    (span_checked9 (testY12 26 13) 1265 4 cert12_13item253)
    (span_checked9 (testY12 26 13) 1269 2 cert12_13item254))
    (span_join9 (testY12 26 13) 1271 1274 1278
    (span_checked9 (testY12 26 13) 1271 3 cert12_13item255)
    (span_join9 (testY12 26 13) 1274 1275 1278
    (span_checked9 (testY12 26 13) 1274 1 cert12_13item256)
    (span_checked9 (testY12 26 13) 1275 3 cert12_13item257)))))
    (span_join9 (testY12 26 13) 1278 1310 1344
    (span_join9 (testY12 26 13) 1278 1295 1310
    (span_join9 (testY12 26 13) 1278 1289 1295
    (span_checked9 (testY12 26 13) 1278 11 cert12_13item258)
    (span_checked9 (testY12 26 13) 1289 6 cert12_13item259))
    (span_join9 (testY12 26 13) 1295 1296 1310
    (span_checked9 (testY12 26 13) 1295 1 cert12_13item260)
    (span_join9 (testY12 26 13) 1296 1304 1310
    (span_checked9 (testY12 26 13) 1296 8 cert12_13item261)
    (span_checked9 (testY12 26 13) 1304 6 cert12_13item262))))
    (span_join9 (testY12 26 13) 1310 1329 1344
    (span_join9 (testY12 26 13) 1310 1323 1329
    (span_checked9 (testY12 26 13) 1310 13 cert12_13item263)
    (span_checked9 (testY12 26 13) 1323 6 cert12_13item264))
    (span_join9 (testY12 26 13) 1329 1335 1344
    (span_checked9 (testY12 26 13) 1329 6 cert12_13item265)
    (span_join9 (testY12 26 13) 1335 1341 1344
    (span_checked9 (testY12 26 13) 1335 6 cert12_13item266)
    (span_checked9 (testY12 26 13) 1341 3 cert12_13item267))))))
    (span_join9 (testY12 26 13) 1344 1418 1541
    (span_join9 (testY12 26 13) 1344 1374 1418
    (span_join9 (testY12 26 13) 1344 1355 1374
    (span_join9 (testY12 26 13) 1344 1349 1355
    (span_checked9 (testY12 26 13) 1344 5 cert12_13item268)
    (span_checked9 (testY12 26 13) 1349 6 cert12_13item269))
    (span_join9 (testY12 26 13) 1355 1359 1374
    (span_checked9 (testY12 26 13) 1355 4 cert12_13item270)
    (span_join9 (testY12 26 13) 1359 1365 1374
    (span_checked9 (testY12 26 13) 1359 6 cert12_13item271)
    (span_checked9 (testY12 26 13) 1365 9 cert12_13item272))))
    (span_join9 (testY12 26 13) 1374 1394 1418
    (span_join9 (testY12 26 13) 1374 1383 1394
    (span_checked9 (testY12 26 13) 1374 9 cert12_13item273)
    (span_checked9 (testY12 26 13) 1383 11 cert12_13item274))
    (span_join9 (testY12 26 13) 1394 1398 1418
    (span_checked9 (testY12 26 13) 1394 4 cert12_13item275)
    (span_join9 (testY12 26 13) 1398 1401 1418
    (span_checked9 (testY12 26 13) 1398 3 cert12_13item276)
    (span_checked9 (testY12 26 13) 1401 17 cert12_13item277)))))
    (span_join9 (testY12 26 13) 1418 1478 1541
    (span_join9 (testY12 26 13) 1418 1443 1478
    (span_join9 (testY12 26 13) 1418 1428 1443
    (span_checked9 (testY12 26 13) 1418 10 cert12_13item278)
    (span_checked9 (testY12 26 13) 1428 15 cert12_13item279))
    (span_join9 (testY12 26 13) 1443 1454 1478
    (span_checked9 (testY12 26 13) 1443 11 cert12_13item280)
    (span_join9 (testY12 26 13) 1454 1463 1478
    (span_checked9 (testY12 26 13) 1454 9 cert12_13item281)
    (span_checked9 (testY12 26 13) 1463 15 cert12_13item282))))
    (span_join9 (testY12 26 13) 1478 1505 1541
    (span_join9 (testY12 26 13) 1478 1485 1505
    (span_checked9 (testY12 26 13) 1478 7 cert12_13item283)
    (span_checked9 (testY12 26 13) 1485 20 cert12_13item284))
    (span_join9 (testY12 26 13) 1505 1518 1541
    (span_checked9 (testY12 26 13) 1505 13 cert12_13item285)
    (span_join9 (testY12 26 13) 1518 1530 1541
    (span_checked9 (testY12 26 13) 1518 12 cert12_13item286)
    (span_checked9 (testY12 26 13) 1530 11 cert12_13item287)))))))
    (span_join9 (testY12 26 13) 1541 1836 4564
    (span_join9 (testY12 26 13) 1541 1673 1836
    (span_join9 (testY12 26 13) 1541 1610 1673
    (span_join9 (testY12 26 13) 1541 1581 1610
    (span_join9 (testY12 26 13) 1541 1559 1581
    (span_checked9 (testY12 26 13) 1541 18 cert12_13item288)
    (span_checked9 (testY12 26 13) 1559 22 cert12_13item289))
    (span_join9 (testY12 26 13) 1581 1590 1610
    (span_checked9 (testY12 26 13) 1581 9 cert12_13item290)
    (span_join9 (testY12 26 13) 1590 1601 1610
    (span_checked9 (testY12 26 13) 1590 11 cert12_13item291)
    (span_checked9 (testY12 26 13) 1601 9 cert12_13item292))))
    (span_join9 (testY12 26 13) 1610 1635 1673
    (span_join9 (testY12 26 13) 1610 1626 1635
    (span_checked9 (testY12 26 13) 1610 16 cert12_13item293)
    (span_checked9 (testY12 26 13) 1626 9 cert12_13item294))
    (span_join9 (testY12 26 13) 1635 1656 1673
    (span_checked9 (testY12 26 13) 1635 21 cert12_13item295)
    (span_join9 (testY12 26 13) 1656 1664 1673
    (span_checked9 (testY12 26 13) 1656 8 cert12_13item296)
    (span_checked9 (testY12 26 13) 1664 9 cert12_13item297)))))
    (span_join9 (testY12 26 13) 1673 1763 1836
    (span_join9 (testY12 26 13) 1673 1706 1763
    (span_join9 (testY12 26 13) 1673 1686 1706
    (span_checked9 (testY12 26 13) 1673 13 cert12_13item298)
    (span_checked9 (testY12 26 13) 1686 20 cert12_13item299))
    (span_join9 (testY12 26 13) 1706 1730 1763
    (span_checked9 (testY12 26 13) 1706 24 cert12_13item300)
    (span_join9 (testY12 26 13) 1730 1749 1763
    (span_checked9 (testY12 26 13) 1730 19 cert12_13item301)
    (span_checked9 (testY12 26 13) 1749 14 cert12_13item302))))
    (span_join9 (testY12 26 13) 1763 1785 1836
    (span_join9 (testY12 26 13) 1763 1770 1785
    (span_checked9 (testY12 26 13) 1763 7 cert12_13item303)
    (span_checked9 (testY12 26 13) 1770 15 cert12_13item304))
    (span_join9 (testY12 26 13) 1785 1803 1836
    (span_checked9 (testY12 26 13) 1785 18 cert12_13item305)
    (span_join9 (testY12 26 13) 1803 1818 1836
    (span_checked9 (testY12 26 13) 1803 15 cert12_13item306)
    (span_checked9 (testY12 26 13) 1818 18 cert12_13item307))))))
    (span_join9 (testY12 26 13) 1836 2079 4564
    (span_join9 (testY12 26 13) 1836 1944 2079
    (span_join9 (testY12 26 13) 1836 1880 1944
    (span_join9 (testY12 26 13) 1836 1854 1880
    (span_checked9 (testY12 26 13) 1836 18 cert12_13item308)
    (span_checked9 (testY12 26 13) 1854 26 cert12_13item309))
    (span_join9 (testY12 26 13) 1880 1898 1944
    (span_checked9 (testY12 26 13) 1880 18 cert12_13item310)
    (span_join9 (testY12 26 13) 1898 1923 1944
    (span_checked9 (testY12 26 13) 1898 25 cert12_13item311)
    (span_checked9 (testY12 26 13) 1923 21 cert12_13item312))))
    (span_join9 (testY12 26 13) 1944 2000 2079
    (span_join9 (testY12 26 13) 1944 1964 2000
    (span_checked9 (testY12 26 13) 1944 20 cert12_13item313)
    (span_checked9 (testY12 26 13) 1964 36 cert12_13item314))
    (span_join9 (testY12 26 13) 2000 2024 2079
    (span_checked9 (testY12 26 13) 2000 24 cert12_13item315)
    (span_join9 (testY12 26 13) 2024 2049 2079
    (span_checked9 (testY12 26 13) 2024 25 cert12_13item316)
    (span_checked9 (testY12 26 13) 2049 30 cert12_13item317)))))
    (span_join9 (testY12 26 13) 2079 2321 4564
    (span_join9 (testY12 26 13) 2079 2168 2321
    (span_join9 (testY12 26 13) 2079 2121 2168
    (span_checked9 (testY12 26 13) 2079 42 cert12_13item318)
    (span_checked9 (testY12 26 13) 2121 47 cert12_13item319))
    (span_join9 (testY12 26 13) 2168 2220 2321
    (span_checked9 (testY12 26 13) 2168 52 cert12_13item320)
    (span_join9 (testY12 26 13) 2220 2259 2321
    (span_checked9 (testY12 26 13) 2220 39 cert12_13item321)
    (span_checked9 (testY12 26 13) 2259 62 cert12_13item322))))
    (span_join9 (testY12 26 13) 2321 2483 4564
    (span_join9 (testY12 26 13) 2321 2393 2483
    (span_checked9 (testY12 26 13) 2321 72 cert12_13item323)
    (span_checked9 (testY12 26 13) 2393 90 cert12_13item324))
    (span_join9 (testY12 26 13) 2483 2604 4564
    (span_checked9 (testY12 26 13) 2483 121 cert12_13item325)
    (span_join9 (testY12 26 13) 2604 3111 4564
    (span_checked9 (testY12 26 13) 2604 507 cert12_13item326)
    (span_checked9 (testY12 26 13) 3111 1453 cert12_13item327))))))))))
    (span_checked9 (testX12 26) 3 23 cert12_13item328)))

theorem low12Level27 : Span9 layer12 27 28 :=
  spanLayer12 27 27 (by decide +kernel)
  (span_checked9 (testX12 27) 0 27 cert12_13item329)

theorem low12Level28 : Span9 layer12 28 29 :=
  spanLayer12 28 28 (by decide +kernel)
  (span_checked9 (testX12 28) 0 28 cert12_13item330)

theorem low12Level29 : Span9 layer12 29 30 :=
  spanLayer12 29 29 (by decide +kernel)
  (span_join9 (testX12 29) 0 6 29
    (span_checked9 (testX12 29) 0 6 cert12_13item331)
    (span_checked9 (testX12 29) 6 23 cert12_13item332))

theorem low12Level30 : Span9 layer12 30 31 :=
  spanLayer12 30 30 (by decide +kernel)
  (span_checked9 (testX12 30) 0 30 cert12_13item333)

theorem low12Level31 : Span9 layer12 31 32 :=
  spanLayer12 31 31 (by decide +kernel)
  (span_join9 (testX12 31) 0 3 31
    (span_checked9 (testX12 31) 0 3 cert12_13item334)
    (span_join9 (testX12 31) 3 4 31
    (spanXofY12 31 3 17 117 411 (by decide +kernel)
  (span_join9 (testY12 31 17) 117 138 528
    (span_join9 (testY12 31 17) 117 120 138
    (span_checked9 (testY12 31 17) 117 3 cert12_13item335)
    (span_checked9 (testY12 31 17) 120 18 cert12_13item336))
    (span_join9 (testY12 31 17) 138 341 528
    (span_checked9 (testY12 31 17) 138 203 cert12_13item337)
    (span_checked9 (testY12 31 17) 341 187 cert12_13item338))))
    (span_checked9 (testX12 31) 4 27 cert12_13item339)))

theorem low12Level32 : Span9 layer12 32 33 :=
  spanLayer12 32 32 (by decide +kernel)
  (span_checked9 (testX12 32) 0 32 cert12_13item340)

theorem low12Level33 : Span9 layer12 33 34 :=
  spanLayer12 33 33 (by decide +kernel)
  (span_checked9 (testX12 33) 0 33 cert12_13item341)

theorem low12Level34 : Span9 layer12 34 35 :=
  spanLayer12 34 34 (by decide +kernel)
  (span_join9 (testX12 34) 0 8 34
    (span_checked9 (testX12 34) 0 8 cert12_13item342)
    (span_join9 (testX12 34) 8 9 34
    (spanXofY12 34 8 37 21 77 (by decide +kernel)
  (span_join9 (testY12 34 37) 21 22 98
    (spanYofT12 34 37 21 43 15452 46302 (by decide +kernel)
  (combineRun12 34 37 43 15452 46302 44 (by decide)
   (combineRun12 34 37 43 15452 23151 43 (by decide)
   (combineRun12 34 37 43 15452 11575 42 (by decide)
   (combineRun12 34 37 43 15452 5787 41 (by decide)
   cert12_13item343
   cert12_13item344)
   (combineRun12 34 37 43 21239 5788 41 (by decide)
   cert12_13item345
   cert12_13item346))
   (combineRun12 34 37 43 27027 11576 42 (by decide)
   (combineRun12 34 37 43 27027 5788 41 (by decide)
   cert12_13item347
   cert12_13item348)
   cert12_13item349))
   cert12_13item350))
    (span_checked9 (testY12 34 37) 22 76 cert12_13item351)))
    (span_checked9 (testX12 34) 9 25 cert12_13item352)))

theorem low12Level35 : Span9 layer12 35 36 :=
  spanLayer12 35 36 (by decide +kernel)
  (span_join9 (testX12 35) 0 8 36
    (span_checked9 (testX12 35) 0 8 cert12_13item353)
    (span_checked9 (testX12 35) 8 28 cert12_13item354))

theorem low12Level36 : Span9 layer12 36 37 :=
  spanLayer12 36 37 (by decide +kernel)
  (span_join9 (testX12 36) 0 9 37
    (span_checked9 (testX12 36) 0 9 cert12_13item355)
    (span_checked9 (testX12 36) 9 28 cert12_13item356))

theorem low12Level37 : Span9 layer12 37 38 :=
  spanLayer12 37 38 (by decide +kernel)
  (span_join9 (testX12 37) 0 8 38
    (span_checked9 (testX12 37) 0 8 cert12_13item357)
    (span_join9 (testX12 37) 8 17 38
    (span_checked9 (testX12 37) 8 9 cert12_13item358)
    (span_checked9 (testX12 37) 17 21 cert12_13item359)))

theorem low12Level38 : Span9 layer12 38 39 :=
  spanLayer12 38 39 (by decide +kernel)
  (span_join9 (testX12 38) 0 9 39
    (span_checked9 (testX12 38) 0 9 cert12_13item360)
    (span_checked9 (testX12 38) 9 30 cert12_13item361))

theorem low12Level39 : Span9 layer12 39 40 :=
  spanLayer12 39 40 (by decide +kernel)
  (span_join9 (testX12 39) 0 12 40
    (span_checked9 (testX12 39) 0 12 cert12_13item362)
    (span_checked9 (testX12 39) 12 28 cert12_13item363))

theorem low12Level40 : Span9 layer12 40 41 :=
  spanLayer12 40 41 (by decide +kernel)
  (span_join9 (testX12 40) 0 8 41
    (span_checked9 (testX12 40) 0 8 cert12_13item364)
    (span_join9 (testX12 40) 8 12 41
    (span_checked9 (testX12 40) 8 4 cert12_13item365)
    (span_checked9 (testX12 40) 12 29 cert12_13item366)))

theorem low12Level41 : Span9 layer12 41 42 :=
  spanLayer12 41 42 (by decide +kernel)
  (span_join9 (testX12 41) 0 6 42
    (span_checked9 (testX12 41) 0 6 cert12_13item367)
    (span_join9 (testX12 41) 6 7 42
    (spanXofY12 41 6 29 48 171 (by decide +kernel)
  (span_join9 (testY12 41 29) 48 49 219
    (spanYofT12 41 29 48 97 23922 71696 (by decide +kernel)
  (combineRun12 41 29 97 23922 71696 44 (by decide)
   (combineRun12 41 29 97 23922 35848 43 (by decide)
   (combineRun12 41 29 97 23922 17924 42 (by decide)
   (combineRun12 41 29 97 23922 8962 41 (by decide)
   (combineRun12 41 29 97 23922 4481 40 (by decide)
   cert12_13item368
   cert12_13item369)
   (combineRun12 41 29 97 28403 4481 40 (by decide)
   cert12_13item370
   cert12_13item371))
   (combineRun12 41 29 97 32884 8962 41 (by decide)
   (combineRun12 41 29 97 32884 4481 40 (by decide)
   cert12_13item372
   cert12_13item373)
   (combineRun12 41 29 97 37365 4481 40 (by decide)
   cert12_13item374
   cert12_13item375)))
   (combineRun12 41 29 97 41846 17924 42 (by decide)
   (combineRun12 41 29 97 41846 8962 41 (by decide)
   (combineRun12 41 29 97 41846 4481 40 (by decide)
   cert12_13item376
   cert12_13item377)
   (combineRun12 41 29 97 46327 4481 40 (by decide)
   cert12_13item378
   cert12_13item379))
   (combineRun12 41 29 97 50808 8962 41 (by decide)
   (combineRun12 41 29 97 50808 4481 40 (by decide)
   cert12_13item380
   cert12_13item381)
   cert12_13item382)))
   cert12_13item383))
    (span_checked9 (testY12 41 29) 49 170 cert12_13item384)))
    (span_checked9 (testX12 41) 7 35 cert12_13item385)))

theorem low12Level42 : Span9 layer12 42 43 :=
  spanLayer12 42 43 (by decide +kernel)
  (span_join9 (testX12 42) 0 9 43
    (span_join9 (testX12 42) 0 8 9
    (span_checked9 (testX12 42) 0 8 cert12_13item386)
    (spanXofY12 42 8 37 33 118 (by decide +kernel)
  (span_join9 (testY12 42 37) 33 34 151
    (spanYofT12 42 37 33 67 12319 36923 (by decide +kernel)
  (combineRun12 42 37 67 12319 36923 44 (by decide)
   (combineRun12 42 37 67 12319 18461 43 (by decide)
   (combineRun12 42 37 67 12319 9230 42 (by decide)
   (combineRun12 42 37 67 12319 4615 41 (by decide)
   cert12_13item387
   cert12_13item388)
   (combineRun12 42 37 67 16934 4615 41 (by decide)
   cert12_13item389
   cert12_13item390))
   (combineRun12 42 37 67 21549 9231 42 (by decide)
   (combineRun12 42 37 67 21549 4615 41 (by decide)
   cert12_13item391
   cert12_13item392)
   cert12_13item393))
   cert12_13item394))
    (span_checked9 (testY12 42 37) 34 117 cert12_13item395))))
    (span_join9 (testX12 42) 9 17 43
    (span_checked9 (testX12 42) 9 8 cert12_13item396)
    (span_checked9 (testX12 42) 17 26 cert12_13item397)))

theorem low12Level43 : Span9 layer12 43 44 :=
  spanLayer12 43 44 (by decide +kernel)
  (span_join9 (testX12 43) 0 12 44
    (span_checked9 (testX12 43) 0 12 cert12_13item398)
    (span_checked9 (testX12 43) 12 32 cert12_13item399))

theorem low12Level44 : Span9 layer12 44 45 :=
  spanLayer12 44 45 (by decide +kernel)
  (span_join9 (testX12 44) 0 9 45
    (span_checked9 (testX12 44) 0 9 cert12_13item400)
    (span_checked9 (testX12 44) 9 36 cert12_13item401))

theorem low12Level45 : Span9 layer12 45 46 :=
  spanLayer12 45 46 (by decide +kernel)
  (span_join9 (testX12 45) 0 8 46
    (span_checked9 (testX12 45) 0 8 cert12_13item402)
    (span_join9 (testX12 45) 8 14 46
    (span_checked9 (testX12 45) 8 6 cert12_13item403)
    (span_checked9 (testX12 45) 14 32 cert12_13item404)))

theorem low12Level46 : Span9 layer12 46 47 :=
  spanLayer12 46 47 (by decide +kernel)
  (span_join9 (testX12 46) 0 6 47
    (span_checked9 (testX12 46) 0 6 cert12_13item405)
    (span_join9 (testX12 46) 6 7 47
    (spanXofY12 46 6 29 78 276 (by decide +kernel)
  (span_join9 (testY12 46 29) 78 79 354
    (spanYofT12 46 29 78 157 25948 77780 (by decide +kernel)
  (combineRun12 46 29 157 25948 77780 44 (by decide)
   (combineRun12 46 29 157 25948 38890 43 (by decide)
   (combineRun12 46 29 157 25948 19445 42 (by decide)
   (combineRun12 46 29 157 25948 9722 41 (by decide)
   (combineRun12 46 29 157 25948 4861 40 (by decide)
   cert12_13item406
   cert12_13item407)
   (combineRun12 46 29 157 30809 4861 40 (by decide)
   cert12_13item408
   cert12_13item409))
   (combineRun12 46 29 157 35670 9723 41 (by decide)
   (combineRun12 46 29 157 35670 4861 40 (by decide)
   cert12_13item410
   cert12_13item411)
   (combineRun12 46 29 157 40531 4862 40 (by decide)
   cert12_13item412
   cert12_13item413)))
   (combineRun12 46 29 157 45393 19445 42 (by decide)
   (combineRun12 46 29 157 45393 9722 41 (by decide)
   (combineRun12 46 29 157 45393 4861 40 (by decide)
   cert12_13item414
   cert12_13item415)
   (combineRun12 46 29 157 50254 4861 40 (by decide)
   cert12_13item416
   cert12_13item417))
   (combineRun12 46 29 157 55115 9723 41 (by decide)
   (combineRun12 46 29 157 55115 4861 40 (by decide)
   cert12_13item418
   cert12_13item419)
   cert12_13item420)))
   cert12_13item421))
    (span_checked9 (testY12 46 29) 79 275 cert12_13item422)))
    (span_checked9 (testX12 46) 7 40 cert12_13item423)))

theorem low12Level47 : Span9 layer12 47 48 :=
  spanLayer12 47 48 (by decide +kernel)
  (span_join9 (testX12 47) 0 7 48
    (span_join9 (testX12 47) 0 6 7
    (span_checked9 (testX12 47) 0 6 cert12_13item424)
    (spanXofY12 47 6 29 88 308 (by decide +kernel)
  (span_join9 (testY12 47 29) 88 183 396
    (span_checked9 (testY12 47 29) 88 95 cert12_13item425)
    (span_checked9 (testY12 47 29) 183 213 cert12_13item426))))
    (span_join9 (testX12 47) 7 12 48
    (span_checked9 (testX12 47) 7 5 cert12_13item427)
    (span_checked9 (testX12 47) 12 36 cert12_13item428)))

theorem low12Level48 : Span9 layer12 48 49 :=
  spanLayer12 48 49 (by decide +kernel)
  (span_join9 (testX12 48) 0 7 49
    (span_join9 (testX12 48) 0 6 7
    (span_checked9 (testX12 48) 0 6 cert12_13item429)
    (spanXofY12 48 6 29 99 349 (by decide +kernel)
  (span_join9 (testY12 48 29) 99 100 448
    (spanYofT12 48 29 99 199 29528 88512 (by decide +kernel)
  (combineRun12 48 29 199 29528 88512 44 (by decide)
   (combineRun12 48 29 199 29528 44256 43 (by decide)
   (combineRun12 48 29 199 29528 22128 42 (by decide)
   (combineRun12 48 29 199 29528 11064 41 (by decide)
   (combineRun12 48 29 199 29528 5532 40 (by decide)
   cert12_13item430
   cert12_13item431)
   (combineRun12 48 29 199 35060 5532 40 (by decide)
   cert12_13item432
   cert12_13item433))
   (combineRun12 48 29 199 40592 11064 41 (by decide)
   (combineRun12 48 29 199 40592 5532 40 (by decide)
   cert12_13item434
   cert12_13item435)
   (combineRun12 48 29 199 46124 5532 40 (by decide)
   cert12_13item436
   cert12_13item437)))
   (combineRun12 48 29 199 51656 22128 42 (by decide)
   (combineRun12 48 29 199 51656 11064 41 (by decide)
   (combineRun12 48 29 199 51656 5532 40 (by decide)
   cert12_13item438
   cert12_13item439)
   (combineRun12 48 29 199 57188 5532 40 (by decide)
   cert12_13item440
   cert12_13item441))
   (combineRun12 48 29 199 62720 11064 41 (by decide)
   (combineRun12 48 29 199 62720 5532 40 (by decide)
   cert12_13item442
   cert12_13item443)
   cert12_13item444)))
   cert12_13item445))
    (span_join9 (testY12 48 29) 100 260 448
    (span_checked9 (testY12 48 29) 100 160 cert12_13item446)
    (span_checked9 (testY12 48 29) 260 188 cert12_13item447)))))
    (span_join9 (testX12 48) 7 21 49
    (span_checked9 (testX12 48) 7 14 cert12_13item448)
    (span_checked9 (testX12 48) 21 28 cert12_13item449)))

theorem low12Level49 : Span9 layer12 49 50 :=
  spanLayer12 49 50 (by decide +kernel)
  (span_join9 (testX12 49) 0 7 50
    (span_join9 (testX12 49) 0 6 7
    (span_checked9 (testX12 49) 0 6 cert12_13item450)
    (spanXofY12 49 6 29 113 399 (by decide +kernel)
  (span_join9 (testY12 49 29) 113 125 512
    (span_checked9 (testY12 49 29) 113 12 cert12_13item451)
    (span_join9 (testY12 49 29) 125 261 512
    (span_checked9 (testY12 49 29) 125 136 cert12_13item452)
    (span_checked9 (testY12 49 29) 261 251 cert12_13item453)))))
    (span_join9 (testX12 49) 7 12 50
    (span_checked9 (testX12 49) 7 5 cert12_13item454)
    (span_checked9 (testX12 49) 12 38 cert12_13item455)))

theorem low12Level50 : Span9 layer12 50 51 :=
  spanLayer12 50 51 (by decide +kernel)
  (span_join9 (testX12 50) 0 7 51
    (span_join9 (testX12 50) 0 6 7
    (span_checked9 (testX12 50) 0 6 cert12_13item456)
    (spanXofY12 50 6 29 132 462 (by decide +kernel)
  (span_join9 (testY12 50 29) 132 243 594
    (span_checked9 (testY12 50 29) 132 111 cert12_13item457)
    (span_checked9 (testY12 50 29) 243 351 cert12_13item458))))
    (span_join9 (testX12 50) 7 9 51
    (span_checked9 (testX12 50) 7 2 cert12_13item459)
    (span_join9 (testX12 50) 9 10 51
    (spanXofY12 50 9 41 44 157 (by decide +kernel)
  (span_join9 (testY12 50 41) 44 45 201
    (spanYofT12 50 41 44 89 111794 335125 (by decide +kernel)
  (combineRun12 50 41 89 111794 335125 44 (by decide)
   (combineRun12 50 41 89 111794 167562 43 (by decide)
   (combineRun12 50 41 89 111794 83781 42 (by decide)
   (combineRun12 50 41 89 111794 41890 41 (by decide)
   (combineRun12 50 41 89 111794 20945 40 (by decide)
   (combineRun12 50 41 89 111794 10472 39 (by decide)
   (combineRun12 50 41 89 111794 5236 38 (by decide)
   cert12_13item460
   cert12_13item461)
   (combineRun12 50 41 89 117030 5236 38 (by decide)
   cert12_13item462
   cert12_13item463))
   (combineRun12 50 41 89 122266 10473 39 (by decide)
   (combineRun12 50 41 89 122266 5236 38 (by decide)
   cert12_13item464
   cert12_13item465)
   (combineRun12 50 41 89 127502 5237 38 (by decide)
   cert12_13item466
   cert12_13item467)))
   (combineRun12 50 41 89 132739 20945 40 (by decide)
   (combineRun12 50 41 89 132739 10472 39 (by decide)
   (combineRun12 50 41 89 132739 5236 38 (by decide)
   cert12_13item468
   cert12_13item469)
   (combineRun12 50 41 89 137975 5236 38 (by decide)
   cert12_13item470
   cert12_13item471))
   (combineRun12 50 41 89 143211 10473 39 (by decide)
   (combineRun12 50 41 89 143211 5236 38 (by decide)
   cert12_13item472
   cert12_13item473)
   (combineRun12 50 41 89 148447 5237 38 (by decide)
   cert12_13item474
   cert12_13item475))))
   (combineRun12 50 41 89 153684 41891 41 (by decide)
   (combineRun12 50 41 89 153684 20945 40 (by decide)
   (combineRun12 50 41 89 153684 10472 39 (by decide)
   (combineRun12 50 41 89 153684 5236 38 (by decide)
   cert12_13item476
   cert12_13item477)
   (combineRun12 50 41 89 158920 5236 38 (by decide)
   cert12_13item478
   cert12_13item479))
   (combineRun12 50 41 89 164156 10473 39 (by decide)
   (combineRun12 50 41 89 164156 5236 38 (by decide)
   cert12_13item480
   cert12_13item481)
   (combineRun12 50 41 89 169392 5237 38 (by decide)
   cert12_13item482
   cert12_13item483)))
   (combineRun12 50 41 89 174629 20946 40 (by decide)
   (combineRun12 50 41 89 174629 10473 39 (by decide)
   (combineRun12 50 41 89 174629 5236 38 (by decide)
   cert12_13item484
   cert12_13item485)
   (combineRun12 50 41 89 179865 5237 38 (by decide)
   cert12_13item486
   cert12_13item487))
   (combineRun12 50 41 89 185102 10473 39 (by decide)
   (combineRun12 50 41 89 185102 5236 38 (by decide)
   cert12_13item488
   cert12_13item489)
   (combineRun12 50 41 89 190338 5237 38 (by decide)
   cert12_13item490
   cert12_13item491)))))
   (combineRun12 50 41 89 195575 83781 42 (by decide)
   (combineRun12 50 41 89 195575 41890 41 (by decide)
   (combineRun12 50 41 89 195575 20945 40 (by decide)
   (combineRun12 50 41 89 195575 10472 39 (by decide)
   (combineRun12 50 41 89 195575 5236 38 (by decide)
   cert12_13item492
   cert12_13item493)
   (combineRun12 50 41 89 200811 5236 38 (by decide)
   cert12_13item494
   cert12_13item495))
   (combineRun12 50 41 89 206047 10473 39 (by decide)
   (combineRun12 50 41 89 206047 5236 38 (by decide)
   cert12_13item496
   cert12_13item497)
   (combineRun12 50 41 89 211283 5237 38 (by decide)
   cert12_13item498
   cert12_13item499)))
   (combineRun12 50 41 89 216520 20945 40 (by decide)
   (combineRun12 50 41 89 216520 10472 39 (by decide)
   (combineRun12 50 41 89 216520 5236 38 (by decide)
   cert12_13item500
   cert12_13item501)
   (combineRun12 50 41 89 221756 5236 38 (by decide)
   cert12_13item502
   cert12_13item503))
   (combineRun12 50 41 89 226992 10473 39 (by decide)
   (combineRun12 50 41 89 226992 5236 38 (by decide)
   cert12_13item504
   cert12_13item505)
   (combineRun12 50 41 89 232228 5237 38 (by decide)
   cert12_13item506
   cert12_13item507))))
   (combineRun12 50 41 89 237465 41891 41 (by decide)
   (combineRun12 50 41 89 237465 20945 40 (by decide)
   (combineRun12 50 41 89 237465 10472 39 (by decide)
   (combineRun12 50 41 89 237465 5236 38 (by decide)
   cert12_13item508
   cert12_13item509)
   (combineRun12 50 41 89 242701 5236 38 (by decide)
   cert12_13item510
   cert12_13item511))
   (combineRun12 50 41 89 247937 10473 39 (by decide)
   cert12_13item512
   cert12_13item513))
   cert12_13item514)))
   cert12_13item515))
    (span_checked9 (testY12 50 41) 45 156 cert12_13item516)))
    (span_checked9 (testX12 50) 10 41 cert12_13item517))))

theorem low12Level51 : Span9 layer12 51 52 :=
  spanLayer12 51 52 (by decide +kernel)
  (span_join9 (testX12 51) 0 7 52
    (span_join9 (testX12 51) 0 6 7
    (span_checked9 (testX12 51) 0 6 cert12_13item518)
    (spanXofY12 51 6 29 155 546 (by decide +kernel)
  (span_join9 (testY12 51 29) 155 157 701
    (span_join9 (testY12 51 29) 155 156 157
    (span_checked9 (testY12 51 29) 155 1 cert12_13item519)
    (spanYofT12 51 29 156 313 10670 31985 (by decide +kernel)
  (combineRun12 51 29 313 10670 31985 44 (by decide)
   (combineRun12 51 29 313 10670 15992 43 (by decide)
   (combineRun12 51 29 313 10670 7996 42 (by decide)
   cert12_13item520
   cert12_13item521)
   cert12_13item522)
   cert12_13item523)))
    (span_join9 (testY12 51 29) 157 233 701
    (span_checked9 (testY12 51 29) 157 76 cert12_13item524)
    (span_join9 (testY12 51 29) 233 419 701
    (span_checked9 (testY12 51 29) 233 186 cert12_13item525)
    (span_checked9 (testY12 51 29) 419 282 cert12_13item526))))))
    (span_join9 (testX12 51) 7 12 52
    (span_checked9 (testX12 51) 7 5 cert12_13item527)
    (span_checked9 (testX12 51) 12 40 cert12_13item528)))

theorem low12Level52 : Span9 layer12 52 53 :=
  spanLayer12 52 53 (by decide +kernel)
  (span_join9 (testX12 52) 0 7 53
    (span_join9 (testX12 52) 0 6 7
    (span_checked9 (testX12 52) 0 6 cert12_13item529)
    (spanXofY12 52 6 29 188 661 (by decide +kernel)
  (span_join9 (testY12 52 29) 188 190 849
    (span_join9 (testY12 52 29) 188 189 190
    (span_checked9 (testY12 52 29) 188 1 cert12_13item530)
    (spanYofT12 52 29 189 379 12978 38905 (by decide +kernel)
  (combineRun12 52 29 379 12978 38905 44 (by decide)
   (combineRun12 52 29 379 12978 19452 43 (by decide)
   (combineRun12 52 29 379 12978 9726 42 (by decide)
   cert12_13item531
   cert12_13item532)
   cert12_13item533)
   cert12_13item534)))
    (span_join9 (testY12 52 29) 190 245 849
    (span_checked9 (testY12 52 29) 190 55 cert12_13item535)
    (span_join9 (testY12 52 29) 245 371 849
    (span_checked9 (testY12 52 29) 245 126 cert12_13item536)
    (span_checked9 (testY12 52 29) 371 478 cert12_13item537))))))
    (span_join9 (testX12 52) 7 14 53
    (span_checked9 (testX12 52) 7 7 cert12_13item538)
    (span_checked9 (testX12 52) 14 39 cert12_13item539)))

theorem low12Level53 : Span9 layer12 53 54 :=
  spanLayer12 53 54 (by decide +kernel)
  (span_join9 (testX12 53) 0 14 54
    (span_checked9 (testX12 53) 0 14 cert12_13item540)
    (span_checked9 (testX12 53) 14 40 cert12_13item541))

theorem low12Level54 : Span9 layer12 54 55 :=
  spanLayer12 54 55 (by decide +kernel)
  (span_join9 (testX12 54) 0 9 55
    (span_join9 (testX12 54) 0 6 9
    (span_checked9 (testX12 54) 0 6 cert12_13item542)
    (span_join9 (testX12 54) 6 7 9
    (spanXofY12 54 6 29 313 1097 (by decide +kernel)
  (span_join9 (testY12 54 29) 313 321 1410
    (span_join9 (testY12 54 29) 313 316 321
    (span_join9 (testY12 54 29) 313 315 316
    (span_checked9 (testY12 54 29) 313 2 cert12_13item543)
    (spanYofT12 54 29 315 631 16107 48287 (by decide +kernel)
  (combineRun12 54 29 631 16107 48287 44 (by decide)
   (combineRun12 54 29 631 16107 24143 43 (by decide)
   (combineRun12 54 29 631 16107 12071 42 (by decide)
   (combineRun12 54 29 631 16107 6035 41 (by decide)
   cert12_13item544
   cert12_13item545)
   cert12_13item546)
   cert12_13item547)
   cert12_13item548)))
    (span_join9 (testY12 54 29) 316 320 321
    (span_checked9 (testY12 54 29) 316 4 cert12_13item549)
    (spanYofT12 54 29 320 641 5155 15456 (by decide +kernel)
  (combineRun12 54 29 641 5155 15456 44 (by decide)
   (combineRun12 54 29 641 5155 7728 43 (by decide)
   cert12_13item550
   cert12_13item551)
   cert12_13item552))))
    (span_join9 (testY12 54 29) 321 375 1410
    (span_join9 (testY12 54 29) 321 329 375
    (span_checked9 (testY12 54 29) 321 8 cert12_13item553)
    (span_checked9 (testY12 54 29) 329 46 cert12_13item554))
    (span_join9 (testY12 54 29) 375 473 1410
    (span_checked9 (testY12 54 29) 375 98 cert12_13item555)
    (span_join9 (testY12 54 29) 473 615 1410
    (span_checked9 (testY12 54 29) 473 142 cert12_13item556)
    (span_checked9 (testY12 54 29) 615 795 cert12_13item557))))))
    (span_checked9 (testX12 54) 7 2 cert12_13item558)))
    (span_join9 (testX12 54) 9 14 55
    (span_checked9 (testX12 54) 9 5 cert12_13item559)
    (span_join9 (testX12 54) 14 15 55
    (spanXofY12 54 14 61 33 118 (by decide +kernel)
  (span_join9 (testY12 54 61) 33 34 151
    (spanYofT12 54 61 33 67 5363 16078 (by decide +kernel)
  (combineRun12 54 61 67 5363 16078 44 (by decide)
   (combineRun12 54 61 67 5363 8039 43 (by decide)
   cert12_13item560
   cert12_13item561)
   cert12_13item562))
    (span_checked9 (testY12 54 61) 34 117 cert12_13item563)))
    (span_checked9 (testX12 54) 15 40 cert12_13item564))))

theorem low12Level55 : Span9 layer12 55 56 :=
  spanLayer12 55 56 (by decide +kernel)
  (span_join9 (testX12 55) 0 7 56
    (span_join9 (testX12 55) 0 6 7
    (span_checked9 (testX12 55) 0 6 cert12_13item565)
    (spanXofY12 55 6 29 456 1595 (by decide +kernel)
  (span_join9 (testY12 55 29) 456 546 2051
    (span_join9 (testY12 55 29) 456 460 546
    (span_join9 (testY12 55 29) 456 459 460
    (span_checked9 (testY12 55 29) 456 3 cert12_13item566)
    (spanYofT12 55 29 459 919 20940 62777 (by decide +kernel)
  (combineRun12 55 29 919 20940 62777 44 (by decide)
   (combineRun12 55 29 919 20940 31388 43 (by decide)
   (combineRun12 55 29 919 20940 15694 42 (by decide)
   cert12_13item567
   cert12_13item568)
   cert12_13item569)
   cert12_13item570)))
    (span_join9 (testY12 55 29) 460 483 546
    (span_checked9 (testY12 55 29) 460 23 cert12_13item571)
    (span_checked9 (testY12 55 29) 483 63 cert12_13item572)))
    (span_join9 (testY12 55 29) 546 741 2051
    (span_join9 (testY12 55 29) 546 641 741
    (span_checked9 (testY12 55 29) 546 95 cert12_13item573)
    (span_checked9 (testY12 55 29) 641 100 cert12_13item574))
    (span_join9 (testY12 55 29) 741 888 2051
    (span_checked9 (testY12 55 29) 741 147 cert12_13item575)
    (span_join9 (testY12 55 29) 888 1136 2051
    (span_checked9 (testY12 55 29) 888 248 cert12_13item576)
    (span_checked9 (testY12 55 29) 1136 915 cert12_13item577)))))))
    (span_join9 (testX12 55) 7 12 56
    (span_checked9 (testX12 55) 7 5 cert12_13item578)
    (span_checked9 (testX12 55) 12 44 cert12_13item579)))

theorem low12Level56 : Span9 layer12 56 57 :=
  spanLayer12 56 57 (by decide +kernel)
  (span_join9 (testX12 56) 0 7 57
    (span_join9 (testX12 56) 0 6 7
    (span_checked9 (testX12 56) 0 6 cert12_13item580)
    (spanXofY12 56 6 29 812 2843 (by decide +kernel)
  (span_join9 (testY12 56 29) 812 1013 3655
    (span_join9 (testY12 56 29) 812 846 1013
    (span_join9 (testY12 56 29) 812 818 846
    (span_checked9 (testY12 56 29) 812 6 cert12_13item581)
    (span_join9 (testY12 56 29) 818 819 846
    (spanYofT12 56 29 818 1637 39104 117233 (by decide +kernel)
  (combineRun12 56 29 1637 39104 117233 44 (by decide)
   (combineRun12 56 29 1637 39104 58616 43 (by decide)
   (combineRun12 56 29 1637 39104 29308 42 (by decide)
   (combineRun12 56 29 1637 39104 14654 41 (by decide)
   (combineRun12 56 29 1637 39104 7327 40 (by decide)
   cert12_13item582
   cert12_13item583)
   cert12_13item584)
   cert12_13item585)
   cert12_13item586)
   cert12_13item587))
    (span_checked9 (testY12 56 29) 819 27 cert12_13item588)))
    (span_join9 (testY12 56 29) 846 861 1013
    (span_checked9 (testY12 56 29) 846 15 cert12_13item589)
    (span_join9 (testY12 56 29) 861 923 1013
    (span_checked9 (testY12 56 29) 861 62 cert12_13item590)
    (span_checked9 (testY12 56 29) 923 90 cert12_13item591))))
    (span_join9 (testY12 56 29) 1013 1365 3655
    (span_join9 (testY12 56 29) 1013 1136 1365
    (span_checked9 (testY12 56 29) 1013 123 cert12_13item592)
    (span_join9 (testY12 56 29) 1136 1269 1365
    (span_checked9 (testY12 56 29) 1136 133 cert12_13item593)
    (span_checked9 (testY12 56 29) 1269 96 cert12_13item594)))
    (span_join9 (testY12 56 29) 1365 1884 3655
    (span_join9 (testY12 56 29) 1365 1584 1884
    (span_checked9 (testY12 56 29) 1365 219 cert12_13item595)
    (span_checked9 (testY12 56 29) 1584 300 cert12_13item596))
    (span_join9 (testY12 56 29) 1884 2395 3655
    (span_checked9 (testY12 56 29) 1884 511 cert12_13item597)
    (span_checked9 (testY12 56 29) 2395 1260 cert12_13item598)))))))
    (span_join9 (testX12 56) 7 17 57
    (span_checked9 (testX12 56) 7 10 cert12_13item599)
    (span_checked9 (testX12 56) 17 40 cert12_13item600)))

theorem low12Level57 : Span9 layer12 57 58 :=
  spanLayer12 57 58 (by decide +kernel)
  (span_join9 (testX12 57) 0 7 58
    (span_join9 (testX12 57) 0 6 7
    (span_checked9 (testX12 57) 0 6 cert12_13item601)
    (spanXofY12 57 6 29 3307 11571 (by decide +kernel)
  (span_join9 (testY12 57 29) 3307 3519 14878
    (span_join9 (testY12 57 29) 3307 3382 3519
    (span_join9 (testY12 57 29) 3307 3345 3382
    (span_join9 (testY12 57 29) 3307 3329 3345
    (span_join9 (testY12 57 29) 3307 3318 3329
    (span_join9 (testY12 57 29) 3307 3309 3318
    (span_checked9 (testY12 57 29) 3307 2 cert12_13item602)
    (span_join9 (testY12 57 29) 3309 3310 3318
    (spanYofT12 57 29 3309 6619 1492715 4475135 (by decide +kernel)
  (combineRun12 57 29 6619 1492715 4475135 44 (by decide)
   (combineRun12 57 29 6619 1492715 2237567 43 (by decide)
   (combineRun12 57 29 6619 1492715 1118783 42 (by decide)
   (combineRun12 57 29 6619 1492715 559391 41 (by decide)
   (combineRun12 57 29 6619 1492715 279695 40 (by decide)
   (combineRun12 57 29 6619 1492715 139847 39 (by decide)
   (combineRun12 57 29 6619 1492715 69923 38 (by decide)
   (combineRun12 57 29 6619 1492715 34961 37 (by decide)
   (combineRun12 57 29 6619 1492715 17480 36 (by decide)
   (combineRun12 57 29 6619 1492715 8740 35 (by decide)
   cert12_13item603
   cert12_13item604)
   (combineRun12 57 29 6619 1501455 8740 35 (by decide)
   cert12_13item605
   cert12_13item606))
   (combineRun12 57 29 6619 1510195 17481 36 (by decide)
   (combineRun12 57 29 6619 1510195 8740 35 (by decide)
   cert12_13item607
   cert12_13item608)
   (combineRun12 57 29 6619 1518935 8741 35 (by decide)
   cert12_13item609
   cert12_13item610)))
   (combineRun12 57 29 6619 1527676 34962 37 (by decide)
   (combineRun12 57 29 6619 1527676 17481 36 (by decide)
   (combineRun12 57 29 6619 1527676 8740 35 (by decide)
   cert12_13item611
   cert12_13item612)
   (combineRun12 57 29 6619 1536416 8741 35 (by decide)
   cert12_13item613
   cert12_13item614))
   (combineRun12 57 29 6619 1545157 17481 36 (by decide)
   (combineRun12 57 29 6619 1545157 8740 35 (by decide)
   cert12_13item615
   cert12_13item616)
   (combineRun12 57 29 6619 1553897 8741 35 (by decide)
   cert12_13item617
   cert12_13item618))))
   (combineRun12 57 29 6619 1562638 69924 38 (by decide)
   (combineRun12 57 29 6619 1562638 34962 37 (by decide)
   (combineRun12 57 29 6619 1562638 17481 36 (by decide)
   (combineRun12 57 29 6619 1562638 8740 35 (by decide)
   cert12_13item619
   cert12_13item620)
   (combineRun12 57 29 6619 1571378 8741 35 (by decide)
   cert12_13item621
   cert12_13item622))
   (combineRun12 57 29 6619 1580119 17481 36 (by decide)
   (combineRun12 57 29 6619 1580119 8740 35 (by decide)
   cert12_13item623
   cert12_13item624)
   (combineRun12 57 29 6619 1588859 8741 35 (by decide)
   cert12_13item625
   cert12_13item626)))
   (combineRun12 57 29 6619 1597600 34962 37 (by decide)
   (combineRun12 57 29 6619 1597600 17481 36 (by decide)
   (combineRun12 57 29 6619 1597600 8740 35 (by decide)
   cert12_13item627
   cert12_13item628)
   (combineRun12 57 29 6619 1606340 8741 35 (by decide)
   cert12_13item629
   cert12_13item630))
   (combineRun12 57 29 6619 1615081 17481 36 (by decide)
   (combineRun12 57 29 6619 1615081 8740 35 (by decide)
   cert12_13item631
   cert12_13item632)
   (combineRun12 57 29 6619 1623821 8741 35 (by decide)
   cert12_13item633
   cert12_13item634)))))
   (combineRun12 57 29 6619 1632562 139848 39 (by decide)
   (combineRun12 57 29 6619 1632562 69924 38 (by decide)
   (combineRun12 57 29 6619 1632562 34962 37 (by decide)
   (combineRun12 57 29 6619 1632562 17481 36 (by decide)
   (combineRun12 57 29 6619 1632562 8740 35 (by decide)
   cert12_13item635
   cert12_13item636)
   (combineRun12 57 29 6619 1641302 8741 35 (by decide)
   cert12_13item637
   cert12_13item638))
   (combineRun12 57 29 6619 1650043 17481 36 (by decide)
   (combineRun12 57 29 6619 1650043 8740 35 (by decide)
   cert12_13item639
   cert12_13item640)
   (combineRun12 57 29 6619 1658783 8741 35 (by decide)
   cert12_13item641
   cert12_13item642)))
   (combineRun12 57 29 6619 1667524 34962 37 (by decide)
   (combineRun12 57 29 6619 1667524 17481 36 (by decide)
   (combineRun12 57 29 6619 1667524 8740 35 (by decide)
   cert12_13item643
   cert12_13item644)
   (combineRun12 57 29 6619 1676264 8741 35 (by decide)
   cert12_13item645
   cert12_13item646))
   (combineRun12 57 29 6619 1685005 17481 36 (by decide)
   (combineRun12 57 29 6619 1685005 8740 35 (by decide)
   cert12_13item647
   cert12_13item648)
   (combineRun12 57 29 6619 1693745 8741 35 (by decide)
   cert12_13item649
   cert12_13item650))))
   (combineRun12 57 29 6619 1702486 69924 38 (by decide)
   (combineRun12 57 29 6619 1702486 34962 37 (by decide)
   (combineRun12 57 29 6619 1702486 17481 36 (by decide)
   (combineRun12 57 29 6619 1702486 8740 35 (by decide)
   cert12_13item651
   cert12_13item652)
   (combineRun12 57 29 6619 1711226 8741 35 (by decide)
   cert12_13item653
   cert12_13item654))
   (combineRun12 57 29 6619 1719967 17481 36 (by decide)
   (combineRun12 57 29 6619 1719967 8740 35 (by decide)
   cert12_13item655
   cert12_13item656)
   (combineRun12 57 29 6619 1728707 8741 35 (by decide)
   cert12_13item657
   cert12_13item658)))
   (combineRun12 57 29 6619 1737448 34962 37 (by decide)
   (combineRun12 57 29 6619 1737448 17481 36 (by decide)
   (combineRun12 57 29 6619 1737448 8740 35 (by decide)
   cert12_13item659
   cert12_13item660)
   (combineRun12 57 29 6619 1746188 8741 35 (by decide)
   cert12_13item661
   cert12_13item662))
   (combineRun12 57 29 6619 1754929 17481 36 (by decide)
   (combineRun12 57 29 6619 1754929 8740 35 (by decide)
   cert12_13item663
   cert12_13item664)
   (combineRun12 57 29 6619 1763669 8741 35 (by decide)
   cert12_13item665
   cert12_13item666))))))
   (combineRun12 57 29 6619 1772410 279696 40 (by decide)
   (combineRun12 57 29 6619 1772410 139848 39 (by decide)
   (combineRun12 57 29 6619 1772410 69924 38 (by decide)
   (combineRun12 57 29 6619 1772410 34962 37 (by decide)
   (combineRun12 57 29 6619 1772410 17481 36 (by decide)
   (combineRun12 57 29 6619 1772410 8740 35 (by decide)
   cert12_13item667
   cert12_13item668)
   (combineRun12 57 29 6619 1781150 8741 35 (by decide)
   cert12_13item669
   cert12_13item670))
   (combineRun12 57 29 6619 1789891 17481 36 (by decide)
   (combineRun12 57 29 6619 1789891 8740 35 (by decide)
   cert12_13item671
   cert12_13item672)
   (combineRun12 57 29 6619 1798631 8741 35 (by decide)
   cert12_13item673
   cert12_13item674)))
   (combineRun12 57 29 6619 1807372 34962 37 (by decide)
   (combineRun12 57 29 6619 1807372 17481 36 (by decide)
   (combineRun12 57 29 6619 1807372 8740 35 (by decide)
   cert12_13item675
   cert12_13item676)
   (combineRun12 57 29 6619 1816112 8741 35 (by decide)
   cert12_13item677
   cert12_13item678))
   (combineRun12 57 29 6619 1824853 17481 36 (by decide)
   (combineRun12 57 29 6619 1824853 8740 35 (by decide)
   cert12_13item679
   cert12_13item680)
   (combineRun12 57 29 6619 1833593 8741 35 (by decide)
   cert12_13item681
   cert12_13item682))))
   (combineRun12 57 29 6619 1842334 69924 38 (by decide)
   (combineRun12 57 29 6619 1842334 34962 37 (by decide)
   (combineRun12 57 29 6619 1842334 17481 36 (by decide)
   (combineRun12 57 29 6619 1842334 8740 35 (by decide)
   cert12_13item683
   cert12_13item684)
   (combineRun12 57 29 6619 1851074 8741 35 (by decide)
   cert12_13item685
   cert12_13item686))
   (combineRun12 57 29 6619 1859815 17481 36 (by decide)
   (combineRun12 57 29 6619 1859815 8740 35 (by decide)
   cert12_13item687
   cert12_13item688)
   (combineRun12 57 29 6619 1868555 8741 35 (by decide)
   cert12_13item689
   cert12_13item690)))
   (combineRun12 57 29 6619 1877296 34962 37 (by decide)
   (combineRun12 57 29 6619 1877296 17481 36 (by decide)
   (combineRun12 57 29 6619 1877296 8740 35 (by decide)
   cert12_13item691
   cert12_13item692)
   (combineRun12 57 29 6619 1886036 8741 35 (by decide)
   cert12_13item693
   cert12_13item694))
   (combineRun12 57 29 6619 1894777 17481 36 (by decide)
   (combineRun12 57 29 6619 1894777 8740 35 (by decide)
   cert12_13item695
   cert12_13item696)
   (combineRun12 57 29 6619 1903517 8741 35 (by decide)
   cert12_13item697
   cert12_13item698)))))
   (combineRun12 57 29 6619 1912258 139848 39 (by decide)
   (combineRun12 57 29 6619 1912258 69924 38 (by decide)
   (combineRun12 57 29 6619 1912258 34962 37 (by decide)
   (combineRun12 57 29 6619 1912258 17481 36 (by decide)
   (combineRun12 57 29 6619 1912258 8740 35 (by decide)
   cert12_13item699
   cert12_13item700)
   (combineRun12 57 29 6619 1920998 8741 35 (by decide)
   cert12_13item701
   cert12_13item702))
   (combineRun12 57 29 6619 1929739 17481 36 (by decide)
   (combineRun12 57 29 6619 1929739 8740 35 (by decide)
   cert12_13item703
   cert12_13item704)
   (combineRun12 57 29 6619 1938479 8741 35 (by decide)
   cert12_13item705
   cert12_13item706)))
   (combineRun12 57 29 6619 1947220 34962 37 (by decide)
   (combineRun12 57 29 6619 1947220 17481 36 (by decide)
   (combineRun12 57 29 6619 1947220 8740 35 (by decide)
   cert12_13item707
   cert12_13item708)
   (combineRun12 57 29 6619 1955960 8741 35 (by decide)
   cert12_13item709
   cert12_13item710))
   (combineRun12 57 29 6619 1964701 17481 36 (by decide)
   (combineRun12 57 29 6619 1964701 8740 35 (by decide)
   cert12_13item711
   cert12_13item712)
   (combineRun12 57 29 6619 1973441 8741 35 (by decide)
   cert12_13item713
   cert12_13item714))))
   (combineRun12 57 29 6619 1982182 69924 38 (by decide)
   (combineRun12 57 29 6619 1982182 34962 37 (by decide)
   (combineRun12 57 29 6619 1982182 17481 36 (by decide)
   (combineRun12 57 29 6619 1982182 8740 35 (by decide)
   cert12_13item715
   cert12_13item716)
   (combineRun12 57 29 6619 1990922 8741 35 (by decide)
   cert12_13item717
   cert12_13item718))
   (combineRun12 57 29 6619 1999663 17481 36 (by decide)
   (combineRun12 57 29 6619 1999663 8740 35 (by decide)
   cert12_13item719
   cert12_13item720)
   (combineRun12 57 29 6619 2008403 8741 35 (by decide)
   cert12_13item721
   cert12_13item722)))
   (combineRun12 57 29 6619 2017144 34962 37 (by decide)
   (combineRun12 57 29 6619 2017144 17481 36 (by decide)
   (combineRun12 57 29 6619 2017144 8740 35 (by decide)
   cert12_13item723
   cert12_13item724)
   (combineRun12 57 29 6619 2025884 8741 35 (by decide)
   cert12_13item725
   cert12_13item726))
   (combineRun12 57 29 6619 2034625 17481 36 (by decide)
   (combineRun12 57 29 6619 2034625 8740 35 (by decide)
   cert12_13item727
   cert12_13item728)
   (combineRun12 57 29 6619 2043365 8741 35 (by decide)
   cert12_13item729
   cert12_13item730)))))))
   (combineRun12 57 29 6619 2052106 559392 41 (by decide)
   (combineRun12 57 29 6619 2052106 279696 40 (by decide)
   (combineRun12 57 29 6619 2052106 139848 39 (by decide)
   (combineRun12 57 29 6619 2052106 69924 38 (by decide)
   (combineRun12 57 29 6619 2052106 34962 37 (by decide)
   (combineRun12 57 29 6619 2052106 17481 36 (by decide)
   cert12_13item731
   cert12_13item732)
   (combineRun12 57 29 6619 2069587 17481 36 (by decide)
   cert12_13item733
   cert12_13item734))
   (combineRun12 57 29 6619 2087068 34962 37 (by decide)
   (combineRun12 57 29 6619 2087068 17481 36 (by decide)
   cert12_13item735
   cert12_13item736)
   (combineRun12 57 29 6619 2104549 17481 36 (by decide)
   cert12_13item737
   cert12_13item738)))
   (combineRun12 57 29 6619 2122030 69924 38 (by decide)
   (combineRun12 57 29 6619 2122030 34962 37 (by decide)
   (combineRun12 57 29 6619 2122030 17481 36 (by decide)
   cert12_13item739
   cert12_13item740)
   (combineRun12 57 29 6619 2139511 17481 36 (by decide)
   cert12_13item741
   cert12_13item742))
   (combineRun12 57 29 6619 2156992 34962 37 (by decide)
   (combineRun12 57 29 6619 2156992 17481 36 (by decide)
   cert12_13item743
   cert12_13item744)
   (combineRun12 57 29 6619 2174473 17481 36 (by decide)
   cert12_13item745
   cert12_13item746))))
   (combineRun12 57 29 6619 2191954 139848 39 (by decide)
   (combineRun12 57 29 6619 2191954 69924 38 (by decide)
   (combineRun12 57 29 6619 2191954 34962 37 (by decide)
   (combineRun12 57 29 6619 2191954 17481 36 (by decide)
   cert12_13item747
   cert12_13item748)
   (combineRun12 57 29 6619 2209435 17481 36 (by decide)
   cert12_13item749
   cert12_13item750))
   (combineRun12 57 29 6619 2226916 34962 37 (by decide)
   (combineRun12 57 29 6619 2226916 17481 36 (by decide)
   cert12_13item751
   cert12_13item752)
   (combineRun12 57 29 6619 2244397 17481 36 (by decide)
   cert12_13item753
   cert12_13item754)))
   (combineRun12 57 29 6619 2261878 69924 38 (by decide)
   (combineRun12 57 29 6619 2261878 34962 37 (by decide)
   (combineRun12 57 29 6619 2261878 17481 36 (by decide)
   cert12_13item755
   cert12_13item756)
   (combineRun12 57 29 6619 2279359 17481 36 (by decide)
   cert12_13item757
   cert12_13item758))
   (combineRun12 57 29 6619 2296840 34962 37 (by decide)
   (combineRun12 57 29 6619 2296840 17481 36 (by decide)
   cert12_13item759
   cert12_13item760)
   cert12_13item761))))
   (combineRun12 57 29 6619 2331802 279696 40 (by decide)
   (combineRun12 57 29 6619 2331802 139848 39 (by decide)
   (combineRun12 57 29 6619 2331802 69924 38 (by decide)
   (combineRun12 57 29 6619 2331802 34962 37 (by decide)
   cert12_13item762
   cert12_13item763)
   (combineRun12 57 29 6619 2366764 34962 37 (by decide)
   cert12_13item764
   cert12_13item765))
   (combineRun12 57 29 6619 2401726 69924 38 (by decide)
   (combineRun12 57 29 6619 2401726 34962 37 (by decide)
   cert12_13item766
   cert12_13item767)
   (combineRun12 57 29 6619 2436688 34962 37 (by decide)
   cert12_13item768
   cert12_13item769)))
   (combineRun12 57 29 6619 2471650 139848 39 (by decide)
   (combineRun12 57 29 6619 2471650 69924 38 (by decide)
   (combineRun12 57 29 6619 2471650 34962 37 (by decide)
   cert12_13item770
   cert12_13item771)
   (combineRun12 57 29 6619 2506612 34962 37 (by decide)
   cert12_13item772
   cert12_13item773))
   (combineRun12 57 29 6619 2541574 69924 38 (by decide)
   (combineRun12 57 29 6619 2541574 34962 37 (by decide)
   cert12_13item774
   cert12_13item775)
   (combineRun12 57 29 6619 2576536 34962 37 (by decide)
   cert12_13item776
   cert12_13item777))))))
   (combineRun12 57 29 6619 2611498 1118784 42 (by decide)
   (combineRun12 57 29 6619 2611498 559392 41 (by decide)
   (combineRun12 57 29 6619 2611498 279696 40 (by decide)
   (combineRun12 57 29 6619 2611498 139848 39 (by decide)
   (combineRun12 57 29 6619 2611498 69924 38 (by decide)
   (combineRun12 57 29 6619 2611498 34962 37 (by decide)
   cert12_13item778
   cert12_13item779)
   cert12_13item780)
   (combineRun12 57 29 6619 2681422 69924 38 (by decide)
   cert12_13item781
   cert12_13item782))
   (combineRun12 57 29 6619 2751346 139848 39 (by decide)
   (combineRun12 57 29 6619 2751346 69924 38 (by decide)
   cert12_13item783
   cert12_13item784)
   (combineRun12 57 29 6619 2821270 69924 38 (by decide)
   cert12_13item785
   cert12_13item786)))
   (combineRun12 57 29 6619 2891194 279696 40 (by decide)
   (combineRun12 57 29 6619 2891194 139848 39 (by decide)
   (combineRun12 57 29 6619 2891194 69924 38 (by decide)
   cert12_13item787
   cert12_13item788)
   (combineRun12 57 29 6619 2961118 69924 38 (by decide)
   cert12_13item789
   cert12_13item790))
   (combineRun12 57 29 6619 3031042 139848 39 (by decide)
   (combineRun12 57 29 6619 3031042 69924 38 (by decide)
   cert12_13item791
   cert12_13item792)
   (combineRun12 57 29 6619 3100966 69924 38 (by decide)
   cert12_13item793
   cert12_13item794))))
   (combineRun12 57 29 6619 3170890 559392 41 (by decide)
   (combineRun12 57 29 6619 3170890 279696 40 (by decide)
   (combineRun12 57 29 6619 3170890 139848 39 (by decide)
   cert12_13item795
   cert12_13item796)
   (combineRun12 57 29 6619 3310738 139848 39 (by decide)
   cert12_13item797
   cert12_13item798))
   cert12_13item799)))
   cert12_13item800))
    (span_checked9 (testY12 57 29) 3310 8 cert12_13item801)))
    (span_join9 (testY12 57 29) 3318 3326 3329
    (span_join9 (testY12 57 29) 3318 3319 3326
    (spanYofT12 57 29 3318 6637 350292 1050171 (by decide +kernel)
  (combineRun12 57 29 6637 350292 1050171 44 (by decide)
   (combineRun12 57 29 6637 350292 525085 43 (by decide)
   (combineRun12 57 29 6637 350292 262542 42 (by decide)
   (combineRun12 57 29 6637 350292 131271 41 (by decide)
   (combineRun12 57 29 6637 350292 65635 40 (by decide)
   (combineRun12 57 29 6637 350292 32817 39 (by decide)
   (combineRun12 57 29 6637 350292 16408 38 (by decide)
   (combineRun12 57 29 6637 350292 8204 37 (by decide)
   cert12_13item802
   cert12_13item803)
   (combineRun12 57 29 6637 358496 8204 37 (by decide)
   cert12_13item804
   cert12_13item805))
   (combineRun12 57 29 6637 366700 16409 38 (by decide)
   (combineRun12 57 29 6637 366700 8204 37 (by decide)
   cert12_13item806
   cert12_13item807)
   (combineRun12 57 29 6637 374904 8205 37 (by decide)
   cert12_13item808
   cert12_13item809)))
   (combineRun12 57 29 6637 383109 32818 39 (by decide)
   (combineRun12 57 29 6637 383109 16409 38 (by decide)
   (combineRun12 57 29 6637 383109 8204 37 (by decide)
   cert12_13item810
   cert12_13item811)
   (combineRun12 57 29 6637 391313 8205 37 (by decide)
   cert12_13item812
   cert12_13item813))
   (combineRun12 57 29 6637 399518 16409 38 (by decide)
   (combineRun12 57 29 6637 399518 8204 37 (by decide)
   cert12_13item814
   cert12_13item815)
   (combineRun12 57 29 6637 407722 8205 37 (by decide)
   cert12_13item816
   cert12_13item817))))
   (combineRun12 57 29 6637 415927 65636 40 (by decide)
   (combineRun12 57 29 6637 415927 32818 39 (by decide)
   (combineRun12 57 29 6637 415927 16409 38 (by decide)
   (combineRun12 57 29 6637 415927 8204 37 (by decide)
   cert12_13item818
   cert12_13item819)
   (combineRun12 57 29 6637 424131 8205 37 (by decide)
   cert12_13item820
   cert12_13item821))
   (combineRun12 57 29 6637 432336 16409 38 (by decide)
   (combineRun12 57 29 6637 432336 8204 37 (by decide)
   cert12_13item822
   cert12_13item823)
   (combineRun12 57 29 6637 440540 8205 37 (by decide)
   cert12_13item824
   cert12_13item825)))
   (combineRun12 57 29 6637 448745 32818 39 (by decide)
   (combineRun12 57 29 6637 448745 16409 38 (by decide)
   (combineRun12 57 29 6637 448745 8204 37 (by decide)
   cert12_13item826
   cert12_13item827)
   (combineRun12 57 29 6637 456949 8205 37 (by decide)
   cert12_13item828
   cert12_13item829))
   (combineRun12 57 29 6637 465154 16409 38 (by decide)
   (combineRun12 57 29 6637 465154 8204 37 (by decide)
   cert12_13item830
   cert12_13item831)
   (combineRun12 57 29 6637 473358 8205 37 (by decide)
   cert12_13item832
   cert12_13item833)))))
   (combineRun12 57 29 6637 481563 131271 41 (by decide)
   (combineRun12 57 29 6637 481563 65635 40 (by decide)
   (combineRun12 57 29 6637 481563 32817 39 (by decide)
   (combineRun12 57 29 6637 481563 16408 38 (by decide)
   (combineRun12 57 29 6637 481563 8204 37 (by decide)
   cert12_13item834
   cert12_13item835)
   (combineRun12 57 29 6637 489767 8204 37 (by decide)
   cert12_13item836
   cert12_13item837))
   (combineRun12 57 29 6637 497971 16409 38 (by decide)
   (combineRun12 57 29 6637 497971 8204 37 (by decide)
   cert12_13item838
   cert12_13item839)
   (combineRun12 57 29 6637 506175 8205 37 (by decide)
   cert12_13item840
   cert12_13item841)))
   (combineRun12 57 29 6637 514380 32818 39 (by decide)
   (combineRun12 57 29 6637 514380 16409 38 (by decide)
   (combineRun12 57 29 6637 514380 8204 37 (by decide)
   cert12_13item842
   cert12_13item843)
   cert12_13item844)
   (combineRun12 57 29 6637 530789 16409 38 (by decide)
   cert12_13item845
   cert12_13item846)))
   (combineRun12 57 29 6637 547198 65636 40 (by decide)
   (combineRun12 57 29 6637 547198 32818 39 (by decide)
   (combineRun12 57 29 6637 547198 16409 38 (by decide)
   cert12_13item847
   cert12_13item848)
   (combineRun12 57 29 6637 563607 16409 38 (by decide)
   cert12_13item849
   cert12_13item850))
   (combineRun12 57 29 6637 580016 32818 39 (by decide)
   (combineRun12 57 29 6637 580016 16409 38 (by decide)
   cert12_13item851
   cert12_13item852)
   cert12_13item853))))
   (combineRun12 57 29 6637 612834 262543 42 (by decide)
   (combineRun12 57 29 6637 612834 131271 41 (by decide)
   (combineRun12 57 29 6637 612834 65635 40 (by decide)
   (combineRun12 57 29 6637 612834 32817 39 (by decide)
   cert12_13item854
   cert12_13item855)
   (combineRun12 57 29 6637 645651 32818 39 (by decide)
   cert12_13item856
   cert12_13item857))
   (combineRun12 57 29 6637 678469 65636 40 (by decide)
   (combineRun12 57 29 6637 678469 32818 39 (by decide)
   cert12_13item858
   cert12_13item859)
   cert12_13item860))
   (combineRun12 57 29 6637 744105 131272 41 (by decide)
   (combineRun12 57 29 6637 744105 65636 40 (by decide)
   cert12_13item861
   cert12_13item862)
   cert12_13item863)))
   cert12_13item864))
    (span_checked9 (testY12 57 29) 3319 7 cert12_13item865))
    (span_join9 (testY12 57 29) 3326 3327 3329
    (spanYofT12 57 29 3326 6653 208903 626288 (by decide +kernel)
  (combineRun12 57 29 6653 208903 626288 44 (by decide)
   (combineRun12 57 29 6653 208903 313144 43 (by decide)
   (combineRun12 57 29 6653 208903 156572 42 (by decide)
   (combineRun12 57 29 6653 208903 78286 41 (by decide)
   (combineRun12 57 29 6653 208903 39143 40 (by decide)
   (combineRun12 57 29 6653 208903 19571 39 (by decide)
   (combineRun12 57 29 6653 208903 9785 38 (by decide)
   (combineRun12 57 29 6653 208903 4892 37 (by decide)
   cert12_13item866
   cert12_13item867)
   (combineRun12 57 29 6653 213795 4893 37 (by decide)
   cert12_13item868
   cert12_13item869))
   (combineRun12 57 29 6653 218688 9786 38 (by decide)
   (combineRun12 57 29 6653 218688 4893 37 (by decide)
   cert12_13item870
   cert12_13item871)
   (combineRun12 57 29 6653 223581 4893 37 (by decide)
   cert12_13item872
   cert12_13item873)))
   (combineRun12 57 29 6653 228474 19572 39 (by decide)
   (combineRun12 57 29 6653 228474 9786 38 (by decide)
   (combineRun12 57 29 6653 228474 4893 37 (by decide)
   cert12_13item874
   cert12_13item875)
   (combineRun12 57 29 6653 233367 4893 37 (by decide)
   cert12_13item876
   cert12_13item877))
   (combineRun12 57 29 6653 238260 9786 38 (by decide)
   (combineRun12 57 29 6653 238260 4893 37 (by decide)
   cert12_13item878
   cert12_13item879)
   (combineRun12 57 29 6653 243153 4893 37 (by decide)
   cert12_13item880
   cert12_13item881))))
   (combineRun12 57 29 6653 248046 39143 40 (by decide)
   (combineRun12 57 29 6653 248046 19571 39 (by decide)
   (combineRun12 57 29 6653 248046 9785 38 (by decide)
   cert12_13item882
   cert12_13item883)
   (combineRun12 57 29 6653 257831 9786 38 (by decide)
   cert12_13item884
   cert12_13item885))
   (combineRun12 57 29 6653 267617 19572 39 (by decide)
   cert12_13item886
   cert12_13item887)))
   (combineRun12 57 29 6653 287189 78286 41 (by decide)
   (combineRun12 57 29 6653 287189 39143 40 (by decide)
   cert12_13item888
   cert12_13item889)
   cert12_13item890))
   cert12_13item891)
   cert12_13item892))
    (span_checked9 (testY12 57 29) 3327 2 cert12_13item893))))
    (span_join9 (testY12 57 29) 3329 3337 3345
    (span_join9 (testY12 57 29) 3329 3331 3337
    (span_join9 (testY12 57 29) 3329 3330 3331
    (spanYofT12 57 29 3329 6659 181519 544190 (by decide +kernel)
  (combineRun12 57 29 6659 181519 544190 44 (by decide)
   (combineRun12 57 29 6659 181519 272095 43 (by decide)
   (combineRun12 57 29 6659 181519 136047 42 (by decide)
   (combineRun12 57 29 6659 181519 68023 41 (by decide)
   (combineRun12 57 29 6659 181519 34011 40 (by decide)
   (combineRun12 57 29 6659 181519 17005 39 (by decide)
   (combineRun12 57 29 6659 181519 8502 38 (by decide)
   cert12_13item894
   cert12_13item895)
   (combineRun12 57 29 6659 190021 8503 38 (by decide)
   cert12_13item896
   cert12_13item897))
   (combineRun12 57 29 6659 198524 17006 39 (by decide)
   (combineRun12 57 29 6659 198524 8503 38 (by decide)
   cert12_13item898
   cert12_13item899)
   cert12_13item900))
   (combineRun12 57 29 6659 215530 34012 40 (by decide)
   cert12_13item901
   cert12_13item902))
   cert12_13item903)
   cert12_13item904)
   cert12_13item905))
    (spanYofT12 57 29 3330 6661 173928 521434 (by decide +kernel)
  (combineRun12 57 29 6661 173928 521434 44 (by decide)
   (combineRun12 57 29 6661 173928 260717 43 (by decide)
   (combineRun12 57 29 6661 173928 130358 42 (by decide)
   (combineRun12 57 29 6661 173928 65179 41 (by decide)
   (combineRun12 57 29 6661 173928 32589 40 (by decide)
   (combineRun12 57 29 6661 173928 16294 39 (by decide)
   (combineRun12 57 29 6661 173928 8147 38 (by decide)
   cert12_13item906
   cert12_13item907)
   (combineRun12 57 29 6661 182075 8147 38 (by decide)
   cert12_13item908
   cert12_13item909))
   (combineRun12 57 29 6661 190222 16295 39 (by decide)
   (combineRun12 57 29 6661 190222 8147 38 (by decide)
   cert12_13item910
   cert12_13item911)
   (combineRun12 57 29 6661 198369 8148 38 (by decide)
   cert12_13item912
   cert12_13item913)))
   (combineRun12 57 29 6661 206517 32590 40 (by decide)
   (combineRun12 57 29 6661 206517 16295 39 (by decide)
   (combineRun12 57 29 6661 206517 8147 38 (by decide)
   cert12_13item914
   cert12_13item915)
   (combineRun12 57 29 6661 214664 8148 38 (by decide)
   cert12_13item916
   cert12_13item917))
   (combineRun12 57 29 6661 222812 16295 39 (by decide)
   cert12_13item918
   cert12_13item919)))
   (combineRun12 57 29 6661 239107 65179 41 (by decide)
   (combineRun12 57 29 6661 239107 32589 40 (by decide)
   (combineRun12 57 29 6661 239107 16294 39 (by decide)
   cert12_13item920
   cert12_13item921)
   cert12_13item922)
   cert12_13item923))
   (combineRun12 57 29 6661 304286 130359 42 (by decide)
   cert12_13item924
   cert12_13item925))
   cert12_13item926)))
    (span_join9 (testY12 57 29) 3331 3336 3337
    (span_checked9 (testY12 57 29) 3331 5 cert12_13item927)
    (spanYofT12 57 29 3336 6673 139100 417020 (by decide +kernel)
  (combineRun12 57 29 6673 139100 417020 44 (by decide)
   (combineRun12 57 29 6673 139100 208510 43 (by decide)
   (combineRun12 57 29 6673 139100 104255 42 (by decide)
   (combineRun12 57 29 6673 139100 52127 41 (by decide)
   (combineRun12 57 29 6673 139100 26063 40 (by decide)
   (combineRun12 57 29 6673 139100 13031 39 (by decide)
   (combineRun12 57 29 6673 139100 6515 38 (by decide)
   cert12_13item928
   cert12_13item929)
   (combineRun12 57 29 6673 145615 6516 38 (by decide)
   cert12_13item930
   cert12_13item931))
   (combineRun12 57 29 6673 152131 13032 39 (by decide)
   (combineRun12 57 29 6673 152131 6516 38 (by decide)
   cert12_13item932
   cert12_13item933)
   (combineRun12 57 29 6673 158647 6516 38 (by decide)
   cert12_13item934
   cert12_13item935)))
   (combineRun12 57 29 6673 165163 26064 40 (by decide)
   (combineRun12 57 29 6673 165163 13032 39 (by decide)
   (combineRun12 57 29 6673 165163 6516 38 (by decide)
   cert12_13item936
   cert12_13item937)
   (combineRun12 57 29 6673 171679 6516 38 (by decide)
   cert12_13item938
   cert12_13item939))
   (combineRun12 57 29 6673 178195 13032 39 (by decide)
   cert12_13item940
   cert12_13item941)))
   (combineRun12 57 29 6673 191227 52128 41 (by decide)
   (combineRun12 57 29 6673 191227 26064 40 (by decide)
   cert12_13item942
   cert12_13item943)
   cert12_13item944))
   cert12_13item945)
   cert12_13item946))))
    (span_join9 (testY12 57 29) 3337 3340 3345
    (span_join9 (testY12 57 29) 3337 3339 3340
    (span_checked9 (testY12 57 29) 3337 2 cert12_13item947)
    (spanYofT12 57 29 3339 6679 126472 379160 (by decide +kernel)
  (combineRun12 57 29 6679 126472 379160 44 (by decide)
   (combineRun12 57 29 6679 126472 189580 43 (by decide)
   (combineRun12 57 29 6679 126472 94790 42 (by decide)
   (combineRun12 57 29 6679 126472 47395 41 (by decide)
   (combineRun12 57 29 6679 126472 23697 40 (by decide)
   (combineRun12 57 29 6679 126472 11848 39 (by decide)
   (combineRun12 57 29 6679 126472 5924 38 (by decide)
   cert12_13item948
   cert12_13item949)
   (combineRun12 57 29 6679 132396 5924 38 (by decide)
   cert12_13item950
   cert12_13item951))
   (combineRun12 57 29 6679 138320 11849 39 (by decide)
   (combineRun12 57 29 6679 138320 5924 38 (by decide)
   cert12_13item952
   cert12_13item953)
   (combineRun12 57 29 6679 144244 5925 38 (by decide)
   cert12_13item954
   cert12_13item955)))
   (combineRun12 57 29 6679 150169 23698 40 (by decide)
   (combineRun12 57 29 6679 150169 11849 39 (by decide)
   cert12_13item956
   cert12_13item957)
   cert12_13item958))
   cert12_13item959)
   cert12_13item960)
   cert12_13item961)))
    (span_join9 (testY12 57 29) 3340 3344 3345
    (span_checked9 (testY12 57 29) 3340 4 cert12_13item962)
    (spanYofT12 57 29 3344 6689 109885 329432 (by decide +kernel)
  (combineRun12 57 29 6689 109885 329432 44 (by decide)
   (combineRun12 57 29 6689 109885 164716 43 (by decide)
   (combineRun12 57 29 6689 109885 82358 42 (by decide)
   (combineRun12 57 29 6689 109885 41179 41 (by decide)
   (combineRun12 57 29 6689 109885 20589 40 (by decide)
   (combineRun12 57 29 6689 109885 10294 39 (by decide)
   (combineRun12 57 29 6689 109885 5147 38 (by decide)
   cert12_13item963
   cert12_13item964)
   (combineRun12 57 29 6689 115032 5147 38 (by decide)
   cert12_13item965
   cert12_13item966))
   (combineRun12 57 29 6689 120179 10295 39 (by decide)
   (combineRun12 57 29 6689 120179 5147 38 (by decide)
   cert12_13item967
   cert12_13item968)
   cert12_13item969))
   (combineRun12 57 29 6689 130474 20590 40 (by decide)
   cert12_13item970
   cert12_13item971))
   cert12_13item972)
   cert12_13item973)
   cert12_13item974))))))
    (span_join9 (testY12 57 29) 3345 3359 3382
    (span_join9 (testY12 57 29) 3345 3351 3359
    (span_join9 (testY12 57 29) 3345 3346 3351
    (spanYofT12 57 29 3345 6691 107081 321027 (by decide +kernel)
  (combineRun12 57 29 6691 107081 321027 44 (by decide)
   (combineRun12 57 29 6691 107081 160513 43 (by decide)
   (combineRun12 57 29 6691 107081 80256 42 (by decide)
   (combineRun12 57 29 6691 107081 40128 41 (by decide)
   (combineRun12 57 29 6691 107081 20064 40 (by decide)
   (combineRun12 57 29 6691 107081 10032 39 (by decide)
   (combineRun12 57 29 6691 107081 5016 38 (by decide)
   cert12_13item975
   cert12_13item976)
   (combineRun12 57 29 6691 112097 5016 38 (by decide)
   cert12_13item977
   cert12_13item978))
   (combineRun12 57 29 6691 117113 10032 39 (by decide)
   (combineRun12 57 29 6691 117113 5016 38 (by decide)
   cert12_13item979
   cert12_13item980)
   cert12_13item981))
   (combineRun12 57 29 6691 127145 20064 40 (by decide)
   cert12_13item982
   cert12_13item983))
   cert12_13item984)
   cert12_13item985)
   cert12_13item986))
    (span_join9 (testY12 57 29) 3346 3350 3351
    (span_checked9 (testY12 57 29) 3346 4 cert12_13item987)
    (spanYofT12 57 29 3350 6701 94985 284763 (by decide +kernel)
  (combineRun12 57 29 6701 94985 284763 44 (by decide)
   (combineRun12 57 29 6701 94985 142381 43 (by decide)
   (combineRun12 57 29 6701 94985 71190 42 (by decide)
   (combineRun12 57 29 6701 94985 35595 41 (by decide)
   (combineRun12 57 29 6701 94985 17797 40 (by decide)
   (combineRun12 57 29 6701 94985 8898 39 (by decide)
   (combineRun12 57 29 6701 94985 4449 38 (by decide)
   cert12_13item988
   cert12_13item989)
   (combineRun12 57 29 6701 99434 4449 38 (by decide)
   cert12_13item990
   cert12_13item991))
   (combineRun12 57 29 6701 103883 8899 39 (by decide)
   cert12_13item992
   cert12_13item993))
   cert12_13item994)
   cert12_13item995)
   cert12_13item996)
   cert12_13item997))))
    (span_join9 (testY12 57 29) 3351 3354 3359
    (span_join9 (testY12 57 29) 3351 3352 3354
    (spanYofT12 57 29 3351 6703 92890 278483 (by decide +kernel)
  (combineRun12 57 29 6703 92890 278483 44 (by decide)
   (combineRun12 57 29 6703 92890 139241 43 (by decide)
   (combineRun12 57 29 6703 92890 69620 42 (by decide)
   (combineRun12 57 29 6703 92890 34810 41 (by decide)
   (combineRun12 57 29 6703 92890 17405 40 (by decide)
   (combineRun12 57 29 6703 92890 8702 39 (by decide)
   cert12_13item998
   cert12_13item999)
   (combineRun12 57 29 6703 101592 8703 39 (by decide)
   cert12_13item1000
   cert12_13item1001))
   (combineRun12 57 29 6703 110295 17405 40 (by decide)
   cert12_13item1002
   cert12_13item1003))
   cert12_13item1004)
   cert12_13item1005)
   cert12_13item1006))
    (span_checked9 (testY12 57 29) 3352 2 cert12_13item1007))
    (span_join9 (testY12 57 29) 3354 3355 3359
    (spanYofT12 57 29 3354 6709 87132 261220 (by decide +kernel)
  (combineRun12 57 29 6709 87132 261220 44 (by decide)
   (combineRun12 57 29 6709 87132 130610 43 (by decide)
   (combineRun12 57 29 6709 87132 65305 42 (by decide)
   (combineRun12 57 29 6709 87132 32652 41 (by decide)
   (combineRun12 57 29 6709 87132 16326 40 (by decide)
   (combineRun12 57 29 6709 87132 8163 39 (by decide)
   cert12_13item1008
   cert12_13item1009)
   (combineRun12 57 29 6709 95295 8163 39 (by decide)
   cert12_13item1010
   cert12_13item1011))
   (combineRun12 57 29 6709 103458 16326 40 (by decide)
   cert12_13item1012
   cert12_13item1013))
   cert12_13item1014)
   cert12_13item1015)
   cert12_13item1016))
    (span_checked9 (testY12 57 29) 3355 4 cert12_13item1017))))
    (span_join9 (testY12 57 29) 3359 3368 3382
    (span_join9 (testY12 57 29) 3359 3366 3368
    (span_join9 (testY12 57 29) 3359 3360 3366
    (spanYofT12 57 29 3359 6719 78991 236812 (by decide +kernel)
  (combineRun12 57 29 6719 78991 236812 44 (by decide)
   (combineRun12 57 29 6719 78991 118406 43 (by decide)
   (combineRun12 57 29 6719 78991 59203 42 (by decide)
   (combineRun12 57 29 6719 78991 29601 41 (by decide)
   (combineRun12 57 29 6719 78991 14800 40 (by decide)
   (combineRun12 57 29 6719 78991 7400 39 (by decide)
   cert12_13item1018
   cert12_13item1019)
   cert12_13item1020)
   cert12_13item1021)
   cert12_13item1022)
   cert12_13item1023)
   cert12_13item1024))
    (span_checked9 (testY12 57 29) 3360 6 cert12_13item1025))
    (span_join9 (testY12 57 29) 3366 3367 3368
    (spanYofT12 57 29 3366 6733 69882 209504 (by decide +kernel)
  (combineRun12 57 29 6733 69882 209504 44 (by decide)
   (combineRun12 57 29 6733 69882 104752 43 (by decide)
   (combineRun12 57 29 6733 69882 52376 42 (by decide)
   (combineRun12 57 29 6733 69882 26188 41 (by decide)
   (combineRun12 57 29 6733 69882 13094 40 (by decide)
   (combineRun12 57 29 6733 69882 6547 39 (by decide)
   cert12_13item1026
   cert12_13item1027)
   cert12_13item1028)
   cert12_13item1029)
   cert12_13item1030)
   cert12_13item1031)
   cert12_13item1032))
    (span_checked9 (testY12 57 29) 3367 1 cert12_13item1033)))
    (span_join9 (testY12 57 29) 3368 3380 3382
    (span_join9 (testY12 57 29) 3368 3369 3380
    (spanYofT12 57 29 3368 6737 67659 202839 (by decide +kernel)
  (combineRun12 57 29 6737 67659 202839 44 (by decide)
   (combineRun12 57 29 6737 67659 101419 43 (by decide)
   (combineRun12 57 29 6737 67659 50709 42 (by decide)
   (combineRun12 57 29 6737 67659 25354 41 (by decide)
   (combineRun12 57 29 6737 67659 12677 40 (by decide)
   (combineRun12 57 29 6737 67659 6338 39 (by decide)
   cert12_13item1034
   cert12_13item1035)
   cert12_13item1036)
   cert12_13item1037)
   cert12_13item1038)
   cert12_13item1039)
   cert12_13item1040))
    (span_checked9 (testY12 57 29) 3369 11 cert12_13item1041))
    (span_join9 (testY12 57 29) 3380 3381 3382
    (spanYofT12 57 29 3380 6761 56851 170440 (by decide +kernel)
  (combineRun12 57 29 6761 56851 170440 44 (by decide)
   (combineRun12 57 29 6761 56851 85220 43 (by decide)
   (combineRun12 57 29 6761 56851 42610 42 (by decide)
   (combineRun12 57 29 6761 56851 21305 41 (by decide)
   (combineRun12 57 29 6761 56851 10652 40 (by decide)
   (combineRun12 57 29 6761 56851 5326 39 (by decide)
   cert12_13item1042
   cert12_13item1043)
   cert12_13item1044)
   cert12_13item1045)
   cert12_13item1046)
   cert12_13item1047)
   cert12_13item1048))
    (spanYofT12 57 29 3381 6763 56108 168209 (by decide +kernel)
  (combineRun12 57 29 6763 56108 168209 44 (by decide)
   (combineRun12 57 29 6763 56108 84104 43 (by decide)
   (combineRun12 57 29 6763 56108 42052 42 (by decide)
   (combineRun12 57 29 6763 56108 21026 41 (by decide)
   (combineRun12 57 29 6763 56108 10513 40 (by decide)
   (combineRun12 57 29 6763 56108 5256 39 (by decide)
   cert12_13item1049
   cert12_13item1050)
   cert12_13item1051)
   cert12_13item1052)
   cert12_13item1053)
   cert12_13item1054)
   cert12_13item1055)))))))
    (span_join9 (testY12 57 29) 3382 3431 3519
    (span_join9 (testY12 57 29) 3382 3402 3431
    (span_join9 (testY12 57 29) 3382 3391 3402
    (span_join9 (testY12 57 29) 3382 3389 3391
    (span_checked9 (testY12 57 29) 3382 7 cert12_13item1056)
    (span_join9 (testY12 57 29) 3389 3390 3391
    (spanYofT12 57 29 3389 6779 50803 152307 (by decide +kernel)
  (combineRun12 57 29 6779 50803 152307 44 (by decide)
   (combineRun12 57 29 6779 50803 76153 43 (by decide)
   (combineRun12 57 29 6779 50803 38076 42 (by decide)
   (combineRun12 57 29 6779 50803 19038 41 (by decide)
   (combineRun12 57 29 6779 50803 9519 40 (by decide)
   cert12_13item1057
   cert12_13item1058)
   cert12_13item1059)
   cert12_13item1060)
   cert12_13item1061)
   cert12_13item1062))
    (spanYofT12 57 29 3390 6781 50211 150533 (by decide +kernel)
  (combineRun12 57 29 6781 50211 150533 44 (by decide)
   (combineRun12 57 29 6781 50211 75266 43 (by decide)
   (combineRun12 57 29 6781 50211 37633 42 (by decide)
   (combineRun12 57 29 6781 50211 18816 41 (by decide)
   (combineRun12 57 29 6781 50211 9408 40 (by decide)
   (combineRun12 57 29 6781 50211 4704 39 (by decide)
   cert12_13item1063
   cert12_13item1064)
   cert12_13item1065)
   cert12_13item1066)
   cert12_13item1067)
   cert12_13item1068)
   cert12_13item1069))))
    (span_join9 (testY12 57 29) 3391 3397 3402
    (span_join9 (testY12 57 29) 3391 3396 3397
    (span_checked9 (testY12 57 29) 3391 5 cert12_13item1070)
    (spanYofT12 57 29 3396 6793 46938 140717 (by decide +kernel)
  (combineRun12 57 29 6793 46938 140717 44 (by decide)
   (combineRun12 57 29 6793 46938 70358 43 (by decide)
   (combineRun12 57 29 6793 46938 35179 42 (by decide)
   (combineRun12 57 29 6793 46938 17589 41 (by decide)
   (combineRun12 57 29 6793 46938 8794 40 (by decide)
   cert12_13item1071
   cert12_13item1072)
   cert12_13item1073)
   cert12_13item1074)
   cert12_13item1075)
   cert12_13item1076)))
    (span_join9 (testY12 57 29) 3397 3401 3402
    (span_checked9 (testY12 57 29) 3397 4 cert12_13item1077)
    (spanYofT12 57 29 3401 6803 44526 133489 (by decide +kernel)
  (combineRun12 57 29 6803 44526 133489 44 (by decide)
   (combineRun12 57 29 6803 44526 66744 43 (by decide)
   (combineRun12 57 29 6803 44526 33372 42 (by decide)
   (combineRun12 57 29 6803 44526 16686 41 (by decide)
   (combineRun12 57 29 6803 44526 8343 40 (by decide)
   cert12_13item1078
   cert12_13item1079)
   cert12_13item1080)
   cert12_13item1081)
   cert12_13item1082)
   cert12_13item1083)))))
    (span_join9 (testY12 57 29) 3402 3416 3431
    (span_join9 (testY12 57 29) 3402 3414 3416
    (span_join9 (testY12 57 29) 3402 3413 3414
    (span_checked9 (testY12 57 29) 3402 11 cert12_13item1084)
    (spanYofT12 57 29 3413 6827 39660 118901 (by decide +kernel)
  (combineRun12 57 29 6827 39660 118901 44 (by decide)
   (combineRun12 57 29 6827 39660 59450 43 (by decide)
   (combineRun12 57 29 6827 39660 29725 42 (by decide)
   cert12_13item1085
   cert12_13item1086)
   cert12_13item1087)
   cert12_13item1088)))
    (span_join9 (testY12 57 29) 3414 3415 3416
    (spanYofT12 57 29 3414 6829 39304 117831 (by decide +kernel)
  (combineRun12 57 29 6829 39304 117831 44 (by decide)
   (combineRun12 57 29 6829 39304 58915 43 (by decide)
   (combineRun12 57 29 6829 39304 29457 42 (by decide)
   (combineRun12 57 29 6829 39304 14728 41 (by decide)
   (combineRun12 57 29 6829 39304 7364 40 (by decide)
   cert12_13item1089
   cert12_13item1090)
   cert12_13item1091)
   cert12_13item1092)
   cert12_13item1093)
   cert12_13item1094))
    (span_checked9 (testY12 57 29) 3415 1 cert12_13item1095)))
    (span_join9 (testY12 57 29) 3416 3420 3431
    (span_join9 (testY12 57 29) 3416 3417 3420
    (spanYofT12 57 29 3416 6833 38610 115752 (by decide +kernel)
  cert12_13item1096)
    (span_checked9 (testY12 57 29) 3417 3 cert12_13item1097))
    (span_join9 (testY12 57 29) 3420 3421 3431
    (spanYofT12 57 29 3420 6841 37296 111813 (by decide +kernel)
  (combineRun12 57 29 6841 37296 111813 44 (by decide)
   (combineRun12 57 29 6841 37296 55906 43 (by decide)
   (combineRun12 57 29 6841 37296 27953 42 (by decide)
   (combineRun12 57 29 6841 37296 13976 41 (by decide)
   (combineRun12 57 29 6841 37296 6988 40 (by decide)
   cert12_13item1098
   cert12_13item1099)
   cert12_13item1100)
   cert12_13item1101)
   cert12_13item1102)
   cert12_13item1103))
    (span_checked9 (testY12 57 29) 3421 10 cert12_13item1104)))))
    (span_join9 (testY12 57 29) 3431 3474 3519
    (span_join9 (testY12 57 29) 3431 3449 3474
    (span_join9 (testY12 57 29) 3431 3435 3449
    (span_join9 (testY12 57 29) 3431 3434 3435
    (span_checked9 (testY12 57 29) 3431 3 cert12_13item1105)
    (span_checked9 (testY12 57 29) 3434 1 cert12_13item1106))
    (span_join9 (testY12 57 29) 3435 3441 3449
    (span_checked9 (testY12 57 29) 3435 6 cert12_13item1107)
    (span_checked9 (testY12 57 29) 3441 8 cert12_13item1108)))
    (span_join9 (testY12 57 29) 3449 3458 3474
    (span_join9 (testY12 57 29) 3449 3453 3458
    (span_checked9 (testY12 57 29) 3449 4 cert12_13item1109)
    (span_checked9 (testY12 57 29) 3453 5 cert12_13item1110))
    (span_join9 (testY12 57 29) 3458 3473 3474
    (span_checked9 (testY12 57 29) 3458 15 cert12_13item1111)
    (span_checked9 (testY12 57 29) 3473 1 cert12_13item1112))))
    (span_join9 (testY12 57 29) 3474 3491 3519
    (span_join9 (testY12 57 29) 3474 3483 3491
    (span_join9 (testY12 57 29) 3474 3479 3483
    (span_checked9 (testY12 57 29) 3474 5 cert12_13item1113)
    (span_checked9 (testY12 57 29) 3479 4 cert12_13item1114))
    (span_join9 (testY12 57 29) 3483 3485 3491
    (span_checked9 (testY12 57 29) 3483 2 cert12_13item1115)
    (span_checked9 (testY12 57 29) 3485 6 cert12_13item1116)))
    (span_join9 (testY12 57 29) 3491 3500 3519
    (span_join9 (testY12 57 29) 3491 3498 3500
    (span_checked9 (testY12 57 29) 3491 7 cert12_13item1117)
    (span_checked9 (testY12 57 29) 3498 2 cert12_13item1118))
    (span_join9 (testY12 57 29) 3500 3509 3519
    (span_checked9 (testY12 57 29) 3500 9 cert12_13item1119)
    (span_checked9 (testY12 57 29) 3509 10 cert12_13item1120)))))))
    (span_join9 (testY12 57 29) 3519 4376 14878
    (span_join9 (testY12 57 29) 3519 3753 4376
    (span_join9 (testY12 57 29) 3519 3593 3753
    (span_join9 (testY12 57 29) 3519 3551 3593
    (span_join9 (testY12 57 29) 3519 3528 3551
    (span_checked9 (testY12 57 29) 3519 9 cert12_13item1121)
    (span_join9 (testY12 57 29) 3528 3534 3551
    (span_checked9 (testY12 57 29) 3528 6 cert12_13item1122)
    (span_checked9 (testY12 57 29) 3534 17 cert12_13item1123)))
    (span_join9 (testY12 57 29) 3551 3564 3593
    (span_join9 (testY12 57 29) 3551 3560 3564
    (span_checked9 (testY12 57 29) 3551 9 cert12_13item1124)
    (span_checked9 (testY12 57 29) 3560 4 cert12_13item1125))
    (span_join9 (testY12 57 29) 3564 3579 3593
    (span_checked9 (testY12 57 29) 3564 15 cert12_13item1126)
    (span_checked9 (testY12 57 29) 3579 14 cert12_13item1127))))
    (span_join9 (testY12 57 29) 3593 3654 3753
    (span_join9 (testY12 57 29) 3593 3618 3654
    (span_join9 (testY12 57 29) 3593 3605 3618
    (span_checked9 (testY12 57 29) 3593 12 cert12_13item1128)
    (span_checked9 (testY12 57 29) 3605 13 cert12_13item1129))
    (span_join9 (testY12 57 29) 3618 3626 3654
    (span_checked9 (testY12 57 29) 3618 8 cert12_13item1130)
    (span_checked9 (testY12 57 29) 3626 28 cert12_13item1131)))
    (span_join9 (testY12 57 29) 3654 3708 3753
    (span_join9 (testY12 57 29) 3654 3675 3708
    (span_checked9 (testY12 57 29) 3654 21 cert12_13item1132)
    (span_checked9 (testY12 57 29) 3675 33 cert12_13item1133))
    (span_join9 (testY12 57 29) 3708 3738 3753
    (span_checked9 (testY12 57 29) 3708 30 cert12_13item1134)
    (span_checked9 (testY12 57 29) 3738 15 cert12_13item1135)))))
    (span_join9 (testY12 57 29) 3753 3963 4376
    (span_join9 (testY12 57 29) 3753 3821 3963
    (span_join9 (testY12 57 29) 3753 3788 3821
    (span_join9 (testY12 57 29) 3753 3773 3788
    (span_checked9 (testY12 57 29) 3753 20 cert12_13item1136)
    (span_checked9 (testY12 57 29) 3773 15 cert12_13item1137))
    (span_join9 (testY12 57 29) 3788 3789 3821
    (spanYofT12 57 29 3788 7577 9754 29242 (by decide +kernel)
  (combineRun12 57 29 7577 9754 29242 44 (by decide)
   (combineRun12 57 29 7577 9754 14621 43 (by decide)
   (combineRun12 57 29 7577 9754 7310 42 (by decide)
   cert12_13item1138
   cert12_13item1139)
   cert12_13item1140)
   cert12_13item1141))
    (span_checked9 (testY12 57 29) 3789 32 cert12_13item1142)))
    (span_join9 (testY12 57 29) 3821 3876 3963
    (span_join9 (testY12 57 29) 3821 3845 3876
    (span_checked9 (testY12 57 29) 3821 24 cert12_13item1143)
    (span_checked9 (testY12 57 29) 3845 31 cert12_13item1144))
    (span_join9 (testY12 57 29) 3876 3926 3963
    (span_checked9 (testY12 57 29) 3876 50 cert12_13item1145)
    (span_checked9 (testY12 57 29) 3926 37 cert12_13item1146))))
    (span_join9 (testY12 57 29) 3963 4145 4376
    (span_join9 (testY12 57 29) 3963 4050 4145
    (span_join9 (testY12 57 29) 3963 4008 4050
    (span_checked9 (testY12 57 29) 3963 45 cert12_13item1147)
    (span_checked9 (testY12 57 29) 4008 42 cert12_13item1148))
    (span_join9 (testY12 57 29) 4050 4109 4145
    (span_checked9 (testY12 57 29) 4050 59 cert12_13item1149)
    (span_checked9 (testY12 57 29) 4109 36 cert12_13item1150)))
    (span_join9 (testY12 57 29) 4145 4263 4376
    (span_join9 (testY12 57 29) 4145 4194 4263
    (span_checked9 (testY12 57 29) 4145 49 cert12_13item1151)
    (span_checked9 (testY12 57 29) 4194 69 cert12_13item1152))
    (span_join9 (testY12 57 29) 4263 4323 4376
    (span_checked9 (testY12 57 29) 4263 60 cert12_13item1153)
    (span_checked9 (testY12 57 29) 4323 53 cert12_13item1154))))))
    (span_join9 (testY12 57 29) 4376 5585 14878
    (span_join9 (testY12 57 29) 4376 4884 5585
    (span_join9 (testY12 57 29) 4376 4586 4884
    (span_join9 (testY12 57 29) 4376 4443 4586
    (span_checked9 (testY12 57 29) 4376 67 cert12_13item1155)
    (span_join9 (testY12 57 29) 4443 4514 4586
    (span_checked9 (testY12 57 29) 4443 71 cert12_13item1156)
    (span_checked9 (testY12 57 29) 4514 72 cert12_13item1157)))
    (span_join9 (testY12 57 29) 4586 4718 4884
    (span_join9 (testY12 57 29) 4586 4659 4718
    (span_checked9 (testY12 57 29) 4586 73 cert12_13item1158)
    (span_checked9 (testY12 57 29) 4659 59 cert12_13item1159))
    (span_join9 (testY12 57 29) 4718 4809 4884
    (span_checked9 (testY12 57 29) 4718 91 cert12_13item1160)
    (span_checked9 (testY12 57 29) 4809 75 cert12_13item1161))))
    (span_join9 (testY12 57 29) 4884 5228 5585
    (span_join9 (testY12 57 29) 4884 5055 5228
    (span_join9 (testY12 57 29) 4884 4964 5055
    (span_checked9 (testY12 57 29) 4884 80 cert12_13item1162)
    (span_checked9 (testY12 57 29) 4964 91 cert12_13item1163))
    (span_join9 (testY12 57 29) 5055 5136 5228
    (span_checked9 (testY12 57 29) 5055 81 cert12_13item1164)
    (span_checked9 (testY12 57 29) 5136 92 cert12_13item1165)))
    (span_join9 (testY12 57 29) 5228 5415 5585
    (span_join9 (testY12 57 29) 5228 5313 5415
    (span_checked9 (testY12 57 29) 5228 85 cert12_13item1166)
    (span_checked9 (testY12 57 29) 5313 102 cert12_13item1167))
    (span_join9 (testY12 57 29) 5415 5493 5585
    (span_checked9 (testY12 57 29) 5415 78 cert12_13item1168)
    (span_checked9 (testY12 57 29) 5493 92 cert12_13item1169)))))
    (span_join9 (testY12 57 29) 5585 7376 14878
    (span_join9 (testY12 57 29) 5585 6225 7376
    (span_join9 (testY12 57 29) 5585 5775 6225
    (span_join9 (testY12 57 29) 5585 5683 5775
    (span_checked9 (testY12 57 29) 5585 98 cert12_13item1170)
    (span_checked9 (testY12 57 29) 5683 92 cert12_13item1171))
    (span_join9 (testY12 57 29) 5775 5976 6225
    (span_checked9 (testY12 57 29) 5775 201 cert12_13item1172)
    (span_checked9 (testY12 57 29) 5976 249 cert12_13item1173)))
    (span_join9 (testY12 57 29) 6225 6768 7376
    (span_join9 (testY12 57 29) 6225 6503 6768
    (span_checked9 (testY12 57 29) 6225 278 cert12_13item1174)
    (span_checked9 (testY12 57 29) 6503 265 cert12_13item1175))
    (span_join9 (testY12 57 29) 6768 7071 7376
    (span_checked9 (testY12 57 29) 6768 303 cert12_13item1176)
    (span_checked9 (testY12 57 29) 7071 305 cert12_13item1177))))
    (span_join9 (testY12 57 29) 7376 8619 14878
    (span_join9 (testY12 57 29) 7376 7956 8619
    (span_join9 (testY12 57 29) 7376 7679 7956
    (span_checked9 (testY12 57 29) 7376 303 cert12_13item1178)
    (span_checked9 (testY12 57 29) 7679 277 cert12_13item1179))
    (span_join9 (testY12 57 29) 7956 8283 8619
    (span_checked9 (testY12 57 29) 7956 327 cert12_13item1180)
    (span_checked9 (testY12 57 29) 8283 336 cert12_13item1181)))
    (span_join9 (testY12 57 29) 8619 11051 14878
    (span_join9 (testY12 57 29) 8619 8951 11051
    (span_checked9 (testY12 57 29) 8619 332 cert12_13item1182)
    (span_checked9 (testY12 57 29) 8951 2100 cert12_13item1183))
    (span_join9 (testY12 57 29) 11051 14801 14878
    (span_checked9 (testY12 57 29) 11051 3750 cert12_13item1184)
    (span_checked9 (testY12 57 29) 14801 77 cert12_13item1185))))))))))
    (span_join9 (testX12 57) 7 9 58
    (span_checked9 (testX12 57) 7 2 cert12_13item1186)
    (span_join9 (testX12 57) 9 14 58
    (span_checked9 (testX12 57) 9 5 cert12_13item1187)
    (span_checked9 (testX12 57) 14 44 cert12_13item1188))))

theorem low12Level58 : Span9 layer12 58 59 :=
  spanLayer12 58 59 (by decide +kernel)
  (span_join9 (testX12 58) 0 9 59
    (span_join9 (testX12 58) 0 8 9
    (span_checked9 (testX12 58) 0 8 cert12_13item1189)
    (spanXofY12 58 8 37 96 337 (by decide +kernel)
  (span_join9 (testY12 58 37) 96 274 433
    (span_checked9 (testY12 58 37) 96 178 cert12_13item1190)
    (span_checked9 (testY12 58 37) 274 159 cert12_13item1191))))
    (span_join9 (testX12 58) 9 12 59
    (span_checked9 (testX12 58) 9 3 cert12_13item1192)
    (span_join9 (testX12 58) 12 13 59
    (spanXofY12 58 12 53 44 157 (by decide +kernel)
  (span_join9 (testY12 58 53) 44 45 201
    (spanYofT12 58 53 44 89 32224 96608 (by decide +kernel)
  (combineRun12 58 53 89 32224 96608 44 (by decide)
   (combineRun12 58 53 89 32224 48304 43 (by decide)
   (combineRun12 58 53 89 32224 24152 42 (by decide)
   (combineRun12 58 53 89 32224 12076 41 (by decide)
   (combineRun12 58 53 89 32224 6038 40 (by decide)
   cert12_13item1193
   cert12_13item1194)
   cert12_13item1195)
   cert12_13item1196)
   cert12_13item1197)
   cert12_13item1198))
    (span_checked9 (testY12 58 53) 45 156 cert12_13item1199)))
    (span_checked9 (testX12 58) 13 46 cert12_13item1200))))

theorem low12Level59 : Span9 layer12 59 60 :=
  spanLayer12 59 60 (by decide +kernel)
  (span_join9 (testX12 59) 0 9 60
    (span_checked9 (testX12 59) 0 9 cert12_13item1201)
    (span_join9 (testX12 59) 9 10 60
    (spanXofY12 59 9 41 74 261 (by decide +kernel)
  (span_join9 (testY12 59 41) 74 99 335
    (span_checked9 (testY12 59 41) 74 25 cert12_13item1202)
    (span_checked9 (testY12 59 41) 99 236 cert12_13item1203)))
    (span_checked9 (testX12 59) 10 50 cert12_13item1204)))

theorem low12Level60 : Span9 layer12 60 61 :=
  spanLayer12 60 61 (by decide +kernel)
  (span_join9 (testX12 60) 0 12 61
    (span_checked9 (testX12 60) 0 12 cert12_13item1205)
    (span_join9 (testX12 60) 12 21 61
    (span_checked9 (testX12 60) 12 9 cert12_13item1206)
    (span_checked9 (testX12 60) 21 40 cert12_13item1207)))

theorem low12Level61 : Span9 layer12 61 62 :=
  spanLayer12 61 62 (by decide +kernel)
  (span_join9 (testX12 61) 0 9 62
    (span_checked9 (testX12 61) 0 9 cert12_13item1208)
    (span_join9 (testX12 61) 9 14 62
    (span_checked9 (testX12 61) 9 5 cert12_13item1209)
    (span_checked9 (testX12 61) 14 48 cert12_13item1210)))

theorem low12Level62 : Span9 layer12 62 63 :=
  spanLayer12 62 63 (by decide +kernel)
  (span_join9 (testX12 62) 0 8 63
    (span_checked9 (testX12 62) 0 8 cert12_13item1211)
    (span_join9 (testX12 62) 8 9 63
    (spanXofY12 62 8 37 140 493 (by decide +kernel)
  (span_join9 (testY12 62 37) 140 141 633
    (spanYofT12 62 37 140 281 72231 216561 (by decide +kernel)
  (combineRun12 62 37 281 72231 216561 44 (by decide)
   (combineRun12 62 37 281 72231 108280 43 (by decide)
   (combineRun12 62 37 281 72231 54140 42 (by decide)
   (combineRun12 62 37 281 72231 27070 41 (by decide)
   (combineRun12 62 37 281 72231 13535 40 (by decide)
   (combineRun12 62 37 281 72231 6767 39 (by decide)
   cert12_13item1212
   cert12_13item1213)
   (combineRun12 62 37 281 78998 6768 39 (by decide)
   cert12_13item1214
   cert12_13item1215))
   cert12_13item1216)
   cert12_13item1217)
   cert12_13item1218)
   cert12_13item1219))
    (span_checked9 (testY12 62 37) 141 492 cert12_13item1220)))
    (span_checked9 (testX12 62) 9 54 cert12_13item1221)))

theorem low12Level63 : Span9 layer12 63 64 :=
  spanLayer12 63 64 (by decide +kernel)
  (span_join9 (testX12 63) 0 9 64
    (span_join9 (testX12 63) 0 8 9
    (span_checked9 (testX12 63) 0 8 cert12_13item1222)
    (spanXofY12 63 8 37 157 551 (by decide +kernel)
  (span_join9 (testY12 63 37) 157 278 708
    (span_checked9 (testY12 63 37) 157 121 cert12_13item1223)
    (span_checked9 (testY12 63 37) 278 430 cert12_13item1224))))
    (span_join9 (testX12 63) 9 12 64
    (span_checked9 (testX12 63) 9 3 cert12_13item1225)
    (span_checked9 (testX12 63) 12 52 cert12_13item1226)))

theorem low12Level64 : Span9 layer12 64 65 :=
  spanLayer12 64 65 (by decide +kernel)
  (span_join9 (testX12 64) 0 12 65
    (span_checked9 (testX12 64) 0 12 cert12_13item1227)
    (span_join9 (testX12 64) 12 13 65
    (spanXofY12 64 12 53 56 199 (by decide +kernel)
  (span_join9 (testY12 64 53) 56 57 255
    (spanYofT12 64 53 56 113 31040 93065 (by decide +kernel)
  (combineRun12 64 53 113 31040 93065 44 (by decide)
   (combineRun12 64 53 113 31040 46532 43 (by decide)
   (combineRun12 64 53 113 31040 23266 42 (by decide)
   (combineRun12 64 53 113 31040 11633 41 (by decide)
   cert12_13item1228
   cert12_13item1229)
   cert12_13item1230)
   cert12_13item1231)
   cert12_13item1232))
    (span_checked9 (testY12 64 53) 57 198 cert12_13item1233)))
    (span_checked9 (testX12 64) 13 52 cert12_13item1234)))

theorem low12Level65 : Span9 layer12 65 66 :=
  spanLayer12 65 66 (by decide +kernel)
  (span_join9 (testX12 65) 0 9 66
    (span_join9 (testX12 65) 0 8 9
    (span_checked9 (testX12 65) 0 8 cert12_13item1235)
    (spanXofY12 65 8 37 203 712 (by decide +kernel)
  (span_join9 (testY12 65 37) 203 299 915
    (span_checked9 (testY12 65 37) 203 96 cert12_13item1236)
    (span_checked9 (testY12 65 37) 299 616 cert12_13item1237))))
    (span_join9 (testX12 65) 9 10 66
    (spanXofY12 65 9 41 113 398 (by decide +kernel)
  (span_join9 (testY12 65 41) 113 114 511
    (span_checked9 (testY12 65 41) 113 1 cert12_13item1238)
    (span_checked9 (testY12 65 41) 114 397 cert12_13item1239)))
    (span_checked9 (testX12 65) 10 56 cert12_13item1240)))

theorem low12Level66 : Span9 layer12 66 67 :=
  spanLayer12 66 67 (by decide +kernel)
  (span_join9 (testX12 66) 0 9 67
    (span_join9 (testX12 66) 0 8 9
    (span_checked9 (testX12 66) 0 8 cert12_13item1241)
    (spanXofY12 66 8 37 236 828 (by decide +kernel)
  (span_join9 (testY12 66 37) 236 350 1064
    (span_checked9 (testY12 66 37) 236 114 cert12_13item1242)
    (span_checked9 (testY12 66 37) 350 714 cert12_13item1243))))
    (span_join9 (testX12 66) 9 12 67
    (span_checked9 (testX12 66) 9 3 cert12_13item1244)
    (span_checked9 (testX12 66) 12 55 cert12_13item1245)))

theorem low12Level67 : Span9 layer12 67 68 :=
  spanLayer12 67 68 (by decide +kernel)
  (span_join9 (testX12 67) 0 8 68
    (span_checked9 (testX12 67) 0 8 cert12_13item1246)
    (span_join9 (testX12 67) 8 9 68
    (spanXofY12 67 8 37 280 983 (by decide +kernel)
  (span_join9 (testY12 67 37) 280 380 1263
    (span_checked9 (testY12 67 37) 280 100 cert12_13item1247)
    (span_checked9 (testY12 67 37) 380 883 cert12_13item1248)))
    (span_checked9 (testX12 67) 9 59 cert12_13item1249)))

theorem low12Level68 : Span9 layer12 68 69 :=
  spanLayer12 68 69 (by decide +kernel)
  (span_join9 (testX12 68) 0 12 69
    (span_checked9 (testX12 68) 0 12 cert12_13item1250)
    (span_checked9 (testX12 68) 12 57 cert12_13item1251))

theorem low12Level69 : Span9 layer12 69 70 :=
  spanLayer12 69 70 (by decide +kernel)
  (span_join9 (testX12 69) 0 12 70
    (span_checked9 (testX12 69) 0 12 cert12_13item1252)
    (span_checked9 (testX12 69) 12 58 cert12_13item1253))

theorem low12Level70 : Span9 layer12 70 71 :=
  spanLayer12 70 72 (by decide +kernel)
  (span_join9 (testX12 70) 0 9 72
    (span_join9 (testX12 70) 0 8 9
    (span_checked9 (testX12 70) 0 8 cert12_13item1254)
    (spanXofY12 70 8 37 597 2093 (by decide +kernel)
  (span_join9 (testY12 70 37) 597 818 2690
    (span_join9 (testY12 70 37) 597 663 818
    (span_checked9 (testY12 70 37) 597 66 cert12_13item1255)
    (span_checked9 (testY12 70 37) 663 155 cert12_13item1256))
    (span_join9 (testY12 70 37) 818 1013 2690
    (span_checked9 (testY12 70 37) 818 195 cert12_13item1257)
    (span_checked9 (testY12 70 37) 1013 1677 cert12_13item1258)))))
    (span_join9 (testX12 70) 9 10 72
    (spanXofY12 70 9 41 179 629 (by decide +kernel)
  (span_join9 (testY12 70 41) 179 180 808
    (spanYofT12 70 41 179 359 70101 210189 (by decide +kernel)
  (combineRun12 70 41 359 70101 210189 44 (by decide)
   (combineRun12 70 41 359 70101 105094 43 (by decide)
   (combineRun12 70 41 359 70101 52547 42 (by decide)
   (combineRun12 70 41 359 70101 26273 41 (by decide)
   (combineRun12 70 41 359 70101 13136 40 (by decide)
   (combineRun12 70 41 359 70101 6568 39 (by decide)
   cert12_13item1259
   cert12_13item1260)
   cert12_13item1261)
   cert12_13item1262)
   cert12_13item1263)
   cert12_13item1264)
   cert12_13item1265))
    (span_checked9 (testY12 70 41) 180 628 cert12_13item1266)))
    (span_checked9 (testX12 70) 10 62 cert12_13item1267)))

theorem low12Level71 : Span9 layer12 71 72 :=
  spanLayer12 71 73 (by decide +kernel)
  (span_join9 (testX12 71) 0 9 73
    (span_join9 (testX12 71) 0 8 9
    (span_checked9 (testX12 71) 0 8 cert12_13item1268)
    (spanXofY12 71 8 37 927 3246 (by decide +kernel)
  (span_join9 (testY12 71 37) 927 1143 4173
    (span_join9 (testY12 71 37) 927 936 1143
    (span_join9 (testY12 71 37) 927 930 936
    (span_checked9 (testY12 71 37) 927 3 cert12_13item1269)
    (span_join9 (testY12 71 37) 930 931 936
    (spanYofT12 71 37 930 1861 100472 301254 (by decide +kernel)
  (combineRun12 71 37 1861 100472 301254 44 (by decide)
   (combineRun12 71 37 1861 100472 150627 43 (by decide)
   (combineRun12 71 37 1861 100472 75313 42 (by decide)
   (combineRun12 71 37 1861 100472 37656 41 (by decide)
   (combineRun12 71 37 1861 100472 18828 40 (by decide)
   (combineRun12 71 37 1861 100472 9414 39 (by decide)
   cert12_13item1270
   cert12_13item1271)
   cert12_13item1272)
   cert12_13item1273)
   cert12_13item1274)
   cert12_13item1275)
   cert12_13item1276))
    (span_checked9 (testY12 71 37) 931 5 cert12_13item1277)))
    (span_join9 (testY12 71 37) 936 966 1143
    (span_checked9 (testY12 71 37) 936 30 cert12_13item1278)
    (span_join9 (testY12 71 37) 966 1043 1143
    (span_checked9 (testY12 71 37) 966 77 cert12_13item1279)
    (span_checked9 (testY12 71 37) 1043 100 cert12_13item1280))))
    (span_join9 (testY12 71 37) 1143 1499 4173
    (span_join9 (testY12 71 37) 1143 1238 1499
    (span_checked9 (testY12 71 37) 1143 95 cert12_13item1281)
    (span_join9 (testY12 71 37) 1238 1359 1499
    (span_checked9 (testY12 71 37) 1238 121 cert12_13item1282)
    (span_checked9 (testY12 71 37) 1359 140 cert12_13item1283)))
    (span_join9 (testY12 71 37) 1499 1671 4173
    (span_checked9 (testY12 71 37) 1499 172 cert12_13item1284)
    (span_join9 (testY12 71 37) 1671 3711 4173
    (span_checked9 (testY12 71 37) 1671 2040 cert12_13item1285)
    (span_checked9 (testY12 71 37) 3711 462 cert12_13item1286)))))))
    (span_join9 (testX12 71) 9 10 73
    (spanXofY12 71 9 41 200 704 (by decide +kernel)
  (span_join9 (testY12 71 41) 200 323 904
    (span_checked9 (testY12 71 41) 200 123 cert12_13item1287)
    (span_checked9 (testY12 71 41) 323 581 cert12_13item1288)))
    (span_checked9 (testX12 71) 10 63 cert12_13item1289)))

theorem low12Level72 : Span9 layer12 72 73 :=
  spanLayer12 72 74 (by decide +kernel)
  (span_join9 (testX12 72) 0 9 74
    (span_checked9 (testX12 72) 0 9 cert12_13item1290)
    (span_join9 (testX12 72) 9 10 74
    (spanXofY12 72 9 41 227 795 (by decide +kernel)
  (span_join9 (testY12 72 41) 227 321 1022
    (span_checked9 (testY12 72 41) 227 94 cert12_13item1291)
    (span_checked9 (testY12 72 41) 321 701 cert12_13item1292)))
    (span_checked9 (testX12 72) 10 64 cert12_13item1293)))

theorem low12Level73 : Span9 layer12 73 74 :=
  spanLayer12 73 75 (by decide +kernel)
  (span_join9 (testX12 73) 0 9 75
    (span_checked9 (testX12 73) 0 9 cert12_13item1294)
    (span_join9 (testX12 73) 9 10 75
    (spanXofY12 73 9 41 260 912 (by decide +kernel)
  (span_join9 (testY12 73 41) 260 261 1172
    (spanYofT12 73 41 260 521 93476 280281 (by decide +kernel)
  (combineRun12 73 41 521 93476 280281 44 (by decide)
   (combineRun12 73 41 521 93476 140140 43 (by decide)
   (combineRun12 73 41 521 93476 70070 42 (by decide)
   (combineRun12 73 41 521 93476 35035 41 (by decide)
   (combineRun12 73 41 521 93476 17517 40 (by decide)
   (combineRun12 73 41 521 93476 8758 39 (by decide)
   cert12_13item1295
   cert12_13item1296)
   cert12_13item1297)
   cert12_13item1298)
   cert12_13item1299)
   cert12_13item1300)
   cert12_13item1301))
    (span_join9 (testY12 73 41) 261 359 1172
    (span_checked9 (testY12 73 41) 261 98 cert12_13item1302)
    (span_checked9 (testY12 73 41) 359 813 cert12_13item1303))))
    (span_checked9 (testX12 73) 10 65 cert12_13item1304)))

theorem low12Level74 : Span9 layer12 74 75 :=
  spanLayer12 74 76 (by decide +kernel)
  (span_join9 (testX12 74) 0 9 76
    (span_checked9 (testX12 74) 0 9 cert12_13item1305)
    (span_join9 (testX12 74) 9 10 76
    (spanXofY12 74 9 41 303 1063 (by decide +kernel)
  (span_join9 (testY12 74 41) 303 304 1366
    (spanYofT12 74 41 303 607 275988 827541 (by decide +kernel)
  (combineRun12 74 41 607 275988 827541 44 (by decide)
   (combineRun12 74 41 607 275988 413770 43 (by decide)
   (combineRun12 74 41 607 275988 206885 42 (by decide)
   (combineRun12 74 41 607 275988 103442 41 (by decide)
   (combineRun12 74 41 607 275988 51721 40 (by decide)
   (combineRun12 74 41 607 275988 25860 39 (by decide)
   (combineRun12 74 41 607 275988 12930 38 (by decide)
   (combineRun12 74 41 607 275988 6465 37 (by decide)
   cert12_13item1306
   cert12_13item1307)
   (combineRun12 74 41 607 282453 6465 37 (by decide)
   cert12_13item1308
   cert12_13item1309))
   (combineRun12 74 41 607 288918 12930 38 (by decide)
   (combineRun12 74 41 607 288918 6465 37 (by decide)
   cert12_13item1310
   cert12_13item1311)
   cert12_13item1312))
   (combineRun12 74 41 607 301848 25861 39 (by decide)
   cert12_13item1313
   cert12_13item1314))
   cert12_13item1315)
   cert12_13item1316)
   cert12_13item1317)
   cert12_13item1318))
    (span_join9 (testY12 74 41) 304 426 1366
    (span_checked9 (testY12 74 41) 304 122 cert12_13item1319)
    (span_checked9 (testY12 74 41) 426 940 cert12_13item1320))))
    (span_checked9 (testX12 74) 10 66 cert12_13item1321)))

theorem low12Level75 : Span9 layer12 75 76 :=
  spanLayer12 75 77 (by decide +kernel)
  (span_join9 (testX12 75) 0 9 77
    (span_checked9 (testX12 75) 0 9 cert12_13item1322)
    (span_join9 (testX12 75) 9 10 77
    (spanXofY12 75 9 41 362 1266 (by decide +kernel)
  (span_join9 (testY12 75 41) 362 419 1628
    (span_checked9 (testY12 75 41) 362 57 cert12_13item1323)
    (span_join9 (testY12 75 41) 419 554 1628
    (span_checked9 (testY12 75 41) 419 135 cert12_13item1324)
    (span_checked9 (testY12 75 41) 554 1074 cert12_13item1325))))
    (span_checked9 (testX12 75) 10 67 cert12_13item1326)))

theorem low12Level76 : Span9 layer12 76 77 :=
  spanLayer12 76 78 (by decide +kernel)
  (span_join9 (testX12 76) 0 9 78
    (span_checked9 (testX12 76) 0 9 cert12_13item1327)
    (span_join9 (testX12 76) 9 10 78
    (spanXofY12 76 9 41 445 1559 (by decide +kernel)
  (span_join9 (testY12 76 41) 445 534 2004
    (span_checked9 (testY12 76 41) 445 89 cert12_13item1328)
    (span_join9 (testY12 76 41) 534 680 2004
    (span_checked9 (testY12 76 41) 534 146 cert12_13item1329)
    (span_checked9 (testY12 76 41) 680 1324 cert12_13item1330))))
    (span_checked9 (testX12 76) 10 68 cert12_13item1331)))

theorem low12Level77 : Span9 layer12 77 78 :=
  spanLayer12 77 79 (by decide +kernel)
  (span_join9 (testX12 77) 0 9 79
    (span_checked9 (testX12 77) 0 9 cert12_13item1332)
    (span_join9 (testX12 77) 9 10 79
    (spanXofY12 77 9 41 574 2010 (by decide +kernel)
  (span_join9 (testY12 77 41) 574 680 2584
    (span_join9 (testY12 77 41) 574 590 680
    (span_checked9 (testY12 77 41) 574 16 cert12_13item1333)
    (span_checked9 (testY12 77 41) 590 90 cert12_13item1334))
    (span_join9 (testY12 77 41) 680 804 2584
    (span_checked9 (testY12 77 41) 680 124 cert12_13item1335)
    (span_join9 (testY12 77 41) 804 953 2584
    (span_checked9 (testY12 77 41) 804 149 cert12_13item1336)
    (span_checked9 (testY12 77 41) 953 1631 cert12_13item1337)))))
    (span_checked9 (testX12 77) 10 69 cert12_13item1338)))

theorem low12Level78 : Span9 layer12 78 79 :=
  spanLayer12 78 80 (by decide +kernel)
  (span_join9 (testX12 78) 0 9 80
    (span_checked9 (testX12 78) 0 9 cert12_13item1339)
    (span_join9 (testX12 78) 9 10 80
    (spanXofY12 78 9 41 799 2799 (by decide +kernel)
  (span_join9 (testY12 78 41) 799 876 3598
    (span_join9 (testY12 78 41) 799 801 876
    (span_join9 (testY12 78 41) 799 800 801
    (span_checked9 (testY12 78 41) 799 1 cert12_13item1340)
    (spanYofT12 78 41 800 1601 256030 767714 (by decide +kernel)
  (combineRun12 78 41 1601 256030 767714 44 (by decide)
   (combineRun12 78 41 1601 256030 383857 43 (by decide)
   (combineRun12 78 41 1601 256030 191928 42 (by decide)
   (combineRun12 78 41 1601 256030 95964 41 (by decide)
   (combineRun12 78 41 1601 256030 47982 40 (by decide)
   (combineRun12 78 41 1601 256030 23991 39 (by decide)
   (combineRun12 78 41 1601 256030 11995 38 (by decide)
   (combineRun12 78 41 1601 256030 5997 37 (by decide)
   cert12_13item1341
   cert12_13item1342)
   (combineRun12 78 41 1601 262027 5998 37 (by decide)
   cert12_13item1343
   cert12_13item1344))
   cert12_13item1345)
   cert12_13item1346)
   cert12_13item1347)
   cert12_13item1348)
   cert12_13item1349)
   cert12_13item1350)))
    (span_join9 (testY12 78 41) 801 809 876
    (span_checked9 (testY12 78 41) 801 8 cert12_13item1351)
    (span_checked9 (testY12 78 41) 809 67 cert12_13item1352)))
    (span_join9 (testY12 78 41) 876 1103 3598
    (span_join9 (testY12 78 41) 876 989 1103
    (span_checked9 (testY12 78 41) 876 113 cert12_13item1353)
    (span_checked9 (testY12 78 41) 989 114 cert12_13item1354))
    (span_join9 (testY12 78 41) 1103 1251 3598
    (span_checked9 (testY12 78 41) 1103 148 cert12_13item1355)
    (span_join9 (testY12 78 41) 1251 1409 3598
    (span_checked9 (testY12 78 41) 1251 158 cert12_13item1356)
    (span_checked9 (testY12 78 41) 1409 2189 cert12_13item1357))))))
    (span_checked9 (testX12 78) 10 70 cert12_13item1358)))

theorem low12Level79 : Span9 layer12 79 80 :=
  spanLayer12 79 81 (by decide +kernel)
  (span_join9 (testX12 79) 0 9 81
    (span_checked9 (testX12 79) 0 9 cert12_13item1359)
    (span_join9 (testX12 79) 9 10 81
    (spanXofY12 79 9 41 1296 4535 (by decide +kernel)
  (span_join9 (testY12 79 41) 1296 1686 5831
    (span_join9 (testY12 79 41) 1296 1398 1686
    (span_join9 (testY12 79 41) 1296 1297 1398
    (spanYofT12 79 41 1296 2593 840111 2519121 (by decide +kernel)
  (combineRun12 79 41 2593 840111 2519121 44 (by decide)
   (combineRun12 79 41 2593 840111 1259560 43 (by decide)
   (combineRun12 79 41 2593 840111 629780 42 (by decide)
   (combineRun12 79 41 2593 840111 314890 41 (by decide)
   (combineRun12 79 41 2593 840111 157445 40 (by decide)
   (combineRun12 79 41 2593 840111 78722 39 (by decide)
   (combineRun12 79 41 2593 840111 39361 38 (by decide)
   (combineRun12 79 41 2593 840111 19680 37 (by decide)
   (combineRun12 79 41 2593 840111 9840 36 (by decide)
   (combineRun12 79 41 2593 840111 4920 35 (by decide)
   cert12_13item1360
   cert12_13item1361)
   (combineRun12 79 41 2593 845031 4920 35 (by decide)
   cert12_13item1362
   cert12_13item1363))
   (combineRun12 79 41 2593 849951 9840 36 (by decide)
   (combineRun12 79 41 2593 849951 4920 35 (by decide)
   cert12_13item1364
   cert12_13item1365)
   (combineRun12 79 41 2593 854871 4920 35 (by decide)
   cert12_13item1366
   cert12_13item1367)))
   (combineRun12 79 41 2593 859791 19681 37 (by decide)
   (combineRun12 79 41 2593 859791 9840 36 (by decide)
   (combineRun12 79 41 2593 859791 4920 35 (by decide)
   cert12_13item1368
   cert12_13item1369)
   (combineRun12 79 41 2593 864711 4920 35 (by decide)
   cert12_13item1370
   cert12_13item1371))
   (combineRun12 79 41 2593 869631 9841 36 (by decide)
   cert12_13item1372
   cert12_13item1373)))
   (combineRun12 79 41 2593 879472 39361 38 (by decide)
   (combineRun12 79 41 2593 879472 19680 37 (by decide)
   (combineRun12 79 41 2593 879472 9840 36 (by decide)
   cert12_13item1374
   cert12_13item1375)
   cert12_13item1376)
   cert12_13item1377))
   (combineRun12 79 41 2593 918833 78723 39 (by decide)
   cert12_13item1378
   cert12_13item1379))
   cert12_13item1380)
   cert12_13item1381)
   cert12_13item1382)
   cert12_13item1383))
    (span_join9 (testY12 79 41) 1297 1341 1398
    (span_checked9 (testY12 79 41) 1297 44 cert12_13item1384)
    (span_checked9 (testY12 79 41) 1341 57 cert12_13item1385)))
    (span_join9 (testY12 79 41) 1398 1484 1686
    (span_checked9 (testY12 79 41) 1398 86 cert12_13item1386)
    (span_join9 (testY12 79 41) 1484 1593 1686
    (span_checked9 (testY12 79 41) 1484 109 cert12_13item1387)
    (span_checked9 (testY12 79 41) 1593 93 cert12_13item1388))))
    (span_join9 (testY12 79 41) 1686 2069 5831
    (span_join9 (testY12 79 41) 1686 1811 2069
    (span_checked9 (testY12 79 41) 1686 125 cert12_13item1389)
    (span_join9 (testY12 79 41) 1811 1940 2069
    (span_checked9 (testY12 79 41) 1811 129 cert12_13item1390)
    (span_checked9 (testY12 79 41) 1940 129 cert12_13item1391)))
    (span_join9 (testY12 79 41) 2069 2256 5831
    (span_checked9 (testY12 79 41) 2069 187 cert12_13item1392)
    (span_join9 (testY12 79 41) 2256 5227 5831
    (span_checked9 (testY12 79 41) 2256 2971 cert12_13item1393)
    (span_checked9 (testY12 79 41) 5227 604 cert12_13item1394))))))
    (span_checked9 (testX12 79) 10 71 cert12_13item1395)))

theorem low12Level80 : Span9 layer12 80 81 :=
  spanLayer12 80 82 (by decide +kernel)
  (span_join9 (testX12 80) 0 9 82
    (span_checked9 (testX12 80) 0 9 cert12_13item1396)
    (span_join9 (testX12 80) 9 10 82
    (spanXofY12 80 9 41 3280 11481 (by decide +kernel)
  (span_join9 (testY12 80 41) 3280 3938 14761
    (span_join9 (testY12 80 41) 3280 3329 3938
    (span_join9 (testY12 80 41) 3280 3285 3329
    (span_join9 (testY12 80 41) 3280 3282 3285
    (span_join9 (testY12 80 41) 3280 3281 3282
    (span_checked9 (testY12 80 41) 3280 1 cert12_13item1397)
    (spanYofT12 80 41 3281 6563 4037835 12107761 (by decide +kernel)
  (combineRun12 80 41 6563 4037835 12107761 44 (by decide)
   (combineRun12 80 41 6563 4037835 6053880 43 (by decide)
   (combineRun12 80 41 6563 4037835 3026940 42 (by decide)
   (combineRun12 80 41 6563 4037835 1513470 41 (by decide)
   (combineRun12 80 41 6563 4037835 756735 40 (by decide)
   (combineRun12 80 41 6563 4037835 378367 39 (by decide)
   (combineRun12 80 41 6563 4037835 189183 38 (by decide)
   (combineRun12 80 41 6563 4037835 94591 37 (by decide)
   (combineRun12 80 41 6563 4037835 47295 36 (by decide)
   (combineRun12 80 41 6563 4037835 23647 35 (by decide)
   (combineRun12 80 41 6563 4037835 11823 34 (by decide)
   (combineRun12 80 41 6563 4037835 5911 33 (by decide)
   cert12_13item1398
   cert12_13item1399)
   (combineRun12 80 41 6563 4043746 5912 33 (by decide)
   cert12_13item1400
   cert12_13item1401))
   (combineRun12 80 41 6563 4049658 11824 34 (by decide)
   (combineRun12 80 41 6563 4049658 5912 33 (by decide)
   cert12_13item1402
   cert12_13item1403)
   (combineRun12 80 41 6563 4055570 5912 33 (by decide)
   cert12_13item1404
   cert12_13item1405)))
   (combineRun12 80 41 6563 4061482 23648 35 (by decide)
   (combineRun12 80 41 6563 4061482 11824 34 (by decide)
   (combineRun12 80 41 6563 4061482 5912 33 (by decide)
   cert12_13item1406
   cert12_13item1407)
   (combineRun12 80 41 6563 4067394 5912 33 (by decide)
   cert12_13item1408
   cert12_13item1409))
   (combineRun12 80 41 6563 4073306 11824 34 (by decide)
   (combineRun12 80 41 6563 4073306 5912 33 (by decide)
   cert12_13item1410
   cert12_13item1411)
   (combineRun12 80 41 6563 4079218 5912 33 (by decide)
   cert12_13item1412
   cert12_13item1413))))
   (combineRun12 80 41 6563 4085130 47296 36 (by decide)
   (combineRun12 80 41 6563 4085130 23648 35 (by decide)
   (combineRun12 80 41 6563 4085130 11824 34 (by decide)
   (combineRun12 80 41 6563 4085130 5912 33 (by decide)
   cert12_13item1414
   cert12_13item1415)
   (combineRun12 80 41 6563 4091042 5912 33 (by decide)
   cert12_13item1416
   cert12_13item1417))
   (combineRun12 80 41 6563 4096954 11824 34 (by decide)
   (combineRun12 80 41 6563 4096954 5912 33 (by decide)
   cert12_13item1418
   cert12_13item1419)
   (combineRun12 80 41 6563 4102866 5912 33 (by decide)
   cert12_13item1420
   cert12_13item1421)))
   (combineRun12 80 41 6563 4108778 23648 35 (by decide)
   (combineRun12 80 41 6563 4108778 11824 34 (by decide)
   (combineRun12 80 41 6563 4108778 5912 33 (by decide)
   cert12_13item1422
   cert12_13item1423)
   (combineRun12 80 41 6563 4114690 5912 33 (by decide)
   cert12_13item1424
   cert12_13item1425))
   (combineRun12 80 41 6563 4120602 11824 34 (by decide)
   (combineRun12 80 41 6563 4120602 5912 33 (by decide)
   cert12_13item1426
   cert12_13item1427)
   (combineRun12 80 41 6563 4126514 5912 33 (by decide)
   cert12_13item1428
   cert12_13item1429)))))
   (combineRun12 80 41 6563 4132426 94592 37 (by decide)
   (combineRun12 80 41 6563 4132426 47296 36 (by decide)
   (combineRun12 80 41 6563 4132426 23648 35 (by decide)
   (combineRun12 80 41 6563 4132426 11824 34 (by decide)
   (combineRun12 80 41 6563 4132426 5912 33 (by decide)
   cert12_13item1430
   cert12_13item1431)
   (combineRun12 80 41 6563 4138338 5912 33 (by decide)
   cert12_13item1432
   cert12_13item1433))
   (combineRun12 80 41 6563 4144250 11824 34 (by decide)
   (combineRun12 80 41 6563 4144250 5912 33 (by decide)
   cert12_13item1434
   cert12_13item1435)
   (combineRun12 80 41 6563 4150162 5912 33 (by decide)
   cert12_13item1436
   cert12_13item1437)))
   (combineRun12 80 41 6563 4156074 23648 35 (by decide)
   (combineRun12 80 41 6563 4156074 11824 34 (by decide)
   (combineRun12 80 41 6563 4156074 5912 33 (by decide)
   cert12_13item1438
   cert12_13item1439)
   (combineRun12 80 41 6563 4161986 5912 33 (by decide)
   cert12_13item1440
   cert12_13item1441))
   (combineRun12 80 41 6563 4167898 11824 34 (by decide)
   (combineRun12 80 41 6563 4167898 5912 33 (by decide)
   cert12_13item1442
   cert12_13item1443)
   (combineRun12 80 41 6563 4173810 5912 33 (by decide)
   cert12_13item1444
   cert12_13item1445))))
   (combineRun12 80 41 6563 4179722 47296 36 (by decide)
   (combineRun12 80 41 6563 4179722 23648 35 (by decide)
   (combineRun12 80 41 6563 4179722 11824 34 (by decide)
   (combineRun12 80 41 6563 4179722 5912 33 (by decide)
   cert12_13item1446
   cert12_13item1447)
   (combineRun12 80 41 6563 4185634 5912 33 (by decide)
   cert12_13item1448
   cert12_13item1449))
   (combineRun12 80 41 6563 4191546 11824 34 (by decide)
   (combineRun12 80 41 6563 4191546 5912 33 (by decide)
   cert12_13item1450
   cert12_13item1451)
   (combineRun12 80 41 6563 4197458 5912 33 (by decide)
   cert12_13item1452
   cert12_13item1453)))
   (combineRun12 80 41 6563 4203370 23648 35 (by decide)
   (combineRun12 80 41 6563 4203370 11824 34 (by decide)
   (combineRun12 80 41 6563 4203370 5912 33 (by decide)
   cert12_13item1454
   cert12_13item1455)
   (combineRun12 80 41 6563 4209282 5912 33 (by decide)
   cert12_13item1456
   cert12_13item1457))
   (combineRun12 80 41 6563 4215194 11824 34 (by decide)
   (combineRun12 80 41 6563 4215194 5912 33 (by decide)
   cert12_13item1458
   cert12_13item1459)
   (combineRun12 80 41 6563 4221106 5912 33 (by decide)
   cert12_13item1460
   cert12_13item1461))))))
   (combineRun12 80 41 6563 4227018 189184 38 (by decide)
   (combineRun12 80 41 6563 4227018 94592 37 (by decide)
   (combineRun12 80 41 6563 4227018 47296 36 (by decide)
   (combineRun12 80 41 6563 4227018 23648 35 (by decide)
   (combineRun12 80 41 6563 4227018 11824 34 (by decide)
   (combineRun12 80 41 6563 4227018 5912 33 (by decide)
   cert12_13item1462
   cert12_13item1463)
   (combineRun12 80 41 6563 4232930 5912 33 (by decide)
   cert12_13item1464
   cert12_13item1465))
   (combineRun12 80 41 6563 4238842 11824 34 (by decide)
   (combineRun12 80 41 6563 4238842 5912 33 (by decide)
   cert12_13item1466
   cert12_13item1467)
   (combineRun12 80 41 6563 4244754 5912 33 (by decide)
   cert12_13item1468
   cert12_13item1469)))
   (combineRun12 80 41 6563 4250666 23648 35 (by decide)
   (combineRun12 80 41 6563 4250666 11824 34 (by decide)
   (combineRun12 80 41 6563 4250666 5912 33 (by decide)
   cert12_13item1470
   cert12_13item1471)
   (combineRun12 80 41 6563 4256578 5912 33 (by decide)
   cert12_13item1472
   cert12_13item1473))
   (combineRun12 80 41 6563 4262490 11824 34 (by decide)
   (combineRun12 80 41 6563 4262490 5912 33 (by decide)
   cert12_13item1474
   cert12_13item1475)
   (combineRun12 80 41 6563 4268402 5912 33 (by decide)
   cert12_13item1476
   cert12_13item1477))))
   (combineRun12 80 41 6563 4274314 47296 36 (by decide)
   (combineRun12 80 41 6563 4274314 23648 35 (by decide)
   (combineRun12 80 41 6563 4274314 11824 34 (by decide)
   (combineRun12 80 41 6563 4274314 5912 33 (by decide)
   cert12_13item1478
   cert12_13item1479)
   (combineRun12 80 41 6563 4280226 5912 33 (by decide)
   cert12_13item1480
   cert12_13item1481))
   (combineRun12 80 41 6563 4286138 11824 34 (by decide)
   (combineRun12 80 41 6563 4286138 5912 33 (by decide)
   cert12_13item1482
   cert12_13item1483)
   (combineRun12 80 41 6563 4292050 5912 33 (by decide)
   cert12_13item1484
   cert12_13item1485)))
   (combineRun12 80 41 6563 4297962 23648 35 (by decide)
   (combineRun12 80 41 6563 4297962 11824 34 (by decide)
   (combineRun12 80 41 6563 4297962 5912 33 (by decide)
   cert12_13item1486
   cert12_13item1487)
   cert12_13item1488)
   (combineRun12 80 41 6563 4309786 11824 34 (by decide)
   cert12_13item1489
   cert12_13item1490))))
   (combineRun12 80 41 6563 4321610 94592 37 (by decide)
   (combineRun12 80 41 6563 4321610 47296 36 (by decide)
   (combineRun12 80 41 6563 4321610 23648 35 (by decide)
   (combineRun12 80 41 6563 4321610 11824 34 (by decide)
   cert12_13item1491
   cert12_13item1492)
   (combineRun12 80 41 6563 4333434 11824 34 (by decide)
   cert12_13item1493
   cert12_13item1494))
   (combineRun12 80 41 6563 4345258 23648 35 (by decide)
   (combineRun12 80 41 6563 4345258 11824 34 (by decide)
   cert12_13item1495
   cert12_13item1496)
   (combineRun12 80 41 6563 4357082 11824 34 (by decide)
   cert12_13item1497
   cert12_13item1498)))
   (combineRun12 80 41 6563 4368906 47296 36 (by decide)
   (combineRun12 80 41 6563 4368906 23648 35 (by decide)
   (combineRun12 80 41 6563 4368906 11824 34 (by decide)
   cert12_13item1499
   cert12_13item1500)
   (combineRun12 80 41 6563 4380730 11824 34 (by decide)
   cert12_13item1501
   cert12_13item1502))
   (combineRun12 80 41 6563 4392554 23648 35 (by decide)
   (combineRun12 80 41 6563 4392554 11824 34 (by decide)
   cert12_13item1503
   cert12_13item1504)
   (combineRun12 80 41 6563 4404378 11824 34 (by decide)
   cert12_13item1505
   cert12_13item1506))))))
   (combineRun12 80 41 6563 4416202 378368 39 (by decide)
   (combineRun12 80 41 6563 4416202 189184 38 (by decide)
   (combineRun12 80 41 6563 4416202 94592 37 (by decide)
   (combineRun12 80 41 6563 4416202 47296 36 (by decide)
   (combineRun12 80 41 6563 4416202 23648 35 (by decide)
   (combineRun12 80 41 6563 4416202 11824 34 (by decide)
   cert12_13item1507
   cert12_13item1508)
   cert12_13item1509)
   (combineRun12 80 41 6563 4439850 23648 35 (by decide)
   cert12_13item1510
   cert12_13item1511))
   (combineRun12 80 41 6563 4463498 47296 36 (by decide)
   (combineRun12 80 41 6563 4463498 23648 35 (by decide)
   cert12_13item1512
   cert12_13item1513)
   (combineRun12 80 41 6563 4487146 23648 35 (by decide)
   cert12_13item1514
   cert12_13item1515)))
   (combineRun12 80 41 6563 4510794 94592 37 (by decide)
   (combineRun12 80 41 6563 4510794 47296 36 (by decide)
   (combineRun12 80 41 6563 4510794 23648 35 (by decide)
   cert12_13item1516
   cert12_13item1517)
   (combineRun12 80 41 6563 4534442 23648 35 (by decide)
   cert12_13item1518
   cert12_13item1519))
   (combineRun12 80 41 6563 4558090 47296 36 (by decide)
   (combineRun12 80 41 6563 4558090 23648 35 (by decide)
   cert12_13item1520
   cert12_13item1521)
   cert12_13item1522)))
   (combineRun12 80 41 6563 4605386 189184 38 (by decide)
   (combineRun12 80 41 6563 4605386 94592 37 (by decide)
   (combineRun12 80 41 6563 4605386 47296 36 (by decide)
   cert12_13item1523
   cert12_13item1524)
   (combineRun12 80 41 6563 4652682 47296 36 (by decide)
   cert12_13item1525
   cert12_13item1526))
   (combineRun12 80 41 6563 4699978 94592 37 (by decide)
   (combineRun12 80 41 6563 4699978 47296 36 (by decide)
   cert12_13item1527
   cert12_13item1528)
   cert12_13item1529))))
   (combineRun12 80 41 6563 4794570 756735 40 (by decide)
   (combineRun12 80 41 6563 4794570 378367 39 (by decide)
   (combineRun12 80 41 6563 4794570 189183 38 (by decide)
   (combineRun12 80 41 6563 4794570 94591 37 (by decide)
   cert12_13item1530
   cert12_13item1531)
   (combineRun12 80 41 6563 4889161 94592 37 (by decide)
   cert12_13item1532
   cert12_13item1533))
   (combineRun12 80 41 6563 4983753 189184 38 (by decide)
   cert12_13item1534
   cert12_13item1535))
   (combineRun12 80 41 6563 5172937 378368 39 (by decide)
   (combineRun12 80 41 6563 5172937 189184 38 (by decide)
   cert12_13item1536
   cert12_13item1537)
   cert12_13item1538)))
   (combineRun12 80 41 6563 5551305 1513470 41 (by decide)
   (combineRun12 80 41 6563 5551305 756735 40 (by decide)
   (combineRun12 80 41 6563 5551305 378367 39 (by decide)
   cert12_13item1539
   cert12_13item1540)
   cert12_13item1541)
   cert12_13item1542))
   cert12_13item1543)
   cert12_13item1544)))
    (span_join9 (testY12 80 41) 3282 3284 3285
    (span_checked9 (testY12 80 41) 3282 2 cert12_13item1545)
    (spanYofT12 80 41 3284 6569 1010295 3029448 (by decide +kernel)
  (combineRun12 80 41 6569 1010295 3029448 44 (by decide)
   (combineRun12 80 41 6569 1010295 1514724 43 (by decide)
   (combineRun12 80 41 6569 1010295 757362 42 (by decide)
   (combineRun12 80 41 6569 1010295 378681 41 (by decide)
   (combineRun12 80 41 6569 1010295 189340 40 (by decide)
   (combineRun12 80 41 6569 1010295 94670 39 (by decide)
   (combineRun12 80 41 6569 1010295 47335 38 (by decide)
   (combineRun12 80 41 6569 1010295 23667 37 (by decide)
   (combineRun12 80 41 6569 1010295 11833 36 (by decide)
   (combineRun12 80 41 6569 1010295 5916 35 (by decide)
   cert12_13item1546
   cert12_13item1547)
   (combineRun12 80 41 6569 1016211 5917 35 (by decide)
   cert12_13item1548
   cert12_13item1549))
   (combineRun12 80 41 6569 1022128 11834 36 (by decide)
   (combineRun12 80 41 6569 1022128 5917 35 (by decide)
   cert12_13item1550
   cert12_13item1551)
   (combineRun12 80 41 6569 1028045 5917 35 (by decide)
   cert12_13item1552
   cert12_13item1553)))
   (combineRun12 80 41 6569 1033962 23668 37 (by decide)
   (combineRun12 80 41 6569 1033962 11834 36 (by decide)
   (combineRun12 80 41 6569 1033962 5917 35 (by decide)
   cert12_13item1554
   cert12_13item1555)
   (combineRun12 80 41 6569 1039879 5917 35 (by decide)
   cert12_13item1556
   cert12_13item1557))
   (combineRun12 80 41 6569 1045796 11834 36 (by decide)
   cert12_13item1558
   cert12_13item1559)))
   (combineRun12 80 41 6569 1057630 47335 38 (by decide)
   (combineRun12 80 41 6569 1057630 23667 37 (by decide)
   (combineRun12 80 41 6569 1057630 11833 36 (by decide)
   cert12_13item1560
   cert12_13item1561)
   cert12_13item1562)
   cert12_13item1563))
   cert12_13item1564)
   cert12_13item1565)
   cert12_13item1566)
   cert12_13item1567)
   cert12_13item1568))))
    (span_join9 (testY12 80 41) 3285 3288 3329
    (span_join9 (testY12 80 41) 3285 3286 3288
    (spanYofT12 80 41 3285 6571 808478 2424282 (by decide +kernel)
  (combineRun12 80 41 6571 808478 2424282 44 (by decide)
   (combineRun12 80 41 6571 808478 1212141 43 (by decide)
   (combineRun12 80 41 6571 808478 606070 42 (by decide)
   (combineRun12 80 41 6571 808478 303035 41 (by decide)
   (combineRun12 80 41 6571 808478 151517 40 (by decide)
   (combineRun12 80 41 6571 808478 75758 39 (by decide)
   (combineRun12 80 41 6571 808478 37879 38 (by decide)
   (combineRun12 80 41 6571 808478 18939 37 (by decide)
   (combineRun12 80 41 6571 808478 9469 36 (by decide)
   (combineRun12 80 41 6571 808478 4734 35 (by decide)
   cert12_13item1569
   cert12_13item1570)
   (combineRun12 80 41 6571 813212 4735 35 (by decide)
   cert12_13item1571
   cert12_13item1572))
   (combineRun12 80 41 6571 817947 9470 36 (by decide)
   (combineRun12 80 41 6571 817947 4735 35 (by decide)
   cert12_13item1573
   cert12_13item1574)
   (combineRun12 80 41 6571 822682 4735 35 (by decide)
   cert12_13item1575
   cert12_13item1576)))
   (combineRun12 80 41 6571 827417 18940 37 (by decide)
   (combineRun12 80 41 6571 827417 9470 36 (by decide)
   (combineRun12 80 41 6571 827417 4735 35 (by decide)
   cert12_13item1577
   cert12_13item1578)
   (combineRun12 80 41 6571 832152 4735 35 (by decide)
   cert12_13item1579
   cert12_13item1580))
   (combineRun12 80 41 6571 836887 9470 36 (by decide)
   (combineRun12 80 41 6571 836887 4735 35 (by decide)
   cert12_13item1581
   cert12_13item1582)
   (combineRun12 80 41 6571 841622 4735 35 (by decide)
   cert12_13item1583
   cert12_13item1584))))
   (combineRun12 80 41 6571 846357 37879 38 (by decide)
   (combineRun12 80 41 6571 846357 18939 37 (by decide)
   (combineRun12 80 41 6571 846357 9469 36 (by decide)
   (combineRun12 80 41 6571 846357 4734 35 (by decide)
   cert12_13item1585
   cert12_13item1586)
   cert12_13item1587)
   (combineRun12 80 41 6571 855826 9470 36 (by decide)
   cert12_13item1588
   cert12_13item1589))
   (combineRun12 80 41 6571 865296 18940 37 (by decide)
   cert12_13item1590
   cert12_13item1591)))
   (combineRun12 80 41 6571 884236 75759 39 (by decide)
   (combineRun12 80 41 6571 884236 37879 38 (by decide)
   (combineRun12 80 41 6571 884236 18939 37 (by decide)
   cert12_13item1592
   cert12_13item1593)
   cert12_13item1594)
   cert12_13item1595))
   cert12_13item1596)
   cert12_13item1597)
   cert12_13item1598)
   cert12_13item1599))
    (span_checked9 (testY12 80 41) 3286 2 cert12_13item1600))
    (span_join9 (testY12 80 41) 3288 3289 3329
    (spanYofT12 80 41 3288 6577 505756 1516547 (by decide +kernel)
  (combineRun12 80 41 6577 505756 1516547 44 (by decide)
   (combineRun12 80 41 6577 505756 758273 43 (by decide)
   (combineRun12 80 41 6577 505756 379136 42 (by decide)
   (combineRun12 80 41 6577 505756 189568 41 (by decide)
   (combineRun12 80 41 6577 505756 94784 40 (by decide)
   (combineRun12 80 41 6577 505756 47392 39 (by decide)
   (combineRun12 80 41 6577 505756 23696 38 (by decide)
   (combineRun12 80 41 6577 505756 11848 37 (by decide)
   (combineRun12 80 41 6577 505756 5924 36 (by decide)
   cert12_13item1601
   cert12_13item1602)
   (combineRun12 80 41 6577 511680 5924 36 (by decide)
   cert12_13item1603
   cert12_13item1604))
   (combineRun12 80 41 6577 517604 11848 37 (by decide)
   (combineRun12 80 41 6577 517604 5924 36 (by decide)
   cert12_13item1605
   cert12_13item1606)
   (combineRun12 80 41 6577 523528 5924 36 (by decide)
   cert12_13item1607
   cert12_13item1608)))
   (combineRun12 80 41 6577 529452 23696 38 (by decide)
   (combineRun12 80 41 6577 529452 11848 37 (by decide)
   (combineRun12 80 41 6577 529452 5924 36 (by decide)
   cert12_13item1609
   cert12_13item1610)
   (combineRun12 80 41 6577 535376 5924 36 (by decide)
   cert12_13item1611
   cert12_13item1612))
   (combineRun12 80 41 6577 541300 11848 37 (by decide)
   (combineRun12 80 41 6577 541300 5924 36 (by decide)
   cert12_13item1613
   cert12_13item1614)
   (combineRun12 80 41 6577 547224 5924 36 (by decide)
   cert12_13item1615
   cert12_13item1616))))
   (combineRun12 80 41 6577 553148 47392 39 (by decide)
   (combineRun12 80 41 6577 553148 23696 38 (by decide)
   (combineRun12 80 41 6577 553148 11848 37 (by decide)
   (combineRun12 80 41 6577 553148 5924 36 (by decide)
   cert12_13item1617
   cert12_13item1618)
   (combineRun12 80 41 6577 559072 5924 36 (by decide)
   cert12_13item1619
   cert12_13item1620))
   (combineRun12 80 41 6577 564996 11848 37 (by decide)
   (combineRun12 80 41 6577 564996 5924 36 (by decide)
   cert12_13item1621
   cert12_13item1622)
   (combineRun12 80 41 6577 570920 5924 36 (by decide)
   cert12_13item1623
   cert12_13item1624)))
   (combineRun12 80 41 6577 576844 23696 38 (by decide)
   (combineRun12 80 41 6577 576844 11848 37 (by decide)
   (combineRun12 80 41 6577 576844 5924 36 (by decide)
   cert12_13item1625
   cert12_13item1626)
   (combineRun12 80 41 6577 582768 5924 36 (by decide)
   cert12_13item1627
   cert12_13item1628))
   (combineRun12 80 41 6577 588692 11848 37 (by decide)
   cert12_13item1629
   cert12_13item1630))))
   (combineRun12 80 41 6577 600540 94784 40 (by decide)
   (combineRun12 80 41 6577 600540 47392 39 (by decide)
   (combineRun12 80 41 6577 600540 23696 38 (by decide)
   (combineRun12 80 41 6577 600540 11848 37 (by decide)
   cert12_13item1631
   cert12_13item1632)
   (combineRun12 80 41 6577 612388 11848 37 (by decide)
   cert12_13item1633
   cert12_13item1634))
   (combineRun12 80 41 6577 624236 23696 38 (by decide)
   cert12_13item1635
   cert12_13item1636))
   (combineRun12 80 41 6577 647932 47392 39 (by decide)
   (combineRun12 80 41 6577 647932 23696 38 (by decide)
   cert12_13item1637
   cert12_13item1638)
   cert12_13item1639)))
   (combineRun12 80 41 6577 695324 189568 41 (by decide)
   (combineRun12 80 41 6577 695324 94784 40 (by decide)
   (combineRun12 80 41 6577 695324 47392 39 (by decide)
   cert12_13item1640
   cert12_13item1641)
   cert12_13item1642)
   cert12_13item1643))
   (combineRun12 80 41 6577 884892 379137 42 (by decide)
   cert12_13item1644
   cert12_13item1645))
   cert12_13item1646))
    (span_join9 (testY12 80 41) 3289 3318 3329
    (span_checked9 (testY12 80 41) 3289 29 cert12_13item1647)
    (span_checked9 (testY12 80 41) 3318 11 cert12_13item1648)))))
    (span_join9 (testY12 80 41) 3329 3416 3938
    (span_join9 (testY12 80 41) 3329 3344 3416
    (span_join9 (testY12 80 41) 3329 3330 3344
    (spanYofT12 80 41 3329 6659 83601 250684 (by decide +kernel)
  (combineRun12 80 41 6659 83601 250684 44 (by decide)
   (combineRun12 80 41 6659 83601 125342 43 (by decide)
   (combineRun12 80 41 6659 83601 62671 42 (by decide)
   (combineRun12 80 41 6659 83601 31335 41 (by decide)
   (combineRun12 80 41 6659 83601 15667 40 (by decide)
   cert12_13item1649
   cert12_13item1650)
   cert12_13item1651)
   cert12_13item1652)
   cert12_13item1653)
   cert12_13item1654))
    (span_checked9 (testY12 80 41) 3330 14 cert12_13item1655))
    (span_join9 (testY12 80 41) 3344 3359 3416
    (span_checked9 (testY12 80 41) 3344 15 cert12_13item1656)
    (span_join9 (testY12 80 41) 3359 3389 3416
    (span_checked9 (testY12 80 41) 3359 30 cert12_13item1657)
    (span_checked9 (testY12 80 41) 3389 27 cert12_13item1658))))
    (span_join9 (testY12 80 41) 3416 3603 3938
    (span_join9 (testY12 80 41) 3416 3491 3603
    (span_checked9 (testY12 80 41) 3416 75 cert12_13item1659)
    (span_checked9 (testY12 80 41) 3491 112 cert12_13item1660))
    (span_join9 (testY12 80 41) 3603 3728 3938
    (span_checked9 (testY12 80 41) 3603 125 cert12_13item1661)
    (span_join9 (testY12 80 41) 3728 3819 3938
    (span_checked9 (testY12 80 41) 3728 91 cert12_13item1662)
    (span_checked9 (testY12 80 41) 3819 119 cert12_13item1663))))))
    (span_join9 (testY12 80 41) 3938 5133 14761
    (span_join9 (testY12 80 41) 3938 4443 5133
    (span_join9 (testY12 80 41) 3938 4181 4443
    (span_join9 (testY12 80 41) 3938 4061 4181
    (span_checked9 (testY12 80 41) 3938 123 cert12_13item1664)
    (span_checked9 (testY12 80 41) 4061 120 cert12_13item1665))
    (span_join9 (testY12 80 41) 4181 4323 4443
    (span_checked9 (testY12 80 41) 4181 142 cert12_13item1666)
    (span_checked9 (testY12 80 41) 4323 120 cert12_13item1667)))
    (span_join9 (testY12 80 41) 4443 4719 5133
    (span_join9 (testY12 80 41) 4443 4578 4719
    (span_checked9 (testY12 80 41) 4443 135 cert12_13item1668)
    (span_checked9 (testY12 80 41) 4578 141 cert12_13item1669))
    (span_join9 (testY12 80 41) 4719 4869 5133
    (span_checked9 (testY12 80 41) 4719 150 cert12_13item1670)
    (span_join9 (testY12 80 41) 4869 4983 5133
    (span_checked9 (testY12 80 41) 4869 114 cert12_13item1671)
    (span_checked9 (testY12 80 41) 4983 150 cert12_13item1672)))))
    (span_join9 (testY12 80 41) 5133 6258 14761
    (span_join9 (testY12 80 41) 5133 5445 6258
    (span_join9 (testY12 80 41) 5133 5283 5445
    (span_checked9 (testY12 80 41) 5133 150 cert12_13item1673)
    (span_checked9 (testY12 80 41) 5283 162 cert12_13item1674))
    (span_join9 (testY12 80 41) 5445 5619 6258
    (span_checked9 (testY12 80 41) 5445 174 cert12_13item1675)
    (span_join9 (testY12 80 41) 5619 5858 6258
    (span_checked9 (testY12 80 41) 5619 239 cert12_13item1676)
    (span_checked9 (testY12 80 41) 5858 400 cert12_13item1677))))
    (span_join9 (testY12 80 41) 6258 7194 14761
    (span_join9 (testY12 80 41) 6258 6710 7194
    (span_checked9 (testY12 80 41) 6258 452 cert12_13item1678)
    (span_checked9 (testY12 80 41) 6710 484 cert12_13item1679))
    (span_join9 (testY12 80 41) 7194 9294 14761
    (span_checked9 (testY12 80 41) 7194 2100 cert12_13item1680)
    (span_join9 (testY12 80 41) 9294 13044 14761
    (span_checked9 (testY12 80 41) 9294 3750 cert12_13item1681)
    (span_checked9 (testY12 80 41) 13044 1717 cert12_13item1682))))))))
    (span_checked9 (testX12 80) 10 72 cert12_13item1683)))

theorem low12Level81 : Span9 layer12 81 82 :=
  spanLayer12 81 83 (by decide +kernel)
  (span_checked9 (testX12 81) 0 83 cert12_13item1684)

theorem low12Level82 : Span9 layer12 82 83 :=
  spanLayer12 82 84 (by decide +kernel)
  (span_checked9 (testX12 82) 0 84 cert12_13item1685)

theorem low12Level83 : Span9 layer12 83 84 :=
  spanLayer12 83 85 (by decide +kernel)
  (span_checked9 (testX12 83) 0 85 cert12_13item1686)

theorem low12Level84 : Span9 layer12 84 85 :=
  spanLayer12 84 86 (by decide +kernel)
  (span_join9 (testX12 84) 0 26 86
    (span_checked9 (testX12 84) 0 26 cert12_13item1687)
    (span_checked9 (testX12 84) 26 60 cert12_13item1688))

theorem low12Level85 : Span9 layer12 85 86 :=
  spanLayer12 85 87 (by decide +kernel)
  (span_checked9 (testX12 85) 0 87 cert12_13item1689)

theorem low12Level86 : Span9 layer12 86 87 :=
  spanLayer12 86 88 (by decide +kernel)
  (span_checked9 (testX12 86) 0 88 cert12_13item1690)

theorem low12Level87 : Span9 layer12 87 88 :=
  spanLayer12 87 89 (by decide +kernel)
  (span_checked9 (testX12 87) 0 89 cert12_13item1691)

theorem low12Level88 : Span9 layer12 88 89 :=
  spanLayer12 88 90 (by decide +kernel)
  (span_checked9 (testX12 88) 0 90 cert12_13item1692)

theorem low12Level89 : Span9 layer12 89 90 :=
  spanLayer12 89 91 (by decide +kernel)
  (span_join9 (testX12 89) 0 63 91
    (span_checked9 (testX12 89) 0 63 cert12_13item1693)
    (span_checked9 (testX12 89) 63 28 cert12_13item1694))

theorem low12Level90 : Span9 layer12 90 91 :=
  spanLayer12 90 92 (by decide +kernel)
  (span_join9 (testX12 90) 0 21 92
    (span_checked9 (testX12 90) 0 21 cert12_13item1695)
    (span_join9 (testX12 90) 21 22 92
    (spanXofY12 90 21 89 63 224 (by decide +kernel)
  (span_join9 (testY12 90 89) 63 64 287
    (spanYofT12 90 89 63 127 529647 1588276 (by decide +kernel)
  (combineRun12 90 89 127 529647 1588276 44 (by decide)
   (combineRun12 90 89 127 529647 794138 43 (by decide)
   (combineRun12 90 89 127 529647 397069 42 (by decide)
   (combineRun12 90 89 127 529647 198534 41 (by decide)
   (combineRun12 90 89 127 529647 99267 40 (by decide)
   (combineRun12 90 89 127 529647 49633 39 (by decide)
   (combineRun12 90 89 127 529647 24816 38 (by decide)
   (combineRun12 90 89 127 529647 12408 37 (by decide)
   (combineRun12 90 89 127 529647 6204 36 (by decide)
   cert12_13item1696
   cert12_13item1697)
   cert12_13item1698)
   cert12_13item1699)
   cert12_13item1700)
   cert12_13item1701)
   cert12_13item1702)
   cert12_13item1703)
   cert12_13item1704)
   cert12_13item1705))
    (span_checked9 (testY12 90 89) 64 223 cert12_13item1706)))
    (span_checked9 (testX12 90) 22 70 cert12_13item1707)))

theorem low12Level91 : Span9 layer12 91 92 :=
  spanLayer12 91 93 (by decide +kernel)
  (span_join9 (testX12 91) 0 48 93
    (span_checked9 (testX12 91) 0 48 cert12_13item1708)
    (span_checked9 (testX12 91) 48 45 cert12_13item1709))

theorem low12Level92 : Span9 layer12 92 93 :=
  spanLayer12 92 94 (by decide +kernel)
  (span_checked9 (testX12 92) 0 94 cert12_13item1710)

theorem low12Level93 : Span9 layer12 93 94 :=
  spanLayer12 93 95 (by decide +kernel)
  (span_checked9 (testX12 93) 0 95 cert12_13item1711)

theorem low12Level94 : Span9 layer12 94 95 :=
  spanLayer12 94 96 (by decide +kernel)
  (span_join9 (testX12 94) 0 40 96
    (span_checked9 (testX12 94) 0 40 cert12_13item1712)
    (span_checked9 (testX12 94) 40 56 cert12_13item1713))

theorem low12Level95 : Span9 layer12 95 96 :=
  spanLayer12 95 97 (by decide +kernel)
  (span_join9 (testX12 95) 0 24 97
    (span_checked9 (testX12 95) 0 24 cert12_13item1714)
    (span_checked9 (testX12 95) 24 73 cert12_13item1715))

theorem low12Level96 : Span9 layer12 96 97 :=
  spanLayer12 96 98 (by decide +kernel)
  (span_join9 (testX12 96) 0 26 98
    (span_checked9 (testX12 96) 0 26 cert12_13item1716)
    (span_checked9 (testX12 96) 26 72 cert12_13item1717))

theorem low12Level97 : Span9 layer12 97 98 :=
  spanLayer12 97 99 (by decide +kernel)
  (span_join9 (testX12 97) 0 23 99
    (span_checked9 (testX12 97) 0 23 cert12_13item1718)
    (span_checked9 (testX12 97) 23 76 cert12_13item1719))

theorem low12Level98 : Span9 layer12 98 99 :=
  spanLayer12 98 100 (by decide +kernel)
  (span_join9 (testX12 98) 0 21 100
    (span_checked9 (testX12 98) 0 21 cert12_13item1720)
    (span_checked9 (testX12 98) 21 79 cert12_13item1721))

theorem low12Level99 : Span9 layer12 99 100 :=
  spanLayer12 99 101 (by decide +kernel)
  (span_join9 (testX12 99) 0 12 101
    (span_checked9 (testX12 99) 0 12 cert12_13item1722)
    (span_join9 (testX12 99) 12 13 101
    (spanXofY12 99 12 53 699 2450 (by decide +kernel)
  (span_join9 (testY12 99 53) 699 3059 3149
    (span_checked9 (testY12 99 53) 699 2360 cert12_13item1723)
    (span_checked9 (testY12 99 53) 3059 90 cert12_13item1724)))
    (span_checked9 (testX12 99) 13 88 cert12_13item1725)))

theorem low12Level100 : Span9 layer12 100 101 :=
  spanLayer12 100 102 (by decide +kernel)
  (span_join9 (testX12 100) 0 13 102
    (span_join9 (testX12 100) 0 12 13
    (span_checked9 (testX12 100) 0 12 cert12_13item1726)
    (spanXofY12 100 12 53 883 3093 (by decide +kernel)
  (span_join9 (testY12 100 53) 883 1220 3976
    (span_checked9 (testY12 100 53) 883 337 cert12_13item1727)
    (span_checked9 (testY12 100 53) 1220 2756 cert12_13item1728))))
    (span_join9 (testX12 100) 13 56 102
    (span_checked9 (testX12 100) 13 43 cert12_13item1729)
    (span_checked9 (testX12 100) 56 46 cert12_13item1730)))

theorem low12Level101 : Span9 layer12 101 102 :=
  spanLayer12 101 103 (by decide +kernel)
  (span_join9 (testX12 101) 0 13 103
    (span_join9 (testX12 101) 0 12 13
    (span_checked9 (testX12 101) 0 12 cert12_13item1731)
    (spanXofY12 101 12 53 1189 4165 (by decide +kernel)
  (span_join9 (testY12 101 53) 1189 1223 5354
    (span_checked9 (testY12 101 53) 1189 34 cert12_13item1732)
    (span_join9 (testY12 101 53) 1223 2652 5354
    (span_checked9 (testY12 101 53) 1223 1429 cert12_13item1733)
    (span_checked9 (testY12 101 53) 2652 2702 cert12_13item1734)))))
    (span_join9 (testX12 101) 13 68 103
    (span_checked9 (testX12 101) 13 55 cert12_13item1735)
    (span_checked9 (testX12 101) 68 35 cert12_13item1736)))

theorem low12Level102 : Span9 layer12 102 103 :=
  spanLayer12 102 104 (by decide +kernel)
  (span_join9 (testX12 102) 0 12 104
    (span_checked9 (testX12 102) 0 12 cert12_13item1737)
    (span_join9 (testX12 102) 12 13 104
    (spanXofY12 102 12 53 1802 6308 (by decide +kernel)
  (span_join9 (testY12 102 53) 1802 1953 8110
    (span_join9 (testY12 102 53) 1802 1804 1953
    (span_join9 (testY12 102 53) 1802 1803 1804
    (span_checked9 (testY12 102 53) 1802 1 cert12_13item1738)
    (spanYofT12 102 53 1803 3607 914211 2741618 (by decide +kernel)
  (combineRun12 102 53 3607 914211 2741618 44 (by decide)
   (combineRun12 102 53 3607 914211 1370809 43 (by decide)
   (combineRun12 102 53 3607 914211 685404 42 (by decide)
   (combineRun12 102 53 3607 914211 342702 41 (by decide)
   (combineRun12 102 53 3607 914211 171351 40 (by decide)
   (combineRun12 102 53 3607 914211 85675 39 (by decide)
   (combineRun12 102 53 3607 914211 42837 38 (by decide)
   (combineRun12 102 53 3607 914211 21418 37 (by decide)
   (combineRun12 102 53 3607 914211 10709 36 (by decide)
   cert12_13item1739
   cert12_13item1740)
   cert12_13item1741)
   cert12_13item1742)
   cert12_13item1743)
   cert12_13item1744)
   cert12_13item1745)
   cert12_13item1746)
   cert12_13item1747)
   cert12_13item1748)))
    (span_join9 (testY12 102 53) 1804 1854 1953
    (span_checked9 (testY12 102 53) 1804 50 cert12_13item1749)
    (span_checked9 (testY12 102 53) 1854 99 cert12_13item1750)))
    (span_join9 (testY12 102 53) 1953 2786 8110
    (span_join9 (testY12 102 53) 1953 2104 2786
    (span_checked9 (testY12 102 53) 1953 151 cert12_13item1751)
    (span_checked9 (testY12 102 53) 2104 682 cert12_13item1752))
    (span_join9 (testY12 102 53) 2786 5759 8110
    (span_checked9 (testY12 102 53) 2786 2973 cert12_13item1753)
    (span_checked9 (testY12 102 53) 5759 2351 cert12_13item1754)))))
    (span_checked9 (testX12 102) 13 91 cert12_13item1755)))

theorem low12Level103 : Span9 layer12 103 104 :=
  spanLayer12 103 105 (by decide +kernel)
  (span_join9 (testX12 103) 0 13 105
    (span_join9 (testX12 103) 0 12 13
    (span_checked9 (testX12 103) 0 12 cert12_13item1756)
    (spanXofY12 103 12 53 3640 12738 (by decide +kernel)
  (span_join9 (testY12 103 53) 3640 4580 16378
    (span_join9 (testY12 103 53) 3640 3870 4580
    (span_join9 (testY12 103 53) 3640 3642 3870
    (span_join9 (testY12 103 53) 3640 3641 3642
    (span_checked9 (testY12 103 53) 3640 1 cert12_13item1757)
    (spanYofT12 103 53 3641 7283 2840575 8518602 (by decide +kernel)
  (combineRun12 103 53 7283 2840575 8518602 44 (by decide)
   (combineRun12 103 53 7283 2840575 4259301 43 (by decide)
   (combineRun12 103 53 7283 2840575 2129650 42 (by decide)
   (combineRun12 103 53 7283 2840575 1064825 41 (by decide)
   (combineRun12 103 53 7283 2840575 532412 40 (by decide)
   (combineRun12 103 53 7283 2840575 266206 39 (by decide)
   (combineRun12 103 53 7283 2840575 133103 38 (by decide)
   (combineRun12 103 53 7283 2840575 66551 37 (by decide)
   (combineRun12 103 53 7283 2840575 33275 36 (by decide)
   (combineRun12 103 53 7283 2840575 16637 35 (by decide)
   (combineRun12 103 53 7283 2840575 8318 34 (by decide)
   cert12_13item1758
   cert12_13item1759)
   cert12_13item1760)
   cert12_13item1761)
   cert12_13item1762)
   cert12_13item1763)
   cert12_13item1764)
   cert12_13item1765)
   cert12_13item1766)
   cert12_13item1767)
   cert12_13item1768)
   cert12_13item1769)))
    (span_join9 (testY12 103 53) 3642 3725 3870
    (span_checked9 (testY12 103 53) 3642 83 cert12_13item1770)
    (span_join9 (testY12 103 53) 3725 3786 3870
    (span_checked9 (testY12 103 53) 3725 61 cert12_13item1771)
    (span_checked9 (testY12 103 53) 3786 84 cert12_13item1772))))
    (span_join9 (testY12 103 53) 3870 4115 4580
    (span_join9 (testY12 103 53) 3870 3981 4115
    (span_checked9 (testY12 103 53) 3870 111 cert12_13item1773)
    (span_checked9 (testY12 103 53) 3981 134 cert12_13item1774))
    (span_join9 (testY12 103 53) 4115 4286 4580
    (span_checked9 (testY12 103 53) 4115 171 cert12_13item1775)
    (span_join9 (testY12 103 53) 4286 4410 4580
    (span_checked9 (testY12 103 53) 4286 124 cert12_13item1776)
    (span_checked9 (testY12 103 53) 4410 170 cert12_13item1777)))))
    (span_join9 (testY12 103 53) 4580 5741 16378
    (span_join9 (testY12 103 53) 4580 4883 5741
    (span_join9 (testY12 103 53) 4580 4719 4883
    (span_checked9 (testY12 103 53) 4580 139 cert12_13item1778)
    (span_checked9 (testY12 103 53) 4719 164 cert12_13item1779))
    (span_join9 (testY12 103 53) 4883 5129 5741
    (span_checked9 (testY12 103 53) 4883 246 cert12_13item1780)
    (span_join9 (testY12 103 53) 5129 5385 5741
    (span_checked9 (testY12 103 53) 5129 256 cert12_13item1781)
    (span_checked9 (testY12 103 53) 5385 356 cert12_13item1782))))
    (span_join9 (testY12 103 53) 5741 8823 16378
    (span_join9 (testY12 103 53) 5741 6228 8823
    (span_checked9 (testY12 103 53) 5741 487 cert12_13item1783)
    (span_checked9 (testY12 103 53) 6228 2595 cert12_13item1784))
    (span_join9 (testY12 103 53) 8823 12573 16378
    (span_checked9 (testY12 103 53) 8823 3750 cert12_13item1785)
    (span_join9 (testY12 103 53) 12573 16323 16378
    (span_checked9 (testY12 103 53) 12573 3750 cert12_13item1786)
    (span_checked9 (testY12 103 53) 16323 55 cert12_13item1787))))))))
    (span_join9 (testX12 103) 13 57 105
    (span_checked9 (testX12 103) 13 44 cert12_13item1788)
    (span_checked9 (testX12 103) 57 48 cert12_13item1789)))

theorem low12Level104 : Span9 layer12 104 105 :=
  spanLayer12 104 106 (by decide +kernel)
  (span_checked9 (testX12 104) 0 106 cert12_13item1790)

theorem low12Level105 : Span9 layer12 105 106 :=
  spanLayer12 105 108 (by decide +kernel)
  (span_join9 (testX12 105) 0 63 108
    (span_checked9 (testX12 105) 0 63 cert12_13item1791)
    (span_checked9 (testX12 105) 63 45 cert12_13item1792))

theorem low12Level106 : Span9 layer12 106 107 :=
  spanLayer12 106 109 (by decide +kernel)
  (span_join9 (testX12 106) 0 44 109
    (span_checked9 (testX12 106) 0 44 cert12_13item1793)
    (span_checked9 (testX12 106) 44 65 cert12_13item1794))

theorem low12Level107 : Span9 layer12 107 108 :=
  spanLayer12 107 110 (by decide +kernel)
  (span_join9 (testX12 107) 0 42 110
    (span_checked9 (testX12 107) 0 42 cert12_13item1795)
    (span_checked9 (testX12 107) 42 68 cert12_13item1796))

theorem low12Level108 : Span9 layer12 108 109 :=
  spanLayer12 108 111 (by decide +kernel)
  (span_join9 (testX12 108) 0 33 111
    (span_checked9 (testX12 108) 0 33 cert12_13item1797)
    (span_checked9 (testX12 108) 33 78 cert12_13item1798))

theorem low12Level109 : Span9 layer12 109 110 :=
  spanLayer12 109 112 (by decide +kernel)
  (span_join9 (testX12 109) 0 36 112
    (span_checked9 (testX12 109) 0 36 cert12_13item1799)
    (span_checked9 (testX12 109) 36 76 cert12_13item1800))

theorem low12Level110 : Span9 layer12 110 111 :=
  spanLayer12 110 113 (by decide +kernel)
  (span_join9 (testX12 110) 0 27 113
    (span_checked9 (testX12 110) 0 27 cert12_13item1801)
    (span_checked9 (testX12 110) 27 86 cert12_13item1802))

theorem low12Level111 : Span9 layer12 111 112 :=
  spanLayer12 111 114 (by decide +kernel)
  (span_join9 (testX12 111) 0 42 114
    (span_checked9 (testX12 111) 0 42 cert12_13item1803)
    (span_checked9 (testX12 111) 42 72 cert12_13item1804))

theorem low12Level112 : Span9 layer12 112 113 :=
  spanLayer12 112 115 (by decide +kernel)
  (span_join9 (testX12 112) 0 27 115
    (span_checked9 (testX12 112) 0 27 cert12_13item1805)
    (span_checked9 (testX12 112) 27 88 cert12_13item1806))

theorem low12Level113 : Span9 layer12 113 114 :=
  spanLayer12 113 116 (by decide +kernel)
  (span_join9 (testX12 113) 0 24 116
    (span_checked9 (testX12 113) 0 24 cert12_13item1807)
    (span_checked9 (testX12 113) 24 92 cert12_13item1808))

theorem low12Level114 : Span9 layer12 114 115 :=
  spanLayer12 114 117 (by decide +kernel)
  (span_join9 (testX12 114) 0 23 117
    (span_checked9 (testX12 114) 0 23 cert12_13item1809)
    (span_checked9 (testX12 114) 23 94 cert12_13item1810))

theorem low12Level115 : Span9 layer12 115 116 :=
  spanLayer12 115 118 (by decide +kernel)
  (span_join9 (testX12 115) 0 15 118
    (span_join9 (testX12 115) 0 14 15
    (span_checked9 (testX12 115) 0 14 cert12_13item1811)
    (spanXofY12 115 14 61 1026 3594 (by decide +kernel)
  (span_join9 (testY12 115 61) 1026 4552 4620
    (span_checked9 (testY12 115 61) 1026 3526 cert12_13item1812)
    (span_checked9 (testY12 115 61) 4552 68 cert12_13item1813))))
    (span_join9 (testX12 115) 15 56 118
    (span_checked9 (testX12 115) 15 41 cert12_13item1814)
    (span_checked9 (testX12 115) 56 62 cert12_13item1815)))

theorem low12Level116 : Span9 layer12 116 117 :=
  spanLayer12 116 119 (by decide +kernel)
  (span_join9 (testX12 116) 0 14 119
    (span_checked9 (testX12 116) 0 14 cert12_13item1816)
    (span_join9 (testX12 116) 14 15 119
    (spanXofY12 116 14 61 1327 4644 (by decide +kernel)
  (span_join9 (testY12 116 61) 1327 4035 5971
    (span_checked9 (testY12 116 61) 1327 2708 cert12_13item1817)
    (span_checked9 (testY12 116 61) 4035 1936 cert12_13item1818)))
    (span_checked9 (testX12 116) 15 104 cert12_13item1819)))

theorem low12Level117 : Span9 layer12 117 118 :=
  spanLayer12 117 120 (by decide +kernel)
  (span_checked9 (testX12 117) 0 120 cert12_13item1820)

theorem low12Level118 : Span9 layer12 118 119 :=
  spanLayer12 118 121 (by decide +kernel)
  (span_join9 (testX12 118) 0 15 121
    (span_join9 (testX12 118) 0 14 15
    (span_checked9 (testX12 118) 0 14 cert12_13item1821)
    (spanXofY12 118 14 61 3085 10797 (by decide +kernel)
  (span_join9 (testY12 118 61) 3085 4886 13882
    (span_join9 (testY12 118 61) 3085 3135 4886
    (span_checked9 (testY12 118 61) 3085 50 cert12_13item1822)
    (span_checked9 (testY12 118 61) 3135 1751 cert12_13item1823))
    (span_join9 (testY12 118 61) 4886 8636 13882
    (span_checked9 (testY12 118 61) 4886 3750 cert12_13item1824)
    (span_join9 (testY12 118 61) 8636 12386 13882
    (span_checked9 (testY12 118 61) 8636 3750 cert12_13item1825)
    (span_checked9 (testY12 118 61) 12386 1496 cert12_13item1826))))))
    (span_join9 (testX12 118) 15 57 121
    (span_checked9 (testX12 118) 15 42 cert12_13item1827)
    (span_checked9 (testX12 118) 57 64 cert12_13item1828)))

theorem low12Level119 : Span9 layer12 119 120 :=
  spanLayer12 119 122 (by decide +kernel)
  (span_join9 (testX12 119) 0 15 122
    (span_join9 (testX12 119) 0 14 15
    (span_checked9 (testX12 119) 0 14 cert12_13item1829)
    (spanXofY12 119 14 61 8712 30487 (by decide +kernel)
  (span_join9 (testY12 119 61) 8712 9854 39199
    (span_join9 (testY12 119 61) 8712 9006 9854
    (span_join9 (testY12 119 61) 8712 8790 9006
    (span_join9 (testY12 119 61) 8712 8721 8790
    (span_checked9 (testY12 119 61) 8712 9 cert12_13item1830)
    (span_join9 (testY12 119 61) 8721 8741 8790
    (span_checked9 (testY12 119 61) 8721 20 cert12_13item1831)
    (span_checked9 (testY12 119 61) 8741 49 cert12_13item1832)))
    (span_join9 (testY12 119 61) 8790 8864 9006
    (span_checked9 (testY12 119 61) 8790 74 cert12_13item1833)
    (span_join9 (testY12 119 61) 8864 8940 9006
    (span_checked9 (testY12 119 61) 8864 76 cert12_13item1834)
    (span_checked9 (testY12 119 61) 8940 66 cert12_13item1835))))
    (span_join9 (testY12 119 61) 9006 9291 9854
    (span_join9 (testY12 119 61) 9006 9090 9291
    (span_checked9 (testY12 119 61) 9006 84 cert12_13item1836)
    (span_join9 (testY12 119 61) 9090 9185 9291
    (span_checked9 (testY12 119 61) 9090 95 cert12_13item1837)
    (span_checked9 (testY12 119 61) 9185 106 cert12_13item1838)))
    (span_join9 (testY12 119 61) 9291 9434 9854
    (span_checked9 (testY12 119 61) 9291 143 cert12_13item1839)
    (span_join9 (testY12 119 61) 9434 9590 9854
    (span_checked9 (testY12 119 61) 9434 156 cert12_13item1840)
    (span_checked9 (testY12 119 61) 9590 264 cert12_13item1841)))))
    (span_join9 (testY12 119 61) 9854 18419 39199
    (span_join9 (testY12 119 61) 9854 11363 18419
    (span_join9 (testY12 119 61) 9854 10073 11363
    (span_checked9 (testY12 119 61) 9854 219 cert12_13item1842)
    (span_join9 (testY12 119 61) 10073 10658 11363
    (span_checked9 (testY12 119 61) 10073 585 cert12_13item1843)
    (span_checked9 (testY12 119 61) 10658 705 cert12_13item1844)))
    (span_join9 (testY12 119 61) 11363 12748 18419
    (span_checked9 (testY12 119 61) 11363 1385 cert12_13item1845)
    (span_join9 (testY12 119 61) 12748 14719 18419
    (span_checked9 (testY12 119 61) 12748 1971 cert12_13item1846)
    (span_checked9 (testY12 119 61) 14719 3700 cert12_13item1847))))
    (span_join9 (testY12 119 61) 18419 29669 39199
    (span_join9 (testY12 119 61) 18419 22169 29669
    (span_checked9 (testY12 119 61) 18419 3750 cert12_13item1848)
    (span_join9 (testY12 119 61) 22169 25919 29669
    (span_checked9 (testY12 119 61) 22169 3750 cert12_13item1849)
    (span_checked9 (testY12 119 61) 25919 3750 cert12_13item1850)))
    (span_join9 (testY12 119 61) 29669 33419 39199
    (span_checked9 (testY12 119 61) 29669 3750 cert12_13item1851)
    (span_join9 (testY12 119 61) 33419 37169 39199
    (span_checked9 (testY12 119 61) 33419 3750 cert12_13item1852)
    (span_checked9 (testY12 119 61) 37169 2030 cert12_13item1853))))))))
    (span_join9 (testX12 119) 15 72 122
    (span_checked9 (testX12 119) 15 57 cert12_13item1854)
    (span_checked9 (testX12 119) 72 50 cert12_13item1855)))

theorem low12Level120 : Span9 layer12 120 121 :=
  spanLayer12 120 123 (by decide +kernel)
  (span_join9 (testX12 120) 0 72 123
    (span_checked9 (testX12 120) 0 72 cert12_13item1856)
    (span_checked9 (testX12 120) 72 51 cert12_13item1857))

theorem low12Level121 : Span9 layer12 121 122 :=
  spanLayer12 121 124 (by decide +kernel)
  (span_join9 (testX12 121) 0 48 124
    (span_checked9 (testX12 121) 0 48 cert12_13item1858)
    (span_checked9 (testX12 121) 48 76 cert12_13item1859))

theorem low12Level122 : Span9 layer12 122 123 :=
  spanLayer12 122 125 (by decide +kernel)
  (span_join9 (testX12 122) 0 63 125
    (span_checked9 (testX12 122) 0 63 cert12_13item1860)
    (span_checked9 (testX12 122) 63 62 cert12_13item1861))

theorem low12Level123 : Span9 layer12 123 124 :=
  spanLayer12 123 126 (by decide +kernel)
  (span_join9 (testX12 123) 0 77 126
    (span_checked9 (testX12 123) 0 77 cert12_13item1862)
    (span_checked9 (testX12 123) 77 49 cert12_13item1863))

theorem low12Level124 : Span9 layer12 124 125 :=
  spanLayer12 124 127 (by decide +kernel)
  (span_join9 (testX12 124) 0 69 127
    (span_checked9 (testX12 124) 0 69 cert12_13item1864)
    (span_checked9 (testX12 124) 69 58 cert12_13item1865))

theorem low12Level125 : Span9 layer12 125 126 :=
  spanLayer12 125 128 (by decide +kernel)
  (span_join9 (testX12 125) 0 42 128
    (span_checked9 (testX12 125) 0 42 cert12_13item1866)
    (span_checked9 (testX12 125) 42 86 cert12_13item1867))

theorem low12Level126 : Span9 layer12 126 127 :=
  spanLayer12 126 129 (by decide +kernel)
  (span_join9 (testX12 126) 0 36 129
    (span_checked9 (testX12 126) 0 36 cert12_13item1868)
    (span_checked9 (testX12 126) 36 93 cert12_13item1869))

theorem low12Level127 : Span9 layer12 127 128 :=
  spanLayer12 127 130 (by decide +kernel)
  (span_join9 (testX12 127) 0 33 130
    (span_checked9 (testX12 127) 0 33 cert12_13item1870)
    (span_checked9 (testX12 127) 33 97 cert12_13item1871))

theorem low12Level128 : Span9 layer12 128 129 :=
  spanLayer12 128 131 (by decide +kernel)
  (span_join9 (testX12 128) 0 42 131
    (span_checked9 (testX12 128) 0 42 cert12_13item1872)
    (span_checked9 (testX12 128) 42 89 cert12_13item1873))

theorem low12Level129 : Span9 layer12 129 130 :=
  spanLayer12 129 132 (by decide +kernel)
  (span_join9 (testX12 129) 0 63 132
    (span_checked9 (testX12 129) 0 63 cert12_13item1874)
    (span_checked9 (testX12 129) 63 69 cert12_13item1875))

theorem low12Level130 : Span9 layer12 130 131 :=
  spanLayer12 130 133 (by decide +kernel)
  (span_join9 (testX12 130) 0 36 133
    (span_checked9 (testX12 130) 0 36 cert12_13item1876)
    (span_checked9 (testX12 130) 36 97 cert12_13item1877))

theorem low12Level131 : Span9 layer12 131 132 :=
  spanLayer12 131 134 (by decide +kernel)
  (span_join9 (testX12 131) 0 26 134
    (span_checked9 (testX12 131) 0 26 cert12_13item1878)
    (span_join9 (testX12 131) 26 87 134
    (span_checked9 (testX12 131) 26 61 cert12_13item1879)
    (span_checked9 (testX12 131) 87 47 cert12_13item1880)))

theorem low12Level132 : Span9 layer12 132 133 :=
  spanLayer12 132 135 (by decide +kernel)
  (span_join9 (testX12 132) 0 59 135
    (span_checked9 (testX12 132) 0 59 cert12_13item1881)
    (span_checked9 (testX12 132) 59 76 cert12_13item1882))

theorem low12Level133 : Span9 layer12 133 134 :=
  spanLayer12 133 136 (by decide +kernel)
  (span_join9 (testX12 133) 0 33 136
    (span_checked9 (testX12 133) 0 33 cert12_13item1883)
    (span_checked9 (testX12 133) 33 103 cert12_13item1884))

theorem low12Level134 : Span9 layer12 134 135 :=
  spanLayer12 134 137 (by decide +kernel)
  (span_join9 (testX12 134) 0 23 137
    (span_checked9 (testX12 134) 0 23 cert12_13item1885)
    (span_join9 (testX12 134) 23 59 137
    (span_checked9 (testX12 134) 23 36 cert12_13item1886)
    (span_checked9 (testX12 134) 59 78 cert12_13item1887)))

theorem low12Level135 : Span9 layer12 135 136 :=
  spanLayer12 135 138 (by decide +kernel)
  (span_join9 (testX12 135) 0 72 138
    (span_checked9 (testX12 135) 0 72 cert12_13item1888)
    (span_checked9 (testX12 135) 72 66 cert12_13item1889))

theorem low12Level136 : Span9 layer12 136 137 :=
  spanLayer12 136 139 (by decide +kernel)
  (span_join9 (testX12 136) 0 21 139
    (span_checked9 (testX12 136) 0 21 cert12_13item1890)
    (span_join9 (testX12 136) 21 57 139
    (span_checked9 (testX12 136) 21 36 cert12_13item1891)
    (span_checked9 (testX12 136) 57 82 cert12_13item1892)))

theorem low12Level137 : Span9 layer12 137 138 :=
  spanLayer12 137 140 (by decide +kernel)
  (span_join9 (testX12 137) 0 18 140
    (span_join9 (testX12 137) 0 17 18
    (span_checked9 (testX12 137) 0 17 cert12_13item1893)
    (spanXofY12 137 17 73 1132 3963 (by decide +kernel)
  (span_join9 (testY12 137 73) 1132 4882 5095
    (span_checked9 (testY12 137 73) 1132 3750 cert12_13item1894)
    (span_checked9 (testY12 137 73) 4882 213 cert12_13item1895))))
    (span_join9 (testX12 137) 18 40 140
    (span_checked9 (testX12 137) 18 22 cert12_13item1896)
    (span_checked9 (testX12 137) 40 100 cert12_13item1897)))

theorem low12Level138 : Span9 layer12 138 139 :=
  spanLayer12 138 141 (by decide +kernel)
  (span_join9 (testX12 138) 0 47 141
    (span_checked9 (testX12 138) 0 47 cert12_13item1898)
    (span_checked9 (testX12 138) 47 94 cert12_13item1899))

theorem low12Level139 : Span9 layer12 139 140 :=
  spanLayer12 139 142 (by decide +kernel)
  (span_join9 (testX12 139) 0 18 142
    (span_join9 (testX12 139) 0 17 18
    (span_checked9 (testX12 139) 0 17 cert12_13item1900)
    (spanXofY12 139 17 73 1739 6089 (by decide +kernel)
  (span_join9 (testY12 139 73) 1739 5489 7828
    (span_checked9 (testY12 139 73) 1739 3750 cert12_13item1901)
    (span_checked9 (testY12 139 73) 5489 2339 cert12_13item1902))))
    (span_join9 (testX12 139) 18 72 142
    (span_checked9 (testX12 139) 18 54 cert12_13item1903)
    (span_checked9 (testX12 139) 72 70 cert12_13item1904)))

theorem low12Level140 : Span9 layer12 140 141 :=
  spanLayer12 140 144 (by decide +kernel)
  (span_join9 (testX12 140) 0 18 144
    (span_join9 (testX12 140) 0 17 18
    (span_checked9 (testX12 140) 0 17 cert12_13item1905)
    (spanXofY12 140 17 73 2358 8256 (by decide +kernel)
  (span_join9 (testY12 140 73) 2358 5741 10614
    (span_checked9 (testY12 140 73) 2358 3383 cert12_13item1906)
    (span_join9 (testY12 140 73) 5741 9491 10614
    (span_checked9 (testY12 140 73) 5741 3750 cert12_13item1907)
    (span_checked9 (testY12 140 73) 9491 1123 cert12_13item1908)))))
    (span_join9 (testX12 140) 18 69 144
    (span_checked9 (testX12 140) 18 51 cert12_13item1909)
    (span_checked9 (testX12 140) 69 75 cert12_13item1910)))

theorem low12Level141 : Span9 layer12 141 142 :=
  spanLayer12 141 145 (by decide +kernel)
  (span_join9 (testX12 141) 0 44 145
    (span_checked9 (testX12 141) 0 44 cert12_13item1911)
    (span_checked9 (testX12 141) 44 101 cert12_13item1912))

theorem low12Level142 : Span9 layer12 142 143 :=
  spanLayer12 142 146 (by decide +kernel)
  (span_join9 (testX12 142) 0 18 146
    (span_join9 (testX12 142) 0 17 18
    (span_checked9 (testX12 142) 0 17 cert12_13item1913)
    (spanXofY12 142 17 73 7775 27211 (by decide +kernel)
  (span_join9 (testY12 142 73) 7775 21874 34986
    (span_join9 (testY12 142 73) 7775 14374 21874
    (span_join9 (testY12 142 73) 7775 10624 14374
    (span_checked9 (testY12 142 73) 7775 2849 cert12_13item1914)
    (span_checked9 (testY12 142 73) 10624 3750 cert12_13item1915))
    (span_join9 (testY12 142 73) 14374 18124 21874
    (span_checked9 (testY12 142 73) 14374 3750 cert12_13item1916)
    (span_checked9 (testY12 142 73) 18124 3750 cert12_13item1917)))
    (span_join9 (testY12 142 73) 21874 29374 34986
    (span_join9 (testY12 142 73) 21874 25624 29374
    (span_checked9 (testY12 142 73) 21874 3750 cert12_13item1918)
    (span_checked9 (testY12 142 73) 25624 3750 cert12_13item1919))
    (span_join9 (testY12 142 73) 29374 33124 34986
    (span_checked9 (testY12 142 73) 29374 3750 cert12_13item1920)
    (span_checked9 (testY12 142 73) 33124 1862 cert12_13item1921))))))
    (span_join9 (testX12 142) 18 59 146
    (span_checked9 (testX12 142) 18 41 cert12_13item1922)
    (span_checked9 (testX12 142) 59 87 cert12_13item1923)))

theorem hiLevel12_143 : Span9 highLayer12 143 144 := by
  intro i hl hu
  rw [show i=143 by omega]
  exact hi12_143item0

theorem hiLevel12_144 : Span9 highLayer12 144 145 := by
  intro i hl hu
  rw [show i=144 by omega]
  exact hi12_143item1

theorem hiLevel12_145 : Span9 highLayer12 145 146 := by
  intro i hl hu
  rw [show i=145 by omega]
  exact hi12_143item2

theorem hiLevel12_146 : Span9 highLayer12 146 147 := by
  intro i hl hu
  rw [show i=146 by omega]
  exact hi12_143item3

theorem hiLevel12_147 : Span9 highLayer12 147 148 := by
  intro i hl hu
  rw [show i=147 by omega]
  exact hi12_143item4

theorem hiLevel12_148 : Span9 highLayer12 148 149 := by
  intro i hl hu
  rw [show i=148 by omega]
  exact hi12_143item5

theorem hiLevel12_149 : Span9 highLayer12 149 150 := by
  intro i hl hu
  rw [show i=149 by omega]
  exact hi12_143item6

theorem hiLevel12_150 : Span9 highLayer12 150 151 := by
  intro i hl hu
  rw [show i=150 by omega]
  exact hi12_143item7

theorem hiLevel12_151 : Span9 highLayer12 151 152 := by
  intro i hl hu
  rw [show i=151 by omega]
  exact hi12_143item8

theorem hiLevel12_152 : Span9 highLayer12 152 153 := by
  intro i hl hu
  rw [show i=152 by omega]
  exact hi12_143item9

theorem hiLevel12_153 : Span9 highLayer12 153 154 := by
  intro i hl hu
  rw [show i=153 by omega]
  exact hi12_143item10

theorem hiLevel12_154 : Span9 highLayer12 154 155 := by
  intro i hl hu
  rw [show i=154 by omega]
  exact hi12_143item11

theorem hiLevel12_155 : Span9 highLayer12 155 156 := by
  intro i hl hu
  rw [show i=155 by omega]
  exact hi12_143item12

theorem hiLevel12_156 : Span9 highLayer12 156 157 := by
  intro i hl hu
  rw [show i=156 by omega]
  exact hi12_143item13

theorem hiLevel12_157 : Span9 highLayer12 157 158 := by
  intro i hl hu
  rw [show i=157 by omega]
  exact hi12_143item14

theorem hiLevel12_158 : Span9 highLayer12 158 159 := by
  intro i hl hu
  rw [show i=158 by omega]
  exact hi12_143item15

theorem hiLevel12_159 : Span9 highLayer12 159 160 := by
  intro i hl hu
  rw [show i=159 by omega]
  exact hi12_143item16

theorem hiLevel12_160 : Span9 highLayer12 160 161 := by
  intro i hl hu
  rw [show i=160 by omega]
  exact hi12_143item17

theorem hiLevel12_161 : Span9 highLayer12 161 162 := by
  intro i hl hu
  rw [show i=161 by omega]
  exact hi12_143item18

theorem hiLevel12_162 : Span9 highLayer12 162 163 := by
  intro i hl hu
  rw [show i=162 by omega]
  exact hi12_143item19

theorem hiLevel12_163 : Span9 highLayer12 163 164 := by
  intro i hl hu
  rw [show i=163 by omega]
  exact hi12_143item20

theorem hiLevel12_164 : Span9 highLayer12 164 165 := by
  intro i hl hu
  rw [show i=164 by omega]
  exact hi12_143item21

theorem hiLevel12_165 : Span9 highLayer12 165 166 := by
  intro i hl hu
  rw [show i=165 by omega]
  exact hi12_143item22

theorem hiLevel12_166 : Span9 highLayer12 166 167 := by
  intro i hl hu
  rw [show i=166 by omega]
  exact hi12_143item23

theorem hiLevel12_167 : Span9 highLayer12 167 168 := by
  intro i hl hu
  rw [show i=167 by omega]
  exact hi12_143item24

theorem hiLevel12_168 : Span9 highLayer12 168 169 := by
  intro i hl hu
  rw [show i=168 by omega]
  exact hi12_143item25

theorem hiLevel12_169 : Span9 highLayer12 169 170 :=
  spanHigh12 169 173 (by decide +kernel)
  (span_checked9 (testHigh12 169) 0 173 hi12_143item26)

theorem hiLevel12_170 : Span9 highLayer12 170 171 :=
  spanHigh12 170 174 (by decide +kernel)
  (span_join9 (testHigh12 170) 0 128 174
    (span_checked9 (testHigh12 170) 0 128 hi12_143item27)
    (span_checked9 (testHigh12 170) 128 46 hi12_143item28))

theorem hiLevel12_171 : Span9 highLayer12 171 172 :=
  spanHigh12 171 175 (by decide +kernel)
  (span_join9 (testHigh12 171) 0 21 175
    (span_checked9 (testHigh12 171) 0 21 hi12_143item29)
    (span_join9 (testHigh12 171) 21 22 175
    (spanHighOfBlock12 171 21 89 185 (by decide +kernel)
    (span_checked9 (yBlock12 171 89) 0 185 hi12_143item30))
    (span_checked9 (testHigh12 171) 22 153 hi12_143item31)))

theorem hiLevel12_172 : Span9 highLayer12 172 173 :=
  spanHigh12 172 176 (by decide +kernel)
  (span_join9 (testHigh12 172) 0 21 176
    (span_checked9 (testHigh12 172) 0 21 hi12_143item32)
    (span_join9 (testHigh12 172) 21 22 176
    (spanHighOfBlock12 172 21 89 280 (by decide +kernel)
    (span_join9 (yBlock12 172 89) 0 256 280
    (span_checked9 (yBlock12 172 89) 0 256 hi12_143item33)
    (span_checked9 (yBlock12 172 89) 256 24 hi12_143item34)))
    (span_checked9 (testHigh12 172) 22 154 hi12_143item35)))

theorem hiLevel12_173 : Span9 highLayer12 173 174 := by
  intro i hl hu
  rw [show i=173 by omega]
  exact hi12_143item36

theorem hiLevel12_174 : Span9 highLayer12 174 175 := by
  intro i hl hu
  rw [show i=174 by omega]
  exact hi12_143item37

theorem hiLevel12_175 : Span9 highLayer12 175 176 := by
  intro i hl hu
  rw [show i=175 by omega]
  exact hi12_143item38

theorem hiLevel12_176 : Span9 highLayer12 176 177 := by
  intro i hl hu
  rw [show i=176 by omega]
  exact hi12_143item39

theorem hiLevel12_177 : Span9 highLayer12 177 178 := by
  intro i hl hu
  rw [show i=177 by omega]
  exact hi12_143item40

theorem hiLevel12_178 : Span9 highLayer12 178 179 := by
  intro i hl hu
  rw [show i=178 by omega]
  exact hi12_143item41

theorem hiLevel12_179 : Span9 highLayer12 179 180 := by
  intro i hl hu
  rw [show i=179 by omega]
  exact hi12_143item42

theorem hiLevel12_180 : Span9 highLayer12 180 181 := by
  intro i hl hu
  rw [show i=180 by omega]
  exact hi12_143item43

theorem hiLevel12_181 : Span9 highLayer12 181 182 := by
  intro i hl hu
  rw [show i=181 by omega]
  exact hi12_143item44

theorem hiLevel12_182 : Span9 highLayer12 182 183 := by
  intro i hl hu
  rw [show i=182 by omega]
  exact hi12_143item45

theorem hiLevel12_183 : Span9 highLayer12 183 184 := by
  intro i hl hu
  rw [show i=183 by omega]
  exact hi12_183item0

theorem hiLevel12_184 : Span9 highLayer12 184 185 := by
  intro i hl hu
  rw [show i=184 by omega]
  exact hi12_183item1

theorem hiLevel12_185 : Span9 highLayer12 185 186 := by
  intro i hl hu
  rw [show i=185 by omega]
  exact hi12_183item2

theorem hiLevel12_186 : Span9 highLayer12 186 187 := by
  intro i hl hu
  rw [show i=186 by omega]
  exact hi12_183item3

theorem hiLevel12_187 : Span9 highLayer12 187 188 :=
  spanHigh12 187 192 (by decide +kernel)
  (span_join9 (testHigh12 187) 0 23 192
    (span_checked9 (testHigh12 187) 0 23 hi12_183item4)
    (span_join9 (testHigh12 187) 23 24 192
    (spanHighOfBlock12 187 23 97 259 (by decide +kernel)
    (span_join9 (yBlock12 187 97) 0 256 259
    (span_checked9 (yBlock12 187 97) 0 256 hi12_183item5)
    (span_checked9 (yBlock12 187 97) 256 3 hi12_183item6)))
    (span_checked9 (testHigh12 187) 24 168 hi12_183item7)))

theorem hiLevel12_188 : Span9 highLayer12 188 189 := by
  intro i hl hu
  rw [show i=188 by omega]
  exact hi12_183item8

theorem hiLevel12_189 : Span9 highLayer12 189 190 :=
  spanHigh12 189 194 (by decide +kernel)
  (span_join9 (testHigh12 189) 0 23 194
    (span_checked9 (testHigh12 189) 0 23 hi12_183item9)
    (span_join9 (testHigh12 189) 23 24 194
    (spanHighOfBlock12 189 23 97 1204 (by decide +kernel)
    (span_join9 (yBlock12 189 97) 0 512 1204
    (span_join9 (yBlock12 189 97) 0 256 512
    (span_checked9 (yBlock12 189 97) 0 256 hi12_183item10)
    (span_checked9 (yBlock12 189 97) 256 256 hi12_183item11))
    (span_join9 (yBlock12 189 97) 512 768 1204
    (span_checked9 (yBlock12 189 97) 512 256 hi12_183item12)
    (span_join9 (yBlock12 189 97) 768 1024 1204
    (span_checked9 (yBlock12 189 97) 768 256 hi12_183item13)
    (span_checked9 (yBlock12 189 97) 1024 180 hi12_183item14)))))
    (span_checked9 (testHigh12 189) 24 170 hi12_183item15)))

theorem hiLevel12_190 : Span9 highLayer12 190 191 := by
  intro i hl hu
  rw [show i=190 by omega]
  exact hi12_183item16

theorem hiLevel12_191 : Span9 highLayer12 191 192 := by
  intro i hl hu
  rw [show i=191 by omega]
  exact hi12_183item17

theorem hiLevel12_192 : Span9 highLayer12 192 193 := by
  intro i hl hu
  rw [show i=192 by omega]
  exact hi12_183item18

theorem hiLevel12_193 : Span9 highLayer12 193 194 := by
  intro i hl hu
  rw [show i=193 by omega]
  exact hi12_183item19

theorem hiLevel12_194 : Span9 highLayer12 194 195 := by
  intro i hl hu
  rw [show i=194 by omega]
  exact hi12_183item20

theorem hiLevel12_195 : Span9 highLayer12 195 196 := by
  intro i hl hu
  rw [show i=195 by omega]
  exact hi12_183item21

theorem hiLevel12_196 : Span9 highLayer12 196 197 := by
  intro i hl hu
  rw [show i=196 by omega]
  exact hi12_183item22

theorem hiLevel12_197 : Span9 highLayer12 197 198 := by
  intro i hl hu
  rw [show i=197 by omega]
  exact hi12_183item23

theorem hiLevel12_198 : Span9 highLayer12 198 199 := by
  intro i hl hu
  rw [show i=198 by omega]
  exact hi12_183item24

theorem hiLevel12_199 : Span9 highLayer12 199 200 := by
  intro i hl hu
  rw [show i=199 by omega]
  exact hi12_183item25

theorem hiLevel12_200 : Span9 highLayer12 200 201 := by
  intro i hl hu
  rw [show i=200 by omega]
  exact hi12_200item0

theorem hiLevel12_201 : Span9 highLayer12 201 202 := by
  intro i hl hu
  rw [show i=201 by omega]
  exact hi12_200item1

theorem hiLevel12_202 : Span9 highLayer12 202 203 := by
  intro i hl hu
  rw [show i=202 by omega]
  exact hi12_200item2

theorem hiLevel12_203 : Span9 highLayer12 203 204 := by
  intro i hl hu
  rw [show i=203 by omega]
  exact hi12_200item3

theorem hiLevel12_204 : Span9 highLayer12 204 205 := by
  intro i hl hu
  rw [show i=204 by omega]
  exact hi12_200item4

theorem hiLevel12_205 : Span9 highLayer12 205 206 := by
  intro i hl hu
  rw [show i=205 by omega]
  exact hi12_200item5

theorem hiLevel12_206 : Span9 highLayer12 206 207 := by
  intro i hl hu
  rw [show i=206 by omega]
  exact hi12_200item6

theorem hiLevel12_207 : Span9 highLayer12 207 208 := by
  intro i hl hu
  rw [show i=207 by omega]
  exact hi12_200item7

theorem hiLevel12_208 : Span9 highLayer12 208 209 := by
  intro i hl hu
  rw [show i=208 by omega]
  exact hi12_200item8

theorem hiLevel12_209 : Span9 highLayer12 209 210 := by
  intro i hl hu
  rw [show i=209 by omega]
  exact hi12_200item9

theorem hiLevel12_210 : Span9 highLayer12 210 211 := by
  intro i hl hu
  rw [show i=210 by omega]
  exact hi12_200item10

theorem hiLevel12_211 : Span9 highLayer12 211 212 := by
  intro i hl hu
  rw [show i=211 by omega]
  exact hi12_200item11

theorem hiLevel12_212 : Span9 highLayer12 212 213 := by
  intro i hl hu
  rw [show i=212 by omega]
  exact hi12_200item12

theorem hiLevel12_213 : Span9 highLayer12 213 214 := by
  intro i hl hu
  rw [show i=213 by omega]
  exact hi12_200item13

theorem hiLevel12_214 : Span9 highLayer12 214 215 := by
  intro i hl hu
  rw [show i=214 by omega]
  exact hi12_200item14

theorem hiLevel12_215 : Span9 highLayer12 215 216 := by
  intro i hl hu
  rw [show i=215 by omega]
  exact hi12_200item15

theorem hiLevel12_216 : Span9 highLayer12 216 217 := by
  intro i hl hu
  rw [show i=216 by omega]
  exact hi12_200item16

theorem hiLevel12_217 : Span9 highLayer12 217 218 := by
  intro i hl hu
  rw [show i=217 by omega]
  exact hi12_200item17

theorem hiLevel12_218 : Span9 highLayer12 218 219 := by
  intro i hl hu
  rw [show i=218 by omega]
  exact hi12_200item18

theorem hiLevel12_219 : Span9 highLayer12 219 220 := by
  intro i hl hu
  rw [show i=219 by omega]
  exact hi12_200item19

theorem hiLevel12_220 : Span9 highLayer12 220 221 :=
  spanHigh12 220 226 (by decide +kernel)
  (span_checked9 (testHigh12 220) 0 226 hi12_200item20)

theorem hiLevel12_221 : Span9 highLayer12 221 222 := by
  intro i hl hu
  rw [show i=221 by omega]
  exact hi12_200item21

theorem hiLevel12_222 : Span9 highLayer12 222 223 := by
  intro i hl hu
  rw [show i=222 by omega]
  exact hi12_200item22

theorem hiLevel12_223 : Span9 highLayer12 223 224 := by
  intro i hl hu
  rw [show i=223 by omega]
  exact hi12_200item23

theorem hiLevel12_224 : Span9 highLayer12 224 225 := by
  intro i hl hu
  rw [show i=224 by omega]
  exact hi12_200item24

theorem hiLevel12_225 : Span9 highLayer12 225 226 := by
  intro i hl hu
  rw [show i=225 by omega]
  exact hi12_200item25

theorem hiLevel12_226 : Span9 highLayer12 226 227 := by
  intro i hl hu
  rw [show i=226 by omega]
  exact hi12_200item26

theorem hiLevel12_227 : Span9 highLayer12 227 228 := by
  intro i hl hu
  rw [show i=227 by omega]
  exact hi12_200item27

theorem hiLevel12_228 : Span9 highLayer12 228 229 := by
  intro i hl hu
  rw [show i=228 by omega]
  exact hi12_200item28

theorem hiLevel12_229 : Span9 highLayer12 229 230 := by
  intro i hl hu
  rw [show i=229 by omega]
  exact hi12_200item29

theorem hiLevel12_230 : Span9 highLayer12 230 231 := by
  intro i hl hu
  rw [show i=230 by omega]
  exact hi12_200item30

theorem hiLevel12_231 : Span9 highLayer12 231 232 := by
  intro i hl hu
  rw [show i=231 by omega]
  exact hi12_200item31

theorem hiLevel12_232 : Span9 highLayer12 232 233 := by
  intro i hl hu
  rw [show i=232 by omega]
  exact hi12_200item32

theorem hiLevel12_233 : Span9 highLayer12 233 234 := by
  intro i hl hu
  rw [show i=233 by omega]
  exact hi12_200item33

theorem hiLevel12_234 : Span9 highLayer12 234 235 := by
  intro i hl hu
  rw [show i=234 by omega]
  exact hi12_200item34

theorem hiLevel12_235 : Span9 highLayer12 235 236 := by
  intro i hl hu
  rw [show i=235 by omega]
  exact hi12_200item35

theorem hiLevel12_236 : Span9 highLayer12 236 237 := by
  intro i hl hu
  rw [show i=236 by omega]
  exact hi12_200item36

theorem hiLevel12_237 : Span9 highLayer12 237 238 := by
  intro i hl hu
  rw [show i=237 by omega]
  exact hi12_200item37

theorem hiLevel12_238 : Span9 highLayer12 238 239 := by
  intro i hl hu
  rw [show i=238 by omega]
  exact hi12_200item38

theorem hiLevel12_239 : Span9 highLayer12 239 240 := by
  intro i hl hu
  rw [show i=239 by omega]
  exact hi12_200item39

theorem hiLevel12_240 : Span9 highLayer12 240 241 := by
  intro i hl hu
  rw [show i=240 by omega]
  exact hi12_200item40

theorem hiLevel12_241 : Span9 highLayer12 241 242 := by
  intro i hl hu
  rw [show i=241 by omega]
  exact hi12_200item41

theorem hiLevel12_242 : Span9 highLayer12 242 243 := by
  intro i hl hu
  rw [show i=242 by omega]
  exact hi12_200item42

theorem hiLevel12_243 : Span9 highLayer12 243 244 := by
  intro i hl hu
  rw [show i=243 by omega]
  exact hi12_200item43

theorem hiLevel12_244 : Span9 highLayer12 244 245 := by
  intro i hl hu
  rw [show i=244 by omega]
  exact hi12_200item44

theorem hiLevel12_245 : Span9 highLayer12 245 246 := by
  intro i hl hu
  rw [show i=245 by omega]
  exact hi12_200item45

theorem hiLevel12_246 : Span9 highLayer12 246 247 := by
  intro i hl hu
  rw [show i=246 by omega]
  exact hi12_200item46

theorem hiLevel12_247 : Span9 highLayer12 247 248 := by
  intro i hl hu
  rw [show i=247 by omega]
  exact hi12_200item47

theorem hiLevel12_248 : Span9 highLayer12 248 249 := by
  intro i hl hu
  rw [show i=248 by omega]
  exact hi12_200item48

theorem hiLevel12_249 : Span9 highLayer12 249 250 := by
  intro i hl hu
  rw [show i=249 by omega]
  exact hi12_200item49

theorem hiLevel12_250 : Span9 highLayer12 250 251 := by
  intro i hl hu
  rw [show i=250 by omega]
  exact hi12_200item50

theorem hiLevel12_251 : Span9 highLayer12 251 252 := by
  intro i hl hu
  rw [show i=251 by omega]
  exact hi12_200item51

theorem hiLevel12_252 : Span9 highLayer12 252 253 := by
  intro i hl hu
  rw [show i=252 by omega]
  exact hi12_200item52

theorem hiLevel12_253 : Span9 highLayer12 253 254 := by
  intro i hl hu
  rw [show i=253 by omega]
  exact hi12_200item53

theorem hiLevel12_254 : Span9 highLayer12 254 255 := by
  intro i hl hu
  rw [show i=254 by omega]
  exact hi12_200item54

theorem hiLevel12_255 : Span9 highLayer12 255 256 := by
  intro i hl hu
  rw [show i=255 by omega]
  exact hi12_200item55

theorem hiLevel12_256 : Span9 highLayer12 256 257 := by
  intro i hl hu
  rw [show i=256 by omega]
  exact hi12_200item56

theorem hiLevel12_257 : Span9 highLayer12 257 258 := by
  intro i hl hu
  rw [show i=257 by omega]
  exact hi12_200item57

theorem hiLevel12_258 : Span9 highLayer12 258 259 := by
  intro i hl hu
  rw [show i=258 by omega]
  exact hi12_200item58

theorem hiLevel12_259 : Span9 highLayer12 259 260 := by
  intro i hl hu
  rw [show i=259 by omega]
  exact hi12_200item59

theorem hiLevel12_260 : Span9 highLayer12 260 261 := by
  intro i hl hu
  rw [show i=260 by omega]
  exact hi12_200item60

theorem hiLevel12_261 : Span9 highLayer12 261 262 := by
  intro i hl hu
  rw [show i=261 by omega]
  exact hi12_200item61

theorem hiLevel12_262 : Span9 highLayer12 262 263 := by
  intro i hl hu
  rw [show i=262 by omega]
  exact hi12_200item62

theorem hiLevel12_263 : Span9 highLayer12 263 264 := by
  intro i hl hu
  rw [show i=263 by omega]
  exact hi12_200item63

theorem hiLevel12_264 : Span9 highLayer12 264 265 := by
  intro i hl hu
  rw [show i=264 by omega]
  exact hi12_200item64

theorem hiLevel12_265 : Span9 highLayer12 265 266 := by
  intro i hl hu
  rw [show i=265 by omega]
  exact hi12_200item65

theorem hiLevel12_266 : Span9 highLayer12 266 267 := by
  intro i hl hu
  rw [show i=266 by omega]
  exact hi12_200item66

theorem hiLevel12_267 : Span9 highLayer12 267 268 :=
  spanHigh12 267 274 (by decide +kernel)
  (span_join9 (testHigh12 267) 0 33 274
    (span_checked9 (testHigh12 267) 0 33 hi12_200item67)
    (span_join9 (testHigh12 267) 33 34 274
    (spanHighOfBlock12 267 33 137 4001 (by decide +kernel)
    (span_join9 (yBlock12 267 137) 0 2048 4001
    (span_join9 (yBlock12 267 137) 0 1024 2048
    (span_join9 (yBlock12 267 137) 0 512 1024
    (span_join9 (yBlock12 267 137) 0 256 512
    (span_checked9 (yBlock12 267 137) 0 256 hi12_200item68)
    (span_checked9 (yBlock12 267 137) 256 256 hi12_200item69))
    (span_join9 (yBlock12 267 137) 512 768 1024
    (span_checked9 (yBlock12 267 137) 512 256 hi12_200item70)
    (span_checked9 (yBlock12 267 137) 768 256 hi12_200item71)))
    (span_join9 (yBlock12 267 137) 1024 1536 2048
    (span_join9 (yBlock12 267 137) 1024 1280 1536
    (span_checked9 (yBlock12 267 137) 1024 256 hi12_200item72)
    (span_checked9 (yBlock12 267 137) 1280 256 hi12_200item73))
    (span_join9 (yBlock12 267 137) 1536 1792 2048
    (span_checked9 (yBlock12 267 137) 1536 256 hi12_200item74)
    (span_checked9 (yBlock12 267 137) 1792 256 hi12_200item75))))
    (span_join9 (yBlock12 267 137) 2048 3072 4001
    (span_join9 (yBlock12 267 137) 2048 2560 3072
    (span_join9 (yBlock12 267 137) 2048 2304 2560
    (span_checked9 (yBlock12 267 137) 2048 256 hi12_200item76)
    (span_checked9 (yBlock12 267 137) 2304 256 hi12_200item77))
    (span_join9 (yBlock12 267 137) 2560 2816 3072
    (span_checked9 (yBlock12 267 137) 2560 256 hi12_200item78)
    (span_checked9 (yBlock12 267 137) 2816 256 hi12_200item79)))
    (span_join9 (yBlock12 267 137) 3072 3584 4001
    (span_join9 (yBlock12 267 137) 3072 3328 3584
    (span_checked9 (yBlock12 267 137) 3072 256 hi12_200item80)
    (span_checked9 (yBlock12 267 137) 3328 256 hi12_200item81))
    (span_join9 (yBlock12 267 137) 3584 3840 4001
    (span_checked9 (yBlock12 267 137) 3584 256 hi12_200item82)
    (span_checked9 (yBlock12 267 137) 3840 161 hi12_200item83))))))
    (span_checked9 (testHigh12 267) 34 240 hi12_200item84)))

theorem hiLevel12_268 : Span9 highLayer12 268 269 := by
  intro i hl hu
  rw [show i=268 by omega]
  exact hi12_200item85

theorem hiLevel12_269 : Span9 highLayer12 269 270 := by
  intro i hl hu
  rw [show i=269 by omega]
  exact hi12_200item86

theorem hiLevel12_270 : Span9 highLayer12 270 271 := by
  intro i hl hu
  rw [show i=270 by omega]
  exact hi12_200item87

theorem hiLevel12_271 : Span9 highLayer12 271 272 := by
  intro i hl hu
  rw [show i=271 by omega]
  exact hi12_200item88

theorem hiLevel12_272 : Span9 highLayer12 272 273 := by
  intro i hl hu
  rw [show i=272 by omega]
  exact hi12_200item89

theorem hiLevel12_273 : Span9 highLayer12 273 274 := by
  intro i hl hu
  rw [show i=273 by omega]
  exact hi12_200item90

theorem hiLevel12_274 : Span9 highLayer12 274 275 := by
  intro i hl hu
  rw [show i=274 by omega]
  exact hi12_200item91

theorem hiLevel12_275 : Span9 highLayer12 275 276 := by
  intro i hl hu
  rw [show i=275 by omega]
  exact hi12_200item92

theorem hiLevel12_276 : Span9 highLayer12 276 277 := by
  intro i hl hu
  rw [show i=276 by omega]
  exact hi12_276item0

theorem hiLevel12_277 : Span9 highLayer12 277 278 := by
  intro i hl hu
  rw [show i=277 by omega]
  exact hi12_276item1

theorem hiLevel12_278 : Span9 highLayer12 278 279 := by
  intro i hl hu
  rw [show i=278 by omega]
  exact hi12_276item2

theorem hiLevel12_279 : Span9 highLayer12 279 280 := by
  intro i hl hu
  rw [show i=279 by omega]
  exact hi12_276item3

theorem hiLevel12_280 : Span9 highLayer12 280 281 := by
  intro i hl hu
  rw [show i=280 by omega]
  exact hi12_276item4

theorem hiLevel12_281 : Span9 highLayer12 281 282 := by
  intro i hl hu
  rw [show i=281 by omega]
  exact hi12_276item5

theorem hiLevel12_282 : Span9 highLayer12 282 283 := by
  intro i hl hu
  rw [show i=282 by omega]
  exact hi12_276item6

theorem hiLevel12_283 : Span9 highLayer12 283 284 := by
  intro i hl hu
  rw [show i=283 by omega]
  exact hi12_276item7

theorem hiLevel12_284 : Span9 highLayer12 284 285 := by
  intro i hl hu
  rw [show i=284 by omega]
  exact hi12_276item8

theorem hiLevel12_285 : Span9 highLayer12 285 286 := by
  intro i hl hu
  rw [show i=285 by omega]
  exact hi12_276item9

theorem hiLevel12_286 : Span9 highLayer12 286 287 := by
  intro i hl hu
  rw [show i=286 by omega]
  exact hi12_276item10

theorem hiLevel12_287 : Span9 highLayer12 287 288 := by
  intro i hl hu
  rw [show i=287 by omega]
  exact hi12_276item11

theorem hiLevel12_288 : Span9 highLayer12 288 289 := by
  intro i hl hu
  rw [show i=288 by omega]
  exact hi12_276item12

theorem hiLevel12_289 : Span9 highLayer12 289 290 := by
  intro i hl hu
  rw [show i=289 by omega]
  exact hi12_276item13

theorem hiLevel12_290 : Span9 highLayer12 290 291 :=
  spanHigh12 290 298 (by decide +kernel)
  (span_join9 (testHigh12 290) 0 132 298
    (span_checked9 (testHigh12 290) 0 132 hi12_276item14)
    (span_checked9 (testHigh12 290) 132 166 hi12_276item15))

theorem hiLevel12_291 : Span9 highLayer12 291 292 := by
  intro i hl hu
  rw [show i=291 by omega]
  exact hi12_276item16

theorem hiLevel12_292 : Span9 highLayer12 292 293 := by
  intro i hl hu
  rw [show i=292 by omega]
  exact hi12_276item17

theorem hiLevel12_293 : Span9 highLayer12 293 294 := by
  intro i hl hu
  rw [show i=293 by omega]
  exact hi12_276item18

theorem hiLevel12_294 : Span9 highLayer12 294 295 := by
  intro i hl hu
  rw [show i=294 by omega]
  exact hi12_276item19

theorem hiLevel12_295 : Span9 highLayer12 295 296 := by
  intro i hl hu
  rw [show i=295 by omega]
  exact hi12_276item20

theorem hiLevel12_296 : Span9 highLayer12 296 297 := by
  intro i hl hu
  rw [show i=296 by omega]
  exact hi12_276item21

theorem hiLevel12_297 : Span9 highLayer12 297 298 := by
  intro i hl hu
  rw [show i=297 by omega]
  exact hi12_276item22

theorem hiLevel12_298 : Span9 highLayer12 298 299 := by
  intro i hl hu
  rw [show i=298 by omega]
  exact hi12_276item23

theorem hiLevel12_299 : Span9 highLayer12 299 300 := by
  intro i hl hu
  rw [show i=299 by omega]
  exact hi12_276item24

theorem hiLevel12_300 : Span9 highLayer12 300 301 := by
  intro i hl hu
  rw [show i=300 by omega]
  exact hi12_276item25

theorem hiLevel12_301 : Span9 highLayer12 301 302 := by
  intro i hl hu
  rw [show i=301 by omega]
  exact hi12_276item26

theorem hiLevel12_302 : Span9 highLayer12 302 303 := by
  intro i hl hu
  rw [show i=302 by omega]
  exact hi12_276item27

theorem hiLevel12_303 : Span9 highLayer12 303 304 := by
  intro i hl hu
  rw [show i=303 by omega]
  exact hi12_276item28

theorem hiLevel12_304 : Span9 highLayer12 304 305 := by
  intro i hl hu
  rw [show i=304 by omega]
  exact hi12_276item29

theorem hiLevel12_305 : Span9 highLayer12 305 306 :=
  spanHigh12 305 313 (by decide +kernel)
  (span_checked9 (testHigh12 305) 0 313 hi12_276item30)

theorem hiLevel12_306 : Span9 highLayer12 306 307 := by
  intro i hl hu
  rw [show i=306 by omega]
  exact hi12_276item31

theorem hiLevel12_307 : Span9 highLayer12 307 308 := by
  intro i hl hu
  rw [show i=307 by omega]
  exact hi12_276item32

theorem hiLevel12_308 : Span9 highLayer12 308 309 := by
  intro i hl hu
  rw [show i=308 by omega]
  exact hi12_276item33

theorem hiLevel12_309 : Span9 highLayer12 309 310 := by
  intro i hl hu
  rw [show i=309 by omega]
  exact hi12_276item34

theorem hiLevel12_310 : Span9 highLayer12 310 311 := by
  intro i hl hu
  rw [show i=310 by omega]
  exact hi12_276item35

theorem hiLevel12_311 : Span9 highLayer12 311 312 := by
  intro i hl hu
  rw [show i=311 by omega]
  exact hi12_276item36

theorem hiLevel12_312 : Span9 highLayer12 312 313 := by
  intro i hl hu
  rw [show i=312 by omega]
  exact hi12_276item37

theorem hiLevel12_313 : Span9 highLayer12 313 314 := by
  intro i hl hu
  rw [show i=313 by omega]
  exact hi12_276item38

theorem hiLevel12_314 : Span9 highLayer12 314 315 := by
  intro i hl hu
  rw [show i=314 by omega]
  exact hi12_276item39

theorem hiLevel12_315 : Span9 highLayer12 315 316 := by
  intro i hl hu
  rw [show i=315 by omega]
  exact hi12_276item40

theorem hiLevel12_316 : Span9 highLayer12 316 317 := by
  intro i hl hu
  rw [show i=316 by omega]
  exact hi12_276item41

theorem hiLevel12_317 : Span9 highLayer12 317 318 := by
  intro i hl hu
  rw [show i=317 by omega]
  exact hi12_276item42

theorem hiLevel12_318 : Span9 highLayer12 318 319 := by
  intro i hl hu
  rw [show i=318 by omega]
  exact hi12_276item43

theorem hiLevel12_319 : Span9 highLayer12 319 320 := by
  intro i hl hu
  rw [show i=319 by omega]
  exact hi12_276item44

theorem hiLevel12_320 : Span9 highLayer12 320 321 := by
  intro i hl hu
  rw [show i=320 by omega]
  exact hi12_276item45

theorem hiLevel12_321 : Span9 highLayer12 321 322 := by
  intro i hl hu
  rw [show i=321 by omega]
  exact hi12_276item46

theorem hiLevel12_322 : Span9 highLayer12 322 323 := by
  intro i hl hu
  rw [show i=322 by omega]
  exact hi12_276item47

theorem hiLevel12_323 : Span9 highLayer12 323 324 := by
  intro i hl hu
  rw [show i=323 by omega]
  exact hi12_276item48

theorem hiLevel12_324 : Span9 highLayer12 324 325 := by
  intro i hl hu
  rw [show i=324 by omega]
  exact hi12_276item49

theorem hiLevel12_325 : Span9 highLayer12 325 326 := by
  intro i hl hu
  rw [show i=325 by omega]
  exact hi12_276item50

theorem hiLevel12_326 : Span9 highLayer12 326 327 := by
  intro i hl hu
  rw [show i=326 by omega]
  exact hi12_276item51

theorem hiLevel12_327 : Span9 highLayer12 327 328 := by
  intro i hl hu
  rw [show i=327 by omega]
  exact hi12_276item52

theorem hiLevel12_328 : Span9 highLayer12 328 329 := by
  intro i hl hu
  rw [show i=328 by omega]
  exact hi12_276item53

theorem hiLevel12_329 : Span9 highLayer12 329 330 := by
  intro i hl hu
  rw [show i=329 by omega]
  exact hi12_276item54

theorem hiLevel12_330 : Span9 highLayer12 330 331 := by
  intro i hl hu
  rw [show i=330 by omega]
  exact hi12_276item55

theorem hiLevel12_331 : Span9 highLayer12 331 332 := by
  intro i hl hu
  rw [show i=331 by omega]
  exact hi12_276item56

theorem hiLevel12_332 : Span9 highLayer12 332 333 := by
  intro i hl hu
  rw [show i=332 by omega]
  exact hi12_276item57

theorem hiLevel12_333 : Span9 highLayer12 333 334 := by
  intro i hl hu
  rw [show i=333 by omega]
  exact hi12_276item58

theorem hiLevel12_334 : Span9 highLayer12 334 335 := by
  intro i hl hu
  rw [show i=334 by omega]
  exact hi12_276item59

theorem hiLevel12_335 : Span9 highLayer12 335 336 := by
  intro i hl hu
  rw [show i=335 by omega]
  exact hi12_276item60

theorem hiLevel12_336 : Span9 highLayer12 336 337 :=
  spanHigh12 336 345 (by decide +kernel)
  (span_checked9 (testHigh12 336) 0 345 hi12_276item61)

theorem hiLevel12_337 : Span9 highLayer12 337 338 :=
  spanHigh12 337 346 (by decide +kernel)
  (span_join9 (testHigh12 337) 0 42 346
    (span_checked9 (testHigh12 337) 0 42 hi12_276item62)
    (span_join9 (testHigh12 337) 42 43 346
    (spanHighOfBlock12 337 42 173 6377 (by decide +kernel)
    (span_join9 (yBlock12 337 173) 0 3072 6377
    (span_join9 (yBlock12 337 173) 0 1536 3072
    (span_join9 (yBlock12 337 173) 0 768 1536
    (span_join9 (yBlock12 337 173) 0 256 768
    (span_checked9 (yBlock12 337 173) 0 256 hi12_276item63)
    (span_join9 (yBlock12 337 173) 256 512 768
    (span_checked9 (yBlock12 337 173) 256 256 hi12_276item64)
    (span_checked9 (yBlock12 337 173) 512 256 hi12_276item65)))
    (span_join9 (yBlock12 337 173) 768 1024 1536
    (span_checked9 (yBlock12 337 173) 768 256 hi12_276item66)
    (span_join9 (yBlock12 337 173) 1024 1280 1536
    (span_checked9 (yBlock12 337 173) 1024 256 hi12_276item67)
    (span_checked9 (yBlock12 337 173) 1280 256 hi12_276item68))))
    (span_join9 (yBlock12 337 173) 1536 2304 3072
    (span_join9 (yBlock12 337 173) 1536 1792 2304
    (span_checked9 (yBlock12 337 173) 1536 256 hi12_276item69)
    (span_join9 (yBlock12 337 173) 1792 2048 2304
    (span_checked9 (yBlock12 337 173) 1792 256 hi12_276item70)
    (span_checked9 (yBlock12 337 173) 2048 256 hi12_276item71)))
    (span_join9 (yBlock12 337 173) 2304 2560 3072
    (span_checked9 (yBlock12 337 173) 2304 256 hi12_276item72)
    (span_join9 (yBlock12 337 173) 2560 2816 3072
    (span_checked9 (yBlock12 337 173) 2560 256 hi12_276item73)
    (span_checked9 (yBlock12 337 173) 2816 256 hi12_276item74)))))
    (span_join9 (yBlock12 337 173) 3072 4608 6377
    (span_join9 (yBlock12 337 173) 3072 3840 4608
    (span_join9 (yBlock12 337 173) 3072 3328 3840
    (span_checked9 (yBlock12 337 173) 3072 256 hi12_276item75)
    (span_join9 (yBlock12 337 173) 3328 3584 3840
    (span_checked9 (yBlock12 337 173) 3328 256 hi12_276item76)
    (span_checked9 (yBlock12 337 173) 3584 256 hi12_276item77)))
    (span_join9 (yBlock12 337 173) 3840 4096 4608
    (span_checked9 (yBlock12 337 173) 3840 256 hi12_276item78)
    (span_join9 (yBlock12 337 173) 4096 4352 4608
    (span_checked9 (yBlock12 337 173) 4096 256 hi12_276item79)
    (span_checked9 (yBlock12 337 173) 4352 256 hi12_276item80))))
    (span_join9 (yBlock12 337 173) 4608 5376 6377
    (span_join9 (yBlock12 337 173) 4608 4864 5376
    (span_checked9 (yBlock12 337 173) 4608 256 hi12_276item81)
    (span_join9 (yBlock12 337 173) 4864 5120 5376
    (span_checked9 (yBlock12 337 173) 4864 256 hi12_276item82)
    (span_checked9 (yBlock12 337 173) 5120 256 hi12_276item83)))
    (span_join9 (yBlock12 337 173) 5376 5888 6377
    (span_join9 (yBlock12 337 173) 5376 5632 5888
    (span_checked9 (yBlock12 337 173) 5376 256 hi12_276item84)
    (span_checked9 (yBlock12 337 173) 5632 256 hi12_276item85))
    (span_join9 (yBlock12 337 173) 5888 6144 6377
    (span_checked9 (yBlock12 337 173) 5888 256 hi12_276item86)
    (span_checked9 (yBlock12 337 173) 6144 233 hi12_276item87)))))))
    (span_checked9 (testHigh12 337) 43 303 hi12_276item88)))

theorem hiLevel12_338 : Span9 highLayer12 338 339 := by
  intro i hl hu
  rw [show i=338 by omega]
  exact hi12_276item89

theorem hiLevel12_339 : Span9 highLayer12 339 340 := by
  intro i hl hu
  rw [show i=339 by omega]
  exact hi12_276item90

theorem hiLevel12_340 : Span9 highLayer12 340 341 := by
  intro i hl hu
  rw [show i=340 by omega]
  exact hi12_276item91

theorem hiLevel12_341 : Span9 highLayer12 341 342 := by
  intro i hl hu
  rw [show i=341 by omega]
  exact hi12_276item92

theorem hiLevel12_342 : Span9 highLayer12 342 343 := by
  intro i hl hu
  rw [show i=342 by omega]
  exact hi12_276item93

theorem hiLevel12_343 : Span9 highLayer12 343 344 := by
  intro i hl hu
  rw [show i=343 by omega]
  exact hi12_276item94

theorem hiLevel12_344 : Span9 highLayer12 344 345 := by
  intro i hl hu
  rw [show i=344 by omega]
  exact hi12_276item95

theorem hiLevel12_345 : Span9 highLayer12 345 346 := by
  intro i hl hu
  rw [show i=345 by omega]
  exact hi12_276item96

theorem hiLevel12_346 : Span9 highLayer12 346 347 := by
  intro i hl hu
  rw [show i=346 by omega]
  exact hi12_276item97

theorem hiLevel12_347 : Span9 highLayer12 347 348 := by
  intro i hl hu
  rw [show i=347 by omega]
  exact hi12_276item98

theorem hiLevel12_348 : Span9 highLayer12 348 349 := by
  intro i hl hu
  rw [show i=348 by omega]
  exact hi12_276item99

theorem hiLevel12_349 : Span9 highLayer12 349 350 := by
  intro i hl hu
  rw [show i=349 by omega]
  exact hi12_276item100

theorem hiLevel12_350 : Span9 highLayer12 350 351 := by
  intro i hl hu
  rw [show i=350 by omega]
  exact hi12_276item101

theorem hiLevel12_351 : Span9 highLayer12 351 352 := by
  intro i hl hu
  rw [show i=351 by omega]
  exact hi12_276item102

theorem hiLevel12_352 : Span9 highLayer12 352 353 :=
  spanHigh12 352 362 (by decide +kernel)
  (span_join9 (testHigh12 352) 0 44 362
    (span_checked9 (testHigh12 352) 0 44 hi12_276item103)
    (span_join9 (testHigh12 352) 44 45 362
    (spanHighOfBlock12 352 44 181 2614 (by decide +kernel)
    (span_join9 (yBlock12 352 181) 0 1280 2614
    (span_join9 (yBlock12 352 181) 0 512 1280
    (span_join9 (yBlock12 352 181) 0 256 512
    (span_checked9 (yBlock12 352 181) 0 256 hi12_276item104)
    (span_checked9 (yBlock12 352 181) 256 256 hi12_276item105))
    (span_join9 (yBlock12 352 181) 512 768 1280
    (span_checked9 (yBlock12 352 181) 512 256 hi12_276item106)
    (span_join9 (yBlock12 352 181) 768 1024 1280
    (span_checked9 (yBlock12 352 181) 768 256 hi12_276item107)
    (span_checked9 (yBlock12 352 181) 1024 256 hi12_276item108))))
    (span_join9 (yBlock12 352 181) 1280 2048 2614
    (span_join9 (yBlock12 352 181) 1280 1536 2048
    (span_checked9 (yBlock12 352 181) 1280 256 hi12_276item109)
    (span_join9 (yBlock12 352 181) 1536 1792 2048
    (span_checked9 (yBlock12 352 181) 1536 256 hi12_276item110)
    (span_checked9 (yBlock12 352 181) 1792 256 hi12_276item111)))
    (span_join9 (yBlock12 352 181) 2048 2304 2614
    (span_checked9 (yBlock12 352 181) 2048 256 hi12_276item112)
    (span_join9 (yBlock12 352 181) 2304 2560 2614
    (span_checked9 (yBlock12 352 181) 2304 256 hi12_276item113)
    (span_checked9 (yBlock12 352 181) 2560 54 hi12_276item114))))))
    (span_checked9 (testHigh12 352) 45 317 hi12_276item115)))

theorem hiLevel12_353 : Span9 highLayer12 353 354 := by
  intro i hl hu
  rw [show i=353 by omega]
  exact hi12_276item116

theorem hiLevel12_354 : Span9 highLayer12 354 355 := by
  intro i hl hu
  rw [show i=354 by omega]
  exact hi12_276item117

theorem hiLevel12_355 : Span9 highLayer12 355 356 := by
  intro i hl hu
  rw [show i=355 by omega]
  exact hi12_276item118

theorem hiLevel12_356 : Span9 highLayer12 356 357 := by
  intro i hl hu
  rw [show i=356 by omega]
  exact hi12_276item119

theorem hiLevel12_357 : Span9 highLayer12 357 358 := by
  intro i hl hu
  rw [show i=357 by omega]
  exact hi12_276item120

theorem hiLevel12_358 : Span9 highLayer12 358 359 := by
  intro i hl hu
  rw [show i=358 by omega]
  exact hi12_276item121

theorem hiLevel12_359 : Span9 highLayer12 359 360 := by
  intro i hl hu
  rw [show i=359 by omega]
  exact hi12_276item122

theorem hiLevel12_360 : Span9 highLayer12 360 361 := by
  intro i hl hu
  rw [show i=360 by omega]
  exact hi12_276item123

theorem hiLevel12_361 : Span9 highLayer12 361 362 := by
  intro i hl hu
  rw [show i=361 by omega]
  exact hi12_276item124

theorem hiLevel12_362 : Span9 highLayer12 362 363 := by
  intro i hl hu
  rw [show i=362 by omega]
  exact hi12_276item125

theorem hiLevel12_363 : Span9 highLayer12 363 364 := by
  intro i hl hu
  rw [show i=363 by omega]
  exact hi12_276item126

theorem hiLevel12_364 : Span9 highLayer12 364 365 := by
  intro i hl hu
  rw [show i=364 by omega]
  exact hi12_276item127

theorem hiLevel12_365 : Span9 highLayer12 365 366 := by
  intro i hl hu
  rw [show i=365 by omega]
  exact hi12_276item128

theorem hiLevel12_366 : Span9 highLayer12 366 367 := by
  intro i hl hu
  rw [show i=366 by omega]
  exact hi12_276item129

theorem hiLevel12_367 : Span9 highLayer12 367 368 := by
  intro i hl hu
  rw [show i=367 by omega]
  exact hi12_276item130

theorem hiLevel12_368 : Span9 highLayer12 368 369 := by
  intro i hl hu
  rw [show i=368 by omega]
  exact hi12_276item131

theorem hiLevel12_369 : Span9 highLayer12 369 370 := by
  intro i hl hu
  rw [show i=369 by omega]
  exact hi12_276item132

theorem hiLevel12_370 : Span9 highLayer12 370 371 := by
  intro i hl hu
  rw [show i=370 by omega]
  exact hi12_276item133

theorem hiLevel12_371 : Span9 highLayer12 371 372 := by
  intro i hl hu
  rw [show i=371 by omega]
  exact hi12_276item134

theorem hiLevel12_372 : Span9 highLayer12 372 373 := by
  intro i hl hu
  rw [show i=372 by omega]
  exact hi12_276item135

theorem hiLevel12_373 : Span9 highLayer12 373 374 := by
  intro i hl hu
  rw [show i=373 by omega]
  exact hi12_276item136

theorem hiLevel12_374 : Span9 highLayer12 374 375 := by
  intro i hl hu
  rw [show i=374 by omega]
  exact hi12_276item137

theorem hiLevel12_375 : Span9 highLayer12 375 376 := by
  intro i hl hu
  rw [show i=375 by omega]
  exact hi12_276item138

theorem hiLevel12_376 : Span9 highLayer12 376 377 :=
  spanHigh12 376 386 (by decide +kernel)
  (span_join9 (testHigh12 376) 0 47 386
    (span_checked9 (testHigh12 376) 0 47 hi12_276item139)
    (span_join9 (testHigh12 376) 47 48 386
    (spanHighOfBlock12 376 47 193 11906 (by decide +kernel)
    (span_join9 (yBlock12 376 193) 0 5888 11906
    (span_join9 (yBlock12 376 193) 0 2816 5888
    (span_join9 (yBlock12 376 193) 0 1280 2816
    (span_join9 (yBlock12 376 193) 0 512 1280
    (span_join9 (yBlock12 376 193) 0 256 512
    (span_checked9 (yBlock12 376 193) 0 256 hi12_276item140)
    (span_checked9 (yBlock12 376 193) 256 256 hi12_276item141))
    (span_join9 (yBlock12 376 193) 512 768 1280
    (span_checked9 (yBlock12 376 193) 512 256 hi12_276item142)
    (span_join9 (yBlock12 376 193) 768 1024 1280
    (span_checked9 (yBlock12 376 193) 768 256 hi12_276item143)
    (span_checked9 (yBlock12 376 193) 1024 256 hi12_276item144))))
    (span_join9 (yBlock12 376 193) 1280 2048 2816
    (span_join9 (yBlock12 376 193) 1280 1536 2048
    (span_checked9 (yBlock12 376 193) 1280 256 hi12_276item145)
    (span_join9 (yBlock12 376 193) 1536 1792 2048
    (span_checked9 (yBlock12 376 193) 1536 256 hi12_276item146)
    (span_checked9 (yBlock12 376 193) 1792 256 hi12_276item147)))
    (span_join9 (yBlock12 376 193) 2048 2304 2816
    (span_checked9 (yBlock12 376 193) 2048 256 hi12_276item148)
    (span_join9 (yBlock12 376 193) 2304 2560 2816
    (span_checked9 (yBlock12 376 193) 2304 256 hi12_276item149)
    (span_checked9 (yBlock12 376 193) 2560 256 hi12_276item150)))))
    (span_join9 (yBlock12 376 193) 2816 4352 5888
    (span_join9 (yBlock12 376 193) 2816 3584 4352
    (span_join9 (yBlock12 376 193) 2816 3072 3584
    (span_checked9 (yBlock12 376 193) 2816 256 hi12_276item151)
    (span_join9 (yBlock12 376 193) 3072 3328 3584
    (span_checked9 (yBlock12 376 193) 3072 256 hi12_276item152)
    (span_checked9 (yBlock12 376 193) 3328 256 hi12_276item153)))
    (span_join9 (yBlock12 376 193) 3584 3840 4352
    (span_checked9 (yBlock12 376 193) 3584 256 hi12_276item154)
    (span_join9 (yBlock12 376 193) 3840 4096 4352
    (span_checked9 (yBlock12 376 193) 3840 256 hi12_276item155)
    (span_checked9 (yBlock12 376 193) 4096 256 hi12_276item156))))
    (span_join9 (yBlock12 376 193) 4352 5120 5888
    (span_join9 (yBlock12 376 193) 4352 4608 5120
    (span_checked9 (yBlock12 376 193) 4352 256 hi12_276item157)
    (span_join9 (yBlock12 376 193) 4608 4864 5120
    (span_checked9 (yBlock12 376 193) 4608 256 hi12_276item158)
    (span_checked9 (yBlock12 376 193) 4864 256 hi12_276item159)))
    (span_join9 (yBlock12 376 193) 5120 5376 5888
    (span_checked9 (yBlock12 376 193) 5120 256 hi12_276item160)
    (span_join9 (yBlock12 376 193) 5376 5632 5888
    (span_checked9 (yBlock12 376 193) 5376 256 hi12_276item161)
    (span_checked9 (yBlock12 376 193) 5632 256 hi12_276item162))))))
    (span_join9 (yBlock12 376 193) 5888 8960 11906
    (span_join9 (yBlock12 376 193) 5888 7424 8960
    (span_join9 (yBlock12 376 193) 5888 6656 7424
    (span_join9 (yBlock12 376 193) 5888 6144 6656
    (span_checked9 (yBlock12 376 193) 5888 256 hi12_276item163)
    (span_join9 (yBlock12 376 193) 6144 6400 6656
    (span_checked9 (yBlock12 376 193) 6144 256 hi12_276item164)
    (span_checked9 (yBlock12 376 193) 6400 256 hi12_276item165)))
    (span_join9 (yBlock12 376 193) 6656 6912 7424
    (span_checked9 (yBlock12 376 193) 6656 256 hi12_276item166)
    (span_join9 (yBlock12 376 193) 6912 7168 7424
    (span_checked9 (yBlock12 376 193) 6912 256 hi12_276item167)
    (span_checked9 (yBlock12 376 193) 7168 256 hi12_276item168))))
    (span_join9 (yBlock12 376 193) 7424 8192 8960
    (span_join9 (yBlock12 376 193) 7424 7680 8192
    (span_checked9 (yBlock12 376 193) 7424 256 hi12_276item169)
    (span_join9 (yBlock12 376 193) 7680 7936 8192
    (span_checked9 (yBlock12 376 193) 7680 256 hi12_276item170)
    (span_checked9 (yBlock12 376 193) 7936 256 hi12_276item171)))
    (span_join9 (yBlock12 376 193) 8192 8448 8960
    (span_checked9 (yBlock12 376 193) 8192 256 hi12_276item172)
    (span_join9 (yBlock12 376 193) 8448 8704 8960
    (span_checked9 (yBlock12 376 193) 8448 256 hi12_276item173)
    (span_checked9 (yBlock12 376 193) 8704 256 hi12_276item174)))))
    (span_join9 (yBlock12 376 193) 8960 10496 11906
    (span_join9 (yBlock12 376 193) 8960 9728 10496
    (span_join9 (yBlock12 376 193) 8960 9216 9728
    (span_checked9 (yBlock12 376 193) 8960 256 hi12_276item175)
    (span_join9 (yBlock12 376 193) 9216 9472 9728
    (span_checked9 (yBlock12 376 193) 9216 256 hi12_276item176)
    (span_checked9 (yBlock12 376 193) 9472 256 hi12_276item177)))
    (span_join9 (yBlock12 376 193) 9728 9984 10496
    (span_checked9 (yBlock12 376 193) 9728 256 hi12_276item178)
    (span_join9 (yBlock12 376 193) 9984 10240 10496
    (span_checked9 (yBlock12 376 193) 9984 256 hi12_276item179)
    (span_checked9 (yBlock12 376 193) 10240 256 hi12_276item180))))
    (span_join9 (yBlock12 376 193) 10496 11264 11906
    (span_join9 (yBlock12 376 193) 10496 10752 11264
    (span_checked9 (yBlock12 376 193) 10496 256 hi12_276item181)
    (span_join9 (yBlock12 376 193) 10752 11008 11264
    (span_checked9 (yBlock12 376 193) 10752 256 hi12_276item182)
    (span_checked9 (yBlock12 376 193) 11008 256 hi12_276item183)))
    (span_join9 (yBlock12 376 193) 11264 11520 11906
    (span_checked9 (yBlock12 376 193) 11264 256 hi12_276item184)
    (span_join9 (yBlock12 376 193) 11520 11776 11906
    (span_checked9 (yBlock12 376 193) 11520 256 hi12_276item185)
    (span_checked9 (yBlock12 376 193) 11776 130 hi12_276item186))))))))
    (span_checked9 (testHigh12 376) 48 338 hi12_276item187)))

theorem hiLevel12_377 : Span9 highLayer12 377 378 := by
  intro i hl hu
  rw [show i=377 by omega]
  exact hi12_276item188

theorem hiLevel12_378 : Span9 highLayer12 378 379 := by
  intro i hl hu
  rw [show i=378 by omega]
  exact hi12_276item189

theorem hiLevel12_379 : Span9 highLayer12 379 380 := by
  intro i hl hu
  rw [show i=379 by omega]
  exact hi12_276item190

theorem hiLevel12_380 : Span9 highLayer12 380 381 := by
  intro i hl hu
  rw [show i=380 by omega]
  exact hi12_276item191

theorem hiLevel12_381 : Span9 highLayer12 381 382 := by
  intro i hl hu
  rw [show i=381 by omega]
  exact hi12_276item192

theorem hiLevel12_382 : Span9 highLayer12 382 383 := by
  intro i hl hu
  rw [show i=382 by omega]
  exact hi12_276item193

theorem hiLevel12_383 : Span9 highLayer12 383 384 := by
  intro i hl hu
  rw [show i=383 by omega]
  exact hi12_276item194

theorem hiLevel12_384 : Span9 highLayer12 384 385 := by
  intro i hl hu
  rw [show i=384 by omega]
  exact hi12_276item195

theorem hiLevel12_385 : Span9 highLayer12 385 386 := by
  intro i hl hu
  rw [show i=385 by omega]
  exact hi12_276item196

theorem hiLevel12_386 : Span9 highLayer12 386 387 := by
  intro i hl hu
  rw [show i=386 by omega]
  exact hi12_276item197

theorem hiLevel12_387 : Span9 highLayer12 387 388 := by
  intro i hl hu
  rw [show i=387 by omega]
  exact hi12_276item198

theorem hiLevel12_388 : Span9 highLayer12 388 389 := by
  intro i hl hu
  rw [show i=388 by omega]
  exact hi12_276item199

theorem hiLevel12_389 : Span9 highLayer12 389 390 := by
  intro i hl hu
  rw [show i=389 by omega]
  exact hi12_276item200

theorem hiLevel12_390 : Span9 highLayer12 390 391 := by
  intro i hl hu
  rw [show i=390 by omega]
  exact hi12_276item201

theorem hiLevel12_391 : Span9 highLayer12 391 392 := by
  intro i hl hu
  rw [show i=391 by omega]
  exact hi12_276item202

theorem hiLevel12_392 : Span9 highLayer12 392 393 := by
  intro i hl hu
  rw [show i=392 by omega]
  exact hi12_276item203

theorem hiLevel12_393 : Span9 highLayer12 393 394 := by
  intro i hl hu
  rw [show i=393 by omega]
  exact hi12_276item204

theorem hiLevel12_394 : Span9 highLayer12 394 395 := by
  intro i hl hu
  rw [show i=394 by omega]
  exact hi12_276item205

theorem hiLevel12_395 : Span9 highLayer12 395 396 := by
  intro i hl hu
  rw [show i=395 by omega]
  exact hi12_276item206

theorem hiLevel12_396 : Span9 highLayer12 396 397 := by
  intro i hl hu
  rw [show i=396 by omega]
  exact hi12_276item207

theorem hiLevel12_397 : Span9 highLayer12 397 398 := by
  intro i hl hu
  rw [show i=397 by omega]
  exact hi12_276item208

theorem hiLevel12_398 : Span9 highLayer12 398 399 := by
  intro i hl hu
  rw [show i=398 by omega]
  exact hi12_276item209

theorem hiLevel12_399 : Span9 highLayer12 399 400 := by
  intro i hl hu
  rw [show i=399 by omega]
  exact hi12_276item210

theorem hiLevel12_400 : Span9 highLayer12 400 401 := by
  intro i hl hu
  rw [show i=400 by omega]
  exact hi12_276item211

theorem hiLevel12_401 : Span9 highLayer12 401 402 := by
  intro i hl hu
  rw [show i=401 by omega]
  exact hi12_276item212

theorem hiLevel12_402 : Span9 highLayer12 402 403 := by
  intro i hl hu
  rw [show i=402 by omega]
  exact hi12_276item213

theorem hiLevel12_403 : Span9 highLayer12 403 404 := by
  intro i hl hu
  rw [show i=403 by omega]
  exact hi12_276item214

theorem hiLevel12_404 : Span9 highLayer12 404 405 := by
  intro i hl hu
  rw [show i=404 by omega]
  exact hi12_276item215

theorem hiLevel12_405 : Span9 highLayer12 405 406 := by
  intro i hl hu
  rw [show i=405 by omega]
  exact hi12_276item216

theorem hiLevel12_406 : Span9 highLayer12 406 407 := by
  intro i hl hu
  rw [show i=406 by omega]
  exact hi12_276item217

theorem hiLevel12_407 : Span9 highLayer12 407 408 := by
  intro i hl hu
  rw [show i=407 by omega]
  exact hi12_276item218

theorem hiLevel12_408 : Span9 highLayer12 408 409 := by
  intro i hl hu
  rw [show i=408 by omega]
  exact hi12_276item219

theorem hiLevel12_409 : Span9 highLayer12 409 410 := by
  intro i hl hu
  rw [show i=409 by omega]
  exact hi12_276item220

theorem hiLevel12_410 : Span9 highLayer12 410 411 := by
  intro i hl hu
  rw [show i=410 by omega]
  exact hi12_276item221

theorem hiLevel12_411 : Span9 highLayer12 411 412 := by
  intro i hl hu
  rw [show i=411 by omega]
  exact hi12_276item222

theorem hiLevel12_412 : Span9 highLayer12 412 413 := by
  intro i hl hu
  rw [show i=412 by omega]
  exact hi12_276item223

theorem hiLevel12_413 : Span9 highLayer12 413 414 := by
  intro i hl hu
  rw [show i=413 by omega]
  exact hi12_276item224

theorem hiLevel12_414 : Span9 highLayer12 414 415 := by
  intro i hl hu
  rw [show i=414 by omega]
  exact hi12_276item225

theorem hiLevel12_415 : Span9 highLayer12 415 416 := by
  intro i hl hu
  rw [show i=415 by omega]
  exact hi12_415item0

theorem hiLevel12_416 : Span9 highLayer12 416 417 := by
  intro i hl hu
  rw [show i=416 by omega]
  exact hi12_415item1

theorem hiLevel12_417 : Span9 highLayer12 417 418 := by
  intro i hl hu
  rw [show i=417 by omega]
  exact hi12_415item2

theorem hiLevel12_418 : Span9 highLayer12 418 419 := by
  intro i hl hu
  rw [show i=418 by omega]
  exact hi12_415item3

theorem hiLevel12_419 : Span9 highLayer12 419 420 := by
  intro i hl hu
  rw [show i=419 by omega]
  exact hi12_415item4

theorem hiLevel12_420 : Span9 highLayer12 420 421 := by
  intro i hl hu
  rw [show i=420 by omega]
  exact hi12_415item5

theorem hiLevel12_421 : Span9 highLayer12 421 422 := by
  intro i hl hu
  rw [show i=421 by omega]
  exact hi12_415item6

theorem hiLevel12_422 : Span9 highLayer12 422 423 := by
  intro i hl hu
  rw [show i=422 by omega]
  exact hi12_415item7

theorem hiLevel12_423 : Span9 highLayer12 423 424 := by
  intro i hl hu
  rw [show i=423 by omega]
  exact hi12_415item8

theorem hiLevel12_424 : Span9 highLayer12 424 425 := by
  intro i hl hu
  rw [show i=424 by omega]
  exact hi12_415item9

theorem hiLevel12_425 : Span9 highLayer12 425 426 := by
  intro i hl hu
  rw [show i=425 by omega]
  exact hi12_415item10

theorem hiLevel12_426 : Span9 highLayer12 426 427 := by
  intro i hl hu
  rw [show i=426 by omega]
  exact hi12_415item11

theorem hiLevel12_427 : Span9 highLayer12 427 428 := by
  intro i hl hu
  rw [show i=427 by omega]
  exact hi12_415item12

theorem hiLevel12_428 : Span9 highLayer12 428 429 := by
  intro i hl hu
  rw [show i=428 by omega]
  exact hi12_415item13

theorem hiLevel12_429 : Span9 highLayer12 429 430 := by
  intro i hl hu
  rw [show i=429 by omega]
  exact hi12_415item14

theorem hiLevel12_430 : Span9 highLayer12 430 431 := by
  intro i hl hu
  rw [show i=430 by omega]
  exact hi12_415item15

theorem hiLevel12_431 : Span9 highLayer12 431 432 := by
  intro i hl hu
  rw [show i=431 by omega]
  exact hi12_415item16

theorem hiLevel12_432 : Span9 highLayer12 432 433 := by
  intro i hl hu
  rw [show i=432 by omega]
  exact hi12_415item17

theorem hiLevel12_433 : Span9 highLayer12 433 434 := by
  intro i hl hu
  rw [show i=433 by omega]
  exact hi12_415item18

theorem hiLevel12_434 : Span9 highLayer12 434 435 := by
  intro i hl hu
  rw [show i=434 by omega]
  exact hi12_415item19

theorem hiLevel12_435 : Span9 highLayer12 435 436 := by
  intro i hl hu
  rw [show i=435 by omega]
  exact hi12_415item20

theorem hiLevel12_436 : Span9 highLayer12 436 437 := by
  intro i hl hu
  rw [show i=436 by omega]
  exact hi12_415item21

theorem hiLevel12_437 : Span9 highLayer12 437 438 := by
  intro i hl hu
  rw [show i=437 by omega]
  exact hi12_415item22

theorem hiLevel12_438 : Span9 highLayer12 438 439 := by
  intro i hl hu
  rw [show i=438 by omega]
  exact hi12_415item23

theorem hiLevel12_439 : Span9 highLayer12 439 440 := by
  intro i hl hu
  rw [show i=439 by omega]
  exact hi12_415item24

theorem hiLevel12_440 : Span9 highLayer12 440 441 := by
  intro i hl hu
  rw [show i=440 by omega]
  exact hi12_415item25

theorem hiLevel12_441 : Span9 highLayer12 441 442 := by
  intro i hl hu
  rw [show i=441 by omega]
  exact hi12_415item26

theorem hiLevel12_442 : Span9 highLayer12 442 443 := by
  intro i hl hu
  rw [show i=442 by omega]
  exact hi12_415item27

theorem hiLevel12_443 : Span9 highLayer12 443 444 := by
  intro i hl hu
  rw [show i=443 by omega]
  exact hi12_415item28

theorem hiLevel12_444 : Span9 highLayer12 444 445 := by
  intro i hl hu
  rw [show i=444 by omega]
  exact hi12_415item29

theorem hiLevel12_445 : Span9 highLayer12 445 446 := by
  intro i hl hu
  rw [show i=445 by omega]
  exact hi12_415item30

theorem hiLevel12_446 : Span9 highLayer12 446 447 := by
  intro i hl hu
  rw [show i=446 by omega]
  exact hi12_415item31

theorem hiLevel12_447 : Span9 highLayer12 447 448 := by
  intro i hl hu
  rw [show i=447 by omega]
  exact hi12_415item32

theorem hiLevel12_448 : Span9 highLayer12 448 449 := by
  intro i hl hu
  rw [show i=448 by omega]
  exact hi12_415item33

theorem hiLevel12_449 : Span9 highLayer12 449 450 := by
  intro i hl hu
  rw [show i=449 by omega]
  exact hi12_415item34

theorem hiLevel12_450 : Span9 highLayer12 450 451 := by
  intro i hl hu
  rw [show i=450 by omega]
  exact hi12_415item35

theorem hiLevel12_451 : Span9 highLayer12 451 452 := by
  intro i hl hu
  rw [show i=451 by omega]
  exact hi12_415item36

theorem hiLevel12_452 : Span9 highLayer12 452 453 := by
  intro i hl hu
  rw [show i=452 by omega]
  exact hi12_415item37

theorem hiLevel12_453 : Span9 highLayer12 453 454 := by
  intro i hl hu
  rw [show i=453 by omega]
  exact hi12_415item38

theorem hiLevel12_454 : Span9 highLayer12 454 455 := by
  intro i hl hu
  rw [show i=454 by omega]
  exact hi12_415item39

theorem hiLevel12_455 : Span9 highLayer12 455 456 := by
  intro i hl hu
  rw [show i=455 by omega]
  exact hi12_415item40

theorem hiLevel12_456 : Span9 highLayer12 456 457 := by
  intro i hl hu
  rw [show i=456 by omega]
  exact hi12_415item41

theorem hiLevel12_457 : Span9 highLayer12 457 458 := by
  intro i hl hu
  rw [show i=457 by omega]
  exact hi12_415item42

theorem hiLevel12_458 : Span9 highLayer12 458 459 := by
  intro i hl hu
  rw [show i=458 by omega]
  exact hi12_415item43

theorem hiLevel12_459 : Span9 highLayer12 459 460 := by
  intro i hl hu
  rw [show i=459 by omega]
  exact hi12_415item44

theorem hiLevel12_460 : Span9 highLayer12 460 461 := by
  intro i hl hu
  rw [show i=460 by omega]
  exact hi12_415item45

theorem hiLevel12_461 : Span9 highLayer12 461 462 := by
  intro i hl hu
  rw [show i=461 by omega]
  exact hi12_415item46

theorem hiLevel12_462 : Span9 highLayer12 462 463 := by
  intro i hl hu
  rw [show i=462 by omega]
  exact hi12_415item47

theorem hiLevel12_463 : Span9 highLayer12 463 464 := by
  intro i hl hu
  rw [show i=463 by omega]
  exact hi12_415item48

theorem hiLevel12_464 : Span9 highLayer12 464 465 := by
  intro i hl hu
  rw [show i=464 by omega]
  exact hi12_415item49

theorem hiLevel12_465 : Span9 highLayer12 465 466 := by
  intro i hl hu
  rw [show i=465 by omega]
  exact hi12_415item50

theorem hiLevel12_466 : Span9 highLayer12 466 467 := by
  intro i hl hu
  rw [show i=466 by omega]
  exact hi12_415item51

theorem hiLevel12_467 : Span9 highLayer12 467 468 := by
  intro i hl hu
  rw [show i=467 by omega]
  exact hi12_415item52

theorem hiLevel12_468 : Span9 highLayer12 468 469 := by
  intro i hl hu
  rw [show i=468 by omega]
  exact hi12_415item53

theorem hiLevel12_469 : Span9 highLayer12 469 470 := by
  intro i hl hu
  rw [show i=469 by omega]
  exact hi12_415item54

theorem hiLevel12_470 : Span9 highLayer12 470 471 := by
  intro i hl hu
  rw [show i=470 by omega]
  exact hi12_415item55

theorem hiLevel12_471 : Span9 highLayer12 471 472 := by
  intro i hl hu
  rw [show i=471 by omega]
  exact hi12_415item56

theorem hiLevel12_472 : Span9 highLayer12 472 473 := by
  intro i hl hu
  rw [show i=472 by omega]
  exact hi12_415item57

theorem hiLevel12_473 : Span9 highLayer12 473 474 := by
  intro i hl hu
  rw [show i=473 by omega]
  exact hi12_415item58

theorem hiLevel12_474 : Span9 highLayer12 474 475 := by
  intro i hl hu
  rw [show i=474 by omega]
  exact hi12_415item59

theorem hiLevel12_475 : Span9 highLayer12 475 476 := by
  intro i hl hu
  rw [show i=475 by omega]
  exact hi12_415item60

theorem hiLevel12_476 : Span9 highLayer12 476 477 := by
  intro i hl hu
  rw [show i=476 by omega]
  exact hi12_415item61

theorem hiLevel12_477 : Span9 highLayer12 477 478 := by
  intro i hl hu
  rw [show i=477 by omega]
  exact hi12_415item62

theorem hiLevel12_478 : Span9 highLayer12 478 479 := by
  intro i hl hu
  rw [show i=478 by omega]
  exact hi12_415item63

theorem hiLevel12_479 : Span9 highLayer12 479 480 := by
  intro i hl hu
  rw [show i=479 by omega]
  exact hi12_415item64

theorem hiLevel12_480 : Span9 highLayer12 480 481 := by
  intro i hl hu
  rw [show i=480 by omega]
  exact hi12_415item65

theorem hiLevel12_481 : Span9 highLayer12 481 482 := by
  intro i hl hu
  rw [show i=481 by omega]
  exact hi12_415item66

theorem hiLevel12_482 : Span9 highLayer12 482 483 := by
  intro i hl hu
  rw [show i=482 by omega]
  exact hi12_415item67

theorem hiLevel12_483 : Span9 highLayer12 483 484 := by
  intro i hl hu
  rw [show i=483 by omega]
  exact hi12_415item68

theorem hiLevel12_484 : Span9 highLayer12 484 485 := by
  intro i hl hu
  rw [show i=484 by omega]
  exact hi12_415item69

theorem hiLevel12_485 : Span9 highLayer12 485 486 := by
  intro i hl hu
  rw [show i=485 by omega]
  exact hi12_415item70

theorem hiLevel12_486 : Span9 highLayer12 486 487 := by
  intro i hl hu
  rw [show i=486 by omega]
  exact hi12_415item71

theorem hiLevel12_487 : Span9 highLayer12 487 488 := by
  intro i hl hu
  rw [show i=487 by omega]
  exact hi12_415item72

theorem hiLevel12_488 : Span9 highLayer12 488 489 := by
  intro i hl hu
  rw [show i=488 by omega]
  exact hi12_415item73

theorem hiLevel12_489 : Span9 highLayer12 489 490 := by
  intro i hl hu
  rw [show i=489 by omega]
  exact hi12_415item74

theorem hiLevel12_490 : Span9 highLayer12 490 491 := by
  intro i hl hu
  rw [show i=490 by omega]
  exact hi12_415item75

theorem hiLevel12_491 : Span9 highLayer12 491 492 := by
  intro i hl hu
  rw [show i=491 by omega]
  exact hi12_415item76

theorem hiLevel12_492 : Span9 highLayer12 492 493 := by
  intro i hl hu
  rw [show i=492 by omega]
  exact hi12_415item77

theorem hiLevel12_493 : Span9 highLayer12 493 494 := by
  intro i hl hu
  rw [show i=493 by omega]
  exact hi12_415item78

theorem hiLevel12_494 : Span9 highLayer12 494 495 := by
  intro i hl hu
  rw [show i=494 by omega]
  exact hi12_415item79

theorem hiLevel12_495 : Span9 highLayer12 495 496 := by
  intro i hl hu
  rw [show i=495 by omega]
  exact hi12_415item80

theorem hiLevel12_496 : Span9 highLayer12 496 497 := by
  intro i hl hu
  rw [show i=496 by omega]
  exact hi12_415item81

theorem hiLevel12_497 : Span9 highLayer12 497 498 := by
  intro i hl hu
  rw [show i=497 by omega]
  exact hi12_415item82

theorem hiLevel12_498 : Span9 highLayer12 498 499 := by
  intro i hl hu
  rw [show i=498 by omega]
  exact hi12_415item83

theorem hiLevel12_499 : Span9 highLayer12 499 500 := by
  intro i hl hu
  rw [show i=499 by omega]
  exact hi12_415item84

theorem hiLevel12_500 : Span9 highLayer12 500 501 := by
  intro i hl hu
  rw [show i=500 by omega]
  exact hi12_415item85

theorem hiLevel12_501 : Span9 highLayer12 501 502 := by
  intro i hl hu
  rw [show i=501 by omega]
  exact hi12_415item86

theorem hiLevel12_502 : Span9 highLayer12 502 503 := by
  intro i hl hu
  rw [show i=502 by omega]
  exact hi12_415item87

theorem hiLevel12_503 : Span9 highLayer12 503 504 := by
  intro i hl hu
  rw [show i=503 by omega]
  exact hi12_415item88

theorem hiLevel12_504 : Span9 highLayer12 504 505 := by
  intro i hl hu
  rw [show i=504 by omega]
  exact hi12_415item89

theorem hiLevel12_505 : Span9 highLayer12 505 506 := by
  intro i hl hu
  rw [show i=505 by omega]
  exact hi12_415item90

theorem hiLevel12_506 : Span9 highLayer12 506 507 := by
  intro i hl hu
  rw [show i=506 by omega]
  exact hi12_415item91

theorem hiLevel12_507 : Span9 highLayer12 507 508 := by
  intro i hl hu
  rw [show i=507 by omega]
  exact hi12_415item92

theorem hiLevel12_508 : Span9 highLayer12 508 509 := by
  intro i hl hu
  rw [show i=508 by omega]
  exact hi12_415item93

theorem hiLevel12_509 : Span9 highLayer12 509 510 := by
  intro i hl hu
  rw [show i=509 by omega]
  exact hi12_415item94

theorem hiLevel12_510 : Span9 highLayer12 510 511 := by
  intro i hl hu
  rw [show i=510 by omega]
  exact hi12_415item95

theorem hiLevel12_511 : Span9 highLayer12 511 512 := by
  intro i hl hu
  rw [show i=511 by omega]
  exact hi12_415item96

theorem hiLevel12_512 : Span9 highLayer12 512 513 := by
  intro i hl hu
  rw [show i=512 by omega]
  exact hi12_415item97

theorem hiLevel12_513 : Span9 highLayer12 513 514 := by
  intro i hl hu
  rw [show i=513 by omega]
  exact hi12_415item98

theorem hiLevel12_514 : Span9 highLayer12 514 515 := by
  intro i hl hu
  rw [show i=514 by omega]
  exact hi12_415item99

theorem hiLevel12_515 : Span9 highLayer12 515 516 := by
  intro i hl hu
  rw [show i=515 by omega]
  exact hi12_415item100

theorem hiLevel12_516 : Span9 highLayer12 516 517 := by
  intro i hl hu
  rw [show i=516 by omega]
  exact hi12_415item101

theorem hiLevel12_517 : Span9 highLayer12 517 518 := by
  intro i hl hu
  rw [show i=517 by omega]
  exact hi12_415item102

theorem hiLevel12_518 : Span9 highLayer12 518 519 := by
  intro i hl hu
  rw [show i=518 by omega]
  exact hi12_415item103

theorem hiLevel12_519 : Span9 highLayer12 519 520 := by
  intro i hl hu
  rw [show i=519 by omega]
  exact hi12_415item104

theorem hiLevel12_520 : Span9 highLayer12 520 521 := by
  intro i hl hu
  rw [show i=520 by omega]
  exact hi12_415item105

theorem hiLevel12_521 : Span9 highLayer12 521 522 := by
  intro i hl hu
  rw [show i=521 by omega]
  exact hi12_415item106

theorem hiLevel12_522 : Span9 highLayer12 522 523 := by
  intro i hl hu
  rw [show i=522 by omega]
  exact hi12_415item107

theorem hiLevel12_523 : Span9 highLayer12 523 524 := by
  intro i hl hu
  rw [show i=523 by omega]
  exact hi12_415item108

theorem hiLevel12_524 : Span9 highLayer12 524 525 := by
  intro i hl hu
  rw [show i=524 by omega]
  exact hi12_415item109

theorem hiLevel12_525 : Span9 highLayer12 525 526 := by
  intro i hl hu
  rw [show i=525 by omega]
  exact hi12_415item110

theorem hiLevel12_526 : Span9 highLayer12 526 527 := by
  intro i hl hu
  rw [show i=526 by omega]
  exact hi12_415item111

theorem hiLevel12_527 : Span9 highLayer12 527 528 := by
  intro i hl hu
  rw [show i=527 by omega]
  exact hi12_415item112

theorem hiLevel12_528 : Span9 highLayer12 528 529 := by
  intro i hl hu
  rw [show i=528 by omega]
  exact hi12_415item113

theorem hiLevel12_529 : Span9 highLayer12 529 530 := by
  intro i hl hu
  rw [show i=529 by omega]
  exact hi12_415item114

theorem hiLevel12_530 : Span9 highLayer12 530 531 := by
  intro i hl hu
  rw [show i=530 by omega]
  exact hi12_415item115

theorem hiLevel12_531 : Span9 highLayer12 531 532 := by
  intro i hl hu
  rw [show i=531 by omega]
  exact hi12_415item116

theorem hiLevel12_532 : Span9 highLayer12 532 533 := by
  intro i hl hu
  rw [show i=532 by omega]
  exact hi12_415item117

theorem hiLevel12_533 : Span9 highLayer12 533 534 := by
  intro i hl hu
  rw [show i=533 by omega]
  exact hi12_415item118

theorem hiLevel12_534 : Span9 highLayer12 534 535 := by
  intro i hl hu
  rw [show i=534 by omega]
  exact hi12_415item119

theorem hiLevel12_535 : Span9 highLayer12 535 536 := by
  intro i hl hu
  rw [show i=535 by omega]
  exact hi12_415item120

theorem hiLevel12_536 : Span9 highLayer12 536 537 := by
  intro i hl hu
  rw [show i=536 by omega]
  exact hi12_415item121

theorem hiLevel12_537 : Span9 highLayer12 537 538 := by
  intro i hl hu
  rw [show i=537 by omega]
  exact hi12_415item122

theorem hiLevel12_538 : Span9 highLayer12 538 539 := by
  intro i hl hu
  rw [show i=538 by omega]
  exact hi12_415item123

theorem hiLevel12_539 : Span9 highLayer12 539 540 := by
  intro i hl hu
  rw [show i=539 by omega]
  exact hi12_415item124

theorem hiLevel12_540 : Span9 highLayer12 540 541 := by
  intro i hl hu
  rw [show i=540 by omega]
  exact hi12_415item125

theorem hiLevel12_541 : Span9 highLayer12 541 542 := by
  intro i hl hu
  rw [show i=541 by omega]
  exact hi12_415item126

theorem hiLevel12_542 : Span9 highLayer12 542 543 := by
  intro i hl hu
  rw [show i=542 by omega]
  exact hi12_415item127

theorem hiLevel12_543 : Span9 highLayer12 543 544 := by
  intro i hl hu
  rw [show i=543 by omega]
  exact hi12_415item128

theorem hiLevel12_544 : Span9 highLayer12 544 545 := by
  intro i hl hu
  rw [show i=544 by omega]
  exact hi12_415item129

theorem hiLevel12_545 : Span9 highLayer12 545 546 := by
  intro i hl hu
  rw [show i=545 by omega]
  exact hi12_415item130

theorem hiLevel12_546 : Span9 highLayer12 546 547 := by
  intro i hl hu
  rw [show i=546 by omega]
  exact hi12_415item131

theorem hiLevel12_547 : Span9 highLayer12 547 548 := by
  intro i hl hu
  rw [show i=547 by omega]
  exact hi12_415item132

theorem hiLevel12_548 : Span9 highLayer12 548 549 := by
  intro i hl hu
  rw [show i=548 by omega]
  exact hi12_415item133

theorem hiLevel12_549 : Span9 highLayer12 549 550 := by
  intro i hl hu
  rw [show i=549 by omega]
  exact hi12_415item134

theorem hiLevel12_550 : Span9 highLayer12 550 551 := by
  intro i hl hu
  rw [show i=550 by omega]
  exact hi12_415item135

theorem hiLevel12_551 : Span9 highLayer12 551 552 := by
  intro i hl hu
  rw [show i=551 by omega]
  exact hi12_415item136

theorem hiLevel12_552 : Span9 highLayer12 552 553 := by
  intro i hl hu
  rw [show i=552 by omega]
  exact hi12_415item137

theorem hiLevel12_553 : Span9 highLayer12 553 554 := by
  intro i hl hu
  rw [show i=553 by omega]
  exact hi12_415item138

theorem hiLevel12_554 : Span9 highLayer12 554 555 := by
  intro i hl hu
  rw [show i=554 by omega]
  exact hi12_415item139

theorem hiLevel12_555 : Span9 highLayer12 555 556 := by
  intro i hl hu
  rw [show i=555 by omega]
  exact hi12_415item140

theorem hiLevel12_556 : Span9 highLayer12 556 557 := by
  intro i hl hu
  rw [show i=556 by omega]
  exact hi12_415item141

theorem hiLevel12_557 : Span9 highLayer12 557 558 := by
  intro i hl hu
  rw [show i=557 by omega]
  exact hi12_415item142

theorem hiLevel12_558 : Span9 highLayer12 558 559 := by
  intro i hl hu
  rw [show i=558 by omega]
  exact hi12_415item143

theorem hiLevel12_559 : Span9 highLayer12 559 560 := by
  intro i hl hu
  rw [show i=559 by omega]
  exact hi12_415item144

theorem hiLevel12_560 : Span9 highLayer12 560 561 := by
  intro i hl hu
  rw [show i=560 by omega]
  exact hi12_415item145

theorem hiLevel12_561 : Span9 highLayer12 561 562 := by
  intro i hl hu
  rw [show i=561 by omega]
  exact hi12_415item146

theorem hiLevel12_562 : Span9 highLayer12 562 563 := by
  intro i hl hu
  rw [show i=562 by omega]
  exact hi12_415item147

theorem hiLevel12_563 : Span9 highLayer12 563 564 := by
  intro i hl hu
  rw [show i=563 by omega]
  exact hi12_415item148

theorem hiLevel12_564 : Span9 highLayer12 564 565 := by
  intro i hl hu
  rw [show i=564 by omega]
  exact hi12_415item149

theorem hiLevel12_565 : Span9 highLayer12 565 566 := by
  intro i hl hu
  rw [show i=565 by omega]
  exact hi12_415item150

theorem hiLevel12_566 : Span9 highLayer12 566 567 := by
  intro i hl hu
  rw [show i=566 by omega]
  exact hi12_415item151

theorem hiLevel12_567 : Span9 highLayer12 567 568 := by
  intro i hl hu
  rw [show i=567 by omega]
  exact hi12_415item152

theorem hiLevel12_568 : Span9 highLayer12 568 569 := by
  intro i hl hu
  rw [show i=568 by omega]
  exact hi12_415item153

theorem hiLevel12_569 : Span9 highLayer12 569 570 := by
  intro i hl hu
  rw [show i=569 by omega]
  exact hi12_415item154

theorem hiLevel12_570 : Span9 highLayer12 570 571 := by
  intro i hl hu
  rw [show i=570 by omega]
  exact hi12_415item155

theorem hiLevel12_571 : Span9 highLayer12 571 572 := by
  intro i hl hu
  rw [show i=571 by omega]
  exact hi12_415item156

theorem hiLevel12_572 : Span9 highLayer12 572 573 := by
  intro i hl hu
  rw [show i=572 by omega]
  exact hi12_415item157

theorem hiLevel12_573 : Span9 highLayer12 573 574 := by
  intro i hl hu
  rw [show i=573 by omega]
  exact hi12_415item158

theorem hiLevel12_574 : Span9 highLayer12 574 575 := by
  intro i hl hu
  rw [show i=574 by omega]
  exact hi12_415item159

theorem hiLevel12_575 : Span9 highLayer12 575 576 := by
  intro i hl hu
  rw [show i=575 by omega]
  exact hi12_415item160

theorem hiLevel12_576 : Span9 highLayer12 576 577 := by
  intro i hl hu
  rw [show i=576 by omega]
  exact hi12_415item161

theorem hiLevel12_577 : Span9 highLayer12 577 578 := by
  intro i hl hu
  rw [show i=577 by omega]
  exact hi12_415item162

theorem hiLevel12_578 : Span9 highLayer12 578 579 := by
  intro i hl hu
  rw [show i=578 by omega]
  exact hi12_415item163

theorem hiLevel12_579 : Span9 highLayer12 579 580 := by
  intro i hl hu
  rw [show i=579 by omega]
  exact hi12_415item164

theorem hiLevel12_580 : Span9 highLayer12 580 581 := by
  intro i hl hu
  rw [show i=580 by omega]
  exact hi12_415item165

theorem hiLevel12_581 : Span9 highLayer12 581 582 := by
  intro i hl hu
  rw [show i=581 by omega]
  exact hi12_415item166

theorem hiLevel12_582 : Span9 highLayer12 582 583 := by
  intro i hl hu
  rw [show i=582 by omega]
  exact hi12_415item167

theorem hiLevel12_583 : Span9 highLayer12 583 584 := by
  intro i hl hu
  rw [show i=583 by omega]
  exact hi12_415item168

theorem hiLevel12_584 : Span9 highLayer12 584 585 := by
  intro i hl hu
  rw [show i=584 by omega]
  exact hi12_415item169

theorem hiLevel12_585 : Span9 highLayer12 585 586 := by
  intro i hl hu
  rw [show i=585 by omega]
  exact hi12_415item170

theorem hiLevel12_586 : Span9 highLayer12 586 587 := by
  intro i hl hu
  rw [show i=586 by omega]
  exact hi12_415item171

theorem hiLevel12_587 : Span9 highLayer12 587 588 := by
  intro i hl hu
  rw [show i=587 by omega]
  exact hi12_415item172

theorem hiLevel12_588 : Span9 highLayer12 588 589 := by
  intro i hl hu
  rw [show i=588 by omega]
  exact hi12_415item173

theorem hiLevel12_589 : Span9 highLayer12 589 590 := by
  intro i hl hu
  rw [show i=589 by omega]
  exact hi12_415item174

theorem hiLevel12_590 : Span9 highLayer12 590 591 := by
  intro i hl hu
  rw [show i=590 by omega]
  exact hi12_415item175

theorem hiLevel12_591 : Span9 highLayer12 591 592 := by
  intro i hl hu
  rw [show i=591 by omega]
  exact hi12_415item176

theorem hiLevel12_592 : Span9 highLayer12 592 593 := by
  intro i hl hu
  rw [show i=592 by omega]
  exact hi12_415item177

theorem hiLevel12_593 : Span9 highLayer12 593 594 := by
  intro i hl hu
  rw [show i=593 by omega]
  exact hi12_415item178

theorem hiLevel12_594 : Span9 highLayer12 594 595 := by
  intro i hl hu
  rw [show i=594 by omega]
  exact hi12_415item179

theorem hiLevel12_595 : Span9 highLayer12 595 596 := by
  intro i hl hu
  rw [show i=595 by omega]
  exact hi12_415item180

theorem hiLevel12_596 : Span9 highLayer12 596 597 := by
  intro i hl hu
  rw [show i=596 by omega]
  exact hi12_415item181

theorem hiLevel12_597 : Span9 highLayer12 597 598 := by
  intro i hl hu
  rw [show i=597 by omega]
  exact hi12_415item182

theorem hiLevel12_598 : Span9 highLayer12 598 599 := by
  intro i hl hu
  rw [show i=598 by omega]
  exact hi12_415item183

theorem hiLevel12_599 : Span9 highLayer12 599 600 := by
  intro i hl hu
  rw [show i=599 by omega]
  exact hi12_415item184

theorem hiLevel12_600 : Span9 highLayer12 600 601 := by
  intro i hl hu
  rw [show i=600 by omega]
  exact hi12_415item185

theorem hiLevel12_601 : Span9 highLayer12 601 602 := by
  intro i hl hu
  rw [show i=601 by omega]
  exact hi12_415item186

theorem hiLevel12_602 : Span9 highLayer12 602 603 := by
  intro i hl hu
  rw [show i=602 by omega]
  exact hi12_415item187

theorem hiLevel12_603 : Span9 highLayer12 603 604 := by
  intro i hl hu
  rw [show i=603 by omega]
  exact hi12_415item188

theorem hiLevel12_604 : Span9 highLayer12 604 605 := by
  intro i hl hu
  rw [show i=604 by omega]
  exact hi12_415item189

theorem hiLevel12_605 : Span9 highLayer12 605 606 := by
  intro i hl hu
  rw [show i=605 by omega]
  exact hi12_415item190

theorem hiLevel12_606 : Span9 highLayer12 606 607 := by
  intro i hl hu
  rw [show i=606 by omega]
  exact hi12_415item191

theorem hiLevel12_607 : Span9 highLayer12 607 608 := by
  intro i hl hu
  rw [show i=607 by omega]
  exact hi12_415item192

theorem hiLevel12_608 : Span9 highLayer12 608 609 := by
  intro i hl hu
  rw [show i=608 by omega]
  exact hi12_415item193

theorem hiLevel12_609 : Span9 highLayer12 609 610 := by
  intro i hl hu
  rw [show i=609 by omega]
  exact hi12_415item194

theorem hiLevel12_610 : Span9 highLayer12 610 611 := by
  intro i hl hu
  rw [show i=610 by omega]
  exact hi12_415item195

theorem hiLevel12_611 : Span9 highLayer12 611 612 := by
  intro i hl hu
  rw [show i=611 by omega]
  exact hi12_415item196

theorem hiLevel12_612 : Span9 highLayer12 612 613 := by
  intro i hl hu
  rw [show i=612 by omega]
  exact hi12_415item197

theorem hiLevel12_613 : Span9 highLayer12 613 614 := by
  intro i hl hu
  rw [show i=613 by omega]
  exact hi12_415item198

theorem hiLevel12_614 : Span9 highLayer12 614 615 := by
  intro i hl hu
  rw [show i=614 by omega]
  exact hi12_415item199

theorem hiLevel12_615 : Span9 highLayer12 615 616 := by
  intro i hl hu
  rw [show i=615 by omega]
  exact hi12_415item200

theorem hiLevel12_616 : Span9 highLayer12 616 617 := by
  intro i hl hu
  rw [show i=616 by omega]
  exact hi12_415item201

theorem hiLevel12_617 : Span9 highLayer12 617 618 := by
  intro i hl hu
  rw [show i=617 by omega]
  exact hi12_415item202


theorem lowComplete12 : Span9 layer12 13 143 :=
  (span_join9 layer12 13 78 143
    (span_join9 layer12 13 45 78
    (span_join9 layer12 13 29 45
    (span_join9 layer12 13 21 29
    (span_join9 layer12 13 17 21
    (span_join9 layer12 13 15 17
    (span_join9 layer12 13 14 15
    low12Level13
    low12Level14)
    (span_join9 layer12 15 16 17
    low12Level15
    low12Level16))
    (span_join9 layer12 17 19 21
    (span_join9 layer12 17 18 19
    low12Level17
    low12Level18)
    (span_join9 layer12 19 20 21
    low12Level19
    low12Level20)))
    (span_join9 layer12 21 25 29
    (span_join9 layer12 21 23 25
    (span_join9 layer12 21 22 23
    low12Level21
    low12Level22)
    (span_join9 layer12 23 24 25
    low12Level23
    low12Level24))
    (span_join9 layer12 25 27 29
    (span_join9 layer12 25 26 27
    low12Level25
    low12Level26)
    (span_join9 layer12 27 28 29
    low12Level27
    low12Level28))))
    (span_join9 layer12 29 37 45
    (span_join9 layer12 29 33 37
    (span_join9 layer12 29 31 33
    (span_join9 layer12 29 30 31
    low12Level29
    low12Level30)
    (span_join9 layer12 31 32 33
    low12Level31
    low12Level32))
    (span_join9 layer12 33 35 37
    (span_join9 layer12 33 34 35
    low12Level33
    low12Level34)
    (span_join9 layer12 35 36 37
    low12Level35
    low12Level36)))
    (span_join9 layer12 37 41 45
    (span_join9 layer12 37 39 41
    (span_join9 layer12 37 38 39
    low12Level37
    low12Level38)
    (span_join9 layer12 39 40 41
    low12Level39
    low12Level40))
    (span_join9 layer12 41 43 45
    (span_join9 layer12 41 42 43
    low12Level41
    low12Level42)
    (span_join9 layer12 43 44 45
    low12Level43
    low12Level44)))))
    (span_join9 layer12 45 61 78
    (span_join9 layer12 45 53 61
    (span_join9 layer12 45 49 53
    (span_join9 layer12 45 47 49
    (span_join9 layer12 45 46 47
    low12Level45
    low12Level46)
    (span_join9 layer12 47 48 49
    low12Level47
    low12Level48))
    (span_join9 layer12 49 51 53
    (span_join9 layer12 49 50 51
    low12Level49
    low12Level50)
    (span_join9 layer12 51 52 53
    low12Level51
    low12Level52)))
    (span_join9 layer12 53 57 61
    (span_join9 layer12 53 55 57
    (span_join9 layer12 53 54 55
    low12Level53
    low12Level54)
    (span_join9 layer12 55 56 57
    low12Level55
    low12Level56))
    (span_join9 layer12 57 59 61
    (span_join9 layer12 57 58 59
    low12Level57
    low12Level58)
    (span_join9 layer12 59 60 61
    low12Level59
    low12Level60))))
    (span_join9 layer12 61 69 78
    (span_join9 layer12 61 65 69
    (span_join9 layer12 61 63 65
    (span_join9 layer12 61 62 63
    low12Level61
    low12Level62)
    (span_join9 layer12 63 64 65
    low12Level63
    low12Level64))
    (span_join9 layer12 65 67 69
    (span_join9 layer12 65 66 67
    low12Level65
    low12Level66)
    (span_join9 layer12 67 68 69
    low12Level67
    low12Level68)))
    (span_join9 layer12 69 73 78
    (span_join9 layer12 69 71 73
    (span_join9 layer12 69 70 71
    low12Level69
    low12Level70)
    (span_join9 layer12 71 72 73
    low12Level71
    low12Level72))
    (span_join9 layer12 73 75 78
    (span_join9 layer12 73 74 75
    low12Level73
    low12Level74)
    (span_join9 layer12 75 76 78
    low12Level75
    (span_join9 layer12 76 77 78
    low12Level76
    low12Level77)))))))
    (span_join9 layer12 78 110 143
    (span_join9 layer12 78 94 110
    (span_join9 layer12 78 86 94
    (span_join9 layer12 78 82 86
    (span_join9 layer12 78 80 82
    (span_join9 layer12 78 79 80
    low12Level78
    low12Level79)
    (span_join9 layer12 80 81 82
    low12Level80
    low12Level81))
    (span_join9 layer12 82 84 86
    (span_join9 layer12 82 83 84
    low12Level82
    low12Level83)
    (span_join9 layer12 84 85 86
    low12Level84
    low12Level85)))
    (span_join9 layer12 86 90 94
    (span_join9 layer12 86 88 90
    (span_join9 layer12 86 87 88
    low12Level86
    low12Level87)
    (span_join9 layer12 88 89 90
    low12Level88
    low12Level89))
    (span_join9 layer12 90 92 94
    (span_join9 layer12 90 91 92
    low12Level90
    low12Level91)
    (span_join9 layer12 92 93 94
    low12Level92
    low12Level93))))
    (span_join9 layer12 94 102 110
    (span_join9 layer12 94 98 102
    (span_join9 layer12 94 96 98
    (span_join9 layer12 94 95 96
    low12Level94
    low12Level95)
    (span_join9 layer12 96 97 98
    low12Level96
    low12Level97))
    (span_join9 layer12 98 100 102
    (span_join9 layer12 98 99 100
    low12Level98
    low12Level99)
    (span_join9 layer12 100 101 102
    low12Level100
    low12Level101)))
    (span_join9 layer12 102 106 110
    (span_join9 layer12 102 104 106
    (span_join9 layer12 102 103 104
    low12Level102
    low12Level103)
    (span_join9 layer12 104 105 106
    low12Level104
    low12Level105))
    (span_join9 layer12 106 108 110
    (span_join9 layer12 106 107 108
    low12Level106
    low12Level107)
    (span_join9 layer12 108 109 110
    low12Level108
    low12Level109)))))
    (span_join9 layer12 110 126 143
    (span_join9 layer12 110 118 126
    (span_join9 layer12 110 114 118
    (span_join9 layer12 110 112 114
    (span_join9 layer12 110 111 112
    low12Level110
    low12Level111)
    (span_join9 layer12 112 113 114
    low12Level112
    low12Level113))
    (span_join9 layer12 114 116 118
    (span_join9 layer12 114 115 116
    low12Level114
    low12Level115)
    (span_join9 layer12 116 117 118
    low12Level116
    low12Level117)))
    (span_join9 layer12 118 122 126
    (span_join9 layer12 118 120 122
    (span_join9 layer12 118 119 120
    low12Level118
    low12Level119)
    (span_join9 layer12 120 121 122
    low12Level120
    low12Level121))
    (span_join9 layer12 122 124 126
    (span_join9 layer12 122 123 124
    low12Level122
    low12Level123)
    (span_join9 layer12 124 125 126
    low12Level124
    low12Level125))))
    (span_join9 layer12 126 134 143
    (span_join9 layer12 126 130 134
    (span_join9 layer12 126 128 130
    (span_join9 layer12 126 127 128
    low12Level126
    low12Level127)
    (span_join9 layer12 128 129 130
    low12Level128
    low12Level129))
    (span_join9 layer12 130 132 134
    (span_join9 layer12 130 131 132
    low12Level130
    low12Level131)
    (span_join9 layer12 132 133 134
    low12Level132
    low12Level133)))
    (span_join9 layer12 134 138 143
    (span_join9 layer12 134 136 138
    (span_join9 layer12 134 135 136
    low12Level134
    low12Level135)
    (span_join9 layer12 136 137 138
    low12Level136
    low12Level137))
    (span_join9 layer12 138 140 143
    (span_join9 layer12 138 139 140
    low12Level138
    low12Level139)
    (span_join9 layer12 140 141 143
    low12Level140
    (span_join9 layer12 141 142 143
    low12Level141
    low12Level142))))))))

theorem highComplete12 : Span9 highLayer12 143 618 :=
  (span_join9 highLayer12 143 380 618
    (span_join9 highLayer12 143 261 380
    (span_join9 highLayer12 143 202 261
    (span_join9 highLayer12 143 172 202
    (span_join9 highLayer12 143 157 172
    (span_join9 highLayer12 143 150 157
    (span_join9 highLayer12 143 146 150
    (span_join9 highLayer12 143 144 146
    hiLevel12_143
    (span_join9 highLayer12 144 145 146
    hiLevel12_144
    hiLevel12_145))
    (span_join9 highLayer12 146 148 150
    (span_join9 highLayer12 146 147 148
    hiLevel12_146
    hiLevel12_147)
    (span_join9 highLayer12 148 149 150
    hiLevel12_148
    hiLevel12_149)))
    (span_join9 highLayer12 150 153 157
    (span_join9 highLayer12 150 151 153
    hiLevel12_150
    (span_join9 highLayer12 151 152 153
    hiLevel12_151
    hiLevel12_152))
    (span_join9 highLayer12 153 155 157
    (span_join9 highLayer12 153 154 155
    hiLevel12_153
    hiLevel12_154)
    (span_join9 highLayer12 155 156 157
    hiLevel12_155
    hiLevel12_156))))
    (span_join9 highLayer12 157 164 172
    (span_join9 highLayer12 157 160 164
    (span_join9 highLayer12 157 158 160
    hiLevel12_157
    (span_join9 highLayer12 158 159 160
    hiLevel12_158
    hiLevel12_159))
    (span_join9 highLayer12 160 162 164
    (span_join9 highLayer12 160 161 162
    hiLevel12_160
    hiLevel12_161)
    (span_join9 highLayer12 162 163 164
    hiLevel12_162
    hiLevel12_163)))
    (span_join9 highLayer12 164 168 172
    (span_join9 highLayer12 164 166 168
    (span_join9 highLayer12 164 165 166
    hiLevel12_164
    hiLevel12_165)
    (span_join9 highLayer12 166 167 168
    hiLevel12_166
    hiLevel12_167))
    (span_join9 highLayer12 168 170 172
    (span_join9 highLayer12 168 169 170
    hiLevel12_168
    hiLevel12_169)
    (span_join9 highLayer12 170 171 172
    hiLevel12_170
    hiLevel12_171)))))
    (span_join9 highLayer12 172 187 202
    (span_join9 highLayer12 172 179 187
    (span_join9 highLayer12 172 175 179
    (span_join9 highLayer12 172 173 175
    hiLevel12_172
    (span_join9 highLayer12 173 174 175
    hiLevel12_173
    hiLevel12_174))
    (span_join9 highLayer12 175 177 179
    (span_join9 highLayer12 175 176 177
    hiLevel12_175
    hiLevel12_176)
    (span_join9 highLayer12 177 178 179
    hiLevel12_177
    hiLevel12_178)))
    (span_join9 highLayer12 179 183 187
    (span_join9 highLayer12 179 181 183
    (span_join9 highLayer12 179 180 181
    hiLevel12_179
    hiLevel12_180)
    (span_join9 highLayer12 181 182 183
    hiLevel12_181
    hiLevel12_182))
    (span_join9 highLayer12 183 185 187
    (span_join9 highLayer12 183 184 185
    hiLevel12_183
    hiLevel12_184)
    (span_join9 highLayer12 185 186 187
    hiLevel12_185
    hiLevel12_186))))
    (span_join9 highLayer12 187 194 202
    (span_join9 highLayer12 187 190 194
    (span_join9 highLayer12 187 188 190
    hiLevel12_187
    (span_join9 highLayer12 188 189 190
    hiLevel12_188
    hiLevel12_189))
    (span_join9 highLayer12 190 192 194
    (span_join9 highLayer12 190 191 192
    hiLevel12_190
    hiLevel12_191)
    (span_join9 highLayer12 192 193 194
    hiLevel12_192
    hiLevel12_193)))
    (span_join9 highLayer12 194 198 202
    (span_join9 highLayer12 194 196 198
    (span_join9 highLayer12 194 195 196
    hiLevel12_194
    hiLevel12_195)
    (span_join9 highLayer12 196 197 198
    hiLevel12_196
    hiLevel12_197))
    (span_join9 highLayer12 198 200 202
    (span_join9 highLayer12 198 199 200
    hiLevel12_198
    hiLevel12_199)
    (span_join9 highLayer12 200 201 202
    hiLevel12_200
    hiLevel12_201))))))
    (span_join9 highLayer12 202 231 261
    (span_join9 highLayer12 202 216 231
    (span_join9 highLayer12 202 209 216
    (span_join9 highLayer12 202 205 209
    (span_join9 highLayer12 202 203 205
    hiLevel12_202
    (span_join9 highLayer12 203 204 205
    hiLevel12_203
    hiLevel12_204))
    (span_join9 highLayer12 205 207 209
    (span_join9 highLayer12 205 206 207
    hiLevel12_205
    hiLevel12_206)
    (span_join9 highLayer12 207 208 209
    hiLevel12_207
    hiLevel12_208)))
    (span_join9 highLayer12 209 212 216
    (span_join9 highLayer12 209 210 212
    hiLevel12_209
    (span_join9 highLayer12 210 211 212
    hiLevel12_210
    hiLevel12_211))
    (span_join9 highLayer12 212 214 216
    (span_join9 highLayer12 212 213 214
    hiLevel12_212
    hiLevel12_213)
    (span_join9 highLayer12 214 215 216
    hiLevel12_214
    hiLevel12_215))))
    (span_join9 highLayer12 216 223 231
    (span_join9 highLayer12 216 219 223
    (span_join9 highLayer12 216 217 219
    hiLevel12_216
    (span_join9 highLayer12 217 218 219
    hiLevel12_217
    hiLevel12_218))
    (span_join9 highLayer12 219 221 223
    (span_join9 highLayer12 219 220 221
    hiLevel12_219
    hiLevel12_220)
    (span_join9 highLayer12 221 222 223
    hiLevel12_221
    hiLevel12_222)))
    (span_join9 highLayer12 223 227 231
    (span_join9 highLayer12 223 225 227
    (span_join9 highLayer12 223 224 225
    hiLevel12_223
    hiLevel12_224)
    (span_join9 highLayer12 225 226 227
    hiLevel12_225
    hiLevel12_226))
    (span_join9 highLayer12 227 229 231
    (span_join9 highLayer12 227 228 229
    hiLevel12_227
    hiLevel12_228)
    (span_join9 highLayer12 229 230 231
    hiLevel12_229
    hiLevel12_230)))))
    (span_join9 highLayer12 231 246 261
    (span_join9 highLayer12 231 238 246
    (span_join9 highLayer12 231 234 238
    (span_join9 highLayer12 231 232 234
    hiLevel12_231
    (span_join9 highLayer12 232 233 234
    hiLevel12_232
    hiLevel12_233))
    (span_join9 highLayer12 234 236 238
    (span_join9 highLayer12 234 235 236
    hiLevel12_234
    hiLevel12_235)
    (span_join9 highLayer12 236 237 238
    hiLevel12_236
    hiLevel12_237)))
    (span_join9 highLayer12 238 242 246
    (span_join9 highLayer12 238 240 242
    (span_join9 highLayer12 238 239 240
    hiLevel12_238
    hiLevel12_239)
    (span_join9 highLayer12 240 241 242
    hiLevel12_240
    hiLevel12_241))
    (span_join9 highLayer12 242 244 246
    (span_join9 highLayer12 242 243 244
    hiLevel12_242
    hiLevel12_243)
    (span_join9 highLayer12 244 245 246
    hiLevel12_244
    hiLevel12_245))))
    (span_join9 highLayer12 246 253 261
    (span_join9 highLayer12 246 249 253
    (span_join9 highLayer12 246 247 249
    hiLevel12_246
    (span_join9 highLayer12 247 248 249
    hiLevel12_247
    hiLevel12_248))
    (span_join9 highLayer12 249 251 253
    (span_join9 highLayer12 249 250 251
    hiLevel12_249
    hiLevel12_250)
    (span_join9 highLayer12 251 252 253
    hiLevel12_251
    hiLevel12_252)))
    (span_join9 highLayer12 253 257 261
    (span_join9 highLayer12 253 255 257
    (span_join9 highLayer12 253 254 255
    hiLevel12_253
    hiLevel12_254)
    (span_join9 highLayer12 255 256 257
    hiLevel12_255
    hiLevel12_256))
    (span_join9 highLayer12 257 259 261
    (span_join9 highLayer12 257 258 259
    hiLevel12_257
    hiLevel12_258)
    (span_join9 highLayer12 259 260 261
    hiLevel12_259
    hiLevel12_260)))))))
    (span_join9 highLayer12 261 320 380
    (span_join9 highLayer12 261 290 320
    (span_join9 highLayer12 261 275 290
    (span_join9 highLayer12 261 268 275
    (span_join9 highLayer12 261 264 268
    (span_join9 highLayer12 261 262 264
    hiLevel12_261
    (span_join9 highLayer12 262 263 264
    hiLevel12_262
    hiLevel12_263))
    (span_join9 highLayer12 264 266 268
    (span_join9 highLayer12 264 265 266
    hiLevel12_264
    hiLevel12_265)
    (span_join9 highLayer12 266 267 268
    hiLevel12_266
    hiLevel12_267)))
    (span_join9 highLayer12 268 271 275
    (span_join9 highLayer12 268 269 271
    hiLevel12_268
    (span_join9 highLayer12 269 270 271
    hiLevel12_269
    hiLevel12_270))
    (span_join9 highLayer12 271 273 275
    (span_join9 highLayer12 271 272 273
    hiLevel12_271
    hiLevel12_272)
    (span_join9 highLayer12 273 274 275
    hiLevel12_273
    hiLevel12_274))))
    (span_join9 highLayer12 275 282 290
    (span_join9 highLayer12 275 278 282
    (span_join9 highLayer12 275 276 278
    hiLevel12_275
    (span_join9 highLayer12 276 277 278
    hiLevel12_276
    hiLevel12_277))
    (span_join9 highLayer12 278 280 282
    (span_join9 highLayer12 278 279 280
    hiLevel12_278
    hiLevel12_279)
    (span_join9 highLayer12 280 281 282
    hiLevel12_280
    hiLevel12_281)))
    (span_join9 highLayer12 282 286 290
    (span_join9 highLayer12 282 284 286
    (span_join9 highLayer12 282 283 284
    hiLevel12_282
    hiLevel12_283)
    (span_join9 highLayer12 284 285 286
    hiLevel12_284
    hiLevel12_285))
    (span_join9 highLayer12 286 288 290
    (span_join9 highLayer12 286 287 288
    hiLevel12_286
    hiLevel12_287)
    (span_join9 highLayer12 288 289 290
    hiLevel12_288
    hiLevel12_289)))))
    (span_join9 highLayer12 290 305 320
    (span_join9 highLayer12 290 297 305
    (span_join9 highLayer12 290 293 297
    (span_join9 highLayer12 290 291 293
    hiLevel12_290
    (span_join9 highLayer12 291 292 293
    hiLevel12_291
    hiLevel12_292))
    (span_join9 highLayer12 293 295 297
    (span_join9 highLayer12 293 294 295
    hiLevel12_293
    hiLevel12_294)
    (span_join9 highLayer12 295 296 297
    hiLevel12_295
    hiLevel12_296)))
    (span_join9 highLayer12 297 301 305
    (span_join9 highLayer12 297 299 301
    (span_join9 highLayer12 297 298 299
    hiLevel12_297
    hiLevel12_298)
    (span_join9 highLayer12 299 300 301
    hiLevel12_299
    hiLevel12_300))
    (span_join9 highLayer12 301 303 305
    (span_join9 highLayer12 301 302 303
    hiLevel12_301
    hiLevel12_302)
    (span_join9 highLayer12 303 304 305
    hiLevel12_303
    hiLevel12_304))))
    (span_join9 highLayer12 305 312 320
    (span_join9 highLayer12 305 308 312
    (span_join9 highLayer12 305 306 308
    hiLevel12_305
    (span_join9 highLayer12 306 307 308
    hiLevel12_306
    hiLevel12_307))
    (span_join9 highLayer12 308 310 312
    (span_join9 highLayer12 308 309 310
    hiLevel12_308
    hiLevel12_309)
    (span_join9 highLayer12 310 311 312
    hiLevel12_310
    hiLevel12_311)))
    (span_join9 highLayer12 312 316 320
    (span_join9 highLayer12 312 314 316
    (span_join9 highLayer12 312 313 314
    hiLevel12_312
    hiLevel12_313)
    (span_join9 highLayer12 314 315 316
    hiLevel12_314
    hiLevel12_315))
    (span_join9 highLayer12 316 318 320
    (span_join9 highLayer12 316 317 318
    hiLevel12_316
    hiLevel12_317)
    (span_join9 highLayer12 318 319 320
    hiLevel12_318
    hiLevel12_319))))))
    (span_join9 highLayer12 320 350 380
    (span_join9 highLayer12 320 335 350
    (span_join9 highLayer12 320 327 335
    (span_join9 highLayer12 320 323 327
    (span_join9 highLayer12 320 321 323
    hiLevel12_320
    (span_join9 highLayer12 321 322 323
    hiLevel12_321
    hiLevel12_322))
    (span_join9 highLayer12 323 325 327
    (span_join9 highLayer12 323 324 325
    hiLevel12_323
    hiLevel12_324)
    (span_join9 highLayer12 325 326 327
    hiLevel12_325
    hiLevel12_326)))
    (span_join9 highLayer12 327 331 335
    (span_join9 highLayer12 327 329 331
    (span_join9 highLayer12 327 328 329
    hiLevel12_327
    hiLevel12_328)
    (span_join9 highLayer12 329 330 331
    hiLevel12_329
    hiLevel12_330))
    (span_join9 highLayer12 331 333 335
    (span_join9 highLayer12 331 332 333
    hiLevel12_331
    hiLevel12_332)
    (span_join9 highLayer12 333 334 335
    hiLevel12_333
    hiLevel12_334))))
    (span_join9 highLayer12 335 342 350
    (span_join9 highLayer12 335 338 342
    (span_join9 highLayer12 335 336 338
    hiLevel12_335
    (span_join9 highLayer12 336 337 338
    hiLevel12_336
    hiLevel12_337))
    (span_join9 highLayer12 338 340 342
    (span_join9 highLayer12 338 339 340
    hiLevel12_338
    hiLevel12_339)
    (span_join9 highLayer12 340 341 342
    hiLevel12_340
    hiLevel12_341)))
    (span_join9 highLayer12 342 346 350
    (span_join9 highLayer12 342 344 346
    (span_join9 highLayer12 342 343 344
    hiLevel12_342
    hiLevel12_343)
    (span_join9 highLayer12 344 345 346
    hiLevel12_344
    hiLevel12_345))
    (span_join9 highLayer12 346 348 350
    (span_join9 highLayer12 346 347 348
    hiLevel12_346
    hiLevel12_347)
    (span_join9 highLayer12 348 349 350
    hiLevel12_348
    hiLevel12_349)))))
    (span_join9 highLayer12 350 365 380
    (span_join9 highLayer12 350 357 365
    (span_join9 highLayer12 350 353 357
    (span_join9 highLayer12 350 351 353
    hiLevel12_350
    (span_join9 highLayer12 351 352 353
    hiLevel12_351
    hiLevel12_352))
    (span_join9 highLayer12 353 355 357
    (span_join9 highLayer12 353 354 355
    hiLevel12_353
    hiLevel12_354)
    (span_join9 highLayer12 355 356 357
    hiLevel12_355
    hiLevel12_356)))
    (span_join9 highLayer12 357 361 365
    (span_join9 highLayer12 357 359 361
    (span_join9 highLayer12 357 358 359
    hiLevel12_357
    hiLevel12_358)
    (span_join9 highLayer12 359 360 361
    hiLevel12_359
    hiLevel12_360))
    (span_join9 highLayer12 361 363 365
    (span_join9 highLayer12 361 362 363
    hiLevel12_361
    hiLevel12_362)
    (span_join9 highLayer12 363 364 365
    hiLevel12_363
    hiLevel12_364))))
    (span_join9 highLayer12 365 372 380
    (span_join9 highLayer12 365 368 372
    (span_join9 highLayer12 365 366 368
    hiLevel12_365
    (span_join9 highLayer12 366 367 368
    hiLevel12_366
    hiLevel12_367))
    (span_join9 highLayer12 368 370 372
    (span_join9 highLayer12 368 369 370
    hiLevel12_368
    hiLevel12_369)
    (span_join9 highLayer12 370 371 372
    hiLevel12_370
    hiLevel12_371)))
    (span_join9 highLayer12 372 376 380
    (span_join9 highLayer12 372 374 376
    (span_join9 highLayer12 372 373 374
    hiLevel12_372
    hiLevel12_373)
    (span_join9 highLayer12 374 375 376
    hiLevel12_374
    hiLevel12_375))
    (span_join9 highLayer12 376 378 380
    (span_join9 highLayer12 376 377 378
    hiLevel12_376
    hiLevel12_377)
    (span_join9 highLayer12 378 379 380
    hiLevel12_378
    hiLevel12_379))))))))
    (span_join9 highLayer12 380 499 618
    (span_join9 highLayer12 380 439 499
    (span_join9 highLayer12 380 409 439
    (span_join9 highLayer12 380 394 409
    (span_join9 highLayer12 380 387 394
    (span_join9 highLayer12 380 383 387
    (span_join9 highLayer12 380 381 383
    hiLevel12_380
    (span_join9 highLayer12 381 382 383
    hiLevel12_381
    hiLevel12_382))
    (span_join9 highLayer12 383 385 387
    (span_join9 highLayer12 383 384 385
    hiLevel12_383
    hiLevel12_384)
    (span_join9 highLayer12 385 386 387
    hiLevel12_385
    hiLevel12_386)))
    (span_join9 highLayer12 387 390 394
    (span_join9 highLayer12 387 388 390
    hiLevel12_387
    (span_join9 highLayer12 388 389 390
    hiLevel12_388
    hiLevel12_389))
    (span_join9 highLayer12 390 392 394
    (span_join9 highLayer12 390 391 392
    hiLevel12_390
    hiLevel12_391)
    (span_join9 highLayer12 392 393 394
    hiLevel12_392
    hiLevel12_393))))
    (span_join9 highLayer12 394 401 409
    (span_join9 highLayer12 394 397 401
    (span_join9 highLayer12 394 395 397
    hiLevel12_394
    (span_join9 highLayer12 395 396 397
    hiLevel12_395
    hiLevel12_396))
    (span_join9 highLayer12 397 399 401
    (span_join9 highLayer12 397 398 399
    hiLevel12_397
    hiLevel12_398)
    (span_join9 highLayer12 399 400 401
    hiLevel12_399
    hiLevel12_400)))
    (span_join9 highLayer12 401 405 409
    (span_join9 highLayer12 401 403 405
    (span_join9 highLayer12 401 402 403
    hiLevel12_401
    hiLevel12_402)
    (span_join9 highLayer12 403 404 405
    hiLevel12_403
    hiLevel12_404))
    (span_join9 highLayer12 405 407 409
    (span_join9 highLayer12 405 406 407
    hiLevel12_405
    hiLevel12_406)
    (span_join9 highLayer12 407 408 409
    hiLevel12_407
    hiLevel12_408)))))
    (span_join9 highLayer12 409 424 439
    (span_join9 highLayer12 409 416 424
    (span_join9 highLayer12 409 412 416
    (span_join9 highLayer12 409 410 412
    hiLevel12_409
    (span_join9 highLayer12 410 411 412
    hiLevel12_410
    hiLevel12_411))
    (span_join9 highLayer12 412 414 416
    (span_join9 highLayer12 412 413 414
    hiLevel12_412
    hiLevel12_413)
    (span_join9 highLayer12 414 415 416
    hiLevel12_414
    hiLevel12_415)))
    (span_join9 highLayer12 416 420 424
    (span_join9 highLayer12 416 418 420
    (span_join9 highLayer12 416 417 418
    hiLevel12_416
    hiLevel12_417)
    (span_join9 highLayer12 418 419 420
    hiLevel12_418
    hiLevel12_419))
    (span_join9 highLayer12 420 422 424
    (span_join9 highLayer12 420 421 422
    hiLevel12_420
    hiLevel12_421)
    (span_join9 highLayer12 422 423 424
    hiLevel12_422
    hiLevel12_423))))
    (span_join9 highLayer12 424 431 439
    (span_join9 highLayer12 424 427 431
    (span_join9 highLayer12 424 425 427
    hiLevel12_424
    (span_join9 highLayer12 425 426 427
    hiLevel12_425
    hiLevel12_426))
    (span_join9 highLayer12 427 429 431
    (span_join9 highLayer12 427 428 429
    hiLevel12_427
    hiLevel12_428)
    (span_join9 highLayer12 429 430 431
    hiLevel12_429
    hiLevel12_430)))
    (span_join9 highLayer12 431 435 439
    (span_join9 highLayer12 431 433 435
    (span_join9 highLayer12 431 432 433
    hiLevel12_431
    hiLevel12_432)
    (span_join9 highLayer12 433 434 435
    hiLevel12_433
    hiLevel12_434))
    (span_join9 highLayer12 435 437 439
    (span_join9 highLayer12 435 436 437
    hiLevel12_435
    hiLevel12_436)
    (span_join9 highLayer12 437 438 439
    hiLevel12_437
    hiLevel12_438))))))
    (span_join9 highLayer12 439 469 499
    (span_join9 highLayer12 439 454 469
    (span_join9 highLayer12 439 446 454
    (span_join9 highLayer12 439 442 446
    (span_join9 highLayer12 439 440 442
    hiLevel12_439
    (span_join9 highLayer12 440 441 442
    hiLevel12_440
    hiLevel12_441))
    (span_join9 highLayer12 442 444 446
    (span_join9 highLayer12 442 443 444
    hiLevel12_442
    hiLevel12_443)
    (span_join9 highLayer12 444 445 446
    hiLevel12_444
    hiLevel12_445)))
    (span_join9 highLayer12 446 450 454
    (span_join9 highLayer12 446 448 450
    (span_join9 highLayer12 446 447 448
    hiLevel12_446
    hiLevel12_447)
    (span_join9 highLayer12 448 449 450
    hiLevel12_448
    hiLevel12_449))
    (span_join9 highLayer12 450 452 454
    (span_join9 highLayer12 450 451 452
    hiLevel12_450
    hiLevel12_451)
    (span_join9 highLayer12 452 453 454
    hiLevel12_452
    hiLevel12_453))))
    (span_join9 highLayer12 454 461 469
    (span_join9 highLayer12 454 457 461
    (span_join9 highLayer12 454 455 457
    hiLevel12_454
    (span_join9 highLayer12 455 456 457
    hiLevel12_455
    hiLevel12_456))
    (span_join9 highLayer12 457 459 461
    (span_join9 highLayer12 457 458 459
    hiLevel12_457
    hiLevel12_458)
    (span_join9 highLayer12 459 460 461
    hiLevel12_459
    hiLevel12_460)))
    (span_join9 highLayer12 461 465 469
    (span_join9 highLayer12 461 463 465
    (span_join9 highLayer12 461 462 463
    hiLevel12_461
    hiLevel12_462)
    (span_join9 highLayer12 463 464 465
    hiLevel12_463
    hiLevel12_464))
    (span_join9 highLayer12 465 467 469
    (span_join9 highLayer12 465 466 467
    hiLevel12_465
    hiLevel12_466)
    (span_join9 highLayer12 467 468 469
    hiLevel12_467
    hiLevel12_468)))))
    (span_join9 highLayer12 469 484 499
    (span_join9 highLayer12 469 476 484
    (span_join9 highLayer12 469 472 476
    (span_join9 highLayer12 469 470 472
    hiLevel12_469
    (span_join9 highLayer12 470 471 472
    hiLevel12_470
    hiLevel12_471))
    (span_join9 highLayer12 472 474 476
    (span_join9 highLayer12 472 473 474
    hiLevel12_472
    hiLevel12_473)
    (span_join9 highLayer12 474 475 476
    hiLevel12_474
    hiLevel12_475)))
    (span_join9 highLayer12 476 480 484
    (span_join9 highLayer12 476 478 480
    (span_join9 highLayer12 476 477 478
    hiLevel12_476
    hiLevel12_477)
    (span_join9 highLayer12 478 479 480
    hiLevel12_478
    hiLevel12_479))
    (span_join9 highLayer12 480 482 484
    (span_join9 highLayer12 480 481 482
    hiLevel12_480
    hiLevel12_481)
    (span_join9 highLayer12 482 483 484
    hiLevel12_482
    hiLevel12_483))))
    (span_join9 highLayer12 484 491 499
    (span_join9 highLayer12 484 487 491
    (span_join9 highLayer12 484 485 487
    hiLevel12_484
    (span_join9 highLayer12 485 486 487
    hiLevel12_485
    hiLevel12_486))
    (span_join9 highLayer12 487 489 491
    (span_join9 highLayer12 487 488 489
    hiLevel12_487
    hiLevel12_488)
    (span_join9 highLayer12 489 490 491
    hiLevel12_489
    hiLevel12_490)))
    (span_join9 highLayer12 491 495 499
    (span_join9 highLayer12 491 493 495
    (span_join9 highLayer12 491 492 493
    hiLevel12_491
    hiLevel12_492)
    (span_join9 highLayer12 493 494 495
    hiLevel12_493
    hiLevel12_494))
    (span_join9 highLayer12 495 497 499
    (span_join9 highLayer12 495 496 497
    hiLevel12_495
    hiLevel12_496)
    (span_join9 highLayer12 497 498 499
    hiLevel12_497
    hiLevel12_498)))))))
    (span_join9 highLayer12 499 558 618
    (span_join9 highLayer12 499 528 558
    (span_join9 highLayer12 499 513 528
    (span_join9 highLayer12 499 506 513
    (span_join9 highLayer12 499 502 506
    (span_join9 highLayer12 499 500 502
    hiLevel12_499
    (span_join9 highLayer12 500 501 502
    hiLevel12_500
    hiLevel12_501))
    (span_join9 highLayer12 502 504 506
    (span_join9 highLayer12 502 503 504
    hiLevel12_502
    hiLevel12_503)
    (span_join9 highLayer12 504 505 506
    hiLevel12_504
    hiLevel12_505)))
    (span_join9 highLayer12 506 509 513
    (span_join9 highLayer12 506 507 509
    hiLevel12_506
    (span_join9 highLayer12 507 508 509
    hiLevel12_507
    hiLevel12_508))
    (span_join9 highLayer12 509 511 513
    (span_join9 highLayer12 509 510 511
    hiLevel12_509
    hiLevel12_510)
    (span_join9 highLayer12 511 512 513
    hiLevel12_511
    hiLevel12_512))))
    (span_join9 highLayer12 513 520 528
    (span_join9 highLayer12 513 516 520
    (span_join9 highLayer12 513 514 516
    hiLevel12_513
    (span_join9 highLayer12 514 515 516
    hiLevel12_514
    hiLevel12_515))
    (span_join9 highLayer12 516 518 520
    (span_join9 highLayer12 516 517 518
    hiLevel12_516
    hiLevel12_517)
    (span_join9 highLayer12 518 519 520
    hiLevel12_518
    hiLevel12_519)))
    (span_join9 highLayer12 520 524 528
    (span_join9 highLayer12 520 522 524
    (span_join9 highLayer12 520 521 522
    hiLevel12_520
    hiLevel12_521)
    (span_join9 highLayer12 522 523 524
    hiLevel12_522
    hiLevel12_523))
    (span_join9 highLayer12 524 526 528
    (span_join9 highLayer12 524 525 526
    hiLevel12_524
    hiLevel12_525)
    (span_join9 highLayer12 526 527 528
    hiLevel12_526
    hiLevel12_527)))))
    (span_join9 highLayer12 528 543 558
    (span_join9 highLayer12 528 535 543
    (span_join9 highLayer12 528 531 535
    (span_join9 highLayer12 528 529 531
    hiLevel12_528
    (span_join9 highLayer12 529 530 531
    hiLevel12_529
    hiLevel12_530))
    (span_join9 highLayer12 531 533 535
    (span_join9 highLayer12 531 532 533
    hiLevel12_531
    hiLevel12_532)
    (span_join9 highLayer12 533 534 535
    hiLevel12_533
    hiLevel12_534)))
    (span_join9 highLayer12 535 539 543
    (span_join9 highLayer12 535 537 539
    (span_join9 highLayer12 535 536 537
    hiLevel12_535
    hiLevel12_536)
    (span_join9 highLayer12 537 538 539
    hiLevel12_537
    hiLevel12_538))
    (span_join9 highLayer12 539 541 543
    (span_join9 highLayer12 539 540 541
    hiLevel12_539
    hiLevel12_540)
    (span_join9 highLayer12 541 542 543
    hiLevel12_541
    hiLevel12_542))))
    (span_join9 highLayer12 543 550 558
    (span_join9 highLayer12 543 546 550
    (span_join9 highLayer12 543 544 546
    hiLevel12_543
    (span_join9 highLayer12 544 545 546
    hiLevel12_544
    hiLevel12_545))
    (span_join9 highLayer12 546 548 550
    (span_join9 highLayer12 546 547 548
    hiLevel12_546
    hiLevel12_547)
    (span_join9 highLayer12 548 549 550
    hiLevel12_548
    hiLevel12_549)))
    (span_join9 highLayer12 550 554 558
    (span_join9 highLayer12 550 552 554
    (span_join9 highLayer12 550 551 552
    hiLevel12_550
    hiLevel12_551)
    (span_join9 highLayer12 552 553 554
    hiLevel12_552
    hiLevel12_553))
    (span_join9 highLayer12 554 556 558
    (span_join9 highLayer12 554 555 556
    hiLevel12_554
    hiLevel12_555)
    (span_join9 highLayer12 556 557 558
    hiLevel12_556
    hiLevel12_557))))))
    (span_join9 highLayer12 558 588 618
    (span_join9 highLayer12 558 573 588
    (span_join9 highLayer12 558 565 573
    (span_join9 highLayer12 558 561 565
    (span_join9 highLayer12 558 559 561
    hiLevel12_558
    (span_join9 highLayer12 559 560 561
    hiLevel12_559
    hiLevel12_560))
    (span_join9 highLayer12 561 563 565
    (span_join9 highLayer12 561 562 563
    hiLevel12_561
    hiLevel12_562)
    (span_join9 highLayer12 563 564 565
    hiLevel12_563
    hiLevel12_564)))
    (span_join9 highLayer12 565 569 573
    (span_join9 highLayer12 565 567 569
    (span_join9 highLayer12 565 566 567
    hiLevel12_565
    hiLevel12_566)
    (span_join9 highLayer12 567 568 569
    hiLevel12_567
    hiLevel12_568))
    (span_join9 highLayer12 569 571 573
    (span_join9 highLayer12 569 570 571
    hiLevel12_569
    hiLevel12_570)
    (span_join9 highLayer12 571 572 573
    hiLevel12_571
    hiLevel12_572))))
    (span_join9 highLayer12 573 580 588
    (span_join9 highLayer12 573 576 580
    (span_join9 highLayer12 573 574 576
    hiLevel12_573
    (span_join9 highLayer12 574 575 576
    hiLevel12_574
    hiLevel12_575))
    (span_join9 highLayer12 576 578 580
    (span_join9 highLayer12 576 577 578
    hiLevel12_576
    hiLevel12_577)
    (span_join9 highLayer12 578 579 580
    hiLevel12_578
    hiLevel12_579)))
    (span_join9 highLayer12 580 584 588
    (span_join9 highLayer12 580 582 584
    (span_join9 highLayer12 580 581 582
    hiLevel12_580
    hiLevel12_581)
    (span_join9 highLayer12 582 583 584
    hiLevel12_582
    hiLevel12_583))
    (span_join9 highLayer12 584 586 588
    (span_join9 highLayer12 584 585 586
    hiLevel12_584
    hiLevel12_585)
    (span_join9 highLayer12 586 587 588
    hiLevel12_586
    hiLevel12_587)))))
    (span_join9 highLayer12 588 603 618
    (span_join9 highLayer12 588 595 603
    (span_join9 highLayer12 588 591 595
    (span_join9 highLayer12 588 589 591
    hiLevel12_588
    (span_join9 highLayer12 589 590 591
    hiLevel12_589
    hiLevel12_590))
    (span_join9 highLayer12 591 593 595
    (span_join9 highLayer12 591 592 593
    hiLevel12_591
    hiLevel12_592)
    (span_join9 highLayer12 593 594 595
    hiLevel12_593
    hiLevel12_594)))
    (span_join9 highLayer12 595 599 603
    (span_join9 highLayer12 595 597 599
    (span_join9 highLayer12 595 596 597
    hiLevel12_595
    hiLevel12_596)
    (span_join9 highLayer12 597 598 599
    hiLevel12_597
    hiLevel12_598))
    (span_join9 highLayer12 599 601 603
    (span_join9 highLayer12 599 600 601
    hiLevel12_599
    hiLevel12_600)
    (span_join9 highLayer12 601 602 603
    hiLevel12_601
    hiLevel12_602))))
    (span_join9 highLayer12 603 610 618
    (span_join9 highLayer12 603 606 610
    (span_join9 highLayer12 603 604 606
    hiLevel12_603
    (span_join9 highLayer12 604 605 606
    hiLevel12_604
    hiLevel12_605))
    (span_join9 highLayer12 606 608 610
    (span_join9 highLayer12 606 607 608
    hiLevel12_606
    hiLevel12_607)
    (span_join9 highLayer12 608 609 610
    hiLevel12_608
    hiLevel12_609)))
    (span_join9 highLayer12 610 614 618
    (span_join9 highLayer12 610 612 614
    (span_join9 highLayer12 610 611 612
    hiLevel12_610
    hiLevel12_611)
    (span_join9 highLayer12 612 613 614
    hiLevel12_612
    hiLevel12_613))
    (span_join9 highLayer12 614 616 618
    (span_join9 highLayer12 614 615 616
    hiLevel12_614
    hiLevel12_615)
    (span_join9 highLayer12 616 617 618
    hiLevel12_616
    hiLevel12_617)))))))))
#print axioms low12Level13
#print axioms low12Level14
#print axioms low12Level15
#print axioms low12Level16
#print axioms low12Level17
#print axioms low12Level18
#print axioms low12Level19
#print axioms low12Level20
#print axioms low12Level21
#print axioms low12Level22
#print axioms low12Level23
#print axioms low12Level24
#print axioms low12Level25
#print axioms low12Level26
#print axioms low12Level27
#print axioms low12Level28
#print axioms low12Level29
#print axioms low12Level30
#print axioms low12Level31
#print axioms low12Level32
#print axioms low12Level33
#print axioms low12Level34
#print axioms low12Level35
#print axioms low12Level36
#print axioms low12Level37
#print axioms low12Level38
#print axioms low12Level39
#print axioms low12Level40
#print axioms low12Level41
#print axioms low12Level42
#print axioms low12Level43
#print axioms low12Level44
#print axioms low12Level45
#print axioms low12Level46
#print axioms low12Level47
#print axioms low12Level48
#print axioms low12Level49
#print axioms low12Level50
#print axioms low12Level51
#print axioms low12Level52
#print axioms low12Level53
#print axioms low12Level54
#print axioms low12Level55
#print axioms low12Level56
#print axioms low12Level57
#print axioms low12Level58
#print axioms low12Level59
#print axioms low12Level60
#print axioms low12Level61
#print axioms low12Level62
#print axioms low12Level63
#print axioms low12Level64
#print axioms low12Level65
#print axioms low12Level66
#print axioms low12Level67
#print axioms low12Level68
#print axioms low12Level69
#print axioms low12Level70
#print axioms low12Level71
#print axioms low12Level72
#print axioms low12Level73
#print axioms low12Level74
#print axioms low12Level75
#print axioms low12Level76
#print axioms low12Level77
#print axioms low12Level78
#print axioms low12Level79
#print axioms low12Level80
#print axioms low12Level81
#print axioms low12Level82
#print axioms low12Level83
#print axioms low12Level84
#print axioms low12Level85
#print axioms low12Level86
#print axioms low12Level87
#print axioms low12Level88
#print axioms low12Level89
#print axioms low12Level90
#print axioms low12Level91
#print axioms low12Level92
#print axioms low12Level93
#print axioms low12Level94
#print axioms low12Level95
#print axioms low12Level96
#print axioms low12Level97
#print axioms low12Level98
#print axioms low12Level99
#print axioms low12Level100
#print axioms low12Level101
#print axioms low12Level102
#print axioms low12Level103
#print axioms low12Level104
#print axioms low12Level105
#print axioms low12Level106
#print axioms low12Level107
#print axioms low12Level108
#print axioms low12Level109
#print axioms low12Level110
#print axioms low12Level111
#print axioms low12Level112
#print axioms low12Level113
#print axioms low12Level114
#print axioms low12Level115
#print axioms low12Level116
#print axioms low12Level117
#print axioms low12Level118
#print axioms low12Level119
#print axioms low12Level120
#print axioms low12Level121
#print axioms low12Level122
#print axioms low12Level123
#print axioms low12Level124
#print axioms low12Level125
#print axioms low12Level126
#print axioms low12Level127
#print axioms low12Level128
#print axioms low12Level129
#print axioms low12Level130
#print axioms low12Level131
#print axioms low12Level132
#print axioms low12Level133
#print axioms low12Level134
#print axioms low12Level135
#print axioms low12Level136
#print axioms low12Level137
#print axioms low12Level138
#print axioms low12Level139
#print axioms low12Level140
#print axioms low12Level141
#print axioms low12Level142
#print axioms hiLevel12_143
#print axioms hiLevel12_144
#print axioms hiLevel12_145
#print axioms hiLevel12_146
#print axioms hiLevel12_147
#print axioms hiLevel12_148
#print axioms hiLevel12_149
#print axioms hiLevel12_150
#print axioms hiLevel12_151
#print axioms hiLevel12_152
#print axioms hiLevel12_153
#print axioms hiLevel12_154
#print axioms hiLevel12_155
#print axioms hiLevel12_156
#print axioms hiLevel12_157
#print axioms hiLevel12_158
#print axioms hiLevel12_159
#print axioms hiLevel12_160
#print axioms hiLevel12_161
#print axioms hiLevel12_162
#print axioms hiLevel12_163
#print axioms hiLevel12_164
#print axioms hiLevel12_165
#print axioms hiLevel12_166
#print axioms hiLevel12_167
#print axioms hiLevel12_168
#print axioms hiLevel12_169
#print axioms hiLevel12_170
#print axioms hiLevel12_171
#print axioms hiLevel12_172
#print axioms hiLevel12_173
#print axioms hiLevel12_174
#print axioms hiLevel12_175
#print axioms hiLevel12_176
#print axioms hiLevel12_177
#print axioms hiLevel12_178
#print axioms hiLevel12_179
#print axioms hiLevel12_180
#print axioms hiLevel12_181
#print axioms hiLevel12_182
#print axioms hiLevel12_183
#print axioms hiLevel12_184
#print axioms hiLevel12_185
#print axioms hiLevel12_186
#print axioms hiLevel12_187
#print axioms hiLevel12_188
#print axioms hiLevel12_189
#print axioms hiLevel12_190
#print axioms hiLevel12_191
#print axioms hiLevel12_192
#print axioms hiLevel12_193
#print axioms hiLevel12_194
#print axioms hiLevel12_195
#print axioms hiLevel12_196
#print axioms hiLevel12_197
#print axioms hiLevel12_198
#print axioms hiLevel12_199
#print axioms hiLevel12_200
#print axioms hiLevel12_201
#print axioms hiLevel12_202
#print axioms hiLevel12_203
#print axioms hiLevel12_204
#print axioms hiLevel12_205
#print axioms hiLevel12_206
#print axioms hiLevel12_207
#print axioms hiLevel12_208
#print axioms hiLevel12_209
#print axioms hiLevel12_210
#print axioms hiLevel12_211
#print axioms hiLevel12_212
#print axioms hiLevel12_213
#print axioms hiLevel12_214
#print axioms hiLevel12_215
#print axioms hiLevel12_216
#print axioms hiLevel12_217
#print axioms hiLevel12_218
#print axioms hiLevel12_219
#print axioms hiLevel12_220
#print axioms hiLevel12_221
#print axioms hiLevel12_222
#print axioms hiLevel12_223
#print axioms hiLevel12_224
#print axioms hiLevel12_225
#print axioms hiLevel12_226
#print axioms hiLevel12_227
#print axioms hiLevel12_228
#print axioms hiLevel12_229
#print axioms hiLevel12_230
#print axioms hiLevel12_231
#print axioms hiLevel12_232
#print axioms hiLevel12_233
#print axioms hiLevel12_234
#print axioms hiLevel12_235
#print axioms hiLevel12_236
#print axioms hiLevel12_237
#print axioms hiLevel12_238
#print axioms hiLevel12_239
#print axioms hiLevel12_240
#print axioms hiLevel12_241
#print axioms hiLevel12_242
#print axioms hiLevel12_243
#print axioms hiLevel12_244
#print axioms hiLevel12_245
#print axioms hiLevel12_246
#print axioms hiLevel12_247
#print axioms hiLevel12_248
#print axioms hiLevel12_249
#print axioms hiLevel12_250
#print axioms hiLevel12_251
#print axioms hiLevel12_252
#print axioms hiLevel12_253
#print axioms hiLevel12_254
#print axioms hiLevel12_255
#print axioms hiLevel12_256
#print axioms hiLevel12_257
#print axioms hiLevel12_258
#print axioms hiLevel12_259
#print axioms hiLevel12_260
#print axioms hiLevel12_261
#print axioms hiLevel12_262
#print axioms hiLevel12_263
#print axioms hiLevel12_264
#print axioms hiLevel12_265
#print axioms hiLevel12_266
#print axioms hiLevel12_267
#print axioms hiLevel12_268
#print axioms hiLevel12_269
#print axioms hiLevel12_270
#print axioms hiLevel12_271
#print axioms hiLevel12_272
#print axioms hiLevel12_273
#print axioms hiLevel12_274
#print axioms hiLevel12_275
#print axioms hiLevel12_276
#print axioms hiLevel12_277
#print axioms hiLevel12_278
#print axioms hiLevel12_279
#print axioms hiLevel12_280
#print axioms hiLevel12_281
#print axioms hiLevel12_282
#print axioms hiLevel12_283
#print axioms hiLevel12_284
#print axioms hiLevel12_285
#print axioms hiLevel12_286
#print axioms hiLevel12_287
#print axioms hiLevel12_288
#print axioms hiLevel12_289
#print axioms hiLevel12_290
#print axioms hiLevel12_291
#print axioms hiLevel12_292
#print axioms hiLevel12_293
#print axioms hiLevel12_294
#print axioms hiLevel12_295
#print axioms hiLevel12_296
#print axioms hiLevel12_297
#print axioms hiLevel12_298
#print axioms hiLevel12_299
#print axioms hiLevel12_300
#print axioms hiLevel12_301
#print axioms hiLevel12_302
#print axioms hiLevel12_303
#print axioms hiLevel12_304
#print axioms hiLevel12_305
#print axioms hiLevel12_306
#print axioms hiLevel12_307
#print axioms hiLevel12_308
#print axioms hiLevel12_309
#print axioms hiLevel12_310
#print axioms hiLevel12_311
#print axioms hiLevel12_312
#print axioms hiLevel12_313
#print axioms hiLevel12_314
#print axioms hiLevel12_315
#print axioms hiLevel12_316
#print axioms hiLevel12_317
#print axioms hiLevel12_318
#print axioms hiLevel12_319
#print axioms hiLevel12_320
#print axioms hiLevel12_321
#print axioms hiLevel12_322
#print axioms hiLevel12_323
#print axioms hiLevel12_324
#print axioms hiLevel12_325
#print axioms hiLevel12_326
#print axioms hiLevel12_327
#print axioms hiLevel12_328
#print axioms hiLevel12_329
#print axioms hiLevel12_330
#print axioms hiLevel12_331
#print axioms hiLevel12_332
#print axioms hiLevel12_333
#print axioms hiLevel12_334
#print axioms hiLevel12_335
#print axioms hiLevel12_336
#print axioms hiLevel12_337
#print axioms hiLevel12_338
#print axioms hiLevel12_339
#print axioms hiLevel12_340
#print axioms hiLevel12_341
#print axioms hiLevel12_342
#print axioms hiLevel12_343
#print axioms hiLevel12_344
#print axioms hiLevel12_345
#print axioms hiLevel12_346
#print axioms hiLevel12_347
#print axioms hiLevel12_348
#print axioms hiLevel12_349
#print axioms hiLevel12_350
#print axioms hiLevel12_351
#print axioms hiLevel12_352
#print axioms hiLevel12_353
#print axioms hiLevel12_354
#print axioms hiLevel12_355
#print axioms hiLevel12_356
#print axioms hiLevel12_357
#print axioms hiLevel12_358
#print axioms hiLevel12_359
#print axioms hiLevel12_360
#print axioms hiLevel12_361
#print axioms hiLevel12_362
#print axioms hiLevel12_363
#print axioms hiLevel12_364
#print axioms hiLevel12_365
#print axioms hiLevel12_366
#print axioms hiLevel12_367
#print axioms hiLevel12_368
#print axioms hiLevel12_369
#print axioms hiLevel12_370
#print axioms hiLevel12_371
#print axioms hiLevel12_372
#print axioms hiLevel12_373
#print axioms hiLevel12_374
#print axioms hiLevel12_375
#print axioms hiLevel12_376
#print axioms hiLevel12_377
#print axioms hiLevel12_378
#print axioms hiLevel12_379
#print axioms hiLevel12_380
#print axioms hiLevel12_381
#print axioms hiLevel12_382
#print axioms hiLevel12_383
#print axioms hiLevel12_384
#print axioms hiLevel12_385
#print axioms hiLevel12_386
#print axioms hiLevel12_387
#print axioms hiLevel12_388
#print axioms hiLevel12_389
#print axioms hiLevel12_390
#print axioms hiLevel12_391
#print axioms hiLevel12_392
#print axioms hiLevel12_393
#print axioms hiLevel12_394
#print axioms hiLevel12_395
#print axioms hiLevel12_396
#print axioms hiLevel12_397
#print axioms hiLevel12_398
#print axioms hiLevel12_399
#print axioms hiLevel12_400
#print axioms hiLevel12_401
#print axioms hiLevel12_402
#print axioms hiLevel12_403
#print axioms hiLevel12_404
#print axioms hiLevel12_405
#print axioms hiLevel12_406
#print axioms hiLevel12_407
#print axioms hiLevel12_408
#print axioms hiLevel12_409
#print axioms hiLevel12_410
#print axioms hiLevel12_411
#print axioms hiLevel12_412
#print axioms hiLevel12_413
#print axioms hiLevel12_414
#print axioms hiLevel12_415
#print axioms hiLevel12_416
#print axioms hiLevel12_417
#print axioms hiLevel12_418
#print axioms hiLevel12_419
#print axioms hiLevel12_420
#print axioms hiLevel12_421
#print axioms hiLevel12_422
#print axioms hiLevel12_423
#print axioms hiLevel12_424
#print axioms hiLevel12_425
#print axioms hiLevel12_426
#print axioms hiLevel12_427
#print axioms hiLevel12_428
#print axioms hiLevel12_429
#print axioms hiLevel12_430
#print axioms hiLevel12_431
#print axioms hiLevel12_432
#print axioms hiLevel12_433
#print axioms hiLevel12_434
#print axioms hiLevel12_435
#print axioms hiLevel12_436
#print axioms hiLevel12_437
#print axioms hiLevel12_438
#print axioms hiLevel12_439
#print axioms hiLevel12_440
#print axioms hiLevel12_441
#print axioms hiLevel12_442
#print axioms hiLevel12_443
#print axioms hiLevel12_444
#print axioms hiLevel12_445
#print axioms hiLevel12_446
#print axioms hiLevel12_447
#print axioms hiLevel12_448
#print axioms hiLevel12_449
#print axioms hiLevel12_450
#print axioms hiLevel12_451
#print axioms hiLevel12_452
#print axioms hiLevel12_453
#print axioms hiLevel12_454
#print axioms hiLevel12_455
#print axioms hiLevel12_456
#print axioms hiLevel12_457
#print axioms hiLevel12_458
#print axioms hiLevel12_459
#print axioms hiLevel12_460
#print axioms hiLevel12_461
#print axioms hiLevel12_462
#print axioms hiLevel12_463
#print axioms hiLevel12_464
#print axioms hiLevel12_465
#print axioms hiLevel12_466
#print axioms hiLevel12_467
#print axioms hiLevel12_468
#print axioms hiLevel12_469
#print axioms hiLevel12_470
#print axioms hiLevel12_471
#print axioms hiLevel12_472
#print axioms hiLevel12_473
#print axioms hiLevel12_474
#print axioms hiLevel12_475
#print axioms hiLevel12_476
#print axioms hiLevel12_477
#print axioms hiLevel12_478
#print axioms hiLevel12_479
#print axioms hiLevel12_480
#print axioms hiLevel12_481
#print axioms hiLevel12_482
#print axioms hiLevel12_483
#print axioms hiLevel12_484
#print axioms hiLevel12_485
#print axioms hiLevel12_486
#print axioms hiLevel12_487
#print axioms hiLevel12_488
#print axioms hiLevel12_489
#print axioms hiLevel12_490
#print axioms hiLevel12_491
#print axioms hiLevel12_492
#print axioms hiLevel12_493
#print axioms hiLevel12_494
#print axioms hiLevel12_495
#print axioms hiLevel12_496
#print axioms hiLevel12_497
#print axioms hiLevel12_498
#print axioms hiLevel12_499
#print axioms hiLevel12_500
#print axioms hiLevel12_501
#print axioms hiLevel12_502
#print axioms hiLevel12_503
#print axioms hiLevel12_504
#print axioms hiLevel12_505
#print axioms hiLevel12_506
#print axioms hiLevel12_507
#print axioms hiLevel12_508
#print axioms hiLevel12_509
#print axioms hiLevel12_510
#print axioms hiLevel12_511
#print axioms hiLevel12_512
#print axioms hiLevel12_513
#print axioms hiLevel12_514
#print axioms hiLevel12_515
#print axioms hiLevel12_516
#print axioms hiLevel12_517
#print axioms hiLevel12_518
#print axioms hiLevel12_519
#print axioms hiLevel12_520
#print axioms hiLevel12_521
#print axioms hiLevel12_522
#print axioms hiLevel12_523
#print axioms hiLevel12_524
#print axioms hiLevel12_525
#print axioms hiLevel12_526
#print axioms hiLevel12_527
#print axioms hiLevel12_528
#print axioms hiLevel12_529
#print axioms hiLevel12_530
#print axioms hiLevel12_531
#print axioms hiLevel12_532
#print axioms hiLevel12_533
#print axioms hiLevel12_534
#print axioms hiLevel12_535
#print axioms hiLevel12_536
#print axioms hiLevel12_537
#print axioms hiLevel12_538
#print axioms hiLevel12_539
#print axioms hiLevel12_540
#print axioms hiLevel12_541
#print axioms hiLevel12_542
#print axioms hiLevel12_543
#print axioms hiLevel12_544
#print axioms hiLevel12_545
#print axioms hiLevel12_546
#print axioms hiLevel12_547
#print axioms hiLevel12_548
#print axioms hiLevel12_549
#print axioms hiLevel12_550
#print axioms hiLevel12_551
#print axioms hiLevel12_552
#print axioms hiLevel12_553
#print axioms hiLevel12_554
#print axioms hiLevel12_555
#print axioms hiLevel12_556
#print axioms hiLevel12_557
#print axioms hiLevel12_558
#print axioms hiLevel12_559
#print axioms hiLevel12_560
#print axioms hiLevel12_561
#print axioms hiLevel12_562
#print axioms hiLevel12_563
#print axioms hiLevel12_564
#print axioms hiLevel12_565
#print axioms hiLevel12_566
#print axioms hiLevel12_567
#print axioms hiLevel12_568
#print axioms hiLevel12_569
#print axioms hiLevel12_570
#print axioms hiLevel12_571
#print axioms hiLevel12_572
#print axioms hiLevel12_573
#print axioms hiLevel12_574
#print axioms hiLevel12_575
#print axioms hiLevel12_576
#print axioms hiLevel12_577
#print axioms hiLevel12_578
#print axioms hiLevel12_579
#print axioms hiLevel12_580
#print axioms hiLevel12_581
#print axioms hiLevel12_582
#print axioms hiLevel12_583
#print axioms hiLevel12_584
#print axioms hiLevel12_585
#print axioms hiLevel12_586
#print axioms hiLevel12_587
#print axioms hiLevel12_588
#print axioms hiLevel12_589
#print axioms hiLevel12_590
#print axioms hiLevel12_591
#print axioms hiLevel12_592
#print axioms hiLevel12_593
#print axioms hiLevel12_594
#print axioms hiLevel12_595
#print axioms hiLevel12_596
#print axioms hiLevel12_597
#print axioms hiLevel12_598
#print axioms hiLevel12_599
#print axioms hiLevel12_600
#print axioms hiLevel12_601
#print axioms hiLevel12_602
#print axioms hiLevel12_603
#print axioms hiLevel12_604
#print axioms hiLevel12_605
#print axioms hiLevel12_606
#print axioms hiLevel12_607
#print axioms hiLevel12_608
#print axioms hiLevel12_609
#print axioms hiLevel12_610
#print axioms hiLevel12_611
#print axioms hiLevel12_612
#print axioms hiLevel12_613
#print axioms hiLevel12_614
#print axioms hiLevel12_615
#print axioms hiLevel12_616
#print axioms hiLevel12_617
#print axioms lowComplete12
#print axioms highComplete12
end OeisA245212
