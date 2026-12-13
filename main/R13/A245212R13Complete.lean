import A245212R12All
import A245212R13Join
import A245212R13Sprints
import A245212R13Low0
import A245212R13Low1
import A245212R13Low2
import A245212R13Low3
import A245212R13Low4
import A245212R13Low5
import A245212R13Low6
import A245212R13Low7
import A245212R13Low8
import A245212R13Low9
import A245212R13Low10
import A245212R13Low11
import A245212R13Low12
import A245212R13Low13
import A245212R13Low14
import A245212R13Low15
import A245212R13Low16
import A245212R13Low17
import A245212R13Low18
import A245212R13Low19
import A245212R13Low20
import A245212R13Low21
import A245212R13Low22
import A245212R13Low23
import A245212R13Low24
import A245212R13Low25
import A245212R13Low26
import A245212R13Low27
import A245212R13Low28
import A245212R13Low29
import A245212R13Low30
import A245212R13Low31
import A245212R13Low32
import A245212R13Low33
import A245212R13Low34
import A245212R13Low35
import A245212R13Low36
import A245212R13Low37
import A245212R13Low38
import A245212R13Low39
import A245212R13High201
import A245212R13High276
import A245212R13High366
import A245212R13High465
import A245212R13High546

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option maxHeartbeats 60000000
/-- The largest mixed row here starts just above a pole. These are
indices of the progression r=4j+1, not an external prime cap. -/
theorem long_2112_row13 :
    runPart13 130 89 349801 4854050628 14557956879 45=true :=
  (combineRun13 130 89 349801 4854050628 14557956879 44 (by decide)
   (combineRun13 130 89 349801 4854050628 7278978439 43 (by decide)
   (combineRun13 130 89 349801 4854050628 3639489219 42 (by decide)
   (combineRun13 130 89 349801 4854050628 1819744609 41 (by decide)
   (combineRun13 130 89 349801 4854050628 909872304 40 (by decide)
   (combineRun13 130 89 349801 4854050628 454936152 39 (by decide)
   (combineRun13 130 89 349801 4854050628 227468076 38 (by decide)
   (combineRun13 130 89 349801 4854050628 113734038 37 (by decide)
   (combineRun13 130 89 349801 4854050628 56867019 36 (by decide)
   (combineRun13 130 89 349801 4854050628 28433509 35 (by decide)
   (combineRun13 130 89 349801 4854050628 14216754 34 (by decide)
   sweepPrefix13_130_89_349801_4854050628
   (combineRun13 130 89 349801 4861159005 7108377 33 (by decide)
   sweepPrefix13_130_89_349801_4861159005
   (combineRun13 130 89 349801 4864713193 3554189 32 (by decide)
   (combineRun13 130 89 349801 4864713193 1777094 31 (by decide)
   sweepPrefix13_130_89_349801_4864713193
   (combineRun13 130 89 349801 4865601740 888547 30 (by decide)
   (combineRun13 130 89 349801 4865601740 444273 29 (by decide)
   (combineRun13 130 89 349801 4865601740 222136 28 (by decide)
   (combineRun13 130 89 349801 4865601740 111068 27 (by decide)
   sweepPrefix13_130_89_349801_4865601740
   (combineRun13 130 89 349801 4865657274 55534 26 (by decide)
   sweepPrefix13_130_89_349801_4865657274
   (combineRun13 130 89 349801 4865685041 27767 25 (by decide)
   sweepPrefix13_130_89_349801_4865685041
   (combineRun13 130 89 349801 4865698924 13884 24 (by decide)
   sweepPrefix13_130_89_349801_4865698924
   (combineRun13 130 89 349801 4865705866 6942 23 (by decide)
   sweepPrefix13_130_89_349801_4865705866
   (combineRun13 130 89 349801 4865709337 3471 22 (by decide)
   sweepPrefix13_130_89_349801_4865709337
   proof13_13item2))))))
   (combineRun13 130 89 349801 4865712808 111068 27 (by decide)
   (combineRun13 130 89 349801 4865712808 55534 26 (by decide)
   proof13_13item3
   proof13_13item4)
   (combineRun13 130 89 349801 4865768342 55534 26 (by decide)
   (combineRun13 130 89 349801 4865768342 27767 25 (by decide)
   proof13_13item5
   proof13_13item6)
   proof13_13item7)))
   (combineRun13 130 89 349801 4865823876 222137 28 (by decide)
   (combineRun13 130 89 349801 4865823876 111068 27 (by decide)
   (combineRun13 130 89 349801 4865823876 55534 26 (by decide)
   proof13_13item8
   proof13_13item9)
   (combineRun13 130 89 349801 4865879410 55534 26 (by decide)
   proof13_13item10
   proof13_13item11))
   (combineRun13 130 89 349801 4865934944 111069 27 (by decide)
   (combineRun13 130 89 349801 4865934944 55534 26 (by decide)
   proof13_13item12
   proof13_13item13)
   (combineRun13 130 89 349801 4865990478 55535 26 (by decide)
   proof13_13item14
   proof13_13item15))))
   (combineRun13 130 89 349801 4866046013 444274 29 (by decide)
   (combineRun13 130 89 349801 4866046013 222137 28 (by decide)
   (combineRun13 130 89 349801 4866046013 111068 27 (by decide)
   (combineRun13 130 89 349801 4866046013 55534 26 (by decide)
   proof13_13item16
   proof13_13item17)
   (combineRun13 130 89 349801 4866101547 55534 26 (by decide)
   proof13_13item18
   proof13_13item19))
   (combineRun13 130 89 349801 4866157081 111069 27 (by decide)
   (combineRun13 130 89 349801 4866157081 55534 26 (by decide)
   proof13_13item20
   proof13_13item21)
   (combineRun13 130 89 349801 4866212615 55535 26 (by decide)
   proof13_13item22
   proof13_13item23)))
   (combineRun13 130 89 349801 4866268150 222137 28 (by decide)
   (combineRun13 130 89 349801 4866268150 111068 27 (by decide)
   (combineRun13 130 89 349801 4866268150 55534 26 (by decide)
   proof13_13item24
   proof13_13item25)
   (combineRun13 130 89 349801 4866323684 55534 26 (by decide)
   proof13_13item26
   proof13_13item27))
   (combineRun13 130 89 349801 4866379218 111069 27 (by decide)
   (combineRun13 130 89 349801 4866379218 55534 26 (by decide)
   proof13_13item28
   proof13_13item29)
   (combineRun13 130 89 349801 4866434752 55535 26 (by decide)
   proof13_13item30
   proof13_13item31))))))
   (combineRun13 130 89 349801 4866490287 1777095 31 (by decide)
   (combineRun13 130 89 349801 4866490287 888547 30 (by decide)
   (combineRun13 130 89 349801 4866490287 444273 29 (by decide)
   (combineRun13 130 89 349801 4866490287 222136 28 (by decide)
   (combineRun13 130 89 349801 4866490287 111068 27 (by decide)
   (combineRun13 130 89 349801 4866490287 55534 26 (by decide)
   proof13_13item32
   proof13_13item33)
   (combineRun13 130 89 349801 4866545821 55534 26 (by decide)
   proof13_13item34
   proof13_13item35))
   (combineRun13 130 89 349801 4866601355 111068 27 (by decide)
   (combineRun13 130 89 349801 4866601355 55534 26 (by decide)
   proof13_13item36
   proof13_13item37)
   (combineRun13 130 89 349801 4866656889 55534 26 (by decide)
   proof13_13item38
   proof13_13item39)))
   (combineRun13 130 89 349801 4866712423 222137 28 (by decide)
   (combineRun13 130 89 349801 4866712423 111068 27 (by decide)
   (combineRun13 130 89 349801 4866712423 55534 26 (by decide)
   proof13_13item40
   proof13_13item41)
   (combineRun13 130 89 349801 4866767957 55534 26 (by decide)
   proof13_13item42
   proof13_13item43))
   (combineRun13 130 89 349801 4866823491 111069 27 (by decide)
   (combineRun13 130 89 349801 4866823491 55534 26 (by decide)
   proof13_13item44
   proof13_13item45)
   (combineRun13 130 89 349801 4866879025 55535 26 (by decide)
   proof13_13item46
   proof13_13item47))))
   (combineRun13 130 89 349801 4866934560 444274 29 (by decide)
   (combineRun13 130 89 349801 4866934560 222137 28 (by decide)
   (combineRun13 130 89 349801 4866934560 111068 27 (by decide)
   (combineRun13 130 89 349801 4866934560 55534 26 (by decide)
   proof13_13item48
   proof13_13item49)
   (combineRun13 130 89 349801 4866990094 55534 26 (by decide)
   proof13_13item50
   proof13_13item51))
   (combineRun13 130 89 349801 4867045628 111069 27 (by decide)
   (combineRun13 130 89 349801 4867045628 55534 26 (by decide)
   proof13_13item52
   proof13_13item53)
   (combineRun13 130 89 349801 4867101162 55535 26 (by decide)
   proof13_13item54
   proof13_13item55)))
   (combineRun13 130 89 349801 4867156697 222137 28 (by decide)
   (combineRun13 130 89 349801 4867156697 111068 27 (by decide)
   (combineRun13 130 89 349801 4867156697 55534 26 (by decide)
   proof13_13item56
   proof13_13item57)
   (combineRun13 130 89 349801 4867212231 55534 26 (by decide)
   proof13_13item58
   proof13_13item59))
   (combineRun13 130 89 349801 4867267765 111069 27 (by decide)
   (combineRun13 130 89 349801 4867267765 55534 26 (by decide)
   proof13_13item60
   proof13_13item61)
   (combineRun13 130 89 349801 4867323299 55535 26 (by decide)
   proof13_13item62
   proof13_13item63)))))
   (combineRun13 130 89 349801 4867378834 888548 30 (by decide)
   (combineRun13 130 89 349801 4867378834 444274 29 (by decide)
   (combineRun13 130 89 349801 4867378834 222137 28 (by decide)
   (combineRun13 130 89 349801 4867378834 111068 27 (by decide)
   (combineRun13 130 89 349801 4867378834 55534 26 (by decide)
   proof13_13item64
   proof13_13item65)
   (combineRun13 130 89 349801 4867434368 55534 26 (by decide)
   proof13_13item66
   proof13_13item67))
   (combineRun13 130 89 349801 4867489902 111069 27 (by decide)
   (combineRun13 130 89 349801 4867489902 55534 26 (by decide)
   proof13_13item68
   proof13_13item69)
   (combineRun13 130 89 349801 4867545436 55535 26 (by decide)
   proof13_13item70
   proof13_13item71)))
   (combineRun13 130 89 349801 4867600971 222137 28 (by decide)
   (combineRun13 130 89 349801 4867600971 111068 27 (by decide)
   (combineRun13 130 89 349801 4867600971 55534 26 (by decide)
   proof13_13item72
   proof13_13item73)
   (combineRun13 130 89 349801 4867656505 55534 26 (by decide)
   proof13_13item74
   proof13_13item75))
   (combineRun13 130 89 349801 4867712039 111069 27 (by decide)
   (combineRun13 130 89 349801 4867712039 55534 26 (by decide)
   proof13_13item76
   proof13_13item77)
   (combineRun13 130 89 349801 4867767573 55535 26 (by decide)
   proof13_13item78
   proof13_13item79))))
   (combineRun13 130 89 349801 4867823108 444274 29 (by decide)
   (combineRun13 130 89 349801 4867823108 222137 28 (by decide)
   (combineRun13 130 89 349801 4867823108 111068 27 (by decide)
   (combineRun13 130 89 349801 4867823108 55534 26 (by decide)
   proof13_13item80
   proof13_13item81)
   (combineRun13 130 89 349801 4867878642 55534 26 (by decide)
   proof13_13item82
   proof13_13item83))
   (combineRun13 130 89 349801 4867934176 111069 27 (by decide)
   (combineRun13 130 89 349801 4867934176 55534 26 (by decide)
   proof13_13item84
   proof13_13item85)
   (combineRun13 130 89 349801 4867989710 55535 26 (by decide)
   proof13_13item86
   proof13_13item87)))
   (combineRun13 130 89 349801 4868045245 222137 28 (by decide)
   (combineRun13 130 89 349801 4868045245 111068 27 (by decide)
   (combineRun13 130 89 349801 4868045245 55534 26 (by decide)
   proof13_13item88
   proof13_13item89)
   (combineRun13 130 89 349801 4868100779 55534 26 (by decide)
   proof13_13item90
   proof13_13item91))
   (combineRun13 130 89 349801 4868156313 111069 27 (by decide)
   (combineRun13 130 89 349801 4868156313 55534 26 (by decide)
   proof13_13item92
   proof13_13item93)
   (combineRun13 130 89 349801 4868211847 55535 26 (by decide)
   proof13_13item94
   proof13_13item95)))))))))
   (combineRun13 130 89 349801 4868267382 14216755 34 (by decide)
   (combineRun13 130 89 349801 4868267382 7108377 33 (by decide)
   (combineRun13 130 89 349801 4868267382 3554188 32 (by decide)
   (combineRun13 130 89 349801 4868267382 1777094 31 (by decide)
   (combineRun13 130 89 349801 4868267382 888547 30 (by decide)
   (combineRun13 130 89 349801 4868267382 444273 29 (by decide)
   (combineRun13 130 89 349801 4868267382 222136 28 (by decide)
   (combineRun13 130 89 349801 4868267382 111068 27 (by decide)
   (combineRun13 130 89 349801 4868267382 55534 26 (by decide)
   proof13_13item96
   proof13_13item97)
   (combineRun13 130 89 349801 4868322916 55534 26 (by decide)
   proof13_13item98
   proof13_13item99))
   (combineRun13 130 89 349801 4868378450 111068 27 (by decide)
   (combineRun13 130 89 349801 4868378450 55534 26 (by decide)
   proof13_13item100
   proof13_13item101)
   (combineRun13 130 89 349801 4868433984 55534 26 (by decide)
   proof13_13item102
   proof13_13item103)))
   (combineRun13 130 89 349801 4868489518 222137 28 (by decide)
   (combineRun13 130 89 349801 4868489518 111068 27 (by decide)
   (combineRun13 130 89 349801 4868489518 55534 26 (by decide)
   proof13_13item104
   proof13_13item105)
   (combineRun13 130 89 349801 4868545052 55534 26 (by decide)
   proof13_13item106
   proof13_13item107))
   (combineRun13 130 89 349801 4868600586 111069 27 (by decide)
   (combineRun13 130 89 349801 4868600586 55534 26 (by decide)
   proof13_13item108
   proof13_13item109)
   (combineRun13 130 89 349801 4868656120 55535 26 (by decide)
   proof13_13item110
   proof13_13item111))))
   (combineRun13 130 89 349801 4868711655 444274 29 (by decide)
   (combineRun13 130 89 349801 4868711655 222137 28 (by decide)
   (combineRun13 130 89 349801 4868711655 111068 27 (by decide)
   (combineRun13 130 89 349801 4868711655 55534 26 (by decide)
   proof13_13item112
   proof13_13item113)
   (combineRun13 130 89 349801 4868767189 55534 26 (by decide)
   proof13_13item114
   proof13_13item115))
   (combineRun13 130 89 349801 4868822723 111069 27 (by decide)
   (combineRun13 130 89 349801 4868822723 55534 26 (by decide)
   proof13_13item116
   proof13_13item117)
   (combineRun13 130 89 349801 4868878257 55535 26 (by decide)
   proof13_13item118
   proof13_13item119)))
   (combineRun13 130 89 349801 4868933792 222137 28 (by decide)
   (combineRun13 130 89 349801 4868933792 111068 27 (by decide)
   (combineRun13 130 89 349801 4868933792 55534 26 (by decide)
   proof13_13item120
   proof13_13item121)
   (combineRun13 130 89 349801 4868989326 55534 26 (by decide)
   proof13_13item122
   proof13_13item123))
   (combineRun13 130 89 349801 4869044860 111069 27 (by decide)
   (combineRun13 130 89 349801 4869044860 55534 26 (by decide)
   proof13_13item124
   proof13_13item125)
   (combineRun13 130 89 349801 4869100394 55535 26 (by decide)
   proof13_13item126
   proof13_13item127)))))
   (combineRun13 130 89 349801 4869155929 888547 30 (by decide)
   (combineRun13 130 89 349801 4869155929 444273 29 (by decide)
   (combineRun13 130 89 349801 4869155929 222136 28 (by decide)
   (combineRun13 130 89 349801 4869155929 111068 27 (by decide)
   (combineRun13 130 89 349801 4869155929 55534 26 (by decide)
   proof13_13item128
   proof13_13item129)
   (combineRun13 130 89 349801 4869211463 55534 26 (by decide)
   proof13_13item130
   proof13_13item131))
   (combineRun13 130 89 349801 4869266997 111068 27 (by decide)
   (combineRun13 130 89 349801 4869266997 55534 26 (by decide)
   proof13_13item132
   proof13_13item133)
   (combineRun13 130 89 349801 4869322531 55534 26 (by decide)
   proof13_13item134
   proof13_13item135)))
   (combineRun13 130 89 349801 4869378065 222137 28 (by decide)
   (combineRun13 130 89 349801 4869378065 111068 27 (by decide)
   (combineRun13 130 89 349801 4869378065 55534 26 (by decide)
   proof13_13item136
   proof13_13item137)
   (combineRun13 130 89 349801 4869433599 55534 26 (by decide)
   proof13_13item138
   proof13_13item139))
   (combineRun13 130 89 349801 4869489133 111069 27 (by decide)
   (combineRun13 130 89 349801 4869489133 55534 26 (by decide)
   proof13_13item140
   proof13_13item141)
   (combineRun13 130 89 349801 4869544667 55535 26 (by decide)
   proof13_13item142
   proof13_13item143))))
   (combineRun13 130 89 349801 4869600202 444274 29 (by decide)
   (combineRun13 130 89 349801 4869600202 222137 28 (by decide)
   (combineRun13 130 89 349801 4869600202 111068 27 (by decide)
   (combineRun13 130 89 349801 4869600202 55534 26 (by decide)
   proof13_13item144
   proof13_13item145)
   (combineRun13 130 89 349801 4869655736 55534 26 (by decide)
   proof13_13item146
   proof13_13item147))
   (combineRun13 130 89 349801 4869711270 111069 27 (by decide)
   (combineRun13 130 89 349801 4869711270 55534 26 (by decide)
   proof13_13item148
   proof13_13item149)
   (combineRun13 130 89 349801 4869766804 55535 26 (by decide)
   proof13_13item150
   proof13_13item151)))
   (combineRun13 130 89 349801 4869822339 222137 28 (by decide)
   (combineRun13 130 89 349801 4869822339 111068 27 (by decide)
   (combineRun13 130 89 349801 4869822339 55534 26 (by decide)
   proof13_13item152
   proof13_13item153)
   (combineRun13 130 89 349801 4869877873 55534 26 (by decide)
   proof13_13item154
   proof13_13item155))
   (combineRun13 130 89 349801 4869933407 111069 27 (by decide)
   (combineRun13 130 89 349801 4869933407 55534 26 (by decide)
   proof13_13item156
   proof13_13item157)
   (combineRun13 130 89 349801 4869988941 55535 26 (by decide)
   proof13_13item158
   proof13_13item159))))))
   (combineRun13 130 89 349801 4870044476 1777094 31 (by decide)
   (combineRun13 130 89 349801 4870044476 888547 30 (by decide)
   (combineRun13 130 89 349801 4870044476 444273 29 (by decide)
   (combineRun13 130 89 349801 4870044476 222136 28 (by decide)
   (combineRun13 130 89 349801 4870044476 111068 27 (by decide)
   (combineRun13 130 89 349801 4870044476 55534 26 (by decide)
   proof13_13item160
   proof13_13item161)
   (combineRun13 130 89 349801 4870100010 55534 26 (by decide)
   proof13_13item162
   proof13_13item163))
   (combineRun13 130 89 349801 4870155544 111068 27 (by decide)
   (combineRun13 130 89 349801 4870155544 55534 26 (by decide)
   proof13_13item164
   proof13_13item165)
   (combineRun13 130 89 349801 4870211078 55534 26 (by decide)
   proof13_13item166
   proof13_13item167)))
   (combineRun13 130 89 349801 4870266612 222137 28 (by decide)
   (combineRun13 130 89 349801 4870266612 111068 27 (by decide)
   (combineRun13 130 89 349801 4870266612 55534 26 (by decide)
   proof13_13item168
   proof13_13item169)
   (combineRun13 130 89 349801 4870322146 55534 26 (by decide)
   proof13_13item170
   proof13_13item171))
   (combineRun13 130 89 349801 4870377680 111069 27 (by decide)
   (combineRun13 130 89 349801 4870377680 55534 26 (by decide)
   proof13_13item172
   proof13_13item173)
   (combineRun13 130 89 349801 4870433214 55535 26 (by decide)
   proof13_13item174
   proof13_13item175))))
   (combineRun13 130 89 349801 4870488749 444274 29 (by decide)
   (combineRun13 130 89 349801 4870488749 222137 28 (by decide)
   (combineRun13 130 89 349801 4870488749 111068 27 (by decide)
   (combineRun13 130 89 349801 4870488749 55534 26 (by decide)
   proof13_13item176
   proof13_13item177)
   (combineRun13 130 89 349801 4870544283 55534 26 (by decide)
   proof13_13item178
   proof13_13item179))
   (combineRun13 130 89 349801 4870599817 111069 27 (by decide)
   (combineRun13 130 89 349801 4870599817 55534 26 (by decide)
   proof13_13item180
   proof13_13item181)
   proof13_13item182))
   (combineRun13 130 89 349801 4870710886 222137 28 (by decide)
   (combineRun13 130 89 349801 4870710886 111068 27 (by decide)
   proof13_13item183
   (combineRun13 130 89 349801 4870766420 55534 26 (by decide)
   proof13_13item184
   proof13_13item185))
   (combineRun13 130 89 349801 4870821954 111069 27 (by decide)
   proof13_13item186
   proof13_13item187))))
   (combineRun13 130 89 349801 4870933023 888547 30 (by decide)
   (combineRun13 130 89 349801 4870933023 444273 29 (by decide)
   (combineRun13 130 89 349801 4870933023 222136 28 (by decide)
   (combineRun13 130 89 349801 4870933023 111068 27 (by decide)
   (combineRun13 130 89 349801 4870933023 55534 26 (by decide)
   proof13_13item188
   proof13_13item189)
   proof13_13item190)
   (combineRun13 130 89 349801 4871044091 111068 27 (by decide)
   proof13_13item191
   proof13_13item192))
   (combineRun13 130 89 349801 4871155159 222137 28 (by decide)
   (combineRun13 130 89 349801 4871155159 111068 27 (by decide)
   proof13_13item193
   proof13_13item194)
   (combineRun13 130 89 349801 4871266227 111069 27 (by decide)
   proof13_13item195
   proof13_13item196)))
   (combineRun13 130 89 349801 4871377296 444274 29 (by decide)
   (combineRun13 130 89 349801 4871377296 222137 28 (by decide)
   (combineRun13 130 89 349801 4871377296 111068 27 (by decide)
   proof13_13item197
   proof13_13item198)
   (combineRun13 130 89 349801 4871488364 111069 27 (by decide)
   proof13_13item199
   proof13_13item200))
   (combineRun13 130 89 349801 4871599433 222137 28 (by decide)
   (combineRun13 130 89 349801 4871599433 111068 27 (by decide)
   proof13_13item201
   proof13_13item202)
   (combineRun13 130 89 349801 4871710501 111069 27 (by decide)
   proof13_13item203
   proof13_13item204))))))
   (combineRun13 130 89 349801 4871821570 3554189 32 (by decide)
   (combineRun13 130 89 349801 4871821570 1777094 31 (by decide)
   (combineRun13 130 89 349801 4871821570 888547 30 (by decide)
   (combineRun13 130 89 349801 4871821570 444273 29 (by decide)
   (combineRun13 130 89 349801 4871821570 222136 28 (by decide)
   (combineRun13 130 89 349801 4871821570 111068 27 (by decide)
   proof13_13item205
   proof13_13item206)
   (combineRun13 130 89 349801 4871932638 111068 27 (by decide)
   proof13_13item207
   proof13_13item208))
   (combineRun13 130 89 349801 4872043706 222137 28 (by decide)
   (combineRun13 130 89 349801 4872043706 111068 27 (by decide)
   proof13_13item209
   proof13_13item210)
   (combineRun13 130 89 349801 4872154774 111069 27 (by decide)
   proof13_13item211
   proof13_13item212)))
   (combineRun13 130 89 349801 4872265843 444274 29 (by decide)
   (combineRun13 130 89 349801 4872265843 222137 28 (by decide)
   (combineRun13 130 89 349801 4872265843 111068 27 (by decide)
   proof13_13item213
   proof13_13item214)
   (combineRun13 130 89 349801 4872376911 111069 27 (by decide)
   proof13_13item215
   proof13_13item216))
   (combineRun13 130 89 349801 4872487980 222137 28 (by decide)
   (combineRun13 130 89 349801 4872487980 111068 27 (by decide)
   proof13_13item217
   proof13_13item218)
   (combineRun13 130 89 349801 4872599048 111069 27 (by decide)
   proof13_13item219
   proof13_13item220))))
   (combineRun13 130 89 349801 4872710117 888547 30 (by decide)
   (combineRun13 130 89 349801 4872710117 444273 29 (by decide)
   (combineRun13 130 89 349801 4872710117 222136 28 (by decide)
   (combineRun13 130 89 349801 4872710117 111068 27 (by decide)
   proof13_13item221
   proof13_13item222)
   (combineRun13 130 89 349801 4872821185 111068 27 (by decide)
   proof13_13item223
   proof13_13item224))
   (combineRun13 130 89 349801 4872932253 222137 28 (by decide)
   (combineRun13 130 89 349801 4872932253 111068 27 (by decide)
   proof13_13item225
   proof13_13item226)
   (combineRun13 130 89 349801 4873043321 111069 27 (by decide)
   proof13_13item227
   proof13_13item228)))
   (combineRun13 130 89 349801 4873154390 444274 29 (by decide)
   (combineRun13 130 89 349801 4873154390 222137 28 (by decide)
   (combineRun13 130 89 349801 4873154390 111068 27 (by decide)
   proof13_13item229
   proof13_13item230)
   (combineRun13 130 89 349801 4873265458 111069 27 (by decide)
   proof13_13item231
   proof13_13item232))
   (combineRun13 130 89 349801 4873376527 222137 28 (by decide)
   (combineRun13 130 89 349801 4873376527 111068 27 (by decide)
   proof13_13item233
   proof13_13item234)
   (combineRun13 130 89 349801 4873487595 111069 27 (by decide)
   proof13_13item235
   proof13_13item236)))))
   (combineRun13 130 89 349801 4873598664 1777095 31 (by decide)
   (combineRun13 130 89 349801 4873598664 888547 30 (by decide)
   (combineRun13 130 89 349801 4873598664 444273 29 (by decide)
   (combineRun13 130 89 349801 4873598664 222136 28 (by decide)
   (combineRun13 130 89 349801 4873598664 111068 27 (by decide)
   proof13_13item237
   proof13_13item238)
   (combineRun13 130 89 349801 4873709732 111068 27 (by decide)
   proof13_13item239
   proof13_13item240))
   (combineRun13 130 89 349801 4873820800 222137 28 (by decide)
   (combineRun13 130 89 349801 4873820800 111068 27 (by decide)
   proof13_13item241
   proof13_13item242)
   (combineRun13 130 89 349801 4873931868 111069 27 (by decide)
   proof13_13item243
   proof13_13item244)))
   (combineRun13 130 89 349801 4874042937 444274 29 (by decide)
   (combineRun13 130 89 349801 4874042937 222137 28 (by decide)
   (combineRun13 130 89 349801 4874042937 111068 27 (by decide)
   proof13_13item245
   proof13_13item246)
   (combineRun13 130 89 349801 4874154005 111069 27 (by decide)
   proof13_13item247
   proof13_13item248))
   (combineRun13 130 89 349801 4874265074 222137 28 (by decide)
   (combineRun13 130 89 349801 4874265074 111068 27 (by decide)
   proof13_13item249
   proof13_13item250)
   (combineRun13 130 89 349801 4874376142 111069 27 (by decide)
   proof13_13item251
   proof13_13item252))))
   (combineRun13 130 89 349801 4874487211 888548 30 (by decide)
   (combineRun13 130 89 349801 4874487211 444274 29 (by decide)
   (combineRun13 130 89 349801 4874487211 222137 28 (by decide)
   (combineRun13 130 89 349801 4874487211 111068 27 (by decide)
   proof13_13item253
   proof13_13item254)
   (combineRun13 130 89 349801 4874598279 111069 27 (by decide)
   proof13_13item255
   proof13_13item256))
   (combineRun13 130 89 349801 4874709348 222137 28 (by decide)
   (combineRun13 130 89 349801 4874709348 111068 27 (by decide)
   proof13_13item257
   proof13_13item258)
   (combineRun13 130 89 349801 4874820416 111069 27 (by decide)
   proof13_13item259
   proof13_13item260)))
   (combineRun13 130 89 349801 4874931485 444274 29 (by decide)
   (combineRun13 130 89 349801 4874931485 222137 28 (by decide)
   (combineRun13 130 89 349801 4874931485 111068 27 (by decide)
   proof13_13item261
   proof13_13item262)
   (combineRun13 130 89 349801 4875042553 111069 27 (by decide)
   proof13_13item263
   proof13_13item264))
   (combineRun13 130 89 349801 4875153622 222137 28 (by decide)
   (combineRun13 130 89 349801 4875153622 111068 27 (by decide)
   proof13_13item265
   proof13_13item266)
   (combineRun13 130 89 349801 4875264690 111069 27 (by decide)
   proof13_13item267
   proof13_13item268)))))))
   (combineRun13 130 89 349801 4875375759 7108378 33 (by decide)
   (combineRun13 130 89 349801 4875375759 3554189 32 (by decide)
   (combineRun13 130 89 349801 4875375759 1777094 31 (by decide)
   (combineRun13 130 89 349801 4875375759 888547 30 (by decide)
   (combineRun13 130 89 349801 4875375759 444273 29 (by decide)
   (combineRun13 130 89 349801 4875375759 222136 28 (by decide)
   (combineRun13 130 89 349801 4875375759 111068 27 (by decide)
   proof13_13item269
   proof13_13item270)
   (combineRun13 130 89 349801 4875486827 111068 27 (by decide)
   proof13_13item271
   proof13_13item272))
   (combineRun13 130 89 349801 4875597895 222137 28 (by decide)
   (combineRun13 130 89 349801 4875597895 111068 27 (by decide)
   proof13_13item273
   proof13_13item274)
   (combineRun13 130 89 349801 4875708963 111069 27 (by decide)
   proof13_13item275
   proof13_13item276)))
   (combineRun13 130 89 349801 4875820032 444274 29 (by decide)
   (combineRun13 130 89 349801 4875820032 222137 28 (by decide)
   (combineRun13 130 89 349801 4875820032 111068 27 (by decide)
   proof13_13item277
   proof13_13item278)
   (combineRun13 130 89 349801 4875931100 111069 27 (by decide)
   proof13_13item279
   proof13_13item280))
   (combineRun13 130 89 349801 4876042169 222137 28 (by decide)
   (combineRun13 130 89 349801 4876042169 111068 27 (by decide)
   proof13_13item281
   proof13_13item282)
   (combineRun13 130 89 349801 4876153237 111069 27 (by decide)
   proof13_13item283
   proof13_13item284))))
   (combineRun13 130 89 349801 4876264306 888547 30 (by decide)
   (combineRun13 130 89 349801 4876264306 444273 29 (by decide)
   (combineRun13 130 89 349801 4876264306 222136 28 (by decide)
   (combineRun13 130 89 349801 4876264306 111068 27 (by decide)
   proof13_13item285
   proof13_13item286)
   (combineRun13 130 89 349801 4876375374 111068 27 (by decide)
   proof13_13item287
   proof13_13item288))
   (combineRun13 130 89 349801 4876486442 222137 28 (by decide)
   (combineRun13 130 89 349801 4876486442 111068 27 (by decide)
   proof13_13item289
   proof13_13item290)
   (combineRun13 130 89 349801 4876597510 111069 27 (by decide)
   proof13_13item291
   proof13_13item292)))
   (combineRun13 130 89 349801 4876708579 444274 29 (by decide)
   (combineRun13 130 89 349801 4876708579 222137 28 (by decide)
   (combineRun13 130 89 349801 4876708579 111068 27 (by decide)
   proof13_13item293
   proof13_13item294)
   (combineRun13 130 89 349801 4876819647 111069 27 (by decide)
   proof13_13item295
   proof13_13item296))
   (combineRun13 130 89 349801 4876930716 222137 28 (by decide)
   (combineRun13 130 89 349801 4876930716 111068 27 (by decide)
   proof13_13item297
   proof13_13item298)
   (combineRun13 130 89 349801 4877041784 111069 27 (by decide)
   proof13_13item299
   proof13_13item300)))))
   (combineRun13 130 89 349801 4877152853 1777095 31 (by decide)
   (combineRun13 130 89 349801 4877152853 888547 30 (by decide)
   (combineRun13 130 89 349801 4877152853 444273 29 (by decide)
   (combineRun13 130 89 349801 4877152853 222136 28 (by decide)
   (combineRun13 130 89 349801 4877152853 111068 27 (by decide)
   proof13_13item301
   proof13_13item302)
   (combineRun13 130 89 349801 4877263921 111068 27 (by decide)
   proof13_13item303
   proof13_13item304))
   (combineRun13 130 89 349801 4877374989 222137 28 (by decide)
   (combineRun13 130 89 349801 4877374989 111068 27 (by decide)
   proof13_13item305
   proof13_13item306)
   (combineRun13 130 89 349801 4877486057 111069 27 (by decide)
   proof13_13item307
   proof13_13item308)))
   (combineRun13 130 89 349801 4877597126 444274 29 (by decide)
   (combineRun13 130 89 349801 4877597126 222137 28 (by decide)
   (combineRun13 130 89 349801 4877597126 111068 27 (by decide)
   proof13_13item309
   proof13_13item310)
   (combineRun13 130 89 349801 4877708194 111069 27 (by decide)
   proof13_13item311
   proof13_13item312))
   (combineRun13 130 89 349801 4877819263 222137 28 (by decide)
   (combineRun13 130 89 349801 4877819263 111068 27 (by decide)
   proof13_13item313
   proof13_13item314)
   proof13_13item315)))
   (combineRun13 130 89 349801 4878041400 888548 30 (by decide)
   (combineRun13 130 89 349801 4878041400 444274 29 (by decide)
   (combineRun13 130 89 349801 4878041400 222137 28 (by decide)
   proof13_13item316
   (combineRun13 130 89 349801 4878152468 111069 27 (by decide)
   proof13_13item317
   proof13_13item318))
   (combineRun13 130 89 349801 4878263537 222137 28 (by decide)
   proof13_13item319
   proof13_13item320))
   (combineRun13 130 89 349801 4878485674 444274 29 (by decide)
   (combineRun13 130 89 349801 4878485674 222137 28 (by decide)
   (combineRun13 130 89 349801 4878485674 111068 27 (by decide)
   proof13_13item321
   proof13_13item322)
   proof13_13item323)
   (combineRun13 130 89 349801 4878707811 222137 28 (by decide)
   proof13_13item324
   proof13_13item325)))))
   (combineRun13 130 89 349801 4878929948 3554189 32 (by decide)
   (combineRun13 130 89 349801 4878929948 1777094 31 (by decide)
   (combineRun13 130 89 349801 4878929948 888547 30 (by decide)
   (combineRun13 130 89 349801 4878929948 444273 29 (by decide)
   (combineRun13 130 89 349801 4878929948 222136 28 (by decide)
   proof13_13item326
   proof13_13item327)
   (combineRun13 130 89 349801 4879152084 222137 28 (by decide)
   proof13_13item328
   proof13_13item329))
   (combineRun13 130 89 349801 4879374221 444274 29 (by decide)
   (combineRun13 130 89 349801 4879374221 222137 28 (by decide)
   proof13_13item330
   proof13_13item331)
   (combineRun13 130 89 349801 4879596358 222137 28 (by decide)
   proof13_13item332
   proof13_13item333)))
   (combineRun13 130 89 349801 4879818495 888547 30 (by decide)
   (combineRun13 130 89 349801 4879818495 444273 29 (by decide)
   (combineRun13 130 89 349801 4879818495 222136 28 (by decide)
   proof13_13item334
   proof13_13item335)
   (combineRun13 130 89 349801 4880040631 222137 28 (by decide)
   proof13_13item336
   proof13_13item337))
   (combineRun13 130 89 349801 4880262768 444274 29 (by decide)
   (combineRun13 130 89 349801 4880262768 222137 28 (by decide)
   proof13_13item338
   proof13_13item339)
   (combineRun13 130 89 349801 4880484905 222137 28 (by decide)
   proof13_13item340
   proof13_13item341))))
   (combineRun13 130 89 349801 4880707042 1777095 31 (by decide)
   (combineRun13 130 89 349801 4880707042 888547 30 (by decide)
   (combineRun13 130 89 349801 4880707042 444273 29 (by decide)
   (combineRun13 130 89 349801 4880707042 222136 28 (by decide)
   proof13_13item342
   proof13_13item343)
   (combineRun13 130 89 349801 4880929178 222137 28 (by decide)
   proof13_13item344
   proof13_13item345))
   (combineRun13 130 89 349801 4881151315 444274 29 (by decide)
   (combineRun13 130 89 349801 4881151315 222137 28 (by decide)
   proof13_13item346
   proof13_13item347)
   (combineRun13 130 89 349801 4881373452 222137 28 (by decide)
   proof13_13item348
   proof13_13item349)))
   (combineRun13 130 89 349801 4881595589 888548 30 (by decide)
   (combineRun13 130 89 349801 4881595589 444274 29 (by decide)
   (combineRun13 130 89 349801 4881595589 222137 28 (by decide)
   proof13_13item350
   proof13_13item351)
   (combineRun13 130 89 349801 4881817726 222137 28 (by decide)
   proof13_13item352
   proof13_13item353))
   (combineRun13 130 89 349801 4882039863 444274 29 (by decide)
   (combineRun13 130 89 349801 4882039863 222137 28 (by decide)
   proof13_13item354
   proof13_13item355)
   (combineRun13 130 89 349801 4882262000 222137 28 (by decide)
   proof13_13item356
   proof13_13item357))))))))
   (combineRun13 130 89 349801 4882484137 28433510 35 (by decide)
   (combineRun13 130 89 349801 4882484137 14216755 34 (by decide)
   (combineRun13 130 89 349801 4882484137 7108377 33 (by decide)
   (combineRun13 130 89 349801 4882484137 3554188 32 (by decide)
   (combineRun13 130 89 349801 4882484137 1777094 31 (by decide)
   (combineRun13 130 89 349801 4882484137 888547 30 (by decide)
   (combineRun13 130 89 349801 4882484137 444273 29 (by decide)
   (combineRun13 130 89 349801 4882484137 222136 28 (by decide)
   proof13_13item358
   proof13_13item359)
   (combineRun13 130 89 349801 4882706273 222137 28 (by decide)
   proof13_13item360
   proof13_13item361))
   (combineRun13 130 89 349801 4882928410 444274 29 (by decide)
   (combineRun13 130 89 349801 4882928410 222137 28 (by decide)
   proof13_13item362
   proof13_13item363)
   (combineRun13 130 89 349801 4883150547 222137 28 (by decide)
   proof13_13item364
   proof13_13item365)))
   (combineRun13 130 89 349801 4883372684 888547 30 (by decide)
   (combineRun13 130 89 349801 4883372684 444273 29 (by decide)
   (combineRun13 130 89 349801 4883372684 222136 28 (by decide)
   proof13_13item366
   proof13_13item367)
   (combineRun13 130 89 349801 4883594820 222137 28 (by decide)
   proof13_13item368
   proof13_13item369))
   (combineRun13 130 89 349801 4883816957 444274 29 (by decide)
   (combineRun13 130 89 349801 4883816957 222137 28 (by decide)
   proof13_13item370
   proof13_13item371)
   (combineRun13 130 89 349801 4884039094 222137 28 (by decide)
   proof13_13item372
   proof13_13item373))))
   (combineRun13 130 89 349801 4884261231 1777094 31 (by decide)
   (combineRun13 130 89 349801 4884261231 888547 30 (by decide)
   (combineRun13 130 89 349801 4884261231 444273 29 (by decide)
   (combineRun13 130 89 349801 4884261231 222136 28 (by decide)
   proof13_13item374
   proof13_13item375)
   (combineRun13 130 89 349801 4884483367 222137 28 (by decide)
   proof13_13item376
   proof13_13item377))
   (combineRun13 130 89 349801 4884705504 444274 29 (by decide)
   (combineRun13 130 89 349801 4884705504 222137 28 (by decide)
   proof13_13item378
   proof13_13item379)
   (combineRun13 130 89 349801 4884927641 222137 28 (by decide)
   proof13_13item380
   proof13_13item381)))
   (combineRun13 130 89 349801 4885149778 888547 30 (by decide)
   (combineRun13 130 89 349801 4885149778 444273 29 (by decide)
   (combineRun13 130 89 349801 4885149778 222136 28 (by decide)
   proof13_13item382
   proof13_13item383)
   (combineRun13 130 89 349801 4885371914 222137 28 (by decide)
   proof13_13item384
   proof13_13item385))
   (combineRun13 130 89 349801 4885594051 444274 29 (by decide)
   (combineRun13 130 89 349801 4885594051 222137 28 (by decide)
   proof13_13item386
   proof13_13item387)
   (combineRun13 130 89 349801 4885816188 222137 28 (by decide)
   proof13_13item388
   proof13_13item389)))))
   (combineRun13 130 89 349801 4886038325 3554189 32 (by decide)
   (combineRun13 130 89 349801 4886038325 1777094 31 (by decide)
   (combineRun13 130 89 349801 4886038325 888547 30 (by decide)
   (combineRun13 130 89 349801 4886038325 444273 29 (by decide)
   (combineRun13 130 89 349801 4886038325 222136 28 (by decide)
   proof13_13item390
   proof13_13item391)
   (combineRun13 130 89 349801 4886260461 222137 28 (by decide)
   proof13_13item392
   proof13_13item393))
   (combineRun13 130 89 349801 4886482598 444274 29 (by decide)
   (combineRun13 130 89 349801 4886482598 222137 28 (by decide)
   proof13_13item394
   proof13_13item395)
   (combineRun13 130 89 349801 4886704735 222137 28 (by decide)
   proof13_13item396
   proof13_13item397)))
   (combineRun13 130 89 349801 4886926872 888547 30 (by decide)
   (combineRun13 130 89 349801 4886926872 444273 29 (by decide)
   (combineRun13 130 89 349801 4886926872 222136 28 (by decide)
   proof13_13item398
   proof13_13item399)
   (combineRun13 130 89 349801 4887149008 222137 28 (by decide)
   proof13_13item400
   proof13_13item401))
   (combineRun13 130 89 349801 4887371145 444274 29 (by decide)
   (combineRun13 130 89 349801 4887371145 222137 28 (by decide)
   proof13_13item402
   proof13_13item403)
   (combineRun13 130 89 349801 4887593282 222137 28 (by decide)
   proof13_13item404
   proof13_13item405))))
   (combineRun13 130 89 349801 4887815419 1777095 31 (by decide)
   (combineRun13 130 89 349801 4887815419 888547 30 (by decide)
   (combineRun13 130 89 349801 4887815419 444273 29 (by decide)
   (combineRun13 130 89 349801 4887815419 222136 28 (by decide)
   proof13_13item406
   proof13_13item407)
   (combineRun13 130 89 349801 4888037555 222137 28 (by decide)
   proof13_13item408
   proof13_13item409))
   (combineRun13 130 89 349801 4888259692 444274 29 (by decide)
   (combineRun13 130 89 349801 4888259692 222137 28 (by decide)
   proof13_13item410
   proof13_13item411)
   (combineRun13 130 89 349801 4888481829 222137 28 (by decide)
   proof13_13item412
   proof13_13item413)))
   (combineRun13 130 89 349801 4888703966 888548 30 (by decide)
   (combineRun13 130 89 349801 4888703966 444274 29 (by decide)
   (combineRun13 130 89 349801 4888703966 222137 28 (by decide)
   proof13_13item414
   proof13_13item415)
   proof13_13item416)
   (combineRun13 130 89 349801 4889148240 444274 29 (by decide)
   proof13_13item417
   proof13_13item418)))))
   (combineRun13 130 89 349801 4889592514 7108378 33 (by decide)
   (combineRun13 130 89 349801 4889592514 3554189 32 (by decide)
   (combineRun13 130 89 349801 4889592514 1777094 31 (by decide)
   (combineRun13 130 89 349801 4889592514 888547 30 (by decide)
   (combineRun13 130 89 349801 4889592514 444273 29 (by decide)
   proof13_13item419
   proof13_13item420)
   (combineRun13 130 89 349801 4890036787 444274 29 (by decide)
   proof13_13item421
   proof13_13item422))
   (combineRun13 130 89 349801 4890481061 888547 30 (by decide)
   (combineRun13 130 89 349801 4890481061 444273 29 (by decide)
   proof13_13item423
   proof13_13item424)
   (combineRun13 130 89 349801 4890925334 444274 29 (by decide)
   proof13_13item425
   proof13_13item426)))
   (combineRun13 130 89 349801 4891369608 1777095 31 (by decide)
   (combineRun13 130 89 349801 4891369608 888547 30 (by decide)
   (combineRun13 130 89 349801 4891369608 444273 29 (by decide)
   proof13_13item427
   proof13_13item428)
   (combineRun13 130 89 349801 4891813881 444274 29 (by decide)
   proof13_13item429
   proof13_13item430))
   (combineRun13 130 89 349801 4892258155 888548 30 (by decide)
   (combineRun13 130 89 349801 4892258155 444274 29 (by decide)
   proof13_13item431
   proof13_13item432)
   (combineRun13 130 89 349801 4892702429 444274 29 (by decide)
   proof13_13item433
   proof13_13item434))))
   (combineRun13 130 89 349801 4893146703 3554189 32 (by decide)
   (combineRun13 130 89 349801 4893146703 1777094 31 (by decide)
   (combineRun13 130 89 349801 4893146703 888547 30 (by decide)
   (combineRun13 130 89 349801 4893146703 444273 29 (by decide)
   proof13_13item435
   proof13_13item436)
   (combineRun13 130 89 349801 4893590976 444274 29 (by decide)
   proof13_13item437
   proof13_13item438))
   (combineRun13 130 89 349801 4894035250 888547 30 (by decide)
   (combineRun13 130 89 349801 4894035250 444273 29 (by decide)
   proof13_13item439
   proof13_13item440)
   (combineRun13 130 89 349801 4894479523 444274 29 (by decide)
   proof13_13item441
   proof13_13item442)))
   (combineRun13 130 89 349801 4894923797 1777095 31 (by decide)
   (combineRun13 130 89 349801 4894923797 888547 30 (by decide)
   (combineRun13 130 89 349801 4894923797 444273 29 (by decide)
   proof13_13item443
   proof13_13item444)
   (combineRun13 130 89 349801 4895368070 444274 29 (by decide)
   proof13_13item445
   proof13_13item446))
   (combineRun13 130 89 349801 4895812344 888548 30 (by decide)
   (combineRun13 130 89 349801 4895812344 444274 29 (by decide)
   proof13_13item447
   proof13_13item448)
   (combineRun13 130 89 349801 4896256618 444274 29 (by decide)
   proof13_13item449
   proof13_13item450))))))
   (combineRun13 130 89 349801 4896700892 14216755 34 (by decide)
   (combineRun13 130 89 349801 4896700892 7108377 33 (by decide)
   (combineRun13 130 89 349801 4896700892 3554188 32 (by decide)
   (combineRun13 130 89 349801 4896700892 1777094 31 (by decide)
   (combineRun13 130 89 349801 4896700892 888547 30 (by decide)
   (combineRun13 130 89 349801 4896700892 444273 29 (by decide)
   proof13_13item451
   proof13_13item452)
   (combineRun13 130 89 349801 4897145165 444274 29 (by decide)
   proof13_13item453
   proof13_13item454))
   (combineRun13 130 89 349801 4897589439 888547 30 (by decide)
   (combineRun13 130 89 349801 4897589439 444273 29 (by decide)
   proof13_13item455
   proof13_13item456)
   (combineRun13 130 89 349801 4898033712 444274 29 (by decide)
   proof13_13item457
   proof13_13item458)))
   (combineRun13 130 89 349801 4898477986 1777094 31 (by decide)
   (combineRun13 130 89 349801 4898477986 888547 30 (by decide)
   (combineRun13 130 89 349801 4898477986 444273 29 (by decide)
   proof13_13item459
   proof13_13item460)
   (combineRun13 130 89 349801 4898922259 444274 29 (by decide)
   proof13_13item461
   proof13_13item462))
   (combineRun13 130 89 349801 4899366533 888547 30 (by decide)
   (combineRun13 130 89 349801 4899366533 444273 29 (by decide)
   proof13_13item463
   proof13_13item464)
   (combineRun13 130 89 349801 4899810806 444274 29 (by decide)
   proof13_13item465
   proof13_13item466))))
   (combineRun13 130 89 349801 4900255080 3554189 32 (by decide)
   (combineRun13 130 89 349801 4900255080 1777094 31 (by decide)
   (combineRun13 130 89 349801 4900255080 888547 30 (by decide)
   (combineRun13 130 89 349801 4900255080 444273 29 (by decide)
   proof13_13item467
   proof13_13item468)
   (combineRun13 130 89 349801 4900699353 444274 29 (by decide)
   proof13_13item469
   proof13_13item470))
   (combineRun13 130 89 349801 4901143627 888547 30 (by decide)
   (combineRun13 130 89 349801 4901143627 444273 29 (by decide)
   proof13_13item471
   proof13_13item472)
   (combineRun13 130 89 349801 4901587900 444274 29 (by decide)
   proof13_13item473
   proof13_13item474)))
   (combineRun13 130 89 349801 4902032174 1777095 31 (by decide)
   (combineRun13 130 89 349801 4902032174 888547 30 (by decide)
   (combineRun13 130 89 349801 4902032174 444273 29 (by decide)
   proof13_13item475
   proof13_13item476)
   (combineRun13 130 89 349801 4902476447 444274 29 (by decide)
   proof13_13item477
   proof13_13item478))
   (combineRun13 130 89 349801 4902920721 888548 30 (by decide)
   (combineRun13 130 89 349801 4902920721 444274 29 (by decide)
   proof13_13item479
   proof13_13item480)
   (combineRun13 130 89 349801 4903364995 444274 29 (by decide)
   proof13_13item481
   proof13_13item482)))))
   (combineRun13 130 89 349801 4903809269 7108378 33 (by decide)
   (combineRun13 130 89 349801 4903809269 3554189 32 (by decide)
   (combineRun13 130 89 349801 4903809269 1777094 31 (by decide)
   (combineRun13 130 89 349801 4903809269 888547 30 (by decide)
   proof13_13item483
   (combineRun13 130 89 349801 4904253542 444274 29 (by decide)
   proof13_13item484
   proof13_13item485))
   (combineRun13 130 89 349801 4904697816 888547 30 (by decide)
   proof13_13item486
   proof13_13item487))
   (combineRun13 130 89 349801 4905586363 1777095 31 (by decide)
   (combineRun13 130 89 349801 4905586363 888547 30 (by decide)
   proof13_13item488
   proof13_13item489)
   (combineRun13 130 89 349801 4906474910 888548 30 (by decide)
   proof13_13item490
   proof13_13item491)))
   (combineRun13 130 89 349801 4907363458 3554189 32 (by decide)
   (combineRun13 130 89 349801 4907363458 1777094 31 (by decide)
   (combineRun13 130 89 349801 4907363458 888547 30 (by decide)
   proof13_13item492
   proof13_13item493)
   (combineRun13 130 89 349801 4908252005 888547 30 (by decide)
   proof13_13item494
   proof13_13item495))
   (combineRun13 130 89 349801 4909140552 1777095 31 (by decide)
   (combineRun13 130 89 349801 4909140552 888547 30 (by decide)
   proof13_13item496
   proof13_13item497)
   (combineRun13 130 89 349801 4910029099 888548 30 (by decide)
   proof13_13item498
   proof13_13item499)))))))
   (combineRun13 130 89 349801 4910917647 56867019 36 (by decide)
   (combineRun13 130 89 349801 4910917647 28433509 35 (by decide)
   (combineRun13 130 89 349801 4910917647 14216754 34 (by decide)
   (combineRun13 130 89 349801 4910917647 7108377 33 (by decide)
   (combineRun13 130 89 349801 4910917647 3554188 32 (by decide)
   (combineRun13 130 89 349801 4910917647 1777094 31 (by decide)
   (combineRun13 130 89 349801 4910917647 888547 30 (by decide)
   proof13_13item500
   proof13_13item501)
   (combineRun13 130 89 349801 4911806194 888547 30 (by decide)
   proof13_13item502
   proof13_13item503))
   (combineRun13 130 89 349801 4912694741 1777094 31 (by decide)
   (combineRun13 130 89 349801 4912694741 888547 30 (by decide)
   proof13_13item504
   proof13_13item505)
   (combineRun13 130 89 349801 4913583288 888547 30 (by decide)
   proof13_13item506
   proof13_13item507)))
   (combineRun13 130 89 349801 4914471835 3554189 32 (by decide)
   (combineRun13 130 89 349801 4914471835 1777094 31 (by decide)
   (combineRun13 130 89 349801 4914471835 888547 30 (by decide)
   proof13_13item508
   proof13_13item509)
   (combineRun13 130 89 349801 4915360382 888547 30 (by decide)
   proof13_13item510
   proof13_13item511))
   (combineRun13 130 89 349801 4916248929 1777095 31 (by decide)
   (combineRun13 130 89 349801 4916248929 888547 30 (by decide)
   proof13_13item512
   proof13_13item513)
   (combineRun13 130 89 349801 4917137476 888548 30 (by decide)
   proof13_13item514
   proof13_13item515))))
   (combineRun13 130 89 349801 4918026024 7108377 33 (by decide)
   (combineRun13 130 89 349801 4918026024 3554188 32 (by decide)
   (combineRun13 130 89 349801 4918026024 1777094 31 (by decide)
   (combineRun13 130 89 349801 4918026024 888547 30 (by decide)
   proof13_13item516
   proof13_13item517)
   (combineRun13 130 89 349801 4918914571 888547 30 (by decide)
   proof13_13item518
   proof13_13item519))
   (combineRun13 130 89 349801 4919803118 1777094 31 (by decide)
   (combineRun13 130 89 349801 4919803118 888547 30 (by decide)
   proof13_13item520
   proof13_13item521)
   (combineRun13 130 89 349801 4920691665 888547 30 (by decide)
   proof13_13item522
   proof13_13item523)))
   (combineRun13 130 89 349801 4921580212 3554189 32 (by decide)
   (combineRun13 130 89 349801 4921580212 1777094 31 (by decide)
   (combineRun13 130 89 349801 4921580212 888547 30 (by decide)
   proof13_13item524
   proof13_13item525)
   (combineRun13 130 89 349801 4922468759 888547 30 (by decide)
   proof13_13item526
   proof13_13item527))
   (combineRun13 130 89 349801 4923357306 1777095 31 (by decide)
   (combineRun13 130 89 349801 4923357306 888547 30 (by decide)
   proof13_13item528
   proof13_13item529)
   (combineRun13 130 89 349801 4924245853 888548 30 (by decide)
   proof13_13item530
   proof13_13item531)))))
   (combineRun13 130 89 349801 4925134401 14216755 34 (by decide)
   (combineRun13 130 89 349801 4925134401 7108377 33 (by decide)
   (combineRun13 130 89 349801 4925134401 3554188 32 (by decide)
   (combineRun13 130 89 349801 4925134401 1777094 31 (by decide)
   (combineRun13 130 89 349801 4925134401 888547 30 (by decide)
   proof13_13item532
   proof13_13item533)
   (combineRun13 130 89 349801 4926022948 888547 30 (by decide)
   proof13_13item534
   proof13_13item535))
   (combineRun13 130 89 349801 4926911495 1777094 31 (by decide)
   proof13_13item536
   proof13_13item537))
   (combineRun13 130 89 349801 4928688589 3554189 32 (by decide)
   (combineRun13 130 89 349801 4928688589 1777094 31 (by decide)
   proof13_13item538
   proof13_13item539)
   (combineRun13 130 89 349801 4930465683 1777095 31 (by decide)
   proof13_13item540
   proof13_13item541)))
   (combineRun13 130 89 349801 4932242778 7108378 33 (by decide)
   (combineRun13 130 89 349801 4932242778 3554189 32 (by decide)
   (combineRun13 130 89 349801 4932242778 1777094 31 (by decide)
   proof13_13item542
   proof13_13item543)
   (combineRun13 130 89 349801 4934019872 1777095 31 (by decide)
   proof13_13item544
   proof13_13item545))
   (combineRun13 130 89 349801 4935796967 3554189 32 (by decide)
   (combineRun13 130 89 349801 4935796967 1777094 31 (by decide)
   proof13_13item546
   proof13_13item547)
   (combineRun13 130 89 349801 4937574061 1777095 31 (by decide)
   proof13_13item548
   proof13_13item549)))))
   (combineRun13 130 89 349801 4939351156 28433510 35 (by decide)
   (combineRun13 130 89 349801 4939351156 14216755 34 (by decide)
   (combineRun13 130 89 349801 4939351156 7108377 33 (by decide)
   (combineRun13 130 89 349801 4939351156 3554188 32 (by decide)
   (combineRun13 130 89 349801 4939351156 1777094 31 (by decide)
   proof13_13item550
   proof13_13item551)
   (combineRun13 130 89 349801 4941128250 1777094 31 (by decide)
   proof13_13item552
   proof13_13item553))
   (combineRun13 130 89 349801 4942905344 3554189 32 (by decide)
   (combineRun13 130 89 349801 4942905344 1777094 31 (by decide)
   proof13_13item554
   proof13_13item555)
   (combineRun13 130 89 349801 4944682438 1777095 31 (by decide)
   proof13_13item556
   proof13_13item557)))
   (combineRun13 130 89 349801 4946459533 7108378 33 (by decide)
   (combineRun13 130 89 349801 4946459533 3554189 32 (by decide)
   (combineRun13 130 89 349801 4946459533 1777094 31 (by decide)
   proof13_13item558
   proof13_13item559)
   (combineRun13 130 89 349801 4948236627 1777095 31 (by decide)
   proof13_13item560
   proof13_13item561))
   (combineRun13 130 89 349801 4950013722 3554189 32 (by decide)
   (combineRun13 130 89 349801 4950013722 1777094 31 (by decide)
   proof13_13item562
   proof13_13item563)
   (combineRun13 130 89 349801 4951790816 1777095 31 (by decide)
   proof13_13item564
   proof13_13item565))))
   (combineRun13 130 89 349801 4953567911 14216755 34 (by decide)
   (combineRun13 130 89 349801 4953567911 7108377 33 (by decide)
   (combineRun13 130 89 349801 4953567911 3554188 32 (by decide)
   (combineRun13 130 89 349801 4953567911 1777094 31 (by decide)
   proof13_13item566
   proof13_13item567)
   (combineRun13 130 89 349801 4955345005 1777094 31 (by decide)
   proof13_13item568
   proof13_13item569))
   (combineRun13 130 89 349801 4957122099 3554189 32 (by decide)
   (combineRun13 130 89 349801 4957122099 1777094 31 (by decide)
   proof13_13item570
   proof13_13item571)
   proof13_13item572))
   (combineRun13 130 89 349801 4960676288 7108378 33 (by decide)
   (combineRun13 130 89 349801 4960676288 3554189 32 (by decide)
   (combineRun13 130 89 349801 4960676288 1777094 31 (by decide)
   proof13_13item573
   proof13_13item574)
   proof13_13item575)
   (combineRun13 130 89 349801 4964230477 3554189 32 (by decide)
   proof13_13item576
   proof13_13item577))))))
   (combineRun13 130 89 349801 4967784666 113734038 37 (by decide)
   (combineRun13 130 89 349801 4967784666 56867019 36 (by decide)
   (combineRun13 130 89 349801 4967784666 28433509 35 (by decide)
   (combineRun13 130 89 349801 4967784666 14216754 34 (by decide)
   (combineRun13 130 89 349801 4967784666 7108377 33 (by decide)
   (combineRun13 130 89 349801 4967784666 3554188 32 (by decide)
   proof13_13item578
   proof13_13item579)
   (combineRun13 130 89 349801 4971338854 3554189 32 (by decide)
   proof13_13item580
   proof13_13item581))
   (combineRun13 130 89 349801 4974893043 7108377 33 (by decide)
   (combineRun13 130 89 349801 4974893043 3554188 32 (by decide)
   proof13_13item582
   proof13_13item583)
   (combineRun13 130 89 349801 4978447231 3554189 32 (by decide)
   proof13_13item584
   proof13_13item585)))
   (combineRun13 130 89 349801 4982001420 14216755 34 (by decide)
   (combineRun13 130 89 349801 4982001420 7108377 33 (by decide)
   (combineRun13 130 89 349801 4982001420 3554188 32 (by decide)
   proof13_13item586
   proof13_13item587)
   (combineRun13 130 89 349801 4985555608 3554189 32 (by decide)
   proof13_13item588
   proof13_13item589))
   (combineRun13 130 89 349801 4989109797 7108378 33 (by decide)
   (combineRun13 130 89 349801 4989109797 3554189 32 (by decide)
   proof13_13item590
   proof13_13item591)
   (combineRun13 130 89 349801 4992663986 3554189 32 (by decide)
   proof13_13item592
   proof13_13item593))))
   (combineRun13 130 89 349801 4996218175 28433510 35 (by decide)
   (combineRun13 130 89 349801 4996218175 14216755 34 (by decide)
   (combineRun13 130 89 349801 4996218175 7108377 33 (by decide)
   (combineRun13 130 89 349801 4996218175 3554188 32 (by decide)
   proof13_13item594
   proof13_13item595)
   (combineRun13 130 89 349801 4999772363 3554189 32 (by decide)
   proof13_13item596
   proof13_13item597))
   (combineRun13 130 89 349801 5003326552 7108378 33 (by decide)
   (combineRun13 130 89 349801 5003326552 3554189 32 (by decide)
   proof13_13item598
   proof13_13item599)
   proof13_13item600))
   (combineRun13 130 89 349801 5010434930 14216755 34 (by decide)
   (combineRun13 130 89 349801 5010434930 7108377 33 (by decide)
   proof13_13item601
   proof13_13item602)
   (combineRun13 130 89 349801 5017543307 7108378 33 (by decide)
   proof13_13item603
   proof13_13item604))))
   (combineRun13 130 89 349801 5024651685 56867019 36 (by decide)
   (combineRun13 130 89 349801 5024651685 28433509 35 (by decide)
   (combineRun13 130 89 349801 5024651685 14216754 34 (by decide)
   (combineRun13 130 89 349801 5024651685 7108377 33 (by decide)
   proof13_13item605
   proof13_13item606)
   (combineRun13 130 89 349801 5031760062 7108377 33 (by decide)
   proof13_13item607
   proof13_13item608))
   (combineRun13 130 89 349801 5038868439 14216755 34 (by decide)
   (combineRun13 130 89 349801 5038868439 7108377 33 (by decide)
   proof13_13item609
   proof13_13item610)
   (combineRun13 130 89 349801 5045976816 7108378 33 (by decide)
   proof13_13item611
   proof13_13item612)))
   (combineRun13 130 89 349801 5053085194 28433510 35 (by decide)
   (combineRun13 130 89 349801 5053085194 14216755 34 (by decide)
   (combineRun13 130 89 349801 5053085194 7108377 33 (by decide)
   proof13_13item613
   proof13_13item614)
   (combineRun13 130 89 349801 5060193571 7108378 33 (by decide)
   proof13_13item615
   proof13_13item616))
   (combineRun13 130 89 349801 5067301949 14216755 34 (by decide)
   (combineRun13 130 89 349801 5067301949 7108377 33 (by decide)
   proof13_13item617
   proof13_13item618)
   (combineRun13 130 89 349801 5074410326 7108378 33 (by decide)
   proof13_13item619
   proof13_13item620))))))
   (combineRun13 130 89 349801 5081518704 227468076 38 (by decide)
   (combineRun13 130 89 349801 5081518704 113734038 37 (by decide)
   (combineRun13 130 89 349801 5081518704 56867019 36 (by decide)
   (combineRun13 130 89 349801 5081518704 28433509 35 (by decide)
   (combineRun13 130 89 349801 5081518704 14216754 34 (by decide)
   proof13_13item621
   proof13_13item622)
   (combineRun13 130 89 349801 5095735458 14216755 34 (by decide)
   proof13_13item623
   proof13_13item624))
   (combineRun13 130 89 349801 5109952213 28433510 35 (by decide)
   (combineRun13 130 89 349801 5109952213 14216755 34 (by decide)
   proof13_13item625
   proof13_13item626)
   (combineRun13 130 89 349801 5124168968 14216755 34 (by decide)
   proof13_13item627
   proof13_13item628)))
   (combineRun13 130 89 349801 5138385723 56867019 36 (by decide)
   (combineRun13 130 89 349801 5138385723 28433509 35 (by decide)
   (combineRun13 130 89 349801 5138385723 14216754 34 (by decide)
   proof13_13item629
   proof13_13item630)
   (combineRun13 130 89 349801 5152602477 14216755 34 (by decide)
   proof13_13item631
   proof13_13item632))
   (combineRun13 130 89 349801 5166819232 28433510 35 (by decide)
   (combineRun13 130 89 349801 5166819232 14216755 34 (by decide)
   proof13_13item633
   proof13_13item634)
   (combineRun13 130 89 349801 5181035987 14216755 34 (by decide)
   proof13_13item635
   proof13_13item636))))
   (combineRun13 130 89 349801 5195252742 113734038 37 (by decide)
   (combineRun13 130 89 349801 5195252742 56867019 36 (by decide)
   (combineRun13 130 89 349801 5195252742 28433509 35 (by decide)
   proof13_13item637
   proof13_13item638)
   (combineRun13 130 89 349801 5223686251 28433510 35 (by decide)
   proof13_13item639
   proof13_13item640))
   (combineRun13 130 89 349801 5252119761 56867019 36 (by decide)
   (combineRun13 130 89 349801 5252119761 28433509 35 (by decide)
   proof13_13item641
   proof13_13item642)
   (combineRun13 130 89 349801 5280553270 28433510 35 (by decide)
   proof13_13item643
   proof13_13item644)))))
   (combineRun13 130 89 349801 5308986780 454936152 39 (by decide)
   (combineRun13 130 89 349801 5308986780 227468076 38 (by decide)
   (combineRun13 130 89 349801 5308986780 113734038 37 (by decide)
   (combineRun13 130 89 349801 5308986780 56867019 36 (by decide)
   (combineRun13 130 89 349801 5308986780 28433509 35 (by decide)
   proof13_13item645
   proof13_13item646)
   (combineRun13 130 89 349801 5337420289 28433510 35 (by decide)
   proof13_13item647
   proof13_13item648))
   (combineRun13 130 89 349801 5365853799 56867019 36 (by decide)
   proof13_13item649
   proof13_13item650))
   (combineRun13 130 89 349801 5422720818 113734038 37 (by decide)
   (combineRun13 130 89 349801 5422720818 56867019 36 (by decide)
   proof13_13item651
   proof13_13item652)
   (combineRun13 130 89 349801 5479587837 56867019 36 (by decide)
   proof13_13item653
   proof13_13item654)))
   (combineRun13 130 89 349801 5536454856 227468076 38 (by decide)
   (combineRun13 130 89 349801 5536454856 113734038 37 (by decide)
   (combineRun13 130 89 349801 5536454856 56867019 36 (by decide)
   proof13_13item655
   proof13_13item656)
   (combineRun13 130 89 349801 5593321875 56867019 36 (by decide)
   proof13_13item657
   proof13_13item658))
   (combineRun13 130 89 349801 5650188894 113734038 37 (by decide)
   proof13_13item659
   proof13_13item660))))
   (combineRun13 130 89 349801 5763922932 909872305 40 (by decide)
   (combineRun13 130 89 349801 5763922932 454936152 39 (by decide)
   (combineRun13 130 89 349801 5763922932 227468076 38 (by decide)
   (combineRun13 130 89 349801 5763922932 113734038 37 (by decide)
   proof13_13item661
   proof13_13item662)
   (combineRun13 130 89 349801 5877656970 113734038 37 (by decide)
   proof13_13item663
   proof13_13item664))
   (combineRun13 130 89 349801 5991391008 227468076 38 (by decide)
   (combineRun13 130 89 349801 5991391008 113734038 37 (by decide)
   proof13_13item665
   proof13_13item666)
   proof13_13item667))
   (combineRun13 130 89 349801 6218859084 454936153 39 (by decide)
   (combineRun13 130 89 349801 6218859084 227468076 38 (by decide)
   proof13_13item668
   proof13_13item669)
   (combineRun13 130 89 349801 6446327160 227468077 38 (by decide)
   proof13_13item670
   proof13_13item671))))
   (combineRun13 130 89 349801 6673795237 1819744610 41 (by decide)
   (combineRun13 130 89 349801 6673795237 909872305 40 (by decide)
   (combineRun13 130 89 349801 6673795237 454936152 39 (by decide)
   (combineRun13 130 89 349801 6673795237 227468076 38 (by decide)
   proof13_13item672
   proof13_13item673)
   proof13_13item674)
   (combineRun13 130 89 349801 7128731389 454936153 39 (by decide)
   proof13_13item675
   proof13_13item676))
   (combineRun13 130 89 349801 7583667542 909872305 40 (by decide)
   (combineRun13 130 89 349801 7583667542 454936152 39 (by decide)
   proof13_13item677
   proof13_13item678)
   (combineRun13 130 89 349801 8038603694 454936153 39 (by decide)
   proof13_13item679
   proof13_13item680))))
   (combineRun13 130 89 349801 8493539847 3639489220 42 (by decide)
   (combineRun13 130 89 349801 8493539847 1819744610 41 (by decide)
   (combineRun13 130 89 349801 8493539847 909872305 40 (by decide)
   proof13_13item681
   proof13_13item682)
   (combineRun13 130 89 349801 9403412152 909872305 40 (by decide)
   proof13_13item683
   proof13_13item684))
   (combineRun13 130 89 349801 10313284457 1819744610 41 (by decide)
   (combineRun13 130 89 349801 10313284457 909872305 40 (by decide)
   proof13_13item685
   proof13_13item686)
   proof13_13item687)))
   proof13_13item688)

theorem low13Level130 : Span9 layer13 130 131 :=
  spanLayer13 130 267 (by decide +kernel)
  (span_join9 (testX13 130) 0 44 267
    (span_join9 (testX13 130) 0 43 44
    (span_checked9 (testX13 130) 0 43 proof13_13item0)
    (spanXofY13 130 43 89 174897 874262 (by decide +kernel)
  (span_join9 (testY13 130 89) 174897 228404 1049159
    (span_join9 (testY13 130 89) 174897 183026 228404
    (span_join9 (testY13 130 89) 174897 175405 183026
    (span_join9 (testY13 130 89) 174897 175125 175405
    (span_join9 (testY13 130 89) 174897 174974 175125
    (span_join9 (testY13 130 89) 174897 174918 174974
    (span_join9 (testY13 130 89) 174897 174906 174918
    (span_join9 (testY13 130 89) 174897 174900 174906
    (span_checked9 (testY13 130 89) 174897 3 proof13_13item1)
    (span_join9 (testY13 130 89) 174900 174901 174906
    (spanYofT13 130 89 174900 349801 4854050628 14557956879 (by decide +kernel)
  long_2112_row13)
    (span_checked9 (testY13 130 89) 174901 5 proof13_13item689)))
    (span_join9 (testY13 130 89) 174906 174914 174918
    (span_join9 (testY13 130 89) 174906 174907 174914
    (spanYofT13 130 89 174906 349813 1671452090 5012911755 (by decide +kernel)
  (combineRun13 130 89 349813 1671452090 5012911755 44 (by decide)
   (combineRun13 130 89 349813 1671452090 2506455877 43 (by decide)
   (combineRun13 130 89 349813 1671452090 1253227938 42 (by decide)
   (combineRun13 130 89 349813 1671452090 626613969 41 (by decide)
   (combineRun13 130 89 349813 1671452090 313306984 40 (by decide)
   (combineRun13 130 89 349813 1671452090 156653492 39 (by decide)
   (combineRun13 130 89 349813 1671452090 78326746 38 (by decide)
   (combineRun13 130 89 349813 1671452090 39163373 37 (by decide)
   (combineRun13 130 89 349813 1671452090 19581686 36 (by decide)
   (combineRun13 130 89 349813 1671452090 9790843 35 (by decide)
   (combineRun13 130 89 349813 1671452090 4895421 34 (by decide)
   (combineRun13 130 89 349813 1671452090 2447710 33 (by decide)
   sweepPrefix13_130_89_349813_1671452090
   (combineRun13 130 89 349813 1672675945 1223855 32 (by decide)
   sweepPrefix13_130_89_349813_1672675945
   (combineRun13 130 89 349813 1673287872 611928 31 (by decide)
   sweepPrefix13_130_89_349813_1673287872
   (combineRun13 130 89 349813 1673593836 305964 30 (by decide)
   sweepPrefix13_130_89_349813_1673593836
   (combineRun13 130 89 349813 1673746818 152982 29 (by decide)
   (combineRun13 130 89 349813 1673746818 76491 28 (by decide)
   (combineRun13 130 89 349813 1673746818 38245 27 (by decide)
   proof13_13item690
   proof13_13item691)
   (combineRun13 130 89 349813 1673785063 38246 27 (by decide)
   proof13_13item692
   proof13_13item693))
   (combineRun13 130 89 349813 1673823309 76491 28 (by decide)
   (combineRun13 130 89 349813 1673823309 38245 27 (by decide)
   proof13_13item694
   proof13_13item695)
   (combineRun13 130 89 349813 1673861554 38246 27 (by decide)
   proof13_13item696
   proof13_13item697)))))))
   (combineRun13 130 89 349813 1673899800 2447711 33 (by decide)
   (combineRun13 130 89 349813 1673899800 1223855 32 (by decide)
   (combineRun13 130 89 349813 1673899800 611927 31 (by decide)
   (combineRun13 130 89 349813 1673899800 305963 30 (by decide)
   (combineRun13 130 89 349813 1673899800 152981 29 (by decide)
   (combineRun13 130 89 349813 1673899800 76490 28 (by decide)
   (combineRun13 130 89 349813 1673899800 38245 27 (by decide)
   proof13_13item698
   proof13_13item699)
   (combineRun13 130 89 349813 1673938045 38245 27 (by decide)
   proof13_13item700
   proof13_13item701))
   (combineRun13 130 89 349813 1673976290 76491 28 (by decide)
   (combineRun13 130 89 349813 1673976290 38245 27 (by decide)
   proof13_13item702
   proof13_13item703)
   (combineRun13 130 89 349813 1674014535 38246 27 (by decide)
   proof13_13item704
   proof13_13item705)))
   (combineRun13 130 89 349813 1674052781 152982 29 (by decide)
   (combineRun13 130 89 349813 1674052781 76491 28 (by decide)
   (combineRun13 130 89 349813 1674052781 38245 27 (by decide)
   proof13_13item706
   proof13_13item707)
   proof13_13item708)
   (combineRun13 130 89 349813 1674129272 76491 28 (by decide)
   proof13_13item709
   proof13_13item710)))
   (combineRun13 130 89 349813 1674205763 305964 30 (by decide)
   (combineRun13 130 89 349813 1674205763 152982 29 (by decide)
   (combineRun13 130 89 349813 1674205763 76491 28 (by decide)
   proof13_13item711
   proof13_13item712)
   (combineRun13 130 89 349813 1674282254 76491 28 (by decide)
   proof13_13item713
   proof13_13item714))
   (combineRun13 130 89 349813 1674358745 152982 29 (by decide)
   (combineRun13 130 89 349813 1674358745 76491 28 (by decide)
   proof13_13item715
   proof13_13item716)
   (combineRun13 130 89 349813 1674435236 76491 28 (by decide)
   proof13_13item717
   proof13_13item718))))
   (combineRun13 130 89 349813 1674511727 611928 31 (by decide)
   (combineRun13 130 89 349813 1674511727 305964 30 (by decide)
   (combineRun13 130 89 349813 1674511727 152982 29 (by decide)
   (combineRun13 130 89 349813 1674511727 76491 28 (by decide)
   proof13_13item719
   proof13_13item720)
   (combineRun13 130 89 349813 1674588218 76491 28 (by decide)
   proof13_13item721
   proof13_13item722))
   (combineRun13 130 89 349813 1674664709 152982 29 (by decide)
   (combineRun13 130 89 349813 1674664709 76491 28 (by decide)
   proof13_13item723
   proof13_13item724)
   (combineRun13 130 89 349813 1674741200 76491 28 (by decide)
   proof13_13item725
   proof13_13item726)))
   (combineRun13 130 89 349813 1674817691 305964 30 (by decide)
   (combineRun13 130 89 349813 1674817691 152982 29 (by decide)
   (combineRun13 130 89 349813 1674817691 76491 28 (by decide)
   proof13_13item727
   proof13_13item728)
   (combineRun13 130 89 349813 1674894182 76491 28 (by decide)
   proof13_13item729
   proof13_13item730))
   (combineRun13 130 89 349813 1674970673 152982 29 (by decide)
   (combineRun13 130 89 349813 1674970673 76491 28 (by decide)
   proof13_13item731
   proof13_13item732)
   (combineRun13 130 89 349813 1675047164 76491 28 (by decide)
   proof13_13item733
   proof13_13item734)))))
   (combineRun13 130 89 349813 1675123655 1223856 32 (by decide)
   (combineRun13 130 89 349813 1675123655 611928 31 (by decide)
   (combineRun13 130 89 349813 1675123655 305964 30 (by decide)
   (combineRun13 130 89 349813 1675123655 152982 29 (by decide)
   (combineRun13 130 89 349813 1675123655 76491 28 (by decide)
   proof13_13item735
   proof13_13item736)
   proof13_13item737)
   (combineRun13 130 89 349813 1675276637 152982 29 (by decide)
   proof13_13item738
   proof13_13item739))
   (combineRun13 130 89 349813 1675429619 305964 30 (by decide)
   (combineRun13 130 89 349813 1675429619 152982 29 (by decide)
   proof13_13item740
   proof13_13item741)
   (combineRun13 130 89 349813 1675582601 152982 29 (by decide)
   proof13_13item742
   proof13_13item743)))
   (combineRun13 130 89 349813 1675735583 611928 31 (by decide)
   (combineRun13 130 89 349813 1675735583 305964 30 (by decide)
   (combineRun13 130 89 349813 1675735583 152982 29 (by decide)
   proof13_13item744
   proof13_13item745)
   (combineRun13 130 89 349813 1675888565 152982 29 (by decide)
   proof13_13item746
   proof13_13item747))
   (combineRun13 130 89 349813 1676041547 305964 30 (by decide)
   (combineRun13 130 89 349813 1676041547 152982 29 (by decide)
   proof13_13item748
   proof13_13item749)
   (combineRun13 130 89 349813 1676194529 152982 29 (by decide)
   proof13_13item750
   proof13_13item751))))))
   (combineRun13 130 89 349813 1676347511 4895422 34 (by decide)
   (combineRun13 130 89 349813 1676347511 2447711 33 (by decide)
   (combineRun13 130 89 349813 1676347511 1223855 32 (by decide)
   (combineRun13 130 89 349813 1676347511 611927 31 (by decide)
   (combineRun13 130 89 349813 1676347511 305963 30 (by decide)
   (combineRun13 130 89 349813 1676347511 152981 29 (by decide)
   proof13_13item752
   proof13_13item753)
   (combineRun13 130 89 349813 1676500492 152982 29 (by decide)
   proof13_13item754
   proof13_13item755))
   (combineRun13 130 89 349813 1676653474 305964 30 (by decide)
   (combineRun13 130 89 349813 1676653474 152982 29 (by decide)
   proof13_13item756
   proof13_13item757)
   proof13_13item758))
   (combineRun13 130 89 349813 1676959438 611928 31 (by decide)
   (combineRun13 130 89 349813 1676959438 305964 30 (by decide)
   proof13_13item759
   proof13_13item760)
   (combineRun13 130 89 349813 1677265402 305964 30 (by decide)
   proof13_13item761
   proof13_13item762)))
   (combineRun13 130 89 349813 1677571366 1223856 32 (by decide)
   (combineRun13 130 89 349813 1677571366 611928 31 (by decide)
   (combineRun13 130 89 349813 1677571366 305964 30 (by decide)
   proof13_13item763
   proof13_13item764)
   (combineRun13 130 89 349813 1677877330 305964 30 (by decide)
   proof13_13item765
   proof13_13item766))
   (combineRun13 130 89 349813 1678183294 611928 31 (by decide)
   (combineRun13 130 89 349813 1678183294 305964 30 (by decide)
   proof13_13item767
   proof13_13item768)
   (combineRun13 130 89 349813 1678489258 305964 30 (by decide)
   proof13_13item769
   proof13_13item770))))
   (combineRun13 130 89 349813 1678795222 2447711 33 (by decide)
   (combineRun13 130 89 349813 1678795222 1223855 32 (by decide)
   (combineRun13 130 89 349813 1678795222 611927 31 (by decide)
   (combineRun13 130 89 349813 1678795222 305963 30 (by decide)
   proof13_13item771
   proof13_13item772)
   proof13_13item773)
   (combineRun13 130 89 349813 1679407149 611928 31 (by decide)
   proof13_13item774
   proof13_13item775))
   (combineRun13 130 89 349813 1680019077 1223856 32 (by decide)
   (combineRun13 130 89 349813 1680019077 611928 31 (by decide)
   proof13_13item776
   proof13_13item777)
   (combineRun13 130 89 349813 1680631005 611928 31 (by decide)
   proof13_13item778
   proof13_13item779)))))
   (combineRun13 130 89 349813 1681242933 9790843 35 (by decide)
   (combineRun13 130 89 349813 1681242933 4895421 34 (by decide)
   (combineRun13 130 89 349813 1681242933 2447710 33 (by decide)
   (combineRun13 130 89 349813 1681242933 1223855 32 (by decide)
   (combineRun13 130 89 349813 1681242933 611927 31 (by decide)
   proof13_13item780
   proof13_13item781)
   (combineRun13 130 89 349813 1681854860 611928 31 (by decide)
   proof13_13item782
   proof13_13item783))
   (combineRun13 130 89 349813 1682466788 1223855 32 (by decide)
   proof13_13item784
   proof13_13item785))
   (combineRun13 130 89 349813 1683690643 2447711 33 (by decide)
   (combineRun13 130 89 349813 1683690643 1223855 32 (by decide)
   proof13_13item786
   proof13_13item787)
   (combineRun13 130 89 349813 1684914498 1223856 32 (by decide)
   proof13_13item788
   proof13_13item789)))
   (combineRun13 130 89 349813 1686138354 4895422 34 (by decide)
   (combineRun13 130 89 349813 1686138354 2447711 33 (by decide)
   (combineRun13 130 89 349813 1686138354 1223855 32 (by decide)
   proof13_13item790
   proof13_13item791)
   proof13_13item792)
   (combineRun13 130 89 349813 1688586065 2447711 33 (by decide)
   proof13_13item793
   proof13_13item794))))
   (combineRun13 130 89 349813 1691033776 19581687 36 (by decide)
   (combineRun13 130 89 349813 1691033776 9790843 35 (by decide)
   (combineRun13 130 89 349813 1691033776 4895421 34 (by decide)
   (combineRun13 130 89 349813 1691033776 2447710 33 (by decide)
   proof13_13item795
   proof13_13item796)
   proof13_13item797)
   (combineRun13 130 89 349813 1695929197 4895422 34 (by decide)
   proof13_13item798
   proof13_13item799))
   (combineRun13 130 89 349813 1700824619 9790844 35 (by decide)
   (combineRun13 130 89 349813 1700824619 4895422 34 (by decide)
   proof13_13item800
   proof13_13item801)
   proof13_13item802)))
   (combineRun13 130 89 349813 1710615463 39163373 37 (by decide)
   (combineRun13 130 89 349813 1710615463 19581686 36 (by decide)
   (combineRun13 130 89 349813 1710615463 9790843 35 (by decide)
   proof13_13item803
   proof13_13item804)
   proof13_13item805)
   (combineRun13 130 89 349813 1730197149 19581687 36 (by decide)
   proof13_13item806
   proof13_13item807)))
   (combineRun13 130 89 349813 1749778836 78326746 38 (by decide)
   (combineRun13 130 89 349813 1749778836 39163373 37 (by decide)
   proof13_13item808
   proof13_13item809)
   proof13_13item810))
   (combineRun13 130 89 349813 1828105582 156653492 39 (by decide)
   proof13_13item811
   proof13_13item812))
   proof13_13item813)
   proof13_13item814)
   proof13_13item815)
   proof13_13item816))
    (span_checked9 (testY13 130 89) 174907 7 proof13_13item817))
    (span_join9 (testY13 130 89) 174914 174915 174918
    (spanYofT13 130 89 174914 349829 891849661 2674778222 (by decide +kernel)
  (combineRun13 130 89 349829 891849661 2674778222 44 (by decide)
   (combineRun13 130 89 349829 891849661 1337389111 43 (by decide)
   (combineRun13 130 89 349829 891849661 668694555 42 (by decide)
   (combineRun13 130 89 349829 891849661 334347277 41 (by decide)
   (combineRun13 130 89 349829 891849661 167173638 40 (by decide)
   (combineRun13 130 89 349829 891849661 83586819 39 (by decide)
   (combineRun13 130 89 349829 891849661 41793409 38 (by decide)
   (combineRun13 130 89 349829 891849661 20896704 37 (by decide)
   (combineRun13 130 89 349829 891849661 10448352 36 (by decide)
   (combineRun13 130 89 349829 891849661 5224176 35 (by decide)
   (combineRun13 130 89 349829 891849661 2612088 34 (by decide)
   (combineRun13 130 89 349829 891849661 1306044 33 (by decide)
   (combineRun13 130 89 349829 891849661 653022 32 (by decide)
   sweepPrefix13_130_89_349829_891849661
   (combineRun13 130 89 349829 892176172 326511 31 (by decide)
   sweepPrefix13_130_89_349829_892176172
   (combineRun13 130 89 349829 892339427 163256 30 (by decide)
   sweepPrefix13_130_89_349829_892339427
   (combineRun13 130 89 349829 892421055 81628 29 (by decide)
   (combineRun13 130 89 349829 892421055 40814 28 (by decide)
   sweepPrefix13_130_89_349829_892421055
   proof13_13item818)
   (combineRun13 130 89 349829 892461869 40814 28 (by decide)
   proof13_13item819
   proof13_13item820)))))
   (combineRun13 130 89 349829 892502683 653022 32 (by decide)
   (combineRun13 130 89 349829 892502683 326511 31 (by decide)
   (combineRun13 130 89 349829 892502683 163255 30 (by decide)
   (combineRun13 130 89 349829 892502683 81627 29 (by decide)
   (combineRun13 130 89 349829 892502683 40813 28 (by decide)
   proof13_13item821
   proof13_13item822)
   proof13_13item823)
   (combineRun13 130 89 349829 892584310 81628 29 (by decide)
   proof13_13item824
   proof13_13item825))
   (combineRun13 130 89 349829 892665938 163256 30 (by decide)
   (combineRun13 130 89 349829 892665938 81628 29 (by decide)
   proof13_13item826
   proof13_13item827)
   (combineRun13 130 89 349829 892747566 81628 29 (by decide)
   proof13_13item828
   proof13_13item829)))
   (combineRun13 130 89 349829 892829194 326511 31 (by decide)
   (combineRun13 130 89 349829 892829194 163255 30 (by decide)
   proof13_13item830
   proof13_13item831)
   (combineRun13 130 89 349829 892992449 163256 30 (by decide)
   proof13_13item832
   proof13_13item833))))
   (combineRun13 130 89 349829 893155705 1306044 33 (by decide)
   (combineRun13 130 89 349829 893155705 653022 32 (by decide)
   (combineRun13 130 89 349829 893155705 326511 31 (by decide)
   proof13_13item834
   proof13_13item835)
   proof13_13item836)
   (combineRun13 130 89 349829 893808727 653022 32 (by decide)
   proof13_13item837
   proof13_13item838)))
   (combineRun13 130 89 349829 894461749 2612088 34 (by decide)
   proof13_13item839
   proof13_13item840))
   proof13_13item841)
   proof13_13item842)
   proof13_13item843)
   proof13_13item844)
   proof13_13item845)
   proof13_13item846)
   proof13_13item847)
   proof13_13item848)
   proof13_13item849))
    (span_checked9 (testY13 130 89) 174915 3 proof13_13item850))))
    (span_join9 (testY13 130 89) 174918 174956 174974
    (span_join9 (testY13 130 89) 174918 174920 174956
    (span_join9 (testY13 130 89) 174918 174919 174920
    (spanYofT13 130 89 174918 349837 723202392 2168982163 (by decide +kernel)
  (combineRun13 130 89 349837 723202392 2168982163 44 (by decide)
   (combineRun13 130 89 349837 723202392 1084491081 43 (by decide)
   (combineRun13 130 89 349837 723202392 542245540 42 (by decide)
   (combineRun13 130 89 349837 723202392 271122770 41 (by decide)
   (combineRun13 130 89 349837 723202392 135561385 40 (by decide)
   (combineRun13 130 89 349837 723202392 67780692 39 (by decide)
   (combineRun13 130 89 349837 723202392 33890346 38 (by decide)
   (combineRun13 130 89 349837 723202392 16945173 37 (by decide)
   (combineRun13 130 89 349837 723202392 8472586 36 (by decide)
   (combineRun13 130 89 349837 723202392 4236293 35 (by decide)
   (combineRun13 130 89 349837 723202392 2118146 34 (by decide)
   (combineRun13 130 89 349837 723202392 1059073 33 (by decide)
   (combineRun13 130 89 349837 723202392 529536 32 (by decide)
   (combineRun13 130 89 349837 723202392 264768 31 (by decide)
   sweepPrefix13_130_89_349837_723202392
   (combineRun13 130 89 349837 723334776 132384 30 (by decide)
   sweepPrefix13_130_89_349837_723334776
   (combineRun13 130 89 349837 723400968 66192 29 (by decide)
   (combineRun13 130 89 349837 723400968 33096 28 (by decide)
   (combineRun13 130 89 349837 723400968 16548 27 (by decide)
   (combineRun13 130 89 349837 723400968 8274 26 (by decide)
   sweepPrefix13_130_89_349837_723400968
   (combineRun13 130 89 349837 723405105 4137 25 (by decide)
   sweepPrefix13_130_89_349837_723405105
   proof13_13item851))
   proof13_13item852)
   proof13_13item853)
   proof13_13item854)))
   (combineRun13 130 89 349837 723467160 264768 31 (by decide)
   (combineRun13 130 89 349837 723467160 132384 30 (by decide)
   (combineRun13 130 89 349837 723467160 66192 29 (by decide)
   proof13_13item855
   proof13_13item856)
   proof13_13item857)
   proof13_13item858))
   (combineRun13 130 89 349837 723731928 529537 32 (by decide)
   proof13_13item859
   proof13_13item860))
   proof13_13item861)
   proof13_13item862)
   proof13_13item863)
   proof13_13item864)
   proof13_13item865)
   proof13_13item866)
   proof13_13item867)
   proof13_13item868)
   proof13_13item869)
   proof13_13item870)
   proof13_13item871))
    (span_checked9 (testY13 130 89) 174919 1 proof13_13item872))
    (span_join9 (testY13 130 89) 174920 174921 174956
    (spanYofT13 130 89 174920 349841 660732804 1981627389 (by decide +kernel)
  (combineRun13 130 89 349841 660732804 1981627389 44 (by decide)
   (combineRun13 130 89 349841 660732804 990813694 43 (by decide)
   (combineRun13 130 89 349841 660732804 495406847 42 (by decide)
   (combineRun13 130 89 349841 660732804 247703423 41 (by decide)
   (combineRun13 130 89 349841 660732804 123851711 40 (by decide)
   (combineRun13 130 89 349841 660732804 61925855 39 (by decide)
   (combineRun13 130 89 349841 660732804 30962927 38 (by decide)
   (combineRun13 130 89 349841 660732804 15481463 37 (by decide)
   (combineRun13 130 89 349841 660732804 7740731 36 (by decide)
   (combineRun13 130 89 349841 660732804 3870365 35 (by decide)
   (combineRun13 130 89 349841 660732804 1935182 34 (by decide)
   (combineRun13 130 89 349841 660732804 967591 33 (by decide)
   (combineRun13 130 89 349841 660732804 483795 32 (by decide)
   sweepPrefix13_130_89_349841_660732804
   (combineRun13 130 89 349841 660974701 241898 31 (by decide)
   sweepPrefix13_130_89_349841_660974701
   (combineRun13 130 89 349841 661095650 120949 30 (by decide)
   sweepPrefix13_130_89_349841_661095650
   (combineRun13 130 89 349841 661156124 60475 29 (by decide)
   (combineRun13 130 89 349841 661156124 30237 28 (by decide)
   (combineRun13 130 89 349841 661156124 15118 27 (by decide)
   (combineRun13 130 89 349841 661156124 7559 26 (by decide)
   sweepPrefix13_130_89_349841_661156124
   proof13_13item873)
   proof13_13item874)
   proof13_13item875)
   proof13_13item876))))
   (combineRun13 130 89 349841 661216599 483796 32 (by decide)
   (combineRun13 130 89 349841 661216599 241898 31 (by decide)
   (combineRun13 130 89 349841 661216599 120949 30 (by decide)
   (combineRun13 130 89 349841 661216599 60474 29 (by decide)
   proof13_13item877
   proof13_13item878)
   (combineRun13 130 89 349841 661277073 60475 29 (by decide)
   proof13_13item879
   proof13_13item880))
   (combineRun13 130 89 349841 661337548 120949 30 (by decide)
   proof13_13item881
   proof13_13item882))
   (combineRun13 130 89 349841 661458497 241898 31 (by decide)
   (combineRun13 130 89 349841 661458497 120949 30 (by decide)
   proof13_13item883
   proof13_13item884)
   proof13_13item885)))
   (combineRun13 130 89 349841 661700395 967591 33 (by decide)
   (combineRun13 130 89 349841 661700395 483795 32 (by decide)
   proof13_13item886
   proof13_13item887)
   proof13_13item888))
   proof13_13item889)
   proof13_13item890)
   proof13_13item891)
   proof13_13item892)
   proof13_13item893)
   proof13_13item894)
   proof13_13item895)
   proof13_13item896)
   proof13_13item897)
   proof13_13item898))
    (span_checked9 (testY13 130 89) 174921 35 proof13_13item899)))
    (span_join9 (testY13 130 89) 174956 174966 174974
    (span_join9 (testY13 130 89) 174956 174957 174966
    (spanYofT13 130 89 174956 349913 258655822 775743930 (by decide +kernel)
  (combineRun13 130 89 349913 258655822 775743930 44 (by decide)
   (combineRun13 130 89 349913 258655822 387871965 43 (by decide)
   (combineRun13 130 89 349913 258655822 193935982 42 (by decide)
   (combineRun13 130 89 349913 258655822 96967991 41 (by decide)
   (combineRun13 130 89 349913 258655822 48483995 40 (by decide)
   (combineRun13 130 89 349913 258655822 24241997 39 (by decide)
   (combineRun13 130 89 349913 258655822 12120998 38 (by decide)
   (combineRun13 130 89 349913 258655822 6060499 37 (by decide)
   (combineRun13 130 89 349913 258655822 3030249 36 (by decide)
   (combineRun13 130 89 349913 258655822 1515124 35 (by decide)
   (combineRun13 130 89 349913 258655822 757562 34 (by decide)
   (combineRun13 130 89 349913 258655822 378781 33 (by decide)
   (combineRun13 130 89 349913 258655822 189390 32 (by decide)
   sweepPrefix13_130_89_349913_258655822
   (combineRun13 130 89 349913 258750517 94695 31 (by decide)
   sweepPrefix13_130_89_349913_258750517
   (combineRun13 130 89 349913 258797864 47348 30 (by decide)
   sweepPrefix13_130_89_349913_258797864
   (combineRun13 130 89 349913 258821538 23674 29 (by decide)
   (combineRun13 130 89 349913 258821538 11837 28 (by decide)
   (combineRun13 130 89 349913 258821538 5918 27 (by decide)
   sweepPrefix13_130_89_349913_258821538
   proof13_13item900)
   proof13_13item901)
   proof13_13item902))))
   (combineRun13 130 89 349913 258845212 189391 32 (by decide)
   (combineRun13 130 89 349913 258845212 94695 31 (by decide)
   proof13_13item903
   proof13_13item904)
   proof13_13item905))
   proof13_13item906)
   proof13_13item907)
   proof13_13item908)
   proof13_13item909)
   proof13_13item910)
   proof13_13item911)
   proof13_13item912)
   proof13_13item913)
   proof13_13item914)
   proof13_13item915)
   proof13_13item916))
    (span_checked9 (testY13 130 89) 174957 9 proof13_13item917))
    (span_join9 (testY13 130 89) 174966 174967 174974
    (spanYofT13 130 89 174966 349933 221263943 663600607 (by decide +kernel)
  (combineRun13 130 89 349933 221263943 663600607 44 (by decide)
   (combineRun13 130 89 349933 221263943 331800303 43 (by decide)
   (combineRun13 130 89 349933 221263943 165900151 42 (by decide)
   (combineRun13 130 89 349933 221263943 82950075 41 (by decide)
   (combineRun13 130 89 349933 221263943 41475037 40 (by decide)
   (combineRun13 130 89 349933 221263943 20737518 39 (by decide)
   (combineRun13 130 89 349933 221263943 10368759 38 (by decide)
   (combineRun13 130 89 349933 221263943 5184379 37 (by decide)
   (combineRun13 130 89 349933 221263943 2592189 36 (by decide)
   (combineRun13 130 89 349933 221263943 1296094 35 (by decide)
   (combineRun13 130 89 349933 221263943 648047 34 (by decide)
   (combineRun13 130 89 349933 221263943 324023 33 (by decide)
   (combineRun13 130 89 349933 221263943 162011 32 (by decide)
   (combineRun13 130 89 349933 221263943 81005 31 (by decide)
   sweepPrefix13_130_89_349933_221263943
   (combineRun13 130 89 349933 221304445 40503 30 (by decide)
   sweepPrefix13_130_89_349933_221304445
   (combineRun13 130 89 349933 221324696 20252 29 (by decide)
   (combineRun13 130 89 349933 221324696 10126 28 (by decide)
   sweepPrefix13_130_89_349933_221324696
   (combineRun13 130 89 349933 221329759 5063 27 (by decide)
   sweepPrefix13_130_89_349933_221329759
   proof13_13item918))
   proof13_13item919)))
   proof13_13item920)
   proof13_13item921)
   proof13_13item922)
   proof13_13item923)
   proof13_13item924)
   proof13_13item925)
   proof13_13item926)
   proof13_13item927)
   proof13_13item928)
   proof13_13item929)
   proof13_13item930)
   proof13_13item931)
   proof13_13item932))
    (span_checked9 (testY13 130 89) 174967 7 proof13_13item933)))))
    (span_join9 (testY13 130 89) 174974 175045 175125
    (span_join9 (testY13 130 89) 174974 175015 175045
    (span_join9 (testY13 130 89) 174974 174975 175015
    (spanYofT13 130 89 174974 349949 198329525 594817175 (by decide +kernel)
  (combineRun13 130 89 349949 198329525 594817175 44 (by decide)
   (combineRun13 130 89 349949 198329525 297408587 43 (by decide)
   (combineRun13 130 89 349949 198329525 148704293 42 (by decide)
   (combineRun13 130 89 349949 198329525 74352146 41 (by decide)
   (combineRun13 130 89 349949 198329525 37176073 40 (by decide)
   (combineRun13 130 89 349949 198329525 18588036 39 (by decide)
   (combineRun13 130 89 349949 198329525 9294018 38 (by decide)
   (combineRun13 130 89 349949 198329525 4647009 37 (by decide)
   (combineRun13 130 89 349949 198329525 2323504 36 (by decide)
   (combineRun13 130 89 349949 198329525 1161752 35 (by decide)
   (combineRun13 130 89 349949 198329525 580876 34 (by decide)
   (combineRun13 130 89 349949 198329525 290438 33 (by decide)
   (combineRun13 130 89 349949 198329525 145219 32 (by decide)
   (combineRun13 130 89 349949 198329525 72609 31 (by decide)
   sweepPrefix13_130_89_349949_198329525
   (combineRun13 130 89 349949 198365829 36305 30 (by decide)
   (combineRun13 130 89 349949 198365829 18152 29 (by decide)
   sweepPrefix13_130_89_349949_198365829
   (combineRun13 130 89 349949 198374905 9076 28 (by decide)
   sweepPrefix13_130_89_349949_198374905
   proof13_13item934))
   proof13_13item935))
   proof13_13item936)
   proof13_13item937)
   proof13_13item938)
   proof13_13item939)
   proof13_13item940)
   proof13_13item941)
   proof13_13item942)
   proof13_13item943)
   proof13_13item944)
   proof13_13item945)
   proof13_13item946)
   proof13_13item947)
   proof13_13item948))
    (span_join9 (testY13 130 89) 174975 175014 175015
    (span_checked9 (testY13 130 89) 174975 39 proof13_13item949)
    (spanYofT13 130 89 175014 350029 130641781 391812441 (by decide +kernel)
  (combineRun13 130 89 350029 130641781 391812441 44 (by decide)
   (combineRun13 130 89 350029 130641781 195906220 43 (by decide)
   (combineRun13 130 89 350029 130641781 97953110 42 (by decide)
   (combineRun13 130 89 350029 130641781 48976555 41 (by decide)
   (combineRun13 130 89 350029 130641781 24488277 40 (by decide)
   (combineRun13 130 89 350029 130641781 12244138 39 (by decide)
   (combineRun13 130 89 350029 130641781 6122069 38 (by decide)
   (combineRun13 130 89 350029 130641781 3061034 37 (by decide)
   (combineRun13 130 89 350029 130641781 1530517 36 (by decide)
   (combineRun13 130 89 350029 130641781 765258 35 (by decide)
   (combineRun13 130 89 350029 130641781 382629 34 (by decide)
   (combineRun13 130 89 350029 130641781 191314 33 (by decide)
   (combineRun13 130 89 350029 130641781 95657 32 (by decide)
   sweepPrefix13_130_89_350029_130641781
   (combineRun13 130 89 350029 130689609 47829 31 (by decide)
   (combineRun13 130 89 350029 130689609 23914 30 (by decide)
   sweepPrefix13_130_89_350029_130689609
   (combineRun13 130 89 350029 130701566 11957 29 (by decide)
   sweepPrefix13_130_89_350029_130701566
   proof13_13item950))
   proof13_13item951))
   proof13_13item952)
   proof13_13item953)
   proof13_13item954)
   proof13_13item955)
   proof13_13item956)
   proof13_13item957)
   proof13_13item958)
   proof13_13item959)
   proof13_13item960)
   proof13_13item961)
   proof13_13item962)
   proof13_13item963))))
    (span_join9 (testY13 130 89) 175015 175017 175045
    (span_join9 (testY13 130 89) 175015 175016 175017
    (span_checked9 (testY13 130 89) 175015 1 proof13_13item964)
    (spanYofT13 130 89 175016 350033 128450371 385240101 (by decide +kernel)
  (combineRun13 130 89 350033 128450371 385240101 44 (by decide)
   (combineRun13 130 89 350033 128450371 192620050 43 (by decide)
   (combineRun13 130 89 350033 128450371 96310025 42 (by decide)
   (combineRun13 130 89 350033 128450371 48155012 41 (by decide)
   (combineRun13 130 89 350033 128450371 24077506 40 (by decide)
   (combineRun13 130 89 350033 128450371 12038753 39 (by decide)
   (combineRun13 130 89 350033 128450371 6019376 38 (by decide)
   (combineRun13 130 89 350033 128450371 3009688 37 (by decide)
   (combineRun13 130 89 350033 128450371 1504844 36 (by decide)
   (combineRun13 130 89 350033 128450371 752422 35 (by decide)
   (combineRun13 130 89 350033 128450371 376211 34 (by decide)
   (combineRun13 130 89 350033 128450371 188105 33 (by decide)
   (combineRun13 130 89 350033 128450371 94052 32 (by decide)
   sweepPrefix13_130_89_350033_128450371
   (combineRun13 130 89 350033 128497397 47026 31 (by decide)
   (combineRun13 130 89 350033 128497397 23513 30 (by decide)
   sweepPrefix13_130_89_350033_128497397
   (combineRun13 130 89 350033 128509153 11757 29 (by decide)
   (combineRun13 130 89 350033 128509153 5878 28 (by decide)
   sweepPrefix13_130_89_350033_128509153
   proof13_13item965)
   proof13_13item966))
   proof13_13item967))
   proof13_13item968)
   proof13_13item969)
   proof13_13item970)
   proof13_13item971)
   proof13_13item972)
   proof13_13item973)
   proof13_13item974)
   proof13_13item975)
   proof13_13item976)
   proof13_13item977)
   proof13_13item978)
   proof13_13item979)))
    (span_join9 (testY13 130 89) 175017 175044 175045
    (span_checked9 (testY13 130 89) 175017 27 proof13_13item980)
    (spanYofT13 130 89 175044 350089 104025371 311986210 (by decide +kernel)
  (combineRun13 130 89 350089 104025371 311986210 44 (by decide)
   (combineRun13 130 89 350089 104025371 155993105 43 (by decide)
   (combineRun13 130 89 350089 104025371 77996552 42 (by decide)
   (combineRun13 130 89 350089 104025371 38998276 41 (by decide)
   (combineRun13 130 89 350089 104025371 19499138 40 (by decide)
   (combineRun13 130 89 350089 104025371 9749569 39 (by decide)
   (combineRun13 130 89 350089 104025371 4874784 38 (by decide)
   (combineRun13 130 89 350089 104025371 2437392 37 (by decide)
   (combineRun13 130 89 350089 104025371 1218696 36 (by decide)
   (combineRun13 130 89 350089 104025371 609348 35 (by decide)
   (combineRun13 130 89 350089 104025371 304674 34 (by decide)
   (combineRun13 130 89 350089 104025371 152337 33 (by decide)
   (combineRun13 130 89 350089 104025371 76168 32 (by decide)
   (combineRun13 130 89 350089 104025371 38084 31 (by decide)
   (combineRun13 130 89 350089 104025371 19042 30 (by decide)
   sweepPrefix13_130_89_350089_104025371
   (combineRun13 130 89 350089 104034892 9521 29 (by decide)
   sweepPrefix13_130_89_350089_104034892
   (combineRun13 130 89 350089 104039652 4761 28 (by decide)
   sweepPrefix13_130_89_350089_104039652
   proof13_13item981)))
   proof13_13item982)
   proof13_13item983)
   proof13_13item984)
   proof13_13item985)
   proof13_13item986)
   proof13_13item987)
   proof13_13item988)
   proof13_13item989)
   proof13_13item990)
   proof13_13item991)
   proof13_13item992)
   proof13_13item993)
   proof13_13item994)
   proof13_13item995)))))
    (span_join9 (testY13 130 89) 175045 175069 175125
    (span_join9 (testY13 130 89) 175045 175047 175069
    (span_join9 (testY13 130 89) 175045 175046 175047
    (span_checked9 (testY13 130 89) 175045 1 proof13_13item996)
    (spanYofT13 130 89 175046 350093 102631643 307806230 (by decide +kernel)
  (combineRun13 130 89 350093 102631643 307806230 44 (by decide)
   (combineRun13 130 89 350093 102631643 153903115 43 (by decide)
   (combineRun13 130 89 350093 102631643 76951557 42 (by decide)
   (combineRun13 130 89 350093 102631643 38475778 41 (by decide)
   (combineRun13 130 89 350093 102631643 19237889 40 (by decide)
   (combineRun13 130 89 350093 102631643 9618944 39 (by decide)
   (combineRun13 130 89 350093 102631643 4809472 38 (by decide)
   (combineRun13 130 89 350093 102631643 2404736 37 (by decide)
   (combineRun13 130 89 350093 102631643 1202368 36 (by decide)
   (combineRun13 130 89 350093 102631643 601184 35 (by decide)
   (combineRun13 130 89 350093 102631643 300592 34 (by decide)
   (combineRun13 130 89 350093 102631643 150296 33 (by decide)
   (combineRun13 130 89 350093 102631643 75148 32 (by decide)
   sweepPrefix13_130_89_350093_102631643
   (combineRun13 130 89 350093 102669217 37574 31 (by decide)
   (combineRun13 130 89 350093 102669217 18787 30 (by decide)
   (combineRun13 130 89 350093 102669217 9393 29 (by decide)
   sweepPrefix13_130_89_350093_102669217
   proof13_13item997)
   proof13_13item998)
   proof13_13item999))
   proof13_13item1000)
   proof13_13item1001)
   proof13_13item1002)
   proof13_13item1003)
   proof13_13item1004)
   proof13_13item1005)
   proof13_13item1006)
   proof13_13item1007)
   proof13_13item1008)
   proof13_13item1009)
   proof13_13item1010)
   proof13_13item1011)))
    (span_join9 (testY13 130 89) 175047 175068 175069
    (span_checked9 (testY13 130 89) 175047 21 proof13_13item1012)
    (spanYofT13 130 89 175068 350137 89450458 268274066 (by decide +kernel)
  (combineRun13 130 89 350137 89450458 268274066 44 (by decide)
   (combineRun13 130 89 350137 89450458 134137033 43 (by decide)
   (combineRun13 130 89 350137 89450458 67068516 42 (by decide)
   (combineRun13 130 89 350137 89450458 33534258 41 (by decide)
   (combineRun13 130 89 350137 89450458 16767129 40 (by decide)
   (combineRun13 130 89 350137 89450458 8383564 39 (by decide)
   (combineRun13 130 89 350137 89450458 4191782 38 (by decide)
   (combineRun13 130 89 350137 89450458 2095891 37 (by decide)
   (combineRun13 130 89 350137 89450458 1047945 36 (by decide)
   (combineRun13 130 89 350137 89450458 523972 35 (by decide)
   (combineRun13 130 89 350137 89450458 261986 34 (by decide)
   (combineRun13 130 89 350137 89450458 130993 33 (by decide)
   (combineRun13 130 89 350137 89450458 65496 32 (by decide)
   (combineRun13 130 89 350137 89450458 32748 31 (by decide)
   sweepPrefix13_130_89_350137_89450458
   (combineRun13 130 89 350137 89466832 16374 30 (by decide)
   sweepPrefix13_130_89_350137_89466832
   (combineRun13 130 89 350137 89475019 8187 29 (by decide)
   sweepPrefix13_130_89_350137_89475019
   (combineRun13 130 89 350137 89479112 4094 28 (by decide)
   sweepPrefix13_130_89_350137_89479112
   proof13_13item1013))))
   proof13_13item1014)
   proof13_13item1015)
   proof13_13item1016)
   proof13_13item1017)
   proof13_13item1018)
   proof13_13item1019)
   proof13_13item1020)
   proof13_13item1021)
   proof13_13item1022)
   proof13_13item1023)
   proof13_13item1024)
   proof13_13item1025)
   proof13_13item1026))))
    (span_join9 (testY13 130 89) 175069 175107 175125
    (span_join9 (testY13 130 89) 175069 175106 175107
    (span_checked9 (testY13 130 89) 175069 37 proof13_13item1027)
    (spanYofT13 130 89 175106 350213 73214364 219579817 (by decide +kernel)
  (combineRun13 130 89 350213 73214364 219579817 44 (by decide)
   (combineRun13 130 89 350213 73214364 109789908 43 (by decide)
   (combineRun13 130 89 350213 73214364 54894954 42 (by decide)
   (combineRun13 130 89 350213 73214364 27447477 41 (by decide)
   (combineRun13 130 89 350213 73214364 13723738 40 (by decide)
   (combineRun13 130 89 350213 73214364 6861869 39 (by decide)
   (combineRun13 130 89 350213 73214364 3430934 38 (by decide)
   (combineRun13 130 89 350213 73214364 1715467 37 (by decide)
   (combineRun13 130 89 350213 73214364 857733 36 (by decide)
   (combineRun13 130 89 350213 73214364 428866 35 (by decide)
   (combineRun13 130 89 350213 73214364 214433 34 (by decide)
   (combineRun13 130 89 350213 73214364 107216 33 (by decide)
   (combineRun13 130 89 350213 73214364 53608 32 (by decide)
   (combineRun13 130 89 350213 73214364 26804 31 (by decide)
   sweepPrefix13_130_89_350213_73214364
   (combineRun13 130 89 350213 73227766 13402 30 (by decide)
   sweepPrefix13_130_89_350213_73227766
   (combineRun13 130 89 350213 73234467 6701 29 (by decide)
   sweepPrefix13_130_89_350213_73234467
   (combineRun13 130 89 350213 73237817 3351 28 (by decide)
   sweepPrefix13_130_89_350213_73237817
   proof13_13item1028))))
   proof13_13item1029)
   proof13_13item1030)
   proof13_13item1031)
   proof13_13item1032)
   proof13_13item1033)
   proof13_13item1034)
   proof13_13item1035)
   proof13_13item1036)
   proof13_13item1037)
   proof13_13item1038)
   proof13_13item1039)
   proof13_13item1040)
   proof13_13item1041)))
    (span_join9 (testY13 130 89) 175107 175124 175125
    (span_checked9 (testY13 130 89) 175107 17 proof13_13item1042)
    (spanYofT13 130 89 175124 350249 67419607 202200555 (by decide +kernel)
  (combineRun13 130 89 350249 67419607 202200555 44 (by decide)
   (combineRun13 130 89 350249 67419607 101100277 43 (by decide)
   (combineRun13 130 89 350249 67419607 50550138 42 (by decide)
   (combineRun13 130 89 350249 67419607 25275069 41 (by decide)
   (combineRun13 130 89 350249 67419607 12637534 40 (by decide)
   (combineRun13 130 89 350249 67419607 6318767 39 (by decide)
   (combineRun13 130 89 350249 67419607 3159383 38 (by decide)
   (combineRun13 130 89 350249 67419607 1579691 37 (by decide)
   (combineRun13 130 89 350249 67419607 789845 36 (by decide)
   (combineRun13 130 89 350249 67419607 394922 35 (by decide)
   (combineRun13 130 89 350249 67419607 197461 34 (by decide)
   (combineRun13 130 89 350249 67419607 98730 33 (by decide)
   (combineRun13 130 89 350249 67419607 49365 32 (by decide)
   (combineRun13 130 89 350249 67419607 24682 31 (by decide)
   sweepPrefix13_130_89_350249_67419607
   (combineRun13 130 89 350249 67431948 12341 30 (by decide)
   sweepPrefix13_130_89_350249_67431948
   (combineRun13 130 89 350249 67438118 6171 29 (by decide)
   sweepPrefix13_130_89_350249_67438118
   proof13_13item1043)))
   proof13_13item1044)
   proof13_13item1045)
   proof13_13item1046)
   proof13_13item1047)
   proof13_13item1048)
   proof13_13item1049)
   proof13_13item1050)
   proof13_13item1051)
   proof13_13item1052)
   proof13_13item1053)
   proof13_13item1054)
   proof13_13item1055)
   proof13_13item1056)))))))
    (span_join9 (testY13 130 89) 175125 175280 175405
    (span_join9 (testY13 130 89) 175125 175214 175280
    (span_join9 (testY13 130 89) 175125 175140 175214
    (span_join9 (testY13 130 89) 175125 175128 175140
    (span_checked9 (testY13 130 89) 175125 3 proof13_13item1057)
    (span_join9 (testY13 130 89) 175128 175129 175140
    (spanYofT13 130 89 175128 350257 66254444 198706071 (by decide +kernel)
  (combineRun13 130 89 350257 66254444 198706071 44 (by decide)
   (combineRun13 130 89 350257 66254444 99353035 43 (by decide)
   (combineRun13 130 89 350257 66254444 49676517 42 (by decide)
   (combineRun13 130 89 350257 66254444 24838258 41 (by decide)
   (combineRun13 130 89 350257 66254444 12419129 40 (by decide)
   (combineRun13 130 89 350257 66254444 6209564 39 (by decide)
   (combineRun13 130 89 350257 66254444 3104782 38 (by decide)
   (combineRun13 130 89 350257 66254444 1552391 37 (by decide)
   (combineRun13 130 89 350257 66254444 776195 36 (by decide)
   (combineRun13 130 89 350257 66254444 388097 35 (by decide)
   (combineRun13 130 89 350257 66254444 194048 34 (by decide)
   (combineRun13 130 89 350257 66254444 97024 33 (by decide)
   (combineRun13 130 89 350257 66254444 48512 32 (by decide)
   (combineRun13 130 89 350257 66254444 24256 31 (by decide)
   sweepPrefix13_130_89_350257_66254444
   (combineRun13 130 89 350257 66266572 12128 30 (by decide)
   sweepPrefix13_130_89_350257_66266572
   (combineRun13 130 89 350257 66272636 6064 29 (by decide)
   sweepPrefix13_130_89_350257_66272636
   proof13_13item1058)))
   proof13_13item1059)
   proof13_13item1060)
   proof13_13item1061)
   proof13_13item1062)
   proof13_13item1063)
   proof13_13item1064)
   proof13_13item1065)
   proof13_13item1066)
   proof13_13item1067)
   proof13_13item1068)
   proof13_13item1069)
   proof13_13item1070)
   proof13_13item1071))
    (span_checked9 (testY13 130 89) 175129 11 proof13_13item1072)))
    (span_join9 (testY13 130 89) 175140 175190 175214
    (span_join9 (testY13 130 89) 175140 175141 175190
    (spanYofT13 130 89 175140 350281 62988966 188912461 (by decide +kernel)
  (combineRun13 130 89 350281 62988966 188912461 44 (by decide)
   (combineRun13 130 89 350281 62988966 94456230 43 (by decide)
   (combineRun13 130 89 350281 62988966 47228115 42 (by decide)
   (combineRun13 130 89 350281 62988966 23614057 41 (by decide)
   (combineRun13 130 89 350281 62988966 11807028 40 (by decide)
   (combineRun13 130 89 350281 62988966 5903514 39 (by decide)
   (combineRun13 130 89 350281 62988966 2951757 38 (by decide)
   (combineRun13 130 89 350281 62988966 1475878 37 (by decide)
   (combineRun13 130 89 350281 62988966 737939 36 (by decide)
   (combineRun13 130 89 350281 62988966 368969 35 (by decide)
   (combineRun13 130 89 350281 62988966 184484 34 (by decide)
   (combineRun13 130 89 350281 62988966 92242 33 (by decide)
   (combineRun13 130 89 350281 62988966 46121 32 (by decide)
   (combineRun13 130 89 350281 62988966 23060 31 (by decide)
   sweepPrefix13_130_89_350281_62988966
   (combineRun13 130 89 350281 63000496 11530 30 (by decide)
   sweepPrefix13_130_89_350281_63000496
   (combineRun13 130 89 350281 63006261 5765 29 (by decide)
   sweepPrefix13_130_89_350281_63006261
   proof13_13item1073)))
   proof13_13item1074)
   proof13_13item1075)
   proof13_13item1076)
   proof13_13item1077)
   proof13_13item1078)
   proof13_13item1079)
   proof13_13item1080)
   proof13_13item1081)
   proof13_13item1082)
   proof13_13item1083)
   proof13_13item1084)
   proof13_13item1085)
   proof13_13item1086))
    (span_checked9 (testY13 130 89) 175141 49 proof13_13item1087))
    (span_join9 (testY13 130 89) 175190 175191 175214
    (spanYofT13 130 89 175190 350381 52260446 156736172 (by decide +kernel)
  (combineRun13 130 89 350381 52260446 156736172 44 (by decide)
   (combineRun13 130 89 350381 52260446 78368086 43 (by decide)
   (combineRun13 130 89 350381 52260446 39184043 42 (by decide)
   (combineRun13 130 89 350381 52260446 19592021 41 (by decide)
   (combineRun13 130 89 350381 52260446 9796010 40 (by decide)
   (combineRun13 130 89 350381 52260446 4898005 39 (by decide)
   (combineRun13 130 89 350381 52260446 2449002 38 (by decide)
   (combineRun13 130 89 350381 52260446 1224501 37 (by decide)
   (combineRun13 130 89 350381 52260446 612250 36 (by decide)
   (combineRun13 130 89 350381 52260446 306125 35 (by decide)
   (combineRun13 130 89 350381 52260446 153062 34 (by decide)
   (combineRun13 130 89 350381 52260446 76531 33 (by decide)
   (combineRun13 130 89 350381 52260446 38265 32 (by decide)
   (combineRun13 130 89 350381 52260446 19132 31 (by decide)
   sweepPrefix13_130_89_350381_52260446
   (combineRun13 130 89 350381 52270012 9566 30 (by decide)
   (combineRun13 130 89 350381 52270012 4783 29 (by decide)
   sweepPrefix13_130_89_350381_52270012
   proof13_13item1088)
   proof13_13item1089))
   proof13_13item1090)
   proof13_13item1091)
   proof13_13item1092)
   proof13_13item1093)
   proof13_13item1094)
   proof13_13item1095)
   proof13_13item1096)
   proof13_13item1097)
   proof13_13item1098)
   proof13_13item1099)
   proof13_13item1100)
   proof13_13item1101)
   proof13_13item1102))
    (span_checked9 (testY13 130 89) 175191 23 proof13_13item1103))))
    (span_join9 (testY13 130 89) 175214 175260 175280
    (span_join9 (testY13 130 89) 175214 175226 175260
    (span_join9 (testY13 130 89) 175214 175215 175226
    (spanYofT13 130 89 175214 350429 48312320 144895205 (by decide +kernel)
  (combineRun13 130 89 350429 48312320 144895205 44 (by decide)
   (combineRun13 130 89 350429 48312320 72447602 43 (by decide)
   (combineRun13 130 89 350429 48312320 36223801 42 (by decide)
   (combineRun13 130 89 350429 48312320 18111900 41 (by decide)
   (combineRun13 130 89 350429 48312320 9055950 40 (by decide)
   (combineRun13 130 89 350429 48312320 4527975 39 (by decide)
   (combineRun13 130 89 350429 48312320 2263987 38 (by decide)
   (combineRun13 130 89 350429 48312320 1131993 37 (by decide)
   (combineRun13 130 89 350429 48312320 565996 36 (by decide)
   (combineRun13 130 89 350429 48312320 282998 35 (by decide)
   (combineRun13 130 89 350429 48312320 141499 34 (by decide)
   (combineRun13 130 89 350429 48312320 70749 33 (by decide)
   (combineRun13 130 89 350429 48312320 35374 32 (by decide)
   (combineRun13 130 89 350429 48312320 17687 31 (by decide)
   sweepPrefix13_130_89_350429_48312320
   (combineRun13 130 89 350429 48321163 8844 30 (by decide)
   (combineRun13 130 89 350429 48321163 4422 29 (by decide)
   sweepPrefix13_130_89_350429_48321163
   proof13_13item1104)
   proof13_13item1105))
   proof13_13item1106)
   proof13_13item1107)
   proof13_13item1108)
   proof13_13item1109)
   proof13_13item1110)
   proof13_13item1111)
   proof13_13item1112)
   proof13_13item1113)
   proof13_13item1114)
   proof13_13item1115)
   proof13_13item1116)
   proof13_13item1117)
   proof13_13item1118))
    (span_checked9 (testY13 130 89) 175215 11 proof13_13item1119))
    (span_join9 (testY13 130 89) 175226 175227 175260
    (spanYofT13 130 89 175226 350453 46554164 139622260 (by decide +kernel)
  (combineRun13 130 89 350453 46554164 139622260 44 (by decide)
   (combineRun13 130 89 350453 46554164 69811130 43 (by decide)
   (combineRun13 130 89 350453 46554164 34905565 42 (by decide)
   (combineRun13 130 89 350453 46554164 17452782 41 (by decide)
   (combineRun13 130 89 350453 46554164 8726391 40 (by decide)
   (combineRun13 130 89 350453 46554164 4363195 39 (by decide)
   (combineRun13 130 89 350453 46554164 2181597 38 (by decide)
   (combineRun13 130 89 350453 46554164 1090798 37 (by decide)
   (combineRun13 130 89 350453 46554164 545399 36 (by decide)
   (combineRun13 130 89 350453 46554164 272699 35 (by decide)
   (combineRun13 130 89 350453 46554164 136349 34 (by decide)
   (combineRun13 130 89 350453 46554164 68174 33 (by decide)
   (combineRun13 130 89 350453 46554164 34087 32 (by decide)
   (combineRun13 130 89 350453 46554164 17043 31 (by decide)
   sweepPrefix13_130_89_350453_46554164
   (combineRun13 130 89 350453 46562685 8522 30 (by decide)
   (combineRun13 130 89 350453 46562685 4261 29 (by decide)
   sweepPrefix13_130_89_350453_46562685
   proof13_13item1120)
   proof13_13item1121))
   proof13_13item1122)
   proof13_13item1123)
   proof13_13item1124)
   proof13_13item1125)
   proof13_13item1126)
   proof13_13item1127)
   proof13_13item1128)
   proof13_13item1129)
   proof13_13item1130)
   proof13_13item1131)
   proof13_13item1132)
   proof13_13item1133)
   proof13_13item1134))
    (span_checked9 (testY13 130 89) 175227 33 proof13_13item1135)))
    (span_join9 (testY13 130 89) 175260 175274 175280
    (span_join9 (testY13 130 89) 175260 175261 175274
    (spanYofT13 130 89 175260 350521 42203719 126574684 (by decide +kernel)
  (combineRun13 130 89 350521 42203719 126574684 44 (by decide)
   (combineRun13 130 89 350521 42203719 63287342 43 (by decide)
   (combineRun13 130 89 350521 42203719 31643671 42 (by decide)
   (combineRun13 130 89 350521 42203719 15821835 41 (by decide)
   (combineRun13 130 89 350521 42203719 7910917 40 (by decide)
   (combineRun13 130 89 350521 42203719 3955458 39 (by decide)
   (combineRun13 130 89 350521 42203719 1977729 38 (by decide)
   (combineRun13 130 89 350521 42203719 988864 37 (by decide)
   (combineRun13 130 89 350521 42203719 494432 36 (by decide)
   (combineRun13 130 89 350521 42203719 247216 35 (by decide)
   (combineRun13 130 89 350521 42203719 123608 34 (by decide)
   (combineRun13 130 89 350521 42203719 61804 33 (by decide)
   (combineRun13 130 89 350521 42203719 30902 32 (by decide)
   (combineRun13 130 89 350521 42203719 15451 31 (by decide)
   sweepPrefix13_130_89_350521_42203719
   (combineRun13 130 89 350521 42211444 7726 30 (by decide)
   sweepPrefix13_130_89_350521_42211444
   (combineRun13 130 89 350521 42215307 3863 29 (by decide)
   sweepPrefix13_130_89_350521_42215307
   proof13_13item1136)))
   proof13_13item1137)
   proof13_13item1138)
   proof13_13item1139)
   proof13_13item1140)
   proof13_13item1141)
   proof13_13item1142)
   proof13_13item1143)
   proof13_13item1144)
   proof13_13item1145)
   proof13_13item1146)
   proof13_13item1147)
   proof13_13item1148)
   proof13_13item1149))
    (span_checked9 (testY13 130 89) 175261 13 proof13_13item1150))
    (span_join9 (testY13 130 89) 175274 175275 175280
    (spanYofT13 130 89 175274 350549 40640346 121885914 (by decide +kernel)
  (combineRun13 130 89 350549 40640346 121885914 44 (by decide)
   (combineRun13 130 89 350549 40640346 60942957 43 (by decide)
   (combineRun13 130 89 350549 40640346 30471478 42 (by decide)
   (combineRun13 130 89 350549 40640346 15235739 41 (by decide)
   (combineRun13 130 89 350549 40640346 7617869 40 (by decide)
   (combineRun13 130 89 350549 40640346 3808934 39 (by decide)
   (combineRun13 130 89 350549 40640346 1904467 38 (by decide)
   (combineRun13 130 89 350549 40640346 952233 37 (by decide)
   (combineRun13 130 89 350549 40640346 476116 36 (by decide)
   (combineRun13 130 89 350549 40640346 238058 35 (by decide)
   (combineRun13 130 89 350549 40640346 119029 34 (by decide)
   (combineRun13 130 89 350549 40640346 59514 33 (by decide)
   (combineRun13 130 89 350549 40640346 29757 32 (by decide)
   (combineRun13 130 89 350549 40640346 14878 31 (by decide)
   (combineRun13 130 89 350549 40640346 7439 30 (by decide)
   sweepPrefix13_130_89_350549_40640346
   (combineRun13 130 89 350549 40644065 3720 29 (by decide)
   sweepPrefix13_130_89_350549_40644065
   proof13_13item1151))
   proof13_13item1152)
   proof13_13item1153)
   proof13_13item1154)
   proof13_13item1155)
   proof13_13item1156)
   proof13_13item1157)
   proof13_13item1158)
   proof13_13item1159)
   proof13_13item1160)
   proof13_13item1161)
   proof13_13item1162)
   proof13_13item1163)
   proof13_13item1164)
   proof13_13item1165))
    (span_checked9 (testY13 130 89) 175275 5 proof13_13item1166)))))
    (span_join9 (testY13 130 89) 175280 175317 175405
    (span_join9 (testY13 130 89) 175280 175297 175317
    (span_join9 (testY13 130 89) 175280 175281 175297
    (spanYofT13 130 89 175280 350561 40005302 119981334 (by decide +kernel)
  (combineRun13 130 89 350561 40005302 119981334 44 (by decide)
   (combineRun13 130 89 350561 40005302 59990667 43 (by decide)
   (combineRun13 130 89 350561 40005302 29995333 42 (by decide)
   (combineRun13 130 89 350561 40005302 14997666 41 (by decide)
   (combineRun13 130 89 350561 40005302 7498833 40 (by decide)
   (combineRun13 130 89 350561 40005302 3749416 39 (by decide)
   (combineRun13 130 89 350561 40005302 1874708 38 (by decide)
   (combineRun13 130 89 350561 40005302 937354 37 (by decide)
   (combineRun13 130 89 350561 40005302 468677 36 (by decide)
   (combineRun13 130 89 350561 40005302 234338 35 (by decide)
   (combineRun13 130 89 350561 40005302 117169 34 (by decide)
   (combineRun13 130 89 350561 40005302 58584 33 (by decide)
   (combineRun13 130 89 350561 40005302 29292 32 (by decide)
   (combineRun13 130 89 350561 40005302 14646 31 (by decide)
   sweepPrefix13_130_89_350561_40005302
   proof13_13item1167)
   proof13_13item1168)
   proof13_13item1169)
   proof13_13item1170)
   proof13_13item1171)
   proof13_13item1172)
   proof13_13item1173)
   proof13_13item1174)
   proof13_13item1175)
   proof13_13item1176)
   proof13_13item1177)
   proof13_13item1178)
   proof13_13item1179)
   proof13_13item1180))
    (span_join9 (testY13 130 89) 175281 175296 175297
    (span_checked9 (testY13 130 89) 175281 15 proof13_13item1181)
    (spanYofT13 130 89 175296 350593 38405192 115182384 (by decide +kernel)
  (combineRun13 130 89 350593 38405192 115182384 44 (by decide)
   (combineRun13 130 89 350593 38405192 57591192 43 (by decide)
   (combineRun13 130 89 350593 38405192 28795596 42 (by decide)
   (combineRun13 130 89 350593 38405192 14397798 41 (by decide)
   (combineRun13 130 89 350593 38405192 7198899 40 (by decide)
   (combineRun13 130 89 350593 38405192 3599449 39 (by decide)
   (combineRun13 130 89 350593 38405192 1799724 38 (by decide)
   (combineRun13 130 89 350593 38405192 899862 37 (by decide)
   (combineRun13 130 89 350593 38405192 449931 36 (by decide)
   (combineRun13 130 89 350593 38405192 224965 35 (by decide)
   (combineRun13 130 89 350593 38405192 112482 34 (by decide)
   (combineRun13 130 89 350593 38405192 56241 33 (by decide)
   (combineRun13 130 89 350593 38405192 28120 32 (by decide)
   (combineRun13 130 89 350593 38405192 14060 31 (by decide)
   sweepPrefix13_130_89_350593_38405192
   (combineRun13 130 89 350593 38412222 7030 30 (by decide)
   sweepPrefix13_130_89_350593_38412222
   (combineRun13 130 89 350593 38415737 3515 29 (by decide)
   sweepPrefix13_130_89_350593_38415737
   proof13_13item1182)))
   proof13_13item1183)
   proof13_13item1184)
   proof13_13item1185)
   proof13_13item1186)
   proof13_13item1187)
   proof13_13item1188)
   proof13_13item1189)
   proof13_13item1190)
   proof13_13item1191)
   proof13_13item1192)
   proof13_13item1193)
   proof13_13item1194)
   proof13_13item1195))))
    (span_join9 (testY13 130 89) 175297 175309 175317
    (span_join9 (testY13 130 89) 175297 175308 175309
    (span_checked9 (testY13 130 89) 175297 11 proof13_13item1196)
    (spanYofT13 130 89 175308 350617 37286836 111828285 (by decide +kernel)
  (combineRun13 130 89 350617 37286836 111828285 44 (by decide)
   (combineRun13 130 89 350617 37286836 55914142 43 (by decide)
   (combineRun13 130 89 350617 37286836 27957071 42 (by decide)
   (combineRun13 130 89 350617 37286836 13978535 41 (by decide)
   (combineRun13 130 89 350617 37286836 6989267 40 (by decide)
   (combineRun13 130 89 350617 37286836 3494633 39 (by decide)
   (combineRun13 130 89 350617 37286836 1747316 38 (by decide)
   (combineRun13 130 89 350617 37286836 873658 37 (by decide)
   (combineRun13 130 89 350617 37286836 436829 36 (by decide)
   (combineRun13 130 89 350617 37286836 218414 35 (by decide)
   (combineRun13 130 89 350617 37286836 109207 34 (by decide)
   (combineRun13 130 89 350617 37286836 54603 33 (by decide)
   (combineRun13 130 89 350617 37286836 27301 32 (by decide)
   (combineRun13 130 89 350617 37286836 13650 31 (by decide)
   sweepPrefix13_130_89_350617_37286836
   proof13_13item1197)
   proof13_13item1198)
   proof13_13item1199)
   proof13_13item1200)
   proof13_13item1201)
   proof13_13item1202)
   proof13_13item1203)
   proof13_13item1204)
   proof13_13item1205)
   proof13_13item1206)
   proof13_13item1207)
   proof13_13item1208)
   proof13_13item1209)
   proof13_13item1210)))
    (span_join9 (testY13 130 89) 175309 175316 175317
    (span_checked9 (testY13 130 89) 175309 7 proof13_13item1211)
    (spanYofT13 130 89 175316 350633 36576841 109698913 (by decide +kernel)
  (combineRun13 130 89 350633 36576841 109698913 44 (by decide)
   (combineRun13 130 89 350633 36576841 54849456 43 (by decide)
   (combineRun13 130 89 350633 36576841 27424728 42 (by decide)
   (combineRun13 130 89 350633 36576841 13712364 41 (by decide)
   (combineRun13 130 89 350633 36576841 6856182 40 (by decide)
   (combineRun13 130 89 350633 36576841 3428091 39 (by decide)
   (combineRun13 130 89 350633 36576841 1714045 38 (by decide)
   (combineRun13 130 89 350633 36576841 857022 37 (by decide)
   (combineRun13 130 89 350633 36576841 428511 36 (by decide)
   (combineRun13 130 89 350633 36576841 214255 35 (by decide)
   (combineRun13 130 89 350633 36576841 107127 34 (by decide)
   (combineRun13 130 89 350633 36576841 53563 33 (by decide)
   (combineRun13 130 89 350633 36576841 26781 32 (by decide)
   (combineRun13 130 89 350633 36576841 13390 31 (by decide)
   sweepPrefix13_130_89_350633_36576841
   proof13_13item1212)
   proof13_13item1213)
   proof13_13item1214)
   proof13_13item1215)
   proof13_13item1216)
   proof13_13item1217)
   proof13_13item1218)
   proof13_13item1219)
   proof13_13item1220)
   proof13_13item1221)
   proof13_13item1222)
   proof13_13item1223)
   proof13_13item1224)
   proof13_13item1225)))))
    (span_join9 (testY13 130 89) 175317 175369 175405
    (span_join9 (testY13 130 89) 175317 175339 175369
    (span_join9 (testY13 130 89) 175317 175338 175339
    (span_checked9 (testY13 130 89) 175317 21 proof13_13item1226)
    (spanYofT13 130 89 175338 350677 34757132 104241356 (by decide +kernel)
  (combineRun13 130 89 350677 34757132 104241356 44 (by decide)
   (combineRun13 130 89 350677 34757132 52120678 43 (by decide)
   (combineRun13 130 89 350677 34757132 26060339 42 (by decide)
   (combineRun13 130 89 350677 34757132 13030169 41 (by decide)
   (combineRun13 130 89 350677 34757132 6515084 40 (by decide)
   (combineRun13 130 89 350677 34757132 3257542 39 (by decide)
   (combineRun13 130 89 350677 34757132 1628771 38 (by decide)
   (combineRun13 130 89 350677 34757132 814385 37 (by decide)
   (combineRun13 130 89 350677 34757132 407192 36 (by decide)
   (combineRun13 130 89 350677 34757132 203596 35 (by decide)
   (combineRun13 130 89 350677 34757132 101798 34 (by decide)
   (combineRun13 130 89 350677 34757132 50899 33 (by decide)
   (combineRun13 130 89 350677 34757132 25449 32 (by decide)
   (combineRun13 130 89 350677 34757132 12724 31 (by decide)
   sweepPrefix13_130_89_350677_34757132
   (combineRun13 130 89 350677 34763494 6362 30 (by decide)
   sweepPrefix13_130_89_350677_34763494
   proof13_13item1227))
   proof13_13item1228)
   proof13_13item1229)
   proof13_13item1230)
   proof13_13item1231)
   proof13_13item1232)
   proof13_13item1233)
   proof13_13item1234)
   proof13_13item1235)
   proof13_13item1236)
   proof13_13item1237)
   proof13_13item1238)
   proof13_13item1239)
   proof13_13item1240)))
    (span_join9 (testY13 130 89) 175339 175368 175369
    (span_checked9 (testY13 130 89) 175339 29 proof13_13item1241)
    (spanYofT13 130 89 175368 350737 32549579 97620607 (by decide +kernel)
  (combineRun13 130 89 350737 32549579 97620607 44 (by decide)
   (combineRun13 130 89 350737 32549579 48810303 43 (by decide)
   (combineRun13 130 89 350737 32549579 24405151 42 (by decide)
   (combineRun13 130 89 350737 32549579 12202575 41 (by decide)
   (combineRun13 130 89 350737 32549579 6101287 40 (by decide)
   (combineRun13 130 89 350737 32549579 3050643 39 (by decide)
   (combineRun13 130 89 350737 32549579 1525321 38 (by decide)
   (combineRun13 130 89 350737 32549579 762660 37 (by decide)
   (combineRun13 130 89 350737 32549579 381330 36 (by decide)
   (combineRun13 130 89 350737 32549579 190665 35 (by decide)
   (combineRun13 130 89 350737 32549579 95332 34 (by decide)
   (combineRun13 130 89 350737 32549579 47666 33 (by decide)
   (combineRun13 130 89 350737 32549579 23833 32 (by decide)
   (combineRun13 130 89 350737 32549579 11916 31 (by decide)
   sweepPrefix13_130_89_350737_32549579
   (combineRun13 130 89 350737 32555537 5958 30 (by decide)
   sweepPrefix13_130_89_350737_32555537
   proof13_13item1242))
   proof13_13item1243)
   proof13_13item1244)
   proof13_13item1245)
   proof13_13item1246)
   proof13_13item1247)
   proof13_13item1248)
   proof13_13item1249)
   proof13_13item1250)
   proof13_13item1251)
   proof13_13item1252)
   proof13_13item1253)
   proof13_13item1254)
   proof13_13item1255))))
    (span_join9 (testY13 130 89) 175369 175395 175405
    (span_join9 (testY13 130 89) 175369 175394 175395
    (span_checked9 (testY13 130 89) 175369 25 proof13_13item1256)
    (spanYofT13 130 89 175394 350789 30851875 92528960 (by decide +kernel)
  (combineRun13 130 89 350789 30851875 92528960 44 (by decide)
   (combineRun13 130 89 350789 30851875 46264480 43 (by decide)
   (combineRun13 130 89 350789 30851875 23132240 42 (by decide)
   (combineRun13 130 89 350789 30851875 11566120 41 (by decide)
   (combineRun13 130 89 350789 30851875 5783060 40 (by decide)
   (combineRun13 130 89 350789 30851875 2891530 39 (by decide)
   (combineRun13 130 89 350789 30851875 1445765 38 (by decide)
   (combineRun13 130 89 350789 30851875 722882 37 (by decide)
   (combineRun13 130 89 350789 30851875 361441 36 (by decide)
   (combineRun13 130 89 350789 30851875 180720 35 (by decide)
   (combineRun13 130 89 350789 30851875 90360 34 (by decide)
   (combineRun13 130 89 350789 30851875 45180 33 (by decide)
   (combineRun13 130 89 350789 30851875 22590 32 (by decide)
   (combineRun13 130 89 350789 30851875 11295 31 (by decide)
   sweepPrefix13_130_89_350789_30851875
   proof13_13item1257)
   proof13_13item1258)
   proof13_13item1259)
   proof13_13item1260)
   proof13_13item1261)
   proof13_13item1262)
   proof13_13item1263)
   proof13_13item1264)
   proof13_13item1265)
   proof13_13item1266)
   proof13_13item1267)
   proof13_13item1268)
   proof13_13item1269)
   proof13_13item1270)))
    (span_join9 (testY13 130 89) 175395 175404 175405
    (span_checked9 (testY13 130 89) 175395 9 proof13_13item1271)
    (spanYofT13 130 89 175404 350809 30245262 90709646 (by decide +kernel)
  (combineRun13 130 89 350809 30245262 90709646 44 (by decide)
   (combineRun13 130 89 350809 30245262 45354823 43 (by decide)
   (combineRun13 130 89 350809 30245262 22677411 42 (by decide)
   (combineRun13 130 89 350809 30245262 11338705 41 (by decide)
   (combineRun13 130 89 350809 30245262 5669352 40 (by decide)
   (combineRun13 130 89 350809 30245262 2834676 39 (by decide)
   (combineRun13 130 89 350809 30245262 1417338 38 (by decide)
   (combineRun13 130 89 350809 30245262 708669 37 (by decide)
   (combineRun13 130 89 350809 30245262 354334 36 (by decide)
   (combineRun13 130 89 350809 30245262 177167 35 (by decide)
   (combineRun13 130 89 350809 30245262 88583 34 (by decide)
   (combineRun13 130 89 350809 30245262 44291 33 (by decide)
   (combineRun13 130 89 350809 30245262 22145 32 (by decide)
   (combineRun13 130 89 350809 30245262 11072 31 (by decide)
   sweepPrefix13_130_89_350809_30245262
   proof13_13item1272)
   proof13_13item1273)
   proof13_13item1274)
   proof13_13item1275)
   proof13_13item1276)
   proof13_13item1277)
   proof13_13item1278)
   proof13_13item1279)
   proof13_13item1280)
   proof13_13item1281)
   proof13_13item1282)
   proof13_13item1283)
   proof13_13item1284)
   proof13_13item1285))))))))
    (span_join9 (testY13 130 89) 175405 176452 183026
    (span_join9 (testY13 130 89) 175405 175645 176452
    (span_join9 (testY13 130 89) 175405 175530 175645
    (span_join9 (testY13 130 89) 175405 175470 175530
    (span_join9 (testY13 130 89) 175405 175434 175470
    (span_checked9 (testY13 130 89) 175405 29 proof13_13item1286)
    (span_join9 (testY13 130 89) 175434 175435 175470
    (spanYofT13 130 89 175434 350869 28560941 85658141 (by decide +kernel)
  (combineRun13 130 89 350869 28560941 85658141 44 (by decide)
   (combineRun13 130 89 350869 28560941 42829070 43 (by decide)
   (combineRun13 130 89 350869 28560941 21414535 42 (by decide)
   (combineRun13 130 89 350869 28560941 10707267 41 (by decide)
   (combineRun13 130 89 350869 28560941 5353633 40 (by decide)
   (combineRun13 130 89 350869 28560941 2676816 39 (by decide)
   (combineRun13 130 89 350869 28560941 1338408 38 (by decide)
   (combineRun13 130 89 350869 28560941 669204 37 (by decide)
   (combineRun13 130 89 350869 28560941 334602 36 (by decide)
   (combineRun13 130 89 350869 28560941 167301 35 (by decide)
   (combineRun13 130 89 350869 28560941 83650 34 (by decide)
   (combineRun13 130 89 350869 28560941 41825 33 (by decide)
   (combineRun13 130 89 350869 28560941 20912 32 (by decide)
   (combineRun13 130 89 350869 28560941 10456 31 (by decide)
   (combineRun13 130 89 350869 28560941 5228 30 (by decide)
   sweepPrefix13_130_89_350869_28560941
   proof13_13item1287)
   proof13_13item1288)
   proof13_13item1289)
   proof13_13item1290)
   proof13_13item1291)
   proof13_13item1292)
   proof13_13item1293)
   proof13_13item1294)
   proof13_13item1295)
   proof13_13item1296)
   proof13_13item1297)
   proof13_13item1298)
   proof13_13item1299)
   proof13_13item1300)
   proof13_13item1301))
    (span_checked9 (testY13 130 89) 175435 35 proof13_13item1302)))
    (span_join9 (testY13 130 89) 175470 175494 175530
    (span_join9 (testY13 130 89) 175470 175471 175494
    (spanYofT13 130 89 175470 350941 26772502 80294368 (by decide +kernel)
  (combineRun13 130 89 350941 26772502 80294368 44 (by decide)
   (combineRun13 130 89 350941 26772502 40147184 43 (by decide)
   (combineRun13 130 89 350941 26772502 20073592 42 (by decide)
   (combineRun13 130 89 350941 26772502 10036796 41 (by decide)
   (combineRun13 130 89 350941 26772502 5018398 40 (by decide)
   (combineRun13 130 89 350941 26772502 2509199 39 (by decide)
   (combineRun13 130 89 350941 26772502 1254599 38 (by decide)
   (combineRun13 130 89 350941 26772502 627299 37 (by decide)
   (combineRun13 130 89 350941 26772502 313649 36 (by decide)
   (combineRun13 130 89 350941 26772502 156824 35 (by decide)
   (combineRun13 130 89 350941 26772502 78412 34 (by decide)
   (combineRun13 130 89 350941 26772502 39206 33 (by decide)
   (combineRun13 130 89 350941 26772502 19603 32 (by decide)
   (combineRun13 130 89 350941 26772502 9801 31 (by decide)
   (combineRun13 130 89 350941 26772502 4900 30 (by decide)
   sweepPrefix13_130_89_350941_26772502
   proof13_13item1303)
   proof13_13item1304)
   proof13_13item1305)
   proof13_13item1306)
   proof13_13item1307)
   proof13_13item1308)
   proof13_13item1309)
   proof13_13item1310)
   proof13_13item1311)
   proof13_13item1312)
   proof13_13item1313)
   proof13_13item1314)
   proof13_13item1315)
   proof13_13item1316)
   proof13_13item1317))
    (span_checked9 (testY13 130 89) 175471 23 proof13_13item1318))
    (span_join9 (testY13 130 89) 175494 175495 175530
    (spanYofT13 130 89 175494 350989 25700007 77077810 (by decide +kernel)
  (combineRun13 130 89 350989 25700007 77077810 44 (by decide)
   (combineRun13 130 89 350989 25700007 38538905 43 (by decide)
   (combineRun13 130 89 350989 25700007 19269452 42 (by decide)
   (combineRun13 130 89 350989 25700007 9634726 41 (by decide)
   (combineRun13 130 89 350989 25700007 4817363 40 (by decide)
   (combineRun13 130 89 350989 25700007 2408681 39 (by decide)
   (combineRun13 130 89 350989 25700007 1204340 38 (by decide)
   (combineRun13 130 89 350989 25700007 602170 37 (by decide)
   (combineRun13 130 89 350989 25700007 301085 36 (by decide)
   (combineRun13 130 89 350989 25700007 150542 35 (by decide)
   (combineRun13 130 89 350989 25700007 75271 34 (by decide)
   (combineRun13 130 89 350989 25700007 37635 33 (by decide)
   (combineRun13 130 89 350989 25700007 18817 32 (by decide)
   (combineRun13 130 89 350989 25700007 9408 31 (by decide)
   sweepPrefix13_130_89_350989_25700007
   proof13_13item1319)
   proof13_13item1320)
   proof13_13item1321)
   proof13_13item1322)
   proof13_13item1323)
   proof13_13item1324)
   proof13_13item1325)
   proof13_13item1326)
   proof13_13item1327)
   proof13_13item1328)
   proof13_13item1329)
   proof13_13item1330)
   proof13_13item1331)
   proof13_13item1332))
    (span_checked9 (testY13 130 89) 175495 35 proof13_13item1333))))
    (span_join9 (testY13 130 89) 175530 175548 175645
    (span_join9 (testY13 130 89) 175530 175536 175548
    (span_join9 (testY13 130 89) 175530 175531 175536
    (spanYofT13 130 89 175530 351061 24243716 72710196 (by decide +kernel)
  (combineRun13 130 89 351061 24243716 72710196 44 (by decide)
   (combineRun13 130 89 351061 24243716 36355098 43 (by decide)
   (combineRun13 130 89 351061 24243716 18177549 42 (by decide)
   (combineRun13 130 89 351061 24243716 9088774 41 (by decide)
   (combineRun13 130 89 351061 24243716 4544387 40 (by decide)
   (combineRun13 130 89 351061 24243716 2272193 39 (by decide)
   (combineRun13 130 89 351061 24243716 1136096 38 (by decide)
   (combineRun13 130 89 351061 24243716 568048 37 (by decide)
   (combineRun13 130 89 351061 24243716 284024 36 (by decide)
   (combineRun13 130 89 351061 24243716 142012 35 (by decide)
   (combineRun13 130 89 351061 24243716 71006 34 (by decide)
   (combineRun13 130 89 351061 24243716 35503 33 (by decide)
   (combineRun13 130 89 351061 24243716 17751 32 (by decide)
   (combineRun13 130 89 351061 24243716 8875 31 (by decide)
   sweepPrefix13_130_89_351061_24243716
   proof13_13item1334)
   proof13_13item1335)
   proof13_13item1336)
   proof13_13item1337)
   proof13_13item1338)
   proof13_13item1339)
   proof13_13item1340)
   proof13_13item1341)
   proof13_13item1342)
   proof13_13item1343)
   proof13_13item1344)
   proof13_13item1345)
   proof13_13item1346)
   proof13_13item1347))
    (span_checked9 (testY13 130 89) 175531 5 proof13_13item1348))
    (span_join9 (testY13 130 89) 175536 175537 175548
    (spanYofT13 130 89 175536 351073 24016950 72030094 (by decide +kernel)
  (combineRun13 130 89 351073 24016950 72030094 44 (by decide)
   (combineRun13 130 89 351073 24016950 36015047 43 (by decide)
   (combineRun13 130 89 351073 24016950 18007523 42 (by decide)
   (combineRun13 130 89 351073 24016950 9003761 41 (by decide)
   (combineRun13 130 89 351073 24016950 4501880 40 (by decide)
   (combineRun13 130 89 351073 24016950 2250940 39 (by decide)
   (combineRun13 130 89 351073 24016950 1125470 38 (by decide)
   (combineRun13 130 89 351073 24016950 562735 37 (by decide)
   (combineRun13 130 89 351073 24016950 281367 36 (by decide)
   (combineRun13 130 89 351073 24016950 140683 35 (by decide)
   (combineRun13 130 89 351073 24016950 70341 34 (by decide)
   (combineRun13 130 89 351073 24016950 35170 33 (by decide)
   (combineRun13 130 89 351073 24016950 17585 32 (by decide)
   (combineRun13 130 89 351073 24016950 8792 31 (by decide)
   sweepPrefix13_130_89_351073_24016950
   proof13_13item1349)
   proof13_13item1350)
   proof13_13item1351)
   proof13_13item1352)
   proof13_13item1353)
   proof13_13item1354)
   proof13_13item1355)
   proof13_13item1356)
   proof13_13item1357)
   proof13_13item1358)
   proof13_13item1359)
   proof13_13item1360)
   proof13_13item1361)
   proof13_13item1362))
    (span_checked9 (testY13 130 89) 175537 11 proof13_13item1363)))
    (span_join9 (testY13 130 89) 175548 175634 175645
    (span_join9 (testY13 130 89) 175548 175549 175634
    (spanYofT13 130 89 175548 351097 23575956 70707491 (by decide +kernel)
  (combineRun13 130 89 351097 23575956 70707491 44 (by decide)
   (combineRun13 130 89 351097 23575956 35353745 43 (by decide)
   (combineRun13 130 89 351097 23575956 17676872 42 (by decide)
   (combineRun13 130 89 351097 23575956 8838436 41 (by decide)
   (combineRun13 130 89 351097 23575956 4419218 40 (by decide)
   (combineRun13 130 89 351097 23575956 2209609 39 (by decide)
   (combineRun13 130 89 351097 23575956 1104804 38 (by decide)
   (combineRun13 130 89 351097 23575956 552402 37 (by decide)
   (combineRun13 130 89 351097 23575956 276201 36 (by decide)
   (combineRun13 130 89 351097 23575956 138100 35 (by decide)
   (combineRun13 130 89 351097 23575956 69050 34 (by decide)
   (combineRun13 130 89 351097 23575956 34525 33 (by decide)
   (combineRun13 130 89 351097 23575956 17262 32 (by decide)
   (combineRun13 130 89 351097 23575956 8631 31 (by decide)
   sweepPrefix13_130_89_351097_23575956
   proof13_13item1364)
   proof13_13item1365)
   proof13_13item1366)
   proof13_13item1367)
   proof13_13item1368)
   proof13_13item1369)
   proof13_13item1370)
   proof13_13item1371)
   proof13_13item1372)
   proof13_13item1373)
   proof13_13item1374)
   proof13_13item1375)
   proof13_13item1376)
   proof13_13item1377))
    (span_checked9 (testY13 130 89) 175549 85 proof13_13item1378))
    (span_join9 (testY13 130 89) 175634 175644 175645
    (span_checked9 (testY13 130 89) 175634 10 proof13_13item1379)
    (spanYofT13 130 89 175644 351289 20557962 61656120 (by decide +kernel)
  (combineRun13 130 89 351289 20557962 61656120 44 (by decide)
   (combineRun13 130 89 351289 20557962 30828060 43 (by decide)
   (combineRun13 130 89 351289 20557962 15414030 42 (by decide)
   (combineRun13 130 89 351289 20557962 7707015 41 (by decide)
   (combineRun13 130 89 351289 20557962 3853507 40 (by decide)
   (combineRun13 130 89 351289 20557962 1926753 39 (by decide)
   (combineRun13 130 89 351289 20557962 963376 38 (by decide)
   (combineRun13 130 89 351289 20557962 481688 37 (by decide)
   (combineRun13 130 89 351289 20557962 240844 36 (by decide)
   (combineRun13 130 89 351289 20557962 120422 35 (by decide)
   (combineRun13 130 89 351289 20557962 60211 34 (by decide)
   (combineRun13 130 89 351289 20557962 30105 33 (by decide)
   (combineRun13 130 89 351289 20557962 15052 32 (by decide)
   (combineRun13 130 89 351289 20557962 7526 31 (by decide)
   sweepPrefix13_130_89_351289_20557962
   proof13_13item1380)
   proof13_13item1381)
   proof13_13item1382)
   proof13_13item1383)
   proof13_13item1384)
   proof13_13item1385)
   proof13_13item1386)
   proof13_13item1387)
   proof13_13item1388)
   proof13_13item1389)
   proof13_13item1390)
   proof13_13item1391)
   proof13_13item1392)
   proof13_13item1393))))))
    (span_join9 (testY13 130 89) 175645 175898 176452
    (span_join9 (testY13 130 89) 175645 175718 175898
    (span_join9 (testY13 130 89) 175645 175680 175718
    (span_checked9 (testY13 130 89) 175645 35 proof13_13item1394)
    (span_join9 (testY13 130 89) 175680 175698 175718
    (span_checked9 (testY13 130 89) 175680 18 proof13_13item1395)
    (span_checked9 (testY13 130 89) 175698 20 proof13_13item1396)))
    (span_join9 (testY13 130 89) 175718 175806 175898
    (span_join9 (testY13 130 89) 175718 175758 175806
    (span_checked9 (testY13 130 89) 175718 40 proof13_13item1397)
    (span_checked9 (testY13 130 89) 175758 48 proof13_13item1398))
    (span_join9 (testY13 130 89) 175806 175830 175898
    (span_checked9 (testY13 130 89) 175806 24 proof13_13item1399)
    (span_checked9 (testY13 130 89) 175830 68 proof13_13item1400))))
    (span_join9 (testY13 130 89) 175898 176136 176452
    (span_join9 (testY13 130 89) 175898 176040 176136
    (span_join9 (testY13 130 89) 175898 176010 176040
    (span_checked9 (testY13 130 89) 175898 112 proof13_13item1401)
    (span_checked9 (testY13 130 89) 176010 30 proof13_13item1402))
    (span_join9 (testY13 130 89) 176040 176100 176136
    (span_checked9 (testY13 130 89) 176040 60 proof13_13item1403)
    (span_checked9 (testY13 130 89) 176100 36 proof13_13item1404)))
    (span_join9 (testY13 130 89) 176136 176240 176452
    (span_join9 (testY13 130 89) 176136 176184 176240
    (span_checked9 (testY13 130 89) 176136 48 proof13_13item1405)
    (span_checked9 (testY13 130 89) 176184 56 proof13_13item1406))
    (span_join9 (testY13 130 89) 176240 176318 176452
    (span_checked9 (testY13 130 89) 176240 78 proof13_13item1407)
    (span_checked9 (testY13 130 89) 176318 134 proof13_13item1408))))))
    (span_join9 (testY13 130 89) 176452 178844 183026
    (span_join9 (testY13 130 89) 176452 177156 178844
    (span_join9 (testY13 130 89) 176452 176724 177156
    (span_join9 (testY13 130 89) 176452 176540 176724
    (span_checked9 (testY13 130 89) 176452 88 proof13_13item1409)
    (span_join9 (testY13 130 89) 176540 176636 176724
    (span_checked9 (testY13 130 89) 176540 96 proof13_13item1410)
    (span_checked9 (testY13 130 89) 176636 88 proof13_13item1411)))
    (span_join9 (testY13 130 89) 176724 176916 177156
    (span_join9 (testY13 130 89) 176724 176814 176916
    (span_checked9 (testY13 130 89) 176724 90 proof13_13item1412)
    (span_checked9 (testY13 130 89) 176814 102 proof13_13item1413))
    (span_join9 (testY13 130 89) 176916 177024 177156
    (span_checked9 (testY13 130 89) 176916 108 proof13_13item1414)
    (span_checked9 (testY13 130 89) 177024 132 proof13_13item1415))))
    (span_join9 (testY13 130 89) 177156 177816 178844
    (span_join9 (testY13 130 89) 177156 177440 177816
    (span_join9 (testY13 130 89) 177156 177266 177440
    (span_checked9 (testY13 130 89) 177156 110 proof13_13item1416)
    (span_checked9 (testY13 130 89) 177266 174 proof13_13item1417))
    (span_join9 (testY13 130 89) 177440 177626 177816
    (span_checked9 (testY13 130 89) 177440 186 proof13_13item1418)
    (span_checked9 (testY13 130 89) 177626 190 proof13_13item1419)))
    (span_join9 (testY13 130 89) 177816 178274 178844
    (span_join9 (testY13 130 89) 177816 178046 178274
    (span_checked9 (testY13 130 89) 177816 230 proof13_13item1420)
    (span_checked9 (testY13 130 89) 178046 228 proof13_13item1421))
    (span_join9 (testY13 130 89) 178274 178584 178844
    (span_checked9 (testY13 130 89) 178274 310 proof13_13item1422)
    (span_checked9 (testY13 130 89) 178584 260 proof13_13item1423)))))
    (span_join9 (testY13 130 89) 178844 180696 183026
    (span_join9 (testY13 130 89) 178844 179576 180696
    (span_join9 (testY13 130 89) 178844 179286 179576
    (span_join9 (testY13 130 89) 178844 179087 179286
    (span_checked9 (testY13 130 89) 178844 243 proof13_13item1424)
    (span_checked9 (testY13 130 89) 179087 199 proof13_13item1425))
    (span_join9 (testY13 130 89) 179286 179400 179576
    (span_checked9 (testY13 130 89) 179286 114 proof13_13item1426)
    (span_checked9 (testY13 130 89) 179400 176 proof13_13item1427)))
    (span_join9 (testY13 130 89) 179576 180168 180696
    (span_join9 (testY13 130 89) 179576 179876 180168
    (span_checked9 (testY13 130 89) 179576 300 proof13_13item1428)
    (span_checked9 (testY13 130 89) 179876 292 proof13_13item1429))
    (span_join9 (testY13 130 89) 180168 180450 180696
    (span_checked9 (testY13 130 89) 180168 282 proof13_13item1430)
    (span_checked9 (testY13 130 89) 180450 246 proof13_13item1431))))
    (span_join9 (testY13 130 89) 180696 181794 183026
    (span_join9 (testY13 130 89) 180696 181284 181794
    (span_join9 (testY13 130 89) 180696 181004 181284
    (span_checked9 (testY13 130 89) 180696 308 proof13_13item1432)
    (span_checked9 (testY13 130 89) 181004 280 proof13_13item1433))
    (span_join9 (testY13 130 89) 181284 181578 181794
    (span_checked9 (testY13 130 89) 181284 294 proof13_13item1434)
    (span_checked9 (testY13 130 89) 181578 216 proof13_13item1435)))
    (span_join9 (testY13 130 89) 181794 182436 183026
    (span_join9 (testY13 130 89) 181794 182120 182436
    (span_checked9 (testY13 130 89) 181794 326 proof13_13item1436)
    (span_checked9 (testY13 130 89) 182120 316 proof13_13item1437))
    (span_join9 (testY13 130 89) 182436 182730 183026
    (span_checked9 (testY13 130 89) 182436 294 proof13_13item1438)
    (span_checked9 (testY13 130 89) 182730 296 proof13_13item1439))))))))
    (span_join9 (testY13 130 89) 183026 202620 228404
    (span_join9 (testY13 130 89) 183026 192336 202620
    (span_join9 (testY13 130 89) 183026 187524 192336
    (span_join9 (testY13 130 89) 183026 185040 187524
    (span_join9 (testY13 130 89) 183026 183810 185040
    (span_join9 (testY13 130 89) 183026 183260 183810
    (span_checked9 (testY13 130 89) 183026 234 proof13_13item1440)
    (span_join9 (testY13 130 89) 183260 183524 183810
    (span_checked9 (testY13 130 89) 183260 264 proof13_13item1441)
    (span_checked9 (testY13 130 89) 183524 286 proof13_13item1442)))
    (span_join9 (testY13 130 89) 183810 184416 185040
    (span_join9 (testY13 130 89) 183810 184044 184416
    (span_checked9 (testY13 130 89) 183810 234 proof13_13item1443)
    (span_checked9 (testY13 130 89) 184044 372 proof13_13item1444))
    (span_join9 (testY13 130 89) 184416 184776 185040
    (span_checked9 (testY13 130 89) 184416 360 proof13_13item1445)
    (span_checked9 (testY13 130 89) 184776 264 proof13_13item1446))))
    (span_join9 (testY13 130 89) 185040 186338 187524
    (span_join9 (testY13 130 89) 185040 185774 186338
    (span_join9 (testY13 130 89) 185040 185400 185774
    (span_checked9 (testY13 130 89) 185040 360 proof13_13item1447)
    (span_checked9 (testY13 130 89) 185400 374 proof13_13item1448))
    (span_join9 (testY13 130 89) 185774 186068 186338
    (span_checked9 (testY13 130 89) 185774 294 proof13_13item1449)
    (span_checked9 (testY13 130 89) 186068 270 proof13_13item1450)))
    (span_join9 (testY13 130 89) 186338 186918 187524
    (span_join9 (testY13 130 89) 186338 186674 186918
    (span_checked9 (testY13 130 89) 186338 336 proof13_13item1451)
    (span_checked9 (testY13 130 89) 186674 244 proof13_13item1452))
    (span_join9 (testY13 130 89) 186918 187268 187524
    (span_checked9 (testY13 130 89) 186918 350 proof13_13item1453)
    (span_checked9 (testY13 130 89) 187268 256 proof13_13item1454)))))
    (span_join9 (testY13 130 89) 187524 189798 192336
    (span_join9 (testY13 130 89) 187524 188466 189798
    (span_join9 (testY13 130 89) 187524 187866 188466
    (span_checked9 (testY13 130 89) 187524 342 proof13_13item1455)
    (span_join9 (testY13 130 89) 187866 188229 188466
    (span_checked9 (testY13 130 89) 187866 363 proof13_13item1456)
    (span_checked9 (testY13 130 89) 188229 237 proof13_13item1457)))
    (span_join9 (testY13 130 89) 188466 189176 189798
    (span_join9 (testY13 130 89) 188466 188840 189176
    (span_checked9 (testY13 130 89) 188466 374 proof13_13item1458)
    (span_checked9 (testY13 130 89) 188840 336 proof13_13item1459))
    (span_join9 (testY13 130 89) 189176 189498 189798
    (span_checked9 (testY13 130 89) 189176 322 proof13_13item1460)
    (span_checked9 (testY13 130 89) 189498 300 proof13_13item1461))))
    (span_join9 (testY13 130 89) 189798 191058 192336
    (span_join9 (testY13 130 89) 189798 190418 191058
    (span_join9 (testY13 130 89) 189798 190110 190418
    (span_checked9 (testY13 130 89) 189798 312 proof13_13item1462)
    (span_checked9 (testY13 130 89) 190110 308 proof13_13item1463))
    (span_join9 (testY13 130 89) 190418 190814 191058
    (span_checked9 (testY13 130 89) 190418 396 proof13_13item1464)
    (span_checked9 (testY13 130 89) 190814 244 proof13_13item1465)))
    (span_join9 (testY13 130 89) 191058 191766 192336
    (span_join9 (testY13 130 89) 191058 191430 191766
    (span_checked9 (testY13 130 89) 191058 372 proof13_13item1466)
    (span_checked9 (testY13 130 89) 191430 336 proof13_13item1467))
    (span_join9 (testY13 130 89) 191766 192014 192336
    (span_checked9 (testY13 130 89) 191766 248 proof13_13item1468)
    (span_checked9 (testY13 130 89) 192014 322 proof13_13item1469))))))
    (span_join9 (testY13 130 89) 192336 197226 202620
    (span_join9 (testY13 130 89) 192336 194586 197226
    (span_join9 (testY13 130 89) 192336 193274 194586
    (span_join9 (testY13 130 89) 192336 192620 193274
    (span_checked9 (testY13 130 89) 192336 284 proof13_13item1470)
    (span_join9 (testY13 130 89) 192620 192948 193274
    (span_checked9 (testY13 130 89) 192620 328 proof13_13item1471)
    (span_checked9 (testY13 130 89) 192948 326 proof13_13item1472)))
    (span_join9 (testY13 130 89) 193274 193986 194586
    (span_join9 (testY13 130 89) 193274 193656 193986
    (span_checked9 (testY13 130 89) 193274 382 proof13_13item1473)
    (span_checked9 (testY13 130 89) 193656 330 proof13_13item1474))
    (span_join9 (testY13 130 89) 193986 194310 194586
    (span_checked9 (testY13 130 89) 193986 324 proof13_13item1475)
    (span_checked9 (testY13 130 89) 194310 276 proof13_13item1476))))
    (span_join9 (testY13 130 89) 194586 195986 197226
    (span_join9 (testY13 130 89) 194586 195290 195986
    (span_join9 (testY13 130 89) 194586 195000 195290
    (span_checked9 (testY13 130 89) 194586 414 proof13_13item1477)
    (span_checked9 (testY13 130 89) 195000 290 proof13_13item1478))
    (span_join9 (testY13 130 89) 195290 195608 195986
    (span_checked9 (testY13 130 89) 195290 318 proof13_13item1479)
    (span_checked9 (testY13 130 89) 195608 378 proof13_13item1480)))
    (span_join9 (testY13 130 89) 195986 196568 197226
    (span_join9 (testY13 130 89) 195986 196282 196568
    (span_checked9 (testY13 130 89) 195986 296 proof13_13item1481)
    (span_checked9 (testY13 130 89) 196282 286 proof13_13item1482))
    (span_join9 (testY13 130 89) 196568 196854 197226
    (span_checked9 (testY13 130 89) 196568 286 proof13_13item1483)
    (span_checked9 (testY13 130 89) 196854 372 proof13_13item1484)))))
    (span_join9 (testY13 130 89) 197226 199878 202620
    (span_join9 (testY13 130 89) 197226 198608 199878
    (span_join9 (testY13 130 89) 197226 197874 198608
    (span_join9 (testY13 130 89) 197226 197556 197874
    (span_checked9 (testY13 130 89) 197226 330 proof13_13item1485)
    (span_checked9 (testY13 130 89) 197556 318 proof13_13item1486))
    (span_join9 (testY13 130 89) 197874 198240 198608
    (span_checked9 (testY13 130 89) 197874 366 proof13_13item1487)
    (span_checked9 (testY13 130 89) 198240 368 proof13_13item1488)))
    (span_join9 (testY13 130 89) 198608 199274 199878
    (span_join9 (testY13 130 89) 198608 198914 199274
    (span_checked9 (testY13 130 89) 198608 306 proof13_13item1489)
    (span_checked9 (testY13 130 89) 198914 360 proof13_13item1490))
    (span_join9 (testY13 130 89) 199274 199544 199878
    (span_checked9 (testY13 130 89) 199274 270 proof13_13item1491)
    (span_checked9 (testY13 130 89) 199544 334 proof13_13item1492))))
    (span_join9 (testY13 130 89) 199878 201306 202620
    (span_join9 (testY13 130 89) 199878 200526 201306
    (span_join9 (testY13 130 89) 199878 200156 200526
    (span_checked9 (testY13 130 89) 199878 278 proof13_13item1493)
    (span_checked9 (testY13 130 89) 200156 370 proof13_13item1494))
    (span_join9 (testY13 130 89) 200526 200954 201306
    (span_checked9 (testY13 130 89) 200526 428 proof13_13item1495)
    (span_checked9 (testY13 130 89) 200954 352 proof13_13item1496)))
    (span_join9 (testY13 130 89) 201306 201966 202620
    (span_join9 (testY13 130 89) 201306 201644 201966
    (span_checked9 (testY13 130 89) 201306 338 proof13_13item1497)
    (span_checked9 (testY13 130 89) 201644 322 proof13_13item1498))
    (span_join9 (testY13 130 89) 201966 202230 202620
    (span_checked9 (testY13 130 89) 201966 264 proof13_13item1499)
    (span_checked9 (testY13 130 89) 202230 390 proof13_13item1500)))))))
    (span_join9 (testY13 130 89) 202620 213906 228404
    (span_join9 (testY13 130 89) 202620 207996 213906
    (span_join9 (testY13 130 89) 202620 204958 207996
    (span_join9 (testY13 130 89) 202620 203688 204958
    (span_join9 (testY13 130 89) 202620 202934 203688
    (span_checked9 (testY13 130 89) 202620 314 proof13_13item1501)
    (span_join9 (testY13 130 89) 202934 203324 203688
    (span_checked9 (testY13 130 89) 202934 390 proof13_13item1502)
    (span_checked9 (testY13 130 89) 203324 364 proof13_13item1503)))
    (span_join9 (testY13 130 89) 203688 204318 204958
    (span_join9 (testY13 130 89) 203688 203996 204318
    (span_checked9 (testY13 130 89) 203688 308 proof13_13item1504)
    (span_checked9 (testY13 130 89) 203996 322 proof13_13item1505))
    (span_join9 (testY13 130 89) 204318 204698 204958
    (span_checked9 (testY13 130 89) 204318 380 proof13_13item1506)
    (span_checked9 (testY13 130 89) 204698 260 proof13_13item1507))))
    (span_join9 (testY13 130 89) 204958 206540 207996
    (span_join9 (testY13 130 89) 204958 205710 206540
    (span_join9 (testY13 130 89) 204958 205280 205710
    (span_checked9 (testY13 130 89) 204958 322 proof13_13item1508)
    (span_checked9 (testY13 130 89) 205280 430 proof13_13item1509))
    (span_join9 (testY13 130 89) 205710 206066 206540
    (span_checked9 (testY13 130 89) 205710 356 proof13_13item1510)
    (span_checked9 (testY13 130 89) 206066 474 proof13_13item1511)))
    (span_join9 (testY13 130 89) 206540 207320 207996
    (span_join9 (testY13 130 89) 206540 206876 207320
    (span_checked9 (testY13 130 89) 206540 336 proof13_13item1512)
    (span_checked9 (testY13 130 89) 206876 444 proof13_13item1513))
    (span_join9 (testY13 130 89) 207320 207618 207996
    (span_checked9 (testY13 130 89) 207320 298 proof13_13item1514)
    (span_checked9 (testY13 130 89) 207618 378 proof13_13item1515)))))
    (span_join9 (testY13 130 89) 207996 210588 213906
    (span_join9 (testY13 130 89) 207996 209168 210588
    (span_join9 (testY13 130 89) 207996 208346 209168
    (span_checked9 (testY13 130 89) 207996 350 proof13_13item1516)
    (span_join9 (testY13 130 89) 208346 208790 209168
    (span_checked9 (testY13 130 89) 208346 444 proof13_13item1517)
    (span_checked9 (testY13 130 89) 208790 378 proof13_13item1518)))
    (span_join9 (testY13 130 89) 209168 209798 210588
    (span_join9 (testY13 130 89) 209168 209490 209798
    (span_checked9 (testY13 130 89) 209168 322 proof13_13item1519)
    (span_checked9 (testY13 130 89) 209490 308 proof13_13item1520))
    (span_join9 (testY13 130 89) 209798 210180 210588
    (span_checked9 (testY13 130 89) 209798 382 proof13_13item1521)
    (span_checked9 (testY13 130 89) 210180 408 proof13_13item1522))))
    (span_join9 (testY13 130 89) 210588 212136 213906
    (span_join9 (testY13 130 89) 210588 211375 212136
    (span_join9 (testY13 130 89) 210588 210956 211375
    (span_checked9 (testY13 130 89) 210588 368 proof13_13item1523)
    (span_checked9 (testY13 130 89) 210956 419 proof13_13item1524))
    (span_join9 (testY13 130 89) 211375 211734 212136
    (span_checked9 (testY13 130 89) 211375 359 proof13_13item1525)
    (span_checked9 (testY13 130 89) 211734 402 proof13_13item1526)))
    (span_join9 (testY13 130 89) 212136 213098 213906
    (span_join9 (testY13 130 89) 212136 212648 213098
    (span_checked9 (testY13 130 89) 212136 512 proof13_13item1527)
    (span_checked9 (testY13 130 89) 212648 450 proof13_13item1528))
    (span_join9 (testY13 130 89) 213098 213500 213906
    (span_checked9 (testY13 130 89) 213098 402 proof13_13item1529)
    (span_checked9 (testY13 130 89) 213500 406 proof13_13item1530))))))
    (span_join9 (testY13 130 89) 213906 220410 228404
    (span_join9 (testY13 130 89) 213906 216840 220410
    (span_join9 (testY13 130 89) 213906 215216 216840
    (span_join9 (testY13 130 89) 213906 214284 215216
    (span_checked9 (testY13 130 89) 213906 378 proof13_13item1531)
    (span_join9 (testY13 130 89) 214284 214748 215216
    (span_checked9 (testY13 130 89) 214284 464 proof13_13item1532)
    (span_checked9 (testY13 130 89) 214748 468 proof13_13item1533)))
    (span_join9 (testY13 130 89) 215216 216000 216840
    (span_join9 (testY13 130 89) 215216 215576 216000
    (span_checked9 (testY13 130 89) 215216 360 proof13_13item1534)
    (span_checked9 (testY13 130 89) 215576 424 proof13_13item1535))
    (span_join9 (testY13 130 89) 216000 216388 216840
    (span_checked9 (testY13 130 89) 216000 388 proof13_13item1536)
    (span_checked9 (testY13 130 89) 216388 452 proof13_13item1537))))
    (span_join9 (testY13 130 89) 216840 218646 220410
    (span_join9 (testY13 130 89) 216840 217784 218646
    (span_join9 (testY13 130 89) 216840 217334 217784
    (span_checked9 (testY13 130 89) 216840 494 proof13_13item1538)
    (span_checked9 (testY13 130 89) 217334 450 proof13_13item1539))
    (span_join9 (testY13 130 89) 217784 218136 218646
    (span_checked9 (testY13 130 89) 217784 352 proof13_13item1540)
    (span_checked9 (testY13 130 89) 218136 510 proof13_13item1541)))
    (span_join9 (testY13 130 89) 218646 219464 220410
    (span_join9 (testY13 130 89) 218646 219055 219464
    (span_checked9 (testY13 130 89) 218646 409 proof13_13item1542)
    (span_checked9 (testY13 130 89) 219055 409 proof13_13item1543))
    (span_join9 (testY13 130 89) 219464 219984 220410
    (span_checked9 (testY13 130 89) 219464 520 proof13_13item1544)
    (span_checked9 (testY13 130 89) 219984 426 proof13_13item1545)))))
    (span_join9 (testY13 130 89) 220410 224298 228404
    (span_join9 (testY13 130 89) 220410 222126 224298
    (span_join9 (testY13 130 89) 220410 221258 222126
    (span_join9 (testY13 130 89) 220410 220920 221258
    (span_checked9 (testY13 130 89) 220410 510 proof13_13item1546)
    (span_checked9 (testY13 130 89) 220920 338 proof13_13item1547))
    (span_join9 (testY13 130 89) 221258 221636 222126
    (span_checked9 (testY13 130 89) 221258 378 proof13_13item1548)
    (span_checked9 (testY13 130 89) 221636 490 proof13_13item1549)))
    (span_join9 (testY13 130 89) 222126 223010 224298
    (span_join9 (testY13 130 89) 222126 222500 223010
    (span_checked9 (testY13 130 89) 222126 374 proof13_13item1550)
    (span_checked9 (testY13 130 89) 222500 510 proof13_13item1551))
    (span_join9 (testY13 130 89) 223010 223616 224298
    (span_checked9 (testY13 130 89) 223010 606 proof13_13item1552)
    (span_checked9 (testY13 130 89) 223616 682 proof13_13item1553))))
    (span_join9 (testY13 130 89) 224298 226188 228404
    (span_join9 (testY13 130 89) 224298 225206 226188
    (span_join9 (testY13 130 89) 224298 224778 225206
    (span_checked9 (testY13 130 89) 224298 480 proof13_13item1554)
    (span_checked9 (testY13 130 89) 224778 428 proof13_13item1555))
    (span_join9 (testY13 130 89) 225206 225654 226188
    (span_checked9 (testY13 130 89) 225206 448 proof13_13item1556)
    (span_checked9 (testY13 130 89) 225654 534 proof13_13item1557)))
    (span_join9 (testY13 130 89) 226188 227304 228404
    (span_join9 (testY13 130 89) 226188 226664 227304
    (span_checked9 (testY13 130 89) 226188 476 proof13_13item1558)
    (span_checked9 (testY13 130 89) 226664 640 proof13_13item1559))
    (span_join9 (testY13 130 89) 227304 227840 228404
    (span_checked9 (testY13 130 89) 227304 536 proof13_13item1560)
    (span_checked9 (testY13 130 89) 227840 564 proof13_13item1561)))))))))
    (span_join9 (testY13 130 89) 228404 379000 1049159
    (span_join9 (testY13 130 89) 228404 275144 379000
    (span_join9 (testY13 130 89) 228404 248706 275144
    (span_join9 (testY13 130 89) 228404 237774 248706
    (span_join9 (testY13 130 89) 228404 232800 237774
    (span_join9 (testY13 130 89) 228404 230360 232800
    (span_join9 (testY13 130 89) 228404 228944 230360
    (span_checked9 (testY13 130 89) 228404 540 proof13_13item1562)
    (span_join9 (testY13 130 89) 228944 229584 230360
    (span_checked9 (testY13 130 89) 228944 640 proof13_13item1563)
    (span_checked9 (testY13 130 89) 229584 776 proof13_13item1564)))
    (span_join9 (testY13 130 89) 230360 231516 232800
    (span_join9 (testY13 130 89) 230360 230904 231516
    (span_checked9 (testY13 130 89) 230360 544 proof13_13item1565)
    (span_checked9 (testY13 130 89) 230904 612 proof13_13item1566))
    (span_join9 (testY13 130 89) 231516 232176 232800
    (span_checked9 (testY13 130 89) 231516 660 proof13_13item1567)
    (span_checked9 (testY13 130 89) 232176 624 proof13_13item1568))))
    (span_join9 (testY13 130 89) 232800 235298 237774
    (span_join9 (testY13 130 89) 232800 234000 235298
    (span_join9 (testY13 130 89) 232800 233366 234000
    (span_checked9 (testY13 130 89) 232800 566 proof13_13item1569)
    (span_checked9 (testY13 130 89) 233366 634 proof13_13item1570))
    (span_join9 (testY13 130 89) 234000 234614 235298
    (span_checked9 (testY13 130 89) 234000 614 proof13_13item1571)
    (span_checked9 (testY13 130 89) 234614 684 proof13_13item1572)))
    (span_join9 (testY13 130 89) 235298 236504 237774
    (span_join9 (testY13 130 89) 235298 235874 236504
    (span_checked9 (testY13 130 89) 235298 576 proof13_13item1573)
    (span_checked9 (testY13 130 89) 235874 630 proof13_13item1574))
    (span_join9 (testY13 130 89) 236504 237036 237774
    (span_checked9 (testY13 130 89) 236504 532 proof13_13item1575)
    (span_checked9 (testY13 130 89) 237036 738 proof13_13item1576)))))
    (span_join9 (testY13 130 89) 237774 242748 248706
    (span_join9 (testY13 130 89) 237774 239814 242748
    (span_join9 (testY13 130 89) 237774 238376 239814
    (span_checked9 (testY13 130 89) 237774 602 proof13_13item1577)
    (span_join9 (testY13 130 89) 238376 239034 239814
    (span_checked9 (testY13 130 89) 238376 658 proof13_13item1578)
    (span_checked9 (testY13 130 89) 239034 780 proof13_13item1579)))
    (span_join9 (testY13 130 89) 239814 241308 242748
    (span_join9 (testY13 130 89) 239814 240566 241308
    (span_checked9 (testY13 130 89) 239814 752 proof13_13item1580)
    (span_checked9 (testY13 130 89) 240566 742 proof13_13item1581))
    (span_join9 (testY13 130 89) 241308 242004 242748
    (span_checked9 (testY13 130 89) 241308 696 proof13_13item1582)
    (span_checked9 (testY13 130 89) 242004 744 proof13_13item1583))))
    (span_join9 (testY13 130 89) 242748 245602 248706
    (span_join9 (testY13 130 89) 242748 244080 245602
    (span_join9 (testY13 130 89) 242748 243360 244080
    (span_checked9 (testY13 130 89) 242748 612 proof13_13item1584)
    (span_checked9 (testY13 130 89) 243360 720 proof13_13item1585))
    (span_join9 (testY13 130 89) 244080 244844 245602
    (span_checked9 (testY13 130 89) 244080 764 proof13_13item1586)
    (span_checked9 (testY13 130 89) 244844 758 proof13_13item1587)))
    (span_join9 (testY13 130 89) 245602 247248 248706
    (span_join9 (testY13 130 89) 245602 246450 247248
    (span_checked9 (testY13 130 89) 245602 848 proof13_13item1588)
    (span_checked9 (testY13 130 89) 246450 798 proof13_13item1589))
    (span_join9 (testY13 130 89) 247248 247850 248706
    (span_checked9 (testY13 130 89) 247248 602 proof13_13item1590)
    (span_checked9 (testY13 130 89) 247850 856 proof13_13item1591))))))
    (span_join9 (testY13 130 89) 248706 260580 275144
    (span_join9 (testY13 130 89) 248706 254394 260580
    (span_join9 (testY13 130 89) 248706 251046 254394
    (span_join9 (testY13 130 89) 248706 249494 251046
    (span_checked9 (testY13 130 89) 248706 788 proof13_13item1592)
    (span_join9 (testY13 130 89) 249494 250194 251046
    (span_checked9 (testY13 130 89) 249494 700 proof13_13item1593)
    (span_checked9 (testY13 130 89) 250194 852 proof13_13item1594)))
    (span_join9 (testY13 130 89) 251046 252660 254394
    (span_join9 (testY13 130 89) 251046 251804 252660
    (span_checked9 (testY13 130 89) 251046 758 proof13_13item1595)
    (span_checked9 (testY13 130 89) 251804 856 proof13_13item1596))
    (span_join9 (testY13 130 89) 252660 253568 254394
    (span_checked9 (testY13 130 89) 252660 908 proof13_13item1597)
    (span_checked9 (testY13 130 89) 253568 826 proof13_13item1598))))
    (span_join9 (testY13 130 89) 254394 257426 260580
    (span_join9 (testY13 130 89) 254394 255900 257426
    (span_join9 (testY13 130 89) 254394 255036 255900
    (span_checked9 (testY13 130 89) 254394 642 proof13_13item1599)
    (span_checked9 (testY13 130 89) 255036 864 proof13_13item1600))
    (span_join9 (testY13 130 89) 255900 256670 257426
    (span_checked9 (testY13 130 89) 255900 770 proof13_13item1601)
    (span_checked9 (testY13 130 89) 256670 756 proof13_13item1602)))
    (span_join9 (testY13 130 89) 257426 258858 260580
    (span_join9 (testY13 130 89) 257426 258223 258858
    (span_checked9 (testY13 130 89) 257426 797 proof13_13item1603)
    (span_checked9 (testY13 130 89) 258223 635 proof13_13item1604))
    (span_join9 (testY13 130 89) 258858 259716 260580
    (span_checked9 (testY13 130 89) 258858 858 proof13_13item1605)
    (span_checked9 (testY13 130 89) 259716 864 proof13_13item1606)))))
    (span_join9 (testY13 130 89) 260580 267740 275144
    (span_join9 (testY13 130 89) 260580 263970 267740
    (span_join9 (testY13 130 89) 260580 262310 263970
    (span_join9 (testY13 130 89) 260580 261380 262310
    (span_checked9 (testY13 130 89) 260580 800 proof13_13item1607)
    (span_checked9 (testY13 130 89) 261380 930 proof13_13item1608))
    (span_join9 (testY13 130 89) 262310 263124 263970
    (span_checked9 (testY13 130 89) 262310 814 proof13_13item1609)
    (span_checked9 (testY13 130 89) 263124 846 proof13_13item1610)))
    (span_join9 (testY13 130 89) 263970 265818 267740
    (span_join9 (testY13 130 89) 263970 264846 265818
    (span_checked9 (testY13 130 89) 263970 876 proof13_13item1611)
    (span_checked9 (testY13 130 89) 264846 972 proof13_13item1612))
    (span_join9 (testY13 130 89) 265818 266816 267740
    (span_checked9 (testY13 130 89) 265818 998 proof13_13item1613)
    (span_checked9 (testY13 130 89) 266816 924 proof13_13item1614))))
    (span_join9 (testY13 130 89) 267740 271070 275144
    (span_join9 (testY13 130 89) 267740 269726 271070
    (span_join9 (testY13 130 89) 267740 268634 269726
    (span_checked9 (testY13 130 89) 267740 894 proof13_13item1615)
    (span_checked9 (testY13 130 89) 268634 1092 proof13_13item1616))
    (span_join9 (testY13 130 89) 269726 270438 271070
    (span_checked9 (testY13 130 89) 269726 712 proof13_13item1617)
    (span_checked9 (testY13 130 89) 270438 632 proof13_13item1618)))
    (span_join9 (testY13 130 89) 271070 273026 275144
    (span_join9 (testY13 130 89) 271070 271898 273026
    (span_checked9 (testY13 130 89) 271070 828 proof13_13item1619)
    (span_checked9 (testY13 130 89) 271898 1128 proof13_13item1620))
    (span_join9 (testY13 130 89) 273026 274094 275144
    (span_checked9 (testY13 130 89) 273026 1068 proof13_13item1621)
    (span_checked9 (testY13 130 89) 274094 1050 proof13_13item1622)))))))
    (span_join9 (testY13 130 89) 275144 310644 379000
    (span_join9 (testY13 130 89) 275144 292040 310644
    (span_join9 (testY13 130 89) 275144 282494 292040
    (span_join9 (testY13 130 89) 275144 278365 282494
    (span_join9 (testY13 130 89) 275144 276290 278365
    (span_checked9 (testY13 130 89) 275144 1146 proof13_13item1623)
    (span_join9 (testY13 130 89) 276290 277418 278365
    (span_checked9 (testY13 130 89) 276290 1128 proof13_13item1624)
    (span_checked9 (testY13 130 89) 277418 947 proof13_13item1625)))
    (span_join9 (testY13 130 89) 278365 280350 282494
    (span_join9 (testY13 130 89) 278365 279330 280350
    (span_checked9 (testY13 130 89) 278365 965 proof13_13item1626)
    (span_checked9 (testY13 130 89) 279330 1020 proof13_13item1627))
    (span_join9 (testY13 130 89) 280350 281510 282494
    (span_checked9 (testY13 130 89) 280350 1160 proof13_13item1628)
    (span_checked9 (testY13 130 89) 281510 984 proof13_13item1629))))
    (span_join9 (testY13 130 89) 282494 287474 292040
    (span_join9 (testY13 130 89) 282494 284904 287474
    (span_join9 (testY13 130 89) 282494 283526 284904
    (span_checked9 (testY13 130 89) 282494 1032 proof13_13item1630)
    (span_checked9 (testY13 130 89) 283526 1378 proof13_13item1631))
    (span_join9 (testY13 130 89) 284904 286164 287474
    (span_checked9 (testY13 130 89) 284904 1260 proof13_13item1632)
    (span_checked9 (testY13 130 89) 286164 1310 proof13_13item1633)))
    (span_join9 (testY13 130 89) 287474 289818 292040
    (span_join9 (testY13 130 89) 287474 288584 289818
    (span_checked9 (testY13 130 89) 287474 1110 proof13_13item1634)
    (span_checked9 (testY13 130 89) 288584 1234 proof13_13item1635))
    (span_join9 (testY13 130 89) 289818 290948 292040
    (span_checked9 (testY13 130 89) 289818 1130 proof13_13item1636)
    (span_checked9 (testY13 130 89) 290948 1092 proof13_13item1637)))))
    (span_join9 (testY13 130 89) 292040 301158 310644
    (span_join9 (testY13 130 89) 292040 295824 301158
    (span_join9 (testY13 130 89) 292040 293216 295824
    (span_checked9 (testY13 130 89) 292040 1176 proof13_13item1638)
    (span_join9 (testY13 130 89) 293216 294253 295824
    (span_checked9 (testY13 130 89) 293216 1037 proof13_13item1639)
    (span_checked9 (testY13 130 89) 294253 1571 proof13_13item1640)))
    (span_join9 (testY13 130 89) 295824 298368 301158
    (span_join9 (testY13 130 89) 295824 297263 298368
    (span_checked9 (testY13 130 89) 295824 1439 proof13_13item1641)
    (span_checked9 (testY13 130 89) 297263 1105 proof13_13item1642))
    (span_join9 (testY13 130 89) 298368 299722 301158
    (span_checked9 (testY13 130 89) 298368 1354 proof13_13item1643)
    (span_checked9 (testY13 130 89) 299722 1436 proof13_13item1644))))
    (span_join9 (testY13 130 89) 301158 306090 310644
    (span_join9 (testY13 130 89) 301158 303606 306090
    (span_join9 (testY13 130 89) 301158 302430 303606
    (span_checked9 (testY13 130 89) 301158 1272 proof13_13item1645)
    (span_checked9 (testY13 130 89) 302430 1176 proof13_13item1646))
    (span_join9 (testY13 130 89) 303606 304904 306090
    (span_checked9 (testY13 130 89) 303606 1298 proof13_13item1647)
    (span_checked9 (testY13 130 89) 304904 1186 proof13_13item1648)))
    (span_join9 (testY13 130 89) 306090 308394 310644
    (span_join9 (testY13 130 89) 306090 307370 308394
    (span_checked9 (testY13 130 89) 306090 1280 proof13_13item1649)
    (span_checked9 (testY13 130 89) 307370 1024 proof13_13item1650))
    (span_join9 (testY13 130 89) 308394 309748 310644
    (span_checked9 (testY13 130 89) 308394 1354 proof13_13item1651)
    (span_checked9 (testY13 130 89) 309748 896 proof13_13item1652))))))
    (span_join9 (testY13 130 89) 310644 331934 379000
    (span_join9 (testY13 130 89) 310644 320184 331934
    (span_join9 (testY13 130 89) 310644 314470 320184
    (span_join9 (testY13 130 89) 310644 311834 314470
    (span_checked9 (testY13 130 89) 310644 1190 proof13_13item1653)
    (span_join9 (testY13 130 89) 311834 313094 314470
    (span_checked9 (testY13 130 89) 311834 1260 proof13_13item1654)
    (span_checked9 (testY13 130 89) 313094 1376 proof13_13item1655)))
    (span_join9 (testY13 130 89) 314470 317322 320184
    (span_join9 (testY13 130 89) 314470 315756 317322
    (span_checked9 (testY13 130 89) 314470 1286 proof13_13item1656)
    (span_checked9 (testY13 130 89) 315756 1566 proof13_13item1657))
    (span_join9 (testY13 130 89) 317322 318638 320184
    (span_checked9 (testY13 130 89) 317322 1316 proof13_13item1658)
    (span_checked9 (testY13 130 89) 318638 1546 proof13_13item1659))))
    (span_join9 (testY13 130 89) 320184 325710 331934
    (span_join9 (testY13 130 89) 320184 323036 325710
    (span_join9 (testY13 130 89) 320184 321746 323036
    (span_checked9 (testY13 130 89) 320184 1562 proof13_13item1660)
    (span_checked9 (testY13 130 89) 321746 1290 proof13_13item1661))
    (span_join9 (testY13 130 89) 323036 324500 325710
    (span_checked9 (testY13 130 89) 323036 1464 proof13_13item1662)
    (span_checked9 (testY13 130 89) 324500 1210 proof13_13item1663)))
    (span_join9 (testY13 130 89) 325710 329150 331934
    (span_join9 (testY13 130 89) 325710 327465 329150
    (span_checked9 (testY13 130 89) 325710 1755 proof13_13item1664)
    (span_checked9 (testY13 130 89) 327465 1685 proof13_13item1665))
    (span_join9 (testY13 130 89) 329150 330450 331934
    (span_checked9 (testY13 130 89) 329150 1300 proof13_13item1666)
    (span_checked9 (testY13 130 89) 330450 1484 proof13_13item1667)))))
    (span_join9 (testY13 130 89) 331934 345044 379000
    (span_join9 (testY13 130 89) 331934 338490 345044
    (span_join9 (testY13 130 89) 331934 335268 338490
    (span_join9 (testY13 130 89) 331934 333494 335268
    (span_checked9 (testY13 130 89) 331934 1560 proof13_13item1668)
    (span_checked9 (testY13 130 89) 333494 1774 proof13_13item1669))
    (span_join9 (testY13 130 89) 335268 336774 338490
    (span_checked9 (testY13 130 89) 335268 1506 proof13_13item1670)
    (span_checked9 (testY13 130 89) 336774 1716 proof13_13item1671)))
    (span_join9 (testY13 130 89) 338490 341762 345044
    (span_join9 (testY13 130 89) 338490 340014 341762
    (span_checked9 (testY13 130 89) 338490 1524 proof13_13item1672)
    (span_checked9 (testY13 130 89) 340014 1748 proof13_13item1673))
    (span_join9 (testY13 130 89) 341762 343448 345044
    (span_checked9 (testY13 130 89) 341762 1686 proof13_13item1674)
    (span_checked9 (testY13 130 89) 343448 1596 proof13_13item1675))))
    (span_join9 (testY13 130 89) 345044 357000 379000
    (span_join9 (testY13 130 89) 345044 348566 357000
    (span_join9 (testY13 130 89) 345044 346784 348566
    (span_checked9 (testY13 130 89) 345044 1740 proof13_13item1676)
    (span_checked9 (testY13 130 89) 346784 1782 proof13_13item1677))
    (span_join9 (testY13 130 89) 348566 351500 357000
    (span_checked9 (testY13 130 89) 348566 2934 proof13_13item1678)
    (span_checked9 (testY13 130 89) 351500 5500 proof13_13item1679)))
    (span_join9 (testY13 130 89) 357000 368000 379000
    (span_join9 (testY13 130 89) 357000 362500 368000
    (span_checked9 (testY13 130 89) 357000 5500 proof13_13item1680)
    (span_checked9 (testY13 130 89) 362500 5500 proof13_13item1681))
    (span_join9 (testY13 130 89) 368000 373500 379000
    (span_checked9 (testY13 130 89) 368000 5500 proof13_13item1682)
    (span_checked9 (testY13 130 89) 373500 5500 proof13_13item1683))))))))
    (span_join9 (testY13 130 89) 379000 714500 1049159
    (span_join9 (testY13 130 89) 379000 544000 714500
    (span_join9 (testY13 130 89) 379000 461500 544000
    (span_join9 (testY13 130 89) 379000 417500 461500
    (span_join9 (testY13 130 89) 379000 395500 417500
    (span_join9 (testY13 130 89) 379000 384500 395500
    (span_checked9 (testY13 130 89) 379000 5500 proof13_13item1684)
    (span_join9 (testY13 130 89) 384500 390000 395500
    (span_checked9 (testY13 130 89) 384500 5500 proof13_13item1685)
    (span_checked9 (testY13 130 89) 390000 5500 proof13_13item1686)))
    (span_join9 (testY13 130 89) 395500 406500 417500
    (span_join9 (testY13 130 89) 395500 401000 406500
    (span_checked9 (testY13 130 89) 395500 5500 proof13_13item1687)
    (span_checked9 (testY13 130 89) 401000 5500 proof13_13item1688))
    (span_join9 (testY13 130 89) 406500 412000 417500
    (span_checked9 (testY13 130 89) 406500 5500 proof13_13item1689)
    (span_checked9 (testY13 130 89) 412000 5500 proof13_13item1690))))
    (span_join9 (testY13 130 89) 417500 439500 461500
    (span_join9 (testY13 130 89) 417500 428500 439500
    (span_join9 (testY13 130 89) 417500 423000 428500
    (span_checked9 (testY13 130 89) 417500 5500 proof13_13item1691)
    (span_checked9 (testY13 130 89) 423000 5500 proof13_13item1692))
    (span_join9 (testY13 130 89) 428500 434000 439500
    (span_checked9 (testY13 130 89) 428500 5500 proof13_13item1693)
    (span_checked9 (testY13 130 89) 434000 5500 proof13_13item1694)))
    (span_join9 (testY13 130 89) 439500 450500 461500
    (span_join9 (testY13 130 89) 439500 445000 450500
    (span_checked9 (testY13 130 89) 439500 5500 proof13_13item1695)
    (span_checked9 (testY13 130 89) 445000 5500 proof13_13item1696))
    (span_join9 (testY13 130 89) 450500 456000 461500
    (span_checked9 (testY13 130 89) 450500 5500 proof13_13item1697)
    (span_checked9 (testY13 130 89) 456000 5500 proof13_13item1698)))))
    (span_join9 (testY13 130 89) 461500 500000 544000
    (span_join9 (testY13 130 89) 461500 478000 500000
    (span_join9 (testY13 130 89) 461500 467000 478000
    (span_checked9 (testY13 130 89) 461500 5500 proof13_13item1699)
    (span_join9 (testY13 130 89) 467000 472500 478000
    (span_checked9 (testY13 130 89) 467000 5500 proof13_13item1700)
    (span_checked9 (testY13 130 89) 472500 5500 proof13_13item1701)))
    (span_join9 (testY13 130 89) 478000 489000 500000
    (span_join9 (testY13 130 89) 478000 483500 489000
    (span_checked9 (testY13 130 89) 478000 5500 proof13_13item1702)
    (span_checked9 (testY13 130 89) 483500 5500 proof13_13item1703))
    (span_join9 (testY13 130 89) 489000 494500 500000
    (span_checked9 (testY13 130 89) 489000 5500 proof13_13item1704)
    (span_checked9 (testY13 130 89) 494500 5500 proof13_13item1705))))
    (span_join9 (testY13 130 89) 500000 522000 544000
    (span_join9 (testY13 130 89) 500000 511000 522000
    (span_join9 (testY13 130 89) 500000 505500 511000
    (span_checked9 (testY13 130 89) 500000 5500 proof13_13item1706)
    (span_checked9 (testY13 130 89) 505500 5500 proof13_13item1707))
    (span_join9 (testY13 130 89) 511000 516500 522000
    (span_checked9 (testY13 130 89) 511000 5500 proof13_13item1708)
    (span_checked9 (testY13 130 89) 516500 5500 proof13_13item1709)))
    (span_join9 (testY13 130 89) 522000 533000 544000
    (span_join9 (testY13 130 89) 522000 527500 533000
    (span_checked9 (testY13 130 89) 522000 5500 proof13_13item1710)
    (span_checked9 (testY13 130 89) 527500 5500 proof13_13item1711))
    (span_join9 (testY13 130 89) 533000 538500 544000
    (span_checked9 (testY13 130 89) 533000 5500 proof13_13item1712)
    (span_checked9 (testY13 130 89) 538500 5500 proof13_13item1713))))))
    (span_join9 (testY13 130 89) 544000 626500 714500
    (span_join9 (testY13 130 89) 544000 582500 626500
    (span_join9 (testY13 130 89) 544000 560500 582500
    (span_join9 (testY13 130 89) 544000 549500 560500
    (span_checked9 (testY13 130 89) 544000 5500 proof13_13item1714)
    (span_join9 (testY13 130 89) 549500 555000 560500
    (span_checked9 (testY13 130 89) 549500 5500 proof13_13item1715)
    (span_checked9 (testY13 130 89) 555000 5500 proof13_13item1716)))
    (span_join9 (testY13 130 89) 560500 571500 582500
    (span_join9 (testY13 130 89) 560500 566000 571500
    (span_checked9 (testY13 130 89) 560500 5500 proof13_13item1717)
    (span_checked9 (testY13 130 89) 566000 5500 proof13_13item1718))
    (span_join9 (testY13 130 89) 571500 577000 582500
    (span_checked9 (testY13 130 89) 571500 5500 proof13_13item1719)
    (span_checked9 (testY13 130 89) 577000 5500 proof13_13item1720))))
    (span_join9 (testY13 130 89) 582500 604500 626500
    (span_join9 (testY13 130 89) 582500 593500 604500
    (span_join9 (testY13 130 89) 582500 588000 593500
    (span_checked9 (testY13 130 89) 582500 5500 proof13_13item1721)
    (span_checked9 (testY13 130 89) 588000 5500 proof13_13item1722))
    (span_join9 (testY13 130 89) 593500 599000 604500
    (span_checked9 (testY13 130 89) 593500 5500 proof13_13item1723)
    (span_checked9 (testY13 130 89) 599000 5500 proof13_13item1724)))
    (span_join9 (testY13 130 89) 604500 615500 626500
    (span_join9 (testY13 130 89) 604500 610000 615500
    (span_checked9 (testY13 130 89) 604500 5500 proof13_13item1725)
    (span_checked9 (testY13 130 89) 610000 5500 proof13_13item1726))
    (span_join9 (testY13 130 89) 615500 621000 626500
    (span_checked9 (testY13 130 89) 615500 5500 proof13_13item1727)
    (span_checked9 (testY13 130 89) 621000 5500 proof13_13item1728)))))
    (span_join9 (testY13 130 89) 626500 670500 714500
    (span_join9 (testY13 130 89) 626500 648500 670500
    (span_join9 (testY13 130 89) 626500 637500 648500
    (span_join9 (testY13 130 89) 626500 632000 637500
    (span_checked9 (testY13 130 89) 626500 5500 proof13_13item1729)
    (span_checked9 (testY13 130 89) 632000 5500 proof13_13item1730))
    (span_join9 (testY13 130 89) 637500 643000 648500
    (span_checked9 (testY13 130 89) 637500 5500 proof13_13item1731)
    (span_checked9 (testY13 130 89) 643000 5500 proof13_13item1732)))
    (span_join9 (testY13 130 89) 648500 659500 670500
    (span_join9 (testY13 130 89) 648500 654000 659500
    (span_checked9 (testY13 130 89) 648500 5500 proof13_13item1733)
    (span_checked9 (testY13 130 89) 654000 5500 proof13_13item1734))
    (span_join9 (testY13 130 89) 659500 665000 670500
    (span_checked9 (testY13 130 89) 659500 5500 proof13_13item1735)
    (span_checked9 (testY13 130 89) 665000 5500 proof13_13item1736))))
    (span_join9 (testY13 130 89) 670500 692500 714500
    (span_join9 (testY13 130 89) 670500 681500 692500
    (span_join9 (testY13 130 89) 670500 676000 681500
    (span_checked9 (testY13 130 89) 670500 5500 proof13_13item1737)
    (span_checked9 (testY13 130 89) 676000 5500 proof13_13item1738))
    (span_join9 (testY13 130 89) 681500 687000 692500
    (span_checked9 (testY13 130 89) 681500 5500 proof13_13item1739)
    (span_checked9 (testY13 130 89) 687000 5500 proof13_13item1740)))
    (span_join9 (testY13 130 89) 692500 703500 714500
    (span_join9 (testY13 130 89) 692500 698000 703500
    (span_checked9 (testY13 130 89) 692500 5500 proof13_13item1741)
    (span_checked9 (testY13 130 89) 698000 5500 proof13_13item1742))
    (span_join9 (testY13 130 89) 703500 709000 714500
    (span_checked9 (testY13 130 89) 703500 5500 proof13_13item1743)
    (span_checked9 (testY13 130 89) 709000 5500 proof13_13item1744)))))))
    (span_join9 (testY13 130 89) 714500 879500 1049159
    (span_join9 (testY13 130 89) 714500 797000 879500
    (span_join9 (testY13 130 89) 714500 753000 797000
    (span_join9 (testY13 130 89) 714500 731000 753000
    (span_join9 (testY13 130 89) 714500 720000 731000
    (span_checked9 (testY13 130 89) 714500 5500 proof13_13item1745)
    (span_join9 (testY13 130 89) 720000 725500 731000
    (span_checked9 (testY13 130 89) 720000 5500 proof13_13item1746)
    (span_checked9 (testY13 130 89) 725500 5500 proof13_13item1747)))
    (span_join9 (testY13 130 89) 731000 742000 753000
    (span_join9 (testY13 130 89) 731000 736500 742000
    (span_checked9 (testY13 130 89) 731000 5500 proof13_13item1748)
    (span_checked9 (testY13 130 89) 736500 5500 proof13_13item1749))
    (span_join9 (testY13 130 89) 742000 747500 753000
    (span_checked9 (testY13 130 89) 742000 5500 proof13_13item1750)
    (span_checked9 (testY13 130 89) 747500 5500 proof13_13item1751))))
    (span_join9 (testY13 130 89) 753000 775000 797000
    (span_join9 (testY13 130 89) 753000 764000 775000
    (span_join9 (testY13 130 89) 753000 758500 764000
    (span_checked9 (testY13 130 89) 753000 5500 proof13_13item1752)
    (span_checked9 (testY13 130 89) 758500 5500 proof13_13item1753))
    (span_join9 (testY13 130 89) 764000 769500 775000
    (span_checked9 (testY13 130 89) 764000 5500 proof13_13item1754)
    (span_checked9 (testY13 130 89) 769500 5500 proof13_13item1755)))
    (span_join9 (testY13 130 89) 775000 786000 797000
    (span_join9 (testY13 130 89) 775000 780500 786000
    (span_checked9 (testY13 130 89) 775000 5500 proof13_13item1756)
    (span_checked9 (testY13 130 89) 780500 5500 proof13_13item1757))
    (span_join9 (testY13 130 89) 786000 791500 797000
    (span_checked9 (testY13 130 89) 786000 5500 proof13_13item1758)
    (span_checked9 (testY13 130 89) 791500 5500 proof13_13item1759)))))
    (span_join9 (testY13 130 89) 797000 835500 879500
    (span_join9 (testY13 130 89) 797000 813500 835500
    (span_join9 (testY13 130 89) 797000 802500 813500
    (span_checked9 (testY13 130 89) 797000 5500 proof13_13item1760)
    (span_join9 (testY13 130 89) 802500 808000 813500
    (span_checked9 (testY13 130 89) 802500 5500 proof13_13item1761)
    (span_checked9 (testY13 130 89) 808000 5500 proof13_13item1762)))
    (span_join9 (testY13 130 89) 813500 824500 835500
    (span_join9 (testY13 130 89) 813500 819000 824500
    (span_checked9 (testY13 130 89) 813500 5500 proof13_13item1763)
    (span_checked9 (testY13 130 89) 819000 5500 proof13_13item1764))
    (span_join9 (testY13 130 89) 824500 830000 835500
    (span_checked9 (testY13 130 89) 824500 5500 proof13_13item1765)
    (span_checked9 (testY13 130 89) 830000 5500 proof13_13item1766))))
    (span_join9 (testY13 130 89) 835500 857500 879500
    (span_join9 (testY13 130 89) 835500 846500 857500
    (span_join9 (testY13 130 89) 835500 841000 846500
    (span_checked9 (testY13 130 89) 835500 5500 proof13_13item1767)
    (span_checked9 (testY13 130 89) 841000 5500 proof13_13item1768))
    (span_join9 (testY13 130 89) 846500 852000 857500
    (span_checked9 (testY13 130 89) 846500 5500 proof13_13item1769)
    (span_checked9 (testY13 130 89) 852000 5500 proof13_13item1770)))
    (span_join9 (testY13 130 89) 857500 868500 879500
    (span_join9 (testY13 130 89) 857500 863000 868500
    (span_checked9 (testY13 130 89) 857500 5500 proof13_13item1771)
    (span_checked9 (testY13 130 89) 863000 5500 proof13_13item1772))
    (span_join9 (testY13 130 89) 868500 874000 879500
    (span_checked9 (testY13 130 89) 868500 5500 proof13_13item1773)
    (span_checked9 (testY13 130 89) 874000 5500 proof13_13item1774))))))
    (span_join9 (testY13 130 89) 879500 962000 1049159
    (span_join9 (testY13 130 89) 879500 918000 962000
    (span_join9 (testY13 130 89) 879500 896000 918000
    (span_join9 (testY13 130 89) 879500 885000 896000
    (span_checked9 (testY13 130 89) 879500 5500 proof13_13item1775)
    (span_join9 (testY13 130 89) 885000 890500 896000
    (span_checked9 (testY13 130 89) 885000 5500 proof13_13item1776)
    (span_checked9 (testY13 130 89) 890500 5500 proof13_13item1777)))
    (span_join9 (testY13 130 89) 896000 907000 918000
    (span_join9 (testY13 130 89) 896000 901500 907000
    (span_checked9 (testY13 130 89) 896000 5500 proof13_13item1778)
    (span_checked9 (testY13 130 89) 901500 5500 proof13_13item1779))
    (span_join9 (testY13 130 89) 907000 912500 918000
    (span_checked9 (testY13 130 89) 907000 5500 proof13_13item1780)
    (span_checked9 (testY13 130 89) 912500 5500 proof13_13item1781))))
    (span_join9 (testY13 130 89) 918000 940000 962000
    (span_join9 (testY13 130 89) 918000 929000 940000
    (span_join9 (testY13 130 89) 918000 923500 929000
    (span_checked9 (testY13 130 89) 918000 5500 proof13_13item1782)
    (span_checked9 (testY13 130 89) 923500 5500 proof13_13item1783))
    (span_join9 (testY13 130 89) 929000 934500 940000
    (span_checked9 (testY13 130 89) 929000 5500 proof13_13item1784)
    (span_checked9 (testY13 130 89) 934500 5500 proof13_13item1785)))
    (span_join9 (testY13 130 89) 940000 951000 962000
    (span_join9 (testY13 130 89) 940000 945500 951000
    (span_checked9 (testY13 130 89) 940000 5500 proof13_13item1786)
    (span_checked9 (testY13 130 89) 945500 5500 proof13_13item1787))
    (span_join9 (testY13 130 89) 951000 956500 962000
    (span_checked9 (testY13 130 89) 951000 5500 proof13_13item1788)
    (span_checked9 (testY13 130 89) 956500 5500 proof13_13item1789)))))
    (span_join9 (testY13 130 89) 962000 1006000 1049159
    (span_join9 (testY13 130 89) 962000 984000 1006000
    (span_join9 (testY13 130 89) 962000 973000 984000
    (span_join9 (testY13 130 89) 962000 967500 973000
    (span_checked9 (testY13 130 89) 962000 5500 proof13_13item1790)
    (span_checked9 (testY13 130 89) 967500 5500 proof13_13item1791))
    (span_join9 (testY13 130 89) 973000 978500 984000
    (span_checked9 (testY13 130 89) 973000 5500 proof13_13item1792)
    (span_checked9 (testY13 130 89) 978500 5500 proof13_13item1793)))
    (span_join9 (testY13 130 89) 984000 995000 1006000
    (span_join9 (testY13 130 89) 984000 989500 995000
    (span_checked9 (testY13 130 89) 984000 5500 proof13_13item1794)
    (span_checked9 (testY13 130 89) 989500 5500 proof13_13item1795))
    (span_join9 (testY13 130 89) 995000 1000500 1006000
    (span_checked9 (testY13 130 89) 995000 5500 proof13_13item1796)
    (span_checked9 (testY13 130 89) 1000500 5500 proof13_13item1797))))
    (span_join9 (testY13 130 89) 1006000 1028000 1049159
    (span_join9 (testY13 130 89) 1006000 1017000 1028000
    (span_join9 (testY13 130 89) 1006000 1011500 1017000
    (span_checked9 (testY13 130 89) 1006000 5500 proof13_13item1798)
    (span_checked9 (testY13 130 89) 1011500 5500 proof13_13item1799))
    (span_join9 (testY13 130 89) 1017000 1022500 1028000
    (span_checked9 (testY13 130 89) 1017000 5500 proof13_13item1800)
    (span_checked9 (testY13 130 89) 1022500 5500 proof13_13item1801)))
    (span_join9 (testY13 130 89) 1028000 1039000 1049159
    (span_join9 (testY13 130 89) 1028000 1033500 1039000
    (span_checked9 (testY13 130 89) 1028000 5500 proof13_13item1802)
    (span_checked9 (testY13 130 89) 1033500 5500 proof13_13item1803))
    (span_join9 (testY13 130 89) 1039000 1044500 1049159
    (span_checked9 (testY13 130 89) 1039000 5500 proof13_13item1804)
    (span_checked9 (testY13 130 89) 1044500 4659 proof13_13item1805))))))))))))
    (span_join9 (testX13 130) 44 64 267
    (span_checked9 (testX13 130) 44 20 proof13_13item1806)
    (span_join9 (testX13 130) 64 155 267
    (span_checked9 (testX13 130) 64 91 proof13_13item1807)
    (span_checked9 (testX13 130) 155 112 proof13_13item1808))))

theorem low13Level200 : Span9 layer13 200 201 :=
  spanLayer13 200 411 (by decide +kernel)
  (span_join9 (testX13 200) 0 89 411
    (span_join9 (testX13 200) 0 68 89
    (span_join9 (testX13 200) 0 67 68
    (span_checked9 (testX13 200) 0 67 proof13_13item1809)
    (spanXofY13 200 67 137 438817 2193719 (by decide +kernel)
  (span_join9 (testY13 200 137) 438817 1532899 2632536
    (span_join9 (testY13 200 137) 438817 982899 1532899
    (span_join9 (testY13 200 137) 438817 707899 982899
    (span_join9 (testY13 200 137) 438817 570399 707899
    (span_join9 (testY13 200 137) 438817 504399 570399
    (span_join9 (testY13 200 137) 438817 471399 504399
    (span_join9 (testY13 200 137) 438817 454899 471399
    (span_join9 (testY13 200 137) 438817 443899 454899
    (span_checked9 (testY13 200 137) 438817 5082 proof13_13item1810)
    (span_join9 (testY13 200 137) 443899 449399 454899
    (span_checked9 (testY13 200 137) 443899 5500 proof13_13item1811)
    (span_checked9 (testY13 200 137) 449399 5500 proof13_13item1812)))
    (span_join9 (testY13 200 137) 454899 460399 471399
    (span_checked9 (testY13 200 137) 454899 5500 proof13_13item1813)
    (span_join9 (testY13 200 137) 460399 465899 471399
    (span_checked9 (testY13 200 137) 460399 5500 proof13_13item1814)
    (span_checked9 (testY13 200 137) 465899 5500 proof13_13item1815))))
    (span_join9 (testY13 200 137) 471399 487899 504399
    (span_join9 (testY13 200 137) 471399 476899 487899
    (span_checked9 (testY13 200 137) 471399 5500 proof13_13item1816)
    (span_join9 (testY13 200 137) 476899 482399 487899
    (span_checked9 (testY13 200 137) 476899 5500 proof13_13item1817)
    (span_checked9 (testY13 200 137) 482399 5500 proof13_13item1818)))
    (span_join9 (testY13 200 137) 487899 493399 504399
    (span_checked9 (testY13 200 137) 487899 5500 proof13_13item1819)
    (span_join9 (testY13 200 137) 493399 498899 504399
    (span_checked9 (testY13 200 137) 493399 5500 proof13_13item1820)
    (span_checked9 (testY13 200 137) 498899 5500 proof13_13item1821)))))
    (span_join9 (testY13 200 137) 504399 537399 570399
    (span_join9 (testY13 200 137) 504399 520899 537399
    (span_join9 (testY13 200 137) 504399 509899 520899
    (span_checked9 (testY13 200 137) 504399 5500 proof13_13item1822)
    (span_join9 (testY13 200 137) 509899 515399 520899
    (span_checked9 (testY13 200 137) 509899 5500 proof13_13item1823)
    (span_checked9 (testY13 200 137) 515399 5500 proof13_13item1824)))
    (span_join9 (testY13 200 137) 520899 526399 537399
    (span_checked9 (testY13 200 137) 520899 5500 proof13_13item1825)
    (span_join9 (testY13 200 137) 526399 531899 537399
    (span_checked9 (testY13 200 137) 526399 5500 proof13_13item1826)
    (span_checked9 (testY13 200 137) 531899 5500 proof13_13item1827))))
    (span_join9 (testY13 200 137) 537399 553899 570399
    (span_join9 (testY13 200 137) 537399 542899 553899
    (span_checked9 (testY13 200 137) 537399 5500 proof13_13item1828)
    (span_join9 (testY13 200 137) 542899 548399 553899
    (span_checked9 (testY13 200 137) 542899 5500 proof13_13item1829)
    (span_checked9 (testY13 200 137) 548399 5500 proof13_13item1830)))
    (span_join9 (testY13 200 137) 553899 559399 570399
    (span_checked9 (testY13 200 137) 553899 5500 proof13_13item1831)
    (span_join9 (testY13 200 137) 559399 564899 570399
    (span_checked9 (testY13 200 137) 559399 5500 proof13_13item1832)
    (span_checked9 (testY13 200 137) 564899 5500 proof13_13item1833))))))
    (span_join9 (testY13 200 137) 570399 636399 707899
    (span_join9 (testY13 200 137) 570399 603399 636399
    (span_join9 (testY13 200 137) 570399 586899 603399
    (span_join9 (testY13 200 137) 570399 575899 586899
    (span_checked9 (testY13 200 137) 570399 5500 proof13_13item1834)
    (span_join9 (testY13 200 137) 575899 581399 586899
    (span_checked9 (testY13 200 137) 575899 5500 proof13_13item1835)
    (span_checked9 (testY13 200 137) 581399 5500 proof13_13item1836)))
    (span_join9 (testY13 200 137) 586899 592399 603399
    (span_checked9 (testY13 200 137) 586899 5500 proof13_13item1837)
    (span_join9 (testY13 200 137) 592399 597899 603399
    (span_checked9 (testY13 200 137) 592399 5500 proof13_13item1838)
    (span_checked9 (testY13 200 137) 597899 5500 proof13_13item1839))))
    (span_join9 (testY13 200 137) 603399 619899 636399
    (span_join9 (testY13 200 137) 603399 608899 619899
    (span_checked9 (testY13 200 137) 603399 5500 proof13_13item1840)
    (span_join9 (testY13 200 137) 608899 614399 619899
    (span_checked9 (testY13 200 137) 608899 5500 proof13_13item1841)
    (span_checked9 (testY13 200 137) 614399 5500 proof13_13item1842)))
    (span_join9 (testY13 200 137) 619899 625399 636399
    (span_checked9 (testY13 200 137) 619899 5500 proof13_13item1843)
    (span_join9 (testY13 200 137) 625399 630899 636399
    (span_checked9 (testY13 200 137) 625399 5500 proof13_13item1844)
    (span_checked9 (testY13 200 137) 630899 5500 proof13_13item1845)))))
    (span_join9 (testY13 200 137) 636399 669399 707899
    (span_join9 (testY13 200 137) 636399 652899 669399
    (span_join9 (testY13 200 137) 636399 641899 652899
    (span_checked9 (testY13 200 137) 636399 5500 proof13_13item1846)
    (span_join9 (testY13 200 137) 641899 647399 652899
    (span_checked9 (testY13 200 137) 641899 5500 proof13_13item1847)
    (span_checked9 (testY13 200 137) 647399 5500 proof13_13item1848)))
    (span_join9 (testY13 200 137) 652899 658399 669399
    (span_checked9 (testY13 200 137) 652899 5500 proof13_13item1849)
    (span_join9 (testY13 200 137) 658399 663899 669399
    (span_checked9 (testY13 200 137) 658399 5500 proof13_13item1850)
    (span_checked9 (testY13 200 137) 663899 5500 proof13_13item1851))))
    (span_join9 (testY13 200 137) 669399 685899 707899
    (span_join9 (testY13 200 137) 669399 674899 685899
    (span_checked9 (testY13 200 137) 669399 5500 proof13_13item1852)
    (span_join9 (testY13 200 137) 674899 680399 685899
    (span_checked9 (testY13 200 137) 674899 5500 proof13_13item1853)
    (span_checked9 (testY13 200 137) 680399 5500 proof13_13item1854)))
    (span_join9 (testY13 200 137) 685899 696899 707899
    (span_join9 (testY13 200 137) 685899 691399 696899
    (span_checked9 (testY13 200 137) 685899 5500 proof13_13item1855)
    (span_checked9 (testY13 200 137) 691399 5500 proof13_13item1856))
    (span_join9 (testY13 200 137) 696899 702399 707899
    (span_checked9 (testY13 200 137) 696899 5500 proof13_13item1857)
    (span_checked9 (testY13 200 137) 702399 5500 proof13_13item1858)))))))
    (span_join9 (testY13 200 137) 707899 845399 982899
    (span_join9 (testY13 200 137) 707899 773899 845399
    (span_join9 (testY13 200 137) 707899 740899 773899
    (span_join9 (testY13 200 137) 707899 724399 740899
    (span_join9 (testY13 200 137) 707899 713399 724399
    (span_checked9 (testY13 200 137) 707899 5500 proof13_13item1859)
    (span_join9 (testY13 200 137) 713399 718899 724399
    (span_checked9 (testY13 200 137) 713399 5500 proof13_13item1860)
    (span_checked9 (testY13 200 137) 718899 5500 proof13_13item1861)))
    (span_join9 (testY13 200 137) 724399 729899 740899
    (span_checked9 (testY13 200 137) 724399 5500 proof13_13item1862)
    (span_join9 (testY13 200 137) 729899 735399 740899
    (span_checked9 (testY13 200 137) 729899 5500 proof13_13item1863)
    (span_checked9 (testY13 200 137) 735399 5500 proof13_13item1864))))
    (span_join9 (testY13 200 137) 740899 757399 773899
    (span_join9 (testY13 200 137) 740899 746399 757399
    (span_checked9 (testY13 200 137) 740899 5500 proof13_13item1865)
    (span_join9 (testY13 200 137) 746399 751899 757399
    (span_checked9 (testY13 200 137) 746399 5500 proof13_13item1866)
    (span_checked9 (testY13 200 137) 751899 5500 proof13_13item1867)))
    (span_join9 (testY13 200 137) 757399 762899 773899
    (span_checked9 (testY13 200 137) 757399 5500 proof13_13item1868)
    (span_join9 (testY13 200 137) 762899 768399 773899
    (span_checked9 (testY13 200 137) 762899 5500 proof13_13item1869)
    (span_checked9 (testY13 200 137) 768399 5500 proof13_13item1870)))))
    (span_join9 (testY13 200 137) 773899 806899 845399
    (span_join9 (testY13 200 137) 773899 790399 806899
    (span_join9 (testY13 200 137) 773899 779399 790399
    (span_checked9 (testY13 200 137) 773899 5500 proof13_13item1871)
    (span_join9 (testY13 200 137) 779399 784899 790399
    (span_checked9 (testY13 200 137) 779399 5500 proof13_13item1872)
    (span_checked9 (testY13 200 137) 784899 5500 proof13_13item1873)))
    (span_join9 (testY13 200 137) 790399 795899 806899
    (span_checked9 (testY13 200 137) 790399 5500 proof13_13item1874)
    (span_join9 (testY13 200 137) 795899 801399 806899
    (span_checked9 (testY13 200 137) 795899 5500 proof13_13item1875)
    (span_checked9 (testY13 200 137) 801399 5500 proof13_13item1876))))
    (span_join9 (testY13 200 137) 806899 823399 845399
    (span_join9 (testY13 200 137) 806899 812399 823399
    (span_checked9 (testY13 200 137) 806899 5500 proof13_13item1877)
    (span_join9 (testY13 200 137) 812399 817899 823399
    (span_checked9 (testY13 200 137) 812399 5500 proof13_13item1878)
    (span_checked9 (testY13 200 137) 817899 5500 proof13_13item1879)))
    (span_join9 (testY13 200 137) 823399 834399 845399
    (span_join9 (testY13 200 137) 823399 828899 834399
    (span_checked9 (testY13 200 137) 823399 5500 proof13_13item1880)
    (span_checked9 (testY13 200 137) 828899 5500 proof13_13item1881))
    (span_join9 (testY13 200 137) 834399 839899 845399
    (span_checked9 (testY13 200 137) 834399 5500 proof13_13item1882)
    (span_checked9 (testY13 200 137) 839899 5500 proof13_13item1883))))))
    (span_join9 (testY13 200 137) 845399 911399 982899
    (span_join9 (testY13 200 137) 845399 878399 911399
    (span_join9 (testY13 200 137) 845399 861899 878399
    (span_join9 (testY13 200 137) 845399 850899 861899
    (span_checked9 (testY13 200 137) 845399 5500 proof13_13item1884)
    (span_join9 (testY13 200 137) 850899 856399 861899
    (span_checked9 (testY13 200 137) 850899 5500 proof13_13item1885)
    (span_checked9 (testY13 200 137) 856399 5500 proof13_13item1886)))
    (span_join9 (testY13 200 137) 861899 867399 878399
    (span_checked9 (testY13 200 137) 861899 5500 proof13_13item1887)
    (span_join9 (testY13 200 137) 867399 872899 878399
    (span_checked9 (testY13 200 137) 867399 5500 proof13_13item1888)
    (span_checked9 (testY13 200 137) 872899 5500 proof13_13item1889))))
    (span_join9 (testY13 200 137) 878399 894899 911399
    (span_join9 (testY13 200 137) 878399 883899 894899
    (span_checked9 (testY13 200 137) 878399 5500 proof13_13item1890)
    (span_join9 (testY13 200 137) 883899 889399 894899
    (span_checked9 (testY13 200 137) 883899 5500 proof13_13item1891)
    (span_checked9 (testY13 200 137) 889399 5500 proof13_13item1892)))
    (span_join9 (testY13 200 137) 894899 900399 911399
    (span_checked9 (testY13 200 137) 894899 5500 proof13_13item1893)
    (span_join9 (testY13 200 137) 900399 905899 911399
    (span_checked9 (testY13 200 137) 900399 5500 proof13_13item1894)
    (span_checked9 (testY13 200 137) 905899 5500 proof13_13item1895)))))
    (span_join9 (testY13 200 137) 911399 944399 982899
    (span_join9 (testY13 200 137) 911399 927899 944399
    (span_join9 (testY13 200 137) 911399 916899 927899
    (span_checked9 (testY13 200 137) 911399 5500 proof13_13item1896)
    (span_join9 (testY13 200 137) 916899 922399 927899
    (span_checked9 (testY13 200 137) 916899 5500 proof13_13item1897)
    (span_checked9 (testY13 200 137) 922399 5500 proof13_13item1898)))
    (span_join9 (testY13 200 137) 927899 933399 944399
    (span_checked9 (testY13 200 137) 927899 5500 proof13_13item1899)
    (span_join9 (testY13 200 137) 933399 938899 944399
    (span_checked9 (testY13 200 137) 933399 5500 proof13_13item1900)
    (span_checked9 (testY13 200 137) 938899 5500 proof13_13item1901))))
    (span_join9 (testY13 200 137) 944399 960899 982899
    (span_join9 (testY13 200 137) 944399 949899 960899
    (span_checked9 (testY13 200 137) 944399 5500 proof13_13item1902)
    (span_join9 (testY13 200 137) 949899 955399 960899
    (span_checked9 (testY13 200 137) 949899 5500 proof13_13item1903)
    (span_checked9 (testY13 200 137) 955399 5500 proof13_13item1904)))
    (span_join9 (testY13 200 137) 960899 971899 982899
    (span_join9 (testY13 200 137) 960899 966399 971899
    (span_checked9 (testY13 200 137) 960899 5500 proof13_13item1905)
    (span_checked9 (testY13 200 137) 966399 5500 proof13_13item1906))
    (span_join9 (testY13 200 137) 971899 977399 982899
    (span_checked9 (testY13 200 137) 971899 5500 proof13_13item1907)
    (span_checked9 (testY13 200 137) 977399 5500 proof13_13item1908))))))))
    (span_join9 (testY13 200 137) 982899 1257899 1532899
    (span_join9 (testY13 200 137) 982899 1120399 1257899
    (span_join9 (testY13 200 137) 982899 1048899 1120399
    (span_join9 (testY13 200 137) 982899 1015899 1048899
    (span_join9 (testY13 200 137) 982899 999399 1015899
    (span_join9 (testY13 200 137) 982899 988399 999399
    (span_checked9 (testY13 200 137) 982899 5500 proof13_13item1909)
    (span_join9 (testY13 200 137) 988399 993899 999399
    (span_checked9 (testY13 200 137) 988399 5500 proof13_13item1910)
    (span_checked9 (testY13 200 137) 993899 5500 proof13_13item1911)))
    (span_join9 (testY13 200 137) 999399 1004899 1015899
    (span_checked9 (testY13 200 137) 999399 5500 proof13_13item1912)
    (span_join9 (testY13 200 137) 1004899 1010399 1015899
    (span_checked9 (testY13 200 137) 1004899 5500 proof13_13item1913)
    (span_checked9 (testY13 200 137) 1010399 5500 proof13_13item1914))))
    (span_join9 (testY13 200 137) 1015899 1032399 1048899
    (span_join9 (testY13 200 137) 1015899 1021399 1032399
    (span_checked9 (testY13 200 137) 1015899 5500 proof13_13item1915)
    (span_join9 (testY13 200 137) 1021399 1026899 1032399
    (span_checked9 (testY13 200 137) 1021399 5500 proof13_13item1916)
    (span_checked9 (testY13 200 137) 1026899 5500 proof13_13item1917)))
    (span_join9 (testY13 200 137) 1032399 1037899 1048899
    (span_checked9 (testY13 200 137) 1032399 5500 proof13_13item1918)
    (span_join9 (testY13 200 137) 1037899 1043399 1048899
    (span_checked9 (testY13 200 137) 1037899 5500 proof13_13item1919)
    (span_checked9 (testY13 200 137) 1043399 5500 proof13_13item1920)))))
    (span_join9 (testY13 200 137) 1048899 1081899 1120399
    (span_join9 (testY13 200 137) 1048899 1065399 1081899
    (span_join9 (testY13 200 137) 1048899 1054399 1065399
    (span_checked9 (testY13 200 137) 1048899 5500 proof13_13item1921)
    (span_join9 (testY13 200 137) 1054399 1059899 1065399
    (span_checked9 (testY13 200 137) 1054399 5500 proof13_13item1922)
    (span_checked9 (testY13 200 137) 1059899 5500 proof13_13item1923)))
    (span_join9 (testY13 200 137) 1065399 1070899 1081899
    (span_checked9 (testY13 200 137) 1065399 5500 proof13_13item1924)
    (span_join9 (testY13 200 137) 1070899 1076399 1081899
    (span_checked9 (testY13 200 137) 1070899 5500 proof13_13item1925)
    (span_checked9 (testY13 200 137) 1076399 5500 proof13_13item1926))))
    (span_join9 (testY13 200 137) 1081899 1098399 1120399
    (span_join9 (testY13 200 137) 1081899 1087399 1098399
    (span_checked9 (testY13 200 137) 1081899 5500 proof13_13item1927)
    (span_join9 (testY13 200 137) 1087399 1092899 1098399
    (span_checked9 (testY13 200 137) 1087399 5500 proof13_13item1928)
    (span_checked9 (testY13 200 137) 1092899 5500 proof13_13item1929)))
    (span_join9 (testY13 200 137) 1098399 1109399 1120399
    (span_join9 (testY13 200 137) 1098399 1103899 1109399
    (span_checked9 (testY13 200 137) 1098399 5500 proof13_13item1930)
    (span_checked9 (testY13 200 137) 1103899 5500 proof13_13item1931))
    (span_join9 (testY13 200 137) 1109399 1114899 1120399
    (span_checked9 (testY13 200 137) 1109399 5500 proof13_13item1932)
    (span_checked9 (testY13 200 137) 1114899 5500 proof13_13item1933))))))
    (span_join9 (testY13 200 137) 1120399 1186399 1257899
    (span_join9 (testY13 200 137) 1120399 1153399 1186399
    (span_join9 (testY13 200 137) 1120399 1136899 1153399
    (span_join9 (testY13 200 137) 1120399 1125899 1136899
    (span_checked9 (testY13 200 137) 1120399 5500 proof13_13item1934)
    (span_join9 (testY13 200 137) 1125899 1131399 1136899
    (span_checked9 (testY13 200 137) 1125899 5500 proof13_13item1935)
    (span_checked9 (testY13 200 137) 1131399 5500 proof13_13item1936)))
    (span_join9 (testY13 200 137) 1136899 1142399 1153399
    (span_checked9 (testY13 200 137) 1136899 5500 proof13_13item1937)
    (span_join9 (testY13 200 137) 1142399 1147899 1153399
    (span_checked9 (testY13 200 137) 1142399 5500 proof13_13item1938)
    (span_checked9 (testY13 200 137) 1147899 5500 proof13_13item1939))))
    (span_join9 (testY13 200 137) 1153399 1169899 1186399
    (span_join9 (testY13 200 137) 1153399 1158899 1169899
    (span_checked9 (testY13 200 137) 1153399 5500 proof13_13item1940)
    (span_join9 (testY13 200 137) 1158899 1164399 1169899
    (span_checked9 (testY13 200 137) 1158899 5500 proof13_13item1941)
    (span_checked9 (testY13 200 137) 1164399 5500 proof13_13item1942)))
    (span_join9 (testY13 200 137) 1169899 1175399 1186399
    (span_checked9 (testY13 200 137) 1169899 5500 proof13_13item1943)
    (span_join9 (testY13 200 137) 1175399 1180899 1186399
    (span_checked9 (testY13 200 137) 1175399 5500 proof13_13item1944)
    (span_checked9 (testY13 200 137) 1180899 5500 proof13_13item1945)))))
    (span_join9 (testY13 200 137) 1186399 1219399 1257899
    (span_join9 (testY13 200 137) 1186399 1202899 1219399
    (span_join9 (testY13 200 137) 1186399 1191899 1202899
    (span_checked9 (testY13 200 137) 1186399 5500 proof13_13item1946)
    (span_join9 (testY13 200 137) 1191899 1197399 1202899
    (span_checked9 (testY13 200 137) 1191899 5500 proof13_13item1947)
    (span_checked9 (testY13 200 137) 1197399 5500 proof13_13item1948)))
    (span_join9 (testY13 200 137) 1202899 1208399 1219399
    (span_checked9 (testY13 200 137) 1202899 5500 proof13_13item1949)
    (span_join9 (testY13 200 137) 1208399 1213899 1219399
    (span_checked9 (testY13 200 137) 1208399 5500 proof13_13item1950)
    (span_checked9 (testY13 200 137) 1213899 5500 proof13_13item1951))))
    (span_join9 (testY13 200 137) 1219399 1235899 1257899
    (span_join9 (testY13 200 137) 1219399 1224899 1235899
    (span_checked9 (testY13 200 137) 1219399 5500 proof13_13item1952)
    (span_join9 (testY13 200 137) 1224899 1230399 1235899
    (span_checked9 (testY13 200 137) 1224899 5500 proof13_13item1953)
    (span_checked9 (testY13 200 137) 1230399 5500 proof13_13item1954)))
    (span_join9 (testY13 200 137) 1235899 1246899 1257899
    (span_join9 (testY13 200 137) 1235899 1241399 1246899
    (span_checked9 (testY13 200 137) 1235899 5500 proof13_13item1955)
    (span_checked9 (testY13 200 137) 1241399 5500 proof13_13item1956))
    (span_join9 (testY13 200 137) 1246899 1252399 1257899
    (span_checked9 (testY13 200 137) 1246899 5500 proof13_13item1957)
    (span_checked9 (testY13 200 137) 1252399 5500 proof13_13item1958)))))))
    (span_join9 (testY13 200 137) 1257899 1395399 1532899
    (span_join9 (testY13 200 137) 1257899 1323899 1395399
    (span_join9 (testY13 200 137) 1257899 1290899 1323899
    (span_join9 (testY13 200 137) 1257899 1274399 1290899
    (span_join9 (testY13 200 137) 1257899 1263399 1274399
    (span_checked9 (testY13 200 137) 1257899 5500 proof13_13item1959)
    (span_join9 (testY13 200 137) 1263399 1268899 1274399
    (span_checked9 (testY13 200 137) 1263399 5500 proof13_13item1960)
    (span_checked9 (testY13 200 137) 1268899 5500 proof13_13item1961)))
    (span_join9 (testY13 200 137) 1274399 1279899 1290899
    (span_checked9 (testY13 200 137) 1274399 5500 proof13_13item1962)
    (span_join9 (testY13 200 137) 1279899 1285399 1290899
    (span_checked9 (testY13 200 137) 1279899 5500 proof13_13item1963)
    (span_checked9 (testY13 200 137) 1285399 5500 proof13_13item1964))))
    (span_join9 (testY13 200 137) 1290899 1307399 1323899
    (span_join9 (testY13 200 137) 1290899 1296399 1307399
    (span_checked9 (testY13 200 137) 1290899 5500 proof13_13item1965)
    (span_join9 (testY13 200 137) 1296399 1301899 1307399
    (span_checked9 (testY13 200 137) 1296399 5500 proof13_13item1966)
    (span_checked9 (testY13 200 137) 1301899 5500 proof13_13item1967)))
    (span_join9 (testY13 200 137) 1307399 1312899 1323899
    (span_checked9 (testY13 200 137) 1307399 5500 proof13_13item1968)
    (span_join9 (testY13 200 137) 1312899 1318399 1323899
    (span_checked9 (testY13 200 137) 1312899 5500 proof13_13item1969)
    (span_checked9 (testY13 200 137) 1318399 5500 proof13_13item1970)))))
    (span_join9 (testY13 200 137) 1323899 1356899 1395399
    (span_join9 (testY13 200 137) 1323899 1340399 1356899
    (span_join9 (testY13 200 137) 1323899 1329399 1340399
    (span_checked9 (testY13 200 137) 1323899 5500 proof13_13item1971)
    (span_join9 (testY13 200 137) 1329399 1334899 1340399
    (span_checked9 (testY13 200 137) 1329399 5500 proof13_13item1972)
    (span_checked9 (testY13 200 137) 1334899 5500 proof13_13item1973)))
    (span_join9 (testY13 200 137) 1340399 1345899 1356899
    (span_checked9 (testY13 200 137) 1340399 5500 proof13_13item1974)
    (span_join9 (testY13 200 137) 1345899 1351399 1356899
    (span_checked9 (testY13 200 137) 1345899 5500 proof13_13item1975)
    (span_checked9 (testY13 200 137) 1351399 5500 proof13_13item1976))))
    (span_join9 (testY13 200 137) 1356899 1373399 1395399
    (span_join9 (testY13 200 137) 1356899 1362399 1373399
    (span_checked9 (testY13 200 137) 1356899 5500 proof13_13item1977)
    (span_join9 (testY13 200 137) 1362399 1367899 1373399
    (span_checked9 (testY13 200 137) 1362399 5500 proof13_13item1978)
    (span_checked9 (testY13 200 137) 1367899 5500 proof13_13item1979)))
    (span_join9 (testY13 200 137) 1373399 1384399 1395399
    (span_join9 (testY13 200 137) 1373399 1378899 1384399
    (span_checked9 (testY13 200 137) 1373399 5500 proof13_13item1980)
    (span_checked9 (testY13 200 137) 1378899 5500 proof13_13item1981))
    (span_join9 (testY13 200 137) 1384399 1389899 1395399
    (span_checked9 (testY13 200 137) 1384399 5500 proof13_13item1982)
    (span_checked9 (testY13 200 137) 1389899 5500 proof13_13item1983))))))
    (span_join9 (testY13 200 137) 1395399 1461399 1532899
    (span_join9 (testY13 200 137) 1395399 1428399 1461399
    (span_join9 (testY13 200 137) 1395399 1411899 1428399
    (span_join9 (testY13 200 137) 1395399 1400899 1411899
    (span_checked9 (testY13 200 137) 1395399 5500 proof13_13item1984)
    (span_join9 (testY13 200 137) 1400899 1406399 1411899
    (span_checked9 (testY13 200 137) 1400899 5500 proof13_13item1985)
    (span_checked9 (testY13 200 137) 1406399 5500 proof13_13item1986)))
    (span_join9 (testY13 200 137) 1411899 1417399 1428399
    (span_checked9 (testY13 200 137) 1411899 5500 proof13_13item1987)
    (span_join9 (testY13 200 137) 1417399 1422899 1428399
    (span_checked9 (testY13 200 137) 1417399 5500 proof13_13item1988)
    (span_checked9 (testY13 200 137) 1422899 5500 proof13_13item1989))))
    (span_join9 (testY13 200 137) 1428399 1444899 1461399
    (span_join9 (testY13 200 137) 1428399 1433899 1444899
    (span_checked9 (testY13 200 137) 1428399 5500 proof13_13item1990)
    (span_join9 (testY13 200 137) 1433899 1439399 1444899
    (span_checked9 (testY13 200 137) 1433899 5500 proof13_13item1991)
    (span_checked9 (testY13 200 137) 1439399 5500 proof13_13item1992)))
    (span_join9 (testY13 200 137) 1444899 1450399 1461399
    (span_checked9 (testY13 200 137) 1444899 5500 proof13_13item1993)
    (span_join9 (testY13 200 137) 1450399 1455899 1461399
    (span_checked9 (testY13 200 137) 1450399 5500 proof13_13item1994)
    (span_checked9 (testY13 200 137) 1455899 5500 proof13_13item1995)))))
    (span_join9 (testY13 200 137) 1461399 1494399 1532899
    (span_join9 (testY13 200 137) 1461399 1477899 1494399
    (span_join9 (testY13 200 137) 1461399 1466899 1477899
    (span_checked9 (testY13 200 137) 1461399 5500 proof13_13item1996)
    (span_join9 (testY13 200 137) 1466899 1472399 1477899
    (span_checked9 (testY13 200 137) 1466899 5500 proof13_13item1997)
    (span_checked9 (testY13 200 137) 1472399 5500 proof13_13item1998)))
    (span_join9 (testY13 200 137) 1477899 1483399 1494399
    (span_checked9 (testY13 200 137) 1477899 5500 proof13_13item1999)
    (span_join9 (testY13 200 137) 1483399 1488899 1494399
    (span_checked9 (testY13 200 137) 1483399 5500 proof13_13item2000)
    (span_checked9 (testY13 200 137) 1488899 5500 proof13_13item2001))))
    (span_join9 (testY13 200 137) 1494399 1510899 1532899
    (span_join9 (testY13 200 137) 1494399 1499899 1510899
    (span_checked9 (testY13 200 137) 1494399 5500 proof13_13item2002)
    (span_join9 (testY13 200 137) 1499899 1505399 1510899
    (span_checked9 (testY13 200 137) 1499899 5500 proof13_13item2003)
    (span_checked9 (testY13 200 137) 1505399 5500 proof13_13item2004)))
    (span_join9 (testY13 200 137) 1510899 1521899 1532899
    (span_join9 (testY13 200 137) 1510899 1516399 1521899
    (span_checked9 (testY13 200 137) 1510899 5500 proof13_13item2005)
    (span_checked9 (testY13 200 137) 1516399 5500 proof13_13item2006))
    (span_join9 (testY13 200 137) 1521899 1527399 1532899
    (span_checked9 (testY13 200 137) 1521899 5500 proof13_13item2007)
    (span_checked9 (testY13 200 137) 1527399 5500 proof13_13item2008)))))))))
    (span_join9 (testY13 200 137) 1532899 2082899 2632536
    (span_join9 (testY13 200 137) 1532899 1807899 2082899
    (span_join9 (testY13 200 137) 1532899 1670399 1807899
    (span_join9 (testY13 200 137) 1532899 1598899 1670399
    (span_join9 (testY13 200 137) 1532899 1565899 1598899
    (span_join9 (testY13 200 137) 1532899 1549399 1565899
    (span_join9 (testY13 200 137) 1532899 1538399 1549399
    (span_checked9 (testY13 200 137) 1532899 5500 proof13_13item2009)
    (span_join9 (testY13 200 137) 1538399 1543899 1549399
    (span_checked9 (testY13 200 137) 1538399 5500 proof13_13item2010)
    (span_checked9 (testY13 200 137) 1543899 5500 proof13_13item2011)))
    (span_join9 (testY13 200 137) 1549399 1554899 1565899
    (span_checked9 (testY13 200 137) 1549399 5500 proof13_13item2012)
    (span_join9 (testY13 200 137) 1554899 1560399 1565899
    (span_checked9 (testY13 200 137) 1554899 5500 proof13_13item2013)
    (span_checked9 (testY13 200 137) 1560399 5500 proof13_13item2014))))
    (span_join9 (testY13 200 137) 1565899 1582399 1598899
    (span_join9 (testY13 200 137) 1565899 1571399 1582399
    (span_checked9 (testY13 200 137) 1565899 5500 proof13_13item2015)
    (span_join9 (testY13 200 137) 1571399 1576899 1582399
    (span_checked9 (testY13 200 137) 1571399 5500 proof13_13item2016)
    (span_checked9 (testY13 200 137) 1576899 5500 proof13_13item2017)))
    (span_join9 (testY13 200 137) 1582399 1587899 1598899
    (span_checked9 (testY13 200 137) 1582399 5500 proof13_13item2018)
    (span_join9 (testY13 200 137) 1587899 1593399 1598899
    (span_checked9 (testY13 200 137) 1587899 5500 proof13_13item2019)
    (span_checked9 (testY13 200 137) 1593399 5500 proof13_13item2020)))))
    (span_join9 (testY13 200 137) 1598899 1631899 1670399
    (span_join9 (testY13 200 137) 1598899 1615399 1631899
    (span_join9 (testY13 200 137) 1598899 1604399 1615399
    (span_checked9 (testY13 200 137) 1598899 5500 proof13_13item2021)
    (span_join9 (testY13 200 137) 1604399 1609899 1615399
    (span_checked9 (testY13 200 137) 1604399 5500 proof13_13item2022)
    (span_checked9 (testY13 200 137) 1609899 5500 proof13_13item2023)))
    (span_join9 (testY13 200 137) 1615399 1620899 1631899
    (span_checked9 (testY13 200 137) 1615399 5500 proof13_13item2024)
    (span_join9 (testY13 200 137) 1620899 1626399 1631899
    (span_checked9 (testY13 200 137) 1620899 5500 proof13_13item2025)
    (span_checked9 (testY13 200 137) 1626399 5500 proof13_13item2026))))
    (span_join9 (testY13 200 137) 1631899 1648399 1670399
    (span_join9 (testY13 200 137) 1631899 1637399 1648399
    (span_checked9 (testY13 200 137) 1631899 5500 proof13_13item2027)
    (span_join9 (testY13 200 137) 1637399 1642899 1648399
    (span_checked9 (testY13 200 137) 1637399 5500 proof13_13item2028)
    (span_checked9 (testY13 200 137) 1642899 5500 proof13_13item2029)))
    (span_join9 (testY13 200 137) 1648399 1659399 1670399
    (span_join9 (testY13 200 137) 1648399 1653899 1659399
    (span_checked9 (testY13 200 137) 1648399 5500 proof13_13item2030)
    (span_checked9 (testY13 200 137) 1653899 5500 proof13_13item2031))
    (span_join9 (testY13 200 137) 1659399 1664899 1670399
    (span_checked9 (testY13 200 137) 1659399 5500 proof13_13item2032)
    (span_checked9 (testY13 200 137) 1664899 5500 proof13_13item2033))))))
    (span_join9 (testY13 200 137) 1670399 1736399 1807899
    (span_join9 (testY13 200 137) 1670399 1703399 1736399
    (span_join9 (testY13 200 137) 1670399 1686899 1703399
    (span_join9 (testY13 200 137) 1670399 1675899 1686899
    (span_checked9 (testY13 200 137) 1670399 5500 proof13_13item2034)
    (span_join9 (testY13 200 137) 1675899 1681399 1686899
    (span_checked9 (testY13 200 137) 1675899 5500 proof13_13item2035)
    (span_checked9 (testY13 200 137) 1681399 5500 proof13_13item2036)))
    (span_join9 (testY13 200 137) 1686899 1692399 1703399
    (span_checked9 (testY13 200 137) 1686899 5500 proof13_13item2037)
    (span_join9 (testY13 200 137) 1692399 1697899 1703399
    (span_checked9 (testY13 200 137) 1692399 5500 proof13_13item2038)
    (span_checked9 (testY13 200 137) 1697899 5500 proof13_13item2039))))
    (span_join9 (testY13 200 137) 1703399 1719899 1736399
    (span_join9 (testY13 200 137) 1703399 1708899 1719899
    (span_checked9 (testY13 200 137) 1703399 5500 proof13_13item2040)
    (span_join9 (testY13 200 137) 1708899 1714399 1719899
    (span_checked9 (testY13 200 137) 1708899 5500 proof13_13item2041)
    (span_checked9 (testY13 200 137) 1714399 5500 proof13_13item2042)))
    (span_join9 (testY13 200 137) 1719899 1725399 1736399
    (span_checked9 (testY13 200 137) 1719899 5500 proof13_13item2043)
    (span_join9 (testY13 200 137) 1725399 1730899 1736399
    (span_checked9 (testY13 200 137) 1725399 5500 proof13_13item2044)
    (span_checked9 (testY13 200 137) 1730899 5500 proof13_13item2045)))))
    (span_join9 (testY13 200 137) 1736399 1769399 1807899
    (span_join9 (testY13 200 137) 1736399 1752899 1769399
    (span_join9 (testY13 200 137) 1736399 1741899 1752899
    (span_checked9 (testY13 200 137) 1736399 5500 proof13_13item2046)
    (span_join9 (testY13 200 137) 1741899 1747399 1752899
    (span_checked9 (testY13 200 137) 1741899 5500 proof13_13item2047)
    (span_checked9 (testY13 200 137) 1747399 5500 proof13_13item2048)))
    (span_join9 (testY13 200 137) 1752899 1758399 1769399
    (span_checked9 (testY13 200 137) 1752899 5500 proof13_13item2049)
    (span_join9 (testY13 200 137) 1758399 1763899 1769399
    (span_checked9 (testY13 200 137) 1758399 5500 proof13_13item2050)
    (span_checked9 (testY13 200 137) 1763899 5500 proof13_13item2051))))
    (span_join9 (testY13 200 137) 1769399 1785899 1807899
    (span_join9 (testY13 200 137) 1769399 1774899 1785899
    (span_checked9 (testY13 200 137) 1769399 5500 proof13_13item2052)
    (span_join9 (testY13 200 137) 1774899 1780399 1785899
    (span_checked9 (testY13 200 137) 1774899 5500 proof13_13item2053)
    (span_checked9 (testY13 200 137) 1780399 5500 proof13_13item2054)))
    (span_join9 (testY13 200 137) 1785899 1796899 1807899
    (span_join9 (testY13 200 137) 1785899 1791399 1796899
    (span_checked9 (testY13 200 137) 1785899 5500 proof13_13item2055)
    (span_checked9 (testY13 200 137) 1791399 5500 proof13_13item2056))
    (span_join9 (testY13 200 137) 1796899 1802399 1807899
    (span_checked9 (testY13 200 137) 1796899 5500 proof13_13item2057)
    (span_checked9 (testY13 200 137) 1802399 5500 proof13_13item2058)))))))
    (span_join9 (testY13 200 137) 1807899 1945399 2082899
    (span_join9 (testY13 200 137) 1807899 1873899 1945399
    (span_join9 (testY13 200 137) 1807899 1840899 1873899
    (span_join9 (testY13 200 137) 1807899 1824399 1840899
    (span_join9 (testY13 200 137) 1807899 1813399 1824399
    (span_checked9 (testY13 200 137) 1807899 5500 proof13_13item2059)
    (span_join9 (testY13 200 137) 1813399 1818899 1824399
    (span_checked9 (testY13 200 137) 1813399 5500 proof13_13item2060)
    (span_checked9 (testY13 200 137) 1818899 5500 proof13_13item2061)))
    (span_join9 (testY13 200 137) 1824399 1829899 1840899
    (span_checked9 (testY13 200 137) 1824399 5500 proof13_13item2062)
    (span_join9 (testY13 200 137) 1829899 1835399 1840899
    (span_checked9 (testY13 200 137) 1829899 5500 proof13_13item2063)
    (span_checked9 (testY13 200 137) 1835399 5500 proof13_13item2064))))
    (span_join9 (testY13 200 137) 1840899 1857399 1873899
    (span_join9 (testY13 200 137) 1840899 1846399 1857399
    (span_checked9 (testY13 200 137) 1840899 5500 proof13_13item2065)
    (span_join9 (testY13 200 137) 1846399 1851899 1857399
    (span_checked9 (testY13 200 137) 1846399 5500 proof13_13item2066)
    (span_checked9 (testY13 200 137) 1851899 5500 proof13_13item2067)))
    (span_join9 (testY13 200 137) 1857399 1862899 1873899
    (span_checked9 (testY13 200 137) 1857399 5500 proof13_13item2068)
    (span_join9 (testY13 200 137) 1862899 1868399 1873899
    (span_checked9 (testY13 200 137) 1862899 5500 proof13_13item2069)
    (span_checked9 (testY13 200 137) 1868399 5500 proof13_13item2070)))))
    (span_join9 (testY13 200 137) 1873899 1906899 1945399
    (span_join9 (testY13 200 137) 1873899 1890399 1906899
    (span_join9 (testY13 200 137) 1873899 1879399 1890399
    (span_checked9 (testY13 200 137) 1873899 5500 proof13_13item2071)
    (span_join9 (testY13 200 137) 1879399 1884899 1890399
    (span_checked9 (testY13 200 137) 1879399 5500 proof13_13item2072)
    (span_checked9 (testY13 200 137) 1884899 5500 proof13_13item2073)))
    (span_join9 (testY13 200 137) 1890399 1895899 1906899
    (span_checked9 (testY13 200 137) 1890399 5500 proof13_13item2074)
    (span_join9 (testY13 200 137) 1895899 1901399 1906899
    (span_checked9 (testY13 200 137) 1895899 5500 proof13_13item2075)
    (span_checked9 (testY13 200 137) 1901399 5500 proof13_13item2076))))
    (span_join9 (testY13 200 137) 1906899 1923399 1945399
    (span_join9 (testY13 200 137) 1906899 1912399 1923399
    (span_checked9 (testY13 200 137) 1906899 5500 proof13_13item2077)
    (span_join9 (testY13 200 137) 1912399 1917899 1923399
    (span_checked9 (testY13 200 137) 1912399 5500 proof13_13item2078)
    (span_checked9 (testY13 200 137) 1917899 5500 proof13_13item2079)))
    (span_join9 (testY13 200 137) 1923399 1934399 1945399
    (span_join9 (testY13 200 137) 1923399 1928899 1934399
    (span_checked9 (testY13 200 137) 1923399 5500 proof13_13item2080)
    (span_checked9 (testY13 200 137) 1928899 5500 proof13_13item2081))
    (span_join9 (testY13 200 137) 1934399 1939899 1945399
    (span_checked9 (testY13 200 137) 1934399 5500 proof13_13item2082)
    (span_checked9 (testY13 200 137) 1939899 5500 proof13_13item2083))))))
    (span_join9 (testY13 200 137) 1945399 2011399 2082899
    (span_join9 (testY13 200 137) 1945399 1978399 2011399
    (span_join9 (testY13 200 137) 1945399 1961899 1978399
    (span_join9 (testY13 200 137) 1945399 1950899 1961899
    (span_checked9 (testY13 200 137) 1945399 5500 proof13_13item2084)
    (span_join9 (testY13 200 137) 1950899 1956399 1961899
    (span_checked9 (testY13 200 137) 1950899 5500 proof13_13item2085)
    (span_checked9 (testY13 200 137) 1956399 5500 proof13_13item2086)))
    (span_join9 (testY13 200 137) 1961899 1967399 1978399
    (span_checked9 (testY13 200 137) 1961899 5500 proof13_13item2087)
    (span_join9 (testY13 200 137) 1967399 1972899 1978399
    (span_checked9 (testY13 200 137) 1967399 5500 proof13_13item2088)
    (span_checked9 (testY13 200 137) 1972899 5500 proof13_13item2089))))
    (span_join9 (testY13 200 137) 1978399 1994899 2011399
    (span_join9 (testY13 200 137) 1978399 1983899 1994899
    (span_checked9 (testY13 200 137) 1978399 5500 proof13_13item2090)
    (span_join9 (testY13 200 137) 1983899 1989399 1994899
    (span_checked9 (testY13 200 137) 1983899 5500 proof13_13item2091)
    (span_checked9 (testY13 200 137) 1989399 5500 proof13_13item2092)))
    (span_join9 (testY13 200 137) 1994899 2000399 2011399
    (span_checked9 (testY13 200 137) 1994899 5500 proof13_13item2093)
    (span_join9 (testY13 200 137) 2000399 2005899 2011399
    (span_checked9 (testY13 200 137) 2000399 5500 proof13_13item2094)
    (span_checked9 (testY13 200 137) 2005899 5500 proof13_13item2095)))))
    (span_join9 (testY13 200 137) 2011399 2044399 2082899
    (span_join9 (testY13 200 137) 2011399 2027899 2044399
    (span_join9 (testY13 200 137) 2011399 2016899 2027899
    (span_checked9 (testY13 200 137) 2011399 5500 proof13_13item2096)
    (span_join9 (testY13 200 137) 2016899 2022399 2027899
    (span_checked9 (testY13 200 137) 2016899 5500 proof13_13item2097)
    (span_checked9 (testY13 200 137) 2022399 5500 proof13_13item2098)))
    (span_join9 (testY13 200 137) 2027899 2033399 2044399
    (span_checked9 (testY13 200 137) 2027899 5500 proof13_13item2099)
    (span_join9 (testY13 200 137) 2033399 2038899 2044399
    (span_checked9 (testY13 200 137) 2033399 5500 proof13_13item2100)
    (span_checked9 (testY13 200 137) 2038899 5500 proof13_13item2101))))
    (span_join9 (testY13 200 137) 2044399 2060899 2082899
    (span_join9 (testY13 200 137) 2044399 2049899 2060899
    (span_checked9 (testY13 200 137) 2044399 5500 proof13_13item2102)
    (span_join9 (testY13 200 137) 2049899 2055399 2060899
    (span_checked9 (testY13 200 137) 2049899 5500 proof13_13item2103)
    (span_checked9 (testY13 200 137) 2055399 5500 proof13_13item2104)))
    (span_join9 (testY13 200 137) 2060899 2071899 2082899
    (span_join9 (testY13 200 137) 2060899 2066399 2071899
    (span_checked9 (testY13 200 137) 2060899 5500 proof13_13item2105)
    (span_checked9 (testY13 200 137) 2066399 5500 proof13_13item2106))
    (span_join9 (testY13 200 137) 2071899 2077399 2082899
    (span_checked9 (testY13 200 137) 2071899 5500 proof13_13item2107)
    (span_checked9 (testY13 200 137) 2077399 5500 proof13_13item2108))))))))
    (span_join9 (testY13 200 137) 2082899 2357899 2632536
    (span_join9 (testY13 200 137) 2082899 2220399 2357899
    (span_join9 (testY13 200 137) 2082899 2148899 2220399
    (span_join9 (testY13 200 137) 2082899 2115899 2148899
    (span_join9 (testY13 200 137) 2082899 2099399 2115899
    (span_join9 (testY13 200 137) 2082899 2088399 2099399
    (span_checked9 (testY13 200 137) 2082899 5500 proof13_13item2109)
    (span_join9 (testY13 200 137) 2088399 2093899 2099399
    (span_checked9 (testY13 200 137) 2088399 5500 proof13_13item2110)
    (span_checked9 (testY13 200 137) 2093899 5500 proof13_13item2111)))
    (span_join9 (testY13 200 137) 2099399 2104899 2115899
    (span_checked9 (testY13 200 137) 2099399 5500 proof13_13item2112)
    (span_join9 (testY13 200 137) 2104899 2110399 2115899
    (span_checked9 (testY13 200 137) 2104899 5500 proof13_13item2113)
    (span_checked9 (testY13 200 137) 2110399 5500 proof13_13item2114))))
    (span_join9 (testY13 200 137) 2115899 2132399 2148899
    (span_join9 (testY13 200 137) 2115899 2121399 2132399
    (span_checked9 (testY13 200 137) 2115899 5500 proof13_13item2115)
    (span_join9 (testY13 200 137) 2121399 2126899 2132399
    (span_checked9 (testY13 200 137) 2121399 5500 proof13_13item2116)
    (span_checked9 (testY13 200 137) 2126899 5500 proof13_13item2117)))
    (span_join9 (testY13 200 137) 2132399 2137899 2148899
    (span_checked9 (testY13 200 137) 2132399 5500 proof13_13item2118)
    (span_join9 (testY13 200 137) 2137899 2143399 2148899
    (span_checked9 (testY13 200 137) 2137899 5500 proof13_13item2119)
    (span_checked9 (testY13 200 137) 2143399 5500 proof13_13item2120)))))
    (span_join9 (testY13 200 137) 2148899 2181899 2220399
    (span_join9 (testY13 200 137) 2148899 2165399 2181899
    (span_join9 (testY13 200 137) 2148899 2154399 2165399
    (span_checked9 (testY13 200 137) 2148899 5500 proof13_13item2121)
    (span_join9 (testY13 200 137) 2154399 2159899 2165399
    (span_checked9 (testY13 200 137) 2154399 5500 proof13_13item2122)
    (span_checked9 (testY13 200 137) 2159899 5500 proof13_13item2123)))
    (span_join9 (testY13 200 137) 2165399 2170899 2181899
    (span_checked9 (testY13 200 137) 2165399 5500 proof13_13item2124)
    (span_join9 (testY13 200 137) 2170899 2176399 2181899
    (span_checked9 (testY13 200 137) 2170899 5500 proof13_13item2125)
    (span_checked9 (testY13 200 137) 2176399 5500 proof13_13item2126))))
    (span_join9 (testY13 200 137) 2181899 2198399 2220399
    (span_join9 (testY13 200 137) 2181899 2187399 2198399
    (span_checked9 (testY13 200 137) 2181899 5500 proof13_13item2127)
    (span_join9 (testY13 200 137) 2187399 2192899 2198399
    (span_checked9 (testY13 200 137) 2187399 5500 proof13_13item2128)
    (span_checked9 (testY13 200 137) 2192899 5500 proof13_13item2129)))
    (span_join9 (testY13 200 137) 2198399 2209399 2220399
    (span_join9 (testY13 200 137) 2198399 2203899 2209399
    (span_checked9 (testY13 200 137) 2198399 5500 proof13_13item2130)
    (span_checked9 (testY13 200 137) 2203899 5500 proof13_13item2131))
    (span_join9 (testY13 200 137) 2209399 2214899 2220399
    (span_checked9 (testY13 200 137) 2209399 5500 proof13_13item2132)
    (span_checked9 (testY13 200 137) 2214899 5500 proof13_13item2133))))))
    (span_join9 (testY13 200 137) 2220399 2286399 2357899
    (span_join9 (testY13 200 137) 2220399 2253399 2286399
    (span_join9 (testY13 200 137) 2220399 2236899 2253399
    (span_join9 (testY13 200 137) 2220399 2225899 2236899
    (span_checked9 (testY13 200 137) 2220399 5500 proof13_13item2134)
    (span_join9 (testY13 200 137) 2225899 2231399 2236899
    (span_checked9 (testY13 200 137) 2225899 5500 proof13_13item2135)
    (span_checked9 (testY13 200 137) 2231399 5500 proof13_13item2136)))
    (span_join9 (testY13 200 137) 2236899 2242399 2253399
    (span_checked9 (testY13 200 137) 2236899 5500 proof13_13item2137)
    (span_join9 (testY13 200 137) 2242399 2247899 2253399
    (span_checked9 (testY13 200 137) 2242399 5500 proof13_13item2138)
    (span_checked9 (testY13 200 137) 2247899 5500 proof13_13item2139))))
    (span_join9 (testY13 200 137) 2253399 2269899 2286399
    (span_join9 (testY13 200 137) 2253399 2258899 2269899
    (span_checked9 (testY13 200 137) 2253399 5500 proof13_13item2140)
    (span_join9 (testY13 200 137) 2258899 2264399 2269899
    (span_checked9 (testY13 200 137) 2258899 5500 proof13_13item2141)
    (span_checked9 (testY13 200 137) 2264399 5500 proof13_13item2142)))
    (span_join9 (testY13 200 137) 2269899 2275399 2286399
    (span_checked9 (testY13 200 137) 2269899 5500 proof13_13item2143)
    (span_join9 (testY13 200 137) 2275399 2280899 2286399
    (span_checked9 (testY13 200 137) 2275399 5500 proof13_13item2144)
    (span_checked9 (testY13 200 137) 2280899 5500 proof13_13item2145)))))
    (span_join9 (testY13 200 137) 2286399 2319399 2357899
    (span_join9 (testY13 200 137) 2286399 2302899 2319399
    (span_join9 (testY13 200 137) 2286399 2291899 2302899
    (span_checked9 (testY13 200 137) 2286399 5500 proof13_13item2146)
    (span_join9 (testY13 200 137) 2291899 2297399 2302899
    (span_checked9 (testY13 200 137) 2291899 5500 proof13_13item2147)
    (span_checked9 (testY13 200 137) 2297399 5500 proof13_13item2148)))
    (span_join9 (testY13 200 137) 2302899 2308399 2319399
    (span_checked9 (testY13 200 137) 2302899 5500 proof13_13item2149)
    (span_join9 (testY13 200 137) 2308399 2313899 2319399
    (span_checked9 (testY13 200 137) 2308399 5500 proof13_13item2150)
    (span_checked9 (testY13 200 137) 2313899 5500 proof13_13item2151))))
    (span_join9 (testY13 200 137) 2319399 2335899 2357899
    (span_join9 (testY13 200 137) 2319399 2324899 2335899
    (span_checked9 (testY13 200 137) 2319399 5500 proof13_13item2152)
    (span_join9 (testY13 200 137) 2324899 2330399 2335899
    (span_checked9 (testY13 200 137) 2324899 5500 proof13_13item2153)
    (span_checked9 (testY13 200 137) 2330399 5500 proof13_13item2154)))
    (span_join9 (testY13 200 137) 2335899 2346899 2357899
    (span_join9 (testY13 200 137) 2335899 2341399 2346899
    (span_checked9 (testY13 200 137) 2335899 5500 proof13_13item2155)
    (span_checked9 (testY13 200 137) 2341399 5500 proof13_13item2156))
    (span_join9 (testY13 200 137) 2346899 2352399 2357899
    (span_checked9 (testY13 200 137) 2346899 5500 proof13_13item2157)
    (span_checked9 (testY13 200 137) 2352399 5500 proof13_13item2158)))))))
    (span_join9 (testY13 200 137) 2357899 2495399 2632536
    (span_join9 (testY13 200 137) 2357899 2423899 2495399
    (span_join9 (testY13 200 137) 2357899 2390899 2423899
    (span_join9 (testY13 200 137) 2357899 2374399 2390899
    (span_join9 (testY13 200 137) 2357899 2363399 2374399
    (span_checked9 (testY13 200 137) 2357899 5500 proof13_13item2159)
    (span_join9 (testY13 200 137) 2363399 2368899 2374399
    (span_checked9 (testY13 200 137) 2363399 5500 proof13_13item2160)
    (span_checked9 (testY13 200 137) 2368899 5500 proof13_13item2161)))
    (span_join9 (testY13 200 137) 2374399 2379899 2390899
    (span_checked9 (testY13 200 137) 2374399 5500 proof13_13item2162)
    (span_join9 (testY13 200 137) 2379899 2385399 2390899
    (span_checked9 (testY13 200 137) 2379899 5500 proof13_13item2163)
    (span_checked9 (testY13 200 137) 2385399 5500 proof13_13item2164))))
    (span_join9 (testY13 200 137) 2390899 2407399 2423899
    (span_join9 (testY13 200 137) 2390899 2396399 2407399
    (span_checked9 (testY13 200 137) 2390899 5500 proof13_13item2165)
    (span_join9 (testY13 200 137) 2396399 2401899 2407399
    (span_checked9 (testY13 200 137) 2396399 5500 proof13_13item2166)
    (span_checked9 (testY13 200 137) 2401899 5500 proof13_13item2167)))
    (span_join9 (testY13 200 137) 2407399 2412899 2423899
    (span_checked9 (testY13 200 137) 2407399 5500 proof13_13item2168)
    (span_join9 (testY13 200 137) 2412899 2418399 2423899
    (span_checked9 (testY13 200 137) 2412899 5500 proof13_13item2169)
    (span_checked9 (testY13 200 137) 2418399 5500 proof13_13item2170)))))
    (span_join9 (testY13 200 137) 2423899 2456899 2495399
    (span_join9 (testY13 200 137) 2423899 2440399 2456899
    (span_join9 (testY13 200 137) 2423899 2429399 2440399
    (span_checked9 (testY13 200 137) 2423899 5500 proof13_13item2171)
    (span_join9 (testY13 200 137) 2429399 2434899 2440399
    (span_checked9 (testY13 200 137) 2429399 5500 proof13_13item2172)
    (span_checked9 (testY13 200 137) 2434899 5500 proof13_13item2173)))
    (span_join9 (testY13 200 137) 2440399 2445899 2456899
    (span_checked9 (testY13 200 137) 2440399 5500 proof13_13item2174)
    (span_join9 (testY13 200 137) 2445899 2451399 2456899
    (span_checked9 (testY13 200 137) 2445899 5500 proof13_13item2175)
    (span_checked9 (testY13 200 137) 2451399 5500 proof13_13item2176))))
    (span_join9 (testY13 200 137) 2456899 2473399 2495399
    (span_join9 (testY13 200 137) 2456899 2462399 2473399
    (span_checked9 (testY13 200 137) 2456899 5500 proof13_13item2177)
    (span_join9 (testY13 200 137) 2462399 2467899 2473399
    (span_checked9 (testY13 200 137) 2462399 5500 proof13_13item2178)
    (span_checked9 (testY13 200 137) 2467899 5500 proof13_13item2179)))
    (span_join9 (testY13 200 137) 2473399 2484399 2495399
    (span_join9 (testY13 200 137) 2473399 2478899 2484399
    (span_checked9 (testY13 200 137) 2473399 5500 proof13_13item2180)
    (span_checked9 (testY13 200 137) 2478899 5500 proof13_13item2181))
    (span_join9 (testY13 200 137) 2484399 2489899 2495399
    (span_checked9 (testY13 200 137) 2484399 5500 proof13_13item2182)
    (span_checked9 (testY13 200 137) 2489899 5500 proof13_13item2183))))))
    (span_join9 (testY13 200 137) 2495399 2561399 2632536
    (span_join9 (testY13 200 137) 2495399 2528399 2561399
    (span_join9 (testY13 200 137) 2495399 2511899 2528399
    (span_join9 (testY13 200 137) 2495399 2500899 2511899
    (span_checked9 (testY13 200 137) 2495399 5500 proof13_13item2184)
    (span_join9 (testY13 200 137) 2500899 2506399 2511899
    (span_checked9 (testY13 200 137) 2500899 5500 proof13_13item2185)
    (span_checked9 (testY13 200 137) 2506399 5500 proof13_13item2186)))
    (span_join9 (testY13 200 137) 2511899 2517399 2528399
    (span_checked9 (testY13 200 137) 2511899 5500 proof13_13item2187)
    (span_join9 (testY13 200 137) 2517399 2522899 2528399
    (span_checked9 (testY13 200 137) 2517399 5500 proof13_13item2188)
    (span_checked9 (testY13 200 137) 2522899 5500 proof13_13item2189))))
    (span_join9 (testY13 200 137) 2528399 2544899 2561399
    (span_join9 (testY13 200 137) 2528399 2533899 2544899
    (span_checked9 (testY13 200 137) 2528399 5500 proof13_13item2190)
    (span_join9 (testY13 200 137) 2533899 2539399 2544899
    (span_checked9 (testY13 200 137) 2533899 5500 proof13_13item2191)
    (span_checked9 (testY13 200 137) 2539399 5500 proof13_13item2192)))
    (span_join9 (testY13 200 137) 2544899 2550399 2561399
    (span_checked9 (testY13 200 137) 2544899 5500 proof13_13item2193)
    (span_join9 (testY13 200 137) 2550399 2555899 2561399
    (span_checked9 (testY13 200 137) 2550399 5500 proof13_13item2194)
    (span_checked9 (testY13 200 137) 2555899 5500 proof13_13item2195)))))
    (span_join9 (testY13 200 137) 2561399 2594399 2632536
    (span_join9 (testY13 200 137) 2561399 2577899 2594399
    (span_join9 (testY13 200 137) 2561399 2566899 2577899
    (span_checked9 (testY13 200 137) 2561399 5500 proof13_13item2196)
    (span_join9 (testY13 200 137) 2566899 2572399 2577899
    (span_checked9 (testY13 200 137) 2566899 5500 proof13_13item2197)
    (span_checked9 (testY13 200 137) 2572399 5500 proof13_13item2198)))
    (span_join9 (testY13 200 137) 2577899 2583399 2594399
    (span_checked9 (testY13 200 137) 2577899 5500 proof13_13item2199)
    (span_join9 (testY13 200 137) 2583399 2588899 2594399
    (span_checked9 (testY13 200 137) 2583399 5500 proof13_13item2200)
    (span_checked9 (testY13 200 137) 2588899 5500 proof13_13item2201))))
    (span_join9 (testY13 200 137) 2594399 2610899 2632536
    (span_join9 (testY13 200 137) 2594399 2599899 2610899
    (span_checked9 (testY13 200 137) 2594399 5500 proof13_13item2202)
    (span_join9 (testY13 200 137) 2599899 2605399 2610899
    (span_checked9 (testY13 200 137) 2599899 5500 proof13_13item2203)
    (span_checked9 (testY13 200 137) 2605399 5500 proof13_13item2204)))
    (span_join9 (testY13 200 137) 2610899 2621899 2632536
    (span_join9 (testY13 200 137) 2610899 2616399 2621899
    (span_checked9 (testY13 200 137) 2610899 5500 proof13_13item2205)
    (span_checked9 (testY13 200 137) 2616399 5500 proof13_13item2206))
    (span_join9 (testY13 200 137) 2621899 2627399 2632536
    (span_checked9 (testY13 200 137) 2621899 5500 proof13_13item2207)
    (span_checked9 (testY13 200 137) 2627399 5137 proof13_13item2208))))))))))))
    (span_join9 (testX13 200) 68 80 89
    (span_checked9 (testX13 200) 68 12 proof13_13item2209)
    (span_checked9 (testX13 200) 80 9 proof13_13item2210)))
    (span_join9 (testX13 200) 89 133 411
    (span_join9 (testX13 200) 89 110 133
    (span_checked9 (testX13 200) 89 21 proof13_13item2211)
    (span_checked9 (testX13 200) 110 23 proof13_13item2212))
    (span_join9 (testX13 200) 133 175 411
    (span_checked9 (testX13 200) 133 42 proof13_13item2213)
    (span_join9 (testX13 200) 175 242 411
    (span_checked9 (testX13 200) 175 67 proof13_13item2214)
    (span_checked9 (testX13 200) 242 169 proof13_13item2215)))))

theorem low13Level165 : Span9 layer13 165 166 :=
  spanLayer13 165 339 (by decide +kernel)
  (span_join9 (testX13 165) 0 68 339
    (span_join9 (testX13 165) 0 55 68
    (span_checked9 (testX13 165) 0 55 proof13_13item2216)
    (span_join9 (testX13 165) 55 56 68
    (spanXofY13 165 55 113 291772 1458564 (by decide +kernel)
  (span_join9 (testY13 165 113) 291772 1006146 1750336
    (span_join9 (testY13 165 113) 291772 632146 1006146
    (span_join9 (testY13 165 113) 291772 445146 632146
    (span_join9 (testY13 165 113) 291772 351646 445146
    (span_join9 (testY13 165 113) 291772 307646 351646
    (span_join9 (testY13 165 113) 291772 292784 307646
    (span_join9 (testY13 165 113) 291772 292130 292784
    (span_join9 (testY13 165 113) 291772 291888 292130
    (span_checked9 (testY13 165 113) 291772 116 proof13_13item2217)
    (span_checked9 (testY13 165 113) 291888 242 proof13_13item2218))
    (span_join9 (testY13 165 113) 292130 292388 292784
    (span_checked9 (testY13 165 113) 292130 258 proof13_13item2219)
    (span_checked9 (testY13 165 113) 292388 396 proof13_13item2220)))
    (span_join9 (testY13 165 113) 292784 296996 307646
    (span_join9 (testY13 165 113) 292784 293761 296996
    (span_checked9 (testY13 165 113) 292784 977 proof13_13item2221)
    (span_checked9 (testY13 165 113) 293761 3235 proof13_13item2222))
    (span_join9 (testY13 165 113) 296996 302246 307646
    (span_checked9 (testY13 165 113) 296996 5250 proof13_13item2223)
    (span_checked9 (testY13 165 113) 302246 5400 proof13_13item2224))))
    (span_join9 (testY13 165 113) 307646 329646 351646
    (span_join9 (testY13 165 113) 307646 318646 329646
    (span_join9 (testY13 165 113) 307646 313146 318646
    (span_checked9 (testY13 165 113) 307646 5500 proof13_13item2225)
    (span_checked9 (testY13 165 113) 313146 5500 proof13_13item2226))
    (span_join9 (testY13 165 113) 318646 324146 329646
    (span_checked9 (testY13 165 113) 318646 5500 proof13_13item2227)
    (span_checked9 (testY13 165 113) 324146 5500 proof13_13item2228)))
    (span_join9 (testY13 165 113) 329646 340646 351646
    (span_join9 (testY13 165 113) 329646 335146 340646
    (span_checked9 (testY13 165 113) 329646 5500 proof13_13item2229)
    (span_checked9 (testY13 165 113) 335146 5500 proof13_13item2230))
    (span_join9 (testY13 165 113) 340646 346146 351646
    (span_checked9 (testY13 165 113) 340646 5500 proof13_13item2231)
    (span_checked9 (testY13 165 113) 346146 5500 proof13_13item2232)))))
    (span_join9 (testY13 165 113) 351646 395646 445146
    (span_join9 (testY13 165 113) 351646 373646 395646
    (span_join9 (testY13 165 113) 351646 362646 373646
    (span_join9 (testY13 165 113) 351646 357146 362646
    (span_checked9 (testY13 165 113) 351646 5500 proof13_13item2233)
    (span_checked9 (testY13 165 113) 357146 5500 proof13_13item2234))
    (span_join9 (testY13 165 113) 362646 368146 373646
    (span_checked9 (testY13 165 113) 362646 5500 proof13_13item2235)
    (span_checked9 (testY13 165 113) 368146 5500 proof13_13item2236)))
    (span_join9 (testY13 165 113) 373646 384646 395646
    (span_join9 (testY13 165 113) 373646 379146 384646
    (span_checked9 (testY13 165 113) 373646 5500 proof13_13item2237)
    (span_checked9 (testY13 165 113) 379146 5500 proof13_13item2238))
    (span_join9 (testY13 165 113) 384646 390146 395646
    (span_checked9 (testY13 165 113) 384646 5500 proof13_13item2239)
    (span_checked9 (testY13 165 113) 390146 5500 proof13_13item2240))))
    (span_join9 (testY13 165 113) 395646 417646 445146
    (span_join9 (testY13 165 113) 395646 406646 417646
    (span_join9 (testY13 165 113) 395646 401146 406646
    (span_checked9 (testY13 165 113) 395646 5500 proof13_13item2241)
    (span_checked9 (testY13 165 113) 401146 5500 proof13_13item2242))
    (span_join9 (testY13 165 113) 406646 412146 417646
    (span_checked9 (testY13 165 113) 406646 5500 proof13_13item2243)
    (span_checked9 (testY13 165 113) 412146 5500 proof13_13item2244)))
    (span_join9 (testY13 165 113) 417646 428646 445146
    (span_join9 (testY13 165 113) 417646 423146 428646
    (span_checked9 (testY13 165 113) 417646 5500 proof13_13item2245)
    (span_checked9 (testY13 165 113) 423146 5500 proof13_13item2246))
    (span_join9 (testY13 165 113) 428646 434146 445146
    (span_checked9 (testY13 165 113) 428646 5500 proof13_13item2247)
    (span_join9 (testY13 165 113) 434146 439646 445146
    (span_checked9 (testY13 165 113) 434146 5500 proof13_13item2248)
    (span_checked9 (testY13 165 113) 439646 5500 proof13_13item2249)))))))
    (span_join9 (testY13 165 113) 445146 538646 632146
    (span_join9 (testY13 165 113) 445146 489146 538646
    (span_join9 (testY13 165 113) 445146 467146 489146
    (span_join9 (testY13 165 113) 445146 456146 467146
    (span_join9 (testY13 165 113) 445146 450646 456146
    (span_checked9 (testY13 165 113) 445146 5500 proof13_13item2250)
    (span_checked9 (testY13 165 113) 450646 5500 proof13_13item2251))
    (span_join9 (testY13 165 113) 456146 461646 467146
    (span_checked9 (testY13 165 113) 456146 5500 proof13_13item2252)
    (span_checked9 (testY13 165 113) 461646 5500 proof13_13item2253)))
    (span_join9 (testY13 165 113) 467146 478146 489146
    (span_join9 (testY13 165 113) 467146 472646 478146
    (span_checked9 (testY13 165 113) 467146 5500 proof13_13item2254)
    (span_checked9 (testY13 165 113) 472646 5500 proof13_13item2255))
    (span_join9 (testY13 165 113) 478146 483646 489146
    (span_checked9 (testY13 165 113) 478146 5500 proof13_13item2256)
    (span_checked9 (testY13 165 113) 483646 5500 proof13_13item2257))))
    (span_join9 (testY13 165 113) 489146 511146 538646
    (span_join9 (testY13 165 113) 489146 500146 511146
    (span_join9 (testY13 165 113) 489146 494646 500146
    (span_checked9 (testY13 165 113) 489146 5500 proof13_13item2258)
    (span_checked9 (testY13 165 113) 494646 5500 proof13_13item2259))
    (span_join9 (testY13 165 113) 500146 505646 511146
    (span_checked9 (testY13 165 113) 500146 5500 proof13_13item2260)
    (span_checked9 (testY13 165 113) 505646 5500 proof13_13item2261)))
    (span_join9 (testY13 165 113) 511146 522146 538646
    (span_join9 (testY13 165 113) 511146 516646 522146
    (span_checked9 (testY13 165 113) 511146 5500 proof13_13item2262)
    (span_checked9 (testY13 165 113) 516646 5500 proof13_13item2263))
    (span_join9 (testY13 165 113) 522146 527646 538646
    (span_checked9 (testY13 165 113) 522146 5500 proof13_13item2264)
    (span_join9 (testY13 165 113) 527646 533146 538646
    (span_checked9 (testY13 165 113) 527646 5500 proof13_13item2265)
    (span_checked9 (testY13 165 113) 533146 5500 proof13_13item2266))))))
    (span_join9 (testY13 165 113) 538646 582646 632146
    (span_join9 (testY13 165 113) 538646 560646 582646
    (span_join9 (testY13 165 113) 538646 549646 560646
    (span_join9 (testY13 165 113) 538646 544146 549646
    (span_checked9 (testY13 165 113) 538646 5500 proof13_13item2267)
    (span_checked9 (testY13 165 113) 544146 5500 proof13_13item2268))
    (span_join9 (testY13 165 113) 549646 555146 560646
    (span_checked9 (testY13 165 113) 549646 5500 proof13_13item2269)
    (span_checked9 (testY13 165 113) 555146 5500 proof13_13item2270)))
    (span_join9 (testY13 165 113) 560646 571646 582646
    (span_join9 (testY13 165 113) 560646 566146 571646
    (span_checked9 (testY13 165 113) 560646 5500 proof13_13item2271)
    (span_checked9 (testY13 165 113) 566146 5500 proof13_13item2272))
    (span_join9 (testY13 165 113) 571646 577146 582646
    (span_checked9 (testY13 165 113) 571646 5500 proof13_13item2273)
    (span_checked9 (testY13 165 113) 577146 5500 proof13_13item2274))))
    (span_join9 (testY13 165 113) 582646 604646 632146
    (span_join9 (testY13 165 113) 582646 593646 604646
    (span_join9 (testY13 165 113) 582646 588146 593646
    (span_checked9 (testY13 165 113) 582646 5500 proof13_13item2275)
    (span_checked9 (testY13 165 113) 588146 5500 proof13_13item2276))
    (span_join9 (testY13 165 113) 593646 599146 604646
    (span_checked9 (testY13 165 113) 593646 5500 proof13_13item2277)
    (span_checked9 (testY13 165 113) 599146 5500 proof13_13item2278)))
    (span_join9 (testY13 165 113) 604646 615646 632146
    (span_join9 (testY13 165 113) 604646 610146 615646
    (span_checked9 (testY13 165 113) 604646 5500 proof13_13item2279)
    (span_checked9 (testY13 165 113) 610146 5500 proof13_13item2280))
    (span_join9 (testY13 165 113) 615646 621146 632146
    (span_checked9 (testY13 165 113) 615646 5500 proof13_13item2281)
    (span_join9 (testY13 165 113) 621146 626646 632146
    (span_checked9 (testY13 165 113) 621146 5500 proof13_13item2282)
    (span_checked9 (testY13 165 113) 626646 5500 proof13_13item2283))))))))
    (span_join9 (testY13 165 113) 632146 819146 1006146
    (span_join9 (testY13 165 113) 632146 725646 819146
    (span_join9 (testY13 165 113) 632146 676146 725646
    (span_join9 (testY13 165 113) 632146 654146 676146
    (span_join9 (testY13 165 113) 632146 643146 654146
    (span_join9 (testY13 165 113) 632146 637646 643146
    (span_checked9 (testY13 165 113) 632146 5500 proof13_13item2284)
    (span_checked9 (testY13 165 113) 637646 5500 proof13_13item2285))
    (span_join9 (testY13 165 113) 643146 648646 654146
    (span_checked9 (testY13 165 113) 643146 5500 proof13_13item2286)
    (span_checked9 (testY13 165 113) 648646 5500 proof13_13item2287)))
    (span_join9 (testY13 165 113) 654146 665146 676146
    (span_join9 (testY13 165 113) 654146 659646 665146
    (span_checked9 (testY13 165 113) 654146 5500 proof13_13item2288)
    (span_checked9 (testY13 165 113) 659646 5500 proof13_13item2289))
    (span_join9 (testY13 165 113) 665146 670646 676146
    (span_checked9 (testY13 165 113) 665146 5500 proof13_13item2290)
    (span_checked9 (testY13 165 113) 670646 5500 proof13_13item2291))))
    (span_join9 (testY13 165 113) 676146 698146 725646
    (span_join9 (testY13 165 113) 676146 687146 698146
    (span_join9 (testY13 165 113) 676146 681646 687146
    (span_checked9 (testY13 165 113) 676146 5500 proof13_13item2292)
    (span_checked9 (testY13 165 113) 681646 5500 proof13_13item2293))
    (span_join9 (testY13 165 113) 687146 692646 698146
    (span_checked9 (testY13 165 113) 687146 5500 proof13_13item2294)
    (span_checked9 (testY13 165 113) 692646 5500 proof13_13item2295)))
    (span_join9 (testY13 165 113) 698146 709146 725646
    (span_join9 (testY13 165 113) 698146 703646 709146
    (span_checked9 (testY13 165 113) 698146 5500 proof13_13item2296)
    (span_checked9 (testY13 165 113) 703646 5500 proof13_13item2297))
    (span_join9 (testY13 165 113) 709146 714646 725646
    (span_checked9 (testY13 165 113) 709146 5500 proof13_13item2298)
    (span_join9 (testY13 165 113) 714646 720146 725646
    (span_checked9 (testY13 165 113) 714646 5500 proof13_13item2299)
    (span_checked9 (testY13 165 113) 720146 5500 proof13_13item2300))))))
    (span_join9 (testY13 165 113) 725646 769646 819146
    (span_join9 (testY13 165 113) 725646 747646 769646
    (span_join9 (testY13 165 113) 725646 736646 747646
    (span_join9 (testY13 165 113) 725646 731146 736646
    (span_checked9 (testY13 165 113) 725646 5500 proof13_13item2301)
    (span_checked9 (testY13 165 113) 731146 5500 proof13_13item2302))
    (span_join9 (testY13 165 113) 736646 742146 747646
    (span_checked9 (testY13 165 113) 736646 5500 proof13_13item2303)
    (span_checked9 (testY13 165 113) 742146 5500 proof13_13item2304)))
    (span_join9 (testY13 165 113) 747646 758646 769646
    (span_join9 (testY13 165 113) 747646 753146 758646
    (span_checked9 (testY13 165 113) 747646 5500 proof13_13item2305)
    (span_checked9 (testY13 165 113) 753146 5500 proof13_13item2306))
    (span_join9 (testY13 165 113) 758646 764146 769646
    (span_checked9 (testY13 165 113) 758646 5500 proof13_13item2307)
    (span_checked9 (testY13 165 113) 764146 5500 proof13_13item2308))))
    (span_join9 (testY13 165 113) 769646 791646 819146
    (span_join9 (testY13 165 113) 769646 780646 791646
    (span_join9 (testY13 165 113) 769646 775146 780646
    (span_checked9 (testY13 165 113) 769646 5500 proof13_13item2309)
    (span_checked9 (testY13 165 113) 775146 5500 proof13_13item2310))
    (span_join9 (testY13 165 113) 780646 786146 791646
    (span_checked9 (testY13 165 113) 780646 5500 proof13_13item2311)
    (span_checked9 (testY13 165 113) 786146 5500 proof13_13item2312)))
    (span_join9 (testY13 165 113) 791646 802646 819146
    (span_join9 (testY13 165 113) 791646 797146 802646
    (span_checked9 (testY13 165 113) 791646 5500 proof13_13item2313)
    (span_checked9 (testY13 165 113) 797146 5500 proof13_13item2314))
    (span_join9 (testY13 165 113) 802646 808146 819146
    (span_checked9 (testY13 165 113) 802646 5500 proof13_13item2315)
    (span_join9 (testY13 165 113) 808146 813646 819146
    (span_checked9 (testY13 165 113) 808146 5500 proof13_13item2316)
    (span_checked9 (testY13 165 113) 813646 5500 proof13_13item2317)))))))
    (span_join9 (testY13 165 113) 819146 912646 1006146
    (span_join9 (testY13 165 113) 819146 863146 912646
    (span_join9 (testY13 165 113) 819146 841146 863146
    (span_join9 (testY13 165 113) 819146 830146 841146
    (span_join9 (testY13 165 113) 819146 824646 830146
    (span_checked9 (testY13 165 113) 819146 5500 proof13_13item2318)
    (span_checked9 (testY13 165 113) 824646 5500 proof13_13item2319))
    (span_join9 (testY13 165 113) 830146 835646 841146
    (span_checked9 (testY13 165 113) 830146 5500 proof13_13item2320)
    (span_checked9 (testY13 165 113) 835646 5500 proof13_13item2321)))
    (span_join9 (testY13 165 113) 841146 852146 863146
    (span_join9 (testY13 165 113) 841146 846646 852146
    (span_checked9 (testY13 165 113) 841146 5500 proof13_13item2322)
    (span_checked9 (testY13 165 113) 846646 5500 proof13_13item2323))
    (span_join9 (testY13 165 113) 852146 857646 863146
    (span_checked9 (testY13 165 113) 852146 5500 proof13_13item2324)
    (span_checked9 (testY13 165 113) 857646 5500 proof13_13item2325))))
    (span_join9 (testY13 165 113) 863146 885146 912646
    (span_join9 (testY13 165 113) 863146 874146 885146
    (span_join9 (testY13 165 113) 863146 868646 874146
    (span_checked9 (testY13 165 113) 863146 5500 proof13_13item2326)
    (span_checked9 (testY13 165 113) 868646 5500 proof13_13item2327))
    (span_join9 (testY13 165 113) 874146 879646 885146
    (span_checked9 (testY13 165 113) 874146 5500 proof13_13item2328)
    (span_checked9 (testY13 165 113) 879646 5500 proof13_13item2329)))
    (span_join9 (testY13 165 113) 885146 896146 912646
    (span_join9 (testY13 165 113) 885146 890646 896146
    (span_checked9 (testY13 165 113) 885146 5500 proof13_13item2330)
    (span_checked9 (testY13 165 113) 890646 5500 proof13_13item2331))
    (span_join9 (testY13 165 113) 896146 901646 912646
    (span_checked9 (testY13 165 113) 896146 5500 proof13_13item2332)
    (span_join9 (testY13 165 113) 901646 907146 912646
    (span_checked9 (testY13 165 113) 901646 5500 proof13_13item2333)
    (span_checked9 (testY13 165 113) 907146 5500 proof13_13item2334))))))
    (span_join9 (testY13 165 113) 912646 956646 1006146
    (span_join9 (testY13 165 113) 912646 934646 956646
    (span_join9 (testY13 165 113) 912646 923646 934646
    (span_join9 (testY13 165 113) 912646 918146 923646
    (span_checked9 (testY13 165 113) 912646 5500 proof13_13item2335)
    (span_checked9 (testY13 165 113) 918146 5500 proof13_13item2336))
    (span_join9 (testY13 165 113) 923646 929146 934646
    (span_checked9 (testY13 165 113) 923646 5500 proof13_13item2337)
    (span_checked9 (testY13 165 113) 929146 5500 proof13_13item2338)))
    (span_join9 (testY13 165 113) 934646 945646 956646
    (span_join9 (testY13 165 113) 934646 940146 945646
    (span_checked9 (testY13 165 113) 934646 5500 proof13_13item2339)
    (span_checked9 (testY13 165 113) 940146 5500 proof13_13item2340))
    (span_join9 (testY13 165 113) 945646 951146 956646
    (span_checked9 (testY13 165 113) 945646 5500 proof13_13item2341)
    (span_checked9 (testY13 165 113) 951146 5500 proof13_13item2342))))
    (span_join9 (testY13 165 113) 956646 978646 1006146
    (span_join9 (testY13 165 113) 956646 967646 978646
    (span_join9 (testY13 165 113) 956646 962146 967646
    (span_checked9 (testY13 165 113) 956646 5500 proof13_13item2343)
    (span_checked9 (testY13 165 113) 962146 5500 proof13_13item2344))
    (span_join9 (testY13 165 113) 967646 973146 978646
    (span_checked9 (testY13 165 113) 967646 5500 proof13_13item2345)
    (span_checked9 (testY13 165 113) 973146 5500 proof13_13item2346)))
    (span_join9 (testY13 165 113) 978646 989646 1006146
    (span_join9 (testY13 165 113) 978646 984146 989646
    (span_checked9 (testY13 165 113) 978646 5500 proof13_13item2347)
    (span_checked9 (testY13 165 113) 984146 5500 proof13_13item2348))
    (span_join9 (testY13 165 113) 989646 995146 1006146
    (span_checked9 (testY13 165 113) 989646 5500 proof13_13item2349)
    (span_join9 (testY13 165 113) 995146 1000646 1006146
    (span_checked9 (testY13 165 113) 995146 5500 proof13_13item2350)
    (span_checked9 (testY13 165 113) 1000646 5500 proof13_13item2351)))))))))
    (span_join9 (testY13 165 113) 1006146 1380146 1750336
    (span_join9 (testY13 165 113) 1006146 1193146 1380146
    (span_join9 (testY13 165 113) 1006146 1099646 1193146
    (span_join9 (testY13 165 113) 1006146 1050146 1099646
    (span_join9 (testY13 165 113) 1006146 1028146 1050146
    (span_join9 (testY13 165 113) 1006146 1017146 1028146
    (span_join9 (testY13 165 113) 1006146 1011646 1017146
    (span_checked9 (testY13 165 113) 1006146 5500 proof13_13item2352)
    (span_checked9 (testY13 165 113) 1011646 5500 proof13_13item2353))
    (span_join9 (testY13 165 113) 1017146 1022646 1028146
    (span_checked9 (testY13 165 113) 1017146 5500 proof13_13item2354)
    (span_checked9 (testY13 165 113) 1022646 5500 proof13_13item2355)))
    (span_join9 (testY13 165 113) 1028146 1039146 1050146
    (span_join9 (testY13 165 113) 1028146 1033646 1039146
    (span_checked9 (testY13 165 113) 1028146 5500 proof13_13item2356)
    (span_checked9 (testY13 165 113) 1033646 5500 proof13_13item2357))
    (span_join9 (testY13 165 113) 1039146 1044646 1050146
    (span_checked9 (testY13 165 113) 1039146 5500 proof13_13item2358)
    (span_checked9 (testY13 165 113) 1044646 5500 proof13_13item2359))))
    (span_join9 (testY13 165 113) 1050146 1072146 1099646
    (span_join9 (testY13 165 113) 1050146 1061146 1072146
    (span_join9 (testY13 165 113) 1050146 1055646 1061146
    (span_checked9 (testY13 165 113) 1050146 5500 proof13_13item2360)
    (span_checked9 (testY13 165 113) 1055646 5500 proof13_13item2361))
    (span_join9 (testY13 165 113) 1061146 1066646 1072146
    (span_checked9 (testY13 165 113) 1061146 5500 proof13_13item2362)
    (span_checked9 (testY13 165 113) 1066646 5500 proof13_13item2363)))
    (span_join9 (testY13 165 113) 1072146 1083146 1099646
    (span_join9 (testY13 165 113) 1072146 1077646 1083146
    (span_checked9 (testY13 165 113) 1072146 5500 proof13_13item2364)
    (span_checked9 (testY13 165 113) 1077646 5500 proof13_13item2365))
    (span_join9 (testY13 165 113) 1083146 1088646 1099646
    (span_checked9 (testY13 165 113) 1083146 5500 proof13_13item2366)
    (span_join9 (testY13 165 113) 1088646 1094146 1099646
    (span_checked9 (testY13 165 113) 1088646 5500 proof13_13item2367)
    (span_checked9 (testY13 165 113) 1094146 5500 proof13_13item2368))))))
    (span_join9 (testY13 165 113) 1099646 1143646 1193146
    (span_join9 (testY13 165 113) 1099646 1121646 1143646
    (span_join9 (testY13 165 113) 1099646 1110646 1121646
    (span_join9 (testY13 165 113) 1099646 1105146 1110646
    (span_checked9 (testY13 165 113) 1099646 5500 proof13_13item2369)
    (span_checked9 (testY13 165 113) 1105146 5500 proof13_13item2370))
    (span_join9 (testY13 165 113) 1110646 1116146 1121646
    (span_checked9 (testY13 165 113) 1110646 5500 proof13_13item2371)
    (span_checked9 (testY13 165 113) 1116146 5500 proof13_13item2372)))
    (span_join9 (testY13 165 113) 1121646 1132646 1143646
    (span_join9 (testY13 165 113) 1121646 1127146 1132646
    (span_checked9 (testY13 165 113) 1121646 5500 proof13_13item2373)
    (span_checked9 (testY13 165 113) 1127146 5500 proof13_13item2374))
    (span_join9 (testY13 165 113) 1132646 1138146 1143646
    (span_checked9 (testY13 165 113) 1132646 5500 proof13_13item2375)
    (span_checked9 (testY13 165 113) 1138146 5500 proof13_13item2376))))
    (span_join9 (testY13 165 113) 1143646 1165646 1193146
    (span_join9 (testY13 165 113) 1143646 1154646 1165646
    (span_join9 (testY13 165 113) 1143646 1149146 1154646
    (span_checked9 (testY13 165 113) 1143646 5500 proof13_13item2377)
    (span_checked9 (testY13 165 113) 1149146 5500 proof13_13item2378))
    (span_join9 (testY13 165 113) 1154646 1160146 1165646
    (span_checked9 (testY13 165 113) 1154646 5500 proof13_13item2379)
    (span_checked9 (testY13 165 113) 1160146 5500 proof13_13item2380)))
    (span_join9 (testY13 165 113) 1165646 1176646 1193146
    (span_join9 (testY13 165 113) 1165646 1171146 1176646
    (span_checked9 (testY13 165 113) 1165646 5500 proof13_13item2381)
    (span_checked9 (testY13 165 113) 1171146 5500 proof13_13item2382))
    (span_join9 (testY13 165 113) 1176646 1182146 1193146
    (span_checked9 (testY13 165 113) 1176646 5500 proof13_13item2383)
    (span_join9 (testY13 165 113) 1182146 1187646 1193146
    (span_checked9 (testY13 165 113) 1182146 5500 proof13_13item2384)
    (span_checked9 (testY13 165 113) 1187646 5500 proof13_13item2385)))))))
    (span_join9 (testY13 165 113) 1193146 1286646 1380146
    (span_join9 (testY13 165 113) 1193146 1237146 1286646
    (span_join9 (testY13 165 113) 1193146 1215146 1237146
    (span_join9 (testY13 165 113) 1193146 1204146 1215146
    (span_join9 (testY13 165 113) 1193146 1198646 1204146
    (span_checked9 (testY13 165 113) 1193146 5500 proof13_13item2386)
    (span_checked9 (testY13 165 113) 1198646 5500 proof13_13item2387))
    (span_join9 (testY13 165 113) 1204146 1209646 1215146
    (span_checked9 (testY13 165 113) 1204146 5500 proof13_13item2388)
    (span_checked9 (testY13 165 113) 1209646 5500 proof13_13item2389)))
    (span_join9 (testY13 165 113) 1215146 1226146 1237146
    (span_join9 (testY13 165 113) 1215146 1220646 1226146
    (span_checked9 (testY13 165 113) 1215146 5500 proof13_13item2390)
    (span_checked9 (testY13 165 113) 1220646 5500 proof13_13item2391))
    (span_join9 (testY13 165 113) 1226146 1231646 1237146
    (span_checked9 (testY13 165 113) 1226146 5500 proof13_13item2392)
    (span_checked9 (testY13 165 113) 1231646 5500 proof13_13item2393))))
    (span_join9 (testY13 165 113) 1237146 1259146 1286646
    (span_join9 (testY13 165 113) 1237146 1248146 1259146
    (span_join9 (testY13 165 113) 1237146 1242646 1248146
    (span_checked9 (testY13 165 113) 1237146 5500 proof13_13item2394)
    (span_checked9 (testY13 165 113) 1242646 5500 proof13_13item2395))
    (span_join9 (testY13 165 113) 1248146 1253646 1259146
    (span_checked9 (testY13 165 113) 1248146 5500 proof13_13item2396)
    (span_checked9 (testY13 165 113) 1253646 5500 proof13_13item2397)))
    (span_join9 (testY13 165 113) 1259146 1270146 1286646
    (span_join9 (testY13 165 113) 1259146 1264646 1270146
    (span_checked9 (testY13 165 113) 1259146 5500 proof13_13item2398)
    (span_checked9 (testY13 165 113) 1264646 5500 proof13_13item2399))
    (span_join9 (testY13 165 113) 1270146 1275646 1286646
    (span_checked9 (testY13 165 113) 1270146 5500 proof13_13item2400)
    (span_join9 (testY13 165 113) 1275646 1281146 1286646
    (span_checked9 (testY13 165 113) 1275646 5500 proof13_13item2401)
    (span_checked9 (testY13 165 113) 1281146 5500 proof13_13item2402))))))
    (span_join9 (testY13 165 113) 1286646 1330646 1380146
    (span_join9 (testY13 165 113) 1286646 1308646 1330646
    (span_join9 (testY13 165 113) 1286646 1297646 1308646
    (span_join9 (testY13 165 113) 1286646 1292146 1297646
    (span_checked9 (testY13 165 113) 1286646 5500 proof13_13item2403)
    (span_checked9 (testY13 165 113) 1292146 5500 proof13_13item2404))
    (span_join9 (testY13 165 113) 1297646 1303146 1308646
    (span_checked9 (testY13 165 113) 1297646 5500 proof13_13item2405)
    (span_checked9 (testY13 165 113) 1303146 5500 proof13_13item2406)))
    (span_join9 (testY13 165 113) 1308646 1319646 1330646
    (span_join9 (testY13 165 113) 1308646 1314146 1319646
    (span_checked9 (testY13 165 113) 1308646 5500 proof13_13item2407)
    (span_checked9 (testY13 165 113) 1314146 5500 proof13_13item2408))
    (span_join9 (testY13 165 113) 1319646 1325146 1330646
    (span_checked9 (testY13 165 113) 1319646 5500 proof13_13item2409)
    (span_checked9 (testY13 165 113) 1325146 5500 proof13_13item2410))))
    (span_join9 (testY13 165 113) 1330646 1352646 1380146
    (span_join9 (testY13 165 113) 1330646 1341646 1352646
    (span_join9 (testY13 165 113) 1330646 1336146 1341646
    (span_checked9 (testY13 165 113) 1330646 5500 proof13_13item2411)
    (span_checked9 (testY13 165 113) 1336146 5500 proof13_13item2412))
    (span_join9 (testY13 165 113) 1341646 1347146 1352646
    (span_checked9 (testY13 165 113) 1341646 5500 proof13_13item2413)
    (span_checked9 (testY13 165 113) 1347146 5500 proof13_13item2414)))
    (span_join9 (testY13 165 113) 1352646 1363646 1380146
    (span_join9 (testY13 165 113) 1352646 1358146 1363646
    (span_checked9 (testY13 165 113) 1352646 5500 proof13_13item2415)
    (span_checked9 (testY13 165 113) 1358146 5500 proof13_13item2416))
    (span_join9 (testY13 165 113) 1363646 1369146 1380146
    (span_checked9 (testY13 165 113) 1363646 5500 proof13_13item2417)
    (span_join9 (testY13 165 113) 1369146 1374646 1380146
    (span_checked9 (testY13 165 113) 1369146 5500 proof13_13item2418)
    (span_checked9 (testY13 165 113) 1374646 5500 proof13_13item2419))))))))
    (span_join9 (testY13 165 113) 1380146 1567146 1750336
    (span_join9 (testY13 165 113) 1380146 1473646 1567146
    (span_join9 (testY13 165 113) 1380146 1424146 1473646
    (span_join9 (testY13 165 113) 1380146 1402146 1424146
    (span_join9 (testY13 165 113) 1380146 1391146 1402146
    (span_join9 (testY13 165 113) 1380146 1385646 1391146
    (span_checked9 (testY13 165 113) 1380146 5500 proof13_13item2420)
    (span_checked9 (testY13 165 113) 1385646 5500 proof13_13item2421))
    (span_join9 (testY13 165 113) 1391146 1396646 1402146
    (span_checked9 (testY13 165 113) 1391146 5500 proof13_13item2422)
    (span_checked9 (testY13 165 113) 1396646 5500 proof13_13item2423)))
    (span_join9 (testY13 165 113) 1402146 1413146 1424146
    (span_join9 (testY13 165 113) 1402146 1407646 1413146
    (span_checked9 (testY13 165 113) 1402146 5500 proof13_13item2424)
    (span_checked9 (testY13 165 113) 1407646 5500 proof13_13item2425))
    (span_join9 (testY13 165 113) 1413146 1418646 1424146
    (span_checked9 (testY13 165 113) 1413146 5500 proof13_13item2426)
    (span_checked9 (testY13 165 113) 1418646 5500 proof13_13item2427))))
    (span_join9 (testY13 165 113) 1424146 1446146 1473646
    (span_join9 (testY13 165 113) 1424146 1435146 1446146
    (span_join9 (testY13 165 113) 1424146 1429646 1435146
    (span_checked9 (testY13 165 113) 1424146 5500 proof13_13item2428)
    (span_checked9 (testY13 165 113) 1429646 5500 proof13_13item2429))
    (span_join9 (testY13 165 113) 1435146 1440646 1446146
    (span_checked9 (testY13 165 113) 1435146 5500 proof13_13item2430)
    (span_checked9 (testY13 165 113) 1440646 5500 proof13_13item2431)))
    (span_join9 (testY13 165 113) 1446146 1457146 1473646
    (span_join9 (testY13 165 113) 1446146 1451646 1457146
    (span_checked9 (testY13 165 113) 1446146 5500 proof13_13item2432)
    (span_checked9 (testY13 165 113) 1451646 5500 proof13_13item2433))
    (span_join9 (testY13 165 113) 1457146 1462646 1473646
    (span_checked9 (testY13 165 113) 1457146 5500 proof13_13item2434)
    (span_join9 (testY13 165 113) 1462646 1468146 1473646
    (span_checked9 (testY13 165 113) 1462646 5500 proof13_13item2435)
    (span_checked9 (testY13 165 113) 1468146 5500 proof13_13item2436))))))
    (span_join9 (testY13 165 113) 1473646 1517646 1567146
    (span_join9 (testY13 165 113) 1473646 1495646 1517646
    (span_join9 (testY13 165 113) 1473646 1484646 1495646
    (span_join9 (testY13 165 113) 1473646 1479146 1484646
    (span_checked9 (testY13 165 113) 1473646 5500 proof13_13item2437)
    (span_checked9 (testY13 165 113) 1479146 5500 proof13_13item2438))
    (span_join9 (testY13 165 113) 1484646 1490146 1495646
    (span_checked9 (testY13 165 113) 1484646 5500 proof13_13item2439)
    (span_checked9 (testY13 165 113) 1490146 5500 proof13_13item2440)))
    (span_join9 (testY13 165 113) 1495646 1506646 1517646
    (span_join9 (testY13 165 113) 1495646 1501146 1506646
    (span_checked9 (testY13 165 113) 1495646 5500 proof13_13item2441)
    (span_checked9 (testY13 165 113) 1501146 5500 proof13_13item2442))
    (span_join9 (testY13 165 113) 1506646 1512146 1517646
    (span_checked9 (testY13 165 113) 1506646 5500 proof13_13item2443)
    (span_checked9 (testY13 165 113) 1512146 5500 proof13_13item2444))))
    (span_join9 (testY13 165 113) 1517646 1539646 1567146
    (span_join9 (testY13 165 113) 1517646 1528646 1539646
    (span_join9 (testY13 165 113) 1517646 1523146 1528646
    (span_checked9 (testY13 165 113) 1517646 5500 proof13_13item2445)
    (span_checked9 (testY13 165 113) 1523146 5500 proof13_13item2446))
    (span_join9 (testY13 165 113) 1528646 1534146 1539646
    (span_checked9 (testY13 165 113) 1528646 5500 proof13_13item2447)
    (span_checked9 (testY13 165 113) 1534146 5500 proof13_13item2448)))
    (span_join9 (testY13 165 113) 1539646 1550646 1567146
    (span_join9 (testY13 165 113) 1539646 1545146 1550646
    (span_checked9 (testY13 165 113) 1539646 5500 proof13_13item2449)
    (span_checked9 (testY13 165 113) 1545146 5500 proof13_13item2450))
    (span_join9 (testY13 165 113) 1550646 1556146 1567146
    (span_checked9 (testY13 165 113) 1550646 5500 proof13_13item2451)
    (span_join9 (testY13 165 113) 1556146 1561646 1567146
    (span_checked9 (testY13 165 113) 1556146 5500 proof13_13item2452)
    (span_checked9 (testY13 165 113) 1561646 5500 proof13_13item2453)))))))
    (span_join9 (testY13 165 113) 1567146 1660646 1750336
    (span_join9 (testY13 165 113) 1567146 1611146 1660646
    (span_join9 (testY13 165 113) 1567146 1589146 1611146
    (span_join9 (testY13 165 113) 1567146 1578146 1589146
    (span_join9 (testY13 165 113) 1567146 1572646 1578146
    (span_checked9 (testY13 165 113) 1567146 5500 proof13_13item2454)
    (span_checked9 (testY13 165 113) 1572646 5500 proof13_13item2455))
    (span_join9 (testY13 165 113) 1578146 1583646 1589146
    (span_checked9 (testY13 165 113) 1578146 5500 proof13_13item2456)
    (span_checked9 (testY13 165 113) 1583646 5500 proof13_13item2457)))
    (span_join9 (testY13 165 113) 1589146 1600146 1611146
    (span_join9 (testY13 165 113) 1589146 1594646 1600146
    (span_checked9 (testY13 165 113) 1589146 5500 proof13_13item2458)
    (span_checked9 (testY13 165 113) 1594646 5500 proof13_13item2459))
    (span_join9 (testY13 165 113) 1600146 1605646 1611146
    (span_checked9 (testY13 165 113) 1600146 5500 proof13_13item2460)
    (span_checked9 (testY13 165 113) 1605646 5500 proof13_13item2461))))
    (span_join9 (testY13 165 113) 1611146 1633146 1660646
    (span_join9 (testY13 165 113) 1611146 1622146 1633146
    (span_join9 (testY13 165 113) 1611146 1616646 1622146
    (span_checked9 (testY13 165 113) 1611146 5500 proof13_13item2462)
    (span_checked9 (testY13 165 113) 1616646 5500 proof13_13item2463))
    (span_join9 (testY13 165 113) 1622146 1627646 1633146
    (span_checked9 (testY13 165 113) 1622146 5500 proof13_13item2464)
    (span_checked9 (testY13 165 113) 1627646 5500 proof13_13item2465)))
    (span_join9 (testY13 165 113) 1633146 1644146 1660646
    (span_join9 (testY13 165 113) 1633146 1638646 1644146
    (span_checked9 (testY13 165 113) 1633146 5500 proof13_13item2466)
    (span_checked9 (testY13 165 113) 1638646 5500 proof13_13item2467))
    (span_join9 (testY13 165 113) 1644146 1649646 1660646
    (span_checked9 (testY13 165 113) 1644146 5500 proof13_13item2468)
    (span_join9 (testY13 165 113) 1649646 1655146 1660646
    (span_checked9 (testY13 165 113) 1649646 5500 proof13_13item2469)
    (span_checked9 (testY13 165 113) 1655146 5500 proof13_13item2470))))))
    (span_join9 (testY13 165 113) 1660646 1704646 1750336
    (span_join9 (testY13 165 113) 1660646 1682646 1704646
    (span_join9 (testY13 165 113) 1660646 1671646 1682646
    (span_join9 (testY13 165 113) 1660646 1666146 1671646
    (span_checked9 (testY13 165 113) 1660646 5500 proof13_13item2471)
    (span_checked9 (testY13 165 113) 1666146 5500 proof13_13item2472))
    (span_join9 (testY13 165 113) 1671646 1677146 1682646
    (span_checked9 (testY13 165 113) 1671646 5500 proof13_13item2473)
    (span_checked9 (testY13 165 113) 1677146 5500 proof13_13item2474)))
    (span_join9 (testY13 165 113) 1682646 1693646 1704646
    (span_join9 (testY13 165 113) 1682646 1688146 1693646
    (span_checked9 (testY13 165 113) 1682646 5500 proof13_13item2475)
    (span_checked9 (testY13 165 113) 1688146 5500 proof13_13item2476))
    (span_join9 (testY13 165 113) 1693646 1699146 1704646
    (span_checked9 (testY13 165 113) 1693646 5500 proof13_13item2477)
    (span_checked9 (testY13 165 113) 1699146 5500 proof13_13item2478))))
    (span_join9 (testY13 165 113) 1704646 1726646 1750336
    (span_join9 (testY13 165 113) 1704646 1715646 1726646
    (span_join9 (testY13 165 113) 1704646 1710146 1715646
    (span_checked9 (testY13 165 113) 1704646 5500 proof13_13item2479)
    (span_checked9 (testY13 165 113) 1710146 5500 proof13_13item2480))
    (span_join9 (testY13 165 113) 1715646 1721146 1726646
    (span_checked9 (testY13 165 113) 1715646 5500 proof13_13item2481)
    (span_checked9 (testY13 165 113) 1721146 5500 proof13_13item2482)))
    (span_join9 (testY13 165 113) 1726646 1737646 1750336
    (span_join9 (testY13 165 113) 1726646 1732146 1737646
    (span_checked9 (testY13 165 113) 1726646 5500 proof13_13item2483)
    (span_checked9 (testY13 165 113) 1732146 5500 proof13_13item2484))
    (span_join9 (testY13 165 113) 1737646 1743146 1750336
    (span_checked9 (testY13 165 113) 1737646 5500 proof13_13item2485)
    (span_join9 (testY13 165 113) 1743146 1748646 1750336
    (span_checked9 (testY13 165 113) 1743146 5500 proof13_13item2486)
    (span_checked9 (testY13 165 113) 1748646 1690 proof13_13item2487)))))))))))
    (span_checked9 (testX13 165) 56 12 proof13_13item2488)))
    (span_join9 (testX13 165) 68 118 339
    (span_join9 (testX13 165) 68 85 118
    (span_checked9 (testX13 165) 68 17 proof13_13item2489)
    (span_checked9 (testX13 165) 85 33 proof13_13item2490))
    (span_join9 (testX13 165) 118 197 339
    (span_checked9 (testX13 165) 118 79 proof13_13item2491)
    (span_checked9 (testX13 165) 197 142 proof13_13item2492))))

theorem low13Level13 : Span9 layer13 13 14 :=
  spanLayer13 13 26 (by decide +kernel)
  (span_checked9 (testX13 13) 0 26 proof13_13item2493)

theorem low13Level14 : Span9 layer13 14 15 :=
  spanLayer13 14 28 (by decide +kernel)
  (span_checked9 (testX13 14) 0 28 proof13_13item2494)

theorem low13Level15 : Span9 layer13 15 16 :=
  spanLayer13 15 30 (by decide +kernel)
  (span_checked9 (testX13 15) 0 30 proof13_13item2495)

theorem low13Level16 : Span9 layer13 16 17 :=
  spanLayer13 16 32 (by decide +kernel)
  (span_checked9 (testX13 16) 0 32 proof13_13item2496)

theorem low13Level17 : Span9 layer13 17 18 :=
  spanLayer13 17 34 (by decide +kernel)
  (span_checked9 (testX13 17) 0 34 proof13_13item2497)

theorem low13Level18 : Span9 layer13 18 19 :=
  spanLayer13 18 37 (by decide +kernel)
  (span_join9 (testX13 18) 0 8 37
    (span_checked9 (testX13 18) 0 8 proof13_13item2498)
    (span_checked9 (testX13 18) 8 29 proof13_13item2499))

theorem low13Level19 : Span9 layer13 19 20 :=
  spanLayer13 19 39 (by decide +kernel)
  (span_join9 (testX13 19) 0 5 39
    (span_checked9 (testX13 19) 0 5 proof13_13item2500)
    (span_join9 (testX13 19) 5 6 39
    (spanXofY13 19 5 13 419 2095 (by decide +kernel)
  (span_join9 (testY13 19 13) 419 506 2514
    (span_join9 (testY13 19 13) 419 429 506
    (span_join9 (testY13 19 13) 419 427 429
    (span_join9 (testY13 19 13) 419 426 427
    (span_checked9 (testY13 19 13) 419 7 proof13_13item2501)
    (spanYofT13 19 13 426 853 12446 37260 (by decide +kernel)
  sweepPrefix13_19_13_853_12446))
    (span_join9 (testY13 19 13) 427 428 429
    (span_checked9 (testY13 19 13) 427 1 proof13_13item2502)
    (spanYofT13 19 13 428 857 9783 29287 (by decide +kernel)
  sweepPrefix13_19_13_857_9783)))
    (span_join9 (testY13 19 13) 429 468 506
    (span_join9 (testY13 19 13) 429 440 468
    (span_checked9 (testY13 19 13) 429 11 proof13_13item2503)
    (span_checked9 (testY13 19 13) 440 28 proof13_13item2504))
    (span_join9 (testY13 19 13) 468 476 506
    (span_checked9 (testY13 19 13) 468 8 proof13_13item2505)
    (span_checked9 (testY13 19 13) 476 30 proof13_13item2506))))
    (span_join9 (testY13 19 13) 506 776 2514
    (span_join9 (testY13 19 13) 506 596 776
    (span_join9 (testY13 19 13) 506 546 596
    (span_checked9 (testY13 19 13) 506 40 proof13_13item2507)
    (span_checked9 (testY13 19 13) 546 50 proof13_13item2508))
    (span_join9 (testY13 19 13) 596 650 776
    (span_checked9 (testY13 19 13) 596 54 proof13_13item2509)
    (span_checked9 (testY13 19 13) 650 126 proof13_13item2510)))
    (span_join9 (testY13 19 13) 776 1008 2514
    (span_join9 (testY13 19 13) 776 870 1008
    (span_checked9 (testY13 19 13) 776 94 proof13_13item2511)
    (span_checked9 (testY13 19 13) 870 138 proof13_13item2512))
    (span_join9 (testY13 19 13) 1008 1196 2514
    (span_checked9 (testY13 19 13) 1008 188 proof13_13item2513)
    (span_checked9 (testY13 19 13) 1196 1318 proof13_13item2514))))))
    (span_checked9 (testX13 19) 6 33 proof13_13item2515)))

theorem low13Level20 : Span9 layer13 20 21 :=
  spanLayer13 20 41 (by decide +kernel)
  (span_checked9 (testX13 20) 0 41 proof13_13item2516)

theorem low13Level21 : Span9 layer13 21 22 :=
  spanLayer13 21 43 (by decide +kernel)
  (span_checked9 (testX13 21) 0 43 proof13_13item2517)

theorem low13Level22 : Span9 layer13 22 23 :=
  spanLayer13 22 45 (by decide +kernel)
  (span_checked9 (testX13 22) 0 45 proof13_13item2518)

theorem low13Level23 : Span9 layer13 23 24 :=
  spanLayer13 23 47 (by decide +kernel)
  (span_join9 (testX13 23) 0 10 47
    (span_checked9 (testX13 23) 0 10 proof13_13item2519)
    (span_checked9 (testX13 23) 10 37 proof13_13item2520))

theorem low13Level24 : Span9 layer13 24 25 :=
  spanLayer13 24 49 (by decide +kernel)
  (span_join9 (testX13 24) 0 8 49
    (span_join9 (testX13 24) 0 7 8
    (span_checked9 (testX13 24) 0 7 proof13_13item2521)
    (spanXofY13 24 7 17 143 715 (by decide +kernel)
  (span_join9 (testY13 24 17) 143 204 858
    (span_checked9 (testY13 24 17) 143 61 proof13_13item2522)
    (span_checked9 (testY13 24 17) 204 654 proof13_13item2523))))
    (span_join9 (testX13 24) 8 10 49
    (span_checked9 (testX13 24) 8 2 proof13_13item2524)
    (span_join9 (testX13 24) 10 11 49
    (spanXofY13 24 10 23 20 105 (by decide +kernel)
  (span_join9 (testY13 24 23) 20 21 125
    (spanYofT13 24 23 20 41 10025 30025 (by decide +kernel)
  sweepPrefix13_24_23_41_10025)
    (span_checked9 (testY13 24 23) 21 104 proof13_13item2525)))
    (span_checked9 (testX13 24) 11 38 proof13_13item2526))))

theorem low13Level25 : Span9 layer13 25 26 :=
  spanLayer13 25 51 (by decide +kernel)
  (span_join9 (testX13 25) 0 7 51
    (span_checked9 (testX13 25) 0 7 proof13_13item2527)
    (span_join9 (testX13 25) 7 8 51
    (spanXofY13 25 7 17 3829 19122 (by decide +kernel)
  (span_join9 (testY13 25 17) 3829 5839 22951
    (span_join9 (testY13 25 17) 3829 4717 5839
    (span_join9 (testY13 25 17) 3829 4260 4717
    (span_join9 (testY13 25 17) 3829 4034 4260
    (span_join9 (testY13 25 17) 3829 3915 4034
    (span_join9 (testY13 25 17) 3829 3876 3915
    (span_join9 (testY13 25 17) 3829 3837 3876
    (span_join9 (testY13 25 17) 3829 3835 3837
    (span_join9 (testY13 25 17) 3829 3834 3835
    (span_checked9 (testY13 25 17) 3829 5 proof13_13item2528)
    (spanYofT13 25 17 3834 7669 1421630 4258185 (by decide +kernel)
  sweepPrefix13_25_17_7669_1421630))
    (span_join9 (testY13 25 17) 3835 3836 3837
    (span_checked9 (testY13 25 17) 3835 1 proof13_13item2529)
    (spanYofT13 25 17 3836 7673 1025321 3071127 (by decide +kernel)
  sweepPrefix13_25_17_7673_1025321)))
    (span_join9 (testY13 25 17) 3837 3841 3876
    (span_join9 (testY13 25 17) 3837 3840 3841
    (span_checked9 (testY13 25 17) 3837 3 proof13_13item2530)
    (spanYofT13 25 17 3840 7681 658663 1972881 (by decide +kernel)
  sweepPrefix13_25_17_7681_658663))
    (span_join9 (testY13 25 17) 3841 3858 3876
    (span_checked9 (testY13 25 17) 3841 17 proof13_13item2531)
    (span_join9 (testY13 25 17) 3858 3859 3876
    (spanYofT13 25 17 3858 7717 253328 758789 (by decide +kernel)
  sweepPrefix13_25_17_7717_253328)
    (span_checked9 (testY13 25 17) 3859 17 proof13_13item2532)))))
    (span_join9 (testY13 25 17) 3876 3896 3915
    (span_join9 (testY13 25 17) 3876 3878 3896
    (span_join9 (testY13 25 17) 3876 3877 3878
    (spanYofT13 25 17 3876 7753 157378 471393 (by decide +kernel)
  sweepPrefix13_25_17_7753_157378)
    (span_checked9 (testY13 25 17) 3877 1 proof13_13item2533))
    (span_join9 (testY13 25 17) 3878 3879 3896
    (spanYofT13 25 17 3878 7757 151054 452450 (by decide +kernel)
  sweepPrefix13_25_17_7757_151054)
    (span_checked9 (testY13 25 17) 3879 17 proof13_13item2534)))
    (span_join9 (testY13 25 17) 3896 3908 3915
    (span_join9 (testY13 25 17) 3896 3897 3908
    (spanYofT13 25 17 3896 7793 111085 332732 (by decide +kernel)
  sweepPrefix13_25_17_7793_111085)
    (span_checked9 (testY13 25 17) 3897 11 proof13_13item2535))
    (span_join9 (testY13 25 17) 3908 3909 3915
    (spanYofT13 25 17 3908 7817 94537 283164 (by decide +kernel)
  sweepPrefix13_25_17_7817_94537)
    (span_join9 (testY13 25 17) 3909 3914 3915
    (span_checked9 (testY13 25 17) 3909 5 proof13_13item2536)
    (spanYofT13 25 17 3914 7829 88011 263620 (by decide +kernel)
  sweepPrefix13_25_17_7829_88011))))))
    (span_join9 (testY13 25 17) 3915 3966 4034
    (span_join9 (testY13 25 17) 3915 3937 3966
    (span_join9 (testY13 25 17) 3915 3921 3937
    (span_join9 (testY13 25 17) 3915 3920 3921
    (span_checked9 (testY13 25 17) 3915 5 proof13_13item2537)
    (spanYofT13 25 17 3920 7841 82345 246647 (by decide +kernel)
  sweepPrefix13_25_17_7841_82345))
    (span_join9 (testY13 25 17) 3921 3936 3937
    (span_checked9 (testY13 25 17) 3921 15 proof13_13item2538)
    (spanYofT13 25 17 3936 7873 70337 210678 (by decide +kernel)
  sweepPrefix13_25_17_7873_70337)))
    (span_join9 (testY13 25 17) 3937 3939 3966
    (span_join9 (testY13 25 17) 3937 3938 3939
    (span_checked9 (testY13 25 17) 3937 1 proof13_13item2539)
    (spanYofT13 25 17 3938 7877 69083 206923 (by decide +kernel)
  sweepPrefix13_25_17_7877_69083))
    (span_join9 (testY13 25 17) 3939 3950 3966
    (span_checked9 (testY13 25 17) 3939 11 proof13_13item2540)
    (span_join9 (testY13 25 17) 3950 3951 3966
    (spanYofT13 25 17 3950 7901 62431 186998 (by decide +kernel)
  sweepPrefix13_25_17_7901_62431)
    (span_checked9 (testY13 25 17) 3951 15 proof13_13item2541)))))
    (span_join9 (testY13 25 17) 3966 4005 4034
    (span_join9 (testY13 25 17) 3966 3974 4005
    (span_join9 (testY13 25 17) 3966 3967 3974
    (spanYofT13 25 17 3966 7933 55372 165854 (by decide +kernel)
  sweepPrefix13_25_17_7933_55372)
    (span_checked9 (testY13 25 17) 3967 7 proof13_13item2542))
    (span_join9 (testY13 25 17) 3974 3975 4005
    (spanYofT13 25 17 3974 7949 52426 157030 (by decide +kernel)
  sweepPrefix13_25_17_7949_52426)
    (span_join9 (testY13 25 17) 3975 4004 4005
    (span_checked9 (testY13 25 17) 3975 29 proof13_13item2543)
    (spanYofT13 25 17 4004 8009 43775 131118 (by decide +kernel)
  sweepPrefix13_25_17_8009_43775))))
    (span_join9 (testY13 25 17) 4005 4009 4034
    (span_join9 (testY13 25 17) 4005 4008 4009
    (span_checked9 (testY13 25 17) 4005 3 proof13_13item2544)
    (spanYofT13 25 17 4008 8017 42840 128319 (by decide +kernel)
  sweepPrefix13_25_17_8017_42840))
    (span_join9 (testY13 25 17) 4009 4026 4034
    (span_checked9 (testY13 25 17) 4009 17 proof13_13item2545)
    (span_join9 (testY13 25 17) 4026 4027 4034
    (spanYofT13 25 17 4026 8053 39104 117128 (by decide +kernel)
  sweepPrefix13_25_17_8053_39104)
    (span_checked9 (testY13 25 17) 4027 7 proof13_13item2546)))))))
    (span_join9 (testY13 25 17) 4034 4135 4260
    (span_join9 (testY13 25 17) 4034 4051 4135
    (span_join9 (testY13 25 17) 4034 4044 4051
    (span_join9 (testY13 25 17) 4034 4040 4044
    (span_join9 (testY13 25 17) 4034 4035 4040
    (spanYofT13 25 17 4034 8069 37654 112784 (by decide +kernel)
  sweepPrefix13_25_17_8069_37654)
    (span_checked9 (testY13 25 17) 4035 5 proof13_13item2547))
    (span_join9 (testY13 25 17) 4040 4041 4044
    (spanYofT13 25 17 4040 8081 36638 109743 (by decide +kernel)
  sweepPrefix13_25_17_8081_36638)
    (span_checked9 (testY13 25 17) 4041 3 proof13_13item2548)))
    (span_join9 (testY13 25 17) 4044 4046 4051
    (span_join9 (testY13 25 17) 4044 4045 4046
    (spanYofT13 25 17 4044 8089 35993 107809 (by decide +kernel)
  sweepPrefix13_25_17_8089_35993)
    (span_checked9 (testY13 25 17) 4045 1 proof13_13item2549))
    (span_join9 (testY13 25 17) 4046 4047 4051
    (spanYofT13 25 17 4046 8093 35679 106869 (by decide +kernel)
  sweepPrefix13_25_17_8093_35679)
    (span_join9 (testY13 25 17) 4047 4050 4051
    (span_checked9 (testY13 25 17) 4047 3 proof13_13item2550)
    (spanYofT13 25 17 4050 8101 35068 105040 (by decide +kernel)
  sweepPrefix13_25_17_8101_35068)))))
    (span_join9 (testY13 25 17) 4051 4116 4135
    (span_join9 (testY13 25 17) 4051 4105 4116
    (span_join9 (testY13 25 17) 4051 4104 4105
    (span_checked9 (testY13 25 17) 4051 53 proof13_13item2551)
    (spanYofT13 25 17 4104 8209 28562 85552 (by decide +kernel)
  sweepPrefix13_25_17_8209_28562))
    (span_join9 (testY13 25 17) 4105 4110 4116
    (span_checked9 (testY13 25 17) 4105 5 proof13_13item2552)
    (span_join9 (testY13 25 17) 4110 4111 4116
    (spanYofT13 25 17 4110 8221 27994 83848 (by decide +kernel)
  sweepPrefix13_25_17_8221_27994)
    (span_checked9 (testY13 25 17) 4111 5 proof13_13item2553))))
    (span_join9 (testY13 25 17) 4116 4118 4135
    (span_join9 (testY13 25 17) 4116 4117 4118
    (spanYofT13 25 17 4116 8233 27449 82216 (by decide +kernel)
  sweepPrefix13_25_17_8233_27449)
    (span_checked9 (testY13 25 17) 4117 1 proof13_13item2554))
    (span_join9 (testY13 25 17) 4118 4119 4135
    (spanYofT13 25 17 4118 8237 27272 81688 (by decide +kernel)
  sweepPrefix13_25_17_8237_27272)
    (span_join9 (testY13 25 17) 4119 4134 4135
    (span_checked9 (testY13 25 17) 4119 15 proof13_13item2555)
    (spanYofT13 25 17 4134 8269 25943 77705 (by decide +kernel)
  sweepPrefix13_25_17_8269_25943))))))
    (span_join9 (testY13 25 17) 4135 4188 4260
    (span_join9 (testY13 25 17) 4135 4159 4188
    (span_join9 (testY13 25 17) 4135 4149 4159
    (span_join9 (testY13 25 17) 4135 4148 4149
    (span_checked9 (testY13 25 17) 4135 13 proof13_13item2556)
    (spanYofT13 25 17 4148 8297 24889 74548 (by decide +kernel)
  sweepPrefix13_25_17_8297_24889))
    (span_join9 (testY13 25 17) 4149 4158 4159
    (span_checked9 (testY13 25 17) 4149 9 proof13_13item2557)
    (spanYofT13 25 17 4158 8317 24191 72458 (by decide +kernel)
  sweepPrefix13_25_17_8317_24191)))
    (span_join9 (testY13 25 17) 4159 4177 4188
    (span_join9 (testY13 25 17) 4159 4176 4177
    (span_checked9 (testY13 25 17) 4159 17 proof13_13item2558)
    (spanYofT13 25 17 4176 8353 23036 68998 (by decide +kernel)
  sweepPrefix13_25_17_8353_23036))
    (span_join9 (testY13 25 17) 4177 4184 4188
    (span_checked9 (testY13 25 17) 4177 7 proof13_13item2559)
    (span_join9 (testY13 25 17) 4184 4185 4188
    (spanYofT13 25 17 4184 8369 22560 67573 (by decide +kernel)
  sweepPrefix13_25_17_8369_22560)
    (span_checked9 (testY13 25 17) 4185 3 proof13_13item2560)))))
    (span_join9 (testY13 25 17) 4188 4215 4260
    (span_join9 (testY13 25 17) 4188 4194 4215
    (span_join9 (testY13 25 17) 4188 4189 4194
    (spanYofT13 25 17 4188 8377 22330 66885 (by decide +kernel)
  sweepPrefix13_25_17_8377_22330)
    (span_checked9 (testY13 25 17) 4189 5 proof13_13item2561))
    (span_join9 (testY13 25 17) 4194 4195 4215
    (spanYofT13 25 17 4194 8389 21995 65880 (by decide +kernel)
  sweepPrefix13_25_17_8389_21995)
    (span_join9 (testY13 25 17) 4195 4214 4215
    (span_checked9 (testY13 25 17) 4195 19 proof13_13item2562)
    (spanYofT13 25 17 4214 8429 20952 62757 (by decide +kernel)
  sweepPrefix13_25_17_8429_20952))))
    (span_join9 (testY13 25 17) 4215 4231 4260
    (span_join9 (testY13 25 17) 4215 4230 4231
    (span_checked9 (testY13 25 17) 4215 15 proof13_13item2563)
    (spanYofT13 25 17 4230 8461 20193 60482 (by decide +kernel)
  sweepPrefix13_25_17_8461_20193))
    (span_join9 (testY13 25 17) 4231 4250 4260
    (span_checked9 (testY13 25 17) 4231 19 proof13_13item2564)
    (span_join9 (testY13 25 17) 4250 4251 4260
    (spanYofT13 25 17 4250 8501 19325 57883 (by decide +kernel)
  sweepPrefix13_25_17_8501_19325)
    (span_checked9 (testY13 25 17) 4251 9 proof13_13item2565))))))))
    (span_join9 (testY13 25 17) 4260 4467 4717
    (span_join9 (testY13 25 17) 4260 4356 4467
    (span_join9 (testY13 25 17) 4260 4315 4356
    (span_join9 (testY13 25 17) 4260 4286 4315
    (span_join9 (testY13 25 17) 4260 4268 4286
    (span_join9 (testY13 25 17) 4260 4261 4268
    (spanYofT13 25 17 4260 8521 18921 56673 (by decide +kernel)
  sweepPrefix13_25_17_8521_18921)
    (span_checked9 (testY13 25 17) 4261 7 proof13_13item2566))
    (span_join9 (testY13 25 17) 4268 4269 4286
    (spanYofT13 25 17 4268 8537 18611 55746 (by decide +kernel)
  sweepPrefix13_25_17_8537_18611)
    (span_checked9 (testY13 25 17) 4269 17 proof13_13item2567)))
    (span_join9 (testY13 25 17) 4286 4298 4315
    (span_join9 (testY13 25 17) 4286 4287 4298
    (spanYofT13 25 17 4286 8573 17954 53776 (by decide +kernel)
  sweepPrefix13_25_17_8573_17954)
    (span_checked9 (testY13 25 17) 4287 11 proof13_13item2568))
    (span_join9 (testY13 25 17) 4298 4299 4315
    (spanYofT13 25 17 4298 8597 17544 52547 (by decide +kernel)
  sweepPrefix13_25_17_8597_17544)
    (span_join9 (testY13 25 17) 4299 4314 4315
    (span_checked9 (testY13 25 17) 4299 15 proof13_13item2569)
    (spanYofT13 25 17 4314 8629 17028 51004 (by decide +kernel)
  sweepPrefix13_25_17_8629_17028)))))
    (span_join9 (testY13 25 17) 4315 4335 4356
    (span_join9 (testY13 25 17) 4315 4321 4335
    (span_join9 (testY13 25 17) 4315 4320 4321
    (span_checked9 (testY13 25 17) 4315 5 proof13_13item2570)
    (spanYofT13 25 17 4320 8641 16843 50451 (by decide +kernel)
  sweepPrefix13_25_17_8641_16843))
    (span_join9 (testY13 25 17) 4321 4334 4335
    (span_checked9 (testY13 25 17) 4321 13 proof13_13item2571)
    (spanYofT13 25 17 4334 8669 16430 49212 (by decide +kernel)
  sweepPrefix13_25_17_8669_16430)))
    (span_join9 (testY13 25 17) 4335 4339 4356
    (span_join9 (testY13 25 17) 4335 4338 4339
    (span_checked9 (testY13 25 17) 4335 3 proof13_13item2572)
    (spanYofT13 25 17 4338 8677 16316 48870 (by decide +kernel)
  sweepPrefix13_25_17_8677_16316))
    (span_join9 (testY13 25 17) 4339 4340 4356
    (span_checked9 (testY13 25 17) 4339 1 proof13_13item2573)
    (span_join9 (testY13 25 17) 4340 4341 4356
    (spanYofT13 25 17 4340 8681 16259 48702 (by decide +kernel)
  sweepPrefix13_25_17_8681_16259)
    (span_checked9 (testY13 25 17) 4341 15 proof13_13item2574))))))
    (span_join9 (testY13 25 17) 4356 4381 4467
    (span_join9 (testY13 25 17) 4356 4370 4381
    (span_join9 (testY13 25 17) 4356 4368 4370
    (span_join9 (testY13 25 17) 4356 4357 4368
    (spanYofT13 25 17 4356 8713 15824 47397 (by decide +kernel)
  sweepPrefix13_25_17_8713_15824)
    (span_checked9 (testY13 25 17) 4357 11 proof13_13item2575))
    (span_join9 (testY13 25 17) 4368 4369 4370
    (spanYofT13 25 17 4368 8737 15514 46471 (by decide +kernel)
  sweepPrefix13_25_17_8737_15514)
    (span_checked9 (testY13 25 17) 4369 1 proof13_13item2576)))
    (span_join9 (testY13 25 17) 4370 4376 4381
    (span_join9 (testY13 25 17) 4370 4371 4376
    (spanYofT13 25 17 4370 8741 15464 46320 (by decide +kernel)
  sweepPrefix13_25_17_8741_15464)
    (span_checked9 (testY13 25 17) 4371 5 proof13_13item2577))
    (span_join9 (testY13 25 17) 4376 4377 4381
    (spanYofT13 25 17 4376 8753 15316 45874 (by decide +kernel)
  sweepPrefix13_25_17_8753_15316)
    (span_join9 (testY13 25 17) 4377 4380 4381
    (span_checked9 (testY13 25 17) 4377 3 proof13_13item2578)
    (spanYofT13 25 17 4380 8761 15218 45584 (by decide +kernel)
  sweepPrefix13_25_17_8761_15218)))))
    (span_join9 (testY13 25 17) 4381 4446 4467
    (span_join9 (testY13 25 17) 4381 4419 4446
    (span_join9 (testY13 25 17) 4381 4418 4419
    (span_checked9 (testY13 25 17) 4381 37 proof13_13item2579)
    (spanYofT13 25 17 4418 8837 14360 43014 (by decide +kernel)
  sweepPrefix13_25_17_8837_14360))
    (span_join9 (testY13 25 17) 4419 4424 4446
    (span_checked9 (testY13 25 17) 4419 5 proof13_13item2580)
    (span_join9 (testY13 25 17) 4424 4425 4446
    (spanYofT13 25 17 4424 8849 14235 42637 (by decide +kernel)
  sweepPrefix13_25_17_8849_14235)
    (span_checked9 (testY13 25 17) 4425 21 proof13_13item2581))))
    (span_join9 (testY13 25 17) 4446 4464 4467
    (span_join9 (testY13 25 17) 4446 4447 4464
    (spanYofT13 25 17 4446 8893 13796 41322 (by decide +kernel)
  sweepPrefix13_25_17_8893_13796)
    (span_checked9 (testY13 25 17) 4447 17 proof13_13item2582))
    (span_join9 (testY13 25 17) 4464 4465 4467
    (spanYofT13 25 17 4464 8929 13459 40313 (by decide +kernel)
  sweepPrefix13_25_17_8929_13459)
    (span_join9 (testY13 25 17) 4465 4466 4467
    (span_checked9 (testY13 25 17) 4465 1 proof13_13item2583)
    (spanYofT13 25 17 4466 8933 13423 40205 (by decide +kernel)
  sweepPrefix13_25_17_8933_13423)))))))
    (span_join9 (testY13 25 17) 4467 4590 4717
    (span_join9 (testY13 25 17) 4467 4554 4590
    (span_join9 (testY13 25 17) 4467 4485 4554
    (span_join9 (testY13 25 17) 4467 4471 4485
    (span_join9 (testY13 25 17) 4467 4470 4471
    (span_checked9 (testY13 25 17) 4467 3 proof13_13item2584)
    (spanYofT13 25 17 4470 8941 13351 39990 (by decide +kernel)
  sweepPrefix13_25_17_8941_13351))
    (span_join9 (testY13 25 17) 4471 4484 4485
    (span_checked9 (testY13 25 17) 4471 13 proof13_13item2585)
    (spanYofT13 25 17 4484 8969 13107 39258 (by decide +kernel)
  sweepPrefix13_25_17_8969_13107)))
    (span_join9 (testY13 25 17) 4485 4507 4554
    (span_join9 (testY13 25 17) 4485 4506 4507
    (span_checked9 (testY13 25 17) 4485 21 proof13_13item2586)
    (spanYofT13 25 17 4506 9013 12743 38169 (by decide +kernel)
  sweepPrefix13_25_17_9013_12743))
    (span_join9 (testY13 25 17) 4507 4524 4554
    (span_checked9 (testY13 25 17) 4507 17 proof13_13item2587)
    (span_join9 (testY13 25 17) 4524 4525 4554
    (spanYofT13 25 17 4524 9049 12463 37329 (by decide +kernel)
  sweepPrefix13_25_17_9049_12463)
    (span_checked9 (testY13 25 17) 4525 29 proof13_13item2588)))))
    (span_join9 (testY13 25 17) 4554 4569 4590
    (span_join9 (testY13 25 17) 4554 4566 4569
    (span_join9 (testY13 25 17) 4554 4555 4566
    (spanYofT13 25 17 4554 9109 12026 36022 (by decide +kernel)
  sweepPrefix13_25_17_9109_12026)
    (span_checked9 (testY13 25 17) 4555 11 proof13_13item2589))
    (span_join9 (testY13 25 17) 4566 4567 4569
    (spanYofT13 25 17 4566 9133 11862 35529 (by decide +kernel)
  sweepPrefix13_25_17_9133_11862)
    (span_join9 (testY13 25 17) 4567 4568 4569
    (span_checked9 (testY13 25 17) 4567 1 proof13_13item2590)
    (spanYofT13 25 17 4568 9137 11835 35448 (by decide +kernel)
  sweepPrefix13_25_17_9137_11835))))
    (span_join9 (testY13 25 17) 4569 4579 4590
    (span_join9 (testY13 25 17) 4569 4578 4579
    (span_checked9 (testY13 25 17) 4569 9 proof13_13item2591)
    (spanYofT13 25 17 4578 9157 11702 35052 (by decide +kernel)
  sweepPrefix13_25_17_9157_11702))
    (span_join9 (testY13 25 17) 4579 4580 4590
    (span_checked9 (testY13 25 17) 4579 1 proof13_13item2592)
    (span_join9 (testY13 25 17) 4580 4581 4590
    (spanYofT13 25 17 4580 9161 11676 34974 (by decide +kernel)
  sweepPrefix13_25_17_9161_11676)
    (span_checked9 (testY13 25 17) 4581 9 proof13_13item2593))))))
    (span_join9 (testY13 25 17) 4590 4629 4717
    (span_join9 (testY13 25 17) 4590 4610 4629
    (span_join9 (testY13 25 17) 4590 4604 4610
    (span_join9 (testY13 25 17) 4590 4591 4604
    (spanYofT13 25 17 4590 9181 11548 34590 (by decide +kernel)
  sweepPrefix13_25_17_9181_11548)
    (span_checked9 (testY13 25 17) 4591 13 proof13_13item2594))
    (span_join9 (testY13 25 17) 4604 4605 4610
    (spanYofT13 25 17 4604 9209 11374 34069 (by decide +kernel)
  sweepPrefix13_25_17_9209_11374)
    (span_checked9 (testY13 25 17) 4605 5 proof13_13item2595)))
    (span_join9 (testY13 25 17) 4610 4620 4629
    (span_join9 (testY13 25 17) 4610 4611 4620
    (spanYofT13 25 17 4610 9221 11301 33851 (by decide +kernel)
  sweepPrefix13_25_17_9221_11301)
    (span_checked9 (testY13 25 17) 4611 9 proof13_13item2596))
    (span_join9 (testY13 25 17) 4620 4621 4629
    (spanYofT13 25 17 4620 9241 11183 33495 (by decide +kernel)
  sweepPrefix13_25_17_9241_11183)
    (span_join9 (testY13 25 17) 4621 4628 4629
    (span_checked9 (testY13 25 17) 4621 7 proof13_13item2597)
    (spanYofT13 25 17 4628 9257 11090 33218 (by decide +kernel)
  sweepPrefix13_25_17_9257_11090)))))
    (span_join9 (testY13 25 17) 4629 4670 4717
    (span_join9 (testY13 25 17) 4629 4639 4670
    (span_join9 (testY13 25 17) 4629 4638 4639
    (span_checked9 (testY13 25 17) 4629 9 proof13_13item2598)
    (spanYofT13 25 17 4638 9277 10977 32878 (by decide +kernel)
  sweepPrefix13_25_17_9277_10977))
    (span_join9 (testY13 25 17) 4639 4646 4670
    (span_checked9 (testY13 25 17) 4639 7 proof13_13item2599)
    (span_join9 (testY13 25 17) 4646 4647 4670
    (spanYofT13 25 17 4646 9293 10888 32612 (by decide +kernel)
  sweepPrefix13_25_17_9293_10888)
    (span_checked9 (testY13 25 17) 4647 23 proof13_13item2600))))
    (span_join9 (testY13 25 17) 4670 4706 4717
    (span_join9 (testY13 25 17) 4670 4671 4706
    (spanYofT13 25 17 4670 9341 10632 31845 (by decide +kernel)
  sweepPrefix13_25_17_9341_10632)
    (span_checked9 (testY13 25 17) 4671 35 proof13_13item2601))
    (span_join9 (testY13 25 17) 4706 4707 4717
    (spanYofT13 25 17 4706 9413 10274 30774 (by decide +kernel)
  sweepPrefix13_25_17_9413_10274)
    (span_join9 (testY13 25 17) 4707 4716 4717
    (span_checked9 (testY13 25 17) 4707 9 proof13_13item2602)
    (spanYofT13 25 17 4716 9433 10180 30492 (by decide +kernel)
  sweepPrefix13_25_17_9433_10180)))))))))
    (span_join9 (testY13 25 17) 4717 5238 5839
    (span_join9 (testY13 25 17) 4717 4950 5238
    (span_join9 (testY13 25 17) 4717 4839 4950
    (span_join9 (testY13 25 17) 4717 4800 4839
    (span_join9 (testY13 25 17) 4717 4737 4800
    (span_join9 (testY13 25 17) 4717 4731 4737
    (span_join9 (testY13 25 17) 4717 4730 4731
    (span_checked9 (testY13 25 17) 4717 13 proof13_13item2603)
    (spanYofT13 25 17 4730 9461 10051 30108 (by decide +kernel)
  sweepPrefix13_25_17_9461_10051))
    (span_join9 (testY13 25 17) 4731 4736 4737
    (span_checked9 (testY13 25 17) 4731 5 proof13_13item2604)
    (spanYofT13 25 17 4736 9473 9998 29946 (by decide +kernel)
  sweepPrefix13_25_17_9473_9998)))
    (span_join9 (testY13 25 17) 4737 4749 4800
    (span_join9 (testY13 25 17) 4737 4748 4749
    (span_checked9 (testY13 25 17) 4737 11 proof13_13item2605)
    (spanYofT13 25 17 4748 9497 9892 29630 (by decide +kernel)
  sweepPrefix13_25_17_9497_9892))
    (span_join9 (testY13 25 17) 4749 4760 4800
    (span_checked9 (testY13 25 17) 4749 11 proof13_13item2606)
    (span_join9 (testY13 25 17) 4760 4761 4800
    (spanYofT13 25 17 4760 9521 9789 29322 (by decide +kernel)
  sweepPrefix13_25_17_9521_9789)
    (span_checked9 (testY13 25 17) 4761 39 proof13_13item2607)))))
    (span_join9 (testY13 25 17) 4800 4824 4839
    (span_join9 (testY13 25 17) 4800 4814 4824
    (span_join9 (testY13 25 17) 4800 4801 4814
    (spanYofT13 25 17 4800 9601 9465 28350 (by decide +kernel)
  sweepPrefix13_25_17_9601_9465)
    (span_checked9 (testY13 25 17) 4801 13 proof13_13item2608))
    (span_join9 (testY13 25 17) 4814 4815 4824
    (spanYofT13 25 17 4814 9629 9358 28029 (by decide +kernel)
  sweepPrefix13_25_17_9629_9358)
    (span_checked9 (testY13 25 17) 4815 9 proof13_13item2609)))
    (span_join9 (testY13 25 17) 4824 4830 4839
    (span_join9 (testY13 25 17) 4824 4825 4830
    (spanYofT13 25 17 4824 9649 9283 27805 (by decide +kernel)
  sweepPrefix13_25_17_9649_9283)
    (span_checked9 (testY13 25 17) 4825 5 proof13_13item2610))
    (span_join9 (testY13 25 17) 4830 4831 4839
    (spanYofT13 25 17 4830 9661 9239 27673 (by decide +kernel)
  sweepPrefix13_25_17_9661_9239)
    (span_join9 (testY13 25 17) 4831 4838 4839
    (span_checked9 (testY13 25 17) 4831 7 proof13_13item2611)
    (spanYofT13 25 17 4838 9677 9181 27499 (by decide +kernel)
  sweepPrefix13_25_17_9677_9181))))))
    (span_join9 (testY13 25 17) 4839 4884 4950
    (span_join9 (testY13 25 17) 4839 4849 4884
    (span_join9 (testY13 25 17) 4839 4845 4849
    (span_join9 (testY13 25 17) 4839 4844 4845
    (span_checked9 (testY13 25 17) 4839 5 proof13_13item2612)
    (spanYofT13 25 17 4844 9689 9138 27370 (by decide +kernel)
  sweepPrefix13_25_17_9689_9138))
    (span_join9 (testY13 25 17) 4845 4848 4849
    (span_checked9 (testY13 25 17) 4845 3 proof13_13item2613)
    (spanYofT13 25 17 4848 9697 9109 27286 (by decide +kernel)
  sweepPrefix13_25_17_9697_9109)))
    (span_join9 (testY13 25 17) 4849 4861 4884
    (span_join9 (testY13 25 17) 4849 4860 4861
    (span_checked9 (testY13 25 17) 4849 11 proof13_13item2614)
    (spanYofT13 25 17 4860 9721 9026 27034 (by decide +kernel)
  sweepPrefix13_25_17_9721_9026))
    (span_join9 (testY13 25 17) 4861 4866 4884
    (span_checked9 (testY13 25 17) 4861 5 proof13_13item2615)
    (span_join9 (testY13 25 17) 4866 4867 4884
    (spanYofT13 25 17 4866 9733 8985 26911 (by decide +kernel)
  sweepPrefix13_25_17_9733_8985)
    (span_checked9 (testY13 25 17) 4867 17 proof13_13item2616)))))
    (span_join9 (testY13 25 17) 4884 4909 4950
    (span_join9 (testY13 25 17) 4884 4890 4909
    (span_join9 (testY13 25 17) 4884 4885 4890
    (spanYofT13 25 17 4884 9769 8864 26550 (by decide +kernel)
  sweepPrefix13_25_17_9769_8864)
    (span_checked9 (testY13 25 17) 4885 5 proof13_13item2617))
    (span_join9 (testY13 25 17) 4890 4891 4909
    (spanYofT13 25 17 4890 9781 8825 26432 (by decide +kernel)
  sweepPrefix13_25_17_9781_8825)
    (span_join9 (testY13 25 17) 4891 4908 4909
    (span_checked9 (testY13 25 17) 4891 17 proof13_13item2618)
    (spanYofT13 25 17 4908 9817 8709 26088 (by decide +kernel)
  sweepPrefix13_25_17_9817_8709))))
    (span_join9 (testY13 25 17) 4909 4915 4950
    (span_join9 (testY13 25 17) 4909 4914 4915
    (span_checked9 (testY13 25 17) 4909 5 proof13_13item2619)
    (spanYofT13 25 17 4914 9829 8672 25975 (by decide +kernel)
  sweepPrefix13_25_17_9829_8672))
    (span_join9 (testY13 25 17) 4915 4928 4950
    (span_checked9 (testY13 25 17) 4915 13 proof13_13item2620)
    (span_join9 (testY13 25 17) 4928 4929 4950
    (spanYofT13 25 17 4928 9857 8586 25717 (by decide +kernel)
  sweepPrefix13_25_17_9857_8586)
    (span_checked9 (testY13 25 17) 4929 21 proof13_13item2621)))))))
    (span_join9 (testY13 25 17) 4950 5091 5238
    (span_join9 (testY13 25 17) 4950 4987 5091
    (span_join9 (testY13 25 17) 4950 4970 4987
    (span_join9 (testY13 25 17) 4950 4964 4970
    (span_join9 (testY13 25 17) 4950 4951 4964
    (spanYofT13 25 17 4950 9901 8455 25325 (by decide +kernel)
  sweepPrefix13_25_17_9901_8455)
    (span_checked9 (testY13 25 17) 4951 13 proof13_13item2622))
    (span_join9 (testY13 25 17) 4964 4965 4970
    (spanYofT13 25 17 4964 9929 8374 25083 (by decide +kernel)
  sweepPrefix13_25_17_9929_8374)
    (span_checked9 (testY13 25 17) 4965 5 proof13_13item2623)))
    (span_join9 (testY13 25 17) 4970 4974 4987
    (span_join9 (testY13 25 17) 4970 4971 4974
    (spanYofT13 25 17 4970 9941 8340 24982 (by decide +kernel)
  sweepPrefix13_25_17_9941_8340)
    (span_checked9 (testY13 25 17) 4971 3 proof13_13item2624))
    (span_join9 (testY13 25 17) 4974 4975 4987
    (spanYofT13 25 17 4974 9949 8318 24914 (by decide +kernel)
  sweepPrefix13_25_17_9949_8318)
    (span_join9 (testY13 25 17) 4975 4986 4987
    (span_checked9 (testY13 25 17) 4975 11 proof13_13item2625)
    (spanYofT13 25 17 4986 9973 8251 24716 (by decide +kernel)
  sweepPrefix13_25_17_9973_8251)))))
    (span_join9 (testY13 25 17) 4987 5066 5091
    (span_join9 (testY13 25 17) 4987 5031 5066
    (span_join9 (testY13 25 17) 4987 5030 5031
    (span_checked9 (testY13 25 17) 4987 43 proof13_13item2626)
    (spanYofT13 25 17 5030 10061 8019 24020 (by decide +kernel)
  sweepPrefix13_25_17_10061_8019))
    (span_join9 (testY13 25 17) 5031 5034 5066
    (span_checked9 (testY13 25 17) 5031 3 proof13_13item2627)
    (span_join9 (testY13 25 17) 5034 5035 5066
    (spanYofT13 25 17 5034 10069 7999 23959 (by decide +kernel)
  sweepPrefix13_25_17_10069_7999)
    (span_checked9 (testY13 25 17) 5035 31 proof13_13item2628))))
    (span_join9 (testY13 25 17) 5066 5084 5091
    (span_join9 (testY13 25 17) 5066 5067 5084
    (spanYofT13 25 17 5066 10133 7842 23488 (by decide +kernel)
  sweepPrefix13_25_17_10133_7842)
    (span_checked9 (testY13 25 17) 5067 17 proof13_13item2629))
    (span_join9 (testY13 25 17) 5084 5085 5091
    (spanYofT13 25 17 5084 10169 7757 23233 (by decide +kernel)
  sweepPrefix13_25_17_10169_7757)
    (span_join9 (testY13 25 17) 5085 5090 5091
    (span_checked9 (testY13 25 17) 5085 5 proof13_13item2630)
    (spanYofT13 25 17 5090 10181 7729 23150 (by decide +kernel)
  sweepPrefix13_25_17_10181_7729))))))
    (span_join9 (testY13 25 17) 5091 5160 5238
    (span_join9 (testY13 25 17) 5091 5127 5160
    (span_join9 (testY13 25 17) 5091 5097 5127
    (span_join9 (testY13 25 17) 5091 5096 5097
    (span_checked9 (testY13 25 17) 5091 5 proof13_13item2631)
    (spanYofT13 25 17 5096 10193 7701 23068 (by decide +kernel)
  sweepPrefix13_25_17_10193_7701))
    (span_join9 (testY13 25 17) 5097 5126 5127
    (span_checked9 (testY13 25 17) 5097 29 proof13_13item2632)
    (spanYofT13 25 17 5126 10253 7568 22666 (by decide +kernel)
  sweepPrefix13_25_17_10253_7568)))
    (span_join9 (testY13 25 17) 5127 5151 5160
    (span_join9 (testY13 25 17) 5127 5150 5151
    (span_checked9 (testY13 25 17) 5127 23 proof13_13item2633)
    (spanYofT13 25 17 5150 10301 7465 22359 (by decide +kernel)
  sweepPrefix13_25_17_10301_7465))
    (span_join9 (testY13 25 17) 5151 5156 5160
    (span_checked9 (testY13 25 17) 5151 5 proof13_13item2634)
    (span_join9 (testY13 25 17) 5156 5157 5160
    (spanYofT13 25 17 5156 10313 7440 22284 (by decide +kernel)
  sweepPrefix13_25_17_10313_7440)
    (span_checked9 (testY13 25 17) 5157 3 proof13_13item2635)))))
    (span_join9 (testY13 25 17) 5160 5169 5238
    (span_join9 (testY13 25 17) 5160 5166 5169
    (span_join9 (testY13 25 17) 5160 5161 5166
    (spanYofT13 25 17 5160 10321 7423 22235 (by decide +kernel)
  sweepPrefix13_25_17_10321_7423)
    (span_checked9 (testY13 25 17) 5161 5 proof13_13item2636))
    (span_join9 (testY13 25 17) 5166 5167 5169
    (spanYofT13 25 17 5166 10333 7398 22161 (by decide +kernel)
  sweepPrefix13_25_17_10333_7398)
    (span_join9 (testY13 25 17) 5167 5168 5169
    (span_checked9 (testY13 25 17) 5167 1 proof13_13item2637)
    (spanYofT13 25 17 5168 10337 7390 22136 (by decide +kernel)
  sweepPrefix13_25_17_10337_7390))))
    (span_join9 (testY13 25 17) 5169 5179 5238
    (span_join9 (testY13 25 17) 5169 5178 5179
    (span_checked9 (testY13 25 17) 5169 9 proof13_13item2638)
    (spanYofT13 25 17 5178 10357 7350 22014 (by decide +kernel)
  sweepPrefix13_25_17_10357_7350))
    (span_join9 (testY13 25 17) 5179 5226 5238
    (span_checked9 (testY13 25 17) 5179 47 proof13_13item2639)
    (span_join9 (testY13 25 17) 5226 5227 5238
    (spanYofT13 25 17 5226 10453 7163 21455 (by decide +kernel)
  sweepPrefix13_25_17_10453_7163)
    (span_checked9 (testY13 25 17) 5227 11 proof13_13item2640))))))))
    (span_join9 (testY13 25 17) 5238 5487 5839
    (span_join9 (testY13 25 17) 5238 5390 5487
    (span_join9 (testY13 25 17) 5238 5301 5390
    (span_join9 (testY13 25 17) 5238 5264 5301
    (span_join9 (testY13 25 17) 5238 5250 5264
    (span_join9 (testY13 25 17) 5238 5239 5250
    (spanYofT13 25 17 5238 10477 7118 21322 (by decide +kernel)
  sweepPrefix13_25_17_10477_7118)
    (span_checked9 (testY13 25 17) 5239 11 proof13_13item2641))
    (span_join9 (testY13 25 17) 5250 5251 5264
    (spanYofT13 25 17 5250 10501 7074 21190 (by decide +kernel)
  sweepPrefix13_25_17_10501_7074)
    (span_checked9 (testY13 25 17) 5251 13 proof13_13item2642)))
    (span_join9 (testY13 25 17) 5264 5294 5301
    (span_join9 (testY13 25 17) 5264 5265 5294
    (spanYofT13 25 17 5264 10529 7024 21039 (by decide +kernel)
  sweepPrefix13_25_17_10529_7024)
    (span_checked9 (testY13 25 17) 5265 29 proof13_13item2643))
    (span_join9 (testY13 25 17) 5294 5295 5301
    (spanYofT13 25 17 5294 10589 6919 20726 (by decide +kernel)
  sweepPrefix13_25_17_10589_6919)
    (span_join9 (testY13 25 17) 5295 5300 5301
    (span_checked9 (testY13 25 17) 5295 5 proof13_13item2644)
    (spanYofT13 25 17 5300 10601 6899 20664 (by decide +kernel)
  sweepPrefix13_25_17_10601_6899)))))
    (span_join9 (testY13 25 17) 5301 5329 5390
    (span_join9 (testY13 25 17) 5301 5307 5329
    (span_join9 (testY13 25 17) 5301 5306 5307
    (span_checked9 (testY13 25 17) 5301 5 proof13_13item2645)
    (spanYofT13 25 17 5306 10613 6879 20604 (by decide +kernel)
  sweepPrefix13_25_17_10613_6879))
    (span_join9 (testY13 25 17) 5307 5328 5329
    (span_checked9 (testY13 25 17) 5307 21 proof13_13item2646)
    (spanYofT13 25 17 5328 10657 6806 20385 (by decide +kernel)
  sweepPrefix13_25_17_10657_6806)))
    (span_join9 (testY13 25 17) 5329 5367 5390
    (span_join9 (testY13 25 17) 5329 5366 5367
    (span_checked9 (testY13 25 17) 5329 37 proof13_13item2647)
    (spanYofT13 25 17 5366 10733 6685 20023 (by decide +kernel)
  sweepPrefix13_25_17_10733_6685))
    (span_join9 (testY13 25 17) 5367 5376 5390
    (span_checked9 (testY13 25 17) 5367 9 proof13_13item2648)
    (span_join9 (testY13 25 17) 5376 5377 5390
    (spanYofT13 25 17 5376 10753 6654 19931 (by decide +kernel)
  sweepPrefix13_25_17_10753_6654)
    (span_checked9 (testY13 25 17) 5377 13 proof13_13item2649))))))
    (span_join9 (testY13 25 17) 5390 5431 5487
    (span_join9 (testY13 25 17) 5390 5418 5431
    (span_join9 (testY13 25 17) 5390 5394 5418
    (span_join9 (testY13 25 17) 5390 5391 5394
    (spanYofT13 25 17 5390 10781 6612 19803 (by decide +kernel)
  sweepPrefix13_25_17_10781_6612)
    (span_checked9 (testY13 25 17) 5391 3 proof13_13item2650))
    (span_join9 (testY13 25 17) 5394 5395 5418
    (spanYofT13 25 17 5394 10789 6600 19767 (by decide +kernel)
  sweepPrefix13_25_17_10789_6600)
    (span_checked9 (testY13 25 17) 5395 23 proof13_13item2651)))
    (span_join9 (testY13 25 17) 5418 5426 5431
    (span_join9 (testY13 25 17) 5418 5419 5426
    (spanYofT13 25 17 5418 10837 6529 19556 (by decide +kernel)
  sweepPrefix13_25_17_10837_6529)
    (span_checked9 (testY13 25 17) 5419 7 proof13_13item2652))
    (span_join9 (testY13 25 17) 5426 5427 5431
    (spanYofT13 25 17 5426 10853 6506 19486 (by decide +kernel)
  sweepPrefix13_25_17_10853_6506)
    (span_join9 (testY13 25 17) 5427 5430 5431
    (span_checked9 (testY13 25 17) 5427 3 proof13_13item2653)
    (spanYofT13 25 17 5430 10861 6494 19453 (by decide +kernel)
  sweepPrefix13_25_17_10861_6494)))))
    (span_join9 (testY13 25 17) 5431 5474 5487
    (span_join9 (testY13 25 17) 5431 5455 5474
    (span_join9 (testY13 25 17) 5431 5454 5455
    (span_checked9 (testY13 25 17) 5431 23 proof13_13item2654)
    (spanYofT13 25 17 5454 10909 6427 19249 (by decide +kernel)
  sweepPrefix13_25_17_10909_6427))
    (span_join9 (testY13 25 17) 5455 5468 5474
    (span_checked9 (testY13 25 17) 5455 13 proof13_13item2655)
    (span_join9 (testY13 25 17) 5468 5469 5474
    (spanYofT13 25 17 5468 10937 6388 19135 (by decide +kernel)
  sweepPrefix13_25_17_10937_6388)
    (span_checked9 (testY13 25 17) 5469 5 proof13_13item2656))))
    (span_join9 (testY13 25 17) 5474 5478 5487
    (span_join9 (testY13 25 17) 5474 5475 5478
    (spanYofT13 25 17 5474 10949 6372 19085 (by decide +kernel)
  sweepPrefix13_25_17_10949_6372)
    (span_checked9 (testY13 25 17) 5475 3 proof13_13item2657))
    (span_join9 (testY13 25 17) 5478 5479 5487
    (spanYofT13 25 17 5478 10957 6361 19053 (by decide +kernel)
  sweepPrefix13_25_17_10957_6361)
    (span_join9 (testY13 25 17) 5479 5486 5487
    (span_checked9 (testY13 25 17) 5479 7 proof13_13item2658)
    (spanYofT13 25 17 5486 10973 6340 18988 (by decide +kernel)
  sweepPrefix13_25_17_10973_6340)))))))
    (span_join9 (testY13 25 17) 5487 5636 5839
    (span_join9 (testY13 25 17) 5487 5574 5636
    (span_join9 (testY13 25 17) 5487 5529 5574
    (span_join9 (testY13 25 17) 5487 5497 5529
    (span_join9 (testY13 25 17) 5487 5496 5497
    (span_checked9 (testY13 25 17) 5487 9 proof13_13item2659)
    (spanYofT13 25 17 5496 10993 6313 18909 (by decide +kernel)
  sweepPrefix13_25_17_10993_6313))
    (span_join9 (testY13 25 17) 5497 5528 5529
    (span_checked9 (testY13 25 17) 5497 31 proof13_13item2660)
    (spanYofT13 25 17 5528 11057 6230 18661 (by decide +kernel)
  sweepPrefix13_25_17_11057_6230)))
    (span_join9 (testY13 25 17) 5529 5547 5574
    (span_join9 (testY13 25 17) 5529 5546 5547
    (span_checked9 (testY13 25 17) 5529 17 proof13_13item2661)
    (spanYofT13 25 17 5546 11093 6185 18526 (by decide +kernel)
  sweepPrefix13_25_17_11093_6185))
    (span_join9 (testY13 25 17) 5547 5558 5574
    (span_checked9 (testY13 25 17) 5547 11 proof13_13item2662)
    (span_join9 (testY13 25 17) 5558 5559 5574
    (spanYofT13 25 17 5558 11117 6155 18437 (by decide +kernel)
  sweepPrefix13_25_17_11117_6155)
    (span_checked9 (testY13 25 17) 5559 15 proof13_13item2663)))))
    (span_join9 (testY13 25 17) 5574 5589 5636
    (span_join9 (testY13 25 17) 5574 5580 5589
    (span_join9 (testY13 25 17) 5574 5575 5580
    (spanYofT13 25 17 5574 11149 6116 18321 (by decide +kernel)
  sweepPrefix13_25_17_11149_6116)
    (span_checked9 (testY13 25 17) 5575 5 proof13_13item2664))
    (span_join9 (testY13 25 17) 5580 5581 5589
    (spanYofT13 25 17 5580 11161 6102 18277 (by decide +kernel)
  sweepPrefix13_25_17_11161_6102)
    (span_join9 (testY13 25 17) 5581 5588 5589
    (span_checked9 (testY13 25 17) 5581 7 proof13_13item2665)
    (spanYofT13 25 17 5588 11177 6083 18220 (by decide +kernel)
  sweepPrefix13_25_17_11177_6083))))
    (span_join9 (testY13 25 17) 5589 5629 5636
    (span_join9 (testY13 25 17) 5589 5628 5629
    (span_checked9 (testY13 25 17) 5589 39 proof13_13item2666)
    (spanYofT13 25 17 5628 11257 5990 17943 (by decide +kernel)
  sweepPrefix13_25_17_11257_5990))
    (span_join9 (testY13 25 17) 5629 5630 5636
    (span_checked9 (testY13 25 17) 5629 1 proof13_13item2667)
    (span_join9 (testY13 25 17) 5630 5631 5636
    (spanYofT13 25 17 5630 11261 5986 17929 (by decide +kernel)
  sweepPrefix13_25_17_11261_5986)
    (span_checked9 (testY13 25 17) 5631 5 proof13_13item2668))))))
    (span_join9 (testY13 25 17) 5636 5745 5839
    (span_join9 (testY13 25 17) 5636 5684 5745
    (span_join9 (testY13 25 17) 5636 5658 5684
    (span_join9 (testY13 25 17) 5636 5637 5658
    (spanYofT13 25 17 5636 11273 5972 17889 (by decide +kernel)
  sweepPrefix13_25_17_11273_5972)
    (span_checked9 (testY13 25 17) 5637 21 proof13_13item2669))
    (span_join9 (testY13 25 17) 5658 5659 5684
    (spanYofT13 25 17 5658 11317 5924 17742 (by decide +kernel)
  sweepPrefix13_25_17_11317_5924)
    (span_checked9 (testY13 25 17) 5659 25 proof13_13item2670)))
    (span_join9 (testY13 25 17) 5684 5696 5745
    (span_join9 (testY13 25 17) 5684 5685 5696
    (spanYofT13 25 17 5684 11369 5867 17575 (by decide +kernel)
  sweepPrefix13_25_17_11369_5867)
    (span_checked9 (testY13 25 17) 5685 11 proof13_13item2671))
    (span_join9 (testY13 25 17) 5696 5697 5745
    (spanYofT13 25 17 5696 11393 5842 17498 (by decide +kernel)
  sweepPrefix13_25_17_11393_5842)
    (span_join9 (testY13 25 17) 5697 5744 5745
    (span_checked9 (testY13 25 17) 5697 47 proof13_13item2672)
    (spanYofT13 25 17 5744 11489 5744 17203 (by decide +kernel)
  sweepPrefix13_25_17_11489_5744)))))
    (span_join9 (testY13 25 17) 5745 5810 5839
    (span_join9 (testY13 25 17) 5745 5749 5810
    (span_join9 (testY13 25 17) 5745 5748 5749
    (span_checked9 (testY13 25 17) 5745 3 proof13_13item2673)
    (spanYofT13 25 17 5748 11497 5736 17179 (by decide +kernel)
  sweepPrefix13_25_17_11497_5736))
    (span_join9 (testY13 25 17) 5749 5798 5810
    (span_checked9 (testY13 25 17) 5749 49 proof13_13item2674)
    (span_join9 (testY13 25 17) 5798 5799 5810
    (spanYofT13 25 17 5798 11597 5639 16888 (by decide +kernel)
  sweepPrefix13_25_17_11597_5639)
    (span_checked9 (testY13 25 17) 5799 11 proof13_13item2675))))
    (span_join9 (testY13 25 17) 5810 5828 5839
    (span_join9 (testY13 25 17) 5810 5811 5828
    (spanYofT13 25 17 5810 11621 5616 16821 (by decide +kernel)
  sweepPrefix13_25_17_11621_5616)
    (span_checked9 (testY13 25 17) 5811 17 proof13_13item2676))
    (span_join9 (testY13 25 17) 5828 5829 5839
    (spanYofT13 25 17 5828 11657 5583 16721 (by decide +kernel)
  sweepPrefix13_25_17_11657_5583)
    (span_join9 (testY13 25 17) 5829 5838 5839
    (span_checked9 (testY13 25 17) 5829 9 proof13_13item2677)
    (spanYofT13 25 17 5838 11677 5564 16667 (by decide +kernel)
  sweepPrefix13_25_17_11677_5564))))))))))
    (span_join9 (testY13 25 17) 5839 7868 22951
    (span_join9 (testY13 25 17) 5839 6840 7868
    (span_join9 (testY13 25 17) 5839 6284 6840
    (span_join9 (testY13 25 17) 5839 6080 6284
    (span_join9 (testY13 25 17) 5839 6018 6080
    (span_join9 (testY13 25 17) 5839 5910 6018
    (span_join9 (testY13 25 17) 5839 5851 5910
    (span_join9 (testY13 25 17) 5839 5850 5851
    (span_checked9 (testY13 25 17) 5839 11 proof13_13item2678)
    (spanYofT13 25 17 5850 11701 5543 16602 (by decide +kernel)
  sweepPrefix13_25_17_11701_5543))
    (span_join9 (testY13 25 17) 5851 5894 5910
    (span_checked9 (testY13 25 17) 5851 43 proof13_13item2679)
    (span_checked9 (testY13 25 17) 5894 16 proof13_13item2680)))
    (span_join9 (testY13 25 17) 5910 5948 6018
    (span_join9 (testY13 25 17) 5910 5916 5948
    (span_checked9 (testY13 25 17) 5910 6 proof13_13item2681)
    (span_checked9 (testY13 25 17) 5916 32 proof13_13item2682))
    (span_join9 (testY13 25 17) 5948 5954 6018
    (span_checked9 (testY13 25 17) 5948 6 proof13_13item2683)
    (span_join9 (testY13 25 17) 5954 5966 6018
    (span_checked9 (testY13 25 17) 5954 12 proof13_13item2684)
    (span_checked9 (testY13 25 17) 5966 52 proof13_13item2685)))))
    (span_join9 (testY13 25 17) 6018 6048 6080
    (span_join9 (testY13 25 17) 6018 6024 6048
    (span_join9 (testY13 25 17) 6018 6020 6024
    (span_checked9 (testY13 25 17) 6018 2 proof13_13item2686)
    (span_checked9 (testY13 25 17) 6020 4 proof13_13item2687))
    (span_join9 (testY13 25 17) 6024 6036 6048
    (span_checked9 (testY13 25 17) 6024 12 proof13_13item2688)
    (span_checked9 (testY13 25 17) 6036 12 proof13_13item2689)))
    (span_join9 (testY13 25 17) 6048 6056 6080
    (span_join9 (testY13 25 17) 6048 6050 6056
    (span_checked9 (testY13 25 17) 6048 2 proof13_13item2690)
    (span_checked9 (testY13 25 17) 6050 6 proof13_13item2691))
    (span_join9 (testY13 25 17) 6056 6074 6080
    (span_checked9 (testY13 25 17) 6056 18 proof13_13item2692)
    (span_join9 (testY13 25 17) 6074 6078 6080
    (span_checked9 (testY13 25 17) 6074 4 proof13_13item2693)
    (span_checked9 (testY13 25 17) 6078 2 proof13_13item2694))))))
    (span_join9 (testY13 25 17) 6080 6188 6284
    (span_join9 (testY13 25 17) 6080 6140 6188
    (span_join9 (testY13 25 17) 6080 6120 6140
    (span_join9 (testY13 25 17) 6080 6098 6120
    (span_checked9 (testY13 25 17) 6080 18 proof13_13item2695)
    (span_checked9 (testY13 25 17) 6098 22 proof13_13item2696))
    (span_join9 (testY13 25 17) 6120 6134 6140
    (span_checked9 (testY13 25 17) 6120 14 proof13_13item2697)
    (span_checked9 (testY13 25 17) 6134 6 proof13_13item2698)))
    (span_join9 (testY13 25 17) 6140 6150 6188
    (span_join9 (testY13 25 17) 6140 6144 6150
    (span_checked9 (testY13 25 17) 6140 4 proof13_13item2699)
    (span_checked9 (testY13 25 17) 6144 6 proof13_13item2700))
    (span_join9 (testY13 25 17) 6150 6164 6188
    (span_checked9 (testY13 25 17) 6150 14 proof13_13item2701)
    (span_join9 (testY13 25 17) 6164 6186 6188
    (span_checked9 (testY13 25 17) 6164 22 proof13_13item2702)
    (span_checked9 (testY13 25 17) 6186 2 proof13_13item2703)))))
    (span_join9 (testY13 25 17) 6188 6218 6284
    (span_join9 (testY13 25 17) 6188 6204 6218
    (span_join9 (testY13 25 17) 6188 6200 6204
    (span_checked9 (testY13 25 17) 6188 12 proof13_13item2704)
    (span_checked9 (testY13 25 17) 6200 4 proof13_13item2705))
    (span_join9 (testY13 25 17) 6204 6206 6218
    (span_checked9 (testY13 25 17) 6204 2 proof13_13item2706)
    (span_join9 (testY13 25 17) 6206 6210 6218
    (span_checked9 (testY13 25 17) 6206 4 proof13_13item2707)
    (span_checked9 (testY13 25 17) 6210 8 proof13_13item2708))))
    (span_join9 (testY13 25 17) 6218 6248 6284
    (span_join9 (testY13 25 17) 6218 6228 6248
    (span_checked9 (testY13 25 17) 6218 10 proof13_13item2709)
    (span_checked9 (testY13 25 17) 6228 20 proof13_13item2710))
    (span_join9 (testY13 25 17) 6248 6270 6284
    (span_checked9 (testY13 25 17) 6248 22 proof13_13item2711)
    (span_join9 (testY13 25 17) 6270 6276 6284
    (span_checked9 (testY13 25 17) 6270 6 proof13_13item2712)
    (span_checked9 (testY13 25 17) 6276 8 proof13_13item2713)))))))
    (span_join9 (testY13 25 17) 6284 6554 6840
    (span_join9 (testY13 25 17) 6284 6414 6554
    (span_join9 (testY13 25 17) 6284 6344 6414
    (span_join9 (testY13 25 17) 6284 6294 6344
    (span_join9 (testY13 25 17) 6284 6288 6294
    (span_checked9 (testY13 25 17) 6284 4 proof13_13item2714)
    (span_checked9 (testY13 25 17) 6288 6 proof13_13item2715))
    (span_join9 (testY13 25 17) 6294 6318 6344
    (span_checked9 (testY13 25 17) 6294 24 proof13_13item2716)
    (span_checked9 (testY13 25 17) 6318 26 proof13_13item2717)))
    (span_join9 (testY13 25 17) 6344 6360 6414
    (span_join9 (testY13 25 17) 6344 6356 6360
    (span_checked9 (testY13 25 17) 6344 12 proof13_13item2718)
    (span_checked9 (testY13 25 17) 6356 4 proof13_13item2719))
    (span_join9 (testY13 25 17) 6360 6378 6414
    (span_checked9 (testY13 25 17) 6360 18 proof13_13item2720)
    (span_join9 (testY13 25 17) 6378 6410 6414
    (span_checked9 (testY13 25 17) 6378 32 proof13_13item2721)
    (span_checked9 (testY13 25 17) 6410 4 proof13_13item2722)))))
    (span_join9 (testY13 25 17) 6414 6470 6554
    (span_join9 (testY13 25 17) 6414 6426 6470
    (span_join9 (testY13 25 17) 6414 6420 6426
    (span_checked9 (testY13 25 17) 6414 6 proof13_13item2723)
    (span_checked9 (testY13 25 17) 6420 6 proof13_13item2724))
    (span_join9 (testY13 25 17) 6426 6444 6470
    (span_checked9 (testY13 25 17) 6426 18 proof13_13item2725)
    (span_join9 (testY13 25 17) 6444 6458 6470
    (span_checked9 (testY13 25 17) 6444 14 proof13_13item2726)
    (span_checked9 (testY13 25 17) 6458 12 proof13_13item2727))))
    (span_join9 (testY13 25 17) 6470 6504 6554
    (span_join9 (testY13 25 17) 6470 6476 6504
    (span_checked9 (testY13 25 17) 6470 6 proof13_13item2728)
    (span_checked9 (testY13 25 17) 6476 28 proof13_13item2729))
    (span_join9 (testY13 25 17) 6504 6524 6554
    (span_checked9 (testY13 25 17) 6504 20 proof13_13item2730)
    (span_join9 (testY13 25 17) 6524 6546 6554
    (span_checked9 (testY13 25 17) 6524 22 proof13_13item2731)
    (span_checked9 (testY13 25 17) 6546 8 proof13_13item2732))))))
    (span_join9 (testY13 25 17) 6554 6710 6840
    (span_join9 (testY13 25 17) 6554 6624 6710
    (span_join9 (testY13 25 17) 6554 6608 6624
    (span_join9 (testY13 25 17) 6554 6560 6608
    (span_checked9 (testY13 25 17) 6554 6 proof13_13item2733)
    (span_checked9 (testY13 25 17) 6560 48 proof13_13item2734))
    (span_join9 (testY13 25 17) 6608 6620 6624
    (span_checked9 (testY13 25 17) 6608 12 proof13_13item2735)
    (span_checked9 (testY13 25 17) 6620 4 proof13_13item2736)))
    (span_join9 (testY13 25 17) 6624 6668 6710
    (span_join9 (testY13 25 17) 6624 6648 6668
    (span_checked9 (testY13 25 17) 6624 24 proof13_13item2737)
    (span_checked9 (testY13 25 17) 6648 20 proof13_13item2738))
    (span_join9 (testY13 25 17) 6668 6690 6710
    (span_checked9 (testY13 25 17) 6668 22 proof13_13item2739)
    (span_join9 (testY13 25 17) 6690 6708 6710
    (span_checked9 (testY13 25 17) 6690 18 proof13_13item2740)
    (span_checked9 (testY13 25 17) 6708 2 proof13_13item2741)))))
    (span_join9 (testY13 25 17) 6710 6788 6840
    (span_join9 (testY13 25 17) 6710 6738 6788
    (span_join9 (testY13 25 17) 6710 6728 6738
    (span_checked9 (testY13 25 17) 6710 18 proof13_13item2742)
    (span_checked9 (testY13 25 17) 6728 10 proof13_13item2743))
    (span_join9 (testY13 25 17) 6738 6756 6788
    (span_checked9 (testY13 25 17) 6738 18 proof13_13item2744)
    (span_join9 (testY13 25 17) 6756 6776 6788
    (span_checked9 (testY13 25 17) 6756 20 proof13_13item2745)
    (span_checked9 (testY13 25 17) 6776 12 proof13_13item2746))))
    (span_join9 (testY13 25 17) 6788 6806 6840
    (span_join9 (testY13 25 17) 6788 6798 6806
    (span_checked9 (testY13 25 17) 6788 10 proof13_13item2747)
    (span_checked9 (testY13 25 17) 6798 8 proof13_13item2748))
    (span_join9 (testY13 25 17) 6806 6816 6840
    (span_checked9 (testY13 25 17) 6806 10 proof13_13item2749)
    (span_join9 (testY13 25 17) 6816 6834 6840
    (span_checked9 (testY13 25 17) 6816 18 proof13_13item2750)
    (span_checked9 (testY13 25 17) 6834 6 proof13_13item2751))))))))
    (span_join9 (testY13 25 17) 6840 7334 7868
    (span_join9 (testY13 25 17) 6840 7086 7334
    (span_join9 (testY13 25 17) 6840 6956 7086
    (span_join9 (testY13 25 17) 6840 6864 6956
    (span_join9 (testY13 25 17) 6840 6854 6864
    (span_join9 (testY13 25 17) 6840 6848 6854
    (span_checked9 (testY13 25 17) 6840 8 proof13_13item2752)
    (span_checked9 (testY13 25 17) 6848 6 proof13_13item2753))
    (span_join9 (testY13 25 17) 6854 6860 6864
    (span_checked9 (testY13 25 17) 6854 6 proof13_13item2754)
    (span_checked9 (testY13 25 17) 6860 4 proof13_13item2755)))
    (span_join9 (testY13 25 17) 6864 6890 6956
    (span_join9 (testY13 25 17) 6864 6878 6890
    (span_checked9 (testY13 25 17) 6864 14 proof13_13item2756)
    (span_checked9 (testY13 25 17) 6878 12 proof13_13item2757))
    (span_join9 (testY13 25 17) 6890 6914 6956
    (span_checked9 (testY13 25 17) 6890 24 proof13_13item2758)
    (span_join9 (testY13 25 17) 6914 6938 6956
    (span_checked9 (testY13 25 17) 6914 24 proof13_13item2759)
    (span_checked9 (testY13 25 17) 6938 18 proof13_13item2760)))))
    (span_join9 (testY13 25 17) 6956 7004 7086
    (span_join9 (testY13 25 17) 6956 6966 7004
    (span_join9 (testY13 25 17) 6956 6960 6966
    (span_checked9 (testY13 25 17) 6956 4 proof13_13item2761)
    (span_checked9 (testY13 25 17) 6960 6 proof13_13item2762))
    (span_join9 (testY13 25 17) 6966 6998 7004
    (span_checked9 (testY13 25 17) 6966 32 proof13_13item2763)
    (span_checked9 (testY13 25 17) 6998 6 proof13_13item2764)))
    (span_join9 (testY13 25 17) 7004 7016 7086
    (span_join9 (testY13 25 17) 7004 7014 7016
    (span_checked9 (testY13 25 17) 7004 10 proof13_13item2765)
    (span_checked9 (testY13 25 17) 7014 2 proof13_13item2766))
    (span_join9 (testY13 25 17) 7016 7040 7086
    (span_checked9 (testY13 25 17) 7016 24 proof13_13item2767)
    (span_join9 (testY13 25 17) 7040 7074 7086
    (span_checked9 (testY13 25 17) 7040 34 proof13_13item2768)
    (span_checked9 (testY13 25 17) 7074 12 proof13_13item2769))))))
    (span_join9 (testY13 25 17) 7086 7224 7334
    (span_join9 (testY13 25 17) 7086 7170 7224
    (span_join9 (testY13 25 17) 7086 7110 7170
    (span_join9 (testY13 25 17) 7086 7098 7110
    (span_checked9 (testY13 25 17) 7086 12 proof13_13item2770)
    (span_checked9 (testY13 25 17) 7098 12 proof13_13item2771))
    (span_join9 (testY13 25 17) 7110 7124 7170
    (span_checked9 (testY13 25 17) 7110 14 proof13_13item2772)
    (span_checked9 (testY13 25 17) 7124 46 proof13_13item2773)))
    (span_join9 (testY13 25 17) 7170 7194 7224
    (span_join9 (testY13 25 17) 7170 7184 7194
    (span_checked9 (testY13 25 17) 7170 14 proof13_13item2774)
    (span_checked9 (testY13 25 17) 7184 10 proof13_13item2775))
    (span_join9 (testY13 25 17) 7194 7200 7224
    (span_checked9 (testY13 25 17) 7194 6 proof13_13item2776)
    (span_join9 (testY13 25 17) 7200 7218 7224
    (span_checked9 (testY13 25 17) 7200 18 proof13_13item2777)
    (span_checked9 (testY13 25 17) 7218 6 proof13_13item2778)))))
    (span_join9 (testY13 25 17) 7224 7280 7334
    (span_join9 (testY13 25 17) 7224 7268 7280
    (span_join9 (testY13 25 17) 7224 7266 7268
    (span_checked9 (testY13 25 17) 7224 42 proof13_13item2779)
    (span_checked9 (testY13 25 17) 7266 2 proof13_13item2780))
    (span_join9 (testY13 25 17) 7268 7274 7280
    (span_checked9 (testY13 25 17) 7268 6 proof13_13item2781)
    (span_join9 (testY13 25 17) 7274 7278 7280
    (span_checked9 (testY13 25 17) 7274 4 proof13_13item2782)
    (span_checked9 (testY13 25 17) 7278 2 proof13_13item2783))))
    (span_join9 (testY13 25 17) 7280 7310 7334
    (span_join9 (testY13 25 17) 7280 7296 7310
    (span_checked9 (testY13 25 17) 7280 16 proof13_13item2784)
    (span_checked9 (testY13 25 17) 7296 14 proof13_13item2785))
    (span_join9 (testY13 25 17) 7310 7316 7334
    (span_checked9 (testY13 25 17) 7310 6 proof13_13item2786)
    (span_join9 (testY13 25 17) 7316 7326 7334
    (span_checked9 (testY13 25 17) 7316 10 proof13_13item2787)
    (span_checked9 (testY13 25 17) 7326 8 proof13_13item2788)))))))
    (span_join9 (testY13 25 17) 7334 7596 7868
    (span_join9 (testY13 25 17) 7334 7506 7596
    (span_join9 (testY13 25 17) 7334 7410 7506
    (span_join9 (testY13 25 17) 7334 7376 7410
    (span_join9 (testY13 25 17) 7334 7368 7376
    (span_checked9 (testY13 25 17) 7334 34 proof13_13item2789)
    (span_checked9 (testY13 25 17) 7368 8 proof13_13item2790))
    (span_join9 (testY13 25 17) 7376 7406 7410
    (span_checked9 (testY13 25 17) 7376 30 proof13_13item2791)
    (span_checked9 (testY13 25 17) 7406 4 proof13_13item2792)))
    (span_join9 (testY13 25 17) 7410 7448 7506
    (span_join9 (testY13 25 17) 7410 7434 7448
    (span_checked9 (testY13 25 17) 7410 24 proof13_13item2793)
    (span_checked9 (testY13 25 17) 7434 14 proof13_13item2794))
    (span_join9 (testY13 25 17) 7448 7464 7506
    (span_checked9 (testY13 25 17) 7448 16 proof13_13item2795)
    (span_join9 (testY13 25 17) 7464 7484 7506
    (span_checked9 (testY13 25 17) 7464 20 proof13_13item2796)
    (span_checked9 (testY13 25 17) 7484 22 proof13_13item2797)))))
    (span_join9 (testY13 25 17) 7506 7550 7596
    (span_join9 (testY13 25 17) 7506 7526 7550
    (span_join9 (testY13 25 17) 7506 7508 7526
    (span_checked9 (testY13 25 17) 7506 2 proof13_13item2798)
    (span_checked9 (testY13 25 17) 7508 18 proof13_13item2799))
    (span_join9 (testY13 25 17) 7526 7530 7550
    (span_checked9 (testY13 25 17) 7526 4 proof13_13item2800)
    (span_join9 (testY13 25 17) 7530 7536 7550
    (span_checked9 (testY13 25 17) 7530 6 proof13_13item2801)
    (span_checked9 (testY13 25 17) 7536 14 proof13_13item2802))))
    (span_join9 (testY13 25 17) 7550 7568 7596
    (span_join9 (testY13 25 17) 7550 7560 7568
    (span_checked9 (testY13 25 17) 7550 10 proof13_13item2803)
    (span_checked9 (testY13 25 17) 7560 8 proof13_13item2804))
    (span_join9 (testY13 25 17) 7568 7574 7596
    (span_checked9 (testY13 25 17) 7568 6 proof13_13item2805)
    (span_join9 (testY13 25 17) 7574 7586 7596
    (span_checked9 (testY13 25 17) 7574 12 proof13_13item2806)
    (span_checked9 (testY13 25 17) 7586 10 proof13_13item2807))))))
    (span_join9 (testY13 25 17) 7596 7700 7868
    (span_join9 (testY13 25 17) 7596 7638 7700
    (span_join9 (testY13 25 17) 7596 7620 7638
    (span_join9 (testY13 25 17) 7596 7616 7620
    (span_checked9 (testY13 25 17) 7596 20 proof13_13item2808)
    (span_checked9 (testY13 25 17) 7616 4 proof13_13item2809))
    (span_join9 (testY13 25 17) 7620 7634 7638
    (span_checked9 (testY13 25 17) 7620 14 proof13_13item2810)
    (span_checked9 (testY13 25 17) 7634 4 proof13_13item2811)))
    (span_join9 (testY13 25 17) 7638 7674 7700
    (span_join9 (testY13 25 17) 7638 7656 7674
    (span_checked9 (testY13 25 17) 7638 18 proof13_13item2812)
    (span_checked9 (testY13 25 17) 7656 18 proof13_13item2813))
    (span_join9 (testY13 25 17) 7674 7680 7700
    (span_checked9 (testY13 25 17) 7674 6 proof13_13item2814)
    (span_join9 (testY13 25 17) 7680 7686 7700
    (span_checked9 (testY13 25 17) 7680 6 proof13_13item2815)
    (span_checked9 (testY13 25 17) 7686 14 proof13_13item2816)))))
    (span_join9 (testY13 25 17) 7700 7784 7868
    (span_join9 (testY13 25 17) 7700 7736 7784
    (span_join9 (testY13 25 17) 7700 7730 7736
    (span_checked9 (testY13 25 17) 7700 30 proof13_13item2817)
    (span_checked9 (testY13 25 17) 7730 6 proof13_13item2818))
    (span_join9 (testY13 25 17) 7736 7746 7784
    (span_checked9 (testY13 25 17) 7736 10 proof13_13item2819)
    (span_join9 (testY13 25 17) 7746 7770 7784
    (span_checked9 (testY13 25 17) 7746 24 proof13_13item2820)
    (span_checked9 (testY13 25 17) 7770 14 proof13_13item2821))))
    (span_join9 (testY13 25 17) 7784 7814 7868
    (span_join9 (testY13 25 17) 7784 7800 7814
    (span_checked9 (testY13 25 17) 7784 16 proof13_13item2822)
    (span_checked9 (testY13 25 17) 7800 14 proof13_13item2823))
    (span_join9 (testY13 25 17) 7814 7824 7868
    (span_checked9 (testY13 25 17) 7814 10 proof13_13item2824)
    (span_join9 (testY13 25 17) 7824 7866 7868
    (span_checked9 (testY13 25 17) 7824 42 proof13_13item2825)
    (span_checked9 (testY13 25 17) 7866 2 proof13_13item2826)))))))))
    (span_join9 (testY13 25 17) 7868 9044 22951
    (span_join9 (testY13 25 17) 7868 8510 9044
    (span_join9 (testY13 25 17) 7868 8166 8510
    (span_join9 (testY13 25 17) 7868 8030 8166
    (span_join9 (testY13 25 17) 7868 7940 8030
    (span_join9 (testY13 25 17) 7868 7904 7940
    (span_join9 (testY13 25 17) 7868 7898 7904
    (span_checked9 (testY13 25 17) 7868 30 proof13_13item2827)
    (span_checked9 (testY13 25 17) 7898 6 proof13_13item2828))
    (span_join9 (testY13 25 17) 7904 7938 7940
    (span_checked9 (testY13 25 17) 7904 34 proof13_13item2829)
    (span_checked9 (testY13 25 17) 7938 2 proof13_13item2830)))
    (span_join9 (testY13 25 17) 7940 7956 8030
    (span_join9 (testY13 25 17) 7940 7950 7956
    (span_checked9 (testY13 25 17) 7940 10 proof13_13item2831)
    (span_checked9 (testY13 25 17) 7950 6 proof13_13item2832))
    (span_join9 (testY13 25 17) 7956 7968 8030
    (span_checked9 (testY13 25 17) 7956 12 proof13_13item2833)
    (span_join9 (testY13 25 17) 7968 8016 8030
    (span_checked9 (testY13 25 17) 7968 48 proof13_13item2834)
    (span_checked9 (testY13 25 17) 8016 14 proof13_13item2835)))))
    (span_join9 (testY13 25 17) 8030 8096 8166
    (span_join9 (testY13 25 17) 8030 8048 8096
    (span_join9 (testY13 25 17) 8030 8034 8048
    (span_checked9 (testY13 25 17) 8030 4 proof13_13item2836)
    (span_checked9 (testY13 25 17) 8034 14 proof13_13item2837))
    (span_join9 (testY13 25 17) 8048 8094 8096
    (span_checked9 (testY13 25 17) 8048 46 proof13_13item2838)
    (span_checked9 (testY13 25 17) 8094 2 proof13_13item2839)))
    (span_join9 (testY13 25 17) 8096 8114 8166
    (span_join9 (testY13 25 17) 8096 8108 8114
    (span_checked9 (testY13 25 17) 8096 12 proof13_13item2840)
    (span_checked9 (testY13 25 17) 8108 6 proof13_13item2841))
    (span_join9 (testY13 25 17) 8114 8124 8166
    (span_checked9 (testY13 25 17) 8114 10 proof13_13item2842)
    (span_join9 (testY13 25 17) 8124 8136 8166
    (span_checked9 (testY13 25 17) 8124 12 proof13_13item2843)
    (span_checked9 (testY13 25 17) 8136 30 proof13_13item2844))))))
    (span_join9 (testY13 25 17) 8166 8276 8510
    (span_join9 (testY13 25 17) 8166 8190 8276
    (span_join9 (testY13 25 17) 8166 8180 8190
    (span_join9 (testY13 25 17) 8166 8174 8180
    (span_checked9 (testY13 25 17) 8166 8 proof13_13item2845)
    (span_checked9 (testY13 25 17) 8174 6 proof13_13item2846))
    (span_join9 (testY13 25 17) 8180 8184 8190
    (span_checked9 (testY13 25 17) 8180 4 proof13_13item2847)
    (span_checked9 (testY13 25 17) 8184 6 proof13_13item2848)))
    (span_join9 (testY13 25 17) 8190 8226 8276
    (span_join9 (testY13 25 17) 8190 8208 8226
    (span_checked9 (testY13 25 17) 8190 18 proof13_13item2849)
    (span_checked9 (testY13 25 17) 8208 18 proof13_13item2850))
    (span_join9 (testY13 25 17) 8226 8246 8276
    (span_checked9 (testY13 25 17) 8226 20 proof13_13item2851)
    (span_join9 (testY13 25 17) 8246 8264 8276
    (span_checked9 (testY13 25 17) 8246 18 proof13_13item2852)
    (span_checked9 (testY13 25 17) 8264 12 proof13_13item2853)))))
    (span_join9 (testY13 25 17) 8276 8444 8510
    (span_join9 (testY13 25 17) 8276 8316 8444
    (span_join9 (testY13 25 17) 8276 8286 8316
    (span_checked9 (testY13 25 17) 8276 10 proof13_13item2854)
    (span_checked9 (testY13 25 17) 8286 30 proof13_13item2855))
    (span_join9 (testY13 25 17) 8316 8328 8444
    (span_checked9 (testY13 25 17) 8316 12 proof13_13item2856)
    (span_join9 (testY13 25 17) 8328 8330 8444
    (span_checked9 (testY13 25 17) 8328 2 proof13_13item2857)
    (span_checked9 (testY13 25 17) 8330 114 proof13_13item2858))))
    (span_join9 (testY13 25 17) 8444 8460 8510
    (span_join9 (testY13 25 17) 8444 8450 8460
    (span_checked9 (testY13 25 17) 8444 6 proof13_13item2859)
    (span_checked9 (testY13 25 17) 8450 10 proof13_13item2860))
    (span_join9 (testY13 25 17) 8460 8468 8510
    (span_checked9 (testY13 25 17) 8460 8 proof13_13item2861)
    (span_join9 (testY13 25 17) 8468 8496 8510
    (span_checked9 (testY13 25 17) 8468 28 proof13_13item2862)
    (span_checked9 (testY13 25 17) 8496 14 proof13_13item2863)))))))
    (span_join9 (testY13 25 17) 8510 8754 9044
    (span_join9 (testY13 25 17) 8510 8646 8754
    (span_join9 (testY13 25 17) 8510 8526 8646
    (span_join9 (testY13 25 17) 8510 8516 8526
    (span_join9 (testY13 25 17) 8510 8514 8516
    (span_checked9 (testY13 25 17) 8510 4 proof13_13item2864)
    (span_checked9 (testY13 25 17) 8514 2 proof13_13item2865))
    (span_join9 (testY13 25 17) 8516 8520 8526
    (span_checked9 (testY13 25 17) 8516 4 proof13_13item2866)
    (span_checked9 (testY13 25 17) 8520 6 proof13_13item2867)))
    (span_join9 (testY13 25 17) 8526 8558 8646
    (span_join9 (testY13 25 17) 8526 8538 8558
    (span_checked9 (testY13 25 17) 8526 12 proof13_13item2868)
    (span_checked9 (testY13 25 17) 8538 20 proof13_13item2869))
    (span_join9 (testY13 25 17) 8558 8604 8646
    (span_checked9 (testY13 25 17) 8558 46 proof13_13item2870)
    (span_join9 (testY13 25 17) 8604 8628 8646
    (span_checked9 (testY13 25 17) 8604 24 proof13_13item2871)
    (span_checked9 (testY13 25 17) 8628 18 proof13_13item2872)))))
    (span_join9 (testY13 25 17) 8646 8696 8754
    (span_join9 (testY13 25 17) 8646 8666 8696
    (span_join9 (testY13 25 17) 8646 8660 8666
    (span_checked9 (testY13 25 17) 8646 14 proof13_13item2873)
    (span_checked9 (testY13 25 17) 8660 6 proof13_13item2874))
    (span_join9 (testY13 25 17) 8666 8670 8696
    (span_checked9 (testY13 25 17) 8666 4 proof13_13item2875)
    (span_join9 (testY13 25 17) 8670 8688 8696
    (span_checked9 (testY13 25 17) 8670 18 proof13_13item2876)
    (span_checked9 (testY13 25 17) 8688 8 proof13_13item2877))))
    (span_join9 (testY13 25 17) 8696 8724 8754
    (span_join9 (testY13 25 17) 8696 8708 8724
    (span_checked9 (testY13 25 17) 8696 12 proof13_13item2878)
    (span_checked9 (testY13 25 17) 8708 16 proof13_13item2879))
    (span_join9 (testY13 25 17) 8724 8738 8754
    (span_checked9 (testY13 25 17) 8724 14 proof13_13item2880)
    (span_join9 (testY13 25 17) 8738 8748 8754
    (span_checked9 (testY13 25 17) 8738 10 proof13_13item2881)
    (span_checked9 (testY13 25 17) 8748 6 proof13_13item2882))))))
    (span_join9 (testY13 25 17) 8754 8894 9044
    (span_join9 (testY13 25 17) 8754 8828 8894
    (span_join9 (testY13 25 17) 8754 8790 8828
    (span_join9 (testY13 25 17) 8754 8786 8790
    (span_checked9 (testY13 25 17) 8754 32 proof13_13item2883)
    (span_checked9 (testY13 25 17) 8786 4 proof13_13item2884))
    (span_join9 (testY13 25 17) 8790 8804 8828
    (span_checked9 (testY13 25 17) 8790 14 proof13_13item2885)
    (span_checked9 (testY13 25 17) 8804 24 proof13_13item2886)))
    (span_join9 (testY13 25 17) 8828 8856 8894
    (span_join9 (testY13 25 17) 8828 8834 8856
    (span_checked9 (testY13 25 17) 8828 6 proof13_13item2887)
    (span_checked9 (testY13 25 17) 8834 22 proof13_13item2888))
    (span_join9 (testY13 25 17) 8856 8874 8894
    (span_checked9 (testY13 25 17) 8856 18 proof13_13item2889)
    (span_join9 (testY13 25 17) 8874 8880 8894
    (span_checked9 (testY13 25 17) 8874 6 proof13_13item2890)
    (span_checked9 (testY13 25 17) 8880 14 proof13_13item2891)))))
    (span_join9 (testY13 25 17) 8894 8988 9044
    (span_join9 (testY13 25 17) 8894 8940 8988
    (span_join9 (testY13 25 17) 8894 8918 8940
    (span_checked9 (testY13 25 17) 8894 24 proof13_13item2892)
    (span_checked9 (testY13 25 17) 8918 22 proof13_13item2893))
    (span_join9 (testY13 25 17) 8940 8954 8988
    (span_checked9 (testY13 25 17) 8940 14 proof13_13item2894)
    (span_join9 (testY13 25 17) 8954 8960 8988
    (span_checked9 (testY13 25 17) 8954 6 proof13_13item2895)
    (span_checked9 (testY13 25 17) 8960 28 proof13_13item2896))))
    (span_join9 (testY13 25 17) 8988 9020 9044
    (span_join9 (testY13 25 17) 8988 9006 9020
    (span_checked9 (testY13 25 17) 8988 18 proof13_13item2897)
    (span_checked9 (testY13 25 17) 9006 14 proof13_13item2898))
    (span_join9 (testY13 25 17) 9020 9024 9044
    (span_checked9 (testY13 25 17) 9020 4 proof13_13item2899)
    (span_join9 (testY13 25 17) 9024 9038 9044
    (span_checked9 (testY13 25 17) 9024 14 proof13_13item2900)
    (span_checked9 (testY13 25 17) 9038 6 proof13_13item2901))))))))
    (span_join9 (testY13 25 17) 9044 9956 22951
    (span_join9 (testY13 25 17) 9044 9318 9956
    (span_join9 (testY13 25 17) 9044 9144 9318
    (span_join9 (testY13 25 17) 9044 9108 9144
    (span_join9 (testY13 25 17) 9044 9066 9108
    (span_join9 (testY13 25 17) 9044 9048 9066
    (span_checked9 (testY13 25 17) 9044 4 proof13_13item2902)
    (span_checked9 (testY13 25 17) 9048 18 proof13_13item2903))
    (span_join9 (testY13 25 17) 9066 9084 9108
    (span_checked9 (testY13 25 17) 9066 18 proof13_13item2904)
    (span_checked9 (testY13 25 17) 9084 24 proof13_13item2905)))
    (span_join9 (testY13 25 17) 9108 9116 9144
    (span_join9 (testY13 25 17) 9108 9114 9116
    (span_checked9 (testY13 25 17) 9108 6 proof13_13item2906)
    (span_checked9 (testY13 25 17) 9114 2 proof13_13item2907))
    (span_join9 (testY13 25 17) 9116 9126 9144
    (span_checked9 (testY13 25 17) 9116 10 proof13_13item2908)
    (span_join9 (testY13 25 17) 9126 9128 9144
    (span_checked9 (testY13 25 17) 9126 2 proof13_13item2909)
    (span_checked9 (testY13 25 17) 9128 16 proof13_13item2910)))))
    (span_join9 (testY13 25 17) 9144 9170 9318
    (span_join9 (testY13 25 17) 9144 9156 9170
    (span_join9 (testY13 25 17) 9144 9150 9156
    (span_checked9 (testY13 25 17) 9144 6 proof13_13item2911)
    (span_checked9 (testY13 25 17) 9150 6 proof13_13item2912))
    (span_join9 (testY13 25 17) 9156 9164 9170
    (span_checked9 (testY13 25 17) 9156 8 proof13_13item2913)
    (span_checked9 (testY13 25 17) 9164 6 proof13_13item2914)))
    (span_join9 (testY13 25 17) 9170 9230 9318
    (span_join9 (testY13 25 17) 9170 9200 9230
    (span_checked9 (testY13 25 17) 9170 30 proof13_13item2915)
    (span_checked9 (testY13 25 17) 9200 30 proof13_13item2916))
    (span_join9 (testY13 25 17) 9230 9258 9318
    (span_checked9 (testY13 25 17) 9230 28 proof13_13item2917)
    (span_join9 (testY13 25 17) 9258 9296 9318
    (span_checked9 (testY13 25 17) 9258 38 proof13_13item2918)
    (span_checked9 (testY13 25 17) 9296 22 proof13_13item2919))))))
    (span_join9 (testY13 25 17) 9318 9618 9956
    (span_join9 (testY13 25 17) 9318 9486 9618
    (span_join9 (testY13 25 17) 9318 9378 9486
    (span_join9 (testY13 25 17) 9318 9356 9378
    (span_checked9 (testY13 25 17) 9318 38 proof13_13item2920)
    (span_checked9 (testY13 25 17) 9356 22 proof13_13item2921))
    (span_join9 (testY13 25 17) 9378 9398 9486
    (span_checked9 (testY13 25 17) 9378 20 proof13_13item2922)
    (span_checked9 (testY13 25 17) 9398 88 proof13_13item2923)))
    (span_join9 (testY13 25 17) 9486 9518 9618
    (span_join9 (testY13 25 17) 9486 9504 9518
    (span_checked9 (testY13 25 17) 9486 18 proof13_13item2924)
    (span_checked9 (testY13 25 17) 9504 14 proof13_13item2925))
    (span_join9 (testY13 25 17) 9518 9560 9618
    (span_checked9 (testY13 25 17) 9518 42 proof13_13item2926)
    (span_join9 (testY13 25 17) 9560 9578 9618
    (span_checked9 (testY13 25 17) 9560 18 proof13_13item2927)
    (span_checked9 (testY13 25 17) 9578 40 proof13_13item2928)))))
    (span_join9 (testY13 25 17) 9618 9744 9956
    (span_join9 (testY13 25 17) 9618 9654 9744
    (span_join9 (testY13 25 17) 9618 9644 9654
    (span_checked9 (testY13 25 17) 9618 26 proof13_13item2929)
    (span_checked9 (testY13 25 17) 9644 10 proof13_13item2930))
    (span_join9 (testY13 25 17) 9654 9714 9744
    (span_checked9 (testY13 25 17) 9654 60 proof13_13item2931)
    (span_join9 (testY13 25 17) 9714 9728 9744
    (span_checked9 (testY13 25 17) 9714 14 proof13_13item2932)
    (span_checked9 (testY13 25 17) 9728 16 proof13_13item2933))))
    (span_join9 (testY13 25 17) 9744 9830 9956
    (span_join9 (testY13 25 17) 9744 9776 9830
    (span_checked9 (testY13 25 17) 9744 32 proof13_13item2934)
    (span_checked9 (testY13 25 17) 9776 54 proof13_13item2935))
    (span_join9 (testY13 25 17) 9830 9858 9956
    (span_checked9 (testY13 25 17) 9830 28 proof13_13item2936)
    (span_join9 (testY13 25 17) 9858 9926 9956
    (span_checked9 (testY13 25 17) 9858 68 proof13_13item2937)
    (span_checked9 (testY13 25 17) 9926 30 proof13_13item2938)))))))
    (span_join9 (testY13 25 17) 9956 10850 22951
    (span_join9 (testY13 25 17) 9956 10346 10850
    (span_join9 (testY13 25 17) 9956 10116 10346
    (span_join9 (testY13 25 17) 9956 10014 10116
    (span_join9 (testY13 25 17) 9956 9986 10014
    (span_checked9 (testY13 25 17) 9956 30 proof13_13item2939)
    (span_checked9 (testY13 25 17) 9986 28 proof13_13item2940))
    (span_join9 (testY13 25 17) 10014 10074 10116
    (span_checked9 (testY13 25 17) 10014 60 proof13_13item2941)
    (span_checked9 (testY13 25 17) 10074 42 proof13_13item2942)))
    (span_join9 (testY13 25 17) 10116 10178 10346
    (span_join9 (testY13 25 17) 10116 10148 10178
    (span_checked9 (testY13 25 17) 10116 32 proof13_13item2943)
    (span_checked9 (testY13 25 17) 10148 30 proof13_13item2944))
    (span_join9 (testY13 25 17) 10178 10238 10346
    (span_checked9 (testY13 25 17) 10178 60 proof13_13item2945)
    (span_join9 (testY13 25 17) 10238 10274 10346
    (span_checked9 (testY13 25 17) 10238 36 proof13_13item2946)
    (span_checked9 (testY13 25 17) 10274 72 proof13_13item2947)))))
    (span_join9 (testY13 25 17) 10346 10584 10850
    (span_join9 (testY13 25 17) 10346 10428 10584
    (span_join9 (testY13 25 17) 10346 10376 10428
    (span_checked9 (testY13 25 17) 10346 30 proof13_13item2948)
    (span_checked9 (testY13 25 17) 10376 52 proof13_13item2949))
    (span_join9 (testY13 25 17) 10428 10500 10584
    (span_checked9 (testY13 25 17) 10428 72 proof13_13item2950)
    (span_join9 (testY13 25 17) 10500 10550 10584
    (span_checked9 (testY13 25 17) 10500 50 proof13_13item2951)
    (span_checked9 (testY13 25 17) 10550 34 proof13_13item2952))))
    (span_join9 (testY13 25 17) 10584 10698 10850
    (span_join9 (testY13 25 17) 10584 10634 10698
    (span_checked9 (testY13 25 17) 10584 50 proof13_13item2953)
    (span_checked9 (testY13 25 17) 10634 64 proof13_13item2954))
    (span_join9 (testY13 25 17) 10698 10784 10850
    (span_checked9 (testY13 25 17) 10698 86 proof13_13item2955)
    (span_join9 (testY13 25 17) 10784 10808 10850
    (span_checked9 (testY13 25 17) 10784 24 proof13_13item2956)
    (span_checked9 (testY13 25 17) 10808 42 proof13_13item2957))))))
    (span_join9 (testY13 25 17) 10850 11600 22951
    (span_join9 (testY13 25 17) 10850 11184 11600
    (span_join9 (testY13 25 17) 10850 11006 11184
    (span_join9 (testY13 25 17) 10850 10910 11006
    (span_checked9 (testY13 25 17) 10850 60 proof13_13item2958)
    (span_checked9 (testY13 25 17) 10910 96 proof13_13item2959))
    (span_join9 (testY13 25 17) 11006 11078 11184
    (span_checked9 (testY13 25 17) 11006 72 proof13_13item2960)
    (span_checked9 (testY13 25 17) 11078 106 proof13_13item2961)))
    (span_join9 (testY13 25 17) 11184 11310 11600
    (span_join9 (testY13 25 17) 11184 11240 11310
    (span_checked9 (testY13 25 17) 11184 56 proof13_13item2962)
    (span_checked9 (testY13 25 17) 11240 70 proof13_13item2963))
    (span_join9 (testY13 25 17) 11310 11408 11600
    (span_checked9 (testY13 25 17) 11310 98 proof13_13item2964)
    (span_join9 (testY13 25 17) 11408 11510 11600
    (span_checked9 (testY13 25 17) 11408 102 proof13_13item2965)
    (span_checked9 (testY13 25 17) 11510 90 proof13_13item2966)))))
    (span_join9 (testY13 25 17) 11600 12114 22951
    (span_join9 (testY13 25 17) 11600 11804 12114
    (span_join9 (testY13 25 17) 11600 11748 11804
    (span_checked9 (testY13 25 17) 11600 148 proof13_13item2967)
    (span_checked9 (testY13 25 17) 11748 56 proof13_13item2968))
    (span_join9 (testY13 25 17) 11804 11900 12114
    (span_checked9 (testY13 25 17) 11804 96 proof13_13item2969)
    (span_join9 (testY13 25 17) 11900 11996 12114
    (span_checked9 (testY13 25 17) 11900 96 proof13_13item2970)
    (span_checked9 (testY13 25 17) 11996 118 proof13_13item2971))))
    (span_join9 (testY13 25 17) 12114 12626 22951
    (span_join9 (testY13 25 17) 12114 12338 12626
    (span_checked9 (testY13 25 17) 12114 224 proof13_13item2972)
    (span_checked9 (testY13 25 17) 12338 288 proof13_13item2973))
    (span_join9 (testY13 25 17) 12626 16683 22951
    (span_checked9 (testY13 25 17) 12626 4057 proof13_13item2974)
    (span_join9 (testY13 25 17) 16683 22183 22951
    (span_checked9 (testY13 25 17) 16683 5500 proof13_13item2975)
    (span_checked9 (testY13 25 17) 22183 768 proof13_13item2976))))))))))))
    (span_checked9 (testX13 25) 8 43 proof13_13item2977)))

theorem low13Level26 : Span9 layer13 26 27 :=
  spanLayer13 26 53 (by decide +kernel)
  (span_join9 (testX13 26) 0 10 53
    (span_checked9 (testX13 26) 0 10 proof13_13item2978)
    (span_checked9 (testX13 26) 10 43 proof13_13item2979))

theorem low13Level27 : Span9 layer13 27 28 :=
  spanLayer13 27 55 (by decide +kernel)
  (span_join9 (testX13 27) 0 8 55
    (span_checked9 (testX13 27) 0 8 proof13_13item2980)
    (span_join9 (testX13 27) 8 9 55
    (spanXofY13 27 8 19 196 982 (by decide +kernel)
  (span_join9 (testY13 27 19) 196 210 1178
    (span_join9 (testY13 27 19) 196 198 210
    (span_checked9 (testY13 27 19) 196 2 proof13_13item2981)
    (span_join9 (testY13 27 19) 198 199 210
    (spanYofT13 27 19 198 397 8520 25524 (by decide +kernel)
  sweepPrefix13_27_19_397_8520)
    (span_checked9 (testY13 27 19) 199 11 proof13_13item2982)))
    (span_join9 (testY13 27 19) 210 278 1178
    (span_checked9 (testY13 27 19) 210 68 proof13_13item2983)
    (span_join9 (testY13 27 19) 278 426 1178
    (span_checked9 (testY13 27 19) 278 148 proof13_13item2984)
    (span_checked9 (testY13 27 19) 426 752 proof13_13item2985)))))
    (span_checked9 (testX13 27) 9 46 proof13_13item2986)))

theorem low13Level28 : Span9 layer13 28 29 :=
  spanLayer13 28 57 (by decide +kernel)
  (span_checked9 (testX13 28) 0 57 proof13_13item2987)

theorem low13Level29 : Span9 layer13 29 30 :=
  spanLayer13 29 59 (by decide +kernel)
  (span_checked9 (testX13 29) 0 59 proof13_13item2988)

theorem low13Level30 : Span9 layer13 30 31 :=
  spanLayer13 30 61 (by decide +kernel)
  (span_join9 (testX13 30) 0 25 61
    (span_checked9 (testX13 30) 0 25 proof13_13item2989)
    (span_checked9 (testX13 30) 25 36 proof13_13item2990))

theorem low13Level31 : Span9 layer13 31 32 :=
  spanLayer13 31 63 (by decide +kernel)
  (span_join9 (testX13 31) 0 13 63
    (span_checked9 (testX13 31) 0 13 proof13_13item2991)
    (span_checked9 (testX13 31) 13 50 proof13_13item2992))

theorem low13Level32 : Span9 layer13 32 33 :=
  spanLayer13 32 65 (by decide +kernel)
  (span_join9 (testX13 32) 0 10 65
    (span_checked9 (testX13 32) 0 10 proof13_13item2993)
    (span_join9 (testX13 32) 10 11 65
    (spanXofY13 32 10 23 151 757 (by decide +kernel)
  (span_join9 (testY13 32 23) 151 320 908
    (span_checked9 (testY13 32 23) 151 169 proof13_13item2994)
    (span_checked9 (testY13 32 23) 320 588 proof13_13item2995)))
    (span_checked9 (testX13 32) 11 54 proof13_13item2996)))

theorem low13Level33 : Span9 layer13 33 34 :=
  spanLayer13 33 67 (by decide +kernel)
  (span_join9 (testX13 33) 0 10 67
    (span_checked9 (testX13 33) 0 10 proof13_13item2997)
    (span_join9 (testX13 33) 10 11 67
    (spanXofY13 33 10 23 355 1773 (by decide +kernel)
  (span_join9 (testY13 33 23) 355 382 2128
    (span_join9 (testY13 33 23) 355 366 382
    (span_checked9 (testY13 33 23) 355 11 proof13_13item2998)
    (span_join9 (testY13 33 23) 366 367 382
    (spanYofT13 33 23 366 733 5522 16545 (by decide +kernel)
  sweepPrefix13_33_23_733_5522)
    (span_checked9 (testY13 33 23) 367 15 proof13_13item2999)))
    (span_join9 (testY13 33 23) 382 485 2128
    (span_checked9 (testY13 33 23) 382 103 proof13_13item3000)
    (span_join9 (testY13 33 23) 485 690 2128
    (span_checked9 (testY13 33 23) 485 205 proof13_13item3001)
    (span_checked9 (testY13 33 23) 690 1438 proof13_13item3002)))))
    (span_checked9 (testX13 33) 11 56 proof13_13item3003)))

theorem low13Level34 : Span9 layer13 34 35 :=
  spanLayer13 34 69 (by decide +kernel)
  (span_join9 (testX13 34) 0 32 69
    (span_checked9 (testX13 34) 0 32 proof13_13item3004)
    (span_checked9 (testX13 34) 32 37 proof13_13item3005))

theorem low13Level35 : Span9 layer13 35 36 :=
  spanLayer13 35 72 (by decide +kernel)
  (span_join9 (testX13 35) 0 20 72
    (span_checked9 (testX13 35) 0 20 proof13_13item3006)
    (span_checked9 (testX13 35) 20 52 proof13_13item3007))

theorem low13Level36 : Span9 layer13 36 37 :=
  spanLayer13 36 74 (by decide +kernel)
  (span_join9 (testX13 36) 0 19 74
    (span_checked9 (testX13 36) 0 19 proof13_13item3008)
    (span_checked9 (testX13 36) 19 55 proof13_13item3009))

theorem low13Level37 : Span9 layer13 37 38 :=
  spanLayer13 37 76 (by decide +kernel)
  (span_join9 (testX13 37) 0 14 76
    (span_checked9 (testX13 37) 0 14 proof13_13item3010)
    (span_join9 (testX13 37) 14 20 76
    (span_checked9 (testX13 37) 14 6 proof13_13item3011)
    (span_checked9 (testX13 37) 20 56 proof13_13item3012)))

theorem low13Level38 : Span9 layer13 38 39 :=
  spanLayer13 38 78 (by decide +kernel)
  (span_join9 (testX13 38) 0 14 78
    (span_join9 (testX13 38) 0 13 14
    (span_checked9 (testX13 38) 0 13 proof13_13item3013)
    (spanXofY13 38 13 29 89 449 (by decide +kernel)
  (span_join9 (testY13 38 29) 89 168 538
    (span_checked9 (testY13 38 29) 89 79 proof13_13item3014)
    (span_checked9 (testY13 38 29) 168 370 proof13_13item3015))))
    (span_join9 (testX13 38) 14 25 78
    (span_checked9 (testX13 38) 14 11 proof13_13item3016)
    (span_checked9 (testX13 38) 25 53 proof13_13item3017)))

theorem low13Level39 : Span9 layer13 39 40 :=
  spanLayer13 39 80 (by decide +kernel)
  (span_join9 (testX13 39) 0 14 80
    (span_checked9 (testX13 39) 0 14 proof13_13item3018)
    (span_join9 (testX13 39) 14 28 80
    (span_checked9 (testX13 39) 14 14 proof13_13item3019)
    (span_checked9 (testX13 39) 28 52 proof13_13item3020)))

theorem low13Level40 : Span9 layer13 40 41 :=
  spanLayer13 40 82 (by decide +kernel)
  (span_join9 (testX13 40) 0 14 82
    (span_join9 (testX13 40) 0 13 14
    (span_checked9 (testX13 40) 0 13 proof13_13item3021)
    (spanXofY13 40 13 29 169 845 (by decide +kernel)
  (span_join9 (testY13 40 29) 169 210 1014
    (span_checked9 (testY13 40 29) 169 41 proof13_13item3022)
    (span_checked9 (testY13 40 29) 210 804 proof13_13item3023))))
    (span_join9 (testX13 40) 14 20 82
    (span_checked9 (testX13 40) 14 6 proof13_13item3024)
    (span_checked9 (testX13 40) 20 62 proof13_13item3025)))

theorem low13Level41 : Span9 layer13 41 42 :=
  spanLayer13 41 84 (by decide +kernel)
  (span_join9 (testX13 41) 0 14 84
    (span_join9 (testX13 41) 0 13 14
    (span_checked9 (testX13 41) 0 13 proof13_13item3026)
    (spanXofY13 41 13 29 286 1431 (by decide +kernel)
  (span_join9 (testY13 41 29) 286 289 1717
    (span_join9 (testY13 41 29) 286 288 289
    (span_checked9 (testY13 41 29) 286 2 proof13_13item3027)
    (spanYofT13 41 29 288 577 16308 48876 (by decide +kernel)
  sweepPrefix13_41_29_577_16308))
    (span_join9 (testY13 41 29) 289 338 1717
    (span_checked9 (testY13 41 29) 289 49 proof13_13item3028)
    (span_join9 (testY13 41 29) 338 704 1717
    (span_checked9 (testY13 41 29) 338 366 proof13_13item3029)
    (span_checked9 (testY13 41 29) 704 1013 proof13_13item3030))))))
    (span_join9 (testX13 41) 14 20 84
    (span_checked9 (testX13 41) 14 6 proof13_13item3031)
    (span_checked9 (testX13 41) 20 64 proof13_13item3032)))

theorem low13Level42 : Span9 layer13 42 43 :=
  spanLayer13 42 86 (by decide +kernel)
  (span_join9 (testX13 42) 0 14 86
    (span_join9 (testX13 42) 0 13 14
    (span_checked9 (testX13 42) 0 13 proof13_13item3033)
    (spanXofY13 42 13 29 844 4216 (by decide +kernel)
  (span_join9 (testY13 42 29) 844 986 5060
    (span_join9 (testY13 42 29) 844 888 986
    (span_join9 (testY13 42 29) 844 861 888
    (span_join9 (testY13 42 29) 844 855 861
    (span_join9 (testY13 42 29) 844 854 855
    (span_checked9 (testY13 42 29) 844 10 proof13_13item3034)
    (spanYofT13 42 29 854 1709 32949 98758 (by decide +kernel)
  sweepPrefix13_42_29_1709_32949))
    (span_join9 (testY13 42 29) 855 860 861
    (span_checked9 (testY13 42 29) 855 5 proof13_13item3035)
    (spanYofT13 42 29 860 1721 21429 64230 (by decide +kernel)
  sweepPrefix13_42_29_1721_21429)))
    (span_join9 (testY13 42 29) 861 867 888
    (span_join9 (testY13 42 29) 861 866 867
    (span_checked9 (testY13 42 29) 861 5 proof13_13item3036)
    (spanYofT13 42 29 866 1733 15935 47763 (by decide +kernel)
  sweepPrefix13_42_29_1733_15935))
    (span_join9 (testY13 42 29) 867 870 888
    (span_checked9 (testY13 42 29) 867 3 proof13_13item3037)
    (span_join9 (testY13 42 29) 870 871 888
    (spanYofT13 42 29 870 1741 13632 40859 (by decide +kernel)
  sweepPrefix13_42_29_1741_13632)
    (span_checked9 (testY13 42 29) 871 17 proof13_13item3038)))))
    (span_join9 (testY13 42 29) 888 936 986
    (span_join9 (testY13 42 29) 888 900 936
    (span_join9 (testY13 42 29) 888 889 900
    (spanYofT13 42 29 888 1777 8341 25001 (by decide +kernel)
  sweepPrefix13_42_29_1777_8341)
    (span_checked9 (testY13 42 29) 889 11 proof13_13item3039))
    (span_join9 (testY13 42 29) 900 901 936
    (spanYofT13 42 29 900 1801 6672 19999 (by decide +kernel)
  sweepPrefix13_42_29_1801_6672)
    (span_checked9 (testY13 42 29) 901 35 proof13_13item3040)))
    (span_join9 (testY13 42 29) 936 950 986
    (span_join9 (testY13 42 29) 936 938 950
    (span_checked9 (testY13 42 29) 936 2 proof13_13item3041)
    (span_checked9 (testY13 42 29) 938 12 proof13_13item3042))
    (span_join9 (testY13 42 29) 950 956 986
    (span_checked9 (testY13 42 29) 950 6 proof13_13item3043)
    (span_join9 (testY13 42 29) 956 966 986
    (span_checked9 (testY13 42 29) 956 10 proof13_13item3044)
    (span_checked9 (testY13 42 29) 966 20 proof13_13item3045))))))
    (span_join9 (testY13 42 29) 986 1196 5060
    (span_join9 (testY13 42 29) 986 1056 1196
    (span_join9 (testY13 42 29) 986 1008 1056
    (span_join9 (testY13 42 29) 986 996 1008
    (span_checked9 (testY13 42 29) 986 10 proof13_13item3046)
    (span_checked9 (testY13 42 29) 996 12 proof13_13item3047))
    (span_join9 (testY13 42 29) 1008 1040 1056
    (span_checked9 (testY13 42 29) 1008 32 proof13_13item3048)
    (span_checked9 (testY13 42 29) 1040 16 proof13_13item3049)))
    (span_join9 (testY13 42 29) 1056 1080 1196
    (span_join9 (testY13 42 29) 1056 1070 1080
    (span_checked9 (testY13 42 29) 1056 14 proof13_13item3050)
    (span_checked9 (testY13 42 29) 1070 10 proof13_13item3051))
    (span_join9 (testY13 42 29) 1080 1136 1196
    (span_checked9 (testY13 42 29) 1080 56 proof13_13item3052)
    (span_join9 (testY13 42 29) 1136 1154 1196
    (span_checked9 (testY13 42 29) 1136 18 proof13_13item3053)
    (span_checked9 (testY13 42 29) 1154 42 proof13_13item3054)))))
    (span_join9 (testY13 42 29) 1196 1568 5060
    (span_join9 (testY13 42 29) 1196 1374 1568
    (span_join9 (testY13 42 29) 1196 1279 1374
    (span_checked9 (testY13 42 29) 1196 83 proof13_13item3055)
    (span_checked9 (testY13 42 29) 1279 95 proof13_13item3056))
    (span_join9 (testY13 42 29) 1374 1430 1568
    (span_checked9 (testY13 42 29) 1374 56 proof13_13item3057)
    (span_checked9 (testY13 42 29) 1430 138 proof13_13item3058)))
    (span_join9 (testY13 42 29) 1568 1848 5060
    (span_join9 (testY13 42 29) 1568 1730 1848
    (span_checked9 (testY13 42 29) 1568 162 proof13_13item3059)
    (span_checked9 (testY13 42 29) 1730 118 proof13_13item3060))
    (span_join9 (testY13 42 29) 1848 2148 5060
    (span_checked9 (testY13 42 29) 1848 300 proof13_13item3061)
    (span_join9 (testY13 42 29) 2148 4341 5060
    (span_checked9 (testY13 42 29) 2148 2193 proof13_13item3062)
    (span_checked9 (testY13 42 29) 4341 719 proof13_13item3063)))))))))
    (span_join9 (testX13 42) 14 15 86
    (spanXofY13 42 14 31 139 698 (by decide +kernel)
  (span_join9 (testY13 42 31) 139 141 837
    (span_join9 (testY13 42 31) 139 140 141
    (span_checked9 (testY13 42 31) 139 1 proof13_13item3064)
    (spanYofT13 42 31 140 281 7447 22322 (by decide +kernel)
  sweepPrefix13_42_31_281_7447))
    (span_join9 (testY13 42 31) 141 228 837
    (span_checked9 (testY13 42 31) 141 87 proof13_13item3065)
    (span_checked9 (testY13 42 31) 228 609 proof13_13item3066))))
    (span_join9 (testX13 42) 15 22 86
    (span_checked9 (testX13 42) 15 7 proof13_13item3067)
    (span_checked9 (testX13 42) 22 64 proof13_13item3068))))

theorem low13Level43 : Span9 layer13 43 44 :=
  spanLayer13 43 88 (by decide +kernel)
  (span_join9 (testX13 43) 0 15 88
    (span_join9 (testX13 43) 0 14 15
    (span_checked9 (testX13 43) 0 14 proof13_13item3069)
    (spanXofY13 43 14 31 201 1005 (by decide +kernel)
  (span_join9 (testY13 43 31) 201 224 1206
    (span_checked9 (testY13 43 31) 201 23 proof13_13item3070)
    (span_join9 (testY13 43 31) 224 590 1206
    (span_checked9 (testY13 43 31) 224 366 proof13_13item3071)
    (span_checked9 (testY13 43 31) 590 616 proof13_13item3072)))))
    (span_join9 (testX13 43) 15 28 88
    (span_checked9 (testX13 43) 15 13 proof13_13item3073)
    (span_checked9 (testX13 43) 28 60 proof13_13item3074)))

theorem low13Level44 : Span9 layer13 44 45 :=
  spanLayer13 44 90 (by decide +kernel)
  (span_join9 (testX13 44) 0 15 90
    (span_join9 (testX13 44) 0 14 15
    (span_checked9 (testX13 44) 0 14 proof13_13item3075)
    (spanXofY13 44 14 31 348 1738 (by decide +kernel)
  (span_join9 (testY13 44 31) 348 426 2086
    (span_join9 (testY13 44 31) 348 380 426
    (span_checked9 (testY13 44 31) 348 32 proof13_13item3076)
    (span_checked9 (testY13 44 31) 380 46 proof13_13item3077))
    (span_join9 (testY13 44 31) 426 716 2086
    (span_checked9 (testY13 44 31) 426 290 proof13_13item3078)
    (span_checked9 (testY13 44 31) 716 1370 proof13_13item3079)))))
    (span_join9 (testX13 44) 15 38 90
    (span_checked9 (testX13 44) 15 23 proof13_13item3080)
    (span_checked9 (testX13 44) 38 52 proof13_13item3081)))

theorem low13Level45 : Span9 layer13 45 46 :=
  spanLayer13 45 92 (by decide +kernel)
  (span_join9 (testX13 45) 0 15 92
    (span_join9 (testX13 45) 0 14 15
    (span_checked9 (testX13 45) 0 14 proof13_13item3082)
    (spanXofY13 45 14 31 1149 5740 (by decide +kernel)
  (span_join9 (testY13 45 31) 1149 1238 6889
    (span_join9 (testY13 45 31) 1149 1190 1238
    (span_join9 (testY13 45 31) 1149 1167 1190
    (span_join9 (testY13 45 31) 1149 1155 1167
    (span_join9 (testY13 45 31) 1149 1154 1155
    (span_checked9 (testY13 45 31) 1149 5 proof13_13item3083)
    (spanYofT13 45 31 1154 2309 112014 335756 (by decide +kernel)
  sweepPrefix13_45_31_2309_112014))
    (span_join9 (testY13 45 31) 1155 1166 1167
    (span_checked9 (testY13 45 31) 1155 11 proof13_13item3084)
    (spanYofT13 45 31 1166 2333 37391 112077 (by decide +kernel)
  sweepPrefix13_45_31_2333_37391)))
    (span_join9 (testY13 45 31) 1167 1179 1190
    (span_join9 (testY13 45 31) 1167 1178 1179
    (span_checked9 (testY13 45 31) 1167 11 proof13_13item3085)
    (spanYofT13 45 31 1178 2357 22625 67818 (by decide +kernel)
  sweepPrefix13_45_31_2357_22625))
    (span_join9 (testY13 45 31) 1179 1188 1190
    (span_checked9 (testY13 45 31) 1179 9 proof13_13item3086)
    (span_join9 (testY13 45 31) 1188 1189 1190
    (spanYofT13 45 31 1188 2377 17101 51261 (by decide +kernel)
  sweepPrefix13_45_31_2377_17101)
    (span_checked9 (testY13 45 31) 1189 1 proof13_13item3087)))))
    (span_join9 (testY13 45 31) 1190 1197 1238
    (span_join9 (testY13 45 31) 1190 1194 1197
    (span_join9 (testY13 45 31) 1190 1191 1194
    (spanYofT13 45 31 1190 2381 16313 48897 (by decide +kernel)
  sweepPrefix13_45_31_2381_16313)
    (span_checked9 (testY13 45 31) 1191 3 proof13_13item3088))
    (span_join9 (testY13 45 31) 1194 1195 1197
    (spanYofT13 45 31 1194 2389 14942 44788 (by decide +kernel)
  sweepPrefix13_45_31_2389_14942)
    (span_join9 (testY13 45 31) 1195 1196 1197
    (span_checked9 (testY13 45 31) 1195 1 proof13_13item3089)
    (spanYofT13 45 31 1196 2393 14342 42991 (by decide +kernel)
  sweepPrefix13_45_31_2393_14342))))
    (span_join9 (testY13 45 31) 1197 1219 1238
    (span_join9 (testY13 45 31) 1197 1218 1219
    (span_checked9 (testY13 45 31) 1197 21 proof13_13item3090)
    (spanYofT13 45 31 1218 2437 10010 30006 (by decide +kernel)
  sweepPrefix13_45_31_2437_10010))
    (span_join9 (testY13 45 31) 1219 1220 1238
    (span_checked9 (testY13 45 31) 1219 1 proof13_13item3091)
    (span_join9 (testY13 45 31) 1220 1221 1238
    (spanYofT13 45 31 1220 2441 9748 29219 (by decide +kernel)
  sweepPrefix13_45_31_2441_9748)
    (span_checked9 (testY13 45 31) 1221 17 proof13_13item3092))))))
    (span_join9 (testY13 45 31) 1238 1524 6889
    (span_join9 (testY13 45 31) 1238 1344 1524
    (span_join9 (testY13 45 31) 1238 1278 1344
    (span_join9 (testY13 45 31) 1238 1239 1278
    (spanYofT13 45 31 1238 2477 7912 23715 (by decide +kernel)
  sweepPrefix13_45_31_2477_7912)
    (span_checked9 (testY13 45 31) 1239 39 proof13_13item3093))
    (span_join9 (testY13 45 31) 1278 1279 1344
    (spanYofT13 45 31 1278 2557 5653 16944 (by decide +kernel)
  sweepPrefix13_45_31_2557_5653)
    (span_join9 (testY13 45 31) 1279 1316 1344
    (span_checked9 (testY13 45 31) 1279 37 proof13_13item3094)
    (span_checked9 (testY13 45 31) 1316 28 proof13_13item3095))))
    (span_join9 (testY13 45 31) 1344 1388 1524
    (span_join9 (testY13 45 31) 1344 1370 1388
    (span_checked9 (testY13 45 31) 1344 26 proof13_13item3096)
    (span_checked9 (testY13 45 31) 1370 18 proof13_13item3097))
    (span_join9 (testY13 45 31) 1388 1418 1524
    (span_checked9 (testY13 45 31) 1388 30 proof13_13item3098)
    (span_join9 (testY13 45 31) 1418 1454 1524
    (span_checked9 (testY13 45 31) 1418 36 proof13_13item3099)
    (span_checked9 (testY13 45 31) 1454 70 proof13_13item3100)))))
    (span_join9 (testY13 45 31) 1524 2028 6889
    (span_join9 (testY13 45 31) 1524 1664 2028
    (span_join9 (testY13 45 31) 1524 1610 1664
    (span_checked9 (testY13 45 31) 1524 86 proof13_13item3101)
    (span_checked9 (testY13 45 31) 1610 54 proof13_13item3102))
    (span_join9 (testY13 45 31) 1664 1778 2028
    (span_checked9 (testY13 45 31) 1664 114 proof13_13item3103)
    (span_join9 (testY13 45 31) 1778 1850 2028
    (span_checked9 (testY13 45 31) 1778 72 proof13_13item3104)
    (span_checked9 (testY13 45 31) 1850 178 proof13_13item3105))))
    (span_join9 (testY13 45 31) 2028 2438 6889
    (span_join9 (testY13 45 31) 2028 2210 2438
    (span_checked9 (testY13 45 31) 2028 182 proof13_13item3106)
    (span_checked9 (testY13 45 31) 2210 228 proof13_13item3107))
    (span_join9 (testY13 45 31) 2438 2935 6889
    (span_checked9 (testY13 45 31) 2438 497 proof13_13item3108)
    (span_join9 (testY13 45 31) 2935 4183 6889
    (span_checked9 (testY13 45 31) 2935 1248 proof13_13item3109)
    (span_checked9 (testY13 45 31) 4183 2706 proof13_13item3110)))))))))
    (span_join9 (testX13 45) 15 25 92
    (span_checked9 (testX13 45) 15 10 proof13_13item3111)
    (span_checked9 (testX13 45) 25 67 proof13_13item3112)))

theorem low13Level46 : Span9 layer13 46 47 :=
  spanLayer13 46 94 (by decide +kernel)
  (span_checked9 (testX13 46) 0 94 proof13_13item3113)

theorem low13Level47 : Span9 layer13 47 48 :=
  spanLayer13 47 96 (by decide +kernel)
  (span_join9 (testX13 47) 0 20 96
    (span_checked9 (testX13 47) 0 20 proof13_13item3114)
    (span_checked9 (testX13 47) 20 76 proof13_13item3115))

theorem low13Level48 : Span9 layer13 48 49 :=
  spanLayer13 48 98 (by decide +kernel)
  (span_join9 (testX13 48) 0 40 98
    (span_checked9 (testX13 48) 0 40 proof13_13item3116)
    (span_checked9 (testX13 48) 40 58 proof13_13item3117))

theorem low13Level49 : Span9 layer13 49 50 :=
  spanLayer13 49 100 (by decide +kernel)
  (span_join9 (testX13 49) 0 19 100
    (span_checked9 (testX13 49) 0 19 proof13_13item3118)
    (span_join9 (testX13 49) 19 25 100
    (span_checked9 (testX13 49) 19 6 proof13_13item3119)
    (span_checked9 (testX13 49) 25 75 proof13_13item3120)))

theorem low13Level50 : Span9 layer13 50 51 :=
  spanLayer13 50 102 (by decide +kernel)
  (span_join9 (testX13 50) 0 20 102
    (span_checked9 (testX13 50) 0 20 proof13_13item3121)
    (span_join9 (testX13 50) 20 44 102
    (span_checked9 (testX13 50) 20 24 proof13_13item3122)
    (span_checked9 (testX13 50) 44 58 proof13_13item3123)))

theorem low13Level51 : Span9 layer13 51 52 :=
  spanLayer13 51 104 (by decide +kernel)
  (span_join9 (testX13 51) 0 18 104
    (span_join9 (testX13 51) 0 17 18
    (span_checked9 (testX13 51) 0 17 proof13_13item3124)
    (spanXofY13 51 17 37 218 1093 (by decide +kernel)
  (span_join9 (testY13 51 37) 218 516 1311
    (span_checked9 (testY13 51 37) 218 298 proof13_13item3125)
    (span_checked9 (testY13 51 37) 516 795 proof13_13item3126))))
    (span_join9 (testX13 51) 18 20 104
    (span_checked9 (testX13 51) 18 2 proof13_13item3127)
    (span_join9 (testX13 51) 20 34 104
    (span_checked9 (testX13 51) 20 14 proof13_13item3128)
    (span_checked9 (testX13 51) 34 70 proof13_13item3129))))

theorem low13Level52 : Span9 layer13 52 53 :=
  spanLayer13 52 106 (by decide +kernel)
  (span_join9 (testX13 52) 0 18 106
    (span_join9 (testX13 52) 0 17 18
    (span_checked9 (testX13 52) 0 17 proof13_13item3130)
    (spanXofY13 52 17 37 324 1621 (by decide +kernel)
  (span_join9 (testY13 52 37) 324 327 1945
    (span_join9 (testY13 52 37) 324 326 327
    (span_checked9 (testY13 52 37) 324 2 proof13_13item3131)
    (spanYofT13 52 37 326 653 21180 63494 (by decide +kernel)
  sweepPrefix13_52_37_653_21180))
    (span_join9 (testY13 52 37) 327 729 1945
    (span_checked9 (testY13 52 37) 327 402 proof13_13item3132)
    (span_checked9 (testY13 52 37) 729 1216 proof13_13item3133)))))
    (span_join9 (testX13 52) 18 28 106
    (span_checked9 (testX13 52) 18 10 proof13_13item3134)
    (span_checked9 (testX13 52) 28 78 proof13_13item3135)))

theorem low13Level53 : Span9 layer13 53 54 :=
  spanLayer13 53 109 (by decide +kernel)
  (span_join9 (testX13 53) 0 18 109
    (span_join9 (testX13 53) 0 17 18
    (span_checked9 (testX13 53) 0 17 proof13_13item3136)
    (spanXofY13 53 17 37 606 3032 (by decide +kernel)
  (span_join9 (testY13 53 37) 606 615 3638
    (span_join9 (testY13 53 37) 606 608 615
    (span_join9 (testY13 53 37) 606 607 608
    (spanYofT13 53 37 606 1213 1886981 5656874 (by decide +kernel)
  sweepPrefix13_53_37_1213_1886981)
    (span_checked9 (testY13 53 37) 607 1 proof13_13item3137))
    (span_join9 (testY13 53 37) 608 609 615
    (spanYofT13 53 37 608 1217 87998 263803 (by decide +kernel)
  sweepPrefix13_53_37_1217_87998)
    (span_join9 (testY13 53 37) 609 614 615
    (span_checked9 (testY13 53 37) 609 5 proof13_13item3138)
    (spanYofT13 53 37 614 1229 23019 69007 (by decide +kernel)
  sweepPrefix13_53_37_1229_23019))))
    (span_join9 (testY13 53 37) 615 619 3638
    (span_join9 (testY13 53 37) 615 618 619
    (span_checked9 (testY13 53 37) 615 3 proof13_13item3139)
    (spanYofT13 53 37 618 1237 15508 46491 (by decide +kernel)
  sweepPrefix13_53_37_1237_15508))
    (span_join9 (testY13 53 37) 619 938 3638
    (span_checked9 (testY13 53 37) 619 319 proof13_13item3140)
    (span_join9 (testY13 53 37) 938 1560 3638
    (span_checked9 (testY13 53 37) 938 622 proof13_13item3141)
    (span_checked9 (testY13 53 37) 1560 2078 proof13_13item3142)))))))
    (span_join9 (testX13 53) 18 22 109
    (span_checked9 (testX13 53) 18 4 proof13_13item3143)
    (span_join9 (testX13 53) 22 89 109
    (span_checked9 (testX13 53) 22 67 proof13_13item3144)
    (span_checked9 (testX13 53) 89 20 proof13_13item3145))))

theorem low13Level54 : Span9 layer13 54 55 :=
  spanLayer13 54 111 (by decide +kernel)
  (span_join9 (testX13 54) 0 20 111
    (span_join9 (testX13 54) 0 18 20
    (span_join9 (testX13 54) 0 17 18
    (span_checked9 (testX13 54) 0 17 proof13_13item3146)
    (spanXofY13 54 17 37 3761 18793 (by decide +kernel)
  (span_join9 (testY13 54 37) 3761 4638 22554
    (span_join9 (testY13 54 37) 3761 4149 4638
    (span_join9 (testY13 54 37) 3761 3950 4149
    (span_join9 (testY13 54 37) 3761 3841 3950
    (span_join9 (testY13 54 37) 3761 3786 3841
    (span_join9 (testY13 54 37) 3761 3769 3786
    (span_join9 (testY13 54 37) 3761 3765 3769
    (span_join9 (testY13 54 37) 3761 3764 3765
    (span_checked9 (testY13 54 37) 3761 3 proof13_13item3147)
    (spanYofT13 54 37 3764 7529 1856277 5564908 (by decide +kernel)
  sweepPrefix13_54_37_7529_1856277))
    (span_join9 (testY13 54 37) 3765 3768 3769
    (span_checked9 (testY13 54 37) 3765 3 proof13_13item3148)
    (spanYofT13 54 37 3768 7537 906955 2718947 (by decide +kernel)
  sweepPrefix13_54_37_7537_906955)))
    (span_join9 (testY13 54 37) 3769 3771 3786
    (span_join9 (testY13 54 37) 3769 3770 3771
    (span_checked9 (testY13 54 37) 3769 1 proof13_13item3149)
    (spanYofT13 54 37 3770 7541 722501 2165976 (by decide +kernel)
  sweepPrefix13_54_37_7541_722501))
    (span_join9 (testY13 54 37) 3771 3780 3786
    (span_checked9 (testY13 54 37) 3771 9 proof13_13item3150)
    (span_join9 (testY13 54 37) 3780 3781 3786
    (spanYofT13 54 37 3780 7561 358800 1075643 (by decide +kernel)
  sweepPrefix13_54_37_7561_358800)
    (span_checked9 (testY13 54 37) 3781 5 proof13_13item3151)))))
    (span_join9 (testY13 54 37) 3786 3810 3841
    (span_join9 (testY13 54 37) 3786 3794 3810
    (span_join9 (testY13 54 37) 3786 3787 3794
    (spanYofT13 54 37 3786 7573 275839 826935 (by decide +kernel)
  sweepPrefix13_54_37_7573_275839)
    (span_checked9 (testY13 54 37) 3787 7 proof13_13item3152))
    (span_join9 (testY13 54 37) 3794 3795 3810
    (spanYofT13 54 37 3794 7589 211023 632623 (by decide +kernel)
  sweepPrefix13_54_37_7589_211023)
    (span_checked9 (testY13 54 37) 3795 15 proof13_13item3153)))
    (span_join9 (testY13 54 37) 3810 3836 3841
    (span_join9 (testY13 54 37) 3810 3811 3836
    (spanYofT13 54 37 3810 7621 143847 431237 (by decide +kernel)
  sweepPrefix13_54_37_7621_143847)
    (span_checked9 (testY13 54 37) 3811 25 proof13_13item3154))
    (span_join9 (testY13 54 37) 3836 3837 3841
    (spanYofT13 54 37 3836 7673 95160 285279 (by decide +kernel)
  sweepPrefix13_54_37_7673_95160)
    (span_join9 (testY13 54 37) 3837 3840 3841
    (span_checked9 (testY13 54 37) 3837 3 proof13_13item3155)
    (spanYofT13 54 37 3840 7681 90485 271265 (by decide +kernel)
  sweepPrefix13_54_37_7681_90485))))))
    (span_join9 (testY13 54 37) 3841 3894 3950
    (span_join9 (testY13 54 37) 3841 3871 3894
    (span_join9 (testY13 54 37) 3841 3859 3871
    (span_join9 (testY13 54 37) 3841 3858 3859
    (span_checked9 (testY13 54 37) 3841 17 proof13_13item3156)
    (spanYofT13 54 37 3858 7717 74180 222383 (by decide +kernel)
  sweepPrefix13_54_37_7717_74180))
    (span_join9 (testY13 54 37) 3859 3870 3871
    (span_checked9 (testY13 54 37) 3859 11 proof13_13item3157)
    (spanYofT13 54 37 3870 7741 66279 198698 (by decide +kernel)
  sweepPrefix13_54_37_7741_66279)))
    (span_join9 (testY13 54 37) 3871 3877 3894
    (span_join9 (testY13 54 37) 3871 3876 3877
    (span_checked9 (testY13 54 37) 3871 5 proof13_13item3158)
    (spanYofT13 54 37 3876 7753 62943 188696 (by decide +kernel)
  sweepPrefix13_54_37_7753_62943))
    (span_join9 (testY13 54 37) 3877 3878 3894
    (span_checked9 (testY13 54 37) 3877 1 proof13_13item3159)
    (span_join9 (testY13 54 37) 3878 3879 3894
    (spanYofT13 54 37 3878 7757 61906 185589 (by decide +kernel)
  sweepPrefix13_54_37_7757_61906)
    (span_checked9 (testY13 54 37) 3879 15 proof13_13item3160)))))
    (span_join9 (testY13 54 37) 3894 3909 3950
    (span_join9 (testY13 54 37) 3894 3896 3909
    (span_join9 (testY13 54 37) 3894 3895 3896
    (spanYofT13 54 37 3894 7789 54729 164072 (by decide +kernel)
  sweepPrefix13_54_37_7789_54729)
    (span_checked9 (testY13 54 37) 3895 1 proof13_13item3161))
    (span_join9 (testY13 54 37) 3896 3897 3909
    (spanYofT13 54 37 3896 7793 53951 161738 (by decide +kernel)
  sweepPrefix13_54_37_7793_53951)
    (span_join9 (testY13 54 37) 3897 3908 3909
    (span_checked9 (testY13 54 37) 3897 11 proof13_13item3162)
    (spanYofT13 54 37 3908 7817 49724 149065 (by decide +kernel)
  sweepPrefix13_54_37_7817_49724))))
    (span_join9 (testY13 54 37) 3909 3921 3950
    (span_join9 (testY13 54 37) 3909 3920 3921
    (span_checked9 (testY13 54 37) 3909 11 proof13_13item3163)
    (spanYofT13 54 37 3920 7841 46131 138296 (by decide +kernel)
  sweepPrefix13_54_37_7841_46131))
    (span_join9 (testY13 54 37) 3921 3936 3950
    (span_checked9 (testY13 54 37) 3921 15 proof13_13item3164)
    (span_join9 (testY13 54 37) 3936 3937 3950
    (spanYofT13 54 37 3936 7873 42104 126224 (by decide +kernel)
  sweepPrefix13_54_37_7873_42104)
    (span_checked9 (testY13 54 37) 3937 13 proof13_13item3165)))))))
    (span_join9 (testY13 54 37) 3950 4046 4149
    (span_join9 (testY13 54 37) 3950 3997 4046
    (span_join9 (testY13 54 37) 3950 3968 3997
    (span_join9 (testY13 54 37) 3950 3966 3968
    (span_join9 (testY13 54 37) 3950 3951 3966
    (spanYofT13 54 37 3950 7901 39137 117330 (by decide +kernel)
  sweepPrefix13_54_37_7901_39137)
    (span_checked9 (testY13 54 37) 3951 15 proof13_13item3166))
    (span_join9 (testY13 54 37) 3966 3967 3968
    (spanYofT13 54 37 3966 7933 36241 108647 (by decide +kernel)
  sweepPrefix13_54_37_7933_36241)
    (span_checked9 (testY13 54 37) 3967 1 proof13_13item3167)))
    (span_join9 (testY13 54 37) 3968 3974 3997
    (span_join9 (testY13 54 37) 3968 3969 3974
    (spanYofT13 54 37 3968 7937 35910 107656 (by decide +kernel)
  sweepPrefix13_54_37_7937_35910)
    (span_checked9 (testY13 54 37) 3969 5 proof13_13item3168))
    (span_join9 (testY13 54 37) 3974 3975 3997
    (spanYofT13 54 37 3974 7949 34955 104793 (by decide +kernel)
  sweepPrefix13_54_37_7949_34955)
    (span_join9 (testY13 54 37) 3975 3996 3997
    (span_checked9 (testY13 54 37) 3975 21 proof13_13item3169)
    (spanYofT13 54 37 3996 7993 31870 95542 (by decide +kernel)
  sweepPrefix13_54_37_7993_31870)))))
    (span_join9 (testY13 54 37) 3997 4009 4046
    (span_join9 (testY13 54 37) 3997 4005 4009
    (span_join9 (testY13 54 37) 3997 4004 4005
    (span_checked9 (testY13 54 37) 3997 7 proof13_13item3170)
    (spanYofT13 54 37 4004 8009 30886 92592 (by decide +kernel)
  sweepPrefix13_54_37_8009_30886))
    (span_join9 (testY13 54 37) 4005 4008 4009
    (span_checked9 (testY13 54 37) 4005 3 proof13_13item3171)
    (spanYofT13 54 37 4008 8017 30418 91188 (by decide +kernel)
  sweepPrefix13_54_37_8017_30418)))
    (span_join9 (testY13 54 37) 4009 4035 4046
    (span_join9 (testY13 54 37) 4009 4034 4035
    (span_checked9 (testY13 54 37) 4009 25 proof13_13item3172)
    (spanYofT13 54 37 4034 8069 27708 83065 (by decide +kernel)
  sweepPrefix13_54_37_8069_27708))
    (span_join9 (testY13 54 37) 4035 4044 4046
    (span_checked9 (testY13 54 37) 4035 9 proof13_13item3173)
    (span_join9 (testY13 54 37) 4044 4045 4046
    (spanYofT13 54 37 4044 8089 26798 80337 (by decide +kernel)
  sweepPrefix13_54_37_8089_26798)
    (span_checked9 (testY13 54 37) 4045 1 proof13_13item3174))))))
    (span_join9 (testY13 54 37) 4046 4117 4149
    (span_join9 (testY13 54 37) 4046 4080 4117
    (span_join9 (testY13 54 37) 4046 4050 4080
    (span_join9 (testY13 54 37) 4046 4047 4050
    (spanYofT13 54 37 4046 8093 26623 79815 (by decide +kernel)
  sweepPrefix13_54_37_8093_26623)
    (span_checked9 (testY13 54 37) 4047 3 proof13_13item3175))
    (span_join9 (testY13 54 37) 4050 4051 4080
    (spanYofT13 54 37 4050 8101 26282 78790 (by decide +kernel)
  sweepPrefix13_54_37_8101_26282)
    (span_checked9 (testY13 54 37) 4051 29 proof13_13item3176)))
    (span_join9 (testY13 54 37) 4080 4104 4117
    (span_join9 (testY13 54 37) 4080 4081 4104
    (spanYofT13 54 37 4080 8161 23993 71928 (by decide +kernel)
  sweepPrefix13_54_37_8161_23993)
    (span_checked9 (testY13 54 37) 4081 23 proof13_13item3177))
    (span_join9 (testY13 54 37) 4104 4105 4117
    (spanYofT13 54 37 4104 8209 22449 67301 (by decide +kernel)
  sweepPrefix13_54_37_8209_22449)
    (span_join9 (testY13 54 37) 4105 4116 4117
    (span_checked9 (testY13 54 37) 4105 11 proof13_13item3178)
    (spanYofT13 54 37 4116 8233 21756 65221 (by decide +kernel)
  sweepPrefix13_54_37_8233_21756)))))
    (span_join9 (testY13 54 37) 4117 4136 4149
    (span_join9 (testY13 54 37) 4117 4119 4136
    (span_join9 (testY13 54 37) 4117 4118 4119
    (span_checked9 (testY13 54 37) 4117 1 proof13_13item3179)
    (spanYofT13 54 37 4118 8237 21645 64888 (by decide +kernel)
  sweepPrefix13_54_37_8237_21645))
    (span_join9 (testY13 54 37) 4119 4134 4136
    (span_checked9 (testY13 54 37) 4119 15 proof13_13item3180)
    (span_join9 (testY13 54 37) 4134 4135 4136
    (spanYofT13 54 37 4134 8269 20799 62352 (by decide +kernel)
  sweepPrefix13_54_37_8269_20799)
    (span_checked9 (testY13 54 37) 4135 1 proof13_13item3181))))
    (span_join9 (testY13 54 37) 4136 4146 4149
    (span_join9 (testY13 54 37) 4136 4137 4146
    (spanYofT13 54 37 4136 8273 20698 62050 (by decide +kernel)
  sweepPrefix13_54_37_8273_20698)
    (span_checked9 (testY13 54 37) 4137 9 proof13_13item3182))
    (span_join9 (testY13 54 37) 4146 4147 4149
    (spanYofT13 54 37 4146 8293 20210 60589 (by decide +kernel)
  sweepPrefix13_54_37_8293_20210)
    (span_join9 (testY13 54 37) 4147 4148 4149
    (span_checked9 (testY13 54 37) 4147 1 proof13_13item3183)
    (spanYofT13 54 37 4148 8297 20116 60305 (by decide +kernel)
  sweepPrefix13_54_37_8297_20116))))))))
    (span_join9 (testY13 54 37) 4149 4370 4638
    (span_join9 (testY13 54 37) 4149 4269 4370
    (span_join9 (testY13 54 37) 4149 4230 4269
    (span_join9 (testY13 54 37) 4149 4177 4230
    (span_join9 (testY13 54 37) 4149 4159 4177
    (span_join9 (testY13 54 37) 4149 4158 4159
    (span_checked9 (testY13 54 37) 4149 9 proof13_13item3184)
    (spanYofT13 54 37 4158 8317 19657 58931 (by decide +kernel)
  sweepPrefix13_54_37_8317_19657))
    (span_join9 (testY13 54 37) 4159 4176 4177
    (span_checked9 (testY13 54 37) 4159 17 proof13_13item3185)
    (spanYofT13 54 37 4176 8353 18888 56624 (by decide +kernel)
  sweepPrefix13_54_37_8353_18888)))
    (span_join9 (testY13 54 37) 4177 4189 4230
    (span_join9 (testY13 54 37) 4177 4188 4189
    (span_checked9 (testY13 54 37) 4177 11 proof13_13item3186)
    (spanYofT13 54 37 4188 8377 18411 55193 (by decide +kernel)
  sweepPrefix13_54_37_8377_18411))
    (span_join9 (testY13 54 37) 4189 4214 4230
    (span_checked9 (testY13 54 37) 4189 25 proof13_13item3187)
    (span_join9 (testY13 54 37) 4214 4215 4230
    (spanYofT13 54 37 4214 8429 17464 52354 (by decide +kernel)
  sweepPrefix13_54_37_8429_17464)
    (span_checked9 (testY13 54 37) 4215 15 proof13_13item3188)))))
    (span_join9 (testY13 54 37) 4230 4256 4269
    (span_join9 (testY13 54 37) 4230 4250 4256
    (span_join9 (testY13 54 37) 4230 4231 4250
    (spanYofT13 54 37 4230 8461 16933 50763 (by decide +kernel)
  sweepPrefix13_54_37_8461_16933)
    (span_checked9 (testY13 54 37) 4231 19 proof13_13item3189))
    (span_join9 (testY13 54 37) 4250 4251 4256
    (spanYofT13 54 37 4250 8501 16318 48921 (by decide +kernel)
  sweepPrefix13_54_37_8501_16318)
    (span_checked9 (testY13 54 37) 4251 5 proof13_13item3190)))
    (span_join9 (testY13 54 37) 4256 4260 4269
    (span_join9 (testY13 54 37) 4256 4257 4260
    (spanYofT13 54 37 4256 8513 16144 48397 (by decide +kernel)
  sweepPrefix13_54_37_8513_16144)
    (span_checked9 (testY13 54 37) 4257 3 proof13_13item3191))
    (span_join9 (testY13 54 37) 4260 4261 4269
    (spanYofT13 54 37 4260 8521 16030 48054 (by decide +kernel)
  sweepPrefix13_54_37_8521_16030)
    (span_join9 (testY13 54 37) 4261 4268 4269
    (span_checked9 (testY13 54 37) 4261 7 proof13_13item3192)
    (spanYofT13 54 37 4268 8537 15807 47386 (by decide +kernel)
  sweepPrefix13_54_37_8537_15807))))))
    (span_join9 (testY13 54 37) 4269 4338 4370
    (span_join9 (testY13 54 37) 4269 4291 4338
    (span_join9 (testY13 54 37) 4269 4287 4291
    (span_join9 (testY13 54 37) 4269 4286 4287
    (span_checked9 (testY13 54 37) 4269 17 proof13_13item3193)
    (spanYofT13 54 37 4286 8573 15330 45957 (by decide +kernel)
  sweepPrefix13_54_37_8573_15330))
    (span_join9 (testY13 54 37) 4287 4290 4291
    (span_checked9 (testY13 54 37) 4287 3 proof13_13item3194)
    (spanYofT13 54 37 4290 8581 15228 45653 (by decide +kernel)
  sweepPrefix13_54_37_8581_15228)))
    (span_join9 (testY13 54 37) 4291 4305 4338
    (span_join9 (testY13 54 37) 4291 4304 4305
    (span_checked9 (testY13 54 37) 4291 13 proof13_13item3195)
    (spanYofT13 54 37 4304 8609 14885 44623 (by decide +kernel)
  sweepPrefix13_54_37_8609_14885))
    (span_join9 (testY13 54 37) 4305 4334 4338
    (span_checked9 (testY13 54 37) 4305 29 proof13_13item3196)
    (span_join9 (testY13 54 37) 4334 4335 4338
    (spanYofT13 54 37 4334 8669 14205 42585 (by decide +kernel)
  sweepPrefix13_54_37_8669_14205)
    (span_checked9 (testY13 54 37) 4335 3 proof13_13item3197)))))
    (span_join9 (testY13 54 37) 4338 4345 4370
    (span_join9 (testY13 54 37) 4338 4340 4345
    (span_join9 (testY13 54 37) 4338 4339 4340
    (spanYofT13 54 37 4338 8677 14120 42328 (by decide +kernel)
  sweepPrefix13_54_37_8677_14120)
    (span_checked9 (testY13 54 37) 4339 1 proof13_13item3198))
    (span_join9 (testY13 54 37) 4340 4341 4345
    (spanYofT13 54 37 4340 8681 14077 42203 (by decide +kernel)
  sweepPrefix13_54_37_8681_14077)
    (span_join9 (testY13 54 37) 4341 4344 4345
    (span_checked9 (testY13 54 37) 4341 3 proof13_13item3199)
    (spanYofT13 54 37 4344 8689 13994 41952 (by decide +kernel)
  sweepPrefix13_54_37_8689_13994))))
    (span_join9 (testY13 54 37) 4345 4347 4370
    (span_join9 (testY13 54 37) 4345 4346 4347
    (span_checked9 (testY13 54 37) 4345 1 proof13_13item3200)
    (spanYofT13 54 37 4346 8693 13952 41828 (by decide +kernel)
  sweepPrefix13_54_37_8693_13952))
    (span_join9 (testY13 54 37) 4347 4356 4370
    (span_checked9 (testY13 54 37) 4347 9 proof13_13item3201)
    (span_join9 (testY13 54 37) 4356 4357 4370
    (spanYofT13 54 37 4356 8713 13750 41220 (by decide +kernel)
  sweepPrefix13_54_37_8713_13750)
    (span_checked9 (testY13 54 37) 4357 13 proof13_13item3202)))))))
    (span_join9 (testY13 54 37) 4370 4515 4638
    (span_join9 (testY13 54 37) 4370 4447 4515
    (span_join9 (testY13 54 37) 4370 4424 4447
    (span_join9 (testY13 54 37) 4370 4410 4424
    (span_join9 (testY13 54 37) 4370 4371 4410
    (spanYofT13 54 37 4370 8741 13477 40404 (by decide +kernel)
  sweepPrefix13_54_37_8741_13477)
    (span_checked9 (testY13 54 37) 4371 39 proof13_13item3203))
    (span_join9 (testY13 54 37) 4410 4411 4424
    (spanYofT13 54 37 4410 8821 12763 38264 (by decide +kernel)
  sweepPrefix13_54_37_8821_12763)
    (span_checked9 (testY13 54 37) 4411 13 proof13_13item3204)))
    (span_join9 (testY13 54 37) 4424 4430 4447
    (span_join9 (testY13 54 37) 4424 4425 4430
    (spanYofT13 54 37 4424 8849 12534 37575 (by decide +kernel)
  sweepPrefix13_54_37_8849_12534)
    (span_checked9 (testY13 54 37) 4425 5 proof13_13item3205))
    (span_join9 (testY13 54 37) 4430 4431 4447
    (spanYofT13 54 37 4430 8861 12439 37289 (by decide +kernel)
  sweepPrefix13_54_37_8861_12439)
    (span_join9 (testY13 54 37) 4431 4446 4447
    (span_checked9 (testY13 54 37) 4431 15 proof13_13item3206)
    (spanYofT13 54 37 4446 8893 12192 36551 (by decide +kernel)
  sweepPrefix13_54_37_8893_12192)))))
    (span_join9 (testY13 54 37) 4447 4500 4515
    (span_join9 (testY13 54 37) 4447 4465 4500
    (span_join9 (testY13 54 37) 4447 4464 4465
    (span_checked9 (testY13 54 37) 4447 17 proof13_13item3207)
    (spanYofT13 54 37 4464 8929 11928 35761 (by decide +kernel)
  sweepPrefix13_54_37_8929_11928))
    (span_join9 (testY13 54 37) 4465 4466 4500
    (span_checked9 (testY13 54 37) 4465 1 proof13_13item3208)
    (span_join9 (testY13 54 37) 4466 4467 4500
    (spanYofT13 54 37 4466 8933 11900 35675 (by decide +kernel)
  sweepPrefix13_54_37_8933_11900)
    (span_checked9 (testY13 54 37) 4467 33 proof13_13item3209))))
    (span_join9 (testY13 54 37) 4500 4506 4515
    (span_join9 (testY13 54 37) 4500 4501 4506
    (spanYofT13 54 37 4500 9001 11440 34294 (by decide +kernel)
  sweepPrefix13_54_37_9001_11440)
    (span_checked9 (testY13 54 37) 4501 5 proof13_13item3210))
    (span_join9 (testY13 54 37) 4506 4507 4515
    (spanYofT13 54 37 4506 9013 11363 34064 (by decide +kernel)
  sweepPrefix13_54_37_9013_11363)
    (span_join9 (testY13 54 37) 4507 4514 4515
    (span_checked9 (testY13 54 37) 4507 7 proof13_13item3211)
    (spanYofT13 54 37 4514 9029 11262 33762 (by decide +kernel)
  sweepPrefix13_54_37_9029_11262))))))
    (span_join9 (testY13 54 37) 4515 4568 4638
    (span_join9 (testY13 54 37) 4515 4525 4568
    (span_join9 (testY13 54 37) 4515 4521 4525
    (span_join9 (testY13 54 37) 4515 4520 4521
    (span_checked9 (testY13 54 37) 4515 5 proof13_13item3212)
    (spanYofT13 54 37 4520 9041 11188 33540 (by decide +kernel)
  sweepPrefix13_54_37_9041_11188))
    (span_join9 (testY13 54 37) 4521 4524 4525
    (span_checked9 (testY13 54 37) 4521 3 proof13_13item3213)
    (spanYofT13 54 37 4524 9049 11139 33394 (by decide +kernel)
  sweepPrefix13_54_37_9049_11139)))
    (span_join9 (testY13 54 37) 4525 4555 4568
    (span_join9 (testY13 54 37) 4525 4554 4555
    (span_checked9 (testY13 54 37) 4525 29 proof13_13item3214)
    (spanYofT13 54 37 4554 9109 10789 32345 (by decide +kernel)
  sweepPrefix13_54_37_9109_10789))
    (span_join9 (testY13 54 37) 4555 4566 4568
    (span_checked9 (testY13 54 37) 4555 11 proof13_13item3215)
    (span_join9 (testY13 54 37) 4566 4567 4568
    (spanYofT13 54 37 4566 9133 10657 31947 (by decide +kernel)
  sweepPrefix13_54_37_9133_10657)
    (span_checked9 (testY13 54 37) 4567 1 proof13_13item3216)))))
    (span_join9 (testY13 54 37) 4568 4581 4638
    (span_join9 (testY13 54 37) 4568 4578 4581
    (span_join9 (testY13 54 37) 4568 4569 4578
    (spanYofT13 54 37 4568 9137 10635 31882 (by decide +kernel)
  sweepPrefix13_54_37_9137_10635)
    (span_checked9 (testY13 54 37) 4569 9 proof13_13item3217))
    (span_join9 (testY13 54 37) 4578 4579 4581
    (spanYofT13 54 37 4578 9157 10528 31561 (by decide +kernel)
  sweepPrefix13_54_37_9157_10528)
    (span_join9 (testY13 54 37) 4579 4580 4581
    (span_checked9 (testY13 54 37) 4579 1 proof13_13item3218)
    (spanYofT13 54 37 4580 9161 10507 31498 (by decide +kernel)
  sweepPrefix13_54_37_9161_10507))))
    (span_join9 (testY13 54 37) 4581 4591 4638
    (span_join9 (testY13 54 37) 4581 4590 4591
    (span_checked9 (testY13 54 37) 4581 9 proof13_13item3219)
    (spanYofT13 54 37 4590 9181 10403 31186 (by decide +kernel)
  sweepPrefix13_54_37_9181_10403))
    (span_join9 (testY13 54 37) 4591 4610 4638
    (span_checked9 (testY13 54 37) 4591 19 proof13_13item3220)
    (span_join9 (testY13 54 37) 4610 4611 4638
    (spanYofT13 54 37 4610 9221 10202 30585 (by decide +kernel)
  sweepPrefix13_54_37_9221_10202)
    (span_checked9 (testY13 54 37) 4611 27 proof13_13item3221)))))))))
    (span_join9 (testY13 54 37) 4638 5984 22554
    (span_join9 (testY13 54 37) 4638 5178 5984
    (span_join9 (testY13 54 37) 4638 4890 5178
    (span_join9 (testY13 54 37) 4638 4748 4890
    (span_join9 (testY13 54 37) 4638 4669 4748
    (span_join9 (testY13 54 37) 4638 4646 4669
    (span_join9 (testY13 54 37) 4638 4640 4646
    (span_checked9 (testY13 54 37) 4638 2 proof13_13item3222)
    (span_checked9 (testY13 54 37) 4640 6 proof13_13item3223))
    (span_join9 (testY13 54 37) 4646 4668 4669
    (span_checked9 (testY13 54 37) 4646 22 proof13_13item3224)
    (spanYofT13 54 37 4668 9337 9671 28991 (by decide +kernel)
  sweepPrefix13_54_37_9337_9671)))
    (span_join9 (testY13 54 37) 4669 4710 4748
    (span_join9 (testY13 54 37) 4669 4706 4710
    (span_checked9 (testY13 54 37) 4669 37 proof13_13item3225)
    (span_checked9 (testY13 54 37) 4706 4 proof13_13item3226))
    (span_join9 (testY13 54 37) 4710 4730 4748
    (span_checked9 (testY13 54 37) 4710 20 proof13_13item3227)
    (span_join9 (testY13 54 37) 4730 4736 4748
    (span_checked9 (testY13 54 37) 4730 6 proof13_13item3228)
    (span_checked9 (testY13 54 37) 4736 12 proof13_13item3229)))))
    (span_join9 (testY13 54 37) 4748 4767 4890
    (span_join9 (testY13 54 37) 4748 4761 4767
    (span_join9 (testY13 54 37) 4748 4760 4761
    (span_checked9 (testY13 54 37) 4748 12 proof13_13item3230)
    (spanYofT13 54 37 4760 9521 8954 26842 (by decide +kernel)
  sweepPrefix13_54_37_9521_8954))
    (span_join9 (testY13 54 37) 4761 4766 4767
    (span_checked9 (testY13 54 37) 4761 5 proof13_13item3231)
    (spanYofT13 54 37 4766 9533 8912 26715 (by decide +kernel)
  sweepPrefix13_54_37_9533_8912)))
    (span_join9 (testY13 54 37) 4767 4801 4890
    (span_join9 (testY13 54 37) 4767 4800 4801
    (span_checked9 (testY13 54 37) 4767 33 proof13_13item3232)
    (spanYofT13 54 37 4800 9601 8682 26026 (by decide +kernel)
  sweepPrefix13_54_37_9601_8682))
    (span_join9 (testY13 54 37) 4801 4860 4890
    (span_checked9 (testY13 54 37) 4801 59 proof13_13item3233)
    (span_join9 (testY13 54 37) 4860 4861 4890
    (spanYofT13 54 37 4860 9721 8311 24914 (by decide +kernel)
  sweepPrefix13_54_37_9721_8311)
    (span_checked9 (testY13 54 37) 4861 29 proof13_13item3234))))))
    (span_join9 (testY13 54 37) 4890 5066 5178
    (span_join9 (testY13 54 37) 4890 4970 5066
    (span_join9 (testY13 54 37) 4890 4916 4970
    (span_join9 (testY13 54 37) 4890 4914 4916
    (span_checked9 (testY13 54 37) 4890 24 proof13_13item3235)
    (span_checked9 (testY13 54 37) 4914 2 proof13_13item3236))
    (span_join9 (testY13 54 37) 4916 4928 4970
    (span_checked9 (testY13 54 37) 4916 12 proof13_13item3237)
    (span_checked9 (testY13 54 37) 4928 42 proof13_13item3238)))
    (span_join9 (testY13 54 37) 4970 4986 5066
    (span_join9 (testY13 54 37) 4970 4974 4986
    (span_checked9 (testY13 54 37) 4970 4 proof13_13item3239)
    (span_checked9 (testY13 54 37) 4974 12 proof13_13item3240))
    (span_join9 (testY13 54 37) 4986 5018 5066
    (span_checked9 (testY13 54 37) 4986 32 proof13_13item3241)
    (span_join9 (testY13 54 37) 5018 5046 5066
    (span_checked9 (testY13 54 37) 5018 28 proof13_13item3242)
    (span_checked9 (testY13 54 37) 5046 20 proof13_13item3243)))))
    (span_join9 (testY13 54 37) 5066 5144 5178
    (span_join9 (testY13 54 37) 5066 5084 5144
    (span_join9 (testY13 54 37) 5066 5070 5084
    (span_checked9 (testY13 54 37) 5066 4 proof13_13item3244)
    (span_checked9 (testY13 54 37) 5070 14 proof13_13item3245))
    (span_join9 (testY13 54 37) 5084 5088 5144
    (span_checked9 (testY13 54 37) 5084 4 proof13_13item3246)
    (span_join9 (testY13 54 37) 5088 5136 5144
    (span_checked9 (testY13 54 37) 5088 48 proof13_13item3247)
    (span_checked9 (testY13 54 37) 5136 8 proof13_13item3248))))
    (span_join9 (testY13 54 37) 5144 5160 5178
    (span_join9 (testY13 54 37) 5144 5156 5160
    (span_checked9 (testY13 54 37) 5144 12 proof13_13item3249)
    (span_checked9 (testY13 54 37) 5156 4 proof13_13item3250))
    (span_join9 (testY13 54 37) 5160 5166 5178
    (span_checked9 (testY13 54 37) 5160 6 proof13_13item3251)
    (span_join9 (testY13 54 37) 5166 5168 5178
    (span_checked9 (testY13 54 37) 5166 2 proof13_13item3252)
    (span_checked9 (testY13 54 37) 5168 10 proof13_13item3253)))))))
    (span_join9 (testY13 54 37) 5178 5586 5984
    (span_join9 (testY13 54 37) 5178 5364 5586
    (span_join9 (testY13 54 37) 5178 5250 5364
    (span_join9 (testY13 54 37) 5178 5226 5250
    (span_join9 (testY13 54 37) 5178 5214 5226
    (span_checked9 (testY13 54 37) 5178 36 proof13_13item3254)
    (span_checked9 (testY13 54 37) 5214 12 proof13_13item3255))
    (span_join9 (testY13 54 37) 5226 5228 5250
    (span_checked9 (testY13 54 37) 5226 2 proof13_13item3256)
    (span_checked9 (testY13 54 37) 5228 22 proof13_13item3257)))
    (span_join9 (testY13 54 37) 5250 5257 5364
    (span_join9 (testY13 54 37) 5250 5256 5257
    (span_checked9 (testY13 54 37) 5250 6 proof13_13item3258)
    (spanYofT13 54 37 5256 10513 6608 19811 (by decide +kernel)
  sweepPrefix13_54_37_10513_6608))
    (span_join9 (testY13 54 37) 5257 5298 5364
    (span_checked9 (testY13 54 37) 5257 41 proof13_13item3259)
    (span_join9 (testY13 54 37) 5298 5328 5364
    (span_checked9 (testY13 54 37) 5298 30 proof13_13item3260)
    (span_checked9 (testY13 54 37) 5328 36 proof13_13item3261)))))
    (span_join9 (testY13 54 37) 5364 5444 5586
    (span_join9 (testY13 54 37) 5364 5376 5444
    (span_join9 (testY13 54 37) 5364 5366 5376
    (span_checked9 (testY13 54 37) 5364 2 proof13_13item3262)
    (span_checked9 (testY13 54 37) 5366 10 proof13_13item3263))
    (span_join9 (testY13 54 37) 5376 5390 5444
    (span_checked9 (testY13 54 37) 5376 14 proof13_13item3264)
    (span_join9 (testY13 54 37) 5390 5430 5444
    (span_checked9 (testY13 54 37) 5390 40 proof13_13item3265)
    (span_checked9 (testY13 54 37) 5430 14 proof13_13item3266))))
    (span_join9 (testY13 54 37) 5444 5486 5586
    (span_join9 (testY13 54 37) 5444 5445 5486
    (spanYofT13 54 37 5444 10889 6080 18229 (by decide +kernel)
  sweepPrefix13_54_37_10889_6080)
    (span_checked9 (testY13 54 37) 5445 41 proof13_13item3267))
    (span_join9 (testY13 54 37) 5486 5487 5586
    (spanYofT13 54 37 5486 10973 5978 17923 (by decide +kernel)
  sweepPrefix13_54_37_10973_5978)
    (span_join9 (testY13 54 37) 5487 5556 5586
    (span_checked9 (testY13 54 37) 5487 69 proof13_13item3268)
    (span_checked9 (testY13 54 37) 5556 30 proof13_13item3269))))))
    (span_join9 (testY13 54 37) 5586 5808 5984
    (span_join9 (testY13 54 37) 5586 5658 5808
    (span_join9 (testY13 54 37) 5586 5606 5658
    (span_join9 (testY13 54 37) 5586 5598 5606
    (span_checked9 (testY13 54 37) 5586 12 proof13_13item3270)
    (span_checked9 (testY13 54 37) 5598 8 proof13_13item3271))
    (span_join9 (testY13 54 37) 5606 5630 5658
    (span_checked9 (testY13 54 37) 5606 24 proof13_13item3272)
    (span_checked9 (testY13 54 37) 5630 28 proof13_13item3273)))
    (span_join9 (testY13 54 37) 5658 5696 5808
    (span_join9 (testY13 54 37) 5658 5684 5696
    (span_checked9 (testY13 54 37) 5658 26 proof13_13item3274)
    (span_checked9 (testY13 54 37) 5684 12 proof13_13item3275))
    (span_join9 (testY13 54 37) 5696 5744 5808
    (span_checked9 (testY13 54 37) 5696 48 proof13_13item3276)
    (span_join9 (testY13 54 37) 5744 5774 5808
    (span_checked9 (testY13 54 37) 5744 30 proof13_13item3277)
    (span_checked9 (testY13 54 37) 5774 34 proof13_13item3278)))))
    (span_join9 (testY13 54 37) 5808 5894 5984
    (span_join9 (testY13 54 37) 5808 5838 5894
    (span_join9 (testY13 54 37) 5808 5816 5838
    (span_checked9 (testY13 54 37) 5808 8 proof13_13item3279)
    (span_checked9 (testY13 54 37) 5816 22 proof13_13item3280))
    (span_join9 (testY13 54 37) 5838 5844 5894
    (span_checked9 (testY13 54 37) 5838 6 proof13_13item3281)
    (span_join9 (testY13 54 37) 5844 5858 5894
    (span_checked9 (testY13 54 37) 5844 14 proof13_13item3282)
    (span_checked9 (testY13 54 37) 5858 36 proof13_13item3283))))
    (span_join9 (testY13 54 37) 5894 5906 5984
    (span_join9 (testY13 54 37) 5894 5900 5906
    (span_checked9 (testY13 54 37) 5894 6 proof13_13item3284)
    (span_checked9 (testY13 54 37) 5900 6 proof13_13item3285))
    (span_join9 (testY13 54 37) 5906 5948 5984
    (span_checked9 (testY13 54 37) 5906 42 proof13_13item3286)
    (span_join9 (testY13 54 37) 5948 5966 5984
    (span_checked9 (testY13 54 37) 5948 18 proof13_13item3287)
    (span_checked9 (testY13 54 37) 5966 18 proof13_13item3288))))))))
    (span_join9 (testY13 54 37) 5984 7124 22554
    (span_join9 (testY13 54 37) 5984 6410 7124
    (span_join9 (testY13 54 37) 5984 6216 6410
    (span_join9 (testY13 54 37) 5984 6080 6216
    (span_join9 (testY13 54 37) 5984 6048 6080
    (span_join9 (testY13 54 37) 5984 6020 6048
    (span_checked9 (testY13 54 37) 5984 36 proof13_13item3289)
    (span_checked9 (testY13 54 37) 6020 28 proof13_13item3290))
    (span_join9 (testY13 54 37) 6048 6054 6080
    (span_checked9 (testY13 54 37) 6048 6 proof13_13item3291)
    (span_checked9 (testY13 54 37) 6054 26 proof13_13item3292)))
    (span_join9 (testY13 54 37) 6080 6144 6216
    (span_join9 (testY13 54 37) 6080 6134 6144
    (span_checked9 (testY13 54 37) 6080 54 proof13_13item3293)
    (span_checked9 (testY13 54 37) 6134 10 proof13_13item3294))
    (span_join9 (testY13 54 37) 6144 6164 6216
    (span_checked9 (testY13 54 37) 6144 20 proof13_13item3295)
    (span_join9 (testY13 54 37) 6164 6188 6216
    (span_checked9 (testY13 54 37) 6164 24 proof13_13item3296)
    (span_checked9 (testY13 54 37) 6188 28 proof13_13item3297)))))
    (span_join9 (testY13 54 37) 6216 6288 6410
    (span_join9 (testY13 54 37) 6216 6258 6288
    (span_join9 (testY13 54 37) 6216 6228 6258
    (span_checked9 (testY13 54 37) 6216 12 proof13_13item3298)
    (span_checked9 (testY13 54 37) 6228 30 proof13_13item3299))
    (span_join9 (testY13 54 37) 6258 6276 6288
    (span_checked9 (testY13 54 37) 6258 18 proof13_13item3300)
    (span_checked9 (testY13 54 37) 6276 12 proof13_13item3301)))
    (span_join9 (testY13 54 37) 6288 6344 6410
    (span_join9 (testY13 54 37) 6288 6320 6344
    (span_checked9 (testY13 54 37) 6288 32 proof13_13item3302)
    (span_checked9 (testY13 54 37) 6320 24 proof13_13item3303))
    (span_join9 (testY13 54 37) 6344 6360 6410
    (span_checked9 (testY13 54 37) 6344 16 proof13_13item3304)
    (span_join9 (testY13 54 37) 6360 6390 6410
    (span_checked9 (testY13 54 37) 6360 30 proof13_13item3305)
    (span_checked9 (testY13 54 37) 6390 20 proof13_13item3306))))))
    (span_join9 (testY13 54 37) 6410 6734 7124
    (span_join9 (testY13 54 37) 6410 6524 6734
    (span_join9 (testY13 54 37) 6410 6470 6524
    (span_join9 (testY13 54 37) 6410 6444 6470
    (span_checked9 (testY13 54 37) 6410 34 proof13_13item3307)
    (span_checked9 (testY13 54 37) 6444 26 proof13_13item3308))
    (span_join9 (testY13 54 37) 6470 6504 6524
    (span_checked9 (testY13 54 37) 6470 34 proof13_13item3309)
    (span_checked9 (testY13 54 37) 6504 20 proof13_13item3310)))
    (span_join9 (testY13 54 37) 6524 6620 6734
    (span_join9 (testY13 54 37) 6524 6608 6620
    (span_checked9 (testY13 54 37) 6524 84 proof13_13item3311)
    (span_checked9 (testY13 54 37) 6608 12 proof13_13item3312))
    (span_join9 (testY13 54 37) 6620 6648 6734
    (span_checked9 (testY13 54 37) 6620 28 proof13_13item3313)
    (span_join9 (testY13 54 37) 6648 6698 6734
    (span_checked9 (testY13 54 37) 6648 50 proof13_13item3314)
    (span_checked9 (testY13 54 37) 6698 36 proof13_13item3315)))))
    (span_join9 (testY13 54 37) 6734 6950 7124
    (span_join9 (testY13 54 37) 6734 6846 6950
    (span_join9 (testY13 54 37) 6734 6786 6846
    (span_checked9 (testY13 54 37) 6734 52 proof13_13item3316)
    (span_checked9 (testY13 54 37) 6786 60 proof13_13item3317))
    (span_join9 (testY13 54 37) 6846 6864 6950
    (span_checked9 (testY13 54 37) 6846 18 proof13_13item3318)
    (span_join9 (testY13 54 37) 6864 6894 6950
    (span_checked9 (testY13 54 37) 6864 30 proof13_13item3319)
    (span_checked9 (testY13 54 37) 6894 56 proof13_13item3320))))
    (span_join9 (testY13 54 37) 6950 7014 7124
    (span_join9 (testY13 54 37) 6950 6998 7014
    (span_checked9 (testY13 54 37) 6950 48 proof13_13item3321)
    (span_checked9 (testY13 54 37) 6998 16 proof13_13item3322))
    (span_join9 (testY13 54 37) 7014 7040 7124
    (span_checked9 (testY13 54 37) 7014 26 proof13_13item3323)
    (span_join9 (testY13 54 37) 7040 7086 7124
    (span_checked9 (testY13 54 37) 7040 46 proof13_13item3324)
    (span_checked9 (testY13 54 37) 7086 38 proof13_13item3325)))))))
    (span_join9 (testY13 54 37) 7124 7938 22554
    (span_join9 (testY13 54 37) 7124 7464 7938
    (span_join9 (testY13 54 37) 7124 7278 7464
    (span_join9 (testY13 54 37) 7124 7194 7278
    (span_join9 (testY13 54 37) 7124 7160 7194
    (span_checked9 (testY13 54 37) 7124 36 proof13_13item3326)
    (span_checked9 (testY13 54 37) 7160 34 proof13_13item3327))
    (span_join9 (testY13 54 37) 7194 7230 7278
    (span_checked9 (testY13 54 37) 7194 36 proof13_13item3328)
    (span_checked9 (testY13 54 37) 7230 48 proof13_13item3329)))
    (span_join9 (testY13 54 37) 7278 7328 7464
    (span_join9 (testY13 54 37) 7278 7296 7328
    (span_checked9 (testY13 54 37) 7278 18 proof13_13item3330)
    (span_checked9 (testY13 54 37) 7296 32 proof13_13item3331))
    (span_join9 (testY13 54 37) 7328 7368 7464
    (span_checked9 (testY13 54 37) 7328 40 proof13_13item3332)
    (span_join9 (testY13 54 37) 7368 7410 7464
    (span_checked9 (testY13 54 37) 7368 42 proof13_13item3333)
    (span_checked9 (testY13 54 37) 7410 54 proof13_13item3334)))))
    (span_join9 (testY13 54 37) 7464 7664 7938
    (span_join9 (testY13 54 37) 7464 7538 7664
    (span_join9 (testY13 54 37) 7464 7478 7538
    (span_checked9 (testY13 54 37) 7464 14 proof13_13item3335)
    (span_checked9 (testY13 54 37) 7478 60 proof13_13item3336))
    (span_join9 (testY13 54 37) 7538 7574 7664
    (span_checked9 (testY13 54 37) 7538 36 proof13_13item3337)
    (span_join9 (testY13 54 37) 7574 7616 7664
    (span_checked9 (testY13 54 37) 7574 42 proof13_13item3338)
    (span_checked9 (testY13 54 37) 7616 48 proof13_13item3339))))
    (span_join9 (testY13 54 37) 7664 7790 7938
    (span_join9 (testY13 54 37) 7664 7706 7790
    (span_checked9 (testY13 54 37) 7664 42 proof13_13item3340)
    (span_checked9 (testY13 54 37) 7706 84 proof13_13item3341))
    (span_join9 (testY13 54 37) 7790 7830 7938
    (span_checked9 (testY13 54 37) 7790 40 proof13_13item3342)
    (span_join9 (testY13 54 37) 7830 7880 7938
    (span_checked9 (testY13 54 37) 7830 50 proof13_13item3343)
    (span_checked9 (testY13 54 37) 7880 58 proof13_13item3344))))))
    (span_join9 (testY13 54 37) 7938 9074 22554
    (span_join9 (testY13 54 37) 7938 8276 9074
    (span_join9 (testY13 54 37) 7938 8048 8276
    (span_join9 (testY13 54 37) 7938 7956 8048
    (span_checked9 (testY13 54 37) 7938 18 proof13_13item3345)
    (span_checked9 (testY13 54 37) 7956 92 proof13_13item3346))
    (span_join9 (testY13 54 37) 8048 8216 8276
    (span_checked9 (testY13 54 37) 8048 168 proof13_13item3347)
    (span_checked9 (testY13 54 37) 8216 60 proof13_13item3348)))
    (span_join9 (testY13 54 37) 8276 8568 9074
    (span_join9 (testY13 54 37) 8276 8468 8568
    (span_checked9 (testY13 54 37) 8276 192 proof13_13item3349)
    (span_checked9 (testY13 54 37) 8468 100 proof13_13item3350))
    (span_join9 (testY13 54 37) 8568 8708 9074
    (span_checked9 (testY13 54 37) 8568 140 proof13_13item3351)
    (span_join9 (testY13 54 37) 8708 8864 9074
    (span_checked9 (testY13 54 37) 8708 156 proof13_13item3352)
    (span_checked9 (testY13 54 37) 8864 210 proof13_13item3353)))))
    (span_join9 (testY13 54 37) 9074 10584 22554
    (span_join9 (testY13 54 37) 9074 9378 10584
    (span_join9 (testY13 54 37) 9074 9258 9378
    (span_checked9 (testY13 54 37) 9074 184 proof13_13item3354)
    (span_checked9 (testY13 54 37) 9258 120 proof13_13item3355))
    (span_join9 (testY13 54 37) 9378 9714 10584
    (span_checked9 (testY13 54 37) 9378 336 proof13_13item3356)
    (span_join9 (testY13 54 37) 9714 10086 10584
    (span_checked9 (testY13 54 37) 9714 372 proof13_13item3357)
    (span_checked9 (testY13 54 37) 10086 498 proof13_13item3358))))
    (span_join9 (testY13 54 37) 10584 11900 22554
    (span_join9 (testY13 54 37) 10584 11184 11900
    (span_checked9 (testY13 54 37) 10584 600 proof13_13item3359)
    (span_checked9 (testY13 54 37) 11184 716 proof13_13item3360))
    (span_join9 (testY13 54 37) 11900 14415 22554
    (span_checked9 (testY13 54 37) 11900 2515 proof13_13item3361)
    (span_join9 (testY13 54 37) 14415 19915 22554
    (span_checked9 (testY13 54 37) 14415 5500 proof13_13item3362)
    (span_checked9 (testY13 54 37) 19915 2639 proof13_13item3363))))))))))))
    (span_join9 (testX13 54) 18 19 20
    (span_checked9 (testX13 54) 18 1 proof13_13item3364)
    (spanXofY13 54 19 41 136 681 (by decide +kernel)
  (span_join9 (testY13 54 41) 136 338 817
    (span_checked9 (testY13 54 41) 136 202 proof13_13item3365)
    (span_checked9 (testY13 54 41) 338 479 proof13_13item3366)))))
    (span_join9 (testX13 54) 20 28 111
    (span_join9 (testX13 54) 20 21 28
    (spanXofY13 54 20 43 96 482 (by decide +kernel)
  (span_join9 (testY13 54 43) 96 97 578
    (spanYofT13 54 43 96 193 9725 29153 (by decide +kernel)
  sweepPrefix13_54_43_193_9725)
    (span_checked9 (testY13 54 43) 97 481 proof13_13item3367)))
    (span_checked9 (testX13 54) 21 7 proof13_13item3368))
    (span_join9 (testX13 54) 28 29 111
    (spanXofY13 54 28 59 36 185 (by decide +kernel)
  (span_join9 (testY13 54 59) 36 37 221
    (spanYofT13 54 59 36 73 25894 77626 (by decide +kernel)
  sweepPrefix13_54_59_73_25894)
    (span_checked9 (testY13 54 59) 37 184 proof13_13item3369)))
    (span_checked9 (testX13 54) 29 82 proof13_13item3370))))

theorem low13Level55 : Span9 layer13 55 56 :=
  spanLayer13 55 113 (by decide +kernel)
  (span_join9 (testX13 55) 0 20 113
    (span_checked9 (testX13 55) 0 20 proof13_13item3371)
    (span_join9 (testX13 55) 20 28 113
    (span_checked9 (testX13 55) 20 8 proof13_13item3372)
    (span_checked9 (testX13 55) 28 85 proof13_13item3373)))

theorem low13Level56 : Span9 layer13 56 57 :=
  spanLayer13 56 115 (by decide +kernel)
  (span_join9 (testX13 56) 0 20 115
    (span_checked9 (testX13 56) 0 20 proof13_13item3374)
    (span_join9 (testX13 56) 20 35 115
    (span_checked9 (testX13 56) 20 15 proof13_13item3375)
    (span_checked9 (testX13 56) 35 80 proof13_13item3376)))

theorem low13Level57 : Span9 layer13 57 58 :=
  spanLayer13 57 117 (by decide +kernel)
  (span_join9 (testX13 57) 0 20 117
    (span_join9 (testX13 57) 0 19 20
    (span_checked9 (testX13 57) 0 19 proof13_13item3377)
    (spanXofY13 57 19 41 286 1429 (by decide +kernel)
  (span_join9 (testY13 57 41) 286 644 1715
    (span_checked9 (testY13 57 41) 286 358 proof13_13item3378)
    (span_checked9 (testY13 57 41) 644 1071 proof13_13item3379))))
    (span_join9 (testX13 57) 20 25 117
    (span_checked9 (testX13 57) 20 5 proof13_13item3380)
    (span_join9 (testX13 57) 25 26 117
    (spanXofY13 57 25 53 54 275 (by decide +kernel)
  (span_join9 (testY13 57 53) 54 55 329
    (spanYofT13 57 53 54 109 29922 89706 (by decide +kernel)
  sweepPrefix13_57_53_109_29922)
    (span_checked9 (testY13 57 53) 55 274 proof13_13item3381)))
    (span_checked9 (testX13 57) 26 91 proof13_13item3382))))

theorem low13Level58 : Span9 layer13 58 59 :=
  spanLayer13 58 119 (by decide +kernel)
  (span_join9 (testX13 58) 0 25 119
    (span_checked9 (testX13 58) 0 25 proof13_13item3383)
    (span_checked9 (testX13 58) 25 94 proof13_13item3384))

theorem low13Level59 : Span9 layer13 59 60 :=
  spanLayer13 59 121 (by decide +kernel)
  (span_join9 (testX13 59) 0 20 121
    (span_join9 (testX13 59) 0 19 20
    (span_checked9 (testX13 59) 0 19 proof13_13item3385)
    (spanXofY13 59 19 41 871 4355 (by decide +kernel)
  (span_join9 (testY13 59 41) 871 1170 5226
    (span_join9 (testY13 59 41) 871 877 1170
    (span_join9 (testY13 59 41) 871 876 877
    (span_checked9 (testY13 59 41) 871 5 proof13_13item3386)
    (spanYofT13 59 41 876 1753 69553 208526 (by decide +kernel)
  (combineRun13 59 41 1753 69553 208526 44 (by decide)
   (combineRun13 59 41 1753 69553 104263 43 (by decide)
   (combineRun13 59 41 1753 69553 52131 42 (by decide)
   (combineRun13 59 41 1753 69553 26065 41 (by decide)
   (combineRun13 59 41 1753 69553 13032 40 (by decide)
   proof13_13item3387
   proof13_13item3388)
   proof13_13item3389)
   proof13_13item3390)
   proof13_13item3391)
   proof13_13item3392)))
    (span_join9 (testY13 59 41) 877 938 1170
    (span_checked9 (testY13 59 41) 877 61 proof13_13item3393)
    (span_checked9 (testY13 59 41) 938 232 proof13_13item3394)))
    (span_join9 (testY13 59 41) 1170 2130 5226
    (span_join9 (testY13 59 41) 1170 1518 2130
    (span_checked9 (testY13 59 41) 1170 348 proof13_13item3395)
    (span_checked9 (testY13 59 41) 1518 612 proof13_13item3396))
    (span_join9 (testY13 59 41) 2130 3949 5226
    (span_checked9 (testY13 59 41) 2130 1819 proof13_13item3397)
    (span_checked9 (testY13 59 41) 3949 1277 proof13_13item3398))))))
    (span_join9 (testX13 59) 20 22 121
    (span_checked9 (testX13 59) 20 2 proof13_13item3399)
    (span_join9 (testX13 59) 22 34 121
    (span_checked9 (testX13 59) 22 12 proof13_13item3400)
    (span_checked9 (testX13 59) 34 87 proof13_13item3401))))

theorem low13Level60 : Span9 layer13 60 61 :=
  spanLayer13 60 123 (by decide +kernel)
  (span_join9 (testX13 60) 0 21 123
    (span_join9 (testX13 60) 0 20 21
    (span_checked9 (testX13 60) 0 20 proof13_13item3402)
    (spanXofY13 60 20 43 325 1624 (by decide +kernel)
  (span_join9 (testY13 60 43) 325 338 1949
    (span_join9 (testY13 60 43) 325 326 338
    (span_checked9 (testY13 60 43) 325 1 proof13_13item3403)
    (span_join9 (testY13 60 43) 326 327 338
    (spanYofT13 60 43 326 653 28006 83963 (by decide +kernel)
  sweepPrefix13_60_43_653_28006)
    (span_checked9 (testY13 60 43) 327 11 proof13_13item3404)))
    (span_join9 (testY13 60 43) 338 530 1949
    (span_checked9 (testY13 60 43) 338 192 proof13_13item3405)
    (span_join9 (testY13 60 43) 530 1181 1949
    (span_checked9 (testY13 60 43) 530 651 proof13_13item3406)
    (span_checked9 (testY13 60 43) 1181 768 proof13_13item3407))))))
    (span_join9 (testX13 60) 21 28 123
    (span_checked9 (testX13 60) 21 7 proof13_13item3408)
    (span_join9 (testX13 60) 28 49 123
    (span_checked9 (testX13 60) 28 21 proof13_13item3409)
    (span_checked9 (testX13 60) 49 74 proof13_13item3410))))

theorem low13Level61 : Span9 layer13 61 62 :=
  spanLayer13 61 125 (by decide +kernel)
  (span_join9 (testX13 61) 0 21 125
    (span_join9 (testX13 61) 0 20 21
    (span_checked9 (testX13 61) 0 20 proof13_13item3411)
    (spanXofY13 61 20 43 500 2499 (by decide +kernel)
  (span_join9 (testY13 61 43) 500 686 2999
    (span_join9 (testY13 61 43) 500 510 686
    (span_checked9 (testY13 61 43) 500 10 proof13_13item3412)
    (span_checked9 (testY13 61 43) 510 176 proof13_13item3413))
    (span_join9 (testY13 61 43) 686 1068 2999
    (span_checked9 (testY13 61 43) 686 382 proof13_13item3414)
    (span_checked9 (testY13 61 43) 1068 1931 proof13_13item3415)))))
    (span_join9 (testX13 61) 21 32 125
    (span_checked9 (testX13 61) 21 11 proof13_13item3416)
    (span_checked9 (testX13 61) 32 93 proof13_13item3417)))

theorem low13Level62 : Span9 layer13 62 63 :=
  spanLayer13 62 127 (by decide +kernel)
  (span_join9 (testX13 62) 0 20 127
    (span_checked9 (testX13 62) 0 20 proof13_13item3418)
    (span_join9 (testX13 62) 20 21 127
    (spanXofY13 62 20 43 1046 5226 (by decide +kernel)
  (span_join9 (testY13 62 43) 1046 1338 6272
    (span_join9 (testY13 62 43) 1046 1076 1338
    (span_checked9 (testY13 62 43) 1046 30 proof13_13item3419)
    (span_join9 (testY13 62 43) 1076 1146 1338
    (span_checked9 (testY13 62 43) 1076 70 proof13_13item3420)
    (span_checked9 (testY13 62 43) 1146 192 proof13_13item3421)))
    (span_join9 (testY13 62 43) 1338 2256 6272
    (span_join9 (testY13 62 43) 1338 1790 2256
    (span_checked9 (testY13 62 43) 1338 452 proof13_13item3422)
    (span_checked9 (testY13 62 43) 1790 466 proof13_13item3423))
    (span_join9 (testY13 62 43) 2256 3390 6272
    (span_checked9 (testY13 62 43) 2256 1134 proof13_13item3424)
    (span_checked9 (testY13 62 43) 3390 2882 proof13_13item3425)))))
    (span_checked9 (testX13 62) 21 106 proof13_13item3426)))

theorem low13Level63 : Span9 layer13 63 64 :=
  spanLayer13 63 129 (by decide +kernel)
  (span_join9 (testX13 63) 0 25 129
    (span_checked9 (testX13 63) 0 25 proof13_13item3427)
    (span_join9 (testX13 63) 25 34 129
    (span_checked9 (testX13 63) 25 9 proof13_13item3428)
    (span_checked9 (testX13 63) 34 95 proof13_13item3429)))

theorem low13Level64 : Span9 layer13 64 65 :=
  spanLayer13 64 131 (by decide +kernel)
  (span_join9 (testX13 64) 0 35 131
    (span_checked9 (testX13 64) 0 35 proof13_13item3430)
    (span_checked9 (testX13 64) 35 96 proof13_13item3431))

theorem low13Level65 : Span9 layer13 65 66 :=
  spanLayer13 65 133 (by decide +kernel)
  (span_join9 (testX13 65) 0 23 133
    (span_join9 (testX13 65) 0 22 23
    (span_checked9 (testX13 65) 0 22 proof13_13item3432)
    (spanXofY13 65 22 47 300 1501 (by decide +kernel)
  (span_join9 (testY13 65 47) 300 301 1801
    (spanYofT13 65 47 300 601 77668 232869 (by decide +kernel)
  (combineRun13 65 47 601 77668 232869 44 (by decide)
   (combineRun13 65 47 601 77668 116434 43 (by decide)
   (combineRun13 65 47 601 77668 58217 42 (by decide)
   proof13_13item3433
   proof13_13item3434)
   proof13_13item3435)
   proof13_13item3436))
    (span_join9 (testY13 65 47) 301 564 1801
    (span_checked9 (testY13 65 47) 301 263 proof13_13item3437)
    (span_checked9 (testY13 65 47) 564 1237 proof13_13item3438)))))
    (span_join9 (testX13 65) 23 40 133
    (span_checked9 (testX13 65) 23 17 proof13_13item3439)
    (span_checked9 (testX13 65) 40 93 proof13_13item3440)))

theorem low13Level66 : Span9 layer13 66 67 :=
  spanLayer13 66 135 (by decide +kernel)
  (span_join9 (testX13 66) 0 23 135
    (span_join9 (testX13 66) 0 22 23
    (span_checked9 (testX13 66) 0 22 proof13_13item3441)
    (spanXofY13 66 22 47 414 2072 (by decide +kernel)
  (span_join9 (testY13 66 47) 414 746 2486
    (span_checked9 (testY13 66 47) 414 332 proof13_13item3442)
    (span_checked9 (testY13 66 47) 746 1740 proof13_13item3443))))
    (span_join9 (testX13 66) 23 35 135
    (span_checked9 (testX13 66) 23 12 proof13_13item3444)
    (span_checked9 (testX13 66) 35 100 proof13_13item3445)))

theorem low13Level67 : Span9 layer13 67 68 :=
  spanLayer13 67 137 (by decide +kernel)
  (span_join9 (testX13 67) 0 22 137
    (span_checked9 (testX13 67) 0 22 proof13_13item3446)
    (span_join9 (testX13 67) 22 23 137
    (spanXofY13 67 22 47 657 3286 (by decide +kernel)
  (span_join9 (testY13 67 47) 657 1044 3943
    (span_join9 (testY13 67 47) 657 710 1044
    (span_checked9 (testY13 67 47) 657 53 proof13_13item3447)
    (span_checked9 (testY13 67 47) 710 334 proof13_13item3448))
    (span_join9 (testY13 67 47) 1044 2957 3943
    (span_checked9 (testY13 67 47) 1044 1913 proof13_13item3449)
    (span_checked9 (testY13 67 47) 2957 986 proof13_13item3450))))
    (span_checked9 (testX13 67) 23 114 proof13_13item3451)))

theorem low13Level68 : Span9 layer13 68 69 :=
  spanLayer13 68 139 (by decide +kernel)
  (span_join9 (testX13 68) 0 25 139
    (span_join9 (testX13 68) 0 22 25
    (span_checked9 (testX13 68) 0 22 proof13_13item3452)
    (span_join9 (testX13 68) 22 23 25
    (spanXofY13 68 22 47 1525 7620 (by decide +kernel)
  (span_join9 (testY13 68 47) 1525 2006 9145
    (span_join9 (testY13 68 47) 1525 1531 2006
    (span_join9 (testY13 68 47) 1525 1530 1531
    (span_checked9 (testY13 68 47) 1525 5 proof13_13item3453)
    (spanYofT13 68 47 1530 3061 195169 585180 (by decide +kernel)
  (combineRun13 68 47 3061 195169 585180 44 (by decide)
   (combineRun13 68 47 3061 195169 292590 43 (by decide)
   (combineRun13 68 47 3061 195169 146295 42 (by decide)
   (combineRun13 68 47 3061 195169 73147 41 (by decide)
   (combineRun13 68 47 3061 195169 36573 40 (by decide)
   (combineRun13 68 47 3061 195169 18286 39 (by decide)
   (combineRun13 68 47 3061 195169 9143 38 (by decide)
   proof13_13item3454
   proof13_13item3455)
   (combineRun13 68 47 3061 204312 9143 38 (by decide)
   proof13_13item3456
   proof13_13item3457))
   (combineRun13 68 47 3061 213455 18287 39 (by decide)
   proof13_13item3458
   proof13_13item3459))
   proof13_13item3460)
   proof13_13item3461)
   proof13_13item3462)
   proof13_13item3463)))
    (span_join9 (testY13 68 47) 1531 1590 2006
    (span_checked9 (testY13 68 47) 1531 59 proof13_13item3464)
    (span_join9 (testY13 68 47) 1590 1716 2006
    (span_checked9 (testY13 68 47) 1590 126 proof13_13item3465)
    (span_checked9 (testY13 68 47) 1716 290 proof13_13item3466))))
    (span_join9 (testY13 68 47) 2006 2760 9145
    (span_join9 (testY13 68 47) 2006 2366 2760
    (span_checked9 (testY13 68 47) 2006 360 proof13_13item3467)
    (span_checked9 (testY13 68 47) 2366 394 proof13_13item3468))
    (span_join9 (testY13 68 47) 2760 3210 9145
    (span_checked9 (testY13 68 47) 2760 450 proof13_13item3469)
    (span_join9 (testY13 68 47) 3210 6638 9145
    (span_checked9 (testY13 68 47) 3210 3428 proof13_13item3470)
    (span_checked9 (testY13 68 47) 6638 2507 proof13_13item3471))))))
    (span_checked9 (testX13 68) 23 2 proof13_13item3472)))
    (span_join9 (testX13 68) 25 26 139
    (spanXofY13 68 25 53 140 704 (by decide +kernel)
  (span_join9 (testY13 68 53) 140 141 844
    (spanYofT13 68 53 140 281 61298 183791 (by decide +kernel)
  (combineRun13 68 53 281 61298 183791 44 (by decide)
   (combineRun13 68 53 281 61298 91895 43 (by decide)
   (combineRun13 68 53 281 61298 45947 42 (by decide)
   (combineRun13 68 53 281 61298 22973 41 (by decide)
   (combineRun13 68 53 281 61298 11486 40 (by decide)
   proof13_13item3473
   proof13_13item3474)
   proof13_13item3475)
   proof13_13item3476)
   proof13_13item3477)
   proof13_13item3478))
    (span_checked9 (testY13 68 53) 141 703 proof13_13item3479)))
    (span_join9 (testX13 68) 26 52 139
    (span_checked9 (testX13 68) 26 26 proof13_13item3480)
    (span_checked9 (testX13 68) 52 87 proof13_13item3481))))

theorem low13Level69 : Span9 layer13 69 70 :=
  spanLayer13 69 141 (by decide +kernel)
  (span_join9 (testX13 69) 0 43 141
    (span_checked9 (testX13 69) 0 43 proof13_13item3482)
    (span_checked9 (testX13 69) 43 98 proof13_13item3483))

theorem low13Level70 : Span9 layer13 70 71 :=
  spanLayer13 70 144 (by decide +kernel)
  (span_join9 (testX13 70) 0 43 144
    (span_checked9 (testX13 70) 0 43 proof13_13item3484)
    (span_checked9 (testX13 70) 43 101 proof13_13item3485))

theorem low13Level71 : Span9 layer13 71 72 :=
  spanLayer13 71 146 (by decide +kernel)
  (span_join9 (testX13 71) 0 32 146
    (span_checked9 (testX13 71) 0 32 proof13_13item3486)
    (span_checked9 (testX13 71) 32 114 proof13_13item3487))

theorem low13Level72 : Span9 layer13 72 73 :=
  spanLayer13 72 148 (by decide +kernel)
  (span_join9 (testX13 72) 0 47 148
    (span_checked9 (testX13 72) 0 47 proof13_13item3488)
    (span_checked9 (testX13 72) 47 101 proof13_13item3489))

theorem low13Level73 : Span9 layer13 73 74 :=
  spanLayer13 73 150 (by decide +kernel)
  (span_join9 (testX13 73) 0 29 150
    (span_join9 (testX13 73) 0 28 29
    (span_checked9 (testX13 73) 0 28 proof13_13item3490)
    (spanXofY13 73 28 59 120 604 (by decide +kernel)
  (span_join9 (testY13 73 59) 120 128 724
    (span_checked9 (testY13 73 59) 120 8 proof13_13item3491)
    (span_checked9 (testY13 73 59) 128 596 proof13_13item3492))))
    (span_join9 (testX13 73) 29 113 150
    (span_checked9 (testX13 73) 29 84 proof13_13item3493)
    (span_checked9 (testX13 73) 113 37 proof13_13item3494)))

theorem low13Level74 : Span9 layer13 74 75 :=
  spanLayer13 74 152 (by decide +kernel)
  (span_join9 (testX13 74) 0 26 152
    (span_join9 (testX13 74) 0 25 26
    (span_checked9 (testX13 74) 0 25 proof13_13item3495)
    (spanXofY13 74 25 53 413 2066 (by decide +kernel)
  (span_join9 (testY13 74 53) 413 1319 2479
    (span_checked9 (testY13 74 53) 413 906 proof13_13item3496)
    (span_checked9 (testY13 74 53) 1319 1160 proof13_13item3497))))
    (span_join9 (testX13 74) 26 55 152
    (span_checked9 (testX13 74) 26 29 proof13_13item3498)
    (span_checked9 (testX13 74) 55 97 proof13_13item3499)))

theorem low13Level75 : Span9 layer13 75 76 :=
  spanLayer13 75 154 (by decide +kernel)
  (span_join9 (testX13 75) 0 26 154
    (span_join9 (testX13 75) 0 25 26
    (span_checked9 (testX13 75) 0 25 proof13_13item3500)
    (spanXofY13 75 25 53 584 2922 (by decide +kernel)
  (span_join9 (testY13 75 53) 584 870 3506
    (span_checked9 (testY13 75 53) 584 286 proof13_13item3501)
    (span_join9 (testY13 75 53) 870 2731 3506
    (span_checked9 (testY13 75 53) 870 1861 proof13_13item3502)
    (span_checked9 (testY13 75 53) 2731 775 proof13_13item3503)))))
    (span_join9 (testX13 75) 26 53 154
    (span_checked9 (testX13 75) 26 27 proof13_13item3504)
    (span_checked9 (testX13 75) 53 101 proof13_13item3505)))

theorem low13Level76 : Span9 layer13 76 77 :=
  spanLayer13 76 156 (by decide +kernel)
  (span_join9 (testX13 76) 0 26 156
    (span_join9 (testX13 76) 0 25 26
    (span_checked9 (testX13 76) 0 25 proof13_13item3506)
    (spanXofY13 76 25 53 980 4899 (by decide +kernel)
  (span_join9 (testY13 76 53) 980 1654 5879
    (span_join9 (testY13 76 53) 980 1154 1654
    (span_checked9 (testY13 76 53) 980 174 proof13_13item3507)
    (span_checked9 (testY13 76 53) 1154 500 proof13_13item3508))
    (span_join9 (testY13 76 53) 1654 4233 5879
    (span_checked9 (testY13 76 53) 1654 2579 proof13_13item3509)
    (span_checked9 (testY13 76 53) 4233 1646 proof13_13item3510)))))
    (span_join9 (testX13 76) 26 38 156
    (span_checked9 (testX13 76) 26 12 proof13_13item3511)
    (span_join9 (testX13 76) 38 39 156
    (spanXofY13 76 38 79 56 285 (by decide +kernel)
  (span_join9 (testY13 76 79) 56 57 341
    (spanYofT13 76 79 56 113 406195 1217978 (by decide +kernel)
  sweepPrefix13_76_79_113_406195)
    (span_checked9 (testY13 76 79) 57 284 proof13_13item3512)))
    (span_checked9 (testX13 76) 39 117 proof13_13item3513))))

theorem low13Level77 : Span9 layer13 77 78 :=
  spanLayer13 77 158 (by decide +kernel)
  (span_join9 (testX13 77) 0 26 158
    (span_join9 (testX13 77) 0 25 26
    (span_checked9 (testX13 77) 0 25 proof13_13item3514)
    (spanXofY13 77 25 53 2876 14377 (by decide +kernel)
  (span_join9 (testY13 77 53) 2876 3786 17253
    (span_join9 (testY13 77 53) 2876 3014 3786
    (span_join9 (testY13 77 53) 2876 2930 3014
    (span_join9 (testY13 77 53) 2876 2924 2930
    (span_checked9 (testY13 77 53) 2876 48 proof13_13item3515)
    (span_checked9 (testY13 77 53) 2924 6 proof13_13item3516))
    (span_join9 (testY13 77 53) 2930 2948 3014
    (span_checked9 (testY13 77 53) 2930 18 proof13_13item3517)
    (span_checked9 (testY13 77 53) 2948 66 proof13_13item3518)))
    (span_join9 (testY13 77 53) 3014 3276 3786
    (span_join9 (testY13 77 53) 3014 3128 3276
    (span_checked9 (testY13 77 53) 3014 114 proof13_13item3519)
    (span_checked9 (testY13 77 53) 3128 148 proof13_13item3520))
    (span_join9 (testY13 77 53) 3276 3506 3786
    (span_checked9 (testY13 77 53) 3276 230 proof13_13item3521)
    (span_checked9 (testY13 77 53) 3506 280 proof13_13item3522))))
    (span_join9 (testY13 77 53) 3786 4928 17253
    (span_join9 (testY13 77 53) 3786 4344 4928
    (span_join9 (testY13 77 53) 3786 4074 4344
    (span_checked9 (testY13 77 53) 3786 288 proof13_13item3523)
    (span_checked9 (testY13 77 53) 4074 270 proof13_13item3524))
    (span_join9 (testY13 77 53) 4344 4620 4928
    (span_checked9 (testY13 77 53) 4344 276 proof13_13item3525)
    (span_checked9 (testY13 77 53) 4620 308 proof13_13item3526)))
    (span_join9 (testY13 77 53) 4928 5636 17253
    (span_join9 (testY13 77 53) 4928 5300 5636
    (span_checked9 (testY13 77 53) 4928 372 proof13_13item3527)
    (span_checked9 (testY13 77 53) 5300 336 proof13_13item3528))
    (span_join9 (testY13 77 53) 5636 8882 17253
    (span_checked9 (testY13 77 53) 5636 3246 proof13_13item3529)
    (span_join9 (testY13 77 53) 8882 14382 17253
    (span_checked9 (testY13 77 53) 8882 5500 proof13_13item3530)
    (span_checked9 (testY13 77 53) 14382 2871 proof13_13item3531))))))))
    (span_join9 (testX13 77) 26 47 158
    (span_checked9 (testX13 77) 26 21 proof13_13item3532)
    (span_checked9 (testX13 77) 47 111 proof13_13item3533)))

theorem low13Level78 : Span9 layer13 78 79 :=
  spanLayer13 78 160 (by decide +kernel)
  (span_join9 (testX13 78) 0 38 160
    (span_checked9 (testX13 78) 0 38 proof13_13item3534)
    (span_checked9 (testX13 78) 38 122 proof13_13item3535))

theorem low13Level79 : Span9 layer13 79 80 :=
  spanLayer13 79 162 (by decide +kernel)
  (span_join9 (testX13 79) 0 43 162
    (span_checked9 (testX13 79) 0 43 proof13_13item3536)
    (span_checked9 (testX13 79) 43 119 proof13_13item3537))

theorem low13Level80 : Span9 layer13 80 81 :=
  spanLayer13 80 164 (by decide +kernel)
  (span_join9 (testX13 80) 0 29 164
    (span_checked9 (testX13 80) 0 29 proof13_13item3538)
    (span_join9 (testX13 80) 29 55 164
    (span_checked9 (testX13 80) 29 26 proof13_13item3539)
    (span_checked9 (testX13 80) 55 109 proof13_13item3540)))

theorem low13Level81 : Span9 layer13 81 82 :=
  spanLayer13 81 166 (by decide +kernel)
  (span_join9 (testX13 81) 0 29 166
    (span_checked9 (testX13 81) 0 29 proof13_13item3541)
    (span_join9 (testX13 81) 29 52 166
    (span_checked9 (testX13 81) 29 23 proof13_13item3542)
    (span_checked9 (testX13 81) 52 114 proof13_13item3543)))

theorem low13Level82 : Span9 layer13 82 83 :=
  spanLayer13 82 168 (by decide +kernel)
  (span_join9 (testX13 82) 0 29 168
    (span_checked9 (testX13 82) 0 29 proof13_13item3544)
    (span_join9 (testX13 82) 29 49 168
    (span_checked9 (testX13 82) 29 20 proof13_13item3545)
    (span_checked9 (testX13 82) 49 119 proof13_13item3546)))

theorem low13Level83 : Span9 layer13 83 84 :=
  spanLayer13 83 170 (by decide +kernel)
  (span_join9 (testX13 83) 0 29 170
    (span_join9 (testX13 83) 0 28 29
    (span_checked9 (testX13 83) 0 28 proof13_13item3547)
    (spanXofY13 83 28 59 556 2779 (by decide +kernel)
  (span_join9 (testY13 83 59) 556 2506 3335
    (span_checked9 (testY13 83 59) 556 1950 proof13_13item3548)
    (span_checked9 (testY13 83 59) 2506 829 proof13_13item3549))))
    (span_join9 (testX13 83) 29 68 170
    (span_checked9 (testX13 83) 29 39 proof13_13item3550)
    (span_checked9 (testX13 83) 68 102 proof13_13item3551)))

theorem low13Level84 : Span9 layer13 84 85 :=
  spanLayer13 84 172 (by decide +kernel)
  (span_join9 (testX13 84) 0 29 172
    (span_join9 (testX13 84) 0 28 29
    (span_checked9 (testX13 84) 0 28 proof13_13item3552)
    (spanXofY13 84 28 59 810 4047 (by decide +kernel)
  (span_join9 (testY13 84 59) 810 1196 4857
    (span_join9 (testY13 84 59) 810 811 1196
    (spanYofT13 84 59 810 1621 330595 991340 (by decide +kernel)
  (combineRun13 84 59 1621 330595 991340 44 (by decide)
   (combineRun13 84 59 1621 330595 495670 43 (by decide)
   (combineRun13 84 59 1621 330595 247835 42 (by decide)
   (combineRun13 84 59 1621 330595 123917 41 (by decide)
   (combineRun13 84 59 1621 330595 61958 40 (by decide)
   sweepPrefix13_84_59_1621_330595
   (combineRun13 84 59 1621 361574 30979 39 (by decide)
   (combineRun13 84 59 1621 361574 15489 38 (by decide)
   (combineRun13 84 59 1621 361574 7744 37 (by decide)
   sweepPrefix13_84_59_1621_361574
   (combineRun13 84 59 1621 365446 3872 36 (by decide)
   sweepPrefix13_84_59_1621_365446
   proof13_13item3553))
   proof13_13item3554)
   proof13_13item3555))
   proof13_13item3556)
   proof13_13item3557)
   proof13_13item3558)
   proof13_13item3559))
    (span_checked9 (testY13 84 59) 811 385 proof13_13item3560))
    (span_join9 (testY13 84 59) 1196 3225 4857
    (span_checked9 (testY13 84 59) 1196 2029 proof13_13item3561)
    (span_checked9 (testY13 84 59) 3225 1632 proof13_13item3562)))))
    (span_join9 (testX13 84) 29 32 172
    (span_checked9 (testX13 84) 29 3 proof13_13item3563)
    (span_join9 (testX13 84) 32 55 172
    (span_checked9 (testX13 84) 32 23 proof13_13item3564)
    (span_checked9 (testX13 84) 55 117 proof13_13item3565))))

theorem low13Level85 : Span9 layer13 85 86 :=
  spanLayer13 85 174 (by decide +kernel)
  (span_join9 (testX13 85) 0 29 174
    (span_join9 (testX13 85) 0 28 29
    (span_checked9 (testX13 85) 0 28 proof13_13item3566)
    (spanXofY13 85 28 59 1461 7304 (by decide +kernel)
  (span_join9 (testY13 85 59) 1461 2336 8765
    (span_join9 (testY13 85 59) 1461 1680 2336
    (span_checked9 (testY13 85 59) 1461 219 proof13_13item3567)
    (span_join9 (testY13 85 59) 1680 2010 2336
    (span_checked9 (testY13 85 59) 1680 330 proof13_13item3568)
    (span_checked9 (testY13 85 59) 2010 326 proof13_13item3569)))
    (span_join9 (testY13 85 59) 2336 2720 8765
    (span_checked9 (testY13 85 59) 2336 384 proof13_13item3570)
    (span_join9 (testY13 85 59) 2720 5725 8765
    (span_checked9 (testY13 85 59) 2720 3005 proof13_13item3571)
    (span_checked9 (testY13 85 59) 5725 3040 proof13_13item3572))))))
    (span_join9 (testX13 85) 29 82 174
    (span_checked9 (testX13 85) 29 53 proof13_13item3573)
    (span_checked9 (testX13 85) 82 92 proof13_13item3574)))

theorem low13Level86 : Span9 layer13 86 87 :=
  spanLayer13 86 176 (by decide +kernel)
  (span_join9 (testX13 86) 0 29 176
    (span_join9 (testX13 86) 0 28 29
    (span_checked9 (testX13 86) 0 28 proof13_13item3575)
    (spanXofY13 86 28 59 6823 34103 (by decide +kernel)
  (span_join9 (testY13 86 59) 6823 7334 40926
    (span_join9 (testY13 86 59) 6823 6864 7334
    (span_join9 (testY13 86 59) 6823 6846 6864
    (span_join9 (testY13 86 59) 6823 6834 6846
    (span_join9 (testY13 86 59) 6823 6824 6834
    (span_checked9 (testY13 86 59) 6823 1 proof13_13item3576)
    (span_join9 (testY13 86 59) 6824 6825 6834
    (spanYofT13 86 59 6824 13649 15404733 46193959 (by decide +kernel)
  (combineRun13 86 59 13649 15404733 46193959 44 (by decide)
   (combineRun13 86 59 13649 15404733 23096979 43 (by decide)
   (combineRun13 86 59 13649 15404733 11548489 42 (by decide)
   (combineRun13 86 59 13649 15404733 5774244 41 (by decide)
   (combineRun13 86 59 13649 15404733 2887122 40 (by decide)
   (combineRun13 86 59 13649 15404733 1443561 39 (by decide)
   sweepPrefix13_86_59_13649_15404733
   (combineRun13 86 59 13649 16126513 721781 38 (by decide)
   (combineRun13 86 59 13649 16126513 360890 37 (by decide)
   sweepPrefix13_86_59_13649_16126513
   (combineRun13 86 59 13649 16306958 180445 36 (by decide)
   (combineRun13 86 59 13649 16306958 90222 35 (by decide)
   sweepPrefix13_86_59_13649_16306958
   (combineRun13 86 59 13649 16352069 45111 34 (by decide)
   sweepPrefix13_86_59_13649_16352069
   (combineRun13 86 59 13649 16374624 22556 33 (by decide)
   sweepPrefix13_86_59_13649_16374624
   (combineRun13 86 59 13649 16385902 11278 32 (by decide)
   sweepPrefix13_86_59_13649_16385902
   proof13_13item3577))))
   (combineRun13 86 59 13649 16397180 90223 35 (by decide)
   (combineRun13 86 59 13649 16397180 45111 34 (by decide)
   proof13_13item3578
   proof13_13item3579)
   (combineRun13 86 59 13649 16442291 45112 34 (by decide)
   proof13_13item3580
   proof13_13item3581))))
   (combineRun13 86 59 13649 16487403 360891 37 (by decide)
   (combineRun13 86 59 13649 16487403 180445 36 (by decide)
   (combineRun13 86 59 13649 16487403 90222 35 (by decide)
   (combineRun13 86 59 13649 16487403 45111 34 (by decide)
   proof13_13item3582
   proof13_13item3583)
   (combineRun13 86 59 13649 16532514 45111 34 (by decide)
   proof13_13item3584
   proof13_13item3585))
   (combineRun13 86 59 13649 16577625 90223 35 (by decide)
   (combineRun13 86 59 13649 16577625 45111 34 (by decide)
   proof13_13item3586
   proof13_13item3587)
   proof13_13item3588))
   (combineRun13 86 59 13649 16667848 180446 36 (by decide)
   (combineRun13 86 59 13649 16667848 90223 35 (by decide)
   proof13_13item3589
   proof13_13item3590)
   (combineRun13 86 59 13649 16758071 90223 35 (by decide)
   proof13_13item3591
   proof13_13item3592)))))
   (combineRun13 86 59 13649 16848294 1443561 39 (by decide)
   (combineRun13 86 59 13649 16848294 721780 38 (by decide)
   (combineRun13 86 59 13649 16848294 360890 37 (by decide)
   (combineRun13 86 59 13649 16848294 180445 36 (by decide)
   (combineRun13 86 59 13649 16848294 90222 35 (by decide)
   proof13_13item3593
   proof13_13item3594)
   (combineRun13 86 59 13649 16938516 90223 35 (by decide)
   proof13_13item3595
   proof13_13item3596))
   (combineRun13 86 59 13649 17028739 180445 36 (by decide)
   (combineRun13 86 59 13649 17028739 90222 35 (by decide)
   proof13_13item3597
   proof13_13item3598)
   (combineRun13 86 59 13649 17118961 90223 35 (by decide)
   proof13_13item3599
   proof13_13item3600)))
   (combineRun13 86 59 13649 17209184 360890 37 (by decide)
   (combineRun13 86 59 13649 17209184 180445 36 (by decide)
   proof13_13item3601
   proof13_13item3602)
   (combineRun13 86 59 13649 17389629 180445 36 (by decide)
   proof13_13item3603
   proof13_13item3604)))
   (combineRun13 86 59 13649 17570074 721781 38 (by decide)
   (combineRun13 86 59 13649 17570074 360890 37 (by decide)
   (combineRun13 86 59 13649 17570074 180445 36 (by decide)
   proof13_13item3605
   proof13_13item3606)
   (combineRun13 86 59 13649 17750519 180445 36 (by decide)
   proof13_13item3607
   proof13_13item3608))
   (combineRun13 86 59 13649 17930964 360891 37 (by decide)
   proof13_13item3609
   (combineRun13 86 59 13649 18111409 180446 36 (by decide)
   proof13_13item3610
   proof13_13item3611)))))
   (combineRun13 86 59 13649 18291855 2887122 40 (by decide)
   (combineRun13 86 59 13649 18291855 1443561 39 (by decide)
   (combineRun13 86 59 13649 18291855 721780 38 (by decide)
   proof13_13item3612
   (combineRun13 86 59 13649 18652745 360890 37 (by decide)
   proof13_13item3613
   proof13_13item3614))
   (combineRun13 86 59 13649 19013635 721781 38 (by decide)
   proof13_13item3615
   proof13_13item3616))
   (combineRun13 86 59 13649 19735416 1443561 39 (by decide)
   (combineRun13 86 59 13649 19735416 721780 38 (by decide)
   proof13_13item3617
   proof13_13item3618)
   proof13_13item3619)))
   (combineRun13 86 59 13649 21178977 5774245 41 (by decide)
   (combineRun13 86 59 13649 21178977 2887122 40 (by decide)
   (combineRun13 86 59 13649 21178977 1443561 39 (by decide)
   proof13_13item3620
   proof13_13item3621)
   (combineRun13 86 59 13649 22622538 1443561 39 (by decide)
   proof13_13item3622
   proof13_13item3623))
   (combineRun13 86 59 13649 24066099 2887123 40 (by decide)
   (combineRun13 86 59 13649 24066099 1443561 39 (by decide)
   proof13_13item3624
   proof13_13item3625)
   proof13_13item3626)))
   (combineRun13 86 59 13649 26953222 11548490 42 (by decide)
   (combineRun13 86 59 13649 26953222 5774245 41 (by decide)
   proof13_13item3627
   (combineRun13 86 59 13649 29840344 2887123 40 (by decide)
   proof13_13item3628
   proof13_13item3629))
   (combineRun13 86 59 13649 32727467 5774245 41 (by decide)
   proof13_13item3630
   proof13_13item3631)))
   proof13_13item3632))
    (span_checked9 (testY13 86 59) 6825 9 proof13_13item3633)))
    (span_join9 (testY13 86 59) 6834 6840 6846
    (span_join9 (testY13 86 59) 6834 6835 6840
    (spanYofT13 86 59 6834 13669 2025534 6073940 (by decide +kernel)
  (combineRun13 86 59 13669 2025534 6073940 44 (by decide)
   (combineRun13 86 59 13669 2025534 3036970 43 (by decide)
   (combineRun13 86 59 13669 2025534 1518485 42 (by decide)
   (combineRun13 86 59 13669 2025534 759242 41 (by decide)
   (combineRun13 86 59 13669 2025534 379621 40 (by decide)
   (combineRun13 86 59 13669 2025534 189810 39 (by decide)
   sweepPrefix13_86_59_13669_2025534
   (combineRun13 86 59 13669 2120439 94905 38 (by decide)
   (combineRun13 86 59 13669 2120439 47452 37 (by decide)
   (combineRun13 86 59 13669 2120439 23726 36 (by decide)
   (combineRun13 86 59 13669 2120439 11863 35 (by decide)
   sweepPrefix13_86_59_13669_2120439
   (combineRun13 86 59 13669 2126370 5932 34 (by decide)
   sweepPrefix13_86_59_13669_2126370
   proof13_13item3634))
   proof13_13item3635)
   proof13_13item3636)
   proof13_13item3637))
   proof13_13item3638)
   proof13_13item3639)
   proof13_13item3640)
   proof13_13item3641)
   proof13_13item3642))
    (span_checked9 (testY13 86 59) 6835 5 proof13_13item3643))
    (span_join9 (testY13 86 59) 6840 6841 6846
    (spanYofT13 86 59 6840 13681 1332686 3996306 (by decide +kernel)
  (combineRun13 86 59 13681 1332686 3996306 44 (by decide)
   (combineRun13 86 59 13681 1332686 1998153 43 (by decide)
   (combineRun13 86 59 13681 1332686 999076 42 (by decide)
   (combineRun13 86 59 13681 1332686 499538 41 (by decide)
   (combineRun13 86 59 13681 1332686 249769 40 (by decide)
   (combineRun13 86 59 13681 1332686 124884 39 (by decide)
   (combineRun13 86 59 13681 1332686 62442 38 (by decide)
   (combineRun13 86 59 13681 1332686 31221 37 (by decide)
   sweepPrefix13_86_59_13681_1332686
   (combineRun13 86 59 13681 1348296 15611 36 (by decide)
   (combineRun13 86 59 13681 1348296 7805 35 (by decide)
   sweepPrefix13_86_59_13681_1348296
   (combineRun13 86 59 13681 1352198 3903 34 (by decide)
   sweepPrefix13_86_59_13681_1352198
   proof13_13item3644))
   proof13_13item3645))
   proof13_13item3646)
   proof13_13item3647)
   proof13_13item3648)
   proof13_13item3649)
   proof13_13item3650)
   proof13_13item3651)
   proof13_13item3652))
    (span_checked9 (testY13 86 59) 6841 5 proof13_13item3653))))
    (span_join9 (testY13 86 59) 6846 6854 6864
    (span_join9 (testY13 86 59) 6846 6848 6854
    (span_join9 (testY13 86 59) 6846 6847 6848
    (spanYofT13 86 59 6846 13693 993461 2979078 (by decide +kernel)
  (combineRun13 86 59 13693 993461 2979078 44 (by decide)
   (combineRun13 86 59 13693 993461 1489539 43 (by decide)
   (combineRun13 86 59 13693 993461 744769 42 (by decide)
   (combineRun13 86 59 13693 993461 372384 41 (by decide)
   (combineRun13 86 59 13693 993461 186192 40 (by decide)
   (combineRun13 86 59 13693 993461 93096 39 (by decide)
   (combineRun13 86 59 13693 993461 46548 38 (by decide)
   sweepPrefix13_86_59_13693_993461
   (combineRun13 86 59 13693 1016735 23274 37 (by decide)
   sweepPrefix13_86_59_13693_1016735
   (combineRun13 86 59 13693 1028372 11637 36 (by decide)
   sweepPrefix13_86_59_13693_1028372
   proof13_13item3654)))
   proof13_13item3655)
   proof13_13item3656)
   proof13_13item3657)
   proof13_13item3658)
   proof13_13item3659)
   proof13_13item3660))
    (span_checked9 (testY13 86 59) 6847 1 proof13_13item3661))
    (span_join9 (testY13 86 59) 6848 6849 6854
    (spanYofT13 86 59 6848 13697 915845 2746331 (by decide +kernel)
  (combineRun13 86 59 13697 915845 2746331 44 (by decide)
   (combineRun13 86 59 13697 915845 1373165 43 (by decide)
   (combineRun13 86 59 13697 915845 686582 42 (by decide)
   (combineRun13 86 59 13697 915845 343291 41 (by decide)
   (combineRun13 86 59 13697 915845 171645 40 (by decide)
   (combineRun13 86 59 13697 915845 85822 39 (by decide)
   (combineRun13 86 59 13697 915845 42911 38 (by decide)
   sweepPrefix13_86_59_13697_915845
   (combineRun13 86 59 13697 937300 21456 37 (by decide)
   (combineRun13 86 59 13697 937300 10728 36 (by decide)
   sweepPrefix13_86_59_13697_937300
   (combineRun13 86 59 13697 942664 5364 35 (by decide)
   sweepPrefix13_86_59_13697_942664
   proof13_13item3662))
   proof13_13item3663))
   proof13_13item3664)
   proof13_13item3665)
   proof13_13item3666)
   proof13_13item3667)
   proof13_13item3668)
   proof13_13item3669))
    (span_checked9 (testY13 86 59) 6849 5 proof13_13item3670)))
    (span_join9 (testY13 86 59) 6854 6860 6864
    (span_join9 (testY13 86 59) 6854 6855 6860
    (spanYofT13 86 59 6854 13709 742111 2225358 (by decide +kernel)
  (combineRun13 86 59 13709 742111 2225358 44 (by decide)
   (combineRun13 86 59 13709 742111 1112679 43 (by decide)
   (combineRun13 86 59 13709 742111 556339 42 (by decide)
   (combineRun13 86 59 13709 742111 278169 41 (by decide)
   (combineRun13 86 59 13709 742111 139084 40 (by decide)
   (combineRun13 86 59 13709 742111 69542 39 (by decide)
   (combineRun13 86 59 13709 742111 34771 38 (by decide)
   sweepPrefix13_86_59_13709_742111
   (combineRun13 86 59 13709 759496 17386 37 (by decide)
   sweepPrefix13_86_59_13709_759496
   proof13_13item3671))
   proof13_13item3672)
   proof13_13item3673)
   proof13_13item3674)
   proof13_13item3675)
   proof13_13item3676)
   proof13_13item3677))
    (span_checked9 (testY13 86 59) 6855 5 proof13_13item3678))
    (span_join9 (testY13 86 59) 6860 6861 6864
    (spanYofT13 86 59 6860 13721 623955 1871045 (by decide +kernel)
  (combineRun13 86 59 13721 623955 1871045 44 (by decide)
   (combineRun13 86 59 13721 623955 935522 43 (by decide)
   (combineRun13 86 59 13721 623955 467761 42 (by decide)
   (combineRun13 86 59 13721 623955 233880 41 (by decide)
   (combineRun13 86 59 13721 623955 116940 40 (by decide)
   (combineRun13 86 59 13721 623955 58470 39 (by decide)
   (combineRun13 86 59 13721 623955 29235 38 (by decide)
   sweepPrefix13_86_59_13721_623955
   proof13_13item3679)
   proof13_13item3680)
   proof13_13item3681)
   proof13_13item3682)
   proof13_13item3683)
   proof13_13item3684)
   proof13_13item3685))
    (span_checked9 (testY13 86 59) 6861 3 proof13_13item3686)))))
    (span_join9 (testY13 86 59) 6864 6895 7334
    (span_join9 (testY13 86 59) 6864 6879 6895
    (span_join9 (testY13 86 59) 6864 6865 6879
    (spanYofT13 86 59 6864 13729 564160 1691739 (by decide +kernel)
  (combineRun13 86 59 13729 564160 1691739 44 (by decide)
   (combineRun13 86 59 13729 564160 845869 43 (by decide)
   (combineRun13 86 59 13729 564160 422934 42 (by decide)
   (combineRun13 86 59 13729 564160 211467 41 (by decide)
   (combineRun13 86 59 13729 564160 105733 40 (by decide)
   (combineRun13 86 59 13729 564160 52866 39 (by decide)
   (combineRun13 86 59 13729 564160 26433 38 (by decide)
   (combineRun13 86 59 13729 564160 13216 37 (by decide)
   sweepPrefix13_86_59_13729_564160
   (combineRun13 86 59 13729 570768 6608 36 (by decide)
   (combineRun13 86 59 13729 570768 3304 35 (by decide)
   sweepPrefix13_86_59_13729_570768
   proof13_13item3687)
   proof13_13item3688))
   proof13_13item3689)
   proof13_13item3690)
   proof13_13item3691)
   proof13_13item3692)
   proof13_13item3693)
   proof13_13item3694)
   proof13_13item3695))
    (span_join9 (testY13 86 59) 6865 6878 6879
    (span_checked9 (testY13 86 59) 6865 13 proof13_13item3696)
    (spanYofT13 86 59 6878 13757 422739 1267662 (by decide +kernel)
  (combineRun13 86 59 13757 422739 1267662 44 (by decide)
   (combineRun13 86 59 13757 422739 633831 43 (by decide)
   (combineRun13 86 59 13757 422739 316915 42 (by decide)
   (combineRun13 86 59 13757 422739 158457 41 (by decide)
   (combineRun13 86 59 13757 422739 79228 40 (by decide)
   (combineRun13 86 59 13757 422739 39614 39 (by decide)
   (combineRun13 86 59 13757 422739 19807 38 (by decide)
   sweepPrefix13_86_59_13757_422739
   proof13_13item3697)
   proof13_13item3698)
   proof13_13item3699)
   proof13_13item3700)
   proof13_13item3701)
   proof13_13item3702)
   proof13_13item3703))))
    (span_join9 (testY13 86 59) 6879 6891 6895
    (span_join9 (testY13 86 59) 6879 6890 6891
    (span_checked9 (testY13 86 59) 6879 11 proof13_13item3704)
    (spanYofT13 86 59 6890 13781 348205 1044156 (by decide +kernel)
  (combineRun13 86 59 13781 348205 1044156 44 (by decide)
   (combineRun13 86 59 13781 348205 522078 43 (by decide)
   (combineRun13 86 59 13781 348205 261039 42 (by decide)
   (combineRun13 86 59 13781 348205 130519 41 (by decide)
   (combineRun13 86 59 13781 348205 65259 40 (by decide)
   (combineRun13 86 59 13781 348205 32629 39 (by decide)
   (combineRun13 86 59 13781 348205 16314 38 (by decide)
   (combineRun13 86 59 13781 348205 8157 37 (by decide)
   sweepPrefix13_86_59_13781_348205
   (combineRun13 86 59 13781 352283 4079 36 (by decide)
   sweepPrefix13_86_59_13781_352283
   proof13_13item3705))
   proof13_13item3706)
   proof13_13item3707)
   proof13_13item3708)
   proof13_13item3709)
   proof13_13item3710)
   proof13_13item3711)
   proof13_13item3712)))
    (span_join9 (testY13 86 59) 6891 6894 6895
    (span_checked9 (testY13 86 59) 6891 3 proof13_13item3713)
    (spanYofT13 86 59 6894 13789 328918 986324 (by decide +kernel)
  (combineRun13 86 59 13789 328918 986324 44 (by decide)
   (combineRun13 86 59 13789 328918 493162 43 (by decide)
   (combineRun13 86 59 13789 328918 246581 42 (by decide)
   (combineRun13 86 59 13789 328918 123290 41 (by decide)
   (combineRun13 86 59 13789 328918 61645 40 (by decide)
   (combineRun13 86 59 13789 328918 30822 39 (by decide)
   (combineRun13 86 59 13789 328918 15411 38 (by decide)
   (combineRun13 86 59 13789 328918 7705 37 (by decide)
   sweepPrefix13_86_59_13789_328918
   proof13_13item3714)
   proof13_13item3715)
   proof13_13item3716)
   proof13_13item3717)
   proof13_13item3718)
   proof13_13item3719)
   proof13_13item3720)
   proof13_13item3721)))))
    (span_join9 (testY13 86 59) 6895 7014 7334
    (span_join9 (testY13 86 59) 6895 6950 7014
    (span_join9 (testY13 86 59) 6895 6936 6950
    (span_checked9 (testY13 86 59) 6895 41 proof13_13item3722)
    (span_checked9 (testY13 86 59) 6936 14 proof13_13item3723))
    (span_join9 (testY13 86 59) 6950 6960 7014
    (span_checked9 (testY13 86 59) 6950 10 proof13_13item3724)
    (span_checked9 (testY13 86 59) 6960 54 proof13_13item3725)))
    (span_join9 (testY13 86 59) 7014 7146 7334
    (span_join9 (testY13 86 59) 7014 7074 7146
    (span_checked9 (testY13 86 59) 7014 60 proof13_13item3726)
    (span_checked9 (testY13 86 59) 7074 72 proof13_13item3727))
    (span_join9 (testY13 86 59) 7146 7244 7334
    (span_checked9 (testY13 86 59) 7146 98 proof13_13item3728)
    (span_checked9 (testY13 86 59) 7244 90 proof13_13item3729))))))
    (span_join9 (testY13 86 59) 7334 10910 40926
    (span_join9 (testY13 86 59) 7334 8834 10910
    (span_join9 (testY13 86 59) 7334 7824 8834
    (span_join9 (testY13 86 59) 7334 7526 7824
    (span_checked9 (testY13 86 59) 7334 192 proof13_13item3730)
    (span_join9 (testY13 86 59) 7526 7644 7824
    (span_checked9 (testY13 86 59) 7526 118 proof13_13item3731)
    (span_checked9 (testY13 86 59) 7644 180 proof13_13item3732)))
    (span_join9 (testY13 86 59) 7824 8316 8834
    (span_join9 (testY13 86 59) 7824 8048 8316
    (span_checked9 (testY13 86 59) 7824 224 proof13_13item3733)
    (span_checked9 (testY13 86 59) 8048 268 proof13_13item3734))
    (span_join9 (testY13 86 59) 8316 8594 8834
    (span_checked9 (testY13 86 59) 8316 278 proof13_13item3735)
    (span_checked9 (testY13 86 59) 8594 240 proof13_13item3736))))
    (span_join9 (testY13 86 59) 8834 9858 10910
    (span_join9 (testY13 86 59) 8834 9318 9858
    (span_join9 (testY13 86 59) 8834 9090 9318
    (span_checked9 (testY13 86 59) 8834 256 proof13_13item3737)
    (span_checked9 (testY13 86 59) 9090 228 proof13_13item3738))
    (span_join9 (testY13 86 59) 9318 9606 9858
    (span_checked9 (testY13 86 59) 9318 288 proof13_13item3739)
    (span_checked9 (testY13 86 59) 9606 252 proof13_13item3740)))
    (span_join9 (testY13 86 59) 9858 10376 10910
    (span_join9 (testY13 86 59) 9858 10100 10376
    (span_checked9 (testY13 86 59) 9858 242 proof13_13item3741)
    (span_checked9 (testY13 86 59) 10100 276 proof13_13item3742))
    (span_join9 (testY13 86 59) 10376 10670 10910
    (span_checked9 (testY13 86 59) 10376 294 proof13_13item3743)
    (span_checked9 (testY13 86 59) 10670 240 proof13_13item3744)))))
    (span_join9 (testY13 86 59) 10910 12870 40926
    (span_join9 (testY13 86 59) 10910 11774 12870
    (span_join9 (testY13 86 59) 10910 11220 11774
    (span_checked9 (testY13 86 59) 10910 310 proof13_13item3745)
    (span_join9 (testY13 86 59) 11220 11508 11774
    (span_checked9 (testY13 86 59) 11220 288 proof13_13item3746)
    (span_checked9 (testY13 86 59) 11508 266 proof13_13item3747)))
    (span_join9 (testY13 86 59) 11774 12258 12870
    (span_join9 (testY13 86 59) 11774 11988 12258
    (span_checked9 (testY13 86 59) 11774 214 proof13_13item3748)
    (span_checked9 (testY13 86 59) 11988 270 proof13_13item3749))
    (span_join9 (testY13 86 59) 12258 12594 12870
    (span_checked9 (testY13 86 59) 12258 336 proof13_13item3750)
    (span_checked9 (testY13 86 59) 12594 276 proof13_13item3751))))
    (span_join9 (testY13 86 59) 12870 19588 40926
    (span_join9 (testY13 86 59) 12870 13406 19588
    (span_join9 (testY13 86 59) 12870 13148 13406
    (span_checked9 (testY13 86 59) 12870 278 proof13_13item3752)
    (span_checked9 (testY13 86 59) 13148 258 proof13_13item3753))
    (span_join9 (testY13 86 59) 13406 14088 19588
    (span_checked9 (testY13 86 59) 13406 682 proof13_13item3754)
    (span_checked9 (testY13 86 59) 14088 5500 proof13_13item3755)))
    (span_join9 (testY13 86 59) 19588 30588 40926
    (span_join9 (testY13 86 59) 19588 25088 30588
    (span_checked9 (testY13 86 59) 19588 5500 proof13_13item3756)
    (span_checked9 (testY13 86 59) 25088 5500 proof13_13item3757))
    (span_join9 (testY13 86 59) 30588 36088 40926
    (span_checked9 (testY13 86 59) 30588 5500 proof13_13item3758)
    (span_checked9 (testY13 86 59) 36088 4838 proof13_13item3759)))))))))
    (span_join9 (testX13 86) 29 34 176
    (span_checked9 (testX13 86) 29 5 proof13_13item3760)
    (span_join9 (testX13 86) 34 85 176
    (span_checked9 (testX13 86) 34 51 proof13_13item3761)
    (span_checked9 (testX13 86) 85 91 proof13_13item3762))))

theorem low13Level87 : Span9 layer13 87 88 :=
  spanLayer13 87 178 (by decide +kernel)
  (span_join9 (testX13 87) 0 64 178
    (span_checked9 (testX13 87) 0 64 proof13_13item3763)
    (span_checked9 (testX13 87) 64 114 proof13_13item3764))

theorem low13Level88 : Span9 layer13 88 89 :=
  spanLayer13 88 181 (by decide +kernel)
  (span_join9 (testX13 88) 0 29 181
    (span_checked9 (testX13 88) 0 29 proof13_13item3765)
    (span_join9 (testX13 88) 29 30 181
    (spanXofY13 88 29 61 1674 8367 (by decide +kernel)
  (span_join9 (testY13 88 61) 1674 1681 10041
    (span_join9 (testY13 88 61) 1674 1680 1681
    (span_checked9 (testY13 88 61) 1674 6 proof13_13item3766)
    (spanYofT13 88 61 1680 3361 209510 628262 (by decide +kernel)
  (combineRun13 88 61 3361 209510 628262 44 (by decide)
   (combineRun13 88 61 3361 209510 314131 43 (by decide)
   (combineRun13 88 61 3361 209510 157065 42 (by decide)
   (combineRun13 88 61 3361 209510 78532 41 (by decide)
   (combineRun13 88 61 3361 209510 39266 40 (by decide)
   (combineRun13 88 61 3361 209510 19633 39 (by decide)
   (combineRun13 88 61 3361 209510 9816 38 (by decide)
   (combineRun13 88 61 3361 209510 4908 37 (by decide)
   sweepPrefix13_88_61_3361_209510
   proof13_13item3767)
   proof13_13item3768)
   proof13_13item3769)
   proof13_13item3770)
   proof13_13item3771)
   proof13_13item3772)
   proof13_13item3773)
   proof13_13item3774)))
    (span_join9 (testY13 88 61) 1681 2453 10041
    (span_checked9 (testY13 88 61) 1681 772 proof13_13item3775)
    (span_join9 (testY13 88 61) 2453 5229 10041
    (span_checked9 (testY13 88 61) 2453 2776 proof13_13item3776)
    (span_checked9 (testY13 88 61) 5229 4812 proof13_13item3777)))))
    (span_checked9 (testX13 88) 30 151 proof13_13item3778)))

theorem low13Level89 : Span9 layer13 89 90 :=
  spanLayer13 89 183 (by decide +kernel)
  (span_join9 (testX13 89) 0 30 183
    (span_join9 (testX13 89) 0 29 30
    (span_checked9 (testX13 89) 0 29 proof13_13item3779)
    (spanXofY13 89 29 61 10461 52287 (by decide +kernel)
  (span_join9 (testY13 89 61) 10461 11964 62748
    (span_join9 (testY13 89 61) 10461 10634 11964
    (span_join9 (testY13 89 61) 10461 10530 10634
    (span_join9 (testY13 89 61) 10461 10490 10530
    (span_join9 (testY13 89 61) 10461 10464 10490
    (span_checked9 (testY13 89 61) 10461 3 proof13_13item3780)
    (span_join9 (testY13 89 61) 10464 10465 10490
    (spanYofT13 89 61 10464 20929 15805248 47395689 (by decide +kernel)
  (combineRun13 89 61 20929 15805248 47395689 44 (by decide)
   (combineRun13 89 61 20929 15805248 23697844 43 (by decide)
   (combineRun13 89 61 20929 15805248 11848922 42 (by decide)
   (combineRun13 89 61 20929 15805248 5924461 41 (by decide)
   (combineRun13 89 61 20929 15805248 2962230 40 (by decide)
   (combineRun13 89 61 20929 15805248 1481115 39 (by decide)
   (combineRun13 89 61 20929 15805248 740557 38 (by decide)
   sweepPrefix13_89_61_20929_15805248
   (combineRun13 89 61 20929 16175526 370279 37 (by decide)
   sweepPrefix13_89_61_20929_16175526
   (combineRun13 89 61 20929 16360665 185140 36 (by decide)
   sweepPrefix13_89_61_20929_16360665
   (combineRun13 89 61 20929 16453235 92570 35 (by decide)
   sweepPrefix13_89_61_20929_16453235
   (combineRun13 89 61 20929 16499520 46285 34 (by decide)
   (combineRun13 89 61 20929 16499520 23142 33 (by decide)
   sweepPrefix13_89_61_20929_16499520
   proof13_13item3781)
   proof13_13item3782)))))
   (combineRun13 89 61 20929 16545805 740558 38 (by decide)
   (combineRun13 89 61 20929 16545805 370279 37 (by decide)
   (combineRun13 89 61 20929 16545805 185139 36 (by decide)
   (combineRun13 89 61 20929 16545805 92569 35 (by decide)
   (combineRun13 89 61 20929 16545805 46284 34 (by decide)
   proof13_13item3783
   proof13_13item3784)
   (combineRun13 89 61 20929 16592089 46285 34 (by decide)
   proof13_13item3785
   proof13_13item3786))
   (combineRun13 89 61 20929 16638374 92570 35 (by decide)
   (combineRun13 89 61 20929 16638374 46285 34 (by decide)
   proof13_13item3787
   proof13_13item3788)
   proof13_13item3789))
   (combineRun13 89 61 20929 16730944 185140 36 (by decide)
   (combineRun13 89 61 20929 16730944 92570 35 (by decide)
   proof13_13item3790
   proof13_13item3791)
   (combineRun13 89 61 20929 16823514 92570 35 (by decide)
   proof13_13item3792
   proof13_13item3793)))
   (combineRun13 89 61 20929 16916084 370279 37 (by decide)
   (combineRun13 89 61 20929 16916084 185139 36 (by decide)
   (combineRun13 89 61 20929 16916084 92569 35 (by decide)
   proof13_13item3794
   proof13_13item3795)
   (combineRun13 89 61 20929 17008653 92570 35 (by decide)
   proof13_13item3796
   proof13_13item3797))
   (combineRun13 89 61 20929 17101223 185140 36 (by decide)
   (combineRun13 89 61 20929 17101223 92570 35 (by decide)
   proof13_13item3798
   proof13_13item3799)
   proof13_13item3800))))
   (combineRun13 89 61 20929 17286363 1481115 39 (by decide)
   (combineRun13 89 61 20929 17286363 740557 38 (by decide)
   (combineRun13 89 61 20929 17286363 370278 37 (by decide)
   (combineRun13 89 61 20929 17286363 185139 36 (by decide)
   proof13_13item3801
   proof13_13item3802)
   (combineRun13 89 61 20929 17471502 185139 36 (by decide)
   proof13_13item3803
   proof13_13item3804))
   (combineRun13 89 61 20929 17656641 370279 37 (by decide)
   (combineRun13 89 61 20929 17656641 185139 36 (by decide)
   proof13_13item3805
   proof13_13item3806)
   proof13_13item3807))
   (combineRun13 89 61 20929 18026920 740558 38 (by decide)
   (combineRun13 89 61 20929 18026920 370279 37 (by decide)
   proof13_13item3808
   proof13_13item3809)
   (combineRun13 89 61 20929 18397199 370279 37 (by decide)
   proof13_13item3810
   proof13_13item3811))))
   (combineRun13 89 61 20929 18767478 2962231 40 (by decide)
   (combineRun13 89 61 20929 18767478 1481115 39 (by decide)
   (combineRun13 89 61 20929 18767478 740557 38 (by decide)
   proof13_13item3812
   proof13_13item3813)
   (combineRun13 89 61 20929 19508035 740558 38 (by decide)
   proof13_13item3814
   proof13_13item3815))
   (combineRun13 89 61 20929 20248593 1481116 39 (by decide)
   proof13_13item3816
   proof13_13item3817)))
   (combineRun13 89 61 20929 21729709 5924461 41 (by decide)
   (combineRun13 89 61 20929 21729709 2962230 40 (by decide)
   (combineRun13 89 61 20929 21729709 1481115 39 (by decide)
   proof13_13item3818
   proof13_13item3819)
   proof13_13item3820)
   (combineRun13 89 61 20929 24691939 2962231 40 (by decide)
   proof13_13item3821
   proof13_13item3822)))
   (combineRun13 89 61 20929 27654170 11848922 42 (by decide)
   (combineRun13 89 61 20929 27654170 5924461 41 (by decide)
   proof13_13item3823
   proof13_13item3824)
   proof13_13item3825))
   proof13_13item3826))
    (span_checked9 (testY13 89 61) 10465 25 proof13_13item3827)))
    (span_join9 (testY13 89 61) 10490 10508 10530
    (span_join9 (testY13 89 61) 10490 10491 10508
    (spanYofT13 89 61 10490 20981 1862396 5584825 (by decide +kernel)
  (combineRun13 89 61 20981 1862396 5584825 44 (by decide)
   (combineRun13 89 61 20981 1862396 2792412 43 (by decide)
   (combineRun13 89 61 20981 1862396 1396206 42 (by decide)
   (combineRun13 89 61 20981 1862396 698103 41 (by decide)
   (combineRun13 89 61 20981 1862396 349051 40 (by decide)
   (combineRun13 89 61 20981 1862396 174525 39 (by decide)
   (combineRun13 89 61 20981 1862396 87262 38 (by decide)
   sweepPrefix13_89_61_20981_1862396
   (combineRun13 89 61 20981 1906027 43631 37 (by decide)
   sweepPrefix13_89_61_20981_1906027
   (combineRun13 89 61 20981 1927842 21816 36 (by decide)
   (combineRun13 89 61 20981 1927842 10908 35 (by decide)
   (combineRun13 89 61 20981 1927842 5454 34 (by decide)
   sweepPrefix13_89_61_20981_1927842
   proof13_13item3828)
   proof13_13item3829)
   proof13_13item3830)))
   proof13_13item3831)
   proof13_13item3832)
   proof13_13item3833)
   proof13_13item3834)
   proof13_13item3835)
   proof13_13item3836))
    (span_checked9 (testY13 89 61) 10491 17 proof13_13item3837))
    (span_join9 (testY13 89 61) 10508 10509 10530
    (spanYofT13 89 61 10508 21017 1158082 3472776 (by decide +kernel)
  (combineRun13 89 61 21017 1158082 3472776 44 (by decide)
   (combineRun13 89 61 21017 1158082 1736388 43 (by decide)
   (combineRun13 89 61 21017 1158082 868194 42 (by decide)
   (combineRun13 89 61 21017 1158082 434097 41 (by decide)
   (combineRun13 89 61 21017 1158082 217048 40 (by decide)
   (combineRun13 89 61 21017 1158082 108524 39 (by decide)
   (combineRun13 89 61 21017 1158082 54262 38 (by decide)
   sweepPrefix13_89_61_21017_1158082
   (combineRun13 89 61 21017 1185213 27131 37 (by decide)
   sweepPrefix13_89_61_21017_1185213
   (combineRun13 89 61 21017 1198778 13566 36 (by decide)
   sweepPrefix13_89_61_21017_1198778
   (combineRun13 89 61 21017 1205561 6783 35 (by decide)
   sweepPrefix13_89_61_21017_1205561
   (combineRun13 89 61 21017 1208952 3392 34 (by decide)
   sweepPrefix13_89_61_21017_1208952
   proof13_13item3838)))))
   proof13_13item3839)
   proof13_13item3840)
   proof13_13item3841)
   proof13_13item3842)
   proof13_13item3843)
   proof13_13item3844))
    (span_checked9 (testY13 89 61) 10509 21 proof13_13item3845))))
    (span_join9 (testY13 89 61) 10530 10560 10634
    (span_join9 (testY13 89 61) 10530 10550 10560
    (span_join9 (testY13 89 61) 10530 10531 10550
    (spanYofT13 89 61 10530 21061 792957 2377865 (by decide +kernel)
  (combineRun13 89 61 21061 792957 2377865 44 (by decide)
   (combineRun13 89 61 21061 792957 1188932 43 (by decide)
   (combineRun13 89 61 21061 792957 594466 42 (by decide)
   (combineRun13 89 61 21061 792957 297233 41 (by decide)
   (combineRun13 89 61 21061 792957 148616 40 (by decide)
   (combineRun13 89 61 21061 792957 74308 39 (by decide)
   (combineRun13 89 61 21061 792957 37154 38 (by decide)
   (combineRun13 89 61 21061 792957 18577 37 (by decide)
   sweepPrefix13_89_61_21061_792957
   (combineRun13 89 61 21061 802245 9289 36 (by decide)
   sweepPrefix13_89_61_21061_802245
   proof13_13item3846))
   proof13_13item3847)
   proof13_13item3848)
   proof13_13item3849)
   proof13_13item3850)
   proof13_13item3851)
   proof13_13item3852)
   proof13_13item3853))
    (span_checked9 (testY13 89 61) 10531 19 proof13_13item3854))
    (span_join9 (testY13 89 61) 10550 10551 10560
    (spanYofT13 89 61 10550 21101 616856 1849787 (by decide +kernel)
  (combineRun13 89 61 21101 616856 1849787 44 (by decide)
   (combineRun13 89 61 21101 616856 924893 43 (by decide)
   (combineRun13 89 61 21101 616856 462446 42 (by decide)
   (combineRun13 89 61 21101 616856 231223 41 (by decide)
   (combineRun13 89 61 21101 616856 115611 40 (by decide)
   (combineRun13 89 61 21101 616856 57805 39 (by decide)
   (combineRun13 89 61 21101 616856 28902 38 (by decide)
   sweepPrefix13_89_61_21101_616856
   (combineRun13 89 61 21101 631307 14451 37 (by decide)
   (combineRun13 89 61 21101 631307 7225 36 (by decide)
   (combineRun13 89 61 21101 631307 3612 35 (by decide)
   sweepPrefix13_89_61_21101_631307
   proof13_13item3855)
   proof13_13item3856)
   proof13_13item3857))
   proof13_13item3858)
   proof13_13item3859)
   proof13_13item3860)
   proof13_13item3861)
   proof13_13item3862)
   proof13_13item3863))
    (span_checked9 (testY13 89 61) 10551 9 proof13_13item3864)))
    (span_join9 (testY13 89 61) 10560 10584 10634
    (span_join9 (testY13 89 61) 10560 10561 10584
    (spanYofT13 89 61 10560 21121 555364 1665386 (by decide +kernel)
  (combineRun13 89 61 21121 555364 1665386 44 (by decide)
   (combineRun13 89 61 21121 555364 832693 43 (by decide)
   (combineRun13 89 61 21121 555364 416346 42 (by decide)
   (combineRun13 89 61 21121 555364 208173 41 (by decide)
   (combineRun13 89 61 21121 555364 104086 40 (by decide)
   (combineRun13 89 61 21121 555364 52043 39 (by decide)
   (combineRun13 89 61 21121 555364 26021 38 (by decide)
   (combineRun13 89 61 21121 555364 13010 37 (by decide)
   sweepPrefix13_89_61_21121_555364
   (combineRun13 89 61 21121 561869 6505 36 (by decide)
   (combineRun13 89 61 21121 561869 3252 35 (by decide)
   sweepPrefix13_89_61_21121_561869
   proof13_13item3865)
   proof13_13item3866))
   proof13_13item3867)
   proof13_13item3868)
   proof13_13item3869)
   proof13_13item3870)
   proof13_13item3871)
   proof13_13item3872)
   proof13_13item3873))
    (span_checked9 (testY13 89 61) 10561 23 proof13_13item3874))
    (span_join9 (testY13 89 61) 10584 10585 10634
    (spanYofT13 89 61 10584 21169 448423 1344701 (by decide +kernel)
  (combineRun13 89 61 21169 448423 1344701 44 (by decide)
   (combineRun13 89 61 21169 448423 672350 43 (by decide)
   (combineRun13 89 61 21169 448423 336175 42 (by decide)
   (combineRun13 89 61 21169 448423 168087 41 (by decide)
   (combineRun13 89 61 21169 448423 84043 40 (by decide)
   (combineRun13 89 61 21169 448423 42021 39 (by decide)
   (combineRun13 89 61 21169 448423 21010 38 (by decide)
   (combineRun13 89 61 21169 448423 10505 37 (by decide)
   sweepPrefix13_89_61_21169_448423
   proof13_13item3875)
   proof13_13item3876)
   proof13_13item3877)
   proof13_13item3878)
   proof13_13item3879)
   proof13_13item3880)
   proof13_13item3881)
   proof13_13item3882))
    (span_checked9 (testY13 89 61) 10585 49 proof13_13item3883)))))
    (span_join9 (testY13 89 61) 10634 10850 11964
    (span_join9 (testY13 89 61) 10634 10689 10850
    (span_join9 (testY13 89 61) 10634 10635 10689
    (spanYofT13 89 61 10634 21269 320675 961618 (by decide +kernel)
  (combineRun13 89 61 21269 320675 961618 44 (by decide)
   (combineRun13 89 61 21269 320675 480809 43 (by decide)
   (combineRun13 89 61 21269 320675 240404 42 (by decide)
   (combineRun13 89 61 21269 320675 120202 41 (by decide)
   (combineRun13 89 61 21269 320675 60101 40 (by decide)
   (combineRun13 89 61 21269 320675 30050 39 (by decide)
   (combineRun13 89 61 21269 320675 15025 38 (by decide)
   (combineRun13 89 61 21269 320675 7512 37 (by decide)
   sweepPrefix13_89_61_21269_320675
   (combineRun13 89 61 21269 324431 3756 36 (by decide)
   sweepPrefix13_89_61_21269_324431
   proof13_13item3884))
   proof13_13item3885)
   proof13_13item3886)
   proof13_13item3887)
   proof13_13item3888)
   proof13_13item3889)
   proof13_13item3890)
   proof13_13item3891))
    (span_join9 (testY13 89 61) 10635 10688 10689
    (span_checked9 (testY13 89 61) 10635 53 proof13_13item3892)
    (spanYofT13 89 61 10688 21377 245788 737053 (by decide +kernel)
  (combineRun13 89 61 21377 245788 737053 44 (by decide)
   (combineRun13 89 61 21377 245788 368526 43 (by decide)
   (combineRun13 89 61 21377 245788 184263 42 (by decide)
   (combineRun13 89 61 21377 245788 92131 41 (by decide)
   (combineRun13 89 61 21377 245788 46065 40 (by decide)
   (combineRun13 89 61 21377 245788 23032 39 (by decide)
   (combineRun13 89 61 21377 245788 11516 38 (by decide)
   (combineRun13 89 61 21377 245788 5758 37 (by decide)
   sweepPrefix13_89_61_21377_245788
   proof13_13item3893)
   proof13_13item3894)
   proof13_13item3895)
   proof13_13item3896)
   proof13_13item3897)
   proof13_13item3898)
   proof13_13item3899)
   proof13_13item3900))))
    (span_join9 (testY13 89 61) 10689 10784 10850
    (span_join9 (testY13 89 61) 10689 10758 10784
    (span_checked9 (testY13 89 61) 10689 69 proof13_13item3901)
    (span_checked9 (testY13 89 61) 10758 26 proof13_13item3902))
    (span_join9 (testY13 89 61) 10784 10806 10850
    (span_checked9 (testY13 89 61) 10784 22 proof13_13item3903)
    (span_checked9 (testY13 89 61) 10806 44 proof13_13item3904))))
    (span_join9 (testY13 89 61) 10850 11174 11964
    (span_join9 (testY13 89 61) 10850 10980 11174
    (span_join9 (testY13 89 61) 10850 10920 10980
    (span_checked9 (testY13 89 61) 10850 70 proof13_13item3905)
    (span_checked9 (testY13 89 61) 10920 60 proof13_13item3906))
    (span_join9 (testY13 89 61) 10980 10981 11174
    (spanYofT13 89 61 10980 21961 110566 331559 (by decide +kernel)
  (combineRun13 89 61 21961 110566 331559 44 (by decide)
   (combineRun13 89 61 21961 110566 165779 43 (by decide)
   (combineRun13 89 61 21961 110566 82889 42 (by decide)
   (combineRun13 89 61 21961 110566 41444 41 (by decide)
   (combineRun13 89 61 21961 110566 20722 40 (by decide)
   sweepPrefix13_89_61_21961_110566
   proof13_13item3907)
   proof13_13item3908)
   proof13_13item3909)
   proof13_13item3910)
   proof13_13item3911))
    (span_checked9 (testY13 89 61) 10981 193 proof13_13item3912)))
    (span_join9 (testY13 89 61) 11174 11486 11964
    (span_join9 (testY13 89 61) 11174 11310 11486
    (span_checked9 (testY13 89 61) 11174 136 proof13_13item3913)
    (span_checked9 (testY13 89 61) 11310 176 proof13_13item3914))
    (span_join9 (testY13 89 61) 11486 11778 11964
    (span_checked9 (testY13 89 61) 11486 292 proof13_13item3915)
    (span_checked9 (testY13 89 61) 11778 186 proof13_13item3916))))))
    (span_join9 (testY13 89 61) 11964 17718 62748
    (span_join9 (testY13 89 61) 11964 14466 17718
    (span_join9 (testY13 89 61) 11964 13020 14466
    (span_join9 (testY13 89 61) 11964 12296 13020
    (span_checked9 (testY13 89 61) 11964 332 proof13_13item3917)
    (span_join9 (testY13 89 61) 12296 12674 13020
    (span_checked9 (testY13 89 61) 12296 378 proof13_13item3918)
    (span_checked9 (testY13 89 61) 12674 346 proof13_13item3919)))
    (span_join9 (testY13 89 61) 13020 13704 14466
    (span_join9 (testY13 89 61) 13020 13350 13704
    (span_checked9 (testY13 89 61) 13020 330 proof13_13item3920)
    (span_checked9 (testY13 89 61) 13350 354 proof13_13item3921))
    (span_join9 (testY13 89 61) 13704 14144 14466
    (span_checked9 (testY13 89 61) 13704 440 proof13_13item3922)
    (span_checked9 (testY13 89 61) 14144 322 proof13_13item3923))))
    (span_join9 (testY13 89 61) 14466 16086 17718
    (span_join9 (testY13 89 61) 14466 15248 16086
    (span_join9 (testY13 89 61) 14466 14916 15248
    (span_checked9 (testY13 89 61) 14466 450 proof13_13item3924)
    (span_checked9 (testY13 89 61) 14916 332 proof13_13item3925))
    (span_join9 (testY13 89 61) 15248 15618 16086
    (span_checked9 (testY13 89 61) 15248 370 proof13_13item3926)
    (span_checked9 (testY13 89 61) 15618 468 proof13_13item3927)))
    (span_join9 (testY13 89 61) 16086 16806 17718
    (span_join9 (testY13 89 61) 16086 16470 16806
    (span_checked9 (testY13 89 61) 16086 384 proof13_13item3928)
    (span_checked9 (testY13 89 61) 16470 336 proof13_13item3929))
    (span_join9 (testY13 89 61) 16806 17228 17718
    (span_checked9 (testY13 89 61) 16806 422 proof13_13item3930)
    (span_checked9 (testY13 89 61) 17228 490 proof13_13item3931)))))
    (span_join9 (testY13 89 61) 17718 23385 62748
    (span_join9 (testY13 89 61) 17718 19356 23385
    (span_join9 (testY13 89 61) 17718 18498 19356
    (span_join9 (testY13 89 61) 17718 18120 18498
    (span_checked9 (testY13 89 61) 17718 402 proof13_13item3932)
    (span_checked9 (testY13 89 61) 18120 378 proof13_13item3933))
    (span_join9 (testY13 89 61) 18498 18816 19356
    (span_checked9 (testY13 89 61) 18498 318 proof13_13item3934)
    (span_checked9 (testY13 89 61) 18816 540 proof13_13item3935)))
    (span_join9 (testY13 89 61) 19356 20264 23385
    (span_join9 (testY13 89 61) 19356 19874 20264
    (span_checked9 (testY13 89 61) 19356 518 proof13_13item3936)
    (span_checked9 (testY13 89 61) 19874 390 proof13_13item3937))
    (span_join9 (testY13 89 61) 20264 20694 23385
    (span_checked9 (testY13 89 61) 20264 430 proof13_13item3938)
    (span_checked9 (testY13 89 61) 20694 2691 proof13_13item3939))))
    (span_join9 (testY13 89 61) 23385 45385 62748
    (span_join9 (testY13 89 61) 23385 34385 45385
    (span_join9 (testY13 89 61) 23385 28885 34385
    (span_checked9 (testY13 89 61) 23385 5500 proof13_13item3940)
    (span_checked9 (testY13 89 61) 28885 5500 proof13_13item3941))
    (span_join9 (testY13 89 61) 34385 39885 45385
    (span_checked9 (testY13 89 61) 34385 5500 proof13_13item3942)
    (span_checked9 (testY13 89 61) 39885 5500 proof13_13item3943)))
    (span_join9 (testY13 89 61) 45385 56385 62748
    (span_join9 (testY13 89 61) 45385 50885 56385
    (span_checked9 (testY13 89 61) 45385 5500 proof13_13item3944)
    (span_checked9 (testY13 89 61) 50885 5500 proof13_13item3945))
    (span_join9 (testY13 89 61) 56385 61885 62748
    (span_checked9 (testY13 89 61) 56385 5500 proof13_13item3946)
    (span_checked9 (testY13 89 61) 61885 863 proof13_13item3947)))))))))
    (span_join9 (testX13 89) 30 53 183
    (span_checked9 (testX13 89) 30 23 proof13_13item3948)
    (span_checked9 (testX13 89) 53 130 proof13_13item3949)))

theorem low13Level90 : Span9 layer13 90 91 :=
  spanLayer13 90 185 (by decide +kernel)
  (span_join9 (testX13 90) 0 36 185
    (span_join9 (testX13 90) 0 35 36
    (span_checked9 (testX13 90) 0 35 proof13_13item3950)
    (spanXofY13 90 35 73 146 734 (by decide +kernel)
  (span_join9 (testY13 90 73) 146 147 880
    (spanYofT13 90 73 146 293 98438 295192 (by decide +kernel)
  (combineRun13 90 73 293 98438 295192 44 (by decide)
   (combineRun13 90 73 293 98438 147596 43 (by decide)
   (combineRun13 90 73 293 98438 73798 42 (by decide)
   (combineRun13 90 73 293 98438 36899 41 (by decide)
   (combineRun13 90 73 293 98438 18449 40 (by decide)
   (combineRun13 90 73 293 98438 9224 39 (by decide)
   sweepPrefix13_90_73_293_98438
   proof13_13item3951)
   proof13_13item3952)
   proof13_13item3953)
   proof13_13item3954)
   proof13_13item3955)
   proof13_13item3956))
    (span_checked9 (testY13 90 73) 147 733 proof13_13item3957))))
    (span_join9 (testX13 90) 36 140 185
    (span_checked9 (testX13 90) 36 104 proof13_13item3958)
    (span_checked9 (testX13 90) 140 45 proof13_13item3959)))

theorem low13Level91 : Span9 layer13 91 92 :=
  spanLayer13 91 187 (by decide +kernel)
  (span_join9 (testX13 91) 0 49 187
    (span_checked9 (testX13 91) 0 49 proof13_13item3960)
    (span_checked9 (testX13 91) 49 138 proof13_13item3961))

theorem low13Level92 : Span9 layer13 92 93 :=
  spanLayer13 92 189 (by decide +kernel)
  (span_join9 (testX13 92) 0 47 189
    (span_checked9 (testX13 92) 0 47 proof13_13item3962)
    (span_checked9 (testX13 92) 47 142 proof13_13item3963))

theorem low13Level93 : Span9 layer13 93 94 :=
  spanLayer13 93 191 (by decide +kernel)
  (span_join9 (testX13 93) 0 38 191
    (span_checked9 (testX13 93) 0 38 proof13_13item3964)
    (span_join9 (testX13 93) 38 94 191
    (span_checked9 (testX13 93) 38 56 proof13_13item3965)
    (span_checked9 (testX13 93) 94 97 proof13_13item3966)))

theorem low13Level94 : Span9 layer13 94 95 :=
  spanLayer13 94 193 (by decide +kernel)
  (span_join9 (testX13 94) 0 34 193
    (span_checked9 (testX13 94) 0 34 proof13_13item3967)
    (span_join9 (testX13 94) 34 53 193
    (span_checked9 (testX13 94) 34 19 proof13_13item3968)
    (span_checked9 (testX13 94) 53 140 proof13_13item3969)))

theorem low13Level95 : Span9 layer13 95 96 :=
  spanLayer13 95 195 (by decide +kernel)
  (span_join9 (testX13 95) 0 34 195
    (span_checked9 (testX13 95) 0 34 proof13_13item3970)
    (span_join9 (testX13 95) 34 52 195
    (span_checked9 (testX13 95) 34 18 proof13_13item3971)
    (span_checked9 (testX13 95) 52 143 proof13_13item3972)))

theorem low13Level96 : Span9 layer13 96 97 :=
  spanLayer13 96 197 (by decide +kernel)
  (span_join9 (testX13 96) 0 33 197
    (span_join9 (testX13 96) 0 32 33
    (span_checked9 (testX13 96) 0 32 proof13_13item3973)
    (spanXofY13 96 32 67 1233 6162 (by decide +kernel)
  (span_join9 (testY13 96 67) 1233 3004 7395
    (span_checked9 (testY13 96 67) 1233 1771 proof13_13item3974)
    (span_checked9 (testY13 96 67) 3004 4391 proof13_13item3975))))
    (span_join9 (testX13 96) 33 64 197
    (span_checked9 (testX13 96) 33 31 proof13_13item3976)
    (span_checked9 (testX13 96) 64 133 proof13_13item3977)))

theorem low13Level97 : Span9 layer13 97 98 :=
  spanLayer13 97 199 (by decide +kernel)
  (span_join9 (testX13 97) 0 33 199
    (span_join9 (testX13 97) 0 32 33
    (span_checked9 (testX13 97) 0 32 proof13_13item3978)
    (spanXofY13 97 32 67 2567 12832 (by decide +kernel)
  (span_join9 (testY13 97 67) 2567 2928 15399
    (span_join9 (testY13 97 67) 2567 2576 2928
    (span_checked9 (testY13 97 67) 2567 9 proof13_13item3979)
    (span_join9 (testY13 97 67) 2576 2577 2928
    (spanYofT13 97 67 2576 5153 344451 1032951 (by decide +kernel)
  (combineRun13 97 67 5153 344451 1032951 44 (by decide)
   (combineRun13 97 67 5153 344451 516475 43 (by decide)
   (combineRun13 97 67 5153 344451 258237 42 (by decide)
   (combineRun13 97 67 5153 344451 129118 41 (by decide)
   (combineRun13 97 67 5153 344451 64559 40 (by decide)
   (combineRun13 97 67 5153 344451 32279 39 (by decide)
   (combineRun13 97 67 5153 344451 16139 38 (by decide)
   (combineRun13 97 67 5153 344451 8069 37 (by decide)
   (combineRun13 97 67 5153 344451 4034 36 (by decide)
   sweepPrefix13_97_67_5153_344451
   proof13_13item3980)
   proof13_13item3981)
   proof13_13item3982)
   proof13_13item3983)
   proof13_13item3984)
   proof13_13item3985)
   proof13_13item3986)
   proof13_13item3987)
   proof13_13item3988))
    (span_checked9 (testY13 97 67) 2577 351 proof13_13item3989)))
    (span_join9 (testY13 97 67) 2928 9564 15399
    (span_join9 (testY13 97 67) 2928 4514 9564
    (span_checked9 (testY13 97 67) 2928 1586 proof13_13item3990)
    (span_checked9 (testY13 97 67) 4514 5050 proof13_13item3991))
    (span_join9 (testY13 97 67) 9564 15064 15399
    (span_checked9 (testY13 97 67) 9564 5500 proof13_13item3992)
    (span_checked9 (testY13 97 67) 15064 335 proof13_13item3993))))))
    (span_join9 (testX13 97) 33 38 199
    (span_checked9 (testX13 97) 33 5 proof13_13item3994)
    (span_join9 (testX13 97) 38 80 199
    (span_checked9 (testX13 97) 38 42 proof13_13item3995)
    (span_checked9 (testX13 97) 80 119 proof13_13item3996))))

theorem low13Level98 : Span9 layer13 98 99 :=
  spanLayer13 98 201 (by decide +kernel)
  (span_join9 (testX13 98) 0 43 201
    (span_checked9 (testX13 98) 0 43 proof13_13item3997)
    (span_join9 (testX13 98) 43 119 201
    (span_checked9 (testX13 98) 43 76 proof13_13item3998)
    (span_checked9 (testX13 98) 119 82 proof13_13item3999)))

theorem low13Level99 : Span9 layer13 99 100 :=
  spanLayer13 99 203 (by decide +kernel)
  (span_join9 (testX13 99) 0 38 203
    (span_checked9 (testX13 99) 0 38 proof13_13item4000)
    (span_join9 (testX13 99) 38 77 203
    (span_checked9 (testX13 99) 38 39 proof13_13item4001)
    (span_checked9 (testX13 99) 77 126 proof13_13item4002)))

theorem low13Level100 : Span9 layer13 100 101 :=
  spanLayer13 100 205 (by decide +kernel)
  (span_join9 (testX13 100) 0 35 205
    (span_checked9 (testX13 100) 0 35 proof13_13item4003)
    (span_join9 (testX13 100) 35 53 205
    (span_checked9 (testX13 100) 35 18 proof13_13item4004)
    (span_checked9 (testX13 100) 53 152 proof13_13item4005)))

theorem low13Level101 : Span9 layer13 101 102 :=
  spanLayer13 101 207 (by decide +kernel)
  (span_join9 (testX13 101) 0 35 207
    (span_join9 (testX13 101) 0 34 35
    (span_checked9 (testX13 101) 0 34 proof13_13item4006)
    (spanXofY13 101 34 71 962 4811 (by decide +kernel)
  (span_join9 (testY13 101 71) 962 5538 5773
    (span_checked9 (testY13 101 71) 962 4576 proof13_13item4007)
    (span_checked9 (testY13 101 71) 5538 235 proof13_13item4008))))
    (span_join9 (testX13 101) 35 52 207
    (span_checked9 (testX13 101) 35 17 proof13_13item4009)
    (span_checked9 (testX13 101) 52 155 proof13_13item4010)))

theorem low13Level102 : Span9 layer13 102 103 :=
  spanLayer13 102 209 (by decide +kernel)
  (span_join9 (testX13 102) 0 35 209
    (span_join9 (testX13 102) 0 34 35
    (span_checked9 (testX13 102) 0 34 proof13_13item4011)
    (spanXofY13 102 34 71 1519 7594 (by decide +kernel)
  (span_join9 (testY13 102 71) 1519 5493 9113
    (span_checked9 (testY13 102 71) 1519 3974 proof13_13item4012)
    (span_checked9 (testY13 102 71) 5493 3620 proof13_13item4013))))
    (span_join9 (testX13 102) 35 43 209
    (span_checked9 (testX13 102) 35 8 proof13_13item4014)
    (span_join9 (testX13 102) 43 89 209
    (span_checked9 (testX13 102) 43 46 proof13_13item4015)
    (span_checked9 (testX13 102) 89 120 proof13_13item4016))))

theorem low13Level103 : Span9 layer13 103 104 :=
  spanLayer13 103 211 (by decide +kernel)
  (span_join9 (testX13 103) 0 35 211
    (span_join9 (testX13 103) 0 34 35
    (span_checked9 (testX13 103) 0 34 proof13_13item4017)
    (spanXofY13 103 34 71 3512 17554 (by decide +kernel)
  (span_join9 (testY13 103 71) 3512 8626 21066
    (span_join9 (testY13 103 71) 3512 3764 8626
    (span_checked9 (testY13 103 71) 3512 252 proof13_13item4018)
    (span_join9 (testY13 103 71) 3764 4528 8626
    (span_checked9 (testY13 103 71) 3764 764 proof13_13item4019)
    (span_checked9 (testY13 103 71) 4528 4098 proof13_13item4020)))
    (span_join9 (testY13 103 71) 8626 14126 21066
    (span_checked9 (testY13 103 71) 8626 5500 proof13_13item4021)
    (span_join9 (testY13 103 71) 14126 19626 21066
    (span_checked9 (testY13 103 71) 14126 5500 proof13_13item4022)
    (span_checked9 (testY13 103 71) 19626 1440 proof13_13item4023))))))
    (span_join9 (testX13 103) 35 40 211
    (span_checked9 (testX13 103) 35 5 proof13_13item4024)
    (span_join9 (testX13 103) 40 74 211
    (span_checked9 (testX13 103) 40 34 proof13_13item4025)
    (span_checked9 (testX13 103) 74 137 proof13_13item4026))))

theorem low13Level104 : Span9 layer13 104 105 :=
  spanLayer13 104 213 (by decide +kernel)
  (span_join9 (testX13 104) 0 40 213
    (span_checked9 (testX13 104) 0 40 proof13_13item4027)
    (span_join9 (testX13 104) 40 133 213
    (span_checked9 (testX13 104) 40 93 proof13_13item4028)
    (span_checked9 (testX13 104) 133 80 proof13_13item4029)))

theorem low13Level105 : Span9 layer13 105 106 :=
  spanLayer13 105 216 (by decide +kernel)
  (span_join9 (testX13 105) 0 36 216
    (span_join9 (testX13 105) 0 35 36
    (span_checked9 (testX13 105) 0 35 proof13_13item4030)
    (spanXofY13 105 35 73 1687 8436 (by decide +kernel)
  (span_join9 (testY13 105 73) 1687 4199 10123
    (span_checked9 (testY13 105 73) 1687 2512 proof13_13item4031)
    (span_join9 (testY13 105 73) 4199 9699 10123
    (span_checked9 (testY13 105 73) 4199 5500 proof13_13item4032)
    (span_checked9 (testY13 105 73) 9699 424 proof13_13item4033)))))
    (span_join9 (testX13 105) 36 53 216
    (span_checked9 (testX13 105) 36 17 proof13_13item4034)
    (span_join9 (testX13 105) 53 134 216
    (span_checked9 (testX13 105) 53 81 proof13_13item4035)
    (span_checked9 (testX13 105) 134 82 proof13_13item4036))))

theorem low13Level106 : Span9 layer13 106 107 :=
  spanLayer13 106 218 (by decide +kernel)
  (span_join9 (testX13 106) 0 36 218
    (span_join9 (testX13 106) 0 35 36
    (span_checked9 (testX13 106) 0 35 proof13_13item4037)
    (spanXofY13 106 35 73 4165 20818 (by decide +kernel)
  (span_join9 (testY13 106 73) 4165 8854 24983
    (span_join9 (testY13 106 73) 4165 4370 8854
    (span_checked9 (testY13 106 73) 4165 205 proof13_13item4038)
    (span_join9 (testY13 106 73) 4370 5066 8854
    (span_checked9 (testY13 106 73) 4370 696 proof13_13item4039)
    (span_checked9 (testY13 106 73) 5066 3788 proof13_13item4040)))
    (span_join9 (testY13 106 73) 8854 14354 24983
    (span_checked9 (testY13 106 73) 8854 5500 proof13_13item4041)
    (span_join9 (testY13 106 73) 14354 19854 24983
    (span_checked9 (testY13 106 73) 14354 5500 proof13_13item4042)
    (span_checked9 (testY13 106 73) 19854 5129 proof13_13item4043))))))
    (span_join9 (testX13 106) 36 52 218
    (span_checked9 (testX13 106) 36 16 proof13_13item4044)
    (span_join9 (testX13 106) 52 119 218
    (span_checked9 (testX13 106) 52 67 proof13_13item4045)
    (span_checked9 (testX13 106) 119 99 proof13_13item4046))))

theorem low13Level107 : Span9 layer13 107 108 :=
  spanLayer13 107 220 (by decide +kernel)
  (span_join9 (testX13 107) 0 52 220
    (span_checked9 (testX13 107) 0 52 proof13_13item4047)
    (span_join9 (testX13 107) 52 115 220
    (span_checked9 (testX13 107) 52 63 proof13_13item4048)
    (span_checked9 (testX13 107) 115 105 proof13_13item4049)))

theorem low13Level108 : Span9 layer13 108 109 :=
  spanLayer13 108 222 (by decide +kernel)
  (span_join9 (testX13 108) 0 50 222
    (span_checked9 (testX13 108) 0 50 proof13_13item4050)
    (span_join9 (testX13 108) 50 104 222
    (span_checked9 (testX13 108) 50 54 proof13_13item4051)
    (span_checked9 (testX13 108) 104 118 proof13_13item4052)))

theorem low13Level109 : Span9 layer13 109 110 :=
  spanLayer13 109 224 (by decide +kernel)
  (span_join9 (testX13 109) 0 77 224
    (span_checked9 (testX13 109) 0 77 proof13_13item4053)
    (span_checked9 (testX13 109) 77 147 proof13_13item4054))

theorem low13Level110 : Span9 layer13 110 111 :=
  spanLayer13 110 226 (by decide +kernel)
  (span_join9 (testX13 110) 0 43 226
    (span_checked9 (testX13 110) 0 43 proof13_13item4055)
    (span_join9 (testX13 110) 43 80 226
    (span_checked9 (testX13 110) 43 37 proof13_13item4056)
    (span_checked9 (testX13 110) 80 146 proof13_13item4057)))

theorem low13Level111 : Span9 layer13 111 112 :=
  spanLayer13 111 228 (by decide +kernel)
  (span_join9 (testX13 111) 0 68 228
    (span_join9 (testX13 111) 0 43 68
    (span_checked9 (testX13 111) 0 43 proof13_13item4058)
    (span_checked9 (testX13 111) 43 25 proof13_13item4059))
    (span_join9 (testX13 111) 68 185 228
    (span_checked9 (testX13 111) 68 117 proof13_13item4060)
    (span_checked9 (testX13 111) 185 43 proof13_13item4061)))

theorem low13Level112 : Span9 layer13 112 113 :=
  spanLayer13 112 230 (by decide +kernel)
  (span_join9 (testX13 112) 0 55 230
    (span_join9 (testX13 112) 0 40 55
    (span_checked9 (testX13 112) 0 40 proof13_13item4062)
    (span_checked9 (testX13 112) 40 15 proof13_13item4063))
    (span_join9 (testX13 112) 55 154 230
    (span_checked9 (testX13 112) 55 99 proof13_13item4064)
    (span_checked9 (testX13 112) 154 76 proof13_13item4065)))

theorem low13Level113 : Span9 layer13 113 114 :=
  spanLayer13 113 232 (by decide +kernel)
  (span_join9 (testX13 113) 0 39 232
    (span_join9 (testX13 113) 0 38 39
    (span_checked9 (testX13 113) 0 38 proof13_13item4066)
    (spanXofY13 113 38 79 1362 6812 (by decide +kernel)
  (span_join9 (testY13 113 79) 1362 6812 8174
    (span_checked9 (testY13 113 79) 1362 5450 proof13_13item4067)
    (span_checked9 (testY13 113 79) 6812 1362 proof13_13item4068))))
    (span_join9 (testX13 113) 39 52 232
    (span_checked9 (testX13 113) 39 13 proof13_13item4069)
    (span_join9 (testX13 113) 52 98 232
    (span_checked9 (testX13 113) 52 46 proof13_13item4070)
    (span_checked9 (testX13 113) 98 134 proof13_13item4071))))

theorem low13Level114 : Span9 layer13 114 115 :=
  spanLayer13 114 234 (by decide +kernel)
  (span_join9 (testX13 114) 0 39 234
    (span_join9 (testX13 114) 0 38 39
    (span_checked9 (testX13 114) 0 38 proof13_13item4072)
    (spanXofY13 114 38 79 2328 11638 (by decide +kernel)
  (span_join9 (testY13 114 79) 2328 4505 13966
    (span_checked9 (testY13 114 79) 2328 2177 proof13_13item4073)
    (span_join9 (testY13 114 79) 4505 10005 13966
    (span_checked9 (testY13 114 79) 4505 5500 proof13_13item4074)
    (span_checked9 (testY13 114 79) 10005 3961 proof13_13item4075)))))
    (span_join9 (testX13 114) 39 50 234
    (span_checked9 (testX13 114) 39 11 proof13_13item4076)
    (span_join9 (testX13 114) 50 89 234
    (span_checked9 (testX13 114) 50 39 proof13_13item4077)
    (span_checked9 (testX13 114) 89 145 proof13_13item4078))))

theorem low13Level115 : Span9 layer13 115 116 :=
  spanLayer13 115 236 (by decide +kernel)
  (span_join9 (testX13 115) 0 39 236
    (span_join9 (testX13 115) 0 38 39
    (span_checked9 (testX13 115) 0 38 proof13_13item4079)
    (spanXofY13 115 38 79 7664 38311 (by decide +kernel)
  (span_join9 (testY13 115 79) 7664 20627 45975
    (span_join9 (testY13 115 79) 7664 7866 20627
    (span_join9 (testY13 115 79) 7664 7665 7866
    (spanYofT13 115 79 7664 15329 67100884 201237000 (by decide +kernel)
  (combineRun13 115 79 15329 67100884 201237000 44 (by decide)
   (combineRun13 115 79 15329 67100884 100618500 43 (by decide)
   (combineRun13 115 79 15329 67100884 50309250 42 (by decide)
   (combineRun13 115 79 15329 67100884 25154625 41 (by decide)
   (combineRun13 115 79 15329 67100884 12577312 40 (by decide)
   (combineRun13 115 79 15329 67100884 6288656 39 (by decide)
   (combineRun13 115 79 15329 67100884 3144328 38 (by decide)
   (combineRun13 115 79 15329 67100884 1572164 37 (by decide)
   (combineRun13 115 79 15329 67100884 786082 36 (by decide)
   (combineRun13 115 79 15329 67100884 393041 35 (by decide)
   (combineRun13 115 79 15329 67100884 196520 34 (by decide)
   (combineRun13 115 79 15329 67100884 98260 33 (by decide)
   sweepPrefix13_115_79_15329_67100884
   (combineRun13 115 79 15329 67150014 49130 32 (by decide)
   (combineRun13 115 79 15329 67150014 24565 31 (by decide)
   sweepPrefix13_115_79_15329_67150014
   (combineRun13 115 79 15329 67162296 12283 30 (by decide)
   sweepPrefix13_115_79_15329_67162296
   proof13_13item4080))
   proof13_13item4081))
   proof13_13item4082)
   proof13_13item4083)
   proof13_13item4084)
   proof13_13item4085)
   proof13_13item4086)
   proof13_13item4087)
   proof13_13item4088)
   proof13_13item4089)
   proof13_13item4090)
   proof13_13item4091)
   proof13_13item4092))
    (span_checked9 (testY13 115 79) 7665 201 proof13_13item4093))
    (span_join9 (testY13 115 79) 7866 9877 20627
    (span_checked9 (testY13 115 79) 7866 2011 proof13_13item4094)
    (span_join9 (testY13 115 79) 9877 15127 20627
    (span_checked9 (testY13 115 79) 9877 5250 proof13_13item4095)
    (span_checked9 (testY13 115 79) 15127 5500 proof13_13item4096))))
    (span_join9 (testY13 115 79) 20627 31627 45975
    (span_join9 (testY13 115 79) 20627 26127 31627
    (span_checked9 (testY13 115 79) 20627 5500 proof13_13item4097)
    (span_checked9 (testY13 115 79) 26127 5500 proof13_13item4098))
    (span_join9 (testY13 115 79) 31627 37127 45975
    (span_checked9 (testY13 115 79) 31627 5500 proof13_13item4099)
    (span_join9 (testY13 115 79) 37127 42627 45975
    (span_checked9 (testY13 115 79) 37127 5500 proof13_13item4100)
    (span_checked9 (testY13 115 79) 42627 3348 proof13_13item4101)))))))
    (span_join9 (testX13 115) 39 49 236
    (span_checked9 (testX13 115) 39 10 proof13_13item4102)
    (span_join9 (testX13 115) 49 82 236
    (span_checked9 (testX13 115) 49 33 proof13_13item4103)
    (span_checked9 (testX13 115) 82 154 proof13_13item4104))))

theorem low13Level116 : Span9 layer13 116 117 :=
  spanLayer13 116 238 (by decide +kernel)
  (span_join9 (testX13 116) 0 73 238
    (span_join9 (testX13 116) 0 47 73
    (span_checked9 (testX13 116) 0 47 proof13_13item4105)
    (span_checked9 (testX13 116) 47 26 proof13_13item4106))
    (span_join9 (testX13 116) 73 173 238
    (span_checked9 (testX13 116) 73 100 proof13_13item4107)
    (span_checked9 (testX13 116) 173 65 proof13_13item4108)))

theorem low13Level117 : Span9 layer13 117 118 :=
  spanLayer13 117 240 (by decide +kernel)
  (span_join9 (testX13 117) 0 64 240
    (span_join9 (testX13 117) 0 43 64
    (span_checked9 (testX13 117) 0 43 proof13_13item4109)
    (span_checked9 (testX13 117) 43 21 proof13_13item4110))
    (span_join9 (testX13 117) 64 145 240
    (span_checked9 (testX13 117) 64 81 proof13_13item4111)
    (span_checked9 (testX13 117) 145 95 proof13_13item4112)))

theorem low13Level118 : Span9 layer13 118 119 :=
  spanLayer13 118 242 (by decide +kernel)
  (span_join9 (testX13 118) 0 41 242
    (span_join9 (testX13 118) 0 40 41
    (span_checked9 (testX13 118) 0 40 proof13_13item4113)
    (spanXofY13 118 40 83 1115 5574 (by decide +kernel)
  (span_join9 (testY13 118 83) 1115 6565 6689
    (span_checked9 (testY13 118 83) 1115 5450 proof13_13item4114)
    (span_checked9 (testY13 118 83) 6565 124 proof13_13item4115))))
    (span_join9 (testX13 118) 41 55 242
    (span_checked9 (testX13 118) 41 14 proof13_13item4116)
    (span_join9 (testX13 118) 55 110 242
    (span_checked9 (testX13 118) 55 55 proof13_13item4117)
    (span_checked9 (testX13 118) 110 132 proof13_13item4118))))

theorem low13Level119 : Span9 layer13 119 120 :=
  spanLayer13 119 244 (by decide +kernel)
  (span_join9 (testX13 119) 0 41 244
    (span_join9 (testX13 119) 0 40 41
    (span_checked9 (testX13 119) 0 40 proof13_13item4119)
    (spanXofY13 119 40 83 1618 8093 (by decide +kernel)
  (span_join9 (testY13 119 83) 1618 7068 9711
    (span_checked9 (testY13 119 83) 1618 5450 proof13_13item4120)
    (span_checked9 (testY13 119 83) 7068 2643 proof13_13item4121))))
    (span_join9 (testX13 119) 41 53 244
    (span_checked9 (testX13 119) 41 12 proof13_13item4122)
    (span_join9 (testX13 119) 53 97 244
    (span_checked9 (testX13 119) 53 44 proof13_13item4123)
    (span_checked9 (testX13 119) 97 147 proof13_13item4124))))

theorem low13Level120 : Span9 layer13 120 121 :=
  spanLayer13 120 246 (by decide +kernel)
  (span_join9 (testX13 120) 0 55 246
    (span_checked9 (testX13 120) 0 55 proof13_13item4125)
    (span_join9 (testX13 120) 55 104 246
    (span_checked9 (testX13 120) 55 49 proof13_13item4126)
    (span_checked9 (testX13 120) 104 142 proof13_13item4127)))

theorem low13Level121 : Span9 layer13 121 122 :=
  spanLayer13 121 248 (by decide +kernel)
  (span_join9 (testX13 121) 0 52 248
    (span_checked9 (testX13 121) 0 52 proof13_13item4128)
    (span_join9 (testX13 121) 52 89 248
    (span_checked9 (testX13 121) 52 37 proof13_13item4129)
    (span_checked9 (testX13 121) 89 159 proof13_13item4130)))

theorem low13Level122 : Span9 layer13 122 123 :=
  spanLayer13 122 250 (by decide +kernel)
  (span_join9 (testX13 122) 0 85 250
    (span_join9 (testX13 122) 0 52 85
    (span_checked9 (testX13 122) 0 52 proof13_13item4131)
    (span_checked9 (testX13 122) 52 33 proof13_13item4132))
    (span_join9 (testX13 122) 85 203 250
    (span_checked9 (testX13 122) 85 118 proof13_13item4133)
    (span_checked9 (testX13 122) 203 47 proof13_13item4134)))

theorem low13Level123 : Span9 layer13 123 124 :=
  spanLayer13 123 253 (by decide +kernel)
  (span_join9 (testX13 123) 0 77 253
    (span_join9 (testX13 123) 0 50 77
    (span_checked9 (testX13 123) 0 50 proof13_13item4135)
    (span_checked9 (testX13 123) 50 27 proof13_13item4136))
    (span_join9 (testX13 123) 77 154 253
    (span_checked9 (testX13 123) 77 77 proof13_13item4137)
    (span_checked9 (testX13 123) 154 99 proof13_13item4138)))

theorem low13Level124 : Span9 layer13 124 125 :=
  spanLayer13 124 255 (by decide +kernel)
  (span_join9 (testX13 124) 0 74 255
    (span_join9 (testX13 124) 0 49 74
    (span_checked9 (testX13 124) 0 49 proof13_13item4139)
    (span_checked9 (testX13 124) 49 25 proof13_13item4140))
    (span_join9 (testX13 124) 74 139 255
    (span_checked9 (testX13 124) 74 65 proof13_13item4141)
    (span_checked9 (testX13 124) 139 116 proof13_13item4142)))

theorem low13Level125 : Span9 layer13 125 126 :=
  spanLayer13 125 257 (by decide +kernel)
  (span_join9 (testX13 125) 0 47 257
    (span_checked9 (testX13 125) 0 47 proof13_13item4143)
    (span_join9 (testX13 125) 47 77 257
    (span_checked9 (testX13 125) 47 30 proof13_13item4144)
    (span_checked9 (testX13 125) 77 180 proof13_13item4145)))

theorem low13Level126 : Span9 layer13 126 127 :=
  spanLayer13 126 259 (by decide +kernel)
  (span_join9 (testX13 126) 0 55 259
    (span_join9 (testX13 126) 0 47 55
    (span_checked9 (testX13 126) 0 47 proof13_13item4146)
    (span_checked9 (testX13 126) 47 8 proof13_13item4147))
    (span_join9 (testX13 126) 55 95 259
    (span_checked9 (testX13 126) 55 40 proof13_13item4148)
    (span_checked9 (testX13 126) 95 164 proof13_13item4149)))

theorem low13Level127 : Span9 layer13 127 128 :=
  spanLayer13 127 261 (by decide +kernel)
  (span_join9 (testX13 127) 0 55 261
    (span_join9 (testX13 127) 0 43 55
    (span_checked9 (testX13 127) 0 43 proof13_13item4150)
    (span_join9 (testX13 127) 43 44 55
    (spanXofY13 127 43 89 1394 6968 (by decide +kernel)
  (span_join9 (testY13 127 89) 1394 6628 8362
    (span_checked9 (testY13 127 89) 1394 5234 proof13_13item4151)
    (span_checked9 (testY13 127 89) 6628 1734 proof13_13item4152)))
    (span_checked9 (testX13 127) 44 11 proof13_13item4153)))
    (span_join9 (testX13 127) 55 94 261
    (span_checked9 (testX13 127) 55 39 proof13_13item4154)
    (span_join9 (testX13 127) 94 219 261
    (span_checked9 (testX13 127) 94 125 proof13_13item4155)
    (span_checked9 (testX13 127) 219 42 proof13_13item4156))))

theorem low13Level128 : Span9 layer13 128 129 :=
  spanLayer13 128 263 (by decide +kernel)
  (span_join9 (testX13 128) 0 44 263
    (span_join9 (testX13 128) 0 43 44
    (span_checked9 (testX13 128) 0 43 proof13_13item4157)
    (spanXofY13 128 43 89 2098 10492 (by decide +kernel)
  (span_join9 (testY13 128 89) 2098 7332 12590
    (span_checked9 (testY13 128 89) 2098 5234 proof13_13item4158)
    (span_checked9 (testY13 128 89) 7332 5258 proof13_13item4159))))
    (span_join9 (testX13 128) 44 64 263
    (span_checked9 (testX13 128) 44 20 proof13_13item4160)
    (span_join9 (testX13 128) 64 124 263
    (span_checked9 (testX13 128) 64 60 proof13_13item4161)
    (span_checked9 (testX13 128) 124 139 proof13_13item4162))))

theorem low13Level129 : Span9 layer13 129 130 :=
  spanLayer13 129 265 (by decide +kernel)
  (span_join9 (testX13 129) 0 53 265
    (span_join9 (testX13 129) 0 43 53
    (span_checked9 (testX13 129) 0 43 proof13_13item4163)
    (span_join9 (testX13 129) 43 44 53
    (spanXofY13 129 43 89 4179 20891 (by decide +kernel)
  (span_join9 (testY13 129 89) 4179 14857 25070
    (span_join9 (testY13 129 89) 4179 9357 14857
    (span_checked9 (testY13 129 89) 4179 5178 proof13_13item4164)
    (span_checked9 (testY13 129 89) 9357 5500 proof13_13item4165))
    (span_join9 (testY13 129 89) 14857 20357 25070
    (span_checked9 (testY13 129 89) 14857 5500 proof13_13item4166)
    (span_checked9 (testY13 129 89) 20357 4713 proof13_13item4167))))
    (span_checked9 (testX13 129) 44 9 proof13_13item4168)))
    (span_join9 (testX13 129) 53 85 265
    (span_checked9 (testX13 129) 53 32 proof13_13item4169)
    (span_join9 (testX13 129) 85 164 265
    (span_checked9 (testX13 129) 85 79 proof13_13item4170)
    (span_checked9 (testX13 129) 164 101 proof13_13item4171))))

theorem low13Level131 : Span9 layer13 131 132 :=
  spanLayer13 131 269 (by decide +kernel)
  (span_join9 (testX13 131) 0 77 269
    (span_join9 (testX13 131) 0 52 77
    (span_checked9 (testX13 131) 0 52 proof13_13item4172)
    (span_checked9 (testX13 131) 52 25 proof13_13item4173))
    (span_join9 (testX13 131) 77 172 269
    (span_checked9 (testX13 131) 77 95 proof13_13item4174)
    (span_checked9 (testX13 131) 172 97 proof13_13item4175)))

theorem low13Level132 : Span9 layer13 132 133 :=
  spanLayer13 132 271 (by decide +kernel)
  (span_join9 (testX13 132) 0 74 271
    (span_join9 (testX13 132) 0 52 74
    (span_checked9 (testX13 132) 0 52 proof13_13item4176)
    (span_checked9 (testX13 132) 52 22 proof13_13item4177))
    (span_join9 (testX13 132) 74 130 271
    (span_checked9 (testX13 132) 74 56 proof13_13item4178)
    (span_checked9 (testX13 132) 130 141 proof13_13item4179)))

theorem low13Level133 : Span9 layer13 133 134 :=
  spanLayer13 133 273 (by decide +kernel)
  (span_join9 (testX13 133) 0 64 273
    (span_join9 (testX13 133) 0 50 64
    (span_checked9 (testX13 133) 0 50 proof13_13item4180)
    (span_checked9 (testX13 133) 50 14 proof13_13item4181))
    (span_join9 (testX13 133) 64 98 273
    (span_checked9 (testX13 133) 64 34 proof13_13item4182)
    (span_checked9 (testX13 133) 98 175 proof13_13item4183)))

theorem low13Level134 : Span9 layer13 134 135 :=
  spanLayer13 134 275 (by decide +kernel)
  (span_join9 (testX13 134) 0 77 275
    (span_join9 (testX13 134) 0 50 77
    (span_checked9 (testX13 134) 0 50 proof13_13item4184)
    (span_checked9 (testX13 134) 50 27 proof13_13item4185))
    (span_join9 (testX13 134) 77 140 275
    (span_checked9 (testX13 134) 77 63 proof13_13item4186)
    (span_checked9 (testX13 134) 140 135 proof13_13item4187)))

theorem low13Level135 : Span9 layer13 135 136 :=
  spanLayer13 135 277 (by decide +kernel)
  (span_join9 (testX13 135) 0 68 277
    (span_join9 (testX13 135) 0 52 68
    (span_checked9 (testX13 135) 0 52 proof13_13item4188)
    (span_checked9 (testX13 135) 52 16 proof13_13item4189))
    (span_join9 (testX13 135) 68 118 277
    (span_checked9 (testX13 135) 68 50 proof13_13item4190)
    (span_checked9 (testX13 135) 118 159 proof13_13item4191)))

theorem low13Level136 : Span9 layer13 136 137 :=
  spanLayer13 136 279 (by decide +kernel)
  (span_join9 (testX13 136) 0 53 279
    (span_join9 (testX13 136) 0 49 53
    (span_checked9 (testX13 136) 0 49 proof13_13item4192)
    (span_checked9 (testX13 136) 49 4 proof13_13item4193))
    (span_join9 (testX13 136) 53 77 279
    (span_checked9 (testX13 136) 53 24 proof13_13item4194)
    (span_join9 (testX13 136) 77 127 279
    (span_checked9 (testX13 136) 77 50 proof13_13item4195)
    (span_checked9 (testX13 136) 127 152 proof13_13item4196))))

theorem low13Level137 : Span9 layer13 137 138 :=
  spanLayer13 137 281 (by decide +kernel)
  (span_join9 (testX13 137) 0 67 281
    (span_join9 (testX13 137) 0 49 67
    (span_checked9 (testX13 137) 0 49 proof13_13item4197)
    (span_join9 (testX13 137) 49 52 67
    (span_checked9 (testX13 137) 49 3 proof13_13item4198)
    (span_checked9 (testX13 137) 52 15 proof13_13item4199)))
    (span_join9 (testX13 137) 67 98 281
    (span_checked9 (testX13 137) 67 31 proof13_13item4200)
    (span_join9 (testX13 137) 98 197 281
    (span_checked9 (testX13 137) 98 99 proof13_13item4201)
    (span_checked9 (testX13 137) 197 84 proof13_13item4202))))

theorem low13Level138 : Span9 layer13 138 139 :=
  spanLayer13 138 283 (by decide +kernel)
  (span_join9 (testX13 138) 0 52 283
    (span_join9 (testX13 138) 0 47 52
    (span_checked9 (testX13 138) 0 47 proof13_13item4203)
    (span_join9 (testX13 138) 47 48 52
    (spanXofY13 138 47 97 1353 6766 (by decide +kernel)
  (span_join9 (testY13 138 97) 1353 6853 8119
    (span_checked9 (testY13 138 97) 1353 5500 proof13_13item4204)
    (span_checked9 (testY13 138 97) 6853 1266 proof13_13item4205)))
    (span_checked9 (testX13 138) 48 4 proof13_13item4206)))
    (span_join9 (testX13 138) 52 98 283
    (span_join9 (testX13 138) 52 67 98
    (span_checked9 (testX13 138) 52 15 proof13_13item4207)
    (span_checked9 (testX13 138) 67 31 proof13_13item4208))
    (span_join9 (testX13 138) 98 190 283
    (span_checked9 (testX13 138) 98 92 proof13_13item4209)
    (span_checked9 (testX13 138) 190 93 proof13_13item4210))))

theorem low13Level139 : Span9 layer13 139 140 :=
  spanLayer13 139 285 (by decide +kernel)
  (span_join9 (testX13 139) 0 52 285
    (span_join9 (testX13 139) 0 47 52
    (span_checked9 (testX13 139) 0 47 proof13_13item4211)
    (span_join9 (testX13 139) 47 48 52
    (spanXofY13 139 47 97 1869 9347 (by decide +kernel)
  (span_join9 (testY13 139 97) 1869 7369 11216
    (span_checked9 (testY13 139 97) 1869 5500 proof13_13item4212)
    (span_checked9 (testY13 139 97) 7369 3847 proof13_13item4213)))
    (span_checked9 (testX13 139) 48 4 proof13_13item4214)))
    (span_join9 (testX13 139) 52 94 285
    (span_join9 (testX13 139) 52 64 94
    (span_checked9 (testX13 139) 52 12 proof13_13item4215)
    (span_checked9 (testX13 139) 64 30 proof13_13item4216))
    (span_join9 (testX13 139) 94 164 285
    (span_checked9 (testX13 139) 94 70 proof13_13item4217)
    (span_checked9 (testX13 139) 164 121 proof13_13item4218))))

theorem low13Level140 : Span9 layer13 140 141 :=
  spanLayer13 140 288 (by decide +kernel)
  (span_join9 (testX13 140) 0 50 288
    (span_join9 (testX13 140) 0 47 50
    (span_checked9 (testX13 140) 0 47 proof13_13item4219)
    (span_join9 (testX13 140) 47 48 50
    (spanXofY13 140 47 97 2996 14981 (by decide +kernel)
  (span_join9 (testY13 140 97) 2996 8496 17977
    (span_checked9 (testY13 140 97) 2996 5500 proof13_13item4220)
    (span_join9 (testY13 140 97) 8496 13996 17977
    (span_checked9 (testY13 140 97) 8496 5500 proof13_13item4221)
    (span_checked9 (testY13 140 97) 13996 3981 proof13_13item4222))))
    (span_checked9 (testX13 140) 48 2 proof13_13item4223)))
    (span_join9 (testX13 140) 50 104 288
    (span_join9 (testX13 140) 50 64 104
    (span_checked9 (testX13 140) 50 14 proof13_13item4224)
    (span_checked9 (testX13 140) 64 40 proof13_13item4225))
    (span_join9 (testX13 140) 104 209 288
    (span_checked9 (testX13 140) 104 105 proof13_13item4226)
    (span_checked9 (testX13 140) 209 79 proof13_13item4227))))

theorem low13Level141 : Span9 layer13 141 142 :=
  spanLayer13 141 290 (by decide +kernel)
  (span_join9 (testX13 141) 0 50 290
    (span_join9 (testX13 141) 0 47 50
    (span_checked9 (testX13 141) 0 47 proof13_13item4228)
    (span_join9 (testX13 141) 47 48 50
    (spanXofY13 141 47 97 7385 36920 (by decide +kernel)
  (span_join9 (testY13 141 97) 7385 23835 44305
    (span_join9 (testY13 141 97) 7385 12835 23835
    (span_checked9 (testY13 141 97) 7385 5450 proof13_13item4229)
    (span_join9 (testY13 141 97) 12835 18335 23835
    (span_checked9 (testY13 141 97) 12835 5500 proof13_13item4230)
    (span_checked9 (testY13 141 97) 18335 5500 proof13_13item4231)))
    (span_join9 (testY13 141 97) 23835 34835 44305
    (span_join9 (testY13 141 97) 23835 29335 34835
    (span_checked9 (testY13 141 97) 23835 5500 proof13_13item4232)
    (span_checked9 (testY13 141 97) 29335 5500 proof13_13item4233))
    (span_join9 (testY13 141 97) 34835 40335 44305
    (span_checked9 (testY13 141 97) 34835 5500 proof13_13item4234)
    (span_checked9 (testY13 141 97) 40335 3970 proof13_13item4235)))))
    (span_checked9 (testX13 141) 48 2 proof13_13item4236)))
    (span_join9 (testX13 141) 50 74 290
    (span_join9 (testX13 141) 50 53 74
    (span_checked9 (testX13 141) 50 3 proof13_13item4237)
    (span_checked9 (testX13 141) 53 21 proof13_13item4238))
    (span_join9 (testX13 141) 74 118 290
    (span_checked9 (testX13 141) 74 44 proof13_13item4239)
    (span_checked9 (testX13 141) 118 172 proof13_13item4240))))

theorem low13Level142 : Span9 layer13 142 143 :=
  spanLayer13 142 292 (by decide +kernel)
  (span_join9 (testX13 142) 0 68 292
    (span_join9 (testX13 142) 0 50 68
    (span_checked9 (testX13 142) 0 50 proof13_13item4241)
    (span_join9 (testX13 142) 50 53 68
    (span_checked9 (testX13 142) 50 3 proof13_13item4242)
    (span_checked9 (testX13 142) 53 15 proof13_13item4243)))
    (span_join9 (testX13 142) 68 98 292
    (span_checked9 (testX13 142) 68 30 proof13_13item4244)
    (span_join9 (testX13 142) 98 178 292
    (span_checked9 (testX13 142) 98 80 proof13_13item4245)
    (span_checked9 (testX13 142) 178 114 proof13_13item4246))))

theorem low13Level143 : Span9 layer13 143 144 :=
  spanLayer13 143 294 (by decide +kernel)
  (span_join9 (testX13 143) 0 52 294
    (span_join9 (testX13 143) 0 49 52
    (span_checked9 (testX13 143) 0 49 proof13_13item4247)
    (span_join9 (testX13 143) 49 50 52
    (spanXofY13 143 49 101 1191 5957 (by decide +kernel)
  (span_join9 (testY13 143 101) 1191 6691 7148
    (span_checked9 (testY13 143 101) 1191 5500 proof13_13item4248)
    (span_checked9 (testY13 143 101) 6691 457 proof13_13item4249)))
    (span_checked9 (testX13 143) 50 2 proof13_13item4250)))
    (span_join9 (testX13 143) 52 85 294
    (span_join9 (testX13 143) 52 62 85
    (span_checked9 (testX13 143) 52 10 proof13_13item4251)
    (span_checked9 (testX13 143) 62 23 proof13_13item4252))
    (span_join9 (testX13 143) 85 139 294
    (span_checked9 (testX13 143) 85 54 proof13_13item4253)
    (span_checked9 (testX13 143) 139 155 proof13_13item4254))))

theorem low13Level144 : Span9 layer13 144 145 :=
  spanLayer13 144 296 (by decide +kernel)
  (span_join9 (testX13 144) 0 80 296
    (span_join9 (testX13 144) 0 55 80
    (span_checked9 (testX13 144) 0 55 proof13_13item4255)
    (span_checked9 (testX13 144) 55 25 proof13_13item4256))
    (span_join9 (testX13 144) 80 133 296
    (span_checked9 (testX13 144) 80 53 proof13_13item4257)
    (span_checked9 (testX13 144) 133 163 proof13_13item4258)))

theorem low13Level145 : Span9 layer13 145 146 :=
  spanLayer13 145 298 (by decide +kernel)
  (span_join9 (testX13 145) 0 55 298
    (span_join9 (testX13 145) 0 50 55
    (span_join9 (testX13 145) 0 49 50
    (span_checked9 (testX13 145) 0 49 proof13_13item4259)
    (spanXofY13 145 49 101 2165 10825 (by decide +kernel)
  (span_join9 (testY13 145 101) 2165 7665 12990
    (span_checked9 (testY13 145 101) 2165 5500 proof13_13item4260)
    (span_checked9 (testY13 145 101) 7665 5325 proof13_13item4261))))
    (span_join9 (testX13 145) 50 52 55
    (span_checked9 (testX13 145) 50 2 proof13_13item4262)
    (span_checked9 (testX13 145) 52 3 proof13_13item4263)))
    (span_join9 (testX13 145) 55 112 298
    (span_join9 (testX13 145) 55 74 112
    (span_checked9 (testX13 145) 55 19 proof13_13item4264)
    (span_checked9 (testX13 145) 74 38 proof13_13item4265))
    (span_join9 (testX13 145) 112 203 298
    (span_checked9 (testX13 145) 112 91 proof13_13item4266)
    (span_checked9 (testX13 145) 203 95 proof13_13item4267))))

theorem low13Level146 : Span9 layer13 146 147 :=
  spanLayer13 146 300 (by decide +kernel)
  (span_join9 (testX13 146) 0 51 300
    (span_join9 (testX13 146) 0 49 51
    (span_checked9 (testX13 146) 0 49 proof13_13item4268)
    (span_join9 (testX13 146) 49 50 51
    (spanXofY13 146 49 101 3610 18051 (by decide +kernel)
  (span_join9 (testY13 146 101) 3610 14610 21661
    (span_join9 (testY13 146 101) 3610 9110 14610
    (span_checked9 (testY13 146 101) 3610 5500 proof13_13item4269)
    (span_checked9 (testY13 146 101) 9110 5500 proof13_13item4270))
    (span_join9 (testY13 146 101) 14610 20110 21661
    (span_checked9 (testY13 146 101) 14610 5500 proof13_13item4271)
    (span_checked9 (testY13 146 101) 20110 1551 proof13_13item4272))))
    (spanXofY13 146 50 103 1264 6319 (by decide +kernel)
  (span_join9 (testY13 146 103) 1264 6764 7583
    (span_checked9 (testY13 146 103) 1264 5500 proof13_13item4273)
    (span_checked9 (testY13 146 103) 6764 819 proof13_13item4274)))))
    (span_join9 (testX13 146) 51 89 300
    (span_checked9 (testX13 146) 51 38 proof13_13item4275)
    (span_join9 (testX13 146) 89 175 300
    (span_checked9 (testX13 146) 89 86 proof13_13item4276)
    (span_checked9 (testX13 146) 175 125 proof13_13item4277))))

theorem low13Level147 : Span9 layer13 147 148 :=
  spanLayer13 147 302 (by decide +kernel)
  (span_join9 (testX13 147) 0 53 302
    (span_join9 (testX13 147) 0 50 53
    (span_join9 (testX13 147) 0 49 50
    (span_checked9 (testX13 147) 0 49 proof13_13item4278)
    (spanXofY13 147 49 101 10570 52841 (by decide +kernel)
  (span_join9 (testY13 147 101) 10570 37661 63411
    (span_join9 (testY13 147 101) 10570 21161 37661
    (span_join9 (testY13 147 101) 10570 15661 21161
    (span_checked9 (testY13 147 101) 10570 5091 proof13_13item4279)
    (span_checked9 (testY13 147 101) 15661 5500 proof13_13item4280))
    (span_join9 (testY13 147 101) 21161 26661 37661
    (span_checked9 (testY13 147 101) 21161 5500 proof13_13item4281)
    (span_join9 (testY13 147 101) 26661 32161 37661
    (span_checked9 (testY13 147 101) 26661 5500 proof13_13item4282)
    (span_checked9 (testY13 147 101) 32161 5500 proof13_13item4283))))
    (span_join9 (testY13 147 101) 37661 48661 63411
    (span_join9 (testY13 147 101) 37661 43161 48661
    (span_checked9 (testY13 147 101) 37661 5500 proof13_13item4284)
    (span_checked9 (testY13 147 101) 43161 5500 proof13_13item4285))
    (span_join9 (testY13 147 101) 48661 54161 63411
    (span_checked9 (testY13 147 101) 48661 5500 proof13_13item4286)
    (span_join9 (testY13 147 101) 54161 59661 63411
    (span_checked9 (testY13 147 101) 54161 5500 proof13_13item4287)
    (span_checked9 (testY13 147 101) 59661 3750 proof13_13item4288)))))))
    (span_join9 (testX13 147) 50 51 53
    (spanXofY13 147 50 103 1642 8212 (by decide +kernel)
  (span_join9 (testY13 147 103) 1642 7142 9854
    (span_checked9 (testY13 147 103) 1642 5500 proof13_13item4289)
    (span_checked9 (testY13 147 103) 7142 2712 proof13_13item4290)))
    (span_checked9 (testX13 147) 51 2 proof13_13item4291)))
    (span_join9 (testX13 147) 53 88 302
    (span_join9 (testX13 147) 53 64 88
    (span_checked9 (testX13 147) 53 11 proof13_13item4292)
    (span_checked9 (testX13 147) 64 24 proof13_13item4293))
    (span_join9 (testX13 147) 88 134 302
    (span_checked9 (testX13 147) 88 46 proof13_13item4294)
    (span_checked9 (testX13 147) 134 168 proof13_13item4295))))

theorem low13Level148 : Span9 layer13 148 149 :=
  spanLayer13 148 304 (by decide +kernel)
  (span_join9 (testX13 148) 0 73 304
    (span_join9 (testX13 148) 0 50 73
    (span_checked9 (testX13 148) 0 50 proof13_13item4296)
    (span_join9 (testX13 148) 50 51 73
    (spanXofY13 148 50 103 2331 11654 (by decide +kernel)
  (span_join9 (testY13 148 103) 2331 7831 13985
    (span_checked9 (testY13 148 103) 2331 5500 proof13_13item4297)
    (span_join9 (testY13 148 103) 7831 13331 13985
    (span_checked9 (testY13 148 103) 7831 5500 proof13_13item4298)
    (span_checked9 (testY13 148 103) 13331 654 proof13_13item4299))))
    (span_checked9 (testX13 148) 51 22 proof13_13item4300)))
    (span_join9 (testX13 148) 73 112 304
    (span_checked9 (testX13 148) 73 39 proof13_13item4301)
    (span_join9 (testX13 148) 112 209 304
    (span_checked9 (testX13 148) 112 97 proof13_13item4302)
    (span_checked9 (testX13 148) 209 95 proof13_13item4303))))

theorem low13Level149 : Span9 layer13 149 150 :=
  spanLayer13 149 306 (by decide +kernel)
  (span_join9 (testX13 149) 0 62 306
    (span_join9 (testX13 149) 0 51 62
    (span_join9 (testX13 149) 0 50 51
    (span_checked9 (testX13 149) 0 50 proof13_13item4304)
    (spanXofY13 149 50 103 3976 19875 (by decide +kernel)
  (span_join9 (testY13 149 103) 3976 14976 23851
    (span_join9 (testY13 149 103) 3976 9476 14976
    (span_checked9 (testY13 149 103) 3976 5500 proof13_13item4305)
    (span_checked9 (testY13 149 103) 9476 5500 proof13_13item4306))
    (span_join9 (testY13 149 103) 14976 20476 23851
    (span_checked9 (testY13 149 103) 14976 5500 proof13_13item4307)
    (span_checked9 (testY13 149 103) 20476 3375 proof13_13item4308)))))
    (span_join9 (testX13 149) 51 53 62
    (span_checked9 (testX13 149) 51 2 proof13_13item4309)
    (span_checked9 (testX13 149) 53 9 proof13_13item4310)))
    (span_join9 (testX13 149) 62 118 306
    (span_join9 (testX13 149) 62 80 118
    (span_checked9 (testX13 149) 62 18 proof13_13item4311)
    (span_checked9 (testX13 149) 80 38 proof13_13item4312))
    (span_join9 (testX13 149) 118 212 306
    (span_checked9 (testX13 149) 118 94 proof13_13item4313)
    (span_checked9 (testX13 149) 212 94 proof13_13item4314))))

theorem low13Level150 : Span9 layer13 150 151 :=
  spanLayer13 150 308 (by decide +kernel)
  (span_join9 (testX13 150) 0 64 308
    (span_join9 (testX13 150) 0 50 64
    (span_checked9 (testX13 150) 0 50 proof13_13item4315)
    (span_join9 (testX13 150) 50 51 64
    (spanXofY13 150 50 103 13082 65396 (by decide +kernel)
  (span_join9 (testY13 150 103) 13082 45724 78478
    (span_join9 (testY13 150 103) 13082 29224 45724
    (span_join9 (testY13 150 103) 13082 18224 29224
    (span_checked9 (testY13 150 103) 13082 5142 proof13_13item4316)
    (span_join9 (testY13 150 103) 18224 23724 29224
    (span_checked9 (testY13 150 103) 18224 5500 proof13_13item4317)
    (span_checked9 (testY13 150 103) 23724 5500 proof13_13item4318)))
    (span_join9 (testY13 150 103) 29224 34724 45724
    (span_checked9 (testY13 150 103) 29224 5500 proof13_13item4319)
    (span_join9 (testY13 150 103) 34724 40224 45724
    (span_checked9 (testY13 150 103) 34724 5500 proof13_13item4320)
    (span_checked9 (testY13 150 103) 40224 5500 proof13_13item4321))))
    (span_join9 (testY13 150 103) 45724 62224 78478
    (span_join9 (testY13 150 103) 45724 51224 62224
    (span_checked9 (testY13 150 103) 45724 5500 proof13_13item4322)
    (span_join9 (testY13 150 103) 51224 56724 62224
    (span_checked9 (testY13 150 103) 51224 5500 proof13_13item4323)
    (span_checked9 (testY13 150 103) 56724 5500 proof13_13item4324)))
    (span_join9 (testY13 150 103) 62224 67724 78478
    (span_checked9 (testY13 150 103) 62224 5500 proof13_13item4325)
    (span_join9 (testY13 150 103) 67724 73224 78478
    (span_checked9 (testY13 150 103) 67724 5500 proof13_13item4326)
    (span_checked9 (testY13 150 103) 73224 5254 proof13_13item4327))))))
    (span_checked9 (testX13 150) 51 13 proof13_13item4328)))
    (span_join9 (testX13 150) 64 94 308
    (span_checked9 (testX13 150) 64 30 proof13_13item4329)
    (span_join9 (testX13 150) 94 155 308
    (span_checked9 (testX13 150) 94 61 proof13_13item4330)
    (span_checked9 (testX13 150) 155 153 proof13_13item4331))))

theorem low13Level151 : Span9 layer13 151 152 :=
  spanLayer13 151 310 (by decide +kernel)
  (span_join9 (testX13 151) 0 113 310
    (span_checked9 (testX13 151) 0 113 proof13_13item4332)
    (span_checked9 (testX13 151) 113 197 proof13_13item4333))

theorem low13Level152 : Span9 layer13 152 153 :=
  spanLayer13 152 312 (by decide +kernel)
  (span_join9 (testX13 152) 0 55 312
    (span_join9 (testX13 152) 0 52 55
    (span_checked9 (testX13 152) 0 52 proof13_13item4334)
    (span_join9 (testX13 152) 52 53 55
    (spanXofY13 152 52 107 1420 7103 (by decide +kernel)
  (span_join9 (testY13 152 107) 1420 6920 8523
    (span_checked9 (testY13 152 107) 1420 5500 proof13_13item4335)
    (span_checked9 (testY13 152 107) 6920 1603 proof13_13item4336)))
    (span_checked9 (testX13 152) 53 2 proof13_13item4337)))
    (span_join9 (testX13 152) 55 104 312
    (span_join9 (testX13 152) 55 73 104
    (span_checked9 (testX13 152) 55 18 proof13_13item4338)
    (span_checked9 (testX13 152) 73 31 proof13_13item4339))
    (span_join9 (testX13 152) 104 188 312
    (span_checked9 (testX13 152) 104 84 proof13_13item4340)
    (span_checked9 (testX13 152) 188 124 proof13_13item4341))))

theorem low13Level153 : Span9 layer13 153 154 :=
  spanLayer13 153 314 (by decide +kernel)
  (span_join9 (testX13 153) 0 67 314
    (span_join9 (testX13 153) 0 53 67
    (span_join9 (testX13 153) 0 52 53
    (span_checked9 (testX13 153) 0 52 proof13_13item4342)
    (spanXofY13 153 52 107 1866 9333 (by decide +kernel)
  (span_join9 (testY13 153 107) 1866 7033 11199
    (span_checked9 (testY13 153 107) 1866 5167 proof13_13item4343)
    (span_checked9 (testY13 153 107) 7033 4166 proof13_13item4344))))
    (span_join9 (testX13 153) 53 55 67
    (span_checked9 (testX13 153) 53 2 proof13_13item4345)
    (span_checked9 (testX13 153) 55 12 proof13_13item4346)))
    (span_join9 (testX13 153) 67 133 314
    (span_join9 (testX13 153) 67 88 133
    (span_checked9 (testX13 153) 67 21 proof13_13item4347)
    (span_checked9 (testX13 153) 88 45 proof13_13item4348))
    (span_join9 (testX13 153) 133 248 314
    (span_checked9 (testX13 153) 133 115 proof13_13item4349)
    (span_checked9 (testX13 153) 248 66 proof13_13item4350))))

theorem low13Level154 : Span9 layer13 154 155 :=
  spanLayer13 154 316 (by decide +kernel)
  (span_join9 (testX13 154) 0 67 316
    (span_join9 (testX13 154) 0 52 67
    (span_checked9 (testX13 154) 0 52 proof13_13item4351)
    (span_join9 (testX13 154) 52 53 67
    (spanXofY13 154 52 107 2705 13524 (by decide +kernel)
  (span_join9 (testY13 154 107) 2705 8205 16229
    (span_checked9 (testY13 154 107) 2705 5500 proof13_13item4352)
    (span_join9 (testY13 154 107) 8205 13705 16229
    (span_checked9 (testY13 154 107) 8205 5500 proof13_13item4353)
    (span_checked9 (testY13 154 107) 13705 2524 proof13_13item4354))))
    (span_checked9 (testX13 154) 53 14 proof13_13item4355)))
    (span_join9 (testX13 154) 67 89 316
    (span_checked9 (testX13 154) 67 22 proof13_13item4356)
    (span_join9 (testX13 154) 89 145 316
    (span_checked9 (testX13 154) 89 56 proof13_13item4357)
    (span_checked9 (testX13 154) 145 171 proof13_13item4358))))

theorem low13Level155 : Span9 layer13 155 156 :=
  spanLayer13 155 318 (by decide +kernel)
  (span_join9 (testX13 155) 0 77 318
    (span_join9 (testX13 155) 0 53 77
    (span_checked9 (testX13 155) 0 53 proof13_13item4359)
    (span_join9 (testX13 155) 53 54 77
    (spanXofY13 155 53 109 1505 7525 (by decide +kernel)
  (span_join9 (testY13 155 109) 1505 7005 9030
    (span_checked9 (testY13 155 109) 1505 5500 proof13_13item4360)
    (span_checked9 (testY13 155 109) 7005 2025 proof13_13item4361)))
    (span_checked9 (testX13 155) 54 23 proof13_13item4362)))
    (span_join9 (testX13 155) 77 110 318
    (span_checked9 (testX13 155) 77 33 proof13_13item4363)
    (span_join9 (testX13 155) 110 172 318
    (span_checked9 (testX13 155) 110 62 proof13_13item4364)
    (span_checked9 (testX13 155) 172 146 proof13_13item4365))))

theorem low13Level156 : Span9 layer13 156 157 :=
  spanLayer13 156 320 (by decide +kernel)
  (span_join9 (testX13 156) 0 64 320
    (span_join9 (testX13 156) 0 53 64
    (span_join9 (testX13 156) 0 52 53
    (span_checked9 (testX13 156) 0 52 proof13_13item4366)
    (spanXofY13 156 52 107 22740 113677 (by decide +kernel)
  (span_join9 (testY13 156 107) 22740 81250 136417
    (span_join9 (testY13 156 107) 22740 48250 81250
    (span_join9 (testY13 156 107) 22740 31750 48250
    (span_join9 (testY13 156 107) 22740 26250 31750
    (span_checked9 (testY13 156 107) 22740 3510 proof13_13item4367)
    (span_checked9 (testY13 156 107) 26250 5500 proof13_13item4368))
    (span_join9 (testY13 156 107) 31750 37250 48250
    (span_checked9 (testY13 156 107) 31750 5500 proof13_13item4369)
    (span_join9 (testY13 156 107) 37250 42750 48250
    (span_checked9 (testY13 156 107) 37250 5500 proof13_13item4370)
    (span_checked9 (testY13 156 107) 42750 5500 proof13_13item4371))))
    (span_join9 (testY13 156 107) 48250 64750 81250
    (span_join9 (testY13 156 107) 48250 53750 64750
    (span_checked9 (testY13 156 107) 48250 5500 proof13_13item4372)
    (span_join9 (testY13 156 107) 53750 59250 64750
    (span_checked9 (testY13 156 107) 53750 5500 proof13_13item4373)
    (span_checked9 (testY13 156 107) 59250 5500 proof13_13item4374)))
    (span_join9 (testY13 156 107) 64750 70250 81250
    (span_checked9 (testY13 156 107) 64750 5500 proof13_13item4375)
    (span_join9 (testY13 156 107) 70250 75750 81250
    (span_checked9 (testY13 156 107) 70250 5500 proof13_13item4376)
    (span_checked9 (testY13 156 107) 75750 5500 proof13_13item4377)))))
    (span_join9 (testY13 156 107) 81250 108750 136417
    (span_join9 (testY13 156 107) 81250 92250 108750
    (span_join9 (testY13 156 107) 81250 86750 92250
    (span_checked9 (testY13 156 107) 81250 5500 proof13_13item4378)
    (span_checked9 (testY13 156 107) 86750 5500 proof13_13item4379))
    (span_join9 (testY13 156 107) 92250 97750 108750
    (span_checked9 (testY13 156 107) 92250 5500 proof13_13item4380)
    (span_join9 (testY13 156 107) 97750 103250 108750
    (span_checked9 (testY13 156 107) 97750 5500 proof13_13item4381)
    (span_checked9 (testY13 156 107) 103250 5500 proof13_13item4382))))
    (span_join9 (testY13 156 107) 108750 125250 136417
    (span_join9 (testY13 156 107) 108750 114250 125250
    (span_checked9 (testY13 156 107) 108750 5500 proof13_13item4383)
    (span_join9 (testY13 156 107) 114250 119750 125250
    (span_checked9 (testY13 156 107) 114250 5500 proof13_13item4384)
    (span_checked9 (testY13 156 107) 119750 5500 proof13_13item4385)))
    (span_join9 (testY13 156 107) 125250 130750 136417
    (span_checked9 (testY13 156 107) 125250 5500 proof13_13item4386)
    (span_join9 (testY13 156 107) 130750 136250 136417
    (span_checked9 (testY13 156 107) 130750 5500 proof13_13item4387)
    (span_checked9 (testY13 156 107) 136250 167 proof13_13item4388))))))))
    (span_join9 (testX13 156) 53 54 64
    (spanXofY13 156 53 109 1989 9948 (by decide +kernel)
  (span_join9 (testY13 156 109) 1989 7489 11937
    (span_checked9 (testY13 156 109) 1989 5500 proof13_13item4389)
    (span_checked9 (testY13 156 109) 7489 4448 proof13_13item4390)))
    (span_checked9 (testX13 156) 54 10 proof13_13item4391)))
    (span_join9 (testX13 156) 64 115 320
    (span_join9 (testX13 156) 64 82 115
    (span_checked9 (testX13 156) 64 18 proof13_13item4392)
    (span_checked9 (testX13 156) 82 33 proof13_13item4393))
    (span_join9 (testX13 156) 115 185 320
    (span_checked9 (testX13 156) 115 70 proof13_13item4394)
    (span_checked9 (testX13 156) 185 135 proof13_13item4395))))

theorem low13Level157 : Span9 layer13 157 158 :=
  spanLayer13 157 322 (by decide +kernel)
  (span_join9 (testX13 157) 0 64 322
    (span_join9 (testX13 157) 0 53 64
    (span_checked9 (testX13 157) 0 53 proof13_13item4396)
    (span_join9 (testX13 157) 53 54 64
    (spanXofY13 157 53 109 2916 14581 (by decide +kernel)
  (span_join9 (testY13 157 109) 2916 8416 17497
    (span_checked9 (testY13 157 109) 2916 5500 proof13_13item4397)
    (span_join9 (testY13 157 109) 8416 13916 17497
    (span_checked9 (testY13 157 109) 8416 5500 proof13_13item4398)
    (span_checked9 (testY13 157 109) 13916 3581 proof13_13item4399))))
    (span_checked9 (testX13 157) 54 10 proof13_13item4400)))
    (span_join9 (testX13 157) 64 112 322
    (span_join9 (testX13 157) 64 80 112
    (span_checked9 (testX13 157) 64 16 proof13_13item4401)
    (span_checked9 (testX13 157) 80 32 proof13_13item4402))
    (span_join9 (testX13 157) 112 173 322
    (span_checked9 (testX13 157) 112 61 proof13_13item4403)
    (span_checked9 (testX13 157) 173 149 proof13_13item4404))))

theorem low13Level158 : Span9 layer13 158 159 :=
  spanLayer13 158 325 (by decide +kernel)
  (span_join9 (testX13 158) 0 62 325
    (span_join9 (testX13 158) 0 53 62
    (span_checked9 (testX13 158) 0 53 proof13_13item4405)
    (span_join9 (testX13 158) 53 54 62
    (spanXofY13 158 53 109 5400 26997 (by decide +kernel)
  (span_join9 (testY13 158 109) 5400 16400 32397
    (span_join9 (testY13 158 109) 5400 10900 16400
    (span_checked9 (testY13 158 109) 5400 5500 proof13_13item4406)
    (span_checked9 (testY13 158 109) 10900 5500 proof13_13item4407))
    (span_join9 (testY13 158 109) 16400 21900 32397
    (span_checked9 (testY13 158 109) 16400 5500 proof13_13item4408)
    (span_join9 (testY13 158 109) 21900 27400 32397
    (span_checked9 (testY13 158 109) 21900 5500 proof13_13item4409)
    (span_checked9 (testY13 158 109) 27400 4997 proof13_13item4410)))))
    (span_checked9 (testX13 158) 54 8 proof13_13item4411)))
    (span_join9 (testX13 158) 62 98 325
    (span_join9 (testX13 158) 62 74 98
    (span_checked9 (testX13 158) 62 12 proof13_13item4412)
    (span_checked9 (testX13 158) 74 24 proof13_13item4413))
    (span_join9 (testX13 158) 98 152 325
    (span_checked9 (testX13 158) 98 54 proof13_13item4414)
    (span_checked9 (testX13 158) 152 173 proof13_13item4415))))

theorem low13Level159 : Span9 layer13 159 160 :=
  spanLayer13 159 327 (by decide +kernel)
  (span_join9 (testX13 159) 0 56 327
    (span_join9 (testX13 159) 0 54 56
    (span_join9 (testX13 159) 0 53 54
    (span_checked9 (testX13 159) 0 53 proof13_13item4416)
    (spanXofY13 159 53 109 33941 169673 (by decide +kernel)
  (span_join9 (testY13 159 109) 33941 115955 203614
    (span_join9 (testY13 159 109) 33941 71955 115955
    (span_join9 (testY13 159 109) 33941 49955 71955
    (span_join9 (testY13 159 109) 33941 38955 49955
    (span_checked9 (testY13 159 109) 33941 5014 proof13_13item4417)
    (span_join9 (testY13 159 109) 38955 44455 49955
    (span_checked9 (testY13 159 109) 38955 5500 proof13_13item4418)
    (span_checked9 (testY13 159 109) 44455 5500 proof13_13item4419)))
    (span_join9 (testY13 159 109) 49955 60955 71955
    (span_join9 (testY13 159 109) 49955 55455 60955
    (span_checked9 (testY13 159 109) 49955 5500 proof13_13item4420)
    (span_checked9 (testY13 159 109) 55455 5500 proof13_13item4421))
    (span_join9 (testY13 159 109) 60955 66455 71955
    (span_checked9 (testY13 159 109) 60955 5500 proof13_13item4422)
    (span_checked9 (testY13 159 109) 66455 5500 proof13_13item4423))))
    (span_join9 (testY13 159 109) 71955 93955 115955
    (span_join9 (testY13 159 109) 71955 82955 93955
    (span_join9 (testY13 159 109) 71955 77455 82955
    (span_checked9 (testY13 159 109) 71955 5500 proof13_13item4424)
    (span_checked9 (testY13 159 109) 77455 5500 proof13_13item4425))
    (span_join9 (testY13 159 109) 82955 88455 93955
    (span_checked9 (testY13 159 109) 82955 5500 proof13_13item4426)
    (span_checked9 (testY13 159 109) 88455 5500 proof13_13item4427)))
    (span_join9 (testY13 159 109) 93955 104955 115955
    (span_join9 (testY13 159 109) 93955 99455 104955
    (span_checked9 (testY13 159 109) 93955 5500 proof13_13item4428)
    (span_checked9 (testY13 159 109) 99455 5500 proof13_13item4429))
    (span_join9 (testY13 159 109) 104955 110455 115955
    (span_checked9 (testY13 159 109) 104955 5500 proof13_13item4430)
    (span_checked9 (testY13 159 109) 110455 5500 proof13_13item4431)))))
    (span_join9 (testY13 159 109) 115955 159955 203614
    (span_join9 (testY13 159 109) 115955 137955 159955
    (span_join9 (testY13 159 109) 115955 126955 137955
    (span_join9 (testY13 159 109) 115955 121455 126955
    (span_checked9 (testY13 159 109) 115955 5500 proof13_13item4432)
    (span_checked9 (testY13 159 109) 121455 5500 proof13_13item4433))
    (span_join9 (testY13 159 109) 126955 132455 137955
    (span_checked9 (testY13 159 109) 126955 5500 proof13_13item4434)
    (span_checked9 (testY13 159 109) 132455 5500 proof13_13item4435)))
    (span_join9 (testY13 159 109) 137955 148955 159955
    (span_join9 (testY13 159 109) 137955 143455 148955
    (span_checked9 (testY13 159 109) 137955 5500 proof13_13item4436)
    (span_checked9 (testY13 159 109) 143455 5500 proof13_13item4437))
    (span_join9 (testY13 159 109) 148955 154455 159955
    (span_checked9 (testY13 159 109) 148955 5500 proof13_13item4438)
    (span_checked9 (testY13 159 109) 154455 5500 proof13_13item4439))))
    (span_join9 (testY13 159 109) 159955 181955 203614
    (span_join9 (testY13 159 109) 159955 170955 181955
    (span_join9 (testY13 159 109) 159955 165455 170955
    (span_checked9 (testY13 159 109) 159955 5500 proof13_13item4440)
    (span_checked9 (testY13 159 109) 165455 5500 proof13_13item4441))
    (span_join9 (testY13 159 109) 170955 176455 181955
    (span_checked9 (testY13 159 109) 170955 5500 proof13_13item4442)
    (span_checked9 (testY13 159 109) 176455 5500 proof13_13item4443)))
    (span_join9 (testY13 159 109) 181955 192955 203614
    (span_join9 (testY13 159 109) 181955 187455 192955
    (span_checked9 (testY13 159 109) 181955 5500 proof13_13item4444)
    (span_checked9 (testY13 159 109) 187455 5500 proof13_13item4445))
    (span_join9 (testY13 159 109) 192955 198455 203614
    (span_checked9 (testY13 159 109) 192955 5500 proof13_13item4446)
    (span_checked9 (testY13 159 109) 198455 5159 proof13_13item4447))))))))
    (span_join9 (testX13 159) 54 55 56
    (span_checked9 (testX13 159) 54 1 proof13_13item4448)
    (spanXofY13 159 55 113 1114 5568 (by decide +kernel)
  (span_join9 (testY13 159 113) 1114 6614 6682
    (span_checked9 (testY13 159 113) 1114 5500 proof13_13item4449)
    (span_checked9 (testY13 159 113) 6614 68 proof13_13item4450)))))
    (span_join9 (testX13 159) 56 97 327
    (span_join9 (testX13 159) 56 74 97
    (span_checked9 (testX13 159) 56 18 proof13_13item4451)
    (span_checked9 (testX13 159) 74 23 proof13_13item4452))
    (span_join9 (testX13 159) 97 140 327
    (span_checked9 (testX13 159) 97 43 proof13_13item4453)
    (span_join9 (testX13 159) 140 280 327
    (span_checked9 (testX13 159) 140 140 proof13_13item4454)
    (span_checked9 (testX13 159) 280 47 proof13_13item4455)))))

theorem low13Level160 : Span9 layer13 160 161 :=
  spanLayer13 160 329 (by decide +kernel)
  (span_join9 (testX13 160) 0 85 329
    (span_join9 (testX13 160) 0 55 85
    (span_checked9 (testX13 160) 0 55 proof13_13item4456)
    (span_join9 (testX13 160) 55 56 85
    (spanXofY13 160 55 113 1344 6718 (by decide +kernel)
  (span_join9 (testY13 160 113) 1344 6844 8062
    (span_checked9 (testY13 160 113) 1344 5500 proof13_13item4457)
    (span_checked9 (testY13 160 113) 6844 1218 proof13_13item4458)))
    (span_checked9 (testX13 160) 56 29 proof13_13item4459)))
    (span_join9 (testX13 160) 85 124 329
    (span_checked9 (testX13 160) 85 39 proof13_13item4460)
    (span_join9 (testX13 160) 124 230 329
    (span_checked9 (testX13 160) 124 106 proof13_13item4461)
    (span_checked9 (testX13 160) 230 99 proof13_13item4462))))

theorem low13Level161 : Span9 layer13 161 162 :=
  spanLayer13 161 331 (by decide +kernel)
  (span_join9 (testX13 161) 0 73 331
    (span_join9 (testX13 161) 0 55 73
    (span_checked9 (testX13 161) 0 55 proof13_13item4463)
    (span_join9 (testX13 161) 55 56 73
    (spanXofY13 161 55 113 1688 8441 (by decide +kernel)
  (span_join9 (testY13 161 113) 1688 7188 10129
    (span_checked9 (testY13 161 113) 1688 5500 proof13_13item4464)
    (span_checked9 (testY13 161 113) 7188 2941 proof13_13item4465)))
    (span_checked9 (testX13 161) 56 17 proof13_13item4466)))
    (span_join9 (testX13 161) 73 133 331
    (span_join9 (testX13 161) 73 94 133
    (span_checked9 (testX13 161) 73 21 proof13_13item4467)
    (span_checked9 (testX13 161) 94 39 proof13_13item4468))
    (span_join9 (testX13 161) 133 218 331
    (span_checked9 (testX13 161) 133 85 proof13_13item4469)
    (span_checked9 (testX13 161) 218 113 proof13_13item4470))))

theorem low13Level162 : Span9 layer13 162 163 :=
  spanLayer13 162 333 (by decide +kernel)
  (span_join9 (testX13 162) 0 73 333
    (span_join9 (testX13 162) 0 55 73
    (span_checked9 (testX13 162) 0 55 proof13_13item4471)
    (span_join9 (testX13 162) 55 56 73
    (spanXofY13 162 55 113 2260 11302 (by decide +kernel)
  (span_join9 (testY13 162 113) 2260 7760 13562
    (span_checked9 (testY13 162 113) 2260 5500 proof13_13item4472)
    (span_join9 (testY13 162 113) 7760 13260 13562
    (span_checked9 (testY13 162 113) 7760 5500 proof13_13item4473)
    (span_checked9 (testY13 162 113) 13260 302 proof13_13item4474))))
    (span_checked9 (testX13 162) 56 17 proof13_13item4475)))
    (span_join9 (testX13 162) 73 133 333
    (span_join9 (testX13 162) 73 94 133
    (span_checked9 (testX13 162) 73 21 proof13_13item4476)
    (span_checked9 (testX13 162) 94 39 proof13_13item4477))
    (span_join9 (testX13 162) 133 215 333
    (span_checked9 (testX13 162) 133 82 proof13_13item4478)
    (span_checked9 (testX13 162) 215 118 proof13_13item4479))))

theorem low13Level163 : Span9 layer13 163 164 :=
  spanLayer13 163 335 (by decide +kernel)
  (span_join9 (testX13 163) 0 73 335
    (span_join9 (testX13 163) 0 55 73
    (span_checked9 (testX13 163) 0 55 proof13_13item4480)
    (span_join9 (testX13 163) 55 56 73
    (spanXofY13 163 55 113 3398 16989 (by decide +kernel)
  (span_join9 (testY13 163 113) 3398 14398 20387
    (span_join9 (testY13 163 113) 3398 8898 14398
    (span_checked9 (testY13 163 113) 3398 5500 proof13_13item4481)
    (span_checked9 (testY13 163 113) 8898 5500 proof13_13item4482))
    (span_join9 (testY13 163 113) 14398 19898 20387
    (span_checked9 (testY13 163 113) 14398 5500 proof13_13item4483)
    (span_checked9 (testY13 163 113) 19898 489 proof13_13item4484))))
    (span_checked9 (testX13 163) 56 17 proof13_13item4485)))
    (span_join9 (testX13 163) 73 130 335
    (span_join9 (testX13 163) 73 94 130
    (span_checked9 (testX13 163) 73 21 proof13_13item4486)
    (span_checked9 (testX13 163) 94 36 proof13_13item4487))
    (span_join9 (testX13 163) 130 208 335
    (span_checked9 (testX13 163) 130 78 proof13_13item4488)
    (span_checked9 (testX13 163) 208 127 proof13_13item4489))))

theorem low13Level164 : Span9 layer13 164 165 :=
  spanLayer13 164 337 (by decide +kernel)
  (span_join9 (testX13 164) 0 68 337
    (span_join9 (testX13 164) 0 55 68
    (span_checked9 (testX13 164) 0 55 proof13_13item4490)
    (span_join9 (testX13 164) 55 56 68
    (spanXofY13 164 55 113 6759 33787 (by decide +kernel)
  (span_join9 (testY13 164 113) 6759 23259 40546
    (span_join9 (testY13 164 113) 6759 12259 23259
    (span_checked9 (testY13 164 113) 6759 5500 proof13_13item4491)
    (span_join9 (testY13 164 113) 12259 17759 23259
    (span_checked9 (testY13 164 113) 12259 5500 proof13_13item4492)
    (span_checked9 (testY13 164 113) 17759 5500 proof13_13item4493)))
    (span_join9 (testY13 164 113) 23259 34259 40546
    (span_join9 (testY13 164 113) 23259 28759 34259
    (span_checked9 (testY13 164 113) 23259 5500 proof13_13item4494)
    (span_checked9 (testY13 164 113) 28759 5500 proof13_13item4495))
    (span_join9 (testY13 164 113) 34259 39759 40546
    (span_checked9 (testY13 164 113) 34259 5500 proof13_13item4496)
    (span_checked9 (testY13 164 113) 39759 787 proof13_13item4497)))))
    (span_checked9 (testX13 164) 56 12 proof13_13item4498)))
    (span_join9 (testX13 164) 68 119 337
    (span_join9 (testX13 164) 68 88 119
    (span_checked9 (testX13 164) 68 20 proof13_13item4499)
    (span_checked9 (testX13 164) 88 31 proof13_13item4500))
    (span_join9 (testX13 164) 119 188 337
    (span_checked9 (testX13 164) 119 69 proof13_13item4501)
    (span_checked9 (testX13 164) 188 149 proof13_13item4502))))

theorem low13Level166 : Span9 layer13 166 167 :=
  spanLayer13 166 341 (by decide +kernel)
  (span_join9 (testX13 166) 0 95 341
    (span_join9 (testX13 166) 0 73 95
    (span_checked9 (testX13 166) 0 73 proof13_13item4503)
    (span_checked9 (testX13 166) 73 22 proof13_13item4504))
    (span_join9 (testX13 166) 95 157 341
    (span_checked9 (testX13 166) 95 62 proof13_13item4505)
    (span_checked9 (testX13 166) 157 184 proof13_13item4506)))

theorem low13Level167 : Span9 layer13 167 168 :=
  spanLayer13 167 343 (by decide +kernel)
  (span_join9 (testX13 167) 0 118 343
    (span_join9 (testX13 167) 0 77 118
    (span_checked9 (testX13 167) 0 77 proof13_13item4507)
    (span_checked9 (testX13 167) 77 41 proof13_13item4508))
    (span_join9 (testX13 167) 118 209 343
    (span_checked9 (testX13 167) 118 91 proof13_13item4509)
    (span_checked9 (testX13 167) 209 134 proof13_13item4510)))

theorem low13Level168 : Span9 layer13 168 169 :=
  spanLayer13 168 345 (by decide +kernel)
  (span_join9 (testX13 168) 0 85 345
    (span_join9 (testX13 168) 0 68 85
    (span_checked9 (testX13 168) 0 68 proof13_13item4511)
    (span_checked9 (testX13 168) 68 17 proof13_13item4512))
    (span_join9 (testX13 168) 85 113 345
    (span_checked9 (testX13 168) 85 28 proof13_13item4513)
    (span_join9 (testX13 168) 113 164 345
    (span_checked9 (testX13 168) 113 51 proof13_13item4514)
    (span_checked9 (testX13 168) 164 181 proof13_13item4515))))

theorem low13Level169 : Span9 layer13 169 170 :=
  spanLayer13 169 347 (by decide +kernel)
  (span_join9 (testX13 169) 0 104 347
    (span_join9 (testX13 169) 0 67 104
    (span_checked9 (testX13 169) 0 67 proof13_13item4516)
    (span_join9 (testX13 169) 67 80 104
    (span_checked9 (testX13 169) 67 13 proof13_13item4517)
    (span_checked9 (testX13 169) 80 24 proof13_13item4518)))
    (span_join9 (testX13 169) 104 140 347
    (span_checked9 (testX13 169) 104 36 proof13_13item4519)
    (span_join9 (testX13 169) 140 227 347
    (span_checked9 (testX13 169) 140 87 proof13_13item4520)
    (span_checked9 (testX13 169) 227 120 proof13_13item4521))))

theorem low13Level170 : Span9 layer13 170 171 :=
  spanLayer13 170 349 (by decide +kernel)
  (span_join9 (testX13 170) 0 104 349
    (span_join9 (testX13 170) 0 77 104
    (span_checked9 (testX13 170) 0 77 proof13_13item4522)
    (span_checked9 (testX13 170) 77 27 proof13_13item4523))
    (span_join9 (testX13 170) 104 155 349
    (span_checked9 (testX13 170) 104 51 proof13_13item4524)
    (span_checked9 (testX13 170) 155 194 proof13_13item4525)))

theorem low13Level171 : Span9 layer13 171 172 :=
  spanLayer13 171 351 (by decide +kernel)
  (span_join9 (testX13 171) 0 110 351
    (span_join9 (testX13 171) 0 67 110
    (span_checked9 (testX13 171) 0 67 proof13_13item4526)
    (span_join9 (testX13 171) 67 80 110
    (span_checked9 (testX13 171) 67 13 proof13_13item4527)
    (span_checked9 (testX13 171) 80 30 proof13_13item4528)))
    (span_join9 (testX13 171) 110 154 351
    (span_checked9 (testX13 171) 110 44 proof13_13item4529)
    (span_join9 (testX13 171) 154 260 351
    (span_checked9 (testX13 171) 154 106 proof13_13item4530)
    (span_checked9 (testX13 171) 260 91 proof13_13item4531))))

theorem low13Level172 : Span9 layer13 172 173 :=
  spanLayer13 172 353 (by decide +kernel)
  (span_join9 (testX13 172) 0 98 353
    (span_join9 (testX13 172) 0 68 98
    (span_checked9 (testX13 172) 0 68 proof13_13item4532)
    (span_checked9 (testX13 172) 68 30 proof13_13item4533))
    (span_join9 (testX13 172) 98 154 353
    (span_checked9 (testX13 172) 98 56 proof13_13item4534)
    (span_checked9 (testX13 172) 154 199 proof13_13item4535)))

theorem low13Level173 : Span9 layer13 173 174 :=
  spanLayer13 173 355 (by decide +kernel)
  (span_join9 (testX13 173) 0 88 355
    (span_join9 (testX13 173) 0 64 88
    (span_checked9 (testX13 173) 0 64 proof13_13item4536)
    (span_join9 (testX13 173) 64 73 88
    (span_checked9 (testX13 173) 64 9 proof13_13item4537)
    (span_checked9 (testX13 173) 73 15 proof13_13item4538)))
    (span_join9 (testX13 173) 88 164 355
    (span_join9 (testX13 173) 88 115 164
    (span_checked9 (testX13 173) 88 27 proof13_13item4539)
    (span_checked9 (testX13 173) 115 49 proof13_13item4540))
    (span_join9 (testX13 173) 164 277 355
    (span_checked9 (testX13 173) 164 113 proof13_13item4541)
    (span_checked9 (testX13 173) 277 78 proof13_13item4542))))

theorem low13Level174 : Span9 layer13 174 175 :=
  spanLayer13 174 357 (by decide +kernel)
  (span_join9 (testX13 174) 0 82 357
    (span_join9 (testX13 174) 0 64 82
    (span_checked9 (testX13 174) 0 64 proof13_13item4543)
    (span_join9 (testX13 174) 64 68 82
    (span_checked9 (testX13 174) 64 4 proof13_13item4544)
    (span_checked9 (testX13 174) 68 14 proof13_13item4545)))
    (span_join9 (testX13 174) 82 140 357
    (span_join9 (testX13 174) 82 104 140
    (span_checked9 (testX13 174) 82 22 proof13_13item4546)
    (span_checked9 (testX13 174) 104 36 proof13_13item4547))
    (span_join9 (testX13 174) 140 218 357
    (span_checked9 (testX13 174) 140 78 proof13_13item4548)
    (span_checked9 (testX13 174) 218 139 proof13_13item4549))))

theorem low13Level175 : Span9 layer13 175 176 :=
  spanLayer13 175 360 (by decide +kernel)
  (span_join9 (testX13 175) 0 80 360
    (span_join9 (testX13 175) 0 64 80
    (span_checked9 (testX13 175) 0 64 proof13_13item4550)
    (span_join9 (testX13 175) 64 68 80
    (span_checked9 (testX13 175) 64 4 proof13_13item4551)
    (span_checked9 (testX13 175) 68 12 proof13_13item4552)))
    (span_join9 (testX13 175) 80 134 360
    (span_join9 (testX13 175) 80 98 134
    (span_checked9 (testX13 175) 80 18 proof13_13item4553)
    (span_checked9 (testX13 175) 98 36 proof13_13item4554))
    (span_join9 (testX13 175) 134 199 360
    (span_checked9 (testX13 175) 134 65 proof13_13item4555)
    (span_checked9 (testX13 175) 199 161 proof13_13item4556))))

theorem low13Level176 : Span9 layer13 176 177 :=
  spanLayer13 176 362 (by decide +kernel)
  (span_join9 (testX13 176) 0 88 362
    (span_join9 (testX13 176) 0 64 88
    (span_checked9 (testX13 176) 0 64 proof13_13item4557)
    (span_join9 (testX13 176) 64 73 88
    (span_checked9 (testX13 176) 64 9 proof13_13item4558)
    (span_checked9 (testX13 176) 73 15 proof13_13item4559)))
    (span_join9 (testX13 176) 88 124 362
    (span_checked9 (testX13 176) 88 36 proof13_13item4560)
    (span_join9 (testX13 176) 124 188 362
    (span_checked9 (testX13 176) 124 64 proof13_13item4561)
    (span_checked9 (testX13 176) 188 174 proof13_13item4562))))

theorem low13Level177 : Span9 layer13 177 178 :=
  spanLayer13 177 364 (by decide +kernel)
  (span_join9 (testX13 177) 0 80 364
    (span_join9 (testX13 177) 0 64 80
    (span_checked9 (testX13 177) 0 64 proof13_13item4563)
    (span_join9 (testX13 177) 64 68 80
    (span_checked9 (testX13 177) 64 4 proof13_13item4564)
    (span_checked9 (testX13 177) 68 12 proof13_13item4565)))
    (span_join9 (testX13 177) 80 130 364
    (span_join9 (testX13 177) 80 97 130
    (span_checked9 (testX13 177) 80 17 proof13_13item4566)
    (span_checked9 (testX13 177) 97 33 proof13_13item4567))
    (span_join9 (testX13 177) 130 185 364
    (span_checked9 (testX13 177) 130 55 proof13_13item4568)
    (span_checked9 (testX13 177) 185 179 proof13_13item4569))))

theorem low13Level178 : Span9 layer13 178 179 :=
  spanLayer13 178 366 (by decide +kernel)
  (span_join9 (testX13 178) 0 80 366
    (span_join9 (testX13 178) 0 63 80
    (span_join9 (testX13 178) 0 62 63
    (span_checked9 (testX13 178) 0 62 proof13_13item4570)
    (spanXofY13 178 62 127 1135 5675 (by decide +kernel)
  (span_join9 (testY13 178 127) 1135 6635 6810
    (span_checked9 (testY13 178 127) 1135 5500 proof13_13item4571)
    (span_checked9 (testY13 178 127) 6635 175 proof13_13item4572))))
    (span_join9 (testX13 178) 63 68 80
    (span_checked9 (testX13 178) 63 5 proof13_13item4573)
    (span_checked9 (testX13 178) 68 12 proof13_13item4574)))
    (span_join9 (testX13 178) 80 130 366
    (span_join9 (testX13 178) 80 97 130
    (span_checked9 (testX13 178) 80 17 proof13_13item4575)
    (span_checked9 (testX13 178) 97 33 proof13_13item4576))
    (span_join9 (testX13 178) 130 185 366
    (span_checked9 (testX13 178) 130 55 proof13_13item4577)
    (span_checked9 (testX13 178) 185 181 proof13_13item4578))))

theorem low13Level179 : Span9 layer13 179 180 :=
  spanLayer13 179 368 (by decide +kernel)
  (span_join9 (testX13 179) 0 74 368
    (span_join9 (testX13 179) 0 63 74
    (span_join9 (testX13 179) 0 62 63
    (span_checked9 (testX13 179) 0 62 proof13_13item4579)
    (spanXofY13 179 62 127 1318 6594 (by decide +kernel)
  (span_join9 (testY13 179 127) 1318 6818 7912
    (span_checked9 (testY13 179 127) 1318 5500 proof13_13item4580)
    (span_checked9 (testY13 179 127) 6818 1094 proof13_13item4581))))
    (span_join9 (testX13 179) 63 67 74
    (span_checked9 (testX13 179) 63 4 proof13_13item4582)
    (span_checked9 (testX13 179) 67 7 proof13_13item4583)))
    (span_join9 (testX13 179) 74 113 368
    (span_join9 (testX13 179) 74 88 113
    (span_checked9 (testX13 179) 74 14 proof13_13item4584)
    (span_checked9 (testX13 179) 88 25 proof13_13item4585))
    (span_join9 (testX13 179) 113 154 368
    (span_checked9 (testX13 179) 113 41 proof13_13item4586)
    (span_join9 (testX13 179) 154 229 368
    (span_checked9 (testX13 179) 154 75 proof13_13item4587)
    (span_checked9 (testX13 179) 229 139 proof13_13item4588)))))

theorem low13Level180 : Span9 layer13 180 181 :=
  spanLayer13 180 370 (by decide +kernel)
  (span_join9 (testX13 180) 0 98 370
    (span_join9 (testX13 180) 0 68 98
    (span_checked9 (testX13 180) 0 68 proof13_13item4589)
    (span_join9 (testX13 180) 68 82 98
    (span_checked9 (testX13 180) 68 14 proof13_13item4590)
    (span_checked9 (testX13 180) 82 16 proof13_13item4591)))
    (span_join9 (testX13 180) 98 133 370
    (span_checked9 (testX13 180) 98 35 proof13_13item4592)
    (span_join9 (testX13 180) 133 188 370
    (span_checked9 (testX13 180) 133 55 proof13_13item4593)
    (span_checked9 (testX13 180) 188 182 proof13_13item4594))))

theorem low13Level181 : Span9 layer13 181 182 :=
  spanLayer13 181 372 (by decide +kernel)
  (span_join9 (testX13 181) 0 73 372
    (span_join9 (testX13 181) 0 63 73
    (span_join9 (testX13 181) 0 62 63
    (span_checked9 (testX13 181) 0 62 proof13_13item4595)
    (spanXofY13 181 62 127 1934 9669 (by decide +kernel)
  (span_join9 (testY13 181 127) 1934 7434 11603
    (span_checked9 (testY13 181 127) 1934 5500 proof13_13item4596)
    (span_checked9 (testY13 181 127) 7434 4169 proof13_13item4597))))
    (span_join9 (testX13 181) 63 67 73
    (span_checked9 (testX13 181) 63 4 proof13_13item4598)
    (span_checked9 (testX13 181) 67 6 proof13_13item4599)))
    (span_join9 (testX13 181) 73 112 372
    (span_join9 (testX13 181) 73 85 112
    (span_checked9 (testX13 181) 73 12 proof13_13item4600)
    (span_checked9 (testX13 181) 85 27 proof13_13item4601))
    (span_join9 (testX13 181) 112 155 372
    (span_checked9 (testX13 181) 112 43 proof13_13item4602)
    (span_join9 (testX13 181) 155 248 372
    (span_checked9 (testX13 181) 155 93 proof13_13item4603)
    (span_checked9 (testX13 181) 248 124 proof13_13item4604)))))

theorem low13Level182 : Span9 layer13 182 183 :=
  spanLayer13 182 374 (by decide +kernel)
  (span_join9 (testX13 182) 0 73 374
    (span_join9 (testX13 182) 0 63 73
    (span_join9 (testX13 182) 0 62 63
    (span_checked9 (testX13 182) 0 62 proof13_13item4605)
    (spanXofY13 182 62 127 2510 12549 (by decide +kernel)
  (span_join9 (testY13 182 127) 2510 8010 15059
    (span_checked9 (testY13 182 127) 2510 5500 proof13_13item4606)
    (span_join9 (testY13 182 127) 8010 13510 15059
    (span_checked9 (testY13 182 127) 8010 5500 proof13_13item4607)
    (span_checked9 (testY13 182 127) 13510 1549 proof13_13item4608)))))
    (span_join9 (testX13 182) 63 67 73
    (span_checked9 (testX13 182) 63 4 proof13_13item4609)
    (span_checked9 (testX13 182) 67 6 proof13_13item4610)))
    (span_join9 (testX13 182) 73 98 374
    (span_join9 (testX13 182) 73 82 98
    (span_checked9 (testX13 182) 73 9 proof13_13item4611)
    (span_checked9 (testX13 182) 82 16 proof13_13item4612))
    (span_join9 (testX13 182) 98 134 374
    (span_checked9 (testX13 182) 98 36 proof13_13item4613)
    (span_join9 (testX13 182) 134 197 374
    (span_checked9 (testX13 182) 134 63 proof13_13item4614)
    (span_checked9 (testX13 182) 197 177 proof13_13item4615)))))

theorem low13Level183 : Span9 layer13 183 184 :=
  spanLayer13 183 376 (by decide +kernel)
  (span_join9 (testX13 183) 0 74 376
    (span_join9 (testX13 183) 0 63 74
    (span_join9 (testX13 183) 0 62 63
    (span_checked9 (testX13 183) 0 62 proof13_13item4616)
    (spanXofY13 183 62 127 3558 17788 (by decide +kernel)
  (span_join9 (testY13 183 127) 3558 14558 21346
    (span_join9 (testY13 183 127) 3558 9058 14558
    (span_checked9 (testY13 183 127) 3558 5500 proof13_13item4617)
    (span_checked9 (testY13 183 127) 9058 5500 proof13_13item4618))
    (span_join9 (testY13 183 127) 14558 20058 21346
    (span_checked9 (testY13 183 127) 14558 5500 proof13_13item4619)
    (span_checked9 (testY13 183 127) 20058 1288 proof13_13item4620)))))
    (span_join9 (testX13 183) 63 67 74
    (span_checked9 (testX13 183) 63 4 proof13_13item4621)
    (span_checked9 (testX13 183) 67 7 proof13_13item4622)))
    (span_join9 (testX13 183) 74 115 376
    (span_join9 (testX13 183) 74 88 115
    (span_checked9 (testX13 183) 74 14 proof13_13item4623)
    (span_checked9 (testX13 183) 88 27 proof13_13item4624))
    (span_join9 (testX13 183) 115 154 376
    (span_checked9 (testX13 183) 115 39 proof13_13item4625)
    (span_join9 (testX13 183) 154 229 376
    (span_checked9 (testX13 183) 154 75 proof13_13item4626)
    (span_checked9 (testX13 183) 229 147 proof13_13item4627)))))

theorem low13Level184 : Span9 layer13 184 185 :=
  spanLayer13 184 378 (by decide +kernel)
  (span_join9 (testX13 184) 0 74 378
    (span_join9 (testX13 184) 0 63 74
    (span_join9 (testX13 184) 0 62 63
    (span_checked9 (testX13 184) 0 62 proof13_13item4628)
    (spanXofY13 184 62 127 6061 30304 (by decide +kernel)
  (span_join9 (testY13 184 127) 6061 22561 36365
    (span_join9 (testY13 184 127) 6061 11561 22561
    (span_checked9 (testY13 184 127) 6061 5500 proof13_13item4629)
    (span_join9 (testY13 184 127) 11561 17061 22561
    (span_checked9 (testY13 184 127) 11561 5500 proof13_13item4630)
    (span_checked9 (testY13 184 127) 17061 5500 proof13_13item4631)))
    (span_join9 (testY13 184 127) 22561 28061 36365
    (span_checked9 (testY13 184 127) 22561 5500 proof13_13item4632)
    (span_join9 (testY13 184 127) 28061 33561 36365
    (span_checked9 (testY13 184 127) 28061 5500 proof13_13item4633)
    (span_checked9 (testY13 184 127) 33561 2804 proof13_13item4634))))))
    (span_join9 (testX13 184) 63 64 74
    (span_checked9 (testX13 184) 63 1 proof13_13item4635)
    (span_join9 (testX13 184) 64 65 74
    (spanXofY13 184 64 131 1238 6191 (by decide +kernel)
  (span_join9 (testY13 184 131) 1238 6738 7429
    (span_checked9 (testY13 184 131) 1238 5500 proof13_13item4636)
    (span_checked9 (testY13 184 131) 6738 691 proof13_13item4637)))
    (span_checked9 (testX13 184) 65 9 proof13_13item4638))))
    (span_join9 (testX13 184) 74 115 378
    (span_join9 (testX13 184) 74 89 115
    (span_checked9 (testX13 184) 74 15 proof13_13item4639)
    (span_checked9 (testX13 184) 89 26 proof13_13item4640))
    (span_join9 (testX13 184) 115 164 378
    (span_checked9 (testX13 184) 115 49 proof13_13item4641)
    (span_join9 (testX13 184) 164 250 378
    (span_checked9 (testX13 184) 164 86 proof13_13item4642)
    (span_checked9 (testX13 184) 250 128 proof13_13item4643)))))

theorem low13Level185 : Span9 layer13 185 186 :=
  spanLayer13 185 380 (by decide +kernel)
  (span_join9 (testX13 185) 0 74 380
    (span_join9 (testX13 185) 0 63 74
    (span_join9 (testX13 185) 0 62 63
    (span_checked9 (testX13 185) 0 62 proof13_13item4644)
    (spanXofY13 185 62 127 19940 99681 (by decide +kernel)
  (span_join9 (testY13 185 127) 19940 69440 119621
    (span_join9 (testY13 185 127) 19940 41940 69440
    (span_join9 (testY13 185 127) 19940 30940 41940
    (span_join9 (testY13 185 127) 19940 25440 30940
    (span_checked9 (testY13 185 127) 19940 5500 proof13_13item4645)
    (span_checked9 (testY13 185 127) 25440 5500 proof13_13item4646))
    (span_join9 (testY13 185 127) 30940 36440 41940
    (span_checked9 (testY13 185 127) 30940 5500 proof13_13item4647)
    (span_checked9 (testY13 185 127) 36440 5500 proof13_13item4648)))
    (span_join9 (testY13 185 127) 41940 52940 69440
    (span_join9 (testY13 185 127) 41940 47440 52940
    (span_checked9 (testY13 185 127) 41940 5500 proof13_13item4649)
    (span_checked9 (testY13 185 127) 47440 5500 proof13_13item4650))
    (span_join9 (testY13 185 127) 52940 58440 69440
    (span_checked9 (testY13 185 127) 52940 5500 proof13_13item4651)
    (span_join9 (testY13 185 127) 58440 63940 69440
    (span_checked9 (testY13 185 127) 58440 5500 proof13_13item4652)
    (span_checked9 (testY13 185 127) 63940 5500 proof13_13item4653)))))
    (span_join9 (testY13 185 127) 69440 96940 119621
    (span_join9 (testY13 185 127) 69440 80440 96940
    (span_join9 (testY13 185 127) 69440 74940 80440
    (span_checked9 (testY13 185 127) 69440 5500 proof13_13item4654)
    (span_checked9 (testY13 185 127) 74940 5500 proof13_13item4655))
    (span_join9 (testY13 185 127) 80440 85940 96940
    (span_checked9 (testY13 185 127) 80440 5500 proof13_13item4656)
    (span_join9 (testY13 185 127) 85940 91440 96940
    (span_checked9 (testY13 185 127) 85940 5500 proof13_13item4657)
    (span_checked9 (testY13 185 127) 91440 5500 proof13_13item4658))))
    (span_join9 (testY13 185 127) 96940 107940 119621
    (span_join9 (testY13 185 127) 96940 102440 107940
    (span_checked9 (testY13 185 127) 96940 5500 proof13_13item4659)
    (span_checked9 (testY13 185 127) 102440 5500 proof13_13item4660))
    (span_join9 (testY13 185 127) 107940 113440 119621
    (span_checked9 (testY13 185 127) 107940 5500 proof13_13item4661)
    (span_join9 (testY13 185 127) 113440 118940 119621
    (span_checked9 (testY13 185 127) 113440 5500 proof13_13item4662)
    (span_checked9 (testY13 185 127) 118940 681 proof13_13item4663))))))))
    (span_join9 (testX13 185) 63 64 74
    (span_checked9 (testX13 185) 63 1 proof13_13item4664)
    (span_join9 (testX13 185) 64 65 74
    (spanXofY13 185 64 131 1443 7216 (by decide +kernel)
  (span_join9 (testY13 185 131) 1443 6943 8659
    (span_checked9 (testY13 185 131) 1443 5500 proof13_13item4665)
    (span_checked9 (testY13 185 131) 6943 1716 proof13_13item4666)))
    (span_checked9 (testX13 185) 65 9 proof13_13item4667))))
    (span_join9 (testX13 185) 74 112 380
    (span_join9 (testX13 185) 74 85 112
    (span_checked9 (testX13 185) 74 11 proof13_13item4668)
    (span_checked9 (testX13 185) 85 27 proof13_13item4669))
    (span_join9 (testX13 185) 112 145 380
    (span_checked9 (testX13 185) 112 33 proof13_13item4670)
    (span_join9 (testX13 185) 145 223 380
    (span_checked9 (testX13 185) 145 78 proof13_13item4671)
    (span_checked9 (testX13 185) 223 157 proof13_13item4672)))))

theorem low13Level186 : Span9 layer13 186 187 :=
  spanLayer13 186 382 (by decide +kernel)
  (span_join9 (testX13 186) 0 85 382
    (span_join9 (testX13 186) 0 65 85
    (span_join9 (testX13 186) 0 64 65
    (span_checked9 (testX13 186) 0 64 proof13_13item4673)
    (spanXofY13 186 64 131 1726 8631 (by decide +kernel)
  (span_join9 (testY13 186 131) 1726 7226 10357
    (span_checked9 (testY13 186 131) 1726 5500 proof13_13item4674)
    (span_checked9 (testY13 186 131) 7226 3131 proof13_13item4675))))
    (span_join9 (testX13 186) 65 68 85
    (span_checked9 (testX13 186) 65 3 proof13_13item4676)
    (span_join9 (testX13 186) 68 74 85
    (span_checked9 (testX13 186) 68 6 proof13_13item4677)
    (span_checked9 (testX13 186) 74 11 proof13_13item4678))))
    (span_join9 (testX13 186) 85 134 382
    (span_join9 (testX13 186) 85 104 134
    (span_checked9 (testX13 186) 85 19 proof13_13item4679)
    (span_checked9 (testX13 186) 104 30 proof13_13item4680))
    (span_join9 (testX13 186) 134 188 382
    (span_checked9 (testX13 186) 134 54 proof13_13item4681)
    (span_join9 (testX13 186) 188 305 382
    (span_checked9 (testX13 186) 188 117 proof13_13item4682)
    (span_checked9 (testX13 186) 305 77 proof13_13item4683)))))

theorem low13Level187 : Span9 layer13 187 188 :=
  spanLayer13 187 384 (by decide +kernel)
  (span_join9 (testX13 187) 0 74 384
    (span_join9 (testX13 187) 0 65 74
    (span_join9 (testX13 187) 0 64 65
    (span_checked9 (testX13 187) 0 64 proof13_13item4684)
    (spanXofY13 187 64 131 2142 10707 (by decide +kernel)
  (span_join9 (testY13 187 131) 2142 7642 12849
    (span_checked9 (testY13 187 131) 2142 5500 proof13_13item4685)
    (span_checked9 (testY13 187 131) 7642 5207 proof13_13item4686))))
    (span_join9 (testX13 187) 65 68 74
    (span_checked9 (testX13 187) 65 3 proof13_13item4687)
    (span_checked9 (testX13 187) 68 6 proof13_13item4688)))
    (span_join9 (testX13 187) 74 110 384
    (span_join9 (testX13 187) 74 85 110
    (span_checked9 (testX13 187) 74 11 proof13_13item4689)
    (span_checked9 (testX13 187) 85 25 proof13_13item4690))
    (span_join9 (testX13 187) 110 137 384
    (span_checked9 (testX13 187) 110 27 proof13_13item4691)
    (span_join9 (testX13 187) 137 197 384
    (span_checked9 (testX13 187) 137 60 proof13_13item4692)
    (span_checked9 (testX13 187) 197 187 proof13_13item4693)))))

theorem low13Level188 : Span9 layer13 188 189 :=
  spanLayer13 188 386 (by decide +kernel)
  (span_join9 (testX13 188) 0 82 386
    (span_join9 (testX13 188) 0 64 82
    (span_checked9 (testX13 188) 0 64 proof13_13item4694)
    (span_join9 (testX13 188) 64 65 82
    (spanXofY13 188 64 131 2811 14053 (by decide +kernel)
  (span_join9 (testY13 188 131) 2811 8311 16864
    (span_checked9 (testY13 188 131) 2811 5500 proof13_13item4695)
    (span_join9 (testY13 188 131) 8311 13811 16864
    (span_checked9 (testY13 188 131) 8311 5500 proof13_13item4696)
    (span_checked9 (testY13 188 131) 13811 3053 proof13_13item4697))))
    (span_checked9 (testX13 188) 65 17 proof13_13item4698)))
    (span_join9 (testX13 188) 82 154 386
    (span_join9 (testX13 188) 82 112 154
    (span_checked9 (testX13 188) 82 30 proof13_13item4699)
    (span_checked9 (testX13 188) 112 42 proof13_13item4700))
    (span_join9 (testX13 188) 154 292 386
    (span_checked9 (testX13 188) 154 138 proof13_13item4701)
    (span_checked9 (testX13 188) 292 94 proof13_13item4702))))

theorem low13Level189 : Span9 layer13 189 190 :=
  spanLayer13 189 388 (by decide +kernel)
  (span_join9 (testX13 189) 0 85 388
    (span_join9 (testX13 189) 0 65 85
    (span_join9 (testX13 189) 0 64 65
    (span_checked9 (testX13 189) 0 64 proof13_13item4703)
    (spanXofY13 189 64 131 4069 20342 (by decide +kernel)
  (span_join9 (testY13 189 131) 4069 15069 24411
    (span_join9 (testY13 189 131) 4069 9569 15069
    (span_checked9 (testY13 189 131) 4069 5500 proof13_13item4704)
    (span_checked9 (testY13 189 131) 9569 5500 proof13_13item4705))
    (span_join9 (testY13 189 131) 15069 20569 24411
    (span_checked9 (testY13 189 131) 15069 5500 proof13_13item4706)
    (span_checked9 (testY13 189 131) 20569 3842 proof13_13item4707)))))
    (span_join9 (testX13 189) 65 68 85
    (span_checked9 (testX13 189) 65 3 proof13_13item4708)
    (span_join9 (testX13 189) 68 74 85
    (span_checked9 (testX13 189) 68 6 proof13_13item4709)
    (span_checked9 (testX13 189) 74 11 proof13_13item4710))))
    (span_join9 (testX13 189) 85 127 388
    (span_join9 (testX13 189) 85 98 127
    (span_checked9 (testX13 189) 85 13 proof13_13item4711)
    (span_checked9 (testX13 189) 98 29 proof13_13item4712))
    (span_join9 (testX13 189) 127 172 388
    (span_checked9 (testX13 189) 127 45 proof13_13item4713)
    (span_join9 (testX13 189) 172 242 388
    (span_checked9 (testX13 189) 172 70 proof13_13item4714)
    (span_checked9 (testX13 189) 242 146 proof13_13item4715)))))

theorem low13Level190 : Span9 layer13 190 191 :=
  spanLayer13 190 390 (by decide +kernel)
  (span_join9 (testX13 190) 0 80 390
    (span_join9 (testX13 190) 0 65 80
    (span_join9 (testX13 190) 0 64 65
    (span_checked9 (testX13 190) 0 64 proof13_13item4716)
    (spanXofY13 190 64 131 7302 36508 (by decide +kernel)
  (span_join9 (testY13 190 131) 7302 23802 43810
    (span_join9 (testY13 190 131) 7302 12802 23802
    (span_checked9 (testY13 190 131) 7302 5500 proof13_13item4717)
    (span_join9 (testY13 190 131) 12802 18302 23802
    (span_checked9 (testY13 190 131) 12802 5500 proof13_13item4718)
    (span_checked9 (testY13 190 131) 18302 5500 proof13_13item4719)))
    (span_join9 (testY13 190 131) 23802 34802 43810
    (span_join9 (testY13 190 131) 23802 29302 34802
    (span_checked9 (testY13 190 131) 23802 5500 proof13_13item4720)
    (span_checked9 (testY13 190 131) 29302 5500 proof13_13item4721))
    (span_join9 (testY13 190 131) 34802 40302 43810
    (span_checked9 (testY13 190 131) 34802 5500 proof13_13item4722)
    (span_checked9 (testY13 190 131) 40302 3508 proof13_13item4723))))))
    (span_join9 (testX13 190) 65 68 80
    (span_checked9 (testX13 190) 65 3 proof13_13item4724)
    (span_checked9 (testX13 190) 68 12 proof13_13item4725)))
    (span_join9 (testX13 190) 80 127 390
    (span_join9 (testX13 190) 80 97 127
    (span_checked9 (testX13 190) 80 17 proof13_13item4726)
    (span_checked9 (testX13 190) 97 30 proof13_13item4727))
    (span_join9 (testX13 190) 127 185 390
    (span_checked9 (testX13 190) 127 58 proof13_13item4728)
    (span_join9 (testX13 190) 185 314 390
    (span_checked9 (testX13 190) 185 129 proof13_13item4729)
    (span_checked9 (testX13 190) 314 76 proof13_13item4730)))))

theorem low13Level191 : Span9 layer13 191 192 :=
  spanLayer13 191 392 (by decide +kernel)
  (span_join9 (testX13 191) 0 80 392
    (span_join9 (testX13 191) 0 65 80
    (span_join9 (testX13 191) 0 64 65
    (span_checked9 (testX13 191) 0 64 proof13_13item4731)
    (spanXofY13 191 64 131 34188 170909 (by decide +kernel)
  (span_join9 (testY13 191 131) 34188 122188 205097
    (span_join9 (testY13 191 131) 34188 78188 122188
    (span_join9 (testY13 191 131) 34188 56188 78188
    (span_join9 (testY13 191 131) 34188 45188 56188
    (span_join9 (testY13 191 131) 34188 39688 45188
    (span_checked9 (testY13 191 131) 34188 5500 proof13_13item4732)
    (span_checked9 (testY13 191 131) 39688 5500 proof13_13item4733))
    (span_join9 (testY13 191 131) 45188 50688 56188
    (span_checked9 (testY13 191 131) 45188 5500 proof13_13item4734)
    (span_checked9 (testY13 191 131) 50688 5500 proof13_13item4735)))
    (span_join9 (testY13 191 131) 56188 67188 78188
    (span_join9 (testY13 191 131) 56188 61688 67188
    (span_checked9 (testY13 191 131) 56188 5500 proof13_13item4736)
    (span_checked9 (testY13 191 131) 61688 5500 proof13_13item4737))
    (span_join9 (testY13 191 131) 67188 72688 78188
    (span_checked9 (testY13 191 131) 67188 5500 proof13_13item4738)
    (span_checked9 (testY13 191 131) 72688 5500 proof13_13item4739))))
    (span_join9 (testY13 191 131) 78188 100188 122188
    (span_join9 (testY13 191 131) 78188 89188 100188
    (span_join9 (testY13 191 131) 78188 83688 89188
    (span_checked9 (testY13 191 131) 78188 5500 proof13_13item4740)
    (span_checked9 (testY13 191 131) 83688 5500 proof13_13item4741))
    (span_join9 (testY13 191 131) 89188 94688 100188
    (span_checked9 (testY13 191 131) 89188 5500 proof13_13item4742)
    (span_checked9 (testY13 191 131) 94688 5500 proof13_13item4743)))
    (span_join9 (testY13 191 131) 100188 111188 122188
    (span_join9 (testY13 191 131) 100188 105688 111188
    (span_checked9 (testY13 191 131) 100188 5500 proof13_13item4744)
    (span_checked9 (testY13 191 131) 105688 5500 proof13_13item4745))
    (span_join9 (testY13 191 131) 111188 116688 122188
    (span_checked9 (testY13 191 131) 111188 5500 proof13_13item4746)
    (span_checked9 (testY13 191 131) 116688 5500 proof13_13item4747)))))
    (span_join9 (testY13 191 131) 122188 166188 205097
    (span_join9 (testY13 191 131) 122188 144188 166188
    (span_join9 (testY13 191 131) 122188 133188 144188
    (span_join9 (testY13 191 131) 122188 127688 133188
    (span_checked9 (testY13 191 131) 122188 5500 proof13_13item4748)
    (span_checked9 (testY13 191 131) 127688 5500 proof13_13item4749))
    (span_join9 (testY13 191 131) 133188 138688 144188
    (span_checked9 (testY13 191 131) 133188 5500 proof13_13item4750)
    (span_checked9 (testY13 191 131) 138688 5500 proof13_13item4751)))
    (span_join9 (testY13 191 131) 144188 155188 166188
    (span_join9 (testY13 191 131) 144188 149688 155188
    (span_checked9 (testY13 191 131) 144188 5500 proof13_13item4752)
    (span_checked9 (testY13 191 131) 149688 5500 proof13_13item4753))
    (span_join9 (testY13 191 131) 155188 160688 166188
    (span_checked9 (testY13 191 131) 155188 5500 proof13_13item4754)
    (span_checked9 (testY13 191 131) 160688 5500 proof13_13item4755))))
    (span_join9 (testY13 191 131) 166188 188188 205097
    (span_join9 (testY13 191 131) 166188 177188 188188
    (span_join9 (testY13 191 131) 166188 171688 177188
    (span_checked9 (testY13 191 131) 166188 5500 proof13_13item4756)
    (span_checked9 (testY13 191 131) 171688 5500 proof13_13item4757))
    (span_join9 (testY13 191 131) 177188 182688 188188
    (span_checked9 (testY13 191 131) 177188 5500 proof13_13item4758)
    (span_checked9 (testY13 191 131) 182688 5500 proof13_13item4759)))
    (span_join9 (testY13 191 131) 188188 199188 205097
    (span_join9 (testY13 191 131) 188188 193688 199188
    (span_checked9 (testY13 191 131) 188188 5500 proof13_13item4760)
    (span_checked9 (testY13 191 131) 193688 5500 proof13_13item4761))
    (span_join9 (testY13 191 131) 199188 204688 205097
    (span_checked9 (testY13 191 131) 199188 5500 proof13_13item4762)
    (span_checked9 (testY13 191 131) 204688 409 proof13_13item4763))))))))
    (span_join9 (testX13 191) 65 68 80
    (span_checked9 (testX13 191) 65 3 proof13_13item4764)
    (span_join9 (testX13 191) 68 73 80
    (span_checked9 (testX13 191) 68 5 proof13_13item4765)
    (span_checked9 (testX13 191) 73 7 proof13_13item4766))))
    (span_join9 (testX13 191) 80 115 392
    (span_join9 (testX13 191) 80 94 115
    (span_checked9 (testX13 191) 80 14 proof13_13item4767)
    (span_checked9 (testX13 191) 94 21 proof13_13item4768))
    (span_join9 (testX13 191) 115 145 392
    (span_checked9 (testX13 191) 115 30 proof13_13item4769)
    (span_join9 (testX13 191) 145 203 392
    (span_checked9 (testX13 191) 145 58 proof13_13item4770)
    (span_checked9 (testX13 191) 203 189 proof13_13item4771)))))

theorem low13Level192 : Span9 layer13 192 193 :=
  spanLayer13 192 394 (by decide +kernel)
  (span_join9 (testX13 192) 0 89 394
    (span_join9 (testX13 192) 0 68 89
    (span_join9 (testX13 192) 0 67 68
    (span_checked9 (testX13 192) 0 67 proof13_13item4772)
    (spanXofY13 192 67 137 1225 6125 (by decide +kernel)
  (span_join9 (testY13 192 137) 1225 6725 7350
    (span_checked9 (testY13 192 137) 1225 5500 proof13_13item4773)
    (span_checked9 (testY13 192 137) 6725 625 proof13_13item4774))))
    (span_join9 (testX13 192) 68 77 89
    (span_checked9 (testX13 192) 68 9 proof13_13item4775)
    (span_checked9 (testX13 192) 77 12 proof13_13item4776)))
    (span_join9 (testX13 192) 89 140 394
    (span_join9 (testX13 192) 89 112 140
    (span_checked9 (testX13 192) 89 23 proof13_13item4777)
    (span_checked9 (testX13 192) 112 28 proof13_13item4778))
    (span_join9 (testX13 192) 140 199 394
    (span_checked9 (testX13 192) 140 59 proof13_13item4779)
    (span_checked9 (testX13 192) 199 195 proof13_13item4780))))

theorem low13Level193 : Span9 layer13 193 194 :=
  spanLayer13 193 397 (by decide +kernel)
  (span_join9 (testX13 193) 0 98 397
    (span_join9 (testX13 193) 0 77 98
    (span_checked9 (testX13 193) 0 77 proof13_13item4781)
    (span_checked9 (testX13 193) 77 21 proof13_13item4782))
    (span_join9 (testX13 193) 98 133 397
    (span_checked9 (testX13 193) 98 35 proof13_13item4783)
    (span_join9 (testX13 193) 133 208 397
    (span_checked9 (testX13 193) 133 75 proof13_13item4784)
    (span_checked9 (testX13 193) 208 189 proof13_13item4785))))

theorem low13Level194 : Span9 layer13 194 195 :=
  spanLayer13 194 399 (by decide +kernel)
  (span_join9 (testX13 194) 0 77 399
    (span_join9 (testX13 194) 0 68 77
    (span_join9 (testX13 194) 0 67 68
    (span_checked9 (testX13 194) 0 67 proof13_13item4786)
    (spanXofY13 194 67 137 1649 8244 (by decide +kernel)
  (span_join9 (testY13 194 137) 1649 7149 9893
    (span_checked9 (testY13 194 137) 1649 5500 proof13_13item4787)
    (span_checked9 (testY13 194 137) 7149 2744 proof13_13item4788))))
    (span_join9 (testX13 194) 68 69 77
    (spanXofY13 194 68 139 1127 5636 (by decide +kernel)
  (span_join9 (testY13 194 139) 1127 6627 6763
    (span_checked9 (testY13 194 139) 1127 5500 proof13_13item4789)
    (span_checked9 (testY13 194 139) 6627 136 proof13_13item4790)))
    (span_checked9 (testX13 194) 69 8 proof13_13item4791)))
    (span_join9 (testX13 194) 77 113 399
    (span_join9 (testX13 194) 77 89 113
    (span_checked9 (testX13 194) 77 12 proof13_13item4792)
    (span_checked9 (testX13 194) 89 24 proof13_13item4793))
    (span_join9 (testX13 194) 113 152 399
    (span_checked9 (testX13 194) 113 39 proof13_13item4794)
    (span_join9 (testX13 194) 152 218 399
    (span_checked9 (testX13 194) 152 66 proof13_13item4795)
    (span_checked9 (testX13 194) 218 181 proof13_13item4796)))))

theorem low13Level195 : Span9 layer13 195 196 :=
  spanLayer13 195 401 (by decide +kernel)
  (span_join9 (testX13 195) 0 88 401
    (span_join9 (testX13 195) 0 68 88
    (span_join9 (testX13 195) 0 67 68
    (span_checked9 (testX13 195) 0 67 proof13_13item4797)
    (spanXofY13 195 67 137 1987 9936 (by decide +kernel)
  (span_join9 (testY13 195 137) 1987 7487 11923
    (span_checked9 (testY13 195 137) 1987 5500 proof13_13item4798)
    (span_checked9 (testY13 195 137) 7487 4436 proof13_13item4799))))
    (span_join9 (testX13 195) 68 69 88
    (spanXofY13 195 68 139 1275 6379 (by decide +kernel)
  (span_join9 (testY13 195 139) 1275 6775 7654
    (span_checked9 (testY13 195 139) 1275 5500 proof13_13item4800)
    (span_checked9 (testY13 195 139) 6775 879 proof13_13item4801)))
    (span_join9 (testX13 195) 69 77 88
    (span_checked9 (testX13 195) 69 8 proof13_13item4802)
    (span_checked9 (testX13 195) 77 11 proof13_13item4803))))
    (span_join9 (testX13 195) 88 133 401
    (span_join9 (testX13 195) 88 104 133
    (span_checked9 (testX13 195) 88 16 proof13_13item4804)
    (span_checked9 (testX13 195) 104 29 proof13_13item4805))
    (span_join9 (testX13 195) 133 175 401
    (span_checked9 (testX13 195) 133 42 proof13_13item4806)
    (span_join9 (testX13 195) 175 250 401
    (span_checked9 (testX13 195) 175 75 proof13_13item4807)
    (span_checked9 (testX13 195) 250 151 proof13_13item4808)))))

theorem low13Level196 : Span9 layer13 196 197 :=
  spanLayer13 196 403 (by decide +kernel)
  (span_join9 (testX13 196) 0 85 403
    (span_join9 (testX13 196) 0 68 85
    (span_join9 (testX13 196) 0 67 68
    (span_checked9 (testX13 196) 0 67 proof13_13item4809)
    (spanXofY13 196 67 137 2494 12469 (by decide +kernel)
  (span_join9 (testY13 196 137) 2494 7994 14963
    (span_checked9 (testY13 196 137) 2494 5500 proof13_13item4810)
    (span_join9 (testY13 196 137) 7994 13494 14963
    (span_checked9 (testY13 196 137) 7994 5500 proof13_13item4811)
    (span_checked9 (testY13 196 137) 13494 1469 proof13_13item4812)))))
    (span_join9 (testX13 196) 68 69 85
    (spanXofY13 196 68 139 1467 7335 (by decide +kernel)
  (span_join9 (testY13 196 139) 1467 6967 8802
    (span_checked9 (testY13 196 139) 1467 5500 proof13_13item4813)
    (span_checked9 (testY13 196 139) 6967 1835 proof13_13item4814)))
    (span_join9 (testX13 196) 69 77 85
    (span_checked9 (testX13 196) 69 8 proof13_13item4815)
    (span_checked9 (testX13 196) 77 8 proof13_13item4816))))
    (span_join9 (testX13 196) 85 119 403
    (span_join9 (testX13 196) 85 97 119
    (span_checked9 (testX13 196) 85 12 proof13_13item4817)
    (span_checked9 (testX13 196) 97 22 proof13_13item4818))
    (span_join9 (testX13 196) 119 164 403
    (span_checked9 (testX13 196) 119 45 proof13_13item4819)
    (span_join9 (testX13 196) 164 227 403
    (span_checked9 (testX13 196) 164 63 proof13_13item4820)
    (span_checked9 (testX13 196) 227 176 proof13_13item4821)))))

theorem low13Level197 : Span9 layer13 197 198 :=
  spanLayer13 197 405 (by decide +kernel)
  (span_join9 (testX13 197) 0 85 405
    (span_join9 (testX13 197) 0 68 85
    (span_join9 (testX13 197) 0 67 68
    (span_checked9 (testX13 197) 0 67 proof13_13item4822)
    (spanXofY13 197 67 137 3336 16677 (by decide +kernel)
  (span_join9 (testY13 197 137) 3336 14336 20013
    (span_join9 (testY13 197 137) 3336 8836 14336
    (span_checked9 (testY13 197 137) 3336 5500 proof13_13item4823)
    (span_checked9 (testY13 197 137) 8836 5500 proof13_13item4824))
    (span_join9 (testY13 197 137) 14336 19836 20013
    (span_checked9 (testY13 197 137) 14336 5500 proof13_13item4825)
    (span_checked9 (testY13 197 137) 19836 177 proof13_13item4826)))))
    (span_join9 (testX13 197) 68 69 85
    (spanXofY13 197 68 139 1723 8613 (by decide +kernel)
  (span_join9 (testY13 197 139) 1723 7223 10336
    (span_checked9 (testY13 197 139) 1723 5500 proof13_13item4827)
    (span_checked9 (testY13 197 139) 7223 3113 proof13_13item4828)))
    (span_join9 (testX13 197) 69 77 85
    (span_checked9 (testX13 197) 69 8 proof13_13item4829)
    (span_checked9 (testX13 197) 77 8 proof13_13item4830))))
    (span_join9 (testX13 197) 85 154 405
    (span_join9 (testX13 197) 85 97 154
    (span_checked9 (testX13 197) 85 12 proof13_13item4831)
    (span_join9 (testX13 197) 97 119 154
    (span_checked9 (testX13 197) 97 22 proof13_13item4832)
    (span_checked9 (testX13 197) 119 35 proof13_13item4833)))
    (span_join9 (testX13 197) 154 208 405
    (span_checked9 (testX13 197) 154 54 proof13_13item4834)
    (span_join9 (testX13 197) 208 321 405
    (span_checked9 (testX13 197) 208 113 proof13_13item4835)
    (span_checked9 (testX13 197) 321 84 proof13_13item4836)))))

theorem low13Level198 : Span9 layer13 198 199 :=
  spanLayer13 198 407 (by decide +kernel)
  (span_join9 (testX13 198) 0 85 407
    (span_join9 (testX13 198) 0 69 85
    (span_join9 (testX13 198) 0 68 69
    (span_checked9 (testX13 198) 0 68 proof13_13item4837)
    (spanXofY13 198 68 139 2082 10409 (by decide +kernel)
  (span_join9 (testY13 198 139) 2082 7582 12491
    (span_checked9 (testY13 198 139) 2082 5500 proof13_13item4838)
    (span_checked9 (testY13 198 139) 7582 4909 proof13_13item4839))))
    (span_join9 (testX13 198) 69 77 85
    (span_checked9 (testX13 198) 69 8 proof13_13item4840)
    (span_checked9 (testX13 198) 77 8 proof13_13item4841)))
    (span_join9 (testX13 198) 85 127 407
    (span_join9 (testX13 198) 85 98 127
    (span_checked9 (testX13 198) 85 13 proof13_13item4842)
    (span_checked9 (testX13 198) 98 29 proof13_13item4843))
    (span_join9 (testX13 198) 127 167 407
    (span_checked9 (testX13 198) 127 40 proof13_13item4844)
    (span_join9 (testX13 198) 167 227 407
    (span_checked9 (testX13 198) 167 60 proof13_13item4845)
    (span_checked9 (testX13 198) 227 180 proof13_13item4846)))))

theorem low13Level199 : Span9 layer13 199 200 :=
  spanLayer13 199 409 (by decide +kernel)
  (span_join9 (testX13 199) 0 80 409
    (span_join9 (testX13 199) 0 68 80
    (span_join9 (testX13 199) 0 67 68
    (span_checked9 (testX13 199) 0 67 proof13_13item4847)
    (spanXofY13 199 67 137 9955 49771 (by decide +kernel)
  (span_join9 (testY13 199 137) 9955 37455 59726
    (span_join9 (testY13 199 137) 9955 20955 37455
    (span_join9 (testY13 199 137) 9955 15455 20955
    (span_checked9 (testY13 199 137) 9955 5500 proof13_13item4848)
    (span_checked9 (testY13 199 137) 15455 5500 proof13_13item4849))
    (span_join9 (testY13 199 137) 20955 26455 37455
    (span_checked9 (testY13 199 137) 20955 5500 proof13_13item4850)
    (span_join9 (testY13 199 137) 26455 31955 37455
    (span_checked9 (testY13 199 137) 26455 5500 proof13_13item4851)
    (span_checked9 (testY13 199 137) 31955 5500 proof13_13item4852))))
    (span_join9 (testY13 199 137) 37455 48455 59726
    (span_join9 (testY13 199 137) 37455 42955 48455
    (span_checked9 (testY13 199 137) 37455 5500 proof13_13item4853)
    (span_checked9 (testY13 199 137) 42955 5500 proof13_13item4854))
    (span_join9 (testY13 199 137) 48455 53955 59726
    (span_checked9 (testY13 199 137) 48455 5500 proof13_13item4855)
    (span_join9 (testY13 199 137) 53955 59455 59726
    (span_checked9 (testY13 199 137) 53955 5500 proof13_13item4856)
    (span_checked9 (testY13 199 137) 59455 271 proof13_13item4857)))))))
    (span_join9 (testX13 199) 68 69 80
    (spanXofY13 199 68 139 2623 13117 (by decide +kernel)
  (span_join9 (testY13 199 139) 2623 8123 15740
    (span_checked9 (testY13 199 139) 2623 5500 proof13_13item4858)
    (span_join9 (testY13 199 139) 8123 13623 15740
    (span_checked9 (testY13 199 139) 8123 5500 proof13_13item4859)
    (span_checked9 (testY13 199 139) 13623 2117 proof13_13item4860))))
    (span_join9 (testX13 199) 69 74 80
    (span_checked9 (testX13 199) 69 5 proof13_13item4861)
    (span_checked9 (testX13 199) 74 6 proof13_13item4862))))
    (span_join9 (testX13 199) 80 133 409
    (span_join9 (testX13 199) 80 89 133
    (span_checked9 (testX13 199) 80 9 proof13_13item4863)
    (span_join9 (testX13 199) 89 110 133
    (span_checked9 (testX13 199) 89 21 proof13_13item4864)
    (span_checked9 (testX13 199) 110 23 proof13_13item4865)))
    (span_join9 (testX13 199) 133 173 409
    (span_checked9 (testX13 199) 133 40 proof13_13item4866)
    (span_join9 (testX13 199) 173 232 409
    (span_checked9 (testX13 199) 173 59 proof13_13item4867)
    (span_checked9 (testX13 199) 232 177 proof13_13item4868)))))

theorem hiLevel13_201 : Span9 highLayer13 201 202 := by
  intro i hl hu
  rw [show i=201 by omega]
  exact hi13_201item0

theorem hiLevel13_202 : Span9 highLayer13 202 203 :=
  spanHigh13 202 415 (by decide +kernel)
  (span_checked9 (testHigh13 202) 0 415 hi13_201item1)

theorem hiLevel13_203 : Span9 highLayer13 203 204 := by
  intro i hl hu
  rw [show i=203 by omega]
  exact hi13_201item2

theorem hiLevel13_204 : Span9 highLayer13 204 205 := by
  intro i hl hu
  rw [show i=204 by omega]
  exact hi13_201item3

theorem hiLevel13_205 : Span9 highLayer13 205 206 := by
  intro i hl hu
  rw [show i=205 by omega]
  exact hi13_201item4

theorem hiLevel13_206 : Span9 highLayer13 206 207 := by
  intro i hl hu
  rw [show i=206 by omega]
  exact hi13_201item5

theorem hiLevel13_207 : Span9 highLayer13 207 208 := by
  intro i hl hu
  rw [show i=207 by omega]
  exact hi13_201item6

theorem hiLevel13_208 : Span9 highLayer13 208 209 := by
  intro i hl hu
  rw [show i=208 by omega]
  exact hi13_201item7

theorem hiLevel13_209 : Span9 highLayer13 209 210 := by
  intro i hl hu
  rw [show i=209 by omega]
  exact hi13_201item8

theorem hiLevel13_210 : Span9 highLayer13 210 211 := by
  intro i hl hu
  rw [show i=210 by omega]
  exact hi13_201item9

theorem hiLevel13_211 : Span9 highLayer13 211 212 := by
  intro i hl hu
  rw [show i=211 by omega]
  exact hi13_201item10

theorem hiLevel13_212 : Span9 highLayer13 212 213 := by
  intro i hl hu
  rw [show i=212 by omega]
  exact hi13_201item11

theorem hiLevel13_213 : Span9 highLayer13 213 214 := by
  intro i hl hu
  rw [show i=213 by omega]
  exact hi13_201item12

theorem hiLevel13_214 : Span9 highLayer13 214 215 := by
  intro i hl hu
  rw [show i=214 by omega]
  exact hi13_201item13

theorem hiLevel13_215 : Span9 highLayer13 215 216 := by
  intro i hl hu
  rw [show i=215 by omega]
  exact hi13_201item14

theorem hiLevel13_216 : Span9 highLayer13 216 217 :=
  spanHigh13 216 444 (by decide +kernel)
  (span_checked9 (testHigh13 216) 0 444 hi13_201item15)

theorem hiLevel13_217 : Span9 highLayer13 217 218 :=
  spanHigh13 217 446 (by decide +kernel)
  (span_join9 (testHigh13 217) 0 113 446
    (span_checked9 (testHigh13 217) 0 113 hi13_201item16)
    (span_checked9 (testHigh13 217) 113 333 hi13_201item17))

theorem hiLevel13_218 : Span9 highLayer13 218 219 := by
  intro i hl hu
  rw [show i=218 by omega]
  exact hi13_201item18

theorem hiLevel13_219 : Span9 highLayer13 219 220 :=
  spanHigh13 219 450 (by decide +kernel)
  (span_checked9 (testHigh13 219) 0 450 hi13_201item19)

theorem hiLevel13_220 : Span9 highLayer13 220 221 := by
  intro i hl hu
  rw [show i=220 by omega]
  exact hi13_201item20

theorem hiLevel13_221 : Span9 highLayer13 221 222 := by
  intro i hl hu
  rw [show i=221 by omega]
  exact hi13_201item21

theorem hiLevel13_222 : Span9 highLayer13 222 223 := by
  intro i hl hu
  rw [show i=222 by omega]
  exact hi13_201item22

theorem hiLevel13_223 : Span9 highLayer13 223 224 := by
  intro i hl hu
  rw [show i=223 by omega]
  exact hi13_201item23

theorem hiLevel13_224 : Span9 highLayer13 224 225 := by
  intro i hl hu
  rw [show i=224 by omega]
  exact hi13_201item24

theorem hiLevel13_225 : Span9 highLayer13 225 226 := by
  intro i hl hu
  rw [show i=225 by omega]
  exact hi13_201item25

theorem hiLevel13_226 : Span9 highLayer13 226 227 := by
  intro i hl hu
  rw [show i=226 by omega]
  exact hi13_201item26

theorem hiLevel13_227 : Span9 highLayer13 227 228 :=
  spanHigh13 227 466 (by decide +kernel)
  (span_checked9 (testHigh13 227) 0 466 hi13_201item27)

theorem hiLevel13_228 : Span9 highLayer13 228 229 :=
  spanHigh13 228 469 (by decide +kernel)
  (span_checked9 (testHigh13 228) 0 469 hi13_201item28)

theorem hiLevel13_229 : Span9 highLayer13 229 230 :=
  spanHigh13 229 471 (by decide +kernel)
  (span_join9 (testHigh13 229) 0 77 471
    (span_checked9 (testHigh13 229) 0 77 hi13_201item29)
    (span_join9 (testHigh13 229) 77 78 471
    (spanHighOfBlock13 229 77 157 5536 (by decide +kernel)
    (span_join9 (yBlock13 229 157) 0 2816 5536
    (span_join9 (yBlock13 229 157) 0 1280 2816
    (span_join9 (yBlock13 229 157) 0 512 1280
    (span_join9 (yBlock13 229 157) 0 256 512
    (span_checked9 (yBlock13 229 157) 0 256 hi13_201item30)
    (span_checked9 (yBlock13 229 157) 256 256 hi13_201item31))
    (span_join9 (yBlock13 229 157) 512 768 1280
    (span_checked9 (yBlock13 229 157) 512 256 hi13_201item32)
    (span_join9 (yBlock13 229 157) 768 1024 1280
    (span_checked9 (yBlock13 229 157) 768 256 hi13_201item33)
    (span_checked9 (yBlock13 229 157) 1024 256 hi13_201item34))))
    (span_join9 (yBlock13 229 157) 1280 2048 2816
    (span_join9 (yBlock13 229 157) 1280 1536 2048
    (span_checked9 (yBlock13 229 157) 1280 256 hi13_201item35)
    (span_join9 (yBlock13 229 157) 1536 1792 2048
    (span_checked9 (yBlock13 229 157) 1536 256 hi13_201item36)
    (span_checked9 (yBlock13 229 157) 1792 256 hi13_201item37)))
    (span_join9 (yBlock13 229 157) 2048 2304 2816
    (span_checked9 (yBlock13 229 157) 2048 256 hi13_201item38)
    (span_join9 (yBlock13 229 157) 2304 2560 2816
    (span_checked9 (yBlock13 229 157) 2304 256 hi13_201item39)
    (span_checked9 (yBlock13 229 157) 2560 256 hi13_201item40)))))
    (span_join9 (yBlock13 229 157) 2816 4096 5536
    (span_join9 (yBlock13 229 157) 2816 3328 4096
    (span_join9 (yBlock13 229 157) 2816 3072 3328
    (span_checked9 (yBlock13 229 157) 2816 256 hi13_201item41)
    (span_checked9 (yBlock13 229 157) 3072 256 hi13_201item42))
    (span_join9 (yBlock13 229 157) 3328 3584 4096
    (span_checked9 (yBlock13 229 157) 3328 256 hi13_201item43)
    (span_join9 (yBlock13 229 157) 3584 3840 4096
    (span_checked9 (yBlock13 229 157) 3584 256 hi13_201item44)
    (span_checked9 (yBlock13 229 157) 3840 256 hi13_201item45))))
    (span_join9 (yBlock13 229 157) 4096 4864 5536
    (span_join9 (yBlock13 229 157) 4096 4352 4864
    (span_checked9 (yBlock13 229 157) 4096 256 hi13_201item46)
    (span_join9 (yBlock13 229 157) 4352 4608 4864
    (span_checked9 (yBlock13 229 157) 4352 256 hi13_201item47)
    (span_checked9 (yBlock13 229 157) 4608 256 hi13_201item48)))
    (span_join9 (yBlock13 229 157) 4864 5120 5536
    (span_checked9 (yBlock13 229 157) 4864 256 hi13_201item49)
    (span_join9 (yBlock13 229 157) 5120 5376 5536
    (span_checked9 (yBlock13 229 157) 5120 256 hi13_201item50)
    (span_checked9 (yBlock13 229 157) 5376 160 hi13_201item51)))))))
    (span_checked9 (testHigh13 229) 78 393 hi13_201item52)))

theorem hiLevel13_230 : Span9 highLayer13 230 231 := by
  intro i hl hu
  rw [show i=230 by omega]
  exact hi13_201item53

theorem hiLevel13_231 : Span9 highLayer13 231 232 := by
  intro i hl hu
  rw [show i=231 by omega]
  exact hi13_201item54

theorem hiLevel13_232 : Span9 highLayer13 232 233 := by
  intro i hl hu
  rw [show i=232 by omega]
  exact hi13_201item55

theorem hiLevel13_233 : Span9 highLayer13 233 234 := by
  intro i hl hu
  rw [show i=233 by omega]
  exact hi13_201item56

theorem hiLevel13_234 : Span9 highLayer13 234 235 := by
  intro i hl hu
  rw [show i=234 by omega]
  exact hi13_201item57

theorem hiLevel13_235 : Span9 highLayer13 235 236 := by
  intro i hl hu
  rw [show i=235 by omega]
  exact hi13_201item58

theorem hiLevel13_236 : Span9 highLayer13 236 237 :=
  spanHigh13 236 485 (by decide +kernel)
  (span_checked9 (testHigh13 236) 0 485 hi13_201item59)

theorem hiLevel13_237 : Span9 highLayer13 237 238 :=
  spanHigh13 237 487 (by decide +kernel)
  (span_checked9 (testHigh13 237) 0 487 hi13_201item60)

theorem hiLevel13_238 : Span9 highLayer13 238 239 := by
  intro i hl hu
  rw [show i=238 by omega]
  exact hi13_201item61

theorem hiLevel13_239 : Span9 highLayer13 239 240 := by
  intro i hl hu
  rw [show i=239 by omega]
  exact hi13_201item62

theorem hiLevel13_240 : Span9 highLayer13 240 241 := by
  intro i hl hu
  rw [show i=240 by omega]
  exact hi13_201item63

theorem hiLevel13_241 : Span9 highLayer13 241 242 := by
  intro i hl hu
  rw [show i=241 by omega]
  exact hi13_201item64

theorem hiLevel13_242 : Span9 highLayer13 242 243 :=
  spanHigh13 242 497 (by decide +kernel)
  (span_checked9 (testHigh13 242) 0 497 hi13_201item65)

theorem hiLevel13_243 : Span9 highLayer13 243 244 :=
  spanHigh13 243 499 (by decide +kernel)
  (span_join9 (testHigh13 243) 0 383 499
    (span_checked9 (testHigh13 243) 0 383 hi13_201item66)
    (span_checked9 (testHigh13 243) 383 116 hi13_201item67))

theorem hiLevel13_244 : Span9 highLayer13 244 245 := by
  intro i hl hu
  rw [show i=244 by omega]
  exact hi13_201item68

theorem hiLevel13_245 : Span9 highLayer13 245 246 := by
  intro i hl hu
  rw [show i=245 by omega]
  exact hi13_201item69

theorem hiLevel13_246 : Span9 highLayer13 246 247 := by
  intro i hl hu
  rw [show i=246 by omega]
  exact hi13_201item70

theorem hiLevel13_247 : Span9 highLayer13 247 248 := by
  intro i hl hu
  rw [show i=247 by omega]
  exact hi13_201item71

theorem hiLevel13_248 : Span9 highLayer13 248 249 := by
  intro i hl hu
  rw [show i=248 by omega]
  exact hi13_201item72

theorem hiLevel13_249 : Span9 highLayer13 249 250 := by
  intro i hl hu
  rw [show i=249 by omega]
  exact hi13_201item73

theorem hiLevel13_250 : Span9 highLayer13 250 251 := by
  intro i hl hu
  rw [show i=250 by omega]
  exact hi13_201item74

theorem hiLevel13_251 : Span9 highLayer13 251 252 := by
  intro i hl hu
  rw [show i=251 by omega]
  exact hi13_201item75

theorem hiLevel13_252 : Span9 highLayer13 252 253 :=
  spanHigh13 252 518 (by decide +kernel)
  (span_join9 (testHigh13 252) 0 89 518
    (span_checked9 (testHigh13 252) 0 89 hi13_201item76)
    (span_checked9 (testHigh13 252) 89 429 hi13_201item77))

theorem hiLevel13_253 : Span9 highLayer13 253 254 := by
  intro i hl hu
  rw [show i=253 by omega]
  exact hi13_201item78

theorem hiLevel13_254 : Span9 highLayer13 254 255 := by
  intro i hl hu
  rw [show i=254 by omega]
  exact hi13_201item79

theorem hiLevel13_255 : Span9 highLayer13 255 256 := by
  intro i hl hu
  rw [show i=255 by omega]
  exact hi13_201item80

theorem hiLevel13_256 : Span9 highLayer13 256 257 := by
  intro i hl hu
  rw [show i=256 by omega]
  exact hi13_201item81

theorem hiLevel13_257 : Span9 highLayer13 257 258 := by
  intro i hl hu
  rw [show i=257 by omega]
  exact hi13_201item82

theorem hiLevel13_258 : Span9 highLayer13 258 259 := by
  intro i hl hu
  rw [show i=258 by omega]
  exact hi13_201item83

theorem hiLevel13_259 : Span9 highLayer13 259 260 := by
  intro i hl hu
  rw [show i=259 by omega]
  exact hi13_201item84

theorem hiLevel13_260 : Span9 highLayer13 260 261 := by
  intro i hl hu
  rw [show i=260 by omega]
  exact hi13_201item85

theorem hiLevel13_261 : Span9 highLayer13 261 262 :=
  spanHigh13 261 536 (by decide +kernel)
  (span_join9 (testHigh13 261) 0 88 536
    (span_checked9 (testHigh13 261) 0 88 hi13_201item86)
    (span_join9 (testHigh13 261) 88 89 536
    (spanHighOfBlock13 261 88 179 5005 (by decide +kernel)
    (span_join9 (yBlock13 261 179) 0 2560 5005
    (span_join9 (yBlock13 261 179) 0 1280 2560
    (span_join9 (yBlock13 261 179) 0 512 1280
    (span_join9 (yBlock13 261 179) 0 256 512
    (span_checked9 (yBlock13 261 179) 0 256 hi13_201item87)
    (span_checked9 (yBlock13 261 179) 256 256 hi13_201item88))
    (span_join9 (yBlock13 261 179) 512 768 1280
    (span_checked9 (yBlock13 261 179) 512 256 hi13_201item89)
    (span_join9 (yBlock13 261 179) 768 1024 1280
    (span_checked9 (yBlock13 261 179) 768 256 hi13_201item90)
    (span_checked9 (yBlock13 261 179) 1024 256 hi13_201item91))))
    (span_join9 (yBlock13 261 179) 1280 1792 2560
    (span_join9 (yBlock13 261 179) 1280 1536 1792
    (span_checked9 (yBlock13 261 179) 1280 256 hi13_201item92)
    (span_checked9 (yBlock13 261 179) 1536 256 hi13_201item93))
    (span_join9 (yBlock13 261 179) 1792 2048 2560
    (span_checked9 (yBlock13 261 179) 1792 256 hi13_201item94)
    (span_join9 (yBlock13 261 179) 2048 2304 2560
    (span_checked9 (yBlock13 261 179) 2048 256 hi13_201item95)
    (span_checked9 (yBlock13 261 179) 2304 256 hi13_201item96)))))
    (span_join9 (yBlock13 261 179) 2560 3840 5005
    (span_join9 (yBlock13 261 179) 2560 3072 3840
    (span_join9 (yBlock13 261 179) 2560 2816 3072
    (span_checked9 (yBlock13 261 179) 2560 256 hi13_201item97)
    (span_checked9 (yBlock13 261 179) 2816 256 hi13_201item98))
    (span_join9 (yBlock13 261 179) 3072 3328 3840
    (span_checked9 (yBlock13 261 179) 3072 256 hi13_201item99)
    (span_join9 (yBlock13 261 179) 3328 3584 3840
    (span_checked9 (yBlock13 261 179) 3328 256 hi13_201item100)
    (span_checked9 (yBlock13 261 179) 3584 256 hi13_201item101))))
    (span_join9 (yBlock13 261 179) 3840 4352 5005
    (span_join9 (yBlock13 261 179) 3840 4096 4352
    (span_checked9 (yBlock13 261 179) 3840 256 hi13_201item102)
    (span_checked9 (yBlock13 261 179) 4096 256 hi13_201item103))
    (span_join9 (yBlock13 261 179) 4352 4608 5005
    (span_checked9 (yBlock13 261 179) 4352 256 hi13_201item104)
    (span_join9 (yBlock13 261 179) 4608 4864 5005
    (span_checked9 (yBlock13 261 179) 4608 256 hi13_201item105)
    (span_checked9 (yBlock13 261 179) 4864 141 hi13_201item106)))))))
    (span_checked9 (testHigh13 261) 89 447 hi13_201item107)))

theorem hiLevel13_262 : Span9 highLayer13 262 263 := by
  intro i hl hu
  rw [show i=262 by omega]
  exact hi13_201item108

theorem hiLevel13_263 : Span9 highLayer13 263 264 := by
  intro i hl hu
  rw [show i=263 by omega]
  exact hi13_201item109

theorem hiLevel13_264 : Span9 highLayer13 264 265 :=
  spanHigh13 264 543 (by decide +kernel)
  (span_join9 (testHigh13 264) 0 89 543
    (span_checked9 (testHigh13 264) 0 89 hi13_201item110)
    (span_join9 (testHigh13 264) 89 90 543
    (spanHighOfBlock13 264 89 181 7372 (by decide +kernel)
    (span_join9 (yBlock13 264 181) 0 3584 7372
    (span_join9 (yBlock13 264 181) 0 1792 3584
    (span_join9 (yBlock13 264 181) 0 768 1792
    (span_join9 (yBlock13 264 181) 0 256 768
    (span_checked9 (yBlock13 264 181) 0 256 hi13_201item111)
    (span_join9 (yBlock13 264 181) 256 512 768
    (span_checked9 (yBlock13 264 181) 256 256 hi13_201item112)
    (span_checked9 (yBlock13 264 181) 512 256 hi13_201item113)))
    (span_join9 (yBlock13 264 181) 768 1280 1792
    (span_join9 (yBlock13 264 181) 768 1024 1280
    (span_checked9 (yBlock13 264 181) 768 256 hi13_201item114)
    (span_checked9 (yBlock13 264 181) 1024 256 hi13_201item115))
    (span_join9 (yBlock13 264 181) 1280 1536 1792
    (span_checked9 (yBlock13 264 181) 1280 256 hi13_201item116)
    (span_checked9 (yBlock13 264 181) 1536 256 hi13_201item117))))
    (span_join9 (yBlock13 264 181) 1792 2560 3584
    (span_join9 (yBlock13 264 181) 1792 2048 2560
    (span_checked9 (yBlock13 264 181) 1792 256 hi13_201item118)
    (span_join9 (yBlock13 264 181) 2048 2304 2560
    (span_checked9 (yBlock13 264 181) 2048 256 hi13_201item119)
    (span_checked9 (yBlock13 264 181) 2304 256 hi13_201item120)))
    (span_join9 (yBlock13 264 181) 2560 3072 3584
    (span_join9 (yBlock13 264 181) 2560 2816 3072
    (span_checked9 (yBlock13 264 181) 2560 256 hi13_201item121)
    (span_checked9 (yBlock13 264 181) 2816 256 hi13_201item122))
    (span_join9 (yBlock13 264 181) 3072 3328 3584
    (span_checked9 (yBlock13 264 181) 3072 256 hi13_201item123)
    (span_checked9 (yBlock13 264 181) 3328 256 hi13_201item124)))))
    (span_join9 (yBlock13 264 181) 3584 5376 7372
    (span_join9 (yBlock13 264 181) 3584 4352 5376
    (span_join9 (yBlock13 264 181) 3584 3840 4352
    (span_checked9 (yBlock13 264 181) 3584 256 hi13_201item125)
    (span_join9 (yBlock13 264 181) 3840 4096 4352
    (span_checked9 (yBlock13 264 181) 3840 256 hi13_201item126)
    (span_checked9 (yBlock13 264 181) 4096 256 hi13_201item127)))
    (span_join9 (yBlock13 264 181) 4352 4864 5376
    (span_join9 (yBlock13 264 181) 4352 4608 4864
    (span_checked9 (yBlock13 264 181) 4352 256 hi13_201item128)
    (span_checked9 (yBlock13 264 181) 4608 256 hi13_201item129))
    (span_join9 (yBlock13 264 181) 4864 5120 5376
    (span_checked9 (yBlock13 264 181) 4864 256 hi13_201item130)
    (span_checked9 (yBlock13 264 181) 5120 256 hi13_201item131))))
    (span_join9 (yBlock13 264 181) 5376 6400 7372
    (span_join9 (yBlock13 264 181) 5376 5888 6400
    (span_join9 (yBlock13 264 181) 5376 5632 5888
    (span_checked9 (yBlock13 264 181) 5376 256 hi13_201item132)
    (span_checked9 (yBlock13 264 181) 5632 256 hi13_201item133))
    (span_join9 (yBlock13 264 181) 5888 6144 6400
    (span_checked9 (yBlock13 264 181) 5888 256 hi13_201item134)
    (span_checked9 (yBlock13 264 181) 6144 256 hi13_201item135)))
    (span_join9 (yBlock13 264 181) 6400 6912 7372
    (span_join9 (yBlock13 264 181) 6400 6656 6912
    (span_checked9 (yBlock13 264 181) 6400 256 hi13_201item136)
    (span_checked9 (yBlock13 264 181) 6656 256 hi13_201item137))
    (span_join9 (yBlock13 264 181) 6912 7168 7372
    (span_checked9 (yBlock13 264 181) 6912 256 hi13_201item138)
    (span_checked9 (yBlock13 264 181) 7168 204 hi13_201item139)))))))
    (span_checked9 (testHigh13 264) 90 453 hi13_201item140)))

theorem hiLevel13_265 : Span9 highLayer13 265 266 := by
  intro i hl hu
  rw [show i=265 by omega]
  exact hi13_201item141

theorem hiLevel13_266 : Span9 highLayer13 266 267 := by
  intro i hl hu
  rw [show i=266 by omega]
  exact hi13_201item142

theorem hiLevel13_267 : Span9 highLayer13 267 268 := by
  intro i hl hu
  rw [show i=267 by omega]
  exact hi13_201item143

theorem hiLevel13_268 : Span9 highLayer13 268 269 := by
  intro i hl hu
  rw [show i=268 by omega]
  exact hi13_201item144

theorem hiLevel13_269 : Span9 highLayer13 269 270 := by
  intro i hl hu
  rw [show i=269 by omega]
  exact hi13_201item145

theorem hiLevel13_270 : Span9 highLayer13 270 271 := by
  intro i hl hu
  rw [show i=270 by omega]
  exact hi13_201item146

theorem hiLevel13_271 : Span9 highLayer13 271 272 := by
  intro i hl hu
  rw [show i=271 by omega]
  exact hi13_201item147

theorem hiLevel13_272 : Span9 highLayer13 272 273 := by
  intro i hl hu
  rw [show i=272 by omega]
  exact hi13_201item148

theorem hiLevel13_273 : Span9 highLayer13 273 274 := by
  intro i hl hu
  rw [show i=273 by omega]
  exact hi13_201item149

theorem hiLevel13_274 : Span9 highLayer13 274 275 := by
  intro i hl hu
  rw [show i=274 by omega]
  exact hi13_201item150

theorem hiLevel13_275 : Span9 highLayer13 275 276 := by
  intro i hl hu
  rw [show i=275 by omega]
  exact hi13_201item151

theorem hiLevel13_276 : Span9 highLayer13 276 277 := by
  intro i hl hu
  rw [show i=276 by omega]
  exact hi13_276item0

theorem hiLevel13_277 : Span9 highLayer13 277 278 := by
  intro i hl hu
  rw [show i=277 by omega]
  exact hi13_276item1

theorem hiLevel13_278 : Span9 highLayer13 278 279 :=
  spanHigh13 278 571 (by decide +kernel)
  (span_checked9 (testHigh13 278) 0 571 hi13_276item2)

theorem hiLevel13_279 : Span9 highLayer13 279 280 := by
  intro i hl hu
  rw [show i=279 by omega]
  exact hi13_276item3

theorem hiLevel13_280 : Span9 highLayer13 280 281 := by
  intro i hl hu
  rw [show i=280 by omega]
  exact hi13_276item4

theorem hiLevel13_281 : Span9 highLayer13 281 282 :=
  spanHigh13 281 578 (by decide +kernel)
  (span_checked9 (testHigh13 281) 0 578 hi13_276item5)

theorem hiLevel13_282 : Span9 highLayer13 282 283 := by
  intro i hl hu
  rw [show i=282 by omega]
  exact hi13_276item6

theorem hiLevel13_283 : Span9 highLayer13 283 284 := by
  intro i hl hu
  rw [show i=283 by omega]
  exact hi13_276item7

theorem hiLevel13_284 : Span9 highLayer13 284 285 := by
  intro i hl hu
  rw [show i=284 by omega]
  exact hi13_276item8

theorem hiLevel13_285 : Span9 highLayer13 285 286 := by
  intro i hl hu
  rw [show i=285 by omega]
  exact hi13_276item9

theorem hiLevel13_286 : Span9 highLayer13 286 287 := by
  intro i hl hu
  rw [show i=286 by omega]
  exact hi13_276item10

theorem hiLevel13_287 : Span9 highLayer13 287 288 := by
  intro i hl hu
  rw [show i=287 by omega]
  exact hi13_276item11

theorem hiLevel13_288 : Span9 highLayer13 288 289 := by
  intro i hl hu
  rw [show i=288 by omega]
  exact hi13_276item12

theorem hiLevel13_289 : Span9 highLayer13 289 290 := by
  intro i hl hu
  rw [show i=289 by omega]
  exact hi13_276item13

theorem hiLevel13_290 : Span9 highLayer13 290 291 := by
  intro i hl hu
  rw [show i=290 by omega]
  exact hi13_276item14

theorem hiLevel13_291 : Span9 highLayer13 291 292 := by
  intro i hl hu
  rw [show i=291 by omega]
  exact hi13_276item15

theorem hiLevel13_292 : Span9 highLayer13 292 293 := by
  intro i hl hu
  rw [show i=292 by omega]
  exact hi13_276item16

theorem hiLevel13_293 : Span9 highLayer13 293 294 := by
  intro i hl hu
  rw [show i=293 by omega]
  exact hi13_276item17

theorem hiLevel13_294 : Span9 highLayer13 294 295 := by
  intro i hl hu
  rw [show i=294 by omega]
  exact hi13_276item18

theorem hiLevel13_295 : Span9 highLayer13 295 296 := by
  intro i hl hu
  rw [show i=295 by omega]
  exact hi13_276item19

theorem hiLevel13_296 : Span9 highLayer13 296 297 := by
  intro i hl hu
  rw [show i=296 by omega]
  exact hi13_276item20

theorem hiLevel13_297 : Span9 highLayer13 297 298 := by
  intro i hl hu
  rw [show i=297 by omega]
  exact hi13_276item21

theorem hiLevel13_298 : Span9 highLayer13 298 299 := by
  intro i hl hu
  rw [show i=298 by omega]
  exact hi13_276item22

theorem hiLevel13_299 : Span9 highLayer13 299 300 := by
  intro i hl hu
  rw [show i=299 by omega]
  exact hi13_276item23

theorem hiLevel13_300 : Span9 highLayer13 300 301 := by
  intro i hl hu
  rw [show i=300 by omega]
  exact hi13_276item24

theorem hiLevel13_301 : Span9 highLayer13 301 302 := by
  intro i hl hu
  rw [show i=301 by omega]
  exact hi13_276item25

theorem hiLevel13_302 : Span9 highLayer13 302 303 := by
  intro i hl hu
  rw [show i=302 by omega]
  exact hi13_276item26

theorem hiLevel13_303 : Span9 highLayer13 303 304 := by
  intro i hl hu
  rw [show i=303 by omega]
  exact hi13_276item27

theorem hiLevel13_304 : Span9 highLayer13 304 305 := by
  intro i hl hu
  rw [show i=304 by omega]
  exact hi13_276item28

theorem hiLevel13_305 : Span9 highLayer13 305 306 := by
  intro i hl hu
  rw [show i=305 by omega]
  exact hi13_276item29

theorem hiLevel13_306 : Span9 highLayer13 306 307 := by
  intro i hl hu
  rw [show i=306 by omega]
  exact hi13_276item30

theorem hiLevel13_307 : Span9 highLayer13 307 308 := by
  intro i hl hu
  rw [show i=307 by omega]
  exact hi13_276item31

theorem hiLevel13_308 : Span9 highLayer13 308 309 := by
  intro i hl hu
  rw [show i=308 by omega]
  exact hi13_276item32

theorem hiLevel13_309 : Span9 highLayer13 309 310 := by
  intro i hl hu
  rw [show i=309 by omega]
  exact hi13_276item33

theorem hiLevel13_310 : Span9 highLayer13 310 311 := by
  intro i hl hu
  rw [show i=310 by omega]
  exact hi13_276item34

theorem hiLevel13_311 : Span9 highLayer13 311 312 := by
  intro i hl hu
  rw [show i=311 by omega]
  exact hi13_276item35

theorem hiLevel13_312 : Span9 highLayer13 312 313 := by
  intro i hl hu
  rw [show i=312 by omega]
  exact hi13_276item36

theorem hiLevel13_313 : Span9 highLayer13 313 314 := by
  intro i hl hu
  rw [show i=313 by omega]
  exact hi13_276item37

theorem hiLevel13_314 : Span9 highLayer13 314 315 := by
  intro i hl hu
  rw [show i=314 by omega]
  exact hi13_276item38

theorem hiLevel13_315 : Span9 highLayer13 315 316 := by
  intro i hl hu
  rw [show i=315 by omega]
  exact hi13_276item39

theorem hiLevel13_316 : Span9 highLayer13 316 317 := by
  intro i hl hu
  rw [show i=316 by omega]
  exact hi13_276item40

theorem hiLevel13_317 : Span9 highLayer13 317 318 := by
  intro i hl hu
  rw [show i=317 by omega]
  exact hi13_276item41

theorem hiLevel13_318 : Span9 highLayer13 318 319 := by
  intro i hl hu
  rw [show i=318 by omega]
  exact hi13_276item42

theorem hiLevel13_319 : Span9 highLayer13 319 320 := by
  intro i hl hu
  rw [show i=319 by omega]
  exact hi13_276item43

theorem hiLevel13_320 : Span9 highLayer13 320 321 := by
  intro i hl hu
  rw [show i=320 by omega]
  exact hi13_276item44

theorem hiLevel13_321 : Span9 highLayer13 321 322 := by
  intro i hl hu
  rw [show i=321 by omega]
  exact hi13_276item45

theorem hiLevel13_322 : Span9 highLayer13 322 323 := by
  intro i hl hu
  rw [show i=322 by omega]
  exact hi13_276item46

theorem hiLevel13_323 : Span9 highLayer13 323 324 := by
  intro i hl hu
  rw [show i=323 by omega]
  exact hi13_276item47

theorem hiLevel13_324 : Span9 highLayer13 324 325 := by
  intro i hl hu
  rw [show i=324 by omega]
  exact hi13_276item48

theorem hiLevel13_325 : Span9 highLayer13 325 326 := by
  intro i hl hu
  rw [show i=325 by omega]
  exact hi13_276item49

theorem hiLevel13_326 : Span9 highLayer13 326 327 := by
  intro i hl hu
  rw [show i=326 by omega]
  exact hi13_276item50

theorem hiLevel13_327 : Span9 highLayer13 327 328 := by
  intro i hl hu
  rw [show i=327 by omega]
  exact hi13_276item51

theorem hiLevel13_328 : Span9 highLayer13 328 329 := by
  intro i hl hu
  rw [show i=328 by omega]
  exact hi13_276item52

theorem hiLevel13_329 : Span9 highLayer13 329 330 := by
  intro i hl hu
  rw [show i=329 by omega]
  exact hi13_276item53

theorem hiLevel13_330 : Span9 highLayer13 330 331 := by
  intro i hl hu
  rw [show i=330 by omega]
  exact hi13_276item54

theorem hiLevel13_331 : Span9 highLayer13 331 332 := by
  intro i hl hu
  rw [show i=331 by omega]
  exact hi13_276item55

theorem hiLevel13_332 : Span9 highLayer13 332 333 := by
  intro i hl hu
  rw [show i=332 by omega]
  exact hi13_276item56

theorem hiLevel13_333 : Span9 highLayer13 333 334 := by
  intro i hl hu
  rw [show i=333 by omega]
  exact hi13_276item57

theorem hiLevel13_334 : Span9 highLayer13 334 335 := by
  intro i hl hu
  rw [show i=334 by omega]
  exact hi13_276item58

theorem hiLevel13_335 : Span9 highLayer13 335 336 := by
  intro i hl hu
  rw [show i=335 by omega]
  exact hi13_276item59

theorem hiLevel13_336 : Span9 highLayer13 336 337 := by
  intro i hl hu
  rw [show i=336 by omega]
  exact hi13_276item60

theorem hiLevel13_337 : Span9 highLayer13 337 338 := by
  intro i hl hu
  rw [show i=337 by omega]
  exact hi13_276item61

theorem hiLevel13_338 : Span9 highLayer13 338 339 := by
  intro i hl hu
  rw [show i=338 by omega]
  exact hi13_276item62

theorem hiLevel13_339 : Span9 highLayer13 339 340 := by
  intro i hl hu
  rw [show i=339 by omega]
  exact hi13_276item63

theorem hiLevel13_340 : Span9 highLayer13 340 341 := by
  intro i hl hu
  rw [show i=340 by omega]
  exact hi13_276item64

theorem hiLevel13_341 : Span9 highLayer13 341 342 := by
  intro i hl hu
  rw [show i=341 by omega]
  exact hi13_276item65

theorem hiLevel13_342 : Span9 highLayer13 342 343 := by
  intro i hl hu
  rw [show i=342 by omega]
  exact hi13_276item66

theorem hiLevel13_343 : Span9 highLayer13 343 344 := by
  intro i hl hu
  rw [show i=343 by omega]
  exact hi13_276item67

theorem hiLevel13_344 : Span9 highLayer13 344 345 := by
  intro i hl hu
  rw [show i=344 by omega]
  exact hi13_276item68

theorem hiLevel13_345 : Span9 highLayer13 345 346 := by
  intro i hl hu
  rw [show i=345 by omega]
  exact hi13_276item69

theorem hiLevel13_346 : Span9 highLayer13 346 347 := by
  intro i hl hu
  rw [show i=346 by omega]
  exact hi13_276item70

theorem hiLevel13_347 : Span9 highLayer13 347 348 := by
  intro i hl hu
  rw [show i=347 by omega]
  exact hi13_276item71

theorem hiLevel13_348 : Span9 highLayer13 348 349 := by
  intro i hl hu
  rw [show i=348 by omega]
  exact hi13_276item72

theorem hiLevel13_349 : Span9 highLayer13 349 350 := by
  intro i hl hu
  rw [show i=349 by omega]
  exact hi13_276item73

theorem hiLevel13_350 : Span9 highLayer13 350 351 := by
  intro i hl hu
  rw [show i=350 by omega]
  exact hi13_276item74

theorem hiLevel13_351 : Span9 highLayer13 351 352 := by
  intro i hl hu
  rw [show i=351 by omega]
  exact hi13_276item75

theorem hiLevel13_352 : Span9 highLayer13 352 353 := by
  intro i hl hu
  rw [show i=352 by omega]
  exact hi13_276item76

theorem hiLevel13_353 : Span9 highLayer13 353 354 := by
  intro i hl hu
  rw [show i=353 by omega]
  exact hi13_276item77

theorem hiLevel13_354 : Span9 highLayer13 354 355 := by
  intro i hl hu
  rw [show i=354 by omega]
  exact hi13_276item78

theorem hiLevel13_355 : Span9 highLayer13 355 356 := by
  intro i hl hu
  rw [show i=355 by omega]
  exact hi13_276item79

theorem hiLevel13_356 : Span9 highLayer13 356 357 := by
  intro i hl hu
  rw [show i=356 by omega]
  exact hi13_276item80

theorem hiLevel13_357 : Span9 highLayer13 357 358 := by
  intro i hl hu
  rw [show i=357 by omega]
  exact hi13_276item81

theorem hiLevel13_358 : Span9 highLayer13 358 359 := by
  intro i hl hu
  rw [show i=358 by omega]
  exact hi13_276item82

theorem hiLevel13_359 : Span9 highLayer13 359 360 := by
  intro i hl hu
  rw [show i=359 by omega]
  exact hi13_276item83

theorem hiLevel13_360 : Span9 highLayer13 360 361 := by
  intro i hl hu
  rw [show i=360 by omega]
  exact hi13_276item84

theorem hiLevel13_361 : Span9 highLayer13 361 362 := by
  intro i hl hu
  rw [show i=361 by omega]
  exact hi13_276item85

theorem hiLevel13_362 : Span9 highLayer13 362 363 := by
  intro i hl hu
  rw [show i=362 by omega]
  exact hi13_276item86

theorem hiLevel13_363 : Span9 highLayer13 363 364 := by
  intro i hl hu
  rw [show i=363 by omega]
  exact hi13_276item87

theorem hiLevel13_364 : Span9 highLayer13 364 365 := by
  intro i hl hu
  rw [show i=364 by omega]
  exact hi13_276item88

theorem hiLevel13_365 : Span9 highLayer13 365 366 := by
  intro i hl hu
  rw [show i=365 by omega]
  exact hi13_276item89

theorem hiLevel13_366 : Span9 highLayer13 366 367 := by
  intro i hl hu
  rw [show i=366 by omega]
  exact hi13_366item0

theorem hiLevel13_367 : Span9 highLayer13 367 368 := by
  intro i hl hu
  rw [show i=367 by omega]
  exact hi13_366item1

theorem hiLevel13_368 : Span9 highLayer13 368 369 := by
  intro i hl hu
  rw [show i=368 by omega]
  exact hi13_366item2

theorem hiLevel13_369 : Span9 highLayer13 369 370 := by
  intro i hl hu
  rw [show i=369 by omega]
  exact hi13_366item3

theorem hiLevel13_370 : Span9 highLayer13 370 371 := by
  intro i hl hu
  rw [show i=370 by omega]
  exact hi13_366item4

theorem hiLevel13_371 : Span9 highLayer13 371 372 := by
  intro i hl hu
  rw [show i=371 by omega]
  exact hi13_366item5

theorem hiLevel13_372 : Span9 highLayer13 372 373 := by
  intro i hl hu
  rw [show i=372 by omega]
  exact hi13_366item6

theorem hiLevel13_373 : Span9 highLayer13 373 374 := by
  intro i hl hu
  rw [show i=373 by omega]
  exact hi13_366item7

theorem hiLevel13_374 : Span9 highLayer13 374 375 := by
  intro i hl hu
  rw [show i=374 by omega]
  exact hi13_366item8

theorem hiLevel13_375 : Span9 highLayer13 375 376 := by
  intro i hl hu
  rw [show i=375 by omega]
  exact hi13_366item9

theorem hiLevel13_376 : Span9 highLayer13 376 377 := by
  intro i hl hu
  rw [show i=376 by omega]
  exact hi13_366item10

theorem hiLevel13_377 : Span9 highLayer13 377 378 := by
  intro i hl hu
  rw [show i=377 by omega]
  exact hi13_366item11

theorem hiLevel13_378 : Span9 highLayer13 378 379 := by
  intro i hl hu
  rw [show i=378 by omega]
  exact hi13_366item12

theorem hiLevel13_379 : Span9 highLayer13 379 380 := by
  intro i hl hu
  rw [show i=379 by omega]
  exact hi13_366item13

theorem hiLevel13_380 : Span9 highLayer13 380 381 := by
  intro i hl hu
  rw [show i=380 by omega]
  exact hi13_366item14

theorem hiLevel13_381 : Span9 highLayer13 381 382 := by
  intro i hl hu
  rw [show i=381 by omega]
  exact hi13_366item15

theorem hiLevel13_382 : Span9 highLayer13 382 383 := by
  intro i hl hu
  rw [show i=382 by omega]
  exact hi13_366item16

theorem hiLevel13_383 : Span9 highLayer13 383 384 := by
  intro i hl hu
  rw [show i=383 by omega]
  exact hi13_366item17

theorem hiLevel13_384 : Span9 highLayer13 384 385 := by
  intro i hl hu
  rw [show i=384 by omega]
  exact hi13_366item18

theorem hiLevel13_385 : Span9 highLayer13 385 386 := by
  intro i hl hu
  rw [show i=385 by omega]
  exact hi13_366item19

theorem hiLevel13_386 : Span9 highLayer13 386 387 := by
  intro i hl hu
  rw [show i=386 by omega]
  exact hi13_366item20

theorem hiLevel13_387 : Span9 highLayer13 387 388 := by
  intro i hl hu
  rw [show i=387 by omega]
  exact hi13_366item21

theorem hiLevel13_388 : Span9 highLayer13 388 389 := by
  intro i hl hu
  rw [show i=388 by omega]
  exact hi13_366item22

theorem hiLevel13_389 : Span9 highLayer13 389 390 := by
  intro i hl hu
  rw [show i=389 by omega]
  exact hi13_366item23

theorem hiLevel13_390 : Span9 highLayer13 390 391 := by
  intro i hl hu
  rw [show i=390 by omega]
  exact hi13_366item24

theorem hiLevel13_391 : Span9 highLayer13 391 392 := by
  intro i hl hu
  rw [show i=391 by omega]
  exact hi13_366item25

theorem hiLevel13_392 : Span9 highLayer13 392 393 := by
  intro i hl hu
  rw [show i=392 by omega]
  exact hi13_366item26

theorem hiLevel13_393 : Span9 highLayer13 393 394 := by
  intro i hl hu
  rw [show i=393 by omega]
  exact hi13_366item27

theorem hiLevel13_394 : Span9 highLayer13 394 395 := by
  intro i hl hu
  rw [show i=394 by omega]
  exact hi13_366item28

theorem hiLevel13_395 : Span9 highLayer13 395 396 := by
  intro i hl hu
  rw [show i=395 by omega]
  exact hi13_366item29

theorem hiLevel13_396 : Span9 highLayer13 396 397 := by
  intro i hl hu
  rw [show i=396 by omega]
  exact hi13_366item30

theorem hiLevel13_397 : Span9 highLayer13 397 398 := by
  intro i hl hu
  rw [show i=397 by omega]
  exact hi13_366item31

theorem hiLevel13_398 : Span9 highLayer13 398 399 := by
  intro i hl hu
  rw [show i=398 by omega]
  exact hi13_366item32

theorem hiLevel13_399 : Span9 highLayer13 399 400 := by
  intro i hl hu
  rw [show i=399 by omega]
  exact hi13_366item33

theorem hiLevel13_400 : Span9 highLayer13 400 401 := by
  intro i hl hu
  rw [show i=400 by omega]
  exact hi13_366item34

theorem hiLevel13_401 : Span9 highLayer13 401 402 := by
  intro i hl hu
  rw [show i=401 by omega]
  exact hi13_366item35

theorem hiLevel13_402 : Span9 highLayer13 402 403 := by
  intro i hl hu
  rw [show i=402 by omega]
  exact hi13_366item36

theorem hiLevel13_403 : Span9 highLayer13 403 404 := by
  intro i hl hu
  rw [show i=403 by omega]
  exact hi13_366item37

theorem hiLevel13_404 : Span9 highLayer13 404 405 := by
  intro i hl hu
  rw [show i=404 by omega]
  exact hi13_366item38

theorem hiLevel13_405 : Span9 highLayer13 405 406 := by
  intro i hl hu
  rw [show i=405 by omega]
  exact hi13_366item39

theorem hiLevel13_406 : Span9 highLayer13 406 407 := by
  intro i hl hu
  rw [show i=406 by omega]
  exact hi13_366item40

theorem hiLevel13_407 : Span9 highLayer13 407 408 := by
  intro i hl hu
  rw [show i=407 by omega]
  exact hi13_366item41

theorem hiLevel13_408 : Span9 highLayer13 408 409 := by
  intro i hl hu
  rw [show i=408 by omega]
  exact hi13_366item42

theorem hiLevel13_409 : Span9 highLayer13 409 410 := by
  intro i hl hu
  rw [show i=409 by omega]
  exact hi13_366item43

theorem hiLevel13_410 : Span9 highLayer13 410 411 := by
  intro i hl hu
  rw [show i=410 by omega]
  exact hi13_366item44

theorem hiLevel13_411 : Span9 highLayer13 411 412 := by
  intro i hl hu
  rw [show i=411 by omega]
  exact hi13_366item45

theorem hiLevel13_412 : Span9 highLayer13 412 413 := by
  intro i hl hu
  rw [show i=412 by omega]
  exact hi13_366item46

theorem hiLevel13_413 : Span9 highLayer13 413 414 := by
  intro i hl hu
  rw [show i=413 by omega]
  exact hi13_366item47

theorem hiLevel13_414 : Span9 highLayer13 414 415 := by
  intro i hl hu
  rw [show i=414 by omega]
  exact hi13_366item48

theorem hiLevel13_415 : Span9 highLayer13 415 416 := by
  intro i hl hu
  rw [show i=415 by omega]
  exact hi13_366item49

theorem hiLevel13_416 : Span9 highLayer13 416 417 := by
  intro i hl hu
  rw [show i=416 by omega]
  exact hi13_366item50

theorem hiLevel13_417 : Span9 highLayer13 417 418 := by
  intro i hl hu
  rw [show i=417 by omega]
  exact hi13_366item51

theorem hiLevel13_418 : Span9 highLayer13 418 419 := by
  intro i hl hu
  rw [show i=418 by omega]
  exact hi13_366item52

theorem hiLevel13_419 : Span9 highLayer13 419 420 := by
  intro i hl hu
  rw [show i=419 by omega]
  exact hi13_366item53

theorem hiLevel13_420 : Span9 highLayer13 420 421 := by
  intro i hl hu
  rw [show i=420 by omega]
  exact hi13_366item54

theorem hiLevel13_421 : Span9 highLayer13 421 422 := by
  intro i hl hu
  rw [show i=421 by omega]
  exact hi13_366item55

theorem hiLevel13_422 : Span9 highLayer13 422 423 := by
  intro i hl hu
  rw [show i=422 by omega]
  exact hi13_366item56

theorem hiLevel13_423 : Span9 highLayer13 423 424 := by
  intro i hl hu
  rw [show i=423 by omega]
  exact hi13_366item57

theorem hiLevel13_424 : Span9 highLayer13 424 425 := by
  intro i hl hu
  rw [show i=424 by omega]
  exact hi13_366item58

theorem hiLevel13_425 : Span9 highLayer13 425 426 := by
  intro i hl hu
  rw [show i=425 by omega]
  exact hi13_366item59

theorem hiLevel13_426 : Span9 highLayer13 426 427 := by
  intro i hl hu
  rw [show i=426 by omega]
  exact hi13_366item60

theorem hiLevel13_427 : Span9 highLayer13 427 428 := by
  intro i hl hu
  rw [show i=427 by omega]
  exact hi13_366item61

theorem hiLevel13_428 : Span9 highLayer13 428 429 := by
  intro i hl hu
  rw [show i=428 by omega]
  exact hi13_366item62

theorem hiLevel13_429 : Span9 highLayer13 429 430 := by
  intro i hl hu
  rw [show i=429 by omega]
  exact hi13_366item63

theorem hiLevel13_430 : Span9 highLayer13 430 431 := by
  intro i hl hu
  rw [show i=430 by omega]
  exact hi13_366item64

theorem hiLevel13_431 : Span9 highLayer13 431 432 := by
  intro i hl hu
  rw [show i=431 by omega]
  exact hi13_366item65

theorem hiLevel13_432 : Span9 highLayer13 432 433 := by
  intro i hl hu
  rw [show i=432 by omega]
  exact hi13_366item66

theorem hiLevel13_433 : Span9 highLayer13 433 434 := by
  intro i hl hu
  rw [show i=433 by omega]
  exact hi13_366item67

theorem hiLevel13_434 : Span9 highLayer13 434 435 := by
  intro i hl hu
  rw [show i=434 by omega]
  exact hi13_366item68

theorem hiLevel13_435 : Span9 highLayer13 435 436 := by
  intro i hl hu
  rw [show i=435 by omega]
  exact hi13_366item69

theorem hiLevel13_436 : Span9 highLayer13 436 437 := by
  intro i hl hu
  rw [show i=436 by omega]
  exact hi13_366item70

theorem hiLevel13_437 : Span9 highLayer13 437 438 := by
  intro i hl hu
  rw [show i=437 by omega]
  exact hi13_366item71

theorem hiLevel13_438 : Span9 highLayer13 438 439 := by
  intro i hl hu
  rw [show i=438 by omega]
  exact hi13_366item72

theorem hiLevel13_439 : Span9 highLayer13 439 440 := by
  intro i hl hu
  rw [show i=439 by omega]
  exact hi13_366item73

theorem hiLevel13_440 : Span9 highLayer13 440 441 := by
  intro i hl hu
  rw [show i=440 by omega]
  exact hi13_366item74

theorem hiLevel13_441 : Span9 highLayer13 441 442 := by
  intro i hl hu
  rw [show i=441 by omega]
  exact hi13_366item75

theorem hiLevel13_442 : Span9 highLayer13 442 443 := by
  intro i hl hu
  rw [show i=442 by omega]
  exact hi13_366item76

theorem hiLevel13_443 : Span9 highLayer13 443 444 := by
  intro i hl hu
  rw [show i=443 by omega]
  exact hi13_366item77

theorem hiLevel13_444 : Span9 highLayer13 444 445 := by
  intro i hl hu
  rw [show i=444 by omega]
  exact hi13_366item78

theorem hiLevel13_445 : Span9 highLayer13 445 446 := by
  intro i hl hu
  rw [show i=445 by omega]
  exact hi13_366item79

theorem hiLevel13_446 : Span9 highLayer13 446 447 := by
  intro i hl hu
  rw [show i=446 by omega]
  exact hi13_366item80

theorem hiLevel13_447 : Span9 highLayer13 447 448 := by
  intro i hl hu
  rw [show i=447 by omega]
  exact hi13_366item81

theorem hiLevel13_448 : Span9 highLayer13 448 449 := by
  intro i hl hu
  rw [show i=448 by omega]
  exact hi13_366item82

theorem hiLevel13_449 : Span9 highLayer13 449 450 := by
  intro i hl hu
  rw [show i=449 by omega]
  exact hi13_366item83

theorem hiLevel13_450 : Span9 highLayer13 450 451 := by
  intro i hl hu
  rw [show i=450 by omega]
  exact hi13_366item84

theorem hiLevel13_451 : Span9 highLayer13 451 452 := by
  intro i hl hu
  rw [show i=451 by omega]
  exact hi13_366item85

theorem hiLevel13_452 : Span9 highLayer13 452 453 := by
  intro i hl hu
  rw [show i=452 by omega]
  exact hi13_366item86

theorem hiLevel13_453 : Span9 highLayer13 453 454 := by
  intro i hl hu
  rw [show i=453 by omega]
  exact hi13_366item87

theorem hiLevel13_454 : Span9 highLayer13 454 455 := by
  intro i hl hu
  rw [show i=454 by omega]
  exact hi13_366item88

theorem hiLevel13_455 : Span9 highLayer13 455 456 := by
  intro i hl hu
  rw [show i=455 by omega]
  exact hi13_366item89

theorem hiLevel13_456 : Span9 highLayer13 456 457 := by
  intro i hl hu
  rw [show i=456 by omega]
  exact hi13_366item90

theorem hiLevel13_457 : Span9 highLayer13 457 458 := by
  intro i hl hu
  rw [show i=457 by omega]
  exact hi13_366item91

theorem hiLevel13_458 : Span9 highLayer13 458 459 := by
  intro i hl hu
  rw [show i=458 by omega]
  exact hi13_366item92

theorem hiLevel13_459 : Span9 highLayer13 459 460 := by
  intro i hl hu
  rw [show i=459 by omega]
  exact hi13_366item93

theorem hiLevel13_460 : Span9 highLayer13 460 461 := by
  intro i hl hu
  rw [show i=460 by omega]
  exact hi13_366item94

theorem hiLevel13_461 : Span9 highLayer13 461 462 := by
  intro i hl hu
  rw [show i=461 by omega]
  exact hi13_366item95

theorem hiLevel13_462 : Span9 highLayer13 462 463 := by
  intro i hl hu
  rw [show i=462 by omega]
  exact hi13_366item96

theorem hiLevel13_463 : Span9 highLayer13 463 464 := by
  intro i hl hu
  rw [show i=463 by omega]
  exact hi13_366item97

theorem hiLevel13_464 : Span9 highLayer13 464 465 := by
  intro i hl hu
  rw [show i=464 by omega]
  exact hi13_366item98

theorem hiLevel13_465 : Span9 highLayer13 465 466 := by
  intro i hl hu
  rw [show i=465 by omega]
  exact hi13_465item0

theorem hiLevel13_466 : Span9 highLayer13 466 467 := by
  intro i hl hu
  rw [show i=466 by omega]
  exact hi13_465item1

theorem hiLevel13_467 : Span9 highLayer13 467 468 := by
  intro i hl hu
  rw [show i=467 by omega]
  exact hi13_465item2

theorem hiLevel13_468 : Span9 highLayer13 468 469 := by
  intro i hl hu
  rw [show i=468 by omega]
  exact hi13_465item3

theorem hiLevel13_469 : Span9 highLayer13 469 470 := by
  intro i hl hu
  rw [show i=469 by omega]
  exact hi13_465item4

theorem hiLevel13_470 : Span9 highLayer13 470 471 := by
  intro i hl hu
  rw [show i=470 by omega]
  exact hi13_465item5

theorem hiLevel13_471 : Span9 highLayer13 471 472 := by
  intro i hl hu
  rw [show i=471 by omega]
  exact hi13_465item6

theorem hiLevel13_472 : Span9 highLayer13 472 473 := by
  intro i hl hu
  rw [show i=472 by omega]
  exact hi13_465item7

theorem hiLevel13_473 : Span9 highLayer13 473 474 := by
  intro i hl hu
  rw [show i=473 by omega]
  exact hi13_465item8

theorem hiLevel13_474 : Span9 highLayer13 474 475 := by
  intro i hl hu
  rw [show i=474 by omega]
  exact hi13_465item9

theorem hiLevel13_475 : Span9 highLayer13 475 476 := by
  intro i hl hu
  rw [show i=475 by omega]
  exact hi13_465item10

theorem hiLevel13_476 : Span9 highLayer13 476 477 := by
  intro i hl hu
  rw [show i=476 by omega]
  exact hi13_465item11

theorem hiLevel13_477 : Span9 highLayer13 477 478 := by
  intro i hl hu
  rw [show i=477 by omega]
  exact hi13_465item12

theorem hiLevel13_478 : Span9 highLayer13 478 479 := by
  intro i hl hu
  rw [show i=478 by omega]
  exact hi13_465item13

theorem hiLevel13_479 : Span9 highLayer13 479 480 := by
  intro i hl hu
  rw [show i=479 by omega]
  exact hi13_465item14

theorem hiLevel13_480 : Span9 highLayer13 480 481 := by
  intro i hl hu
  rw [show i=480 by omega]
  exact hi13_465item15

theorem hiLevel13_481 : Span9 highLayer13 481 482 := by
  intro i hl hu
  rw [show i=481 by omega]
  exact hi13_465item16

theorem hiLevel13_482 : Span9 highLayer13 482 483 := by
  intro i hl hu
  rw [show i=482 by omega]
  exact hi13_465item17

theorem hiLevel13_483 : Span9 highLayer13 483 484 := by
  intro i hl hu
  rw [show i=483 by omega]
  exact hi13_465item18

theorem hiLevel13_484 : Span9 highLayer13 484 485 := by
  intro i hl hu
  rw [show i=484 by omega]
  exact hi13_465item19

theorem hiLevel13_485 : Span9 highLayer13 485 486 := by
  intro i hl hu
  rw [show i=485 by omega]
  exact hi13_465item20

theorem hiLevel13_486 : Span9 highLayer13 486 487 := by
  intro i hl hu
  rw [show i=486 by omega]
  exact hi13_465item21

theorem hiLevel13_487 : Span9 highLayer13 487 488 := by
  intro i hl hu
  rw [show i=487 by omega]
  exact hi13_465item22

theorem hiLevel13_488 : Span9 highLayer13 488 489 := by
  intro i hl hu
  rw [show i=488 by omega]
  exact hi13_465item23

theorem hiLevel13_489 : Span9 highLayer13 489 490 := by
  intro i hl hu
  rw [show i=489 by omega]
  exact hi13_465item24

theorem hiLevel13_490 : Span9 highLayer13 490 491 := by
  intro i hl hu
  rw [show i=490 by omega]
  exact hi13_465item25

theorem hiLevel13_491 : Span9 highLayer13 491 492 := by
  intro i hl hu
  rw [show i=491 by omega]
  exact hi13_465item26

theorem hiLevel13_492 : Span9 highLayer13 492 493 := by
  intro i hl hu
  rw [show i=492 by omega]
  exact hi13_465item27

theorem hiLevel13_493 : Span9 highLayer13 493 494 := by
  intro i hl hu
  rw [show i=493 by omega]
  exact hi13_465item28

theorem hiLevel13_494 : Span9 highLayer13 494 495 := by
  intro i hl hu
  rw [show i=494 by omega]
  exact hi13_465item29

theorem hiLevel13_495 : Span9 highLayer13 495 496 := by
  intro i hl hu
  rw [show i=495 by omega]
  exact hi13_465item30

theorem hiLevel13_496 : Span9 highLayer13 496 497 := by
  intro i hl hu
  rw [show i=496 by omega]
  exact hi13_465item31

theorem hiLevel13_497 : Span9 highLayer13 497 498 := by
  intro i hl hu
  rw [show i=497 by omega]
  exact hi13_465item32

theorem hiLevel13_498 : Span9 highLayer13 498 499 := by
  intro i hl hu
  rw [show i=498 by omega]
  exact hi13_465item33

theorem hiLevel13_499 : Span9 highLayer13 499 500 := by
  intro i hl hu
  rw [show i=499 by omega]
  exact hi13_465item34

theorem hiLevel13_500 : Span9 highLayer13 500 501 := by
  intro i hl hu
  rw [show i=500 by omega]
  exact hi13_465item35

theorem hiLevel13_501 : Span9 highLayer13 501 502 := by
  intro i hl hu
  rw [show i=501 by omega]
  exact hi13_465item36

theorem hiLevel13_502 : Span9 highLayer13 502 503 := by
  intro i hl hu
  rw [show i=502 by omega]
  exact hi13_465item37

theorem hiLevel13_503 : Span9 highLayer13 503 504 := by
  intro i hl hu
  rw [show i=503 by omega]
  exact hi13_465item38

theorem hiLevel13_504 : Span9 highLayer13 504 505 := by
  intro i hl hu
  rw [show i=504 by omega]
  exact hi13_465item39

theorem hiLevel13_505 : Span9 highLayer13 505 506 := by
  intro i hl hu
  rw [show i=505 by omega]
  exact hi13_465item40

theorem hiLevel13_506 : Span9 highLayer13 506 507 := by
  intro i hl hu
  rw [show i=506 by omega]
  exact hi13_465item41

theorem hiLevel13_507 : Span9 highLayer13 507 508 := by
  intro i hl hu
  rw [show i=507 by omega]
  exact hi13_465item42

theorem hiLevel13_508 : Span9 highLayer13 508 509 := by
  intro i hl hu
  rw [show i=508 by omega]
  exact hi13_465item43

theorem hiLevel13_509 : Span9 highLayer13 509 510 := by
  intro i hl hu
  rw [show i=509 by omega]
  exact hi13_465item44

theorem hiLevel13_510 : Span9 highLayer13 510 511 := by
  intro i hl hu
  rw [show i=510 by omega]
  exact hi13_465item45

theorem hiLevel13_511 : Span9 highLayer13 511 512 := by
  intro i hl hu
  rw [show i=511 by omega]
  exact hi13_465item46

theorem hiLevel13_512 : Span9 highLayer13 512 513 := by
  intro i hl hu
  rw [show i=512 by omega]
  exact hi13_465item47

theorem hiLevel13_513 : Span9 highLayer13 513 514 := by
  intro i hl hu
  rw [show i=513 by omega]
  exact hi13_465item48

theorem hiLevel13_514 : Span9 highLayer13 514 515 := by
  intro i hl hu
  rw [show i=514 by omega]
  exact hi13_465item49

theorem hiLevel13_515 : Span9 highLayer13 515 516 := by
  intro i hl hu
  rw [show i=515 by omega]
  exact hi13_465item50

theorem hiLevel13_516 : Span9 highLayer13 516 517 := by
  intro i hl hu
  rw [show i=516 by omega]
  exact hi13_465item51

theorem hiLevel13_517 : Span9 highLayer13 517 518 := by
  intro i hl hu
  rw [show i=517 by omega]
  exact hi13_465item52

theorem hiLevel13_518 : Span9 highLayer13 518 519 := by
  intro i hl hu
  rw [show i=518 by omega]
  exact hi13_465item53

theorem hiLevel13_519 : Span9 highLayer13 519 520 := by
  intro i hl hu
  rw [show i=519 by omega]
  exact hi13_465item54

theorem hiLevel13_520 : Span9 highLayer13 520 521 := by
  intro i hl hu
  rw [show i=520 by omega]
  exact hi13_465item55

theorem hiLevel13_521 : Span9 highLayer13 521 522 := by
  intro i hl hu
  rw [show i=521 by omega]
  exact hi13_465item56

theorem hiLevel13_522 : Span9 highLayer13 522 523 := by
  intro i hl hu
  rw [show i=522 by omega]
  exact hi13_465item57

theorem hiLevel13_523 : Span9 highLayer13 523 524 := by
  intro i hl hu
  rw [show i=523 by omega]
  exact hi13_465item58

theorem hiLevel13_524 : Span9 highLayer13 524 525 := by
  intro i hl hu
  rw [show i=524 by omega]
  exact hi13_465item59

theorem hiLevel13_525 : Span9 highLayer13 525 526 := by
  intro i hl hu
  rw [show i=525 by omega]
  exact hi13_465item60

theorem hiLevel13_526 : Span9 highLayer13 526 527 := by
  intro i hl hu
  rw [show i=526 by omega]
  exact hi13_465item61

theorem hiLevel13_527 : Span9 highLayer13 527 528 := by
  intro i hl hu
  rw [show i=527 by omega]
  exact hi13_465item62

theorem hiLevel13_528 : Span9 highLayer13 528 529 := by
  intro i hl hu
  rw [show i=528 by omega]
  exact hi13_465item63

theorem hiLevel13_529 : Span9 highLayer13 529 530 := by
  intro i hl hu
  rw [show i=529 by omega]
  exact hi13_465item64

theorem hiLevel13_530 : Span9 highLayer13 530 531 := by
  intro i hl hu
  rw [show i=530 by omega]
  exact hi13_465item65

theorem hiLevel13_531 : Span9 highLayer13 531 532 := by
  intro i hl hu
  rw [show i=531 by omega]
  exact hi13_465item66

theorem hiLevel13_532 : Span9 highLayer13 532 533 := by
  intro i hl hu
  rw [show i=532 by omega]
  exact hi13_465item67

theorem hiLevel13_533 : Span9 highLayer13 533 534 := by
  intro i hl hu
  rw [show i=533 by omega]
  exact hi13_465item68

theorem hiLevel13_534 : Span9 highLayer13 534 535 := by
  intro i hl hu
  rw [show i=534 by omega]
  exact hi13_465item69

theorem hiLevel13_535 : Span9 highLayer13 535 536 := by
  intro i hl hu
  rw [show i=535 by omega]
  exact hi13_465item70

theorem hiLevel13_536 : Span9 highLayer13 536 537 := by
  intro i hl hu
  rw [show i=536 by omega]
  exact hi13_465item71

theorem hiLevel13_537 : Span9 highLayer13 537 538 := by
  intro i hl hu
  rw [show i=537 by omega]
  exact hi13_465item72

theorem hiLevel13_538 : Span9 highLayer13 538 539 := by
  intro i hl hu
  rw [show i=538 by omega]
  exact hi13_465item73

theorem hiLevel13_539 : Span9 highLayer13 539 540 := by
  intro i hl hu
  rw [show i=539 by omega]
  exact hi13_465item74

theorem hiLevel13_540 : Span9 highLayer13 540 541 := by
  intro i hl hu
  rw [show i=540 by omega]
  exact hi13_465item75

theorem hiLevel13_541 : Span9 highLayer13 541 542 := by
  intro i hl hu
  rw [show i=541 by omega]
  exact hi13_465item76

theorem hiLevel13_542 : Span9 highLayer13 542 543 := by
  intro i hl hu
  rw [show i=542 by omega]
  exact hi13_465item77

theorem hiLevel13_543 : Span9 highLayer13 543 544 := by
  intro i hl hu
  rw [show i=543 by omega]
  exact hi13_465item78

theorem hiLevel13_544 : Span9 highLayer13 544 545 := by
  intro i hl hu
  rw [show i=544 by omega]
  exact hi13_465item79

theorem hiLevel13_545 : Span9 highLayer13 545 546 := by
  intro i hl hu
  rw [show i=545 by omega]
  exact hi13_465item80

theorem hiLevel13_546 : Span9 highLayer13 546 547 := by
  intro i hl hu
  rw [show i=546 by omega]
  exact hi13_546item0

theorem hiLevel13_547 : Span9 highLayer13 547 548 := by
  intro i hl hu
  rw [show i=547 by omega]
  exact hi13_546item1

theorem hiLevel13_548 : Span9 highLayer13 548 549 := by
  intro i hl hu
  rw [show i=548 by omega]
  exact hi13_546item2

theorem hiLevel13_549 : Span9 highLayer13 549 550 := by
  intro i hl hu
  rw [show i=549 by omega]
  exact hi13_546item3

theorem hiLevel13_550 : Span9 highLayer13 550 551 := by
  intro i hl hu
  rw [show i=550 by omega]
  exact hi13_546item4

theorem hiLevel13_551 : Span9 highLayer13 551 552 := by
  intro i hl hu
  rw [show i=551 by omega]
  exact hi13_546item5

theorem hiLevel13_552 : Span9 highLayer13 552 553 := by
  intro i hl hu
  rw [show i=552 by omega]
  exact hi13_546item6

theorem hiLevel13_553 : Span9 highLayer13 553 554 := by
  intro i hl hu
  rw [show i=553 by omega]
  exact hi13_546item7

theorem hiLevel13_554 : Span9 highLayer13 554 555 := by
  intro i hl hu
  rw [show i=554 by omega]
  exact hi13_546item8

theorem hiLevel13_555 : Span9 highLayer13 555 556 := by
  intro i hl hu
  rw [show i=555 by omega]
  exact hi13_546item9

theorem hiLevel13_556 : Span9 highLayer13 556 557 := by
  intro i hl hu
  rw [show i=556 by omega]
  exact hi13_546item10

theorem hiLevel13_557 : Span9 highLayer13 557 558 := by
  intro i hl hu
  rw [show i=557 by omega]
  exact hi13_546item11

theorem hiLevel13_558 : Span9 highLayer13 558 559 := by
  intro i hl hu
  rw [show i=558 by omega]
  exact hi13_546item12

theorem hiLevel13_559 : Span9 highLayer13 559 560 := by
  intro i hl hu
  rw [show i=559 by omega]
  exact hi13_546item13

theorem hiLevel13_560 : Span9 highLayer13 560 561 := by
  intro i hl hu
  rw [show i=560 by omega]
  exact hi13_546item14

theorem hiLevel13_561 : Span9 highLayer13 561 562 := by
  intro i hl hu
  rw [show i=561 by omega]
  exact hi13_546item15

theorem hiLevel13_562 : Span9 highLayer13 562 563 := by
  intro i hl hu
  rw [show i=562 by omega]
  exact hi13_546item16

theorem hiLevel13_563 : Span9 highLayer13 563 564 := by
  intro i hl hu
  rw [show i=563 by omega]
  exact hi13_546item17

theorem hiLevel13_564 : Span9 highLayer13 564 565 := by
  intro i hl hu
  rw [show i=564 by omega]
  exact hi13_546item18

theorem hiLevel13_565 : Span9 highLayer13 565 566 := by
  intro i hl hu
  rw [show i=565 by omega]
  exact hi13_546item19

theorem hiLevel13_566 : Span9 highLayer13 566 567 := by
  intro i hl hu
  rw [show i=566 by omega]
  exact hi13_546item20

theorem hiLevel13_567 : Span9 highLayer13 567 568 := by
  intro i hl hu
  rw [show i=567 by omega]
  exact hi13_546item21

theorem hiLevel13_568 : Span9 highLayer13 568 569 := by
  intro i hl hu
  rw [show i=568 by omega]
  exact hi13_546item22

theorem hiLevel13_569 : Span9 highLayer13 569 570 := by
  intro i hl hu
  rw [show i=569 by omega]
  exact hi13_546item23

theorem hiLevel13_570 : Span9 highLayer13 570 571 := by
  intro i hl hu
  rw [show i=570 by omega]
  exact hi13_546item24

theorem hiLevel13_571 : Span9 highLayer13 571 572 := by
  intro i hl hu
  rw [show i=571 by omega]
  exact hi13_546item25

theorem hiLevel13_572 : Span9 highLayer13 572 573 := by
  intro i hl hu
  rw [show i=572 by omega]
  exact hi13_546item26

theorem hiLevel13_573 : Span9 highLayer13 573 574 := by
  intro i hl hu
  rw [show i=573 by omega]
  exact hi13_546item27

theorem hiLevel13_574 : Span9 highLayer13 574 575 := by
  intro i hl hu
  rw [show i=574 by omega]
  exact hi13_546item28

theorem hiLevel13_575 : Span9 highLayer13 575 576 := by
  intro i hl hu
  rw [show i=575 by omega]
  exact hi13_546item29

theorem hiLevel13_576 : Span9 highLayer13 576 577 := by
  intro i hl hu
  rw [show i=576 by omega]
  exact hi13_546item30

theorem hiLevel13_577 : Span9 highLayer13 577 578 := by
  intro i hl hu
  rw [show i=577 by omega]
  exact hi13_546item31

theorem hiLevel13_578 : Span9 highLayer13 578 579 := by
  intro i hl hu
  rw [show i=578 by omega]
  exact hi13_546item32

theorem hiLevel13_579 : Span9 highLayer13 579 580 := by
  intro i hl hu
  rw [show i=579 by omega]
  exact hi13_546item33

theorem hiLevel13_580 : Span9 highLayer13 580 581 := by
  intro i hl hu
  rw [show i=580 by omega]
  exact hi13_546item34

theorem hiLevel13_581 : Span9 highLayer13 581 582 := by
  intro i hl hu
  rw [show i=581 by omega]
  exact hi13_546item35

theorem hiLevel13_582 : Span9 highLayer13 582 583 := by
  intro i hl hu
  rw [show i=582 by omega]
  exact hi13_546item36

theorem hiLevel13_583 : Span9 highLayer13 583 584 := by
  intro i hl hu
  rw [show i=583 by omega]
  exact hi13_546item37

theorem hiLevel13_584 : Span9 highLayer13 584 585 := by
  intro i hl hu
  rw [show i=584 by omega]
  exact hi13_546item38

theorem hiLevel13_585 : Span9 highLayer13 585 586 := by
  intro i hl hu
  rw [show i=585 by omega]
  exact hi13_546item39

theorem hiLevel13_586 : Span9 highLayer13 586 587 := by
  intro i hl hu
  rw [show i=586 by omega]
  exact hi13_546item40

theorem hiLevel13_587 : Span9 highLayer13 587 588 := by
  intro i hl hu
  rw [show i=587 by omega]
  exact hi13_546item41

theorem hiLevel13_588 : Span9 highLayer13 588 589 := by
  intro i hl hu
  rw [show i=588 by omega]
  exact hi13_546item42

theorem hiLevel13_589 : Span9 highLayer13 589 590 := by
  intro i hl hu
  rw [show i=589 by omega]
  exact hi13_546item43

theorem hiLevel13_590 : Span9 highLayer13 590 591 := by
  intro i hl hu
  rw [show i=590 by omega]
  exact hi13_546item44

theorem hiLevel13_591 : Span9 highLayer13 591 592 := by
  intro i hl hu
  rw [show i=591 by omega]
  exact hi13_546item45

theorem hiLevel13_592 : Span9 highLayer13 592 593 := by
  intro i hl hu
  rw [show i=592 by omega]
  exact hi13_546item46

theorem hiLevel13_593 : Span9 highLayer13 593 594 := by
  intro i hl hu
  rw [show i=593 by omega]
  exact hi13_546item47

theorem hiLevel13_594 : Span9 highLayer13 594 595 := by
  intro i hl hu
  rw [show i=594 by omega]
  exact hi13_546item48

theorem hiLevel13_595 : Span9 highLayer13 595 596 := by
  intro i hl hu
  rw [show i=595 by omega]
  exact hi13_546item49

theorem hiLevel13_596 : Span9 highLayer13 596 597 := by
  intro i hl hu
  rw [show i=596 by omega]
  exact hi13_546item50

theorem hiLevel13_597 : Span9 highLayer13 597 598 := by
  intro i hl hu
  rw [show i=597 by omega]
  exact hi13_546item51

theorem hiLevel13_598 : Span9 highLayer13 598 599 := by
  intro i hl hu
  rw [show i=598 by omega]
  exact hi13_546item52

theorem hiLevel13_599 : Span9 highLayer13 599 600 := by
  intro i hl hu
  rw [show i=599 by omega]
  exact hi13_546item53

theorem hiLevel13_600 : Span9 highLayer13 600 601 := by
  intro i hl hu
  rw [show i=600 by omega]
  exact hi13_546item54

theorem hiLevel13_601 : Span9 highLayer13 601 602 := by
  intro i hl hu
  rw [show i=601 by omega]
  exact hi13_546item55

theorem hiLevel13_602 : Span9 highLayer13 602 603 := by
  intro i hl hu
  rw [show i=602 by omega]
  exact hi13_546item56

theorem hiLevel13_603 : Span9 highLayer13 603 604 := by
  intro i hl hu
  rw [show i=603 by omega]
  exact hi13_546item57

theorem hiLevel13_604 : Span9 highLayer13 604 605 := by
  intro i hl hu
  rw [show i=604 by omega]
  exact hi13_546item58

theorem hiLevel13_605 : Span9 highLayer13 605 606 := by
  intro i hl hu
  rw [show i=605 by omega]
  exact hi13_546item59

theorem hiLevel13_606 : Span9 highLayer13 606 607 := by
  intro i hl hu
  rw [show i=606 by omega]
  exact hi13_546item60

theorem hiLevel13_607 : Span9 highLayer13 607 608 := by
  intro i hl hu
  rw [show i=607 by omega]
  exact hi13_546item61

theorem hiLevel13_608 : Span9 highLayer13 608 609 := by
  intro i hl hu
  rw [show i=608 by omega]
  exact hi13_546item62

theorem hiLevel13_609 : Span9 highLayer13 609 610 := by
  intro i hl hu
  rw [show i=609 by omega]
  exact hi13_546item63

theorem hiLevel13_610 : Span9 highLayer13 610 611 := by
  intro i hl hu
  rw [show i=610 by omega]
  exact hi13_546item64

theorem hiLevel13_611 : Span9 highLayer13 611 612 := by
  intro i hl hu
  rw [show i=611 by omega]
  exact hi13_546item65

theorem hiLevel13_612 : Span9 highLayer13 612 613 := by
  intro i hl hu
  rw [show i=612 by omega]
  exact hi13_546item66

theorem hiLevel13_613 : Span9 highLayer13 613 614 := by
  intro i hl hu
  rw [show i=613 by omega]
  exact hi13_546item67

theorem hiLevel13_614 : Span9 highLayer13 614 615 := by
  intro i hl hu
  rw [show i=614 by omega]
  exact hi13_546item68

theorem hiLevel13_615 : Span9 highLayer13 615 616 := by
  intro i hl hu
  rw [show i=615 by omega]
  exact hi13_546item69

theorem hiLevel13_616 : Span9 highLayer13 616 617 := by
  intro i hl hu
  rw [show i=616 by omega]
  exact hi13_546item70

theorem hiLevel13_617 : Span9 highLayer13 617 618 := by
  intro i hl hu
  rw [show i=617 by omega]
  exact hi13_546item71


theorem lowComplete13 : Span9 layer13 13 201 :=
  (span_join9 layer13 13 107 201
    (span_join9 layer13 13 60 107
    (span_join9 layer13 13 36 60
    (span_join9 layer13 13 24 36
    (span_join9 layer13 13 18 24
    (span_join9 layer13 13 15 18
    (span_join9 layer13 13 14 15
    low13Level13
    low13Level14)
    (span_join9 layer13 15 16 18
    low13Level15
    (span_join9 layer13 16 17 18
    low13Level16
    low13Level17)))
    (span_join9 layer13 18 21 24
    (span_join9 layer13 18 19 21
    low13Level18
    (span_join9 layer13 19 20 21
    low13Level19
    low13Level20))
    (span_join9 layer13 21 22 24
    low13Level21
    (span_join9 layer13 22 23 24
    low13Level22
    low13Level23))))
    (span_join9 layer13 24 30 36
    (span_join9 layer13 24 27 30
    (span_join9 layer13 24 25 27
    low13Level24
    (span_join9 layer13 25 26 27
    low13Level25
    low13Level26))
    (span_join9 layer13 27 28 30
    low13Level27
    (span_join9 layer13 28 29 30
    low13Level28
    low13Level29)))
    (span_join9 layer13 30 33 36
    (span_join9 layer13 30 31 33
    low13Level30
    (span_join9 layer13 31 32 33
    low13Level31
    low13Level32))
    (span_join9 layer13 33 34 36
    low13Level33
    (span_join9 layer13 34 35 36
    low13Level34
    low13Level35)))))
    (span_join9 layer13 36 48 60
    (span_join9 layer13 36 42 48
    (span_join9 layer13 36 39 42
    (span_join9 layer13 36 37 39
    low13Level36
    (span_join9 layer13 37 38 39
    low13Level37
    low13Level38))
    (span_join9 layer13 39 40 42
    low13Level39
    (span_join9 layer13 40 41 42
    low13Level40
    low13Level41)))
    (span_join9 layer13 42 45 48
    (span_join9 layer13 42 43 45
    low13Level42
    (span_join9 layer13 43 44 45
    low13Level43
    low13Level44))
    (span_join9 layer13 45 46 48
    low13Level45
    (span_join9 layer13 46 47 48
    low13Level46
    low13Level47))))
    (span_join9 layer13 48 54 60
    (span_join9 layer13 48 51 54
    (span_join9 layer13 48 49 51
    low13Level48
    (span_join9 layer13 49 50 51
    low13Level49
    low13Level50))
    (span_join9 layer13 51 52 54
    low13Level51
    (span_join9 layer13 52 53 54
    low13Level52
    low13Level53)))
    (span_join9 layer13 54 57 60
    (span_join9 layer13 54 55 57
    low13Level54
    (span_join9 layer13 55 56 57
    low13Level55
    low13Level56))
    (span_join9 layer13 57 58 60
    low13Level57
    (span_join9 layer13 58 59 60
    low13Level58
    low13Level59))))))
    (span_join9 layer13 60 83 107
    (span_join9 layer13 60 71 83
    (span_join9 layer13 60 65 71
    (span_join9 layer13 60 62 65
    (span_join9 layer13 60 61 62
    low13Level60
    low13Level61)
    (span_join9 layer13 62 63 65
    low13Level62
    (span_join9 layer13 63 64 65
    low13Level63
    low13Level64)))
    (span_join9 layer13 65 68 71
    (span_join9 layer13 65 66 68
    low13Level65
    (span_join9 layer13 66 67 68
    low13Level66
    low13Level67))
    (span_join9 layer13 68 69 71
    low13Level68
    (span_join9 layer13 69 70 71
    low13Level69
    low13Level70))))
    (span_join9 layer13 71 77 83
    (span_join9 layer13 71 74 77
    (span_join9 layer13 71 72 74
    low13Level71
    (span_join9 layer13 72 73 74
    low13Level72
    low13Level73))
    (span_join9 layer13 74 75 77
    low13Level74
    (span_join9 layer13 75 76 77
    low13Level75
    low13Level76)))
    (span_join9 layer13 77 80 83
    (span_join9 layer13 77 78 80
    low13Level77
    (span_join9 layer13 78 79 80
    low13Level78
    low13Level79))
    (span_join9 layer13 80 81 83
    low13Level80
    (span_join9 layer13 81 82 83
    low13Level81
    low13Level82)))))
    (span_join9 layer13 83 95 107
    (span_join9 layer13 83 89 95
    (span_join9 layer13 83 86 89
    (span_join9 layer13 83 84 86
    low13Level83
    (span_join9 layer13 84 85 86
    low13Level84
    low13Level85))
    (span_join9 layer13 86 87 89
    low13Level86
    (span_join9 layer13 87 88 89
    low13Level87
    low13Level88)))
    (span_join9 layer13 89 92 95
    (span_join9 layer13 89 90 92
    low13Level89
    (span_join9 layer13 90 91 92
    low13Level90
    low13Level91))
    (span_join9 layer13 92 93 95
    low13Level92
    (span_join9 layer13 93 94 95
    low13Level93
    low13Level94))))
    (span_join9 layer13 95 101 107
    (span_join9 layer13 95 98 101
    (span_join9 layer13 95 96 98
    low13Level95
    (span_join9 layer13 96 97 98
    low13Level96
    low13Level97))
    (span_join9 layer13 98 99 101
    low13Level98
    (span_join9 layer13 99 100 101
    low13Level99
    low13Level100)))
    (span_join9 layer13 101 104 107
    (span_join9 layer13 101 102 104
    low13Level101
    (span_join9 layer13 102 103 104
    low13Level102
    low13Level103))
    (span_join9 layer13 104 105 107
    low13Level104
    (span_join9 layer13 105 106 107
    low13Level105
    low13Level106)))))))
    (span_join9 layer13 107 154 201
    (span_join9 layer13 107 130 154
    (span_join9 layer13 107 118 130
    (span_join9 layer13 107 112 118
    (span_join9 layer13 107 109 112
    (span_join9 layer13 107 108 109
    low13Level107
    low13Level108)
    (span_join9 layer13 109 110 112
    low13Level109
    (span_join9 layer13 110 111 112
    low13Level110
    low13Level111)))
    (span_join9 layer13 112 115 118
    (span_join9 layer13 112 113 115
    low13Level112
    (span_join9 layer13 113 114 115
    low13Level113
    low13Level114))
    (span_join9 layer13 115 116 118
    low13Level115
    (span_join9 layer13 116 117 118
    low13Level116
    low13Level117))))
    (span_join9 layer13 118 124 130
    (span_join9 layer13 118 121 124
    (span_join9 layer13 118 119 121
    low13Level118
    (span_join9 layer13 119 120 121
    low13Level119
    low13Level120))
    (span_join9 layer13 121 122 124
    low13Level121
    (span_join9 layer13 122 123 124
    low13Level122
    low13Level123)))
    (span_join9 layer13 124 127 130
    (span_join9 layer13 124 125 127
    low13Level124
    (span_join9 layer13 125 126 127
    low13Level125
    low13Level126))
    (span_join9 layer13 127 128 130
    low13Level127
    (span_join9 layer13 128 129 130
    low13Level128
    low13Level129)))))
    (span_join9 layer13 130 142 154
    (span_join9 layer13 130 136 142
    (span_join9 layer13 130 133 136
    (span_join9 layer13 130 131 133
    low13Level130
    (span_join9 layer13 131 132 133
    low13Level131
    low13Level132))
    (span_join9 layer13 133 134 136
    low13Level133
    (span_join9 layer13 134 135 136
    low13Level134
    low13Level135)))
    (span_join9 layer13 136 139 142
    (span_join9 layer13 136 137 139
    low13Level136
    (span_join9 layer13 137 138 139
    low13Level137
    low13Level138))
    (span_join9 layer13 139 140 142
    low13Level139
    (span_join9 layer13 140 141 142
    low13Level140
    low13Level141))))
    (span_join9 layer13 142 148 154
    (span_join9 layer13 142 145 148
    (span_join9 layer13 142 143 145
    low13Level142
    (span_join9 layer13 143 144 145
    low13Level143
    low13Level144))
    (span_join9 layer13 145 146 148
    low13Level145
    (span_join9 layer13 146 147 148
    low13Level146
    low13Level147)))
    (span_join9 layer13 148 151 154
    (span_join9 layer13 148 149 151
    low13Level148
    (span_join9 layer13 149 150 151
    low13Level149
    low13Level150))
    (span_join9 layer13 151 152 154
    low13Level151
    (span_join9 layer13 152 153 154
    low13Level152
    low13Level153))))))
    (span_join9 layer13 154 177 201
    (span_join9 layer13 154 165 177
    (span_join9 layer13 154 159 165
    (span_join9 layer13 154 156 159
    (span_join9 layer13 154 155 156
    low13Level154
    low13Level155)
    (span_join9 layer13 156 157 159
    low13Level156
    (span_join9 layer13 157 158 159
    low13Level157
    low13Level158)))
    (span_join9 layer13 159 162 165
    (span_join9 layer13 159 160 162
    low13Level159
    (span_join9 layer13 160 161 162
    low13Level160
    low13Level161))
    (span_join9 layer13 162 163 165
    low13Level162
    (span_join9 layer13 163 164 165
    low13Level163
    low13Level164))))
    (span_join9 layer13 165 171 177
    (span_join9 layer13 165 168 171
    (span_join9 layer13 165 166 168
    low13Level165
    (span_join9 layer13 166 167 168
    low13Level166
    low13Level167))
    (span_join9 layer13 168 169 171
    low13Level168
    (span_join9 layer13 169 170 171
    low13Level169
    low13Level170)))
    (span_join9 layer13 171 174 177
    (span_join9 layer13 171 172 174
    low13Level171
    (span_join9 layer13 172 173 174
    low13Level172
    low13Level173))
    (span_join9 layer13 174 175 177
    low13Level174
    (span_join9 layer13 175 176 177
    low13Level175
    low13Level176)))))
    (span_join9 layer13 177 189 201
    (span_join9 layer13 177 183 189
    (span_join9 layer13 177 180 183
    (span_join9 layer13 177 178 180
    low13Level177
    (span_join9 layer13 178 179 180
    low13Level178
    low13Level179))
    (span_join9 layer13 180 181 183
    low13Level180
    (span_join9 layer13 181 182 183
    low13Level181
    low13Level182)))
    (span_join9 layer13 183 186 189
    (span_join9 layer13 183 184 186
    low13Level183
    (span_join9 layer13 184 185 186
    low13Level184
    low13Level185))
    (span_join9 layer13 186 187 189
    low13Level186
    (span_join9 layer13 187 188 189
    low13Level187
    low13Level188))))
    (span_join9 layer13 189 195 201
    (span_join9 layer13 189 192 195
    (span_join9 layer13 189 190 192
    low13Level189
    (span_join9 layer13 190 191 192
    low13Level190
    low13Level191))
    (span_join9 layer13 192 193 195
    low13Level192
    (span_join9 layer13 193 194 195
    low13Level193
    low13Level194)))
    (span_join9 layer13 195 198 201
    (span_join9 layer13 195 196 198
    low13Level195
    (span_join9 layer13 196 197 198
    low13Level196
    low13Level197))
    (span_join9 layer13 198 199 201
    low13Level198
    (span_join9 layer13 199 200 201
    low13Level199
    low13Level200))))))))

theorem highComplete13 : Span9 highLayer13 201 618 :=
  (span_join9 highLayer13 201 409 618
    (span_join9 highLayer13 201 305 409
    (span_join9 highLayer13 201 253 305
    (span_join9 highLayer13 201 227 253
    (span_join9 highLayer13 201 214 227
    (span_join9 highLayer13 201 207 214
    (span_join9 highLayer13 201 204 207
    (span_join9 highLayer13 201 202 204
    hiLevel13_201
    (span_join9 highLayer13 202 203 204
    hiLevel13_202
    hiLevel13_203))
    (span_join9 highLayer13 204 205 207
    hiLevel13_204
    (span_join9 highLayer13 205 206 207
    hiLevel13_205
    hiLevel13_206)))
    (span_join9 highLayer13 207 210 214
    (span_join9 highLayer13 207 208 210
    hiLevel13_207
    (span_join9 highLayer13 208 209 210
    hiLevel13_208
    hiLevel13_209))
    (span_join9 highLayer13 210 212 214
    (span_join9 highLayer13 210 211 212
    hiLevel13_210
    hiLevel13_211)
    (span_join9 highLayer13 212 213 214
    hiLevel13_212
    hiLevel13_213))))
    (span_join9 highLayer13 214 220 227
    (span_join9 highLayer13 214 217 220
    (span_join9 highLayer13 214 215 217
    hiLevel13_214
    (span_join9 highLayer13 215 216 217
    hiLevel13_215
    hiLevel13_216))
    (span_join9 highLayer13 217 218 220
    hiLevel13_217
    (span_join9 highLayer13 218 219 220
    hiLevel13_218
    hiLevel13_219)))
    (span_join9 highLayer13 220 223 227
    (span_join9 highLayer13 220 221 223
    hiLevel13_220
    (span_join9 highLayer13 221 222 223
    hiLevel13_221
    hiLevel13_222))
    (span_join9 highLayer13 223 225 227
    (span_join9 highLayer13 223 224 225
    hiLevel13_223
    hiLevel13_224)
    (span_join9 highLayer13 225 226 227
    hiLevel13_225
    hiLevel13_226)))))
    (span_join9 highLayer13 227 240 253
    (span_join9 highLayer13 227 233 240
    (span_join9 highLayer13 227 230 233
    (span_join9 highLayer13 227 228 230
    hiLevel13_227
    (span_join9 highLayer13 228 229 230
    hiLevel13_228
    hiLevel13_229))
    (span_join9 highLayer13 230 231 233
    hiLevel13_230
    (span_join9 highLayer13 231 232 233
    hiLevel13_231
    hiLevel13_232)))
    (span_join9 highLayer13 233 236 240
    (span_join9 highLayer13 233 234 236
    hiLevel13_233
    (span_join9 highLayer13 234 235 236
    hiLevel13_234
    hiLevel13_235))
    (span_join9 highLayer13 236 238 240
    (span_join9 highLayer13 236 237 238
    hiLevel13_236
    hiLevel13_237)
    (span_join9 highLayer13 238 239 240
    hiLevel13_238
    hiLevel13_239))))
    (span_join9 highLayer13 240 246 253
    (span_join9 highLayer13 240 243 246
    (span_join9 highLayer13 240 241 243
    hiLevel13_240
    (span_join9 highLayer13 241 242 243
    hiLevel13_241
    hiLevel13_242))
    (span_join9 highLayer13 243 244 246
    hiLevel13_243
    (span_join9 highLayer13 244 245 246
    hiLevel13_244
    hiLevel13_245)))
    (span_join9 highLayer13 246 249 253
    (span_join9 highLayer13 246 247 249
    hiLevel13_246
    (span_join9 highLayer13 247 248 249
    hiLevel13_247
    hiLevel13_248))
    (span_join9 highLayer13 249 251 253
    (span_join9 highLayer13 249 250 251
    hiLevel13_249
    hiLevel13_250)
    (span_join9 highLayer13 251 252 253
    hiLevel13_251
    hiLevel13_252))))))
    (span_join9 highLayer13 253 279 305
    (span_join9 highLayer13 253 266 279
    (span_join9 highLayer13 253 259 266
    (span_join9 highLayer13 253 256 259
    (span_join9 highLayer13 253 254 256
    hiLevel13_253
    (span_join9 highLayer13 254 255 256
    hiLevel13_254
    hiLevel13_255))
    (span_join9 highLayer13 256 257 259
    hiLevel13_256
    (span_join9 highLayer13 257 258 259
    hiLevel13_257
    hiLevel13_258)))
    (span_join9 highLayer13 259 262 266
    (span_join9 highLayer13 259 260 262
    hiLevel13_259
    (span_join9 highLayer13 260 261 262
    hiLevel13_260
    hiLevel13_261))
    (span_join9 highLayer13 262 264 266
    (span_join9 highLayer13 262 263 264
    hiLevel13_262
    hiLevel13_263)
    (span_join9 highLayer13 264 265 266
    hiLevel13_264
    hiLevel13_265))))
    (span_join9 highLayer13 266 272 279
    (span_join9 highLayer13 266 269 272
    (span_join9 highLayer13 266 267 269
    hiLevel13_266
    (span_join9 highLayer13 267 268 269
    hiLevel13_267
    hiLevel13_268))
    (span_join9 highLayer13 269 270 272
    hiLevel13_269
    (span_join9 highLayer13 270 271 272
    hiLevel13_270
    hiLevel13_271)))
    (span_join9 highLayer13 272 275 279
    (span_join9 highLayer13 272 273 275
    hiLevel13_272
    (span_join9 highLayer13 273 274 275
    hiLevel13_273
    hiLevel13_274))
    (span_join9 highLayer13 275 277 279
    (span_join9 highLayer13 275 276 277
    hiLevel13_275
    hiLevel13_276)
    (span_join9 highLayer13 277 278 279
    hiLevel13_277
    hiLevel13_278)))))
    (span_join9 highLayer13 279 292 305
    (span_join9 highLayer13 279 285 292
    (span_join9 highLayer13 279 282 285
    (span_join9 highLayer13 279 280 282
    hiLevel13_279
    (span_join9 highLayer13 280 281 282
    hiLevel13_280
    hiLevel13_281))
    (span_join9 highLayer13 282 283 285
    hiLevel13_282
    (span_join9 highLayer13 283 284 285
    hiLevel13_283
    hiLevel13_284)))
    (span_join9 highLayer13 285 288 292
    (span_join9 highLayer13 285 286 288
    hiLevel13_285
    (span_join9 highLayer13 286 287 288
    hiLevel13_286
    hiLevel13_287))
    (span_join9 highLayer13 288 290 292
    (span_join9 highLayer13 288 289 290
    hiLevel13_288
    hiLevel13_289)
    (span_join9 highLayer13 290 291 292
    hiLevel13_290
    hiLevel13_291))))
    (span_join9 highLayer13 292 298 305
    (span_join9 highLayer13 292 295 298
    (span_join9 highLayer13 292 293 295
    hiLevel13_292
    (span_join9 highLayer13 293 294 295
    hiLevel13_293
    hiLevel13_294))
    (span_join9 highLayer13 295 296 298
    hiLevel13_295
    (span_join9 highLayer13 296 297 298
    hiLevel13_296
    hiLevel13_297)))
    (span_join9 highLayer13 298 301 305
    (span_join9 highLayer13 298 299 301
    hiLevel13_298
    (span_join9 highLayer13 299 300 301
    hiLevel13_299
    hiLevel13_300))
    (span_join9 highLayer13 301 303 305
    (span_join9 highLayer13 301 302 303
    hiLevel13_301
    hiLevel13_302)
    (span_join9 highLayer13 303 304 305
    hiLevel13_303
    hiLevel13_304)))))))
    (span_join9 highLayer13 305 357 409
    (span_join9 highLayer13 305 331 357
    (span_join9 highLayer13 305 318 331
    (span_join9 highLayer13 305 311 318
    (span_join9 highLayer13 305 308 311
    (span_join9 highLayer13 305 306 308
    hiLevel13_305
    (span_join9 highLayer13 306 307 308
    hiLevel13_306
    hiLevel13_307))
    (span_join9 highLayer13 308 309 311
    hiLevel13_308
    (span_join9 highLayer13 309 310 311
    hiLevel13_309
    hiLevel13_310)))
    (span_join9 highLayer13 311 314 318
    (span_join9 highLayer13 311 312 314
    hiLevel13_311
    (span_join9 highLayer13 312 313 314
    hiLevel13_312
    hiLevel13_313))
    (span_join9 highLayer13 314 316 318
    (span_join9 highLayer13 314 315 316
    hiLevel13_314
    hiLevel13_315)
    (span_join9 highLayer13 316 317 318
    hiLevel13_316
    hiLevel13_317))))
    (span_join9 highLayer13 318 324 331
    (span_join9 highLayer13 318 321 324
    (span_join9 highLayer13 318 319 321
    hiLevel13_318
    (span_join9 highLayer13 319 320 321
    hiLevel13_319
    hiLevel13_320))
    (span_join9 highLayer13 321 322 324
    hiLevel13_321
    (span_join9 highLayer13 322 323 324
    hiLevel13_322
    hiLevel13_323)))
    (span_join9 highLayer13 324 327 331
    (span_join9 highLayer13 324 325 327
    hiLevel13_324
    (span_join9 highLayer13 325 326 327
    hiLevel13_325
    hiLevel13_326))
    (span_join9 highLayer13 327 329 331
    (span_join9 highLayer13 327 328 329
    hiLevel13_327
    hiLevel13_328)
    (span_join9 highLayer13 329 330 331
    hiLevel13_329
    hiLevel13_330)))))
    (span_join9 highLayer13 331 344 357
    (span_join9 highLayer13 331 337 344
    (span_join9 highLayer13 331 334 337
    (span_join9 highLayer13 331 332 334
    hiLevel13_331
    (span_join9 highLayer13 332 333 334
    hiLevel13_332
    hiLevel13_333))
    (span_join9 highLayer13 334 335 337
    hiLevel13_334
    (span_join9 highLayer13 335 336 337
    hiLevel13_335
    hiLevel13_336)))
    (span_join9 highLayer13 337 340 344
    (span_join9 highLayer13 337 338 340
    hiLevel13_337
    (span_join9 highLayer13 338 339 340
    hiLevel13_338
    hiLevel13_339))
    (span_join9 highLayer13 340 342 344
    (span_join9 highLayer13 340 341 342
    hiLevel13_340
    hiLevel13_341)
    (span_join9 highLayer13 342 343 344
    hiLevel13_342
    hiLevel13_343))))
    (span_join9 highLayer13 344 350 357
    (span_join9 highLayer13 344 347 350
    (span_join9 highLayer13 344 345 347
    hiLevel13_344
    (span_join9 highLayer13 345 346 347
    hiLevel13_345
    hiLevel13_346))
    (span_join9 highLayer13 347 348 350
    hiLevel13_347
    (span_join9 highLayer13 348 349 350
    hiLevel13_348
    hiLevel13_349)))
    (span_join9 highLayer13 350 353 357
    (span_join9 highLayer13 350 351 353
    hiLevel13_350
    (span_join9 highLayer13 351 352 353
    hiLevel13_351
    hiLevel13_352))
    (span_join9 highLayer13 353 355 357
    (span_join9 highLayer13 353 354 355
    hiLevel13_353
    hiLevel13_354)
    (span_join9 highLayer13 355 356 357
    hiLevel13_355
    hiLevel13_356))))))
    (span_join9 highLayer13 357 383 409
    (span_join9 highLayer13 357 370 383
    (span_join9 highLayer13 357 363 370
    (span_join9 highLayer13 357 360 363
    (span_join9 highLayer13 357 358 360
    hiLevel13_357
    (span_join9 highLayer13 358 359 360
    hiLevel13_358
    hiLevel13_359))
    (span_join9 highLayer13 360 361 363
    hiLevel13_360
    (span_join9 highLayer13 361 362 363
    hiLevel13_361
    hiLevel13_362)))
    (span_join9 highLayer13 363 366 370
    (span_join9 highLayer13 363 364 366
    hiLevel13_363
    (span_join9 highLayer13 364 365 366
    hiLevel13_364
    hiLevel13_365))
    (span_join9 highLayer13 366 368 370
    (span_join9 highLayer13 366 367 368
    hiLevel13_366
    hiLevel13_367)
    (span_join9 highLayer13 368 369 370
    hiLevel13_368
    hiLevel13_369))))
    (span_join9 highLayer13 370 376 383
    (span_join9 highLayer13 370 373 376
    (span_join9 highLayer13 370 371 373
    hiLevel13_370
    (span_join9 highLayer13 371 372 373
    hiLevel13_371
    hiLevel13_372))
    (span_join9 highLayer13 373 374 376
    hiLevel13_373
    (span_join9 highLayer13 374 375 376
    hiLevel13_374
    hiLevel13_375)))
    (span_join9 highLayer13 376 379 383
    (span_join9 highLayer13 376 377 379
    hiLevel13_376
    (span_join9 highLayer13 377 378 379
    hiLevel13_377
    hiLevel13_378))
    (span_join9 highLayer13 379 381 383
    (span_join9 highLayer13 379 380 381
    hiLevel13_379
    hiLevel13_380)
    (span_join9 highLayer13 381 382 383
    hiLevel13_381
    hiLevel13_382)))))
    (span_join9 highLayer13 383 396 409
    (span_join9 highLayer13 383 389 396
    (span_join9 highLayer13 383 386 389
    (span_join9 highLayer13 383 384 386
    hiLevel13_383
    (span_join9 highLayer13 384 385 386
    hiLevel13_384
    hiLevel13_385))
    (span_join9 highLayer13 386 387 389
    hiLevel13_386
    (span_join9 highLayer13 387 388 389
    hiLevel13_387
    hiLevel13_388)))
    (span_join9 highLayer13 389 392 396
    (span_join9 highLayer13 389 390 392
    hiLevel13_389
    (span_join9 highLayer13 390 391 392
    hiLevel13_390
    hiLevel13_391))
    (span_join9 highLayer13 392 394 396
    (span_join9 highLayer13 392 393 394
    hiLevel13_392
    hiLevel13_393)
    (span_join9 highLayer13 394 395 396
    hiLevel13_394
    hiLevel13_395))))
    (span_join9 highLayer13 396 402 409
    (span_join9 highLayer13 396 399 402
    (span_join9 highLayer13 396 397 399
    hiLevel13_396
    (span_join9 highLayer13 397 398 399
    hiLevel13_397
    hiLevel13_398))
    (span_join9 highLayer13 399 400 402
    hiLevel13_399
    (span_join9 highLayer13 400 401 402
    hiLevel13_400
    hiLevel13_401)))
    (span_join9 highLayer13 402 405 409
    (span_join9 highLayer13 402 403 405
    hiLevel13_402
    (span_join9 highLayer13 403 404 405
    hiLevel13_403
    hiLevel13_404))
    (span_join9 highLayer13 405 407 409
    (span_join9 highLayer13 405 406 407
    hiLevel13_405
    hiLevel13_406)
    (span_join9 highLayer13 407 408 409
    hiLevel13_407
    hiLevel13_408))))))))
    (span_join9 highLayer13 409 513 618
    (span_join9 highLayer13 409 461 513
    (span_join9 highLayer13 409 435 461
    (span_join9 highLayer13 409 422 435
    (span_join9 highLayer13 409 415 422
    (span_join9 highLayer13 409 412 415
    (span_join9 highLayer13 409 410 412
    hiLevel13_409
    (span_join9 highLayer13 410 411 412
    hiLevel13_410
    hiLevel13_411))
    (span_join9 highLayer13 412 413 415
    hiLevel13_412
    (span_join9 highLayer13 413 414 415
    hiLevel13_413
    hiLevel13_414)))
    (span_join9 highLayer13 415 418 422
    (span_join9 highLayer13 415 416 418
    hiLevel13_415
    (span_join9 highLayer13 416 417 418
    hiLevel13_416
    hiLevel13_417))
    (span_join9 highLayer13 418 420 422
    (span_join9 highLayer13 418 419 420
    hiLevel13_418
    hiLevel13_419)
    (span_join9 highLayer13 420 421 422
    hiLevel13_420
    hiLevel13_421))))
    (span_join9 highLayer13 422 428 435
    (span_join9 highLayer13 422 425 428
    (span_join9 highLayer13 422 423 425
    hiLevel13_422
    (span_join9 highLayer13 423 424 425
    hiLevel13_423
    hiLevel13_424))
    (span_join9 highLayer13 425 426 428
    hiLevel13_425
    (span_join9 highLayer13 426 427 428
    hiLevel13_426
    hiLevel13_427)))
    (span_join9 highLayer13 428 431 435
    (span_join9 highLayer13 428 429 431
    hiLevel13_428
    (span_join9 highLayer13 429 430 431
    hiLevel13_429
    hiLevel13_430))
    (span_join9 highLayer13 431 433 435
    (span_join9 highLayer13 431 432 433
    hiLevel13_431
    hiLevel13_432)
    (span_join9 highLayer13 433 434 435
    hiLevel13_433
    hiLevel13_434)))))
    (span_join9 highLayer13 435 448 461
    (span_join9 highLayer13 435 441 448
    (span_join9 highLayer13 435 438 441
    (span_join9 highLayer13 435 436 438
    hiLevel13_435
    (span_join9 highLayer13 436 437 438
    hiLevel13_436
    hiLevel13_437))
    (span_join9 highLayer13 438 439 441
    hiLevel13_438
    (span_join9 highLayer13 439 440 441
    hiLevel13_439
    hiLevel13_440)))
    (span_join9 highLayer13 441 444 448
    (span_join9 highLayer13 441 442 444
    hiLevel13_441
    (span_join9 highLayer13 442 443 444
    hiLevel13_442
    hiLevel13_443))
    (span_join9 highLayer13 444 446 448
    (span_join9 highLayer13 444 445 446
    hiLevel13_444
    hiLevel13_445)
    (span_join9 highLayer13 446 447 448
    hiLevel13_446
    hiLevel13_447))))
    (span_join9 highLayer13 448 454 461
    (span_join9 highLayer13 448 451 454
    (span_join9 highLayer13 448 449 451
    hiLevel13_448
    (span_join9 highLayer13 449 450 451
    hiLevel13_449
    hiLevel13_450))
    (span_join9 highLayer13 451 452 454
    hiLevel13_451
    (span_join9 highLayer13 452 453 454
    hiLevel13_452
    hiLevel13_453)))
    (span_join9 highLayer13 454 457 461
    (span_join9 highLayer13 454 455 457
    hiLevel13_454
    (span_join9 highLayer13 455 456 457
    hiLevel13_455
    hiLevel13_456))
    (span_join9 highLayer13 457 459 461
    (span_join9 highLayer13 457 458 459
    hiLevel13_457
    hiLevel13_458)
    (span_join9 highLayer13 459 460 461
    hiLevel13_459
    hiLevel13_460))))))
    (span_join9 highLayer13 461 487 513
    (span_join9 highLayer13 461 474 487
    (span_join9 highLayer13 461 467 474
    (span_join9 highLayer13 461 464 467
    (span_join9 highLayer13 461 462 464
    hiLevel13_461
    (span_join9 highLayer13 462 463 464
    hiLevel13_462
    hiLevel13_463))
    (span_join9 highLayer13 464 465 467
    hiLevel13_464
    (span_join9 highLayer13 465 466 467
    hiLevel13_465
    hiLevel13_466)))
    (span_join9 highLayer13 467 470 474
    (span_join9 highLayer13 467 468 470
    hiLevel13_467
    (span_join9 highLayer13 468 469 470
    hiLevel13_468
    hiLevel13_469))
    (span_join9 highLayer13 470 472 474
    (span_join9 highLayer13 470 471 472
    hiLevel13_470
    hiLevel13_471)
    (span_join9 highLayer13 472 473 474
    hiLevel13_472
    hiLevel13_473))))
    (span_join9 highLayer13 474 480 487
    (span_join9 highLayer13 474 477 480
    (span_join9 highLayer13 474 475 477
    hiLevel13_474
    (span_join9 highLayer13 475 476 477
    hiLevel13_475
    hiLevel13_476))
    (span_join9 highLayer13 477 478 480
    hiLevel13_477
    (span_join9 highLayer13 478 479 480
    hiLevel13_478
    hiLevel13_479)))
    (span_join9 highLayer13 480 483 487
    (span_join9 highLayer13 480 481 483
    hiLevel13_480
    (span_join9 highLayer13 481 482 483
    hiLevel13_481
    hiLevel13_482))
    (span_join9 highLayer13 483 485 487
    (span_join9 highLayer13 483 484 485
    hiLevel13_483
    hiLevel13_484)
    (span_join9 highLayer13 485 486 487
    hiLevel13_485
    hiLevel13_486)))))
    (span_join9 highLayer13 487 500 513
    (span_join9 highLayer13 487 493 500
    (span_join9 highLayer13 487 490 493
    (span_join9 highLayer13 487 488 490
    hiLevel13_487
    (span_join9 highLayer13 488 489 490
    hiLevel13_488
    hiLevel13_489))
    (span_join9 highLayer13 490 491 493
    hiLevel13_490
    (span_join9 highLayer13 491 492 493
    hiLevel13_491
    hiLevel13_492)))
    (span_join9 highLayer13 493 496 500
    (span_join9 highLayer13 493 494 496
    hiLevel13_493
    (span_join9 highLayer13 494 495 496
    hiLevel13_494
    hiLevel13_495))
    (span_join9 highLayer13 496 498 500
    (span_join9 highLayer13 496 497 498
    hiLevel13_496
    hiLevel13_497)
    (span_join9 highLayer13 498 499 500
    hiLevel13_498
    hiLevel13_499))))
    (span_join9 highLayer13 500 506 513
    (span_join9 highLayer13 500 503 506
    (span_join9 highLayer13 500 501 503
    hiLevel13_500
    (span_join9 highLayer13 501 502 503
    hiLevel13_501
    hiLevel13_502))
    (span_join9 highLayer13 503 504 506
    hiLevel13_503
    (span_join9 highLayer13 504 505 506
    hiLevel13_504
    hiLevel13_505)))
    (span_join9 highLayer13 506 509 513
    (span_join9 highLayer13 506 507 509
    hiLevel13_506
    (span_join9 highLayer13 507 508 509
    hiLevel13_507
    hiLevel13_508))
    (span_join9 highLayer13 509 511 513
    (span_join9 highLayer13 509 510 511
    hiLevel13_509
    hiLevel13_510)
    (span_join9 highLayer13 511 512 513
    hiLevel13_511
    hiLevel13_512)))))))
    (span_join9 highLayer13 513 565 618
    (span_join9 highLayer13 513 539 565
    (span_join9 highLayer13 513 526 539
    (span_join9 highLayer13 513 519 526
    (span_join9 highLayer13 513 516 519
    (span_join9 highLayer13 513 514 516
    hiLevel13_513
    (span_join9 highLayer13 514 515 516
    hiLevel13_514
    hiLevel13_515))
    (span_join9 highLayer13 516 517 519
    hiLevel13_516
    (span_join9 highLayer13 517 518 519
    hiLevel13_517
    hiLevel13_518)))
    (span_join9 highLayer13 519 522 526
    (span_join9 highLayer13 519 520 522
    hiLevel13_519
    (span_join9 highLayer13 520 521 522
    hiLevel13_520
    hiLevel13_521))
    (span_join9 highLayer13 522 524 526
    (span_join9 highLayer13 522 523 524
    hiLevel13_522
    hiLevel13_523)
    (span_join9 highLayer13 524 525 526
    hiLevel13_524
    hiLevel13_525))))
    (span_join9 highLayer13 526 532 539
    (span_join9 highLayer13 526 529 532
    (span_join9 highLayer13 526 527 529
    hiLevel13_526
    (span_join9 highLayer13 527 528 529
    hiLevel13_527
    hiLevel13_528))
    (span_join9 highLayer13 529 530 532
    hiLevel13_529
    (span_join9 highLayer13 530 531 532
    hiLevel13_530
    hiLevel13_531)))
    (span_join9 highLayer13 532 535 539
    (span_join9 highLayer13 532 533 535
    hiLevel13_532
    (span_join9 highLayer13 533 534 535
    hiLevel13_533
    hiLevel13_534))
    (span_join9 highLayer13 535 537 539
    (span_join9 highLayer13 535 536 537
    hiLevel13_535
    hiLevel13_536)
    (span_join9 highLayer13 537 538 539
    hiLevel13_537
    hiLevel13_538)))))
    (span_join9 highLayer13 539 552 565
    (span_join9 highLayer13 539 545 552
    (span_join9 highLayer13 539 542 545
    (span_join9 highLayer13 539 540 542
    hiLevel13_539
    (span_join9 highLayer13 540 541 542
    hiLevel13_540
    hiLevel13_541))
    (span_join9 highLayer13 542 543 545
    hiLevel13_542
    (span_join9 highLayer13 543 544 545
    hiLevel13_543
    hiLevel13_544)))
    (span_join9 highLayer13 545 548 552
    (span_join9 highLayer13 545 546 548
    hiLevel13_545
    (span_join9 highLayer13 546 547 548
    hiLevel13_546
    hiLevel13_547))
    (span_join9 highLayer13 548 550 552
    (span_join9 highLayer13 548 549 550
    hiLevel13_548
    hiLevel13_549)
    (span_join9 highLayer13 550 551 552
    hiLevel13_550
    hiLevel13_551))))
    (span_join9 highLayer13 552 558 565
    (span_join9 highLayer13 552 555 558
    (span_join9 highLayer13 552 553 555
    hiLevel13_552
    (span_join9 highLayer13 553 554 555
    hiLevel13_553
    hiLevel13_554))
    (span_join9 highLayer13 555 556 558
    hiLevel13_555
    (span_join9 highLayer13 556 557 558
    hiLevel13_556
    hiLevel13_557)))
    (span_join9 highLayer13 558 561 565
    (span_join9 highLayer13 558 559 561
    hiLevel13_558
    (span_join9 highLayer13 559 560 561
    hiLevel13_559
    hiLevel13_560))
    (span_join9 highLayer13 561 563 565
    (span_join9 highLayer13 561 562 563
    hiLevel13_561
    hiLevel13_562)
    (span_join9 highLayer13 563 564 565
    hiLevel13_563
    hiLevel13_564))))))
    (span_join9 highLayer13 565 591 618
    (span_join9 highLayer13 565 578 591
    (span_join9 highLayer13 565 571 578
    (span_join9 highLayer13 565 568 571
    (span_join9 highLayer13 565 566 568
    hiLevel13_565
    (span_join9 highLayer13 566 567 568
    hiLevel13_566
    hiLevel13_567))
    (span_join9 highLayer13 568 569 571
    hiLevel13_568
    (span_join9 highLayer13 569 570 571
    hiLevel13_569
    hiLevel13_570)))
    (span_join9 highLayer13 571 574 578
    (span_join9 highLayer13 571 572 574
    hiLevel13_571
    (span_join9 highLayer13 572 573 574
    hiLevel13_572
    hiLevel13_573))
    (span_join9 highLayer13 574 576 578
    (span_join9 highLayer13 574 575 576
    hiLevel13_574
    hiLevel13_575)
    (span_join9 highLayer13 576 577 578
    hiLevel13_576
    hiLevel13_577))))
    (span_join9 highLayer13 578 584 591
    (span_join9 highLayer13 578 581 584
    (span_join9 highLayer13 578 579 581
    hiLevel13_578
    (span_join9 highLayer13 579 580 581
    hiLevel13_579
    hiLevel13_580))
    (span_join9 highLayer13 581 582 584
    hiLevel13_581
    (span_join9 highLayer13 582 583 584
    hiLevel13_582
    hiLevel13_583)))
    (span_join9 highLayer13 584 587 591
    (span_join9 highLayer13 584 585 587
    hiLevel13_584
    (span_join9 highLayer13 585 586 587
    hiLevel13_585
    hiLevel13_586))
    (span_join9 highLayer13 587 589 591
    (span_join9 highLayer13 587 588 589
    hiLevel13_587
    hiLevel13_588)
    (span_join9 highLayer13 589 590 591
    hiLevel13_589
    hiLevel13_590)))))
    (span_join9 highLayer13 591 604 618
    (span_join9 highLayer13 591 597 604
    (span_join9 highLayer13 591 594 597
    (span_join9 highLayer13 591 592 594
    hiLevel13_591
    (span_join9 highLayer13 592 593 594
    hiLevel13_592
    hiLevel13_593))
    (span_join9 highLayer13 594 595 597
    hiLevel13_594
    (span_join9 highLayer13 595 596 597
    hiLevel13_595
    hiLevel13_596)))
    (span_join9 highLayer13 597 600 604
    (span_join9 highLayer13 597 598 600
    hiLevel13_597
    (span_join9 highLayer13 598 599 600
    hiLevel13_598
    hiLevel13_599))
    (span_join9 highLayer13 600 602 604
    (span_join9 highLayer13 600 601 602
    hiLevel13_600
    hiLevel13_601)
    (span_join9 highLayer13 602 603 604
    hiLevel13_602
    hiLevel13_603))))
    (span_join9 highLayer13 604 611 618
    (span_join9 highLayer13 604 607 611
    (span_join9 highLayer13 604 605 607
    hiLevel13_604
    (span_join9 highLayer13 605 606 607
    hiLevel13_605
    hiLevel13_606))
    (span_join9 highLayer13 607 609 611
    (span_join9 highLayer13 607 608 609
    hiLevel13_607
    hiLevel13_608)
    (span_join9 highLayer13 609 610 611
    hiLevel13_609
    hiLevel13_610)))
    (span_join9 highLayer13 611 614 618
    (span_join9 highLayer13 611 612 614
    hiLevel13_611
    (span_join9 highLayer13 612 613 614
    hiLevel13_612
    hiLevel13_613))
    (span_join9 highLayer13 614 616 618
    (span_join9 highLayer13 614 615 616
    hiLevel13_614
    hiLevel13_615)
    (span_join9 highLayer13 616 617 618
    hiLevel13_616
    hiLevel13_617)))))))))
#print axioms long_2112_row13
#print axioms low13Level130
#print axioms low13Level200
#print axioms low13Level165
#print axioms low13Level13
#print axioms low13Level14
#print axioms low13Level15
#print axioms low13Level16
#print axioms low13Level17
#print axioms low13Level18
#print axioms low13Level19
#print axioms low13Level20
#print axioms low13Level21
#print axioms low13Level22
#print axioms low13Level23
#print axioms low13Level24
#print axioms low13Level25
#print axioms low13Level26
#print axioms low13Level27
#print axioms low13Level28
#print axioms low13Level29
#print axioms low13Level30
#print axioms low13Level31
#print axioms low13Level32
#print axioms low13Level33
#print axioms low13Level34
#print axioms low13Level35
#print axioms low13Level36
#print axioms low13Level37
#print axioms low13Level38
#print axioms low13Level39
#print axioms low13Level40
#print axioms low13Level41
#print axioms low13Level42
#print axioms low13Level43
#print axioms low13Level44
#print axioms low13Level45
#print axioms low13Level46
#print axioms low13Level47
#print axioms low13Level48
#print axioms low13Level49
#print axioms low13Level50
#print axioms low13Level51
#print axioms low13Level52
#print axioms low13Level53
#print axioms low13Level54
#print axioms low13Level55
#print axioms low13Level56
#print axioms low13Level57
#print axioms low13Level58
#print axioms low13Level59
#print axioms low13Level60
#print axioms low13Level61
#print axioms low13Level62
#print axioms low13Level63
#print axioms low13Level64
#print axioms low13Level65
#print axioms low13Level66
#print axioms low13Level67
#print axioms low13Level68
#print axioms low13Level69
#print axioms low13Level70
#print axioms low13Level71
#print axioms low13Level72
#print axioms low13Level73
#print axioms low13Level74
#print axioms low13Level75
#print axioms low13Level76
#print axioms low13Level77
#print axioms low13Level78
#print axioms low13Level79
#print axioms low13Level80
#print axioms low13Level81
#print axioms low13Level82
#print axioms low13Level83
#print axioms low13Level84
#print axioms low13Level85
#print axioms low13Level86
#print axioms low13Level87
#print axioms low13Level88
#print axioms low13Level89
#print axioms low13Level90
#print axioms low13Level91
#print axioms low13Level92
#print axioms low13Level93
#print axioms low13Level94
#print axioms low13Level95
#print axioms low13Level96
#print axioms low13Level97
#print axioms low13Level98
#print axioms low13Level99
#print axioms low13Level100
#print axioms low13Level101
#print axioms low13Level102
#print axioms low13Level103
#print axioms low13Level104
#print axioms low13Level105
#print axioms low13Level106
#print axioms low13Level107
#print axioms low13Level108
#print axioms low13Level109
#print axioms low13Level110
#print axioms low13Level111
#print axioms low13Level112
#print axioms low13Level113
#print axioms low13Level114
#print axioms low13Level115
#print axioms low13Level116
#print axioms low13Level117
#print axioms low13Level118
#print axioms low13Level119
#print axioms low13Level120
#print axioms low13Level121
#print axioms low13Level122
#print axioms low13Level123
#print axioms low13Level124
#print axioms low13Level125
#print axioms low13Level126
#print axioms low13Level127
#print axioms low13Level128
#print axioms low13Level129
#print axioms low13Level131
#print axioms low13Level132
#print axioms low13Level133
#print axioms low13Level134
#print axioms low13Level135
#print axioms low13Level136
#print axioms low13Level137
#print axioms low13Level138
#print axioms low13Level139
#print axioms low13Level140
#print axioms low13Level141
#print axioms low13Level142
#print axioms low13Level143
#print axioms low13Level144
#print axioms low13Level145
#print axioms low13Level146
#print axioms low13Level147
#print axioms low13Level148
#print axioms low13Level149
#print axioms low13Level150
#print axioms low13Level151
#print axioms low13Level152
#print axioms low13Level153
#print axioms low13Level154
#print axioms low13Level155
#print axioms low13Level156
#print axioms low13Level157
#print axioms low13Level158
#print axioms low13Level159
#print axioms low13Level160
#print axioms low13Level161
#print axioms low13Level162
#print axioms low13Level163
#print axioms low13Level164
#print axioms low13Level166
#print axioms low13Level167
#print axioms low13Level168
#print axioms low13Level169
#print axioms low13Level170
#print axioms low13Level171
#print axioms low13Level172
#print axioms low13Level173
#print axioms low13Level174
#print axioms low13Level175
#print axioms low13Level176
#print axioms low13Level177
#print axioms low13Level178
#print axioms low13Level179
#print axioms low13Level180
#print axioms low13Level181
#print axioms low13Level182
#print axioms low13Level183
#print axioms low13Level184
#print axioms low13Level185
#print axioms low13Level186
#print axioms low13Level187
#print axioms low13Level188
#print axioms low13Level189
#print axioms low13Level190
#print axioms low13Level191
#print axioms low13Level192
#print axioms low13Level193
#print axioms low13Level194
#print axioms low13Level195
#print axioms low13Level196
#print axioms low13Level197
#print axioms low13Level198
#print axioms low13Level199
#print axioms hiLevel13_201
#print axioms hiLevel13_202
#print axioms hiLevel13_203
#print axioms hiLevel13_204
#print axioms hiLevel13_205
#print axioms hiLevel13_206
#print axioms hiLevel13_207
#print axioms hiLevel13_208
#print axioms hiLevel13_209
#print axioms hiLevel13_210
#print axioms hiLevel13_211
#print axioms hiLevel13_212
#print axioms hiLevel13_213
#print axioms hiLevel13_214
#print axioms hiLevel13_215
#print axioms hiLevel13_216
#print axioms hiLevel13_217
#print axioms hiLevel13_218
#print axioms hiLevel13_219
#print axioms hiLevel13_220
#print axioms hiLevel13_221
#print axioms hiLevel13_222
#print axioms hiLevel13_223
#print axioms hiLevel13_224
#print axioms hiLevel13_225
#print axioms hiLevel13_226
#print axioms hiLevel13_227
#print axioms hiLevel13_228
#print axioms hiLevel13_229
#print axioms hiLevel13_230
#print axioms hiLevel13_231
#print axioms hiLevel13_232
#print axioms hiLevel13_233
#print axioms hiLevel13_234
#print axioms hiLevel13_235
#print axioms hiLevel13_236
#print axioms hiLevel13_237
#print axioms hiLevel13_238
#print axioms hiLevel13_239
#print axioms hiLevel13_240
#print axioms hiLevel13_241
#print axioms hiLevel13_242
#print axioms hiLevel13_243
#print axioms hiLevel13_244
#print axioms hiLevel13_245
#print axioms hiLevel13_246
#print axioms hiLevel13_247
#print axioms hiLevel13_248
#print axioms hiLevel13_249
#print axioms hiLevel13_250
#print axioms hiLevel13_251
#print axioms hiLevel13_252
#print axioms hiLevel13_253
#print axioms hiLevel13_254
#print axioms hiLevel13_255
#print axioms hiLevel13_256
#print axioms hiLevel13_257
#print axioms hiLevel13_258
#print axioms hiLevel13_259
#print axioms hiLevel13_260
#print axioms hiLevel13_261
#print axioms hiLevel13_262
#print axioms hiLevel13_263
#print axioms hiLevel13_264
#print axioms hiLevel13_265
#print axioms hiLevel13_266
#print axioms hiLevel13_267
#print axioms hiLevel13_268
#print axioms hiLevel13_269
#print axioms hiLevel13_270
#print axioms hiLevel13_271
#print axioms hiLevel13_272
#print axioms hiLevel13_273
#print axioms hiLevel13_274
#print axioms hiLevel13_275
#print axioms hiLevel13_276
#print axioms hiLevel13_277
#print axioms hiLevel13_278
#print axioms hiLevel13_279
#print axioms hiLevel13_280
#print axioms hiLevel13_281
#print axioms hiLevel13_282
#print axioms hiLevel13_283
#print axioms hiLevel13_284
#print axioms hiLevel13_285
#print axioms hiLevel13_286
#print axioms hiLevel13_287
#print axioms hiLevel13_288
#print axioms hiLevel13_289
#print axioms hiLevel13_290
#print axioms hiLevel13_291
#print axioms hiLevel13_292
#print axioms hiLevel13_293
#print axioms hiLevel13_294
#print axioms hiLevel13_295
#print axioms hiLevel13_296
#print axioms hiLevel13_297
#print axioms hiLevel13_298
#print axioms hiLevel13_299
#print axioms hiLevel13_300
#print axioms hiLevel13_301
#print axioms hiLevel13_302
#print axioms hiLevel13_303
#print axioms hiLevel13_304
#print axioms hiLevel13_305
#print axioms hiLevel13_306
#print axioms hiLevel13_307
#print axioms hiLevel13_308
#print axioms hiLevel13_309
#print axioms hiLevel13_310
#print axioms hiLevel13_311
#print axioms hiLevel13_312
#print axioms hiLevel13_313
#print axioms hiLevel13_314
#print axioms hiLevel13_315
#print axioms hiLevel13_316
#print axioms hiLevel13_317
#print axioms hiLevel13_318
#print axioms hiLevel13_319
#print axioms hiLevel13_320
#print axioms hiLevel13_321
#print axioms hiLevel13_322
#print axioms hiLevel13_323
#print axioms hiLevel13_324
#print axioms hiLevel13_325
#print axioms hiLevel13_326
#print axioms hiLevel13_327
#print axioms hiLevel13_328
#print axioms hiLevel13_329
#print axioms hiLevel13_330
#print axioms hiLevel13_331
#print axioms hiLevel13_332
#print axioms hiLevel13_333
#print axioms hiLevel13_334
#print axioms hiLevel13_335
#print axioms hiLevel13_336
#print axioms hiLevel13_337
#print axioms hiLevel13_338
#print axioms hiLevel13_339
#print axioms hiLevel13_340
#print axioms hiLevel13_341
#print axioms hiLevel13_342
#print axioms hiLevel13_343
#print axioms hiLevel13_344
#print axioms hiLevel13_345
#print axioms hiLevel13_346
#print axioms hiLevel13_347
#print axioms hiLevel13_348
#print axioms hiLevel13_349
#print axioms hiLevel13_350
#print axioms hiLevel13_351
#print axioms hiLevel13_352
#print axioms hiLevel13_353
#print axioms hiLevel13_354
#print axioms hiLevel13_355
#print axioms hiLevel13_356
#print axioms hiLevel13_357
#print axioms hiLevel13_358
#print axioms hiLevel13_359
#print axioms hiLevel13_360
#print axioms hiLevel13_361
#print axioms hiLevel13_362
#print axioms hiLevel13_363
#print axioms hiLevel13_364
#print axioms hiLevel13_365
#print axioms hiLevel13_366
#print axioms hiLevel13_367
#print axioms hiLevel13_368
#print axioms hiLevel13_369
#print axioms hiLevel13_370
#print axioms hiLevel13_371
#print axioms hiLevel13_372
#print axioms hiLevel13_373
#print axioms hiLevel13_374
#print axioms hiLevel13_375
#print axioms hiLevel13_376
#print axioms hiLevel13_377
#print axioms hiLevel13_378
#print axioms hiLevel13_379
#print axioms hiLevel13_380
#print axioms hiLevel13_381
#print axioms hiLevel13_382
#print axioms hiLevel13_383
#print axioms hiLevel13_384
#print axioms hiLevel13_385
#print axioms hiLevel13_386
#print axioms hiLevel13_387
#print axioms hiLevel13_388
#print axioms hiLevel13_389
#print axioms hiLevel13_390
#print axioms hiLevel13_391
#print axioms hiLevel13_392
#print axioms hiLevel13_393
#print axioms hiLevel13_394
#print axioms hiLevel13_395
#print axioms hiLevel13_396
#print axioms hiLevel13_397
#print axioms hiLevel13_398
#print axioms hiLevel13_399
#print axioms hiLevel13_400
#print axioms hiLevel13_401
#print axioms hiLevel13_402
#print axioms hiLevel13_403
#print axioms hiLevel13_404
#print axioms hiLevel13_405
#print axioms hiLevel13_406
#print axioms hiLevel13_407
#print axioms hiLevel13_408
#print axioms hiLevel13_409
#print axioms hiLevel13_410
#print axioms hiLevel13_411
#print axioms hiLevel13_412
#print axioms hiLevel13_413
#print axioms hiLevel13_414
#print axioms hiLevel13_415
#print axioms hiLevel13_416
#print axioms hiLevel13_417
#print axioms hiLevel13_418
#print axioms hiLevel13_419
#print axioms hiLevel13_420
#print axioms hiLevel13_421
#print axioms hiLevel13_422
#print axioms hiLevel13_423
#print axioms hiLevel13_424
#print axioms hiLevel13_425
#print axioms hiLevel13_426
#print axioms hiLevel13_427
#print axioms hiLevel13_428
#print axioms hiLevel13_429
#print axioms hiLevel13_430
#print axioms hiLevel13_431
#print axioms hiLevel13_432
#print axioms hiLevel13_433
#print axioms hiLevel13_434
#print axioms hiLevel13_435
#print axioms hiLevel13_436
#print axioms hiLevel13_437
#print axioms hiLevel13_438
#print axioms hiLevel13_439
#print axioms hiLevel13_440
#print axioms hiLevel13_441
#print axioms hiLevel13_442
#print axioms hiLevel13_443
#print axioms hiLevel13_444
#print axioms hiLevel13_445
#print axioms hiLevel13_446
#print axioms hiLevel13_447
#print axioms hiLevel13_448
#print axioms hiLevel13_449
#print axioms hiLevel13_450
#print axioms hiLevel13_451
#print axioms hiLevel13_452
#print axioms hiLevel13_453
#print axioms hiLevel13_454
#print axioms hiLevel13_455
#print axioms hiLevel13_456
#print axioms hiLevel13_457
#print axioms hiLevel13_458
#print axioms hiLevel13_459
#print axioms hiLevel13_460
#print axioms hiLevel13_461
#print axioms hiLevel13_462
#print axioms hiLevel13_463
#print axioms hiLevel13_464
#print axioms hiLevel13_465
#print axioms hiLevel13_466
#print axioms hiLevel13_467
#print axioms hiLevel13_468
#print axioms hiLevel13_469
#print axioms hiLevel13_470
#print axioms hiLevel13_471
#print axioms hiLevel13_472
#print axioms hiLevel13_473
#print axioms hiLevel13_474
#print axioms hiLevel13_475
#print axioms hiLevel13_476
#print axioms hiLevel13_477
#print axioms hiLevel13_478
#print axioms hiLevel13_479
#print axioms hiLevel13_480
#print axioms hiLevel13_481
#print axioms hiLevel13_482
#print axioms hiLevel13_483
#print axioms hiLevel13_484
#print axioms hiLevel13_485
#print axioms hiLevel13_486
#print axioms hiLevel13_487
#print axioms hiLevel13_488
#print axioms hiLevel13_489
#print axioms hiLevel13_490
#print axioms hiLevel13_491
#print axioms hiLevel13_492
#print axioms hiLevel13_493
#print axioms hiLevel13_494
#print axioms hiLevel13_495
#print axioms hiLevel13_496
#print axioms hiLevel13_497
#print axioms hiLevel13_498
#print axioms hiLevel13_499
#print axioms hiLevel13_500
#print axioms hiLevel13_501
#print axioms hiLevel13_502
#print axioms hiLevel13_503
#print axioms hiLevel13_504
#print axioms hiLevel13_505
#print axioms hiLevel13_506
#print axioms hiLevel13_507
#print axioms hiLevel13_508
#print axioms hiLevel13_509
#print axioms hiLevel13_510
#print axioms hiLevel13_511
#print axioms hiLevel13_512
#print axioms hiLevel13_513
#print axioms hiLevel13_514
#print axioms hiLevel13_515
#print axioms hiLevel13_516
#print axioms hiLevel13_517
#print axioms hiLevel13_518
#print axioms hiLevel13_519
#print axioms hiLevel13_520
#print axioms hiLevel13_521
#print axioms hiLevel13_522
#print axioms hiLevel13_523
#print axioms hiLevel13_524
#print axioms hiLevel13_525
#print axioms hiLevel13_526
#print axioms hiLevel13_527
#print axioms hiLevel13_528
#print axioms hiLevel13_529
#print axioms hiLevel13_530
#print axioms hiLevel13_531
#print axioms hiLevel13_532
#print axioms hiLevel13_533
#print axioms hiLevel13_534
#print axioms hiLevel13_535
#print axioms hiLevel13_536
#print axioms hiLevel13_537
#print axioms hiLevel13_538
#print axioms hiLevel13_539
#print axioms hiLevel13_540
#print axioms hiLevel13_541
#print axioms hiLevel13_542
#print axioms hiLevel13_543
#print axioms hiLevel13_544
#print axioms hiLevel13_545
#print axioms hiLevel13_546
#print axioms hiLevel13_547
#print axioms hiLevel13_548
#print axioms hiLevel13_549
#print axioms hiLevel13_550
#print axioms hiLevel13_551
#print axioms hiLevel13_552
#print axioms hiLevel13_553
#print axioms hiLevel13_554
#print axioms hiLevel13_555
#print axioms hiLevel13_556
#print axioms hiLevel13_557
#print axioms hiLevel13_558
#print axioms hiLevel13_559
#print axioms hiLevel13_560
#print axioms hiLevel13_561
#print axioms hiLevel13_562
#print axioms hiLevel13_563
#print axioms hiLevel13_564
#print axioms hiLevel13_565
#print axioms hiLevel13_566
#print axioms hiLevel13_567
#print axioms hiLevel13_568
#print axioms hiLevel13_569
#print axioms hiLevel13_570
#print axioms hiLevel13_571
#print axioms hiLevel13_572
#print axioms hiLevel13_573
#print axioms hiLevel13_574
#print axioms hiLevel13_575
#print axioms hiLevel13_576
#print axioms hiLevel13_577
#print axioms hiLevel13_578
#print axioms hiLevel13_579
#print axioms hiLevel13_580
#print axioms hiLevel13_581
#print axioms hiLevel13_582
#print axioms hiLevel13_583
#print axioms hiLevel13_584
#print axioms hiLevel13_585
#print axioms hiLevel13_586
#print axioms hiLevel13_587
#print axioms hiLevel13_588
#print axioms hiLevel13_589
#print axioms hiLevel13_590
#print axioms hiLevel13_591
#print axioms hiLevel13_592
#print axioms hiLevel13_593
#print axioms hiLevel13_594
#print axioms hiLevel13_595
#print axioms hiLevel13_596
#print axioms hiLevel13_597
#print axioms hiLevel13_598
#print axioms hiLevel13_599
#print axioms hiLevel13_600
#print axioms hiLevel13_601
#print axioms hiLevel13_602
#print axioms hiLevel13_603
#print axioms hiLevel13_604
#print axioms hiLevel13_605
#print axioms hiLevel13_606
#print axioms hiLevel13_607
#print axioms hiLevel13_608
#print axioms hiLevel13_609
#print axioms hiLevel13_610
#print axioms hiLevel13_611
#print axioms hiLevel13_612
#print axioms hiLevel13_613
#print axioms hiLevel13_614
#print axioms hiLevel13_615
#print axioms hiLevel13_616
#print axioms hiLevel13_617
#print axioms lowComplete13
#print axioms highComplete13
end OeisA245212
