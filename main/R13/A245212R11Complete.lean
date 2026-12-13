import A245212R10All
import A245212R11Verify
import A245212R11Join
import A245212R11Speed
import A245212R11Calc
import A245212R11Shape
import A245212R11Bridge
import A245212R11Divisor
import A245212R11Gates
import A245212R11Route
import A245212R11Fast0
import A245212R11Fast1
import A245212R11Fast2
import A245212R11Fast3
import A245212R11Fast4
import A245212R11Fast5
import A245212R11Fast6
import A245212R11Sprints
import A245212R11Low13A0
import A245212R11Low25A0
import A245212R11Low26A0
import A245212R11Low42A0
import A245212R11Low45A0
import A245212R11Low46A0
import A245212R11Low53A0
import A245212R11Low54A0
import A245212R11Low55A0
import A245212R11Low72A0
import A245212R11Low86A0
import A245212R11Low86A1
import A245212R11Low87A0
import A245212R11Low130A0
import A245212R11Low130A1
import A245212R11Low130A2
import A245212R11Low130A3
import A245212R11Low130A4
import A245212R11Low130A5
import A245212R11Low130A6
import A245212R11Low130A7
import A245212R11Low165A0
import A245212R11Low165A1
import A245212R11Low165A2
import A245212R11High92
import A245212R11High131
import A245212R11High166
import A245212R11High200
import A245212R11High201
import A245212R11High276
import A245212R11High415

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

set_option maxHeartbeats 60000000
theorem low11Level13 : Span9 layer11 13 14 :=
  spanLayer11 13 26 (by decide +kernel)
  (span_checked9 (testX11 13) 0 26 proof11_13item0)

theorem low11Level14 : Span9 layer11 14 15 :=
  spanLayer11 14 28 (by decide +kernel)
  (span_checked9 (testX11 14) 0 28 proof11_13item1)

theorem low11Level15 : Span9 layer11 15 16 :=
  spanLayer11 15 30 (by decide +kernel)
  (span_checked9 (testX11 15) 0 30 proof11_13item2)

theorem low11Level16 : Span9 layer11 16 17 :=
  spanLayer11 16 32 (by decide +kernel)
  (span_checked9 (testX11 16) 0 32 proof11_13item3)

theorem low11Level17 : Span9 layer11 17 18 :=
  spanLayer11 17 34 (by decide +kernel)
  (span_join9 (testX11 17) 0 13 34
    (span_checked9 (testX11 17) 0 13 proof11_13item4)
    (span_checked9 (testX11 17) 13 21 proof11_13item5))

theorem low11Level18 : Span9 layer11 18 19 :=
  spanLayer11 18 37 (by decide +kernel)
  (span_join9 (testX11 18) 0 5 37
    (span_checked9 (testX11 18) 0 5 proof11_13item6)
    (span_join9 (testX11 18) 5 6 37
    (spanXofY11 18 5 13 70 349 (by decide +kernel)
  (span_join9 (testY11 18 13) 70 176 419
    (span_checked9 (testY11 18 13) 70 106 proof11_13item7)
    (span_checked9 (testY11 18 13) 176 243 proof11_13item8)))
    (span_checked9 (testX11 18) 6 31 proof11_13item9)))

theorem low11Level19 : Span9 layer11 19 20 :=
  spanLayer11 19 39 (by decide +kernel)
  (span_join9 (testX11 19) 0 5 39
    (span_checked9 (testX11 19) 0 5 proof11_13item10)
    (span_join9 (testX11 19) 5 6 39
    (spanXofY11 19 5 13 419 2095 (by decide +kernel)
  (span_join9 (testY11 19 13) 419 516 2514
    (span_join9 (testY11 19 13) 419 439 516
    (span_join9 (testY11 19 13) 419 428 439
    (span_join9 (testY11 19 13) 419 426 428
    (span_checked9 (testY11 19 13) 419 7 proof11_13item11)
    (span_join9 (testY11 19 13) 426 427 428
    (spanYofT11 19 13 426 853 33164 66248 (by decide +kernel)
  sweepPrefix11_19_13_853)
    (span_checked9 (testY11 19 13) 427 1 proof11_13item12)))
    (span_join9 (testY11 19 13) 428 429 439
    (spanYofT11 19 13 428 857 26067 52072 (by decide +kernel)
  sweepPrefix11_19_13_857)
    (span_join9 (testY11 19 13) 429 438 439
    (span_checked9 (testY11 19 13) 429 9 proof11_13item13)
    (spanYofT11 19 13 438 877 12774 25517 (by decide +kernel)
  sweepPrefix11_19_13_877))))
    (span_join9 (testY11 19 13) 439 470 516
    (span_join9 (testY11 19 13) 439 440 470
    (span_checked9 (testY11 19 13) 439 1 proof11_13item14)
    (span_join9 (testY11 19 13) 440 441 470
    (spanYofT11 19 13 440 881 11621 23214 (by decide +kernel)
  sweepPrefix11_19_13_881)
    (span_checked9 (testY11 19 13) 441 29 proof11_13item15)))
    (span_join9 (testY11 19 13) 470 488 516
    (span_join9 (testY11 19 13) 470 476 488
    (span_checked9 (testY11 19 13) 470 6 proof11_13item16)
    (span_checked9 (testY11 19 13) 476 12 proof11_13item17))
    (span_join9 (testY11 19 13) 488 506 516
    (span_checked9 (testY11 19 13) 488 18 proof11_13item18)
    (span_checked9 (testY11 19 13) 506 10 proof11_13item19)))))
    (span_join9 (testY11 19 13) 516 828 2514
    (span_join9 (testY11 19 13) 516 606 828
    (span_join9 (testY11 19 13) 516 546 606
    (span_checked9 (testY11 19 13) 516 30 proof11_13item20)
    (span_join9 (testY11 19 13) 546 576 606
    (span_checked9 (testY11 19 13) 546 30 proof11_13item21)
    (span_checked9 (testY11 19 13) 576 30 proof11_13item22)))
    (span_join9 (testY11 19 13) 606 686 828
    (span_join9 (testY11 19 13) 606 648 686
    (span_checked9 (testY11 19 13) 606 42 proof11_13item23)
    (span_checked9 (testY11 19 13) 648 38 proof11_13item24))
    (span_join9 (testY11 19 13) 686 776 828
    (span_checked9 (testY11 19 13) 686 90 proof11_13item25)
    (span_checked9 (testY11 19 13) 776 52 proof11_13item26))))
    (span_join9 (testY11 19 13) 828 1008 2514
    (span_join9 (testY11 19 13) 828 870 1008
    (span_checked9 (testY11 19 13) 828 42 proof11_13item27)
    (span_join9 (testY11 19 13) 870 938 1008
    (span_checked9 (testY11 19 13) 870 68 proof11_13item28)
    (span_checked9 (testY11 19 13) 938 70 proof11_13item29)))
    (span_join9 (testY11 19 13) 1008 1208 2514
    (span_join9 (testY11 19 13) 1008 1110 1208
    (span_checked9 (testY11 19 13) 1008 102 proof11_13item30)
    (span_checked9 (testY11 19 13) 1110 98 proof11_13item31))
    (span_join9 (testY11 19 13) 1208 2290 2514
    (span_checked9 (testY11 19 13) 1208 1082 proof11_13item32)
    (span_checked9 (testY11 19 13) 2290 224 proof11_13item33)))))))
    (span_checked9 (testX11 19) 6 33 proof11_13item34)))

theorem low11Level20 : Span9 layer11 20 21 :=
  spanLayer11 20 41 (by decide +kernel)
  (span_checked9 (testX11 20) 0 41 proof11_13item35)

theorem low11Level21 : Span9 layer11 21 22 :=
  spanLayer11 21 43 (by decide +kernel)
  (span_checked9 (testX11 21) 0 43 proof11_13item36)

theorem low11Level22 : Span9 layer11 22 23 :=
  spanLayer11 22 45 (by decide +kernel)
  (span_join9 (testX11 22) 0 10 45
    (span_checked9 (testX11 22) 0 10 proof11_13item37)
    (span_checked9 (testX11 22) 10 35 proof11_13item38))

theorem low11Level23 : Span9 layer11 23 24 :=
  spanLayer11 23 47 (by decide +kernel)
  (span_join9 (testX11 23) 0 7 47
    (span_checked9 (testX11 23) 0 7 proof11_13item39)
    (span_join9 (testX11 23) 7 8 47
    (span_checked9 (testX11 23) 7 1 proof11_13item40)
    (span_checked9 (testX11 23) 8 39 proof11_13item41)))

theorem low11Level24 : Span9 layer11 24 25 :=
  spanLayer11 24 49 (by decide +kernel)
  (span_join9 (testX11 24) 0 8 49
    (span_join9 (testX11 24) 0 7 8
    (span_checked9 (testX11 24) 0 7 proof11_13item42)
    (spanXofY11 24 7 17 143 715 (by decide +kernel)
  (span_join9 (testY11 24 17) 143 224 858
    (span_join9 (testY11 24 17) 143 156 224
    (span_checked9 (testY11 24 17) 143 13 proof11_13item43)
    (span_checked9 (testY11 24 17) 156 68 proof11_13item44))
    (span_join9 (testY11 24 17) 224 438 858
    (span_checked9 (testY11 24 17) 224 214 proof11_13item45)
    (span_checked9 (testY11 24 17) 438 420 proof11_13item46)))))
    (span_join9 (testX11 24) 8 10 49
    (span_checked9 (testX11 24) 8 2 proof11_13item47)
    (span_join9 (testX11 24) 10 11 49
    (spanXofY11 24 10 23 20 105 (by decide +kernel)
  (span_join9 (testY11 24 23) 20 21 125
    (spanYofT11 24 23 20 41 26716 53383 (by decide +kernel)
  sweepPrefix11_24_23_41)
    (span_checked9 (testY11 24 23) 21 104 proof11_13item48)))
    (span_checked9 (testX11 24) 11 38 proof11_13item49))))

theorem low11Level25 : Span9 layer11 25 26 :=
  spanLayer11 25 51 (by decide +kernel)
  (span_join9 (testX11 25) 0 7 51
    (span_checked9 (testX11 25) 0 7 proof11_25item0)
    (span_join9 (testX11 25) 7 8 51
    (spanXofY11 25 7 17 3829 19122 (by decide +kernel)
  (span_join9 (testY11 25 17) 3829 6890 22951
    (span_join9 (testY11 25 17) 3829 5265 6890
    (span_join9 (testY11 25 17) 3829 4484 5265
    (span_join9 (testY11 25 17) 3829 4148 4484
    (span_join9 (testY11 25 17) 3829 3967 4148
    (span_join9 (testY11 25 17) 3829 3897 3967
    (span_join9 (testY11 25 17) 3829 3858 3897
    (span_join9 (testY11 25 17) 3829 3836 3858
    (span_join9 (testY11 25 17) 3829 3834 3836
    (span_checked9 (testY11 25 17) 3829 5 proof11_25item1)
    (span_join9 (testY11 25 17) 3834 3835 3836
    (spanYofT11 25 17 3834 7669 3788778 7570851 (by decide +kernel)
  sweepPrefix11_25_17_7669)
    (span_checked9 (testY11 25 17) 3835 1 proof11_25item2)))
    (span_join9 (testY11 25 17) 3836 3840 3858
    (span_join9 (testY11 25 17) 3836 3837 3840
    (spanYofT11 25 17 3836 7673 2732577 5460318 (by decide +kernel)
  sweepPrefix11_25_17_7673)
    (span_checked9 (testY11 25 17) 3837 3 proof11_25item3))
    (span_join9 (testY11 25 17) 3840 3841 3858
    (spanYofT11 25 17 3840 7681 1755398 3507690 (by decide +kernel)
  sweepPrefix11_25_17_7681)
    (span_checked9 (testY11 25 17) 3841 17 proof11_25item4))))
    (span_join9 (testY11 25 17) 3858 3877 3897
    (span_join9 (testY11 25 17) 3858 3859 3877
    (spanYofT11 25 17 3858 7717 675143 1349091 (by decide +kernel)
  sweepPrefix11_25_17_7717)
    (span_join9 (testY11 25 17) 3859 3876 3877
    (span_checked9 (testY11 25 17) 3859 17 proof11_25item5)
    (spanYofT11 25 17 3876 7753 419428 838114 (by decide +kernel)
  sweepPrefix11_25_17_7753)))
    (span_join9 (testY11 25 17) 3877 3879 3897
    (span_join9 (testY11 25 17) 3877 3878 3879
    (span_checked9 (testY11 25 17) 3877 1 proof11_25item6)
    (spanYofT11 25 17 3878 7757 402573 804435 (by decide +kernel)
  sweepPrefix11_25_17_7757))
    (span_join9 (testY11 25 17) 3879 3896 3897
    (span_checked9 (testY11 25 17) 3879 17 proof11_25item7)
    (spanYofT11 25 17 3896 7793 296052 591581 (by decide +kernel)
  sweepPrefix11_25_17_7793)))))
    (span_join9 (testY11 25 17) 3897 3936 3967
    (span_join9 (testY11 25 17) 3897 3914 3936
    (span_join9 (testY11 25 17) 3897 3908 3914
    (span_checked9 (testY11 25 17) 3897 11 proof11_25item8)
    (span_join9 (testY11 25 17) 3908 3909 3914
    (spanYofT11 25 17 3908 7817 251949 503453 (by decide +kernel)
  sweepPrefix11_25_17_7817)
    (span_checked9 (testY11 25 17) 3909 5 proof11_25item9)))
    (span_join9 (testY11 25 17) 3914 3920 3936
    (span_join9 (testY11 25 17) 3914 3915 3920
    (spanYofT11 25 17 3914 7829 234558 468703 (by decide +kernel)
  sweepPrefix11_25_17_7829)
    (span_checked9 (testY11 25 17) 3915 5 proof11_25item10))
    (span_join9 (testY11 25 17) 3920 3921 3936
    (spanYofT11 25 17 3920 7841 219457 438526 (by decide +kernel)
  sweepPrefix11_25_17_7841)
    (span_checked9 (testY11 25 17) 3921 15 proof11_25item11))))
    (span_join9 (testY11 25 17) 3936 3939 3967
    (span_join9 (testY11 25 17) 3936 3937 3939
    (spanYofT11 25 17 3936 7873 187453 374576 (by decide +kernel)
  sweepPrefix11_25_17_7873)
    (span_join9 (testY11 25 17) 3937 3938 3939
    (span_checked9 (testY11 25 17) 3937 1 proof11_25item12)
    (spanYofT11 25 17 3938 7877 184112 367900 (by decide +kernel)
  sweepPrefix11_25_17_7877)))
    (span_join9 (testY11 25 17) 3939 3951 3967
    (span_join9 (testY11 25 17) 3939 3950 3951
    (span_checked9 (testY11 25 17) 3939 11 proof11_25item13)
    (spanYofT11 25 17 3950 7901 166383 332474 (by decide +kernel)
  sweepPrefix11_25_17_7901))
    (span_join9 (testY11 25 17) 3951 3966 3967
    (span_checked9 (testY11 25 17) 3951 15 proof11_25item14)
    (spanYofT11 25 17 3966 7933 147570 294881 (by decide +kernel)
  sweepPrefix11_25_17_7933))))))
    (span_join9 (testY11 25 17) 3967 4045 4148
    (span_join9 (testY11 25 17) 3967 4026 4045
    (span_join9 (testY11 25 17) 3967 4004 4026
    (span_join9 (testY11 25 17) 3967 3974 4004
    (span_checked9 (testY11 25 17) 3967 7 proof11_25item15)
    (span_join9 (testY11 25 17) 3974 3975 4004
    (spanYofT11 25 17 3974 7949 139719 279192 (by decide +kernel)
  sweepPrefix11_25_17_7949)
    (span_checked9 (testY11 25 17) 3975 29 proof11_25item16)))
    (span_join9 (testY11 25 17) 4004 4008 4026
    (span_join9 (testY11 25 17) 4004 4005 4008
    (spanYofT11 25 17 4004 8009 116664 233121 (by decide +kernel)
  sweepPrefix11_25_17_8009)
    (span_checked9 (testY11 25 17) 4005 3 proof11_25item17))
    (span_join9 (testY11 25 17) 4008 4009 4026
    (spanYofT11 25 17 4008 8017 114173 228145 (by decide +kernel)
  sweepPrefix11_25_17_8017)
    (span_checked9 (testY11 25 17) 4009 17 proof11_25item18))))
    (span_join9 (testY11 25 17) 4026 4035 4045
    (span_join9 (testY11 25 17) 4026 4027 4035
    (spanYofT11 25 17 4026 8053 104216 208247 (by decide +kernel)
  sweepPrefix11_25_17_8053)
    (span_join9 (testY11 25 17) 4027 4034 4035
    (span_checked9 (testY11 25 17) 4027 7 proof11_25item19)
    (spanYofT11 25 17 4034 8069 100351 200525 (by decide +kernel)
  sweepPrefix11_25_17_8069)))
    (span_join9 (testY11 25 17) 4035 4041 4045
    (span_join9 (testY11 25 17) 4035 4040 4041
    (span_checked9 (testY11 25 17) 4035 5 proof11_25item20)
    (spanYofT11 25 17 4040 8081 97645 195117 (by decide +kernel)
  sweepPrefix11_25_17_8081))
    (span_join9 (testY11 25 17) 4041 4044 4045
    (span_checked9 (testY11 25 17) 4041 3 proof11_25item21)
    (spanYofT11 25 17 4044 8089 95924 191679 (by decide +kernel)
  sweepPrefix11_25_17_8089)))))
    (span_join9 (testY11 25 17) 4045 4110 4148
    (span_join9 (testY11 25 17) 4045 4050 4110
    (span_join9 (testY11 25 17) 4045 4046 4050
    (span_checked9 (testY11 25 17) 4045 1 proof11_25item22)
    (span_join9 (testY11 25 17) 4046 4047 4050
    (spanYofT11 25 17 4046 8093 95088 190008 (by decide +kernel)
  sweepPrefix11_25_17_8093)
    (span_checked9 (testY11 25 17) 4047 3 proof11_25item23)))
    (span_join9 (testY11 25 17) 4050 4104 4110
    (span_join9 (testY11 25 17) 4050 4051 4104
    (spanYofT11 25 17 4050 8101 93460 186756 (by decide +kernel)
  sweepPrefix11_25_17_8101)
    (span_checked9 (testY11 25 17) 4051 53 proof11_25item24))
    (span_join9 (testY11 25 17) 4104 4105 4110
    (spanYofT11 25 17 4104 8209 76120 152107 (by decide +kernel)
  sweepPrefix11_25_17_8209)
    (span_checked9 (testY11 25 17) 4105 5 proof11_25item25))))
    (span_join9 (testY11 25 17) 4110 4118 4148
    (span_join9 (testY11 25 17) 4110 4116 4118
    (span_join9 (testY11 25 17) 4110 4111 4116
    (spanYofT11 25 17 4110 8221 74605 149079 (by decide +kernel)
  sweepPrefix11_25_17_8221)
    (span_checked9 (testY11 25 17) 4111 5 proof11_25item26))
    (span_join9 (testY11 25 17) 4116 4117 4118
    (spanYofT11 25 17 4116 8233 73153 146177 (by decide +kernel)
  sweepPrefix11_25_17_8233)
    (span_checked9 (testY11 25 17) 4117 1 proof11_25item27)))
    (span_join9 (testY11 25 17) 4118 4134 4148
    (span_join9 (testY11 25 17) 4118 4119 4134
    (spanYofT11 25 17 4118 8237 72682 145237 (by decide +kernel)
  sweepPrefix11_25_17_8237)
    (span_checked9 (testY11 25 17) 4119 15 proof11_25item28))
    (span_join9 (testY11 25 17) 4134 4135 4148
    (spanYofT11 25 17 4134 8269 69139 138156 (by decide +kernel)
  sweepPrefix11_25_17_8269)
    (span_checked9 (testY11 25 17) 4135 13 proof11_25item29)))))))
    (span_join9 (testY11 25 17) 4148 4321 4484
    (span_join9 (testY11 25 17) 4148 4230 4321
    (span_join9 (testY11 25 17) 4148 4185 4230
    (span_join9 (testY11 25 17) 4148 4159 4185
    (span_join9 (testY11 25 17) 4148 4149 4159
    (spanYofT11 25 17 4148 8297 66330 132543 (by decide +kernel)
  sweepPrefix11_25_17_8297)
    (span_join9 (testY11 25 17) 4149 4158 4159
    (span_checked9 (testY11 25 17) 4149 9 proof11_25item30)
    (spanYofT11 25 17 4158 8317 64470 128827 (by decide +kernel)
  sweepPrefix11_25_17_8317)))
    (span_join9 (testY11 25 17) 4159 4177 4185
    (span_join9 (testY11 25 17) 4159 4176 4177
    (span_checked9 (testY11 25 17) 4159 17 proof11_25item31)
    (spanYofT11 25 17 4176 8353 61392 122676 (by decide +kernel)
  sweepPrefix11_25_17_8353))
    (span_join9 (testY11 25 17) 4177 4184 4185
    (span_checked9 (testY11 25 17) 4177 7 proof11_25item32)
    (spanYofT11 25 17 4184 8369 60124 120142 (by decide +kernel)
  sweepPrefix11_25_17_8369))))
    (span_join9 (testY11 25 17) 4185 4194 4230
    (span_join9 (testY11 25 17) 4185 4188 4194
    (span_checked9 (testY11 25 17) 4185 3 proof11_25item33)
    (span_join9 (testY11 25 17) 4188 4189 4194
    (spanYofT11 25 17 4188 8377 59511 118918 (by decide +kernel)
  sweepPrefix11_25_17_8377)
    (span_checked9 (testY11 25 17) 4189 5 proof11_25item34)))
    (span_join9 (testY11 25 17) 4194 4214 4230
    (span_join9 (testY11 25 17) 4194 4195 4214
    (spanYofT11 25 17 4194 8389 58617 117132 (by decide +kernel)
  sweepPrefix11_25_17_8389)
    (span_checked9 (testY11 25 17) 4195 19 proof11_25item35))
    (span_join9 (testY11 25 17) 4214 4215 4230
    (spanYofT11 25 17 4214 8429 55838 111579 (by decide +kernel)
  sweepPrefix11_25_17_8429)
    (span_checked9 (testY11 25 17) 4215 15 proof11_25item36)))))
    (span_join9 (testY11 25 17) 4230 4269 4321
    (span_join9 (testY11 25 17) 4230 4251 4269
    (span_join9 (testY11 25 17) 4230 4231 4251
    (spanYofT11 25 17 4230 8461 53815 107535 (by decide +kernel)
  sweepPrefix11_25_17_8461)
    (span_join9 (testY11 25 17) 4231 4250 4251
    (span_checked9 (testY11 25 17) 4231 19 proof11_25item37)
    (spanYofT11 25 17 4250 8501 51502 102913 (by decide +kernel)
  sweepPrefix11_25_17_8501)))
    (span_join9 (testY11 25 17) 4251 4261 4269
    (span_join9 (testY11 25 17) 4251 4260 4261
    (span_checked9 (testY11 25 17) 4251 9 proof11_25item38)
    (spanYofT11 25 17 4260 8521 50426 100762 (by decide +kernel)
  sweepPrefix11_25_17_8521))
    (span_join9 (testY11 25 17) 4261 4268 4269
    (span_checked9 (testY11 25 17) 4261 7 proof11_25item39)
    (spanYofT11 25 17 4268 8537 49600 99113 (by decide +kernel)
  sweepPrefix11_25_17_8537))))
    (span_join9 (testY11 25 17) 4269 4299 4321
    (span_join9 (testY11 25 17) 4269 4287 4299
    (span_join9 (testY11 25 17) 4269 4286 4287
    (span_checked9 (testY11 25 17) 4269 17 proof11_25item40)
    (spanYofT11 25 17 4286 8573 47848 95612 (by decide +kernel)
  sweepPrefix11_25_17_8573))
    (span_join9 (testY11 25 17) 4287 4298 4299
    (span_checked9 (testY11 25 17) 4287 11 proof11_25item41)
    (spanYofT11 25 17 4298 8597 46755 93427 (by decide +kernel)
  sweepPrefix11_25_17_8597)))
    (span_join9 (testY11 25 17) 4299 4315 4321
    (span_join9 (testY11 25 17) 4299 4314 4315
    (span_checked9 (testY11 25 17) 4299 15 proof11_25item42)
    (spanYofT11 25 17 4314 8629 45381 90683 (by decide +kernel)
  sweepPrefix11_25_17_8629))
    (span_join9 (testY11 25 17) 4315 4320 4321
    (span_checked9 (testY11 25 17) 4315 5 proof11_25item43)
    (spanYofT11 25 17 4320 8641 44889 89699 (by decide +kernel)
  sweepPrefix11_25_17_8641))))))
    (span_join9 (testY11 25 17) 4321 4377 4484
    (span_join9 (testY11 25 17) 4321 4356 4377
    (span_join9 (testY11 25 17) 4321 4338 4356
    (span_join9 (testY11 25 17) 4321 4334 4338
    (span_checked9 (testY11 25 17) 4321 13 proof11_25item44)
    (span_join9 (testY11 25 17) 4334 4335 4338
    (spanYofT11 25 17 4334 8669 43786 87497 (by decide +kernel)
  sweepPrefix11_25_17_8669)
    (span_checked9 (testY11 25 17) 4335 3 proof11_25item45)))
    (span_join9 (testY11 25 17) 4338 4340 4356
    (span_join9 (testY11 25 17) 4338 4339 4340
    (spanYofT11 25 17 4338 8677 43483 86888 (by decide +kernel)
  sweepPrefix11_25_17_8677)
    (span_checked9 (testY11 25 17) 4339 1 proof11_25item46))
    (span_join9 (testY11 25 17) 4340 4341 4356
    (spanYofT11 25 17 4340 8681 43332 86589 (by decide +kernel)
  sweepPrefix11_25_17_8681)
    (span_checked9 (testY11 25 17) 4341 15 proof11_25item47))))
    (span_join9 (testY11 25 17) 4356 4369 4377
    (span_join9 (testY11 25 17) 4356 4357 4369
    (spanYofT11 25 17 4356 8713 42172 84270 (by decide +kernel)
  sweepPrefix11_25_17_8713)
    (span_join9 (testY11 25 17) 4357 4368 4369
    (span_checked9 (testY11 25 17) 4357 11 proof11_25item48)
    (spanYofT11 25 17 4368 8737 41347 82622 (by decide +kernel)
  sweepPrefix11_25_17_8737)))
    (span_join9 (testY11 25 17) 4369 4371 4377
    (span_join9 (testY11 25 17) 4369 4370 4371
    (span_checked9 (testY11 25 17) 4369 1 proof11_25item49)
    (spanYofT11 25 17 4370 8741 41213 82354 (by decide +kernel)
  sweepPrefix11_25_17_8741))
    (span_join9 (testY11 25 17) 4371 4376 4377
    (span_checked9 (testY11 25 17) 4371 5 proof11_25item50)
    (spanYofT11 25 17 4376 8753 40817 81563 (by decide +kernel)
  sweepPrefix11_25_17_8753)))))
    (span_join9 (testY11 25 17) 4377 4446 4484
    (span_join9 (testY11 25 17) 4377 4418 4446
    (span_join9 (testY11 25 17) 4377 4380 4418
    (span_checked9 (testY11 25 17) 4377 3 proof11_25item51)
    (span_join9 (testY11 25 17) 4380 4381 4418
    (spanYofT11 25 17 4380 8761 40558 81045 (by decide +kernel)
  sweepPrefix11_25_17_8761)
    (span_checked9 (testY11 25 17) 4381 37 proof11_25item52)))
    (span_join9 (testY11 25 17) 4418 4424 4446
    (span_join9 (testY11 25 17) 4418 4419 4424
    (spanYofT11 25 17 4418 8837 38271 76476 (by decide +kernel)
  sweepPrefix11_25_17_8837)
    (span_checked9 (testY11 25 17) 4419 5 proof11_25item53))
    (span_join9 (testY11 25 17) 4424 4425 4446
    (spanYofT11 25 17 4424 8849 37937 75807 (by decide +kernel)
  sweepPrefix11_25_17_8849)
    (span_checked9 (testY11 25 17) 4425 21 proof11_25item54))))
    (span_join9 (testY11 25 17) 4446 4466 4484
    (span_join9 (testY11 25 17) 4446 4464 4466
    (span_join9 (testY11 25 17) 4446 4447 4464
    (spanYofT11 25 17 4446 8893 36766 73469 (by decide +kernel)
  sweepPrefix11_25_17_8893)
    (span_checked9 (testY11 25 17) 4447 17 proof11_25item55))
    (span_join9 (testY11 25 17) 4464 4465 4466
    (spanYofT11 25 17 4464 8929 35869 71675 (by decide +kernel)
  sweepPrefix11_25_17_8929)
    (span_checked9 (testY11 25 17) 4465 1 proof11_25item56)))
    (span_join9 (testY11 25 17) 4466 4470 4484
    (span_join9 (testY11 25 17) 4466 4467 4470
    (spanYofT11 25 17 4466 8933 35772 71483 (by decide +kernel)
  sweepPrefix11_25_17_8933)
    (span_checked9 (testY11 25 17) 4467 3 proof11_25item57))
    (span_join9 (testY11 25 17) 4470 4471 4484
    (spanYofT11 25 17 4470 8941 35581 71100 (by decide +kernel)
  sweepPrefix11_25_17_8941)
    (span_checked9 (testY11 25 17) 4471 13 proof11_25item58))))))))
    (span_join9 (testY11 25 17) 4484 4849 5265
    (span_join9 (testY11 25 17) 4484 4646 4849
    (span_join9 (testY11 25 17) 4484 4580 4646
    (span_join9 (testY11 25 17) 4484 4555 4580
    (span_join9 (testY11 25 17) 4484 4507 4555
    (span_join9 (testY11 25 17) 4484 4485 4507
    (spanYofT11 25 17 4484 8969 34930 69799 (by decide +kernel)
  sweepPrefix11_25_17_8969)
    (span_join9 (testY11 25 17) 4485 4506 4507
    (span_checked9 (testY11 25 17) 4485 21 proof11_25item59)
    (spanYofT11 25 17 4506 9013 33961 67862 (by decide +kernel)
  sweepPrefix11_25_17_9013)))
    (span_join9 (testY11 25 17) 4507 4525 4555
    (span_join9 (testY11 25 17) 4507 4524 4525
    (span_checked9 (testY11 25 17) 4507 17 proof11_25item60)
    (spanYofT11 25 17 4524 9049 33214 66369 (by decide +kernel)
  sweepPrefix11_25_17_9049))
    (span_join9 (testY11 25 17) 4525 4554 4555
    (span_checked9 (testY11 25 17) 4525 29 proof11_25item61)
    (spanYofT11 25 17 4554 9109 32051 64045 (by decide +kernel)
  sweepPrefix11_25_17_9109))))
    (span_join9 (testY11 25 17) 4555 4568 4580
    (span_join9 (testY11 25 17) 4555 4566 4568
    (span_checked9 (testY11 25 17) 4555 11 proof11_25item62)
    (span_join9 (testY11 25 17) 4566 4567 4568
    (spanYofT11 25 17 4566 9133 31612 63169 (by decide +kernel)
  sweepPrefix11_25_17_9133)
    (span_checked9 (testY11 25 17) 4567 1 proof11_25item63)))
    (span_join9 (testY11 25 17) 4568 4578 4580
    (span_join9 (testY11 25 17) 4568 4569 4578
    (spanYofT11 25 17 4568 9137 31540 63026 (by decide +kernel)
  sweepPrefix11_25_17_9137)
    (span_checked9 (testY11 25 17) 4569 9 proof11_25item64))
    (span_join9 (testY11 25 17) 4578 4579 4580
    (spanYofT11 25 17 4578 9157 31187 62321 (by decide +kernel)
  sweepPrefix11_25_17_9157)
    (span_checked9 (testY11 25 17) 4579 1 proof11_25item65)))))
    (span_join9 (testY11 25 17) 4580 4611 4646
    (span_join9 (testY11 25 17) 4580 4591 4611
    (span_join9 (testY11 25 17) 4580 4581 4591
    (spanYofT11 25 17 4580 9161 31118 62182 (by decide +kernel)
  sweepPrefix11_25_17_9161)
    (span_join9 (testY11 25 17) 4581 4590 4591
    (span_checked9 (testY11 25 17) 4581 9 proof11_25item66)
    (spanYofT11 25 17 4590 9181 30776 61499 (by decide +kernel)
  sweepPrefix11_25_17_9181)))
    (span_join9 (testY11 25 17) 4591 4605 4611
    (span_join9 (testY11 25 17) 4591 4604 4605
    (span_checked9 (testY11 25 17) 4591 13 proof11_25item67)
    (spanYofT11 25 17 4604 9209 30312 60573 (by decide +kernel)
  sweepPrefix11_25_17_9209))
    (span_join9 (testY11 25 17) 4605 4610 4611
    (span_checked9 (testY11 25 17) 4605 5 proof11_25item68)
    (spanYofT11 25 17 4610 9221 30119 60185 (by decide +kernel)
  sweepPrefix11_25_17_9221))))
    (span_join9 (testY11 25 17) 4611 4628 4646
    (span_join9 (testY11 25 17) 4611 4620 4628
    (span_checked9 (testY11 25 17) 4611 9 proof11_25item69)
    (span_join9 (testY11 25 17) 4620 4621 4628
    (spanYofT11 25 17 4620 9241 29803 59553 (by decide +kernel)
  sweepPrefix11_25_17_9241)
    (span_checked9 (testY11 25 17) 4621 7 proof11_25item70)))
    (span_join9 (testY11 25 17) 4628 4638 4646
    (span_join9 (testY11 25 17) 4628 4629 4638
    (spanYofT11 25 17 4628 9257 29555 59060 (by decide +kernel)
  sweepPrefix11_25_17_9257)
    (span_checked9 (testY11 25 17) 4629 9 proof11_25item71))
    (span_join9 (testY11 25 17) 4638 4639 4646
    (spanYofT11 25 17 4638 9277 29253 58456 (by decide +kernel)
  sweepPrefix11_25_17_9277)
    (span_checked9 (testY11 25 17) 4639 7 proof11_25item72))))))
    (span_join9 (testY11 25 17) 4646 4760 4849
    (span_join9 (testY11 25 17) 4646 4717 4760
    (span_join9 (testY11 25 17) 4646 4671 4717
    (span_join9 (testY11 25 17) 4646 4647 4671
    (spanYofT11 25 17 4646 9293 29017 57983 (by decide +kernel)
  sweepPrefix11_25_17_9293)
    (span_join9 (testY11 25 17) 4647 4670 4671
    (span_checked9 (testY11 25 17) 4647 23 proof11_25item73)
    (spanYofT11 25 17 4670 9341 28334 56620 (by decide +kernel)
  sweepPrefix11_25_17_9341)))
    (span_join9 (testY11 25 17) 4671 4707 4717
    (span_join9 (testY11 25 17) 4671 4706 4707
    (span_checked9 (testY11 25 17) 4671 35 proof11_25item74)
    (spanYofT11 25 17 4706 9413 27381 54714 (by decide +kernel)
  sweepPrefix11_25_17_9413))
    (span_join9 (testY11 25 17) 4707 4716 4717
    (span_checked9 (testY11 25 17) 4707 9 proof11_25item75)
    (spanYofT11 25 17 4716 9433 27130 54213 (by decide +kernel)
  sweepPrefix11_25_17_9433))))
    (span_join9 (testY11 25 17) 4717 4736 4760
    (span_join9 (testY11 25 17) 4717 4730 4736
    (span_checked9 (testY11 25 17) 4717 13 proof11_25item76)
    (span_join9 (testY11 25 17) 4730 4731 4736
    (spanYofT11 25 17 4730 9461 26788 53529 (by decide +kernel)
  sweepPrefix11_25_17_9461)
    (span_checked9 (testY11 25 17) 4731 5 proof11_25item77)))
    (span_join9 (testY11 25 17) 4736 4748 4760
    (span_join9 (testY11 25 17) 4736 4737 4748
    (spanYofT11 25 17 4736 9473 26644 53243 (by decide +kernel)
  sweepPrefix11_25_17_9473)
    (span_checked9 (testY11 25 17) 4737 11 proof11_25item78))
    (span_join9 (testY11 25 17) 4748 4749 4760
    (spanYofT11 25 17 4748 9497 26363 52680 (by decide +kernel)
  sweepPrefix11_25_17_9497)
    (span_checked9 (testY11 25 17) 4749 11 proof11_25item79)))))
    (span_join9 (testY11 25 17) 4760 4825 4849
    (span_join9 (testY11 25 17) 4760 4801 4825
    (span_join9 (testY11 25 17) 4760 4761 4801
    (spanYofT11 25 17 4760 9521 26089 52133 (by decide +kernel)
  sweepPrefix11_25_17_9521)
    (span_join9 (testY11 25 17) 4761 4800 4801
    (span_checked9 (testY11 25 17) 4761 39 proof11_25item80)
    (spanYofT11 25 17 4800 9601 25225 50405 (by decide +kernel)
  sweepPrefix11_25_17_9601)))
    (span_join9 (testY11 25 17) 4801 4815 4825
    (span_join9 (testY11 25 17) 4801 4814 4815
    (span_checked9 (testY11 25 17) 4801 13 proof11_25item81)
    (spanYofT11 25 17 4814 9629 24939 49834 (by decide +kernel)
  sweepPrefix11_25_17_9629))
    (span_join9 (testY11 25 17) 4815 4824 4825
    (span_checked9 (testY11 25 17) 4815 9 proof11_25item82)
    (spanYofT11 25 17 4824 9649 24739 49436 (by decide +kernel)
  sweepPrefix11_25_17_9649))))
    (span_join9 (testY11 25 17) 4825 4839 4849
    (span_join9 (testY11 25 17) 4825 4831 4839
    (span_join9 (testY11 25 17) 4825 4830 4831
    (span_checked9 (testY11 25 17) 4825 5 proof11_25item83)
    (spanYofT11 25 17 4830 9661 24622 49201 (by decide +kernel)
  sweepPrefix11_25_17_9661))
    (span_join9 (testY11 25 17) 4831 4838 4839
    (span_checked9 (testY11 25 17) 4831 7 proof11_25item84)
    (spanYofT11 25 17 4838 9677 24467 48892 (by decide +kernel)
  sweepPrefix11_25_17_9677)))
    (span_join9 (testY11 25 17) 4839 4845 4849
    (span_join9 (testY11 25 17) 4839 4844 4845
    (span_checked9 (testY11 25 17) 4839 5 proof11_25item85)
    (spanYofT11 25 17 4844 9689 24353 48662 (by decide +kernel)
  sweepPrefix11_25_17_9689))
    (span_join9 (testY11 25 17) 4845 4848 4849
    (span_checked9 (testY11 25 17) 4845 3 proof11_25item86)
    (spanYofT11 25 17 4848 9697 24277 48512 (by decide +kernel)
  sweepPrefix11_25_17_9697)))))))
    (span_join9 (testY11 25 17) 4849 5066 5265
    (span_join9 (testY11 25 17) 4849 4929 5066
    (span_join9 (testY11 25 17) 4849 4890 4929
    (span_join9 (testY11 25 17) 4849 4866 4890
    (span_join9 (testY11 25 17) 4849 4860 4866
    (span_checked9 (testY11 25 17) 4849 11 proof11_25item87)
    (span_join9 (testY11 25 17) 4860 4861 4866
    (spanYofT11 25 17 4860 9721 24054 48066 (by decide +kernel)
  sweepPrefix11_25_17_9721)
    (span_checked9 (testY11 25 17) 4861 5 proof11_25item88)))
    (span_join9 (testY11 25 17) 4866 4884 4890
    (span_join9 (testY11 25 17) 4866 4867 4884
    (spanYofT11 25 17 4866 9733 23944 47847 (by decide +kernel)
  sweepPrefix11_25_17_9733)
    (span_checked9 (testY11 25 17) 4867 17 proof11_25item89))
    (span_join9 (testY11 25 17) 4884 4885 4890
    (spanYofT11 25 17 4884 9769 23623 47205 (by decide +kernel)
  sweepPrefix11_25_17_9769)
    (span_checked9 (testY11 25 17) 4885 5 proof11_25item90))))
    (span_join9 (testY11 25 17) 4890 4909 4929
    (span_join9 (testY11 25 17) 4890 4891 4909
    (spanYofT11 25 17 4890 9781 23518 46996 (by decide +kernel)
  sweepPrefix11_25_17_9781)
    (span_join9 (testY11 25 17) 4891 4908 4909
    (span_checked9 (testY11 25 17) 4891 17 proof11_25item91)
    (spanYofT11 25 17 4908 9817 23211 46382 (by decide +kernel)
  sweepPrefix11_25_17_9817)))
    (span_join9 (testY11 25 17) 4909 4915 4929
    (span_join9 (testY11 25 17) 4909 4914 4915
    (span_checked9 (testY11 25 17) 4909 5 proof11_25item92)
    (spanYofT11 25 17 4914 9829 23111 46182 (by decide +kernel)
  sweepPrefix11_25_17_9829))
    (span_join9 (testY11 25 17) 4915 4928 4929
    (span_checked9 (testY11 25 17) 4915 13 proof11_25item93)
    (spanYofT11 25 17 4928 9857 22882 45723 (by decide +kernel)
  sweepPrefix11_25_17_9857)))))
    (span_join9 (testY11 25 17) 4929 4974 5066
    (span_join9 (testY11 25 17) 4929 4964 4974
    (span_join9 (testY11 25 17) 4929 4950 4964
    (span_checked9 (testY11 25 17) 4929 21 proof11_25item94)
    (span_join9 (testY11 25 17) 4950 4951 4964
    (spanYofT11 25 17 4950 9901 22533 45026 (by decide +kernel)
  sweepPrefix11_25_17_9901)
    (span_checked9 (testY11 25 17) 4951 13 proof11_25item95)))
    (span_join9 (testY11 25 17) 4964 4970 4974
    (span_join9 (testY11 25 17) 4964 4965 4970
    (spanYofT11 25 17 4964 9929 22318 44596 (by decide +kernel)
  sweepPrefix11_25_17_9929)
    (span_checked9 (testY11 25 17) 4965 5 proof11_25item96))
    (span_join9 (testY11 25 17) 4970 4971 4974
    (spanYofT11 25 17 4970 9941 22227 44416 (by decide +kernel)
  sweepPrefix11_25_17_9941)
    (span_checked9 (testY11 25 17) 4971 3 proof11_25item97))))
    (span_join9 (testY11 25 17) 4974 5030 5066
    (span_join9 (testY11 25 17) 4974 4986 5030
    (span_join9 (testY11 25 17) 4974 4975 4986
    (spanYofT11 25 17 4974 9949 22167 44297 (by decide +kernel)
  sweepPrefix11_25_17_9949)
    (span_checked9 (testY11 25 17) 4975 11 proof11_25item98))
    (span_join9 (testY11 25 17) 4986 4987 5030
    (spanYofT11 25 17 4986 9973 21990 43943 (by decide +kernel)
  sweepPrefix11_25_17_9973)
    (span_checked9 (testY11 25 17) 4987 43 proof11_25item99)))
    (span_join9 (testY11 25 17) 5030 5034 5066
    (span_join9 (testY11 25 17) 5030 5031 5034
    (spanYofT11 25 17 5030 10061 21372 42706 (by decide +kernel)
  sweepPrefix11_25_17_10061)
    (span_checked9 (testY11 25 17) 5031 3 proof11_25item100))
    (span_join9 (testY11 25 17) 5034 5035 5066
    (spanYofT11 25 17 5034 10069 21318 42598 (by decide +kernel)
  sweepPrefix11_25_17_10069)
    (span_checked9 (testY11 25 17) 5035 31 proof11_25item101))))))
    (span_join9 (testY11 25 17) 5066 5160 5265
    (span_join9 (testY11 25 17) 5066 5097 5160
    (span_join9 (testY11 25 17) 5066 5085 5097
    (span_join9 (testY11 25 17) 5066 5067 5085
    (spanYofT11 25 17 5066 10133 20898 41761 (by decide +kernel)
  sweepPrefix11_25_17_10133)
    (span_join9 (testY11 25 17) 5067 5084 5085
    (span_checked9 (testY11 25 17) 5067 17 proof11_25item102)
    (spanYofT11 25 17 5084 10169 20672 41308 (by decide +kernel)
  sweepPrefix11_25_17_10169)))
    (span_join9 (testY11 25 17) 5085 5091 5097
    (span_join9 (testY11 25 17) 5085 5090 5091
    (span_checked9 (testY11 25 17) 5085 5 proof11_25item103)
    (spanYofT11 25 17 5090 10181 20598 41160 (by decide +kernel)
  sweepPrefix11_25_17_10181))
    (span_join9 (testY11 25 17) 5091 5096 5097
    (span_checked9 (testY11 25 17) 5091 5 proof11_25item104)
    (spanYofT11 25 17 5096 10193 20524 41014 (by decide +kernel)
  sweepPrefix11_25_17_10193))))
    (span_join9 (testY11 25 17) 5097 5150 5160
    (span_join9 (testY11 25 17) 5097 5126 5150
    (span_checked9 (testY11 25 17) 5097 29 proof11_25item105)
    (span_join9 (testY11 25 17) 5126 5127 5150
    (spanYofT11 25 17 5126 10253 20168 40300 (by decide +kernel)
  sweepPrefix11_25_17_10253)
    (span_checked9 (testY11 25 17) 5127 23 proof11_25item106)))
    (span_join9 (testY11 25 17) 5150 5156 5160
    (span_join9 (testY11 25 17) 5150 5151 5156
    (spanYofT11 25 17 5150 10301 19894 39754 (by decide +kernel)
  sweepPrefix11_25_17_10301)
    (span_checked9 (testY11 25 17) 5151 5 proof11_25item107))
    (span_join9 (testY11 25 17) 5156 5157 5160
    (spanYofT11 25 17 5156 10313 19827 39620 (by decide +kernel)
  sweepPrefix11_25_17_10313)
    (span_checked9 (testY11 25 17) 5157 3 proof11_25item108)))))
    (span_join9 (testY11 25 17) 5160 5179 5265
    (span_join9 (testY11 25 17) 5160 5167 5179
    (span_join9 (testY11 25 17) 5160 5161 5167
    (spanYofT11 25 17 5160 10321 19783 39532 (by decide +kernel)
  sweepPrefix11_25_17_10321)
    (span_join9 (testY11 25 17) 5161 5166 5167
    (span_checked9 (testY11 25 17) 5161 5 proof11_25item109)
    (spanYofT11 25 17 5166 10333 19717 39400 (by decide +kernel)
  sweepPrefix11_25_17_10333)))
    (span_join9 (testY11 25 17) 5167 5169 5179
    (span_join9 (testY11 25 17) 5167 5168 5169
    (span_checked9 (testY11 25 17) 5167 1 proof11_25item110)
    (spanYofT11 25 17 5168 10337 19695 39357 (by decide +kernel)
  sweepPrefix11_25_17_10337))
    (span_join9 (testY11 25 17) 5169 5178 5179
    (span_checked9 (testY11 25 17) 5169 9 proof11_25item111)
    (spanYofT11 25 17 5178 10357 19587 39141 (by decide +kernel)
  sweepPrefix11_25_17_10357))))
    (span_join9 (testY11 25 17) 5179 5239 5265
    (span_join9 (testY11 25 17) 5179 5227 5239
    (span_join9 (testY11 25 17) 5179 5226 5227
    (span_checked9 (testY11 25 17) 5179 47 proof11_25item112)
    (spanYofT11 25 17 5226 10453 19090 38146 (by decide +kernel)
  sweepPrefix11_25_17_10453))
    (span_join9 (testY11 25 17) 5227 5238 5239
    (span_checked9 (testY11 25 17) 5227 11 proof11_25item113)
    (spanYofT11 25 17 5238 10477 18970 37909 (by decide +kernel)
  sweepPrefix11_25_17_10477)))
    (span_join9 (testY11 25 17) 5239 5251 5265
    (span_join9 (testY11 25 17) 5239 5250 5251
    (span_checked9 (testY11 25 17) 5239 11 proof11_25item114)
    (spanYofT11 25 17 5250 10501 18853 37674 (by decide +kernel)
  sweepPrefix11_25_17_10501))
    (span_join9 (testY11 25 17) 5251 5264 5265
    (span_checked9 (testY11 25 17) 5251 13 proof11_25item115)
    (spanYofT11 25 17 5264 10529 18719 37406 (by decide +kernel)
  sweepPrefix11_25_17_10529)))))))))
    (span_join9 (testY11 25 17) 5265 6144 6890
    (span_join9 (testY11 25 17) 5265 5696 6144
    (span_join9 (testY11 25 17) 5265 5475 5696
    (span_join9 (testY11 25 17) 5265 5391 5475
    (span_join9 (testY11 25 17) 5265 5328 5391
    (span_join9 (testY11 25 17) 5265 5300 5328
    (span_join9 (testY11 25 17) 5265 5294 5300
    (span_checked9 (testY11 25 17) 5265 29 proof11_25item116)
    (span_join9 (testY11 25 17) 5294 5295 5300
    (spanYofT11 25 17 5294 10589 18440 36849 (by decide +kernel)
  sweepPrefix11_25_17_10589)
    (span_checked9 (testY11 25 17) 5295 5 proof11_25item117)))
    (span_join9 (testY11 25 17) 5300 5306 5328
    (span_join9 (testY11 25 17) 5300 5301 5306
    (spanYofT11 25 17 5300 10601 18386 36740 (by decide +kernel)
  sweepPrefix11_25_17_10601)
    (span_checked9 (testY11 25 17) 5301 5 proof11_25item118))
    (span_join9 (testY11 25 17) 5306 5307 5328
    (spanYofT11 25 17 5306 10613 18332 36633 (by decide +kernel)
  sweepPrefix11_25_17_10613)
    (span_checked9 (testY11 25 17) 5307 21 proof11_25item119))))
    (span_join9 (testY11 25 17) 5328 5367 5391
    (span_join9 (testY11 25 17) 5328 5329 5367
    (spanYofT11 25 17 5328 10657 18138 36244 (by decide +kernel)
  sweepPrefix11_25_17_10657)
    (span_join9 (testY11 25 17) 5329 5366 5367
    (span_checked9 (testY11 25 17) 5329 37 proof11_25item120)
    (spanYofT11 25 17 5366 10733 17816 35600 (by decide +kernel)
  sweepPrefix11_25_17_10733)))
    (span_join9 (testY11 25 17) 5367 5377 5391
    (span_join9 (testY11 25 17) 5367 5376 5377
    (span_checked9 (testY11 25 17) 5367 9 proof11_25item121)
    (spanYofT11 25 17 5376 10753 17734 35436 (by decide +kernel)
  sweepPrefix11_25_17_10753))
    (span_join9 (testY11 25 17) 5377 5390 5391
    (span_checked9 (testY11 25 17) 5377 13 proof11_25item122)
    (spanYofT11 25 17 5390 10781 17620 35210 (by decide +kernel)
  sweepPrefix11_25_17_10781)))))
    (span_join9 (testY11 25 17) 5391 5430 5475
    (span_join9 (testY11 25 17) 5391 5418 5430
    (span_join9 (testY11 25 17) 5391 5394 5418
    (span_checked9 (testY11 25 17) 5391 3 proof11_25item123)
    (span_join9 (testY11 25 17) 5394 5395 5418
    (spanYofT11 25 17 5394 10789 17588 35146 (by decide +kernel)
  sweepPrefix11_25_17_10789)
    (span_checked9 (testY11 25 17) 5395 23 proof11_25item124)))
    (span_join9 (testY11 25 17) 5418 5426 5430
    (span_join9 (testY11 25 17) 5418 5419 5426
    (spanYofT11 25 17 5418 10837 17400 34769 (by decide +kernel)
  sweepPrefix11_25_17_10837)
    (span_checked9 (testY11 25 17) 5419 7 proof11_25item125))
    (span_join9 (testY11 25 17) 5426 5427 5430
    (spanYofT11 25 17 5426 10853 17338 34646 (by decide +kernel)
  sweepPrefix11_25_17_10853)
    (span_checked9 (testY11 25 17) 5427 3 proof11_25item126))))
    (span_join9 (testY11 25 17) 5430 5455 5475
    (span_join9 (testY11 25 17) 5430 5431 5455
    (spanYofT11 25 17 5430 10861 17308 34585 (by decide +kernel)
  sweepPrefix11_25_17_10861)
    (span_join9 (testY11 25 17) 5431 5454 5455
    (span_checked9 (testY11 25 17) 5431 23 proof11_25item127)
    (spanYofT11 25 17 5454 10909 17127 34225 (by decide +kernel)
  sweepPrefix11_25_17_10909)))
    (span_join9 (testY11 25 17) 5455 5469 5475
    (span_join9 (testY11 25 17) 5455 5468 5469
    (span_checked9 (testY11 25 17) 5455 13 proof11_25item128)
    (spanYofT11 25 17 5468 10937 17025 34020 (by decide +kernel)
  sweepPrefix11_25_17_10937))
    (span_join9 (testY11 25 17) 5469 5474 5475
    (span_checked9 (testY11 25 17) 5469 5 proof11_25item129)
    (spanYofT11 25 17 5474 10949 16981 33933 (by decide +kernel)
  sweepPrefix11_25_17_10949))))))
    (span_join9 (testY11 25 17) 5475 5575 5696
    (span_join9 (testY11 25 17) 5475 5528 5575
    (span_join9 (testY11 25 17) 5475 5486 5528
    (span_join9 (testY11 25 17) 5475 5478 5486
    (span_checked9 (testY11 25 17) 5475 3 proof11_25item130)
    (span_join9 (testY11 25 17) 5478 5479 5486
    (spanYofT11 25 17 5478 10957 16952 33876 (by decide +kernel)
  sweepPrefix11_25_17_10957)
    (span_checked9 (testY11 25 17) 5479 7 proof11_25item131)))
    (span_join9 (testY11 25 17) 5486 5496 5528
    (span_join9 (testY11 25 17) 5486 5487 5496
    (spanYofT11 25 17 5486 10973 16895 33761 (by decide +kernel)
  sweepPrefix11_25_17_10973)
    (span_checked9 (testY11 25 17) 5487 9 proof11_25item132))
    (span_join9 (testY11 25 17) 5496 5497 5528
    (spanYofT11 25 17 5496 10993 16824 33620 (by decide +kernel)
  sweepPrefix11_25_17_10993)
    (span_checked9 (testY11 25 17) 5497 31 proof11_25item133))))
    (span_join9 (testY11 25 17) 5528 5547 5575
    (span_join9 (testY11 25 17) 5528 5529 5547
    (spanYofT11 25 17 5528 11057 16604 33178 (by decide +kernel)
  sweepPrefix11_25_17_11057)
    (span_join9 (testY11 25 17) 5529 5546 5547
    (span_checked9 (testY11 25 17) 5529 17 proof11_25item134)
    (spanYofT11 25 17 5546 11093 16483 32938 (by decide +kernel)
  sweepPrefix11_25_17_11093)))
    (span_join9 (testY11 25 17) 5547 5559 5575
    (span_join9 (testY11 25 17) 5547 5558 5559
    (span_checked9 (testY11 25 17) 5547 11 proof11_25item135)
    (spanYofT11 25 17 5558 11117 16404 32780 (by decide +kernel)
  sweepPrefix11_25_17_11117))
    (span_join9 (testY11 25 17) 5559 5574 5575
    (span_checked9 (testY11 25 17) 5559 15 proof11_25item136)
    (spanYofT11 25 17 5574 11149 16301 32572 (by decide +kernel)
  sweepPrefix11_25_17_11149)))))
    (span_join9 (testY11 25 17) 5575 5630 5696
    (span_join9 (testY11 25 17) 5575 5588 5630
    (span_join9 (testY11 25 17) 5575 5580 5588
    (span_checked9 (testY11 25 17) 5575 5 proof11_25item137)
    (span_join9 (testY11 25 17) 5580 5581 5588
    (spanYofT11 25 17 5580 11161 16262 32496 (by decide +kernel)
  sweepPrefix11_25_17_11161)
    (span_checked9 (testY11 25 17) 5581 7 proof11_25item138)))
    (span_join9 (testY11 25 17) 5588 5628 5630
    (span_join9 (testY11 25 17) 5588 5589 5628
    (spanYofT11 25 17 5588 11177 16211 32395 (by decide +kernel)
  sweepPrefix11_25_17_11177)
    (span_checked9 (testY11 25 17) 5589 39 proof11_25item139))
    (span_join9 (testY11 25 17) 5628 5629 5630
    (spanYofT11 25 17 5628 11257 15964 31902 (by decide +kernel)
  sweepPrefix11_25_17_11257)
    (span_checked9 (testY11 25 17) 5629 1 proof11_25item140))))
    (span_join9 (testY11 25 17) 5630 5658 5696
    (span_join9 (testY11 25 17) 5630 5636 5658
    (span_join9 (testY11 25 17) 5630 5631 5636
    (spanYofT11 25 17 5630 11261 15952 31878 (by decide +kernel)
  sweepPrefix11_25_17_11261)
    (span_checked9 (testY11 25 17) 5631 5 proof11_25item141))
    (span_join9 (testY11 25 17) 5636 5637 5658
    (spanYofT11 25 17 5636 11273 15916 31806 (by decide +kernel)
  sweepPrefix11_25_17_11273)
    (span_checked9 (testY11 25 17) 5637 21 proof11_25item142)))
    (span_join9 (testY11 25 17) 5658 5684 5696
    (span_join9 (testY11 25 17) 5658 5659 5684
    (spanYofT11 25 17 5658 11317 15786 31546 (by decide +kernel)
  sweepPrefix11_25_17_11317)
    (span_checked9 (testY11 25 17) 5659 25 proof11_25item143))
    (span_join9 (testY11 25 17) 5684 5685 5696
    (spanYofT11 25 17 5684 11369 15637 31246 (by decide +kernel)
  sweepPrefix11_25_17_11369)
    (span_checked9 (testY11 25 17) 5685 11 proof11_25item144)))))))
    (span_join9 (testY11 25 17) 5696 5967 6144
    (span_join9 (testY11 25 17) 5696 5850 5967
    (span_join9 (testY11 25 17) 5696 5799 5850
    (span_join9 (testY11 25 17) 5696 5745 5799
    (span_join9 (testY11 25 17) 5696 5697 5745
    (spanYofT11 25 17 5696 11393 15569 31111 (by decide +kernel)
  sweepPrefix11_25_17_11393)
    (span_join9 (testY11 25 17) 5697 5744 5745
    (span_checked9 (testY11 25 17) 5697 47 proof11_25item145)
    (spanYofT11 25 17 5744 11489 15307 30586 (by decide +kernel)
  sweepPrefix11_25_17_11489)))
    (span_join9 (testY11 25 17) 5745 5749 5799
    (span_join9 (testY11 25 17) 5745 5748 5749
    (span_checked9 (testY11 25 17) 5745 3 proof11_25item146)
    (spanYofT11 25 17 5748 11497 15285 30545 (by decide +kernel)
  sweepPrefix11_25_17_11497))
    (span_join9 (testY11 25 17) 5749 5798 5799
    (span_checked9 (testY11 25 17) 5749 49 proof11_25item147)
    (spanYofT11 25 17 5798 11597 15027 30027 (by decide +kernel)
  sweepPrefix11_25_17_11597))))
    (span_join9 (testY11 25 17) 5799 5828 5850
    (span_join9 (testY11 25 17) 5799 5810 5828
    (span_checked9 (testY11 25 17) 5799 11 proof11_25item148)
    (span_join9 (testY11 25 17) 5810 5811 5828
    (spanYofT11 25 17 5810 11621 14967 29907 (by decide +kernel)
  sweepPrefix11_25_17_11621)
    (span_checked9 (testY11 25 17) 5811 17 proof11_25item149)))
    (span_join9 (testY11 25 17) 5828 5838 5850
    (span_join9 (testY11 25 17) 5828 5829 5838
    (spanYofT11 25 17 5828 11657 14878 29730 (by decide +kernel)
  sweepPrefix11_25_17_11657)
    (span_checked9 (testY11 25 17) 5829 9 proof11_25item150))
    (span_join9 (testY11 25 17) 5838 5839 5850
    (spanYofT11 25 17 5838 11677 14829 29633 (by decide +kernel)
  sweepPrefix11_25_17_11677)
    (span_checked9 (testY11 25 17) 5839 11 proof11_25item151)))))
    (span_join9 (testY11 25 17) 5850 5911 5967
    (span_join9 (testY11 25 17) 5850 5889 5911
    (span_join9 (testY11 25 17) 5850 5851 5889
    (spanYofT11 25 17 5850 11701 14771 29518 (by decide +kernel)
  sweepPrefix11_25_17_11701)
    (span_join9 (testY11 25 17) 5851 5888 5889
    (span_checked9 (testY11 25 17) 5851 37 proof11_25item152)
    (spanYofT11 25 17 5888 11777 14593 29161 (by decide +kernel)
  sweepPrefix11_25_17_11777)))
    (span_join9 (testY11 25 17) 5889 5895 5911
    (span_join9 (testY11 25 17) 5889 5894 5895
    (span_checked9 (testY11 25 17) 5889 5 proof11_25item153)
    (spanYofT11 25 17 5894 11789 14565 29106 (by decide +kernel)
  sweepPrefix11_25_17_11789))
    (span_join9 (testY11 25 17) 5895 5910 5911
    (span_checked9 (testY11 25 17) 5895 15 proof11_25item154)
    (spanYofT11 25 17 5910 11821 14493 28960 (by decide +kernel)
  sweepPrefix11_25_17_11821))))
    (span_join9 (testY11 25 17) 5911 5949 5967
    (span_join9 (testY11 25 17) 5911 5917 5949
    (span_join9 (testY11 25 17) 5911 5916 5917
    (span_checked9 (testY11 25 17) 5911 5 proof11_25item155)
    (spanYofT11 25 17 5916 11833 14466 28906 (by decide +kernel)
  sweepPrefix11_25_17_11833))
    (span_join9 (testY11 25 17) 5917 5948 5949
    (span_checked9 (testY11 25 17) 5917 31 proof11_25item156)
    (spanYofT11 25 17 5948 11897 14324 28624 (by decide +kernel)
  sweepPrefix11_25_17_11897)))
    (span_join9 (testY11 25 17) 5949 5955 5967
    (span_join9 (testY11 25 17) 5949 5954 5955
    (span_checked9 (testY11 25 17) 5949 5 proof11_25item157)
    (spanYofT11 25 17 5954 11909 14298 28572 (by decide +kernel)
  sweepPrefix11_25_17_11909))
    (span_join9 (testY11 25 17) 5955 5966 5967
    (span_checked9 (testY11 25 17) 5955 11 proof11_25item158)
    (spanYofT11 25 17 5966 11933 14247 28469 (by decide +kernel)
  sweepPrefix11_25_17_11933))))))
    (span_join9 (testY11 25 17) 5967 6057 6144
    (span_join9 (testY11 25 17) 5967 6036 6057
    (span_join9 (testY11 25 17) 5967 6020 6036
    (span_join9 (testY11 25 17) 5967 6018 6020
    (span_checked9 (testY11 25 17) 5967 51 proof11_25item159)
    (span_join9 (testY11 25 17) 6018 6019 6020
    (spanYofT11 25 17 6018 12037 14029 28035 (by decide +kernel)
  sweepPrefix11_25_17_12037)
    (span_checked9 (testY11 25 17) 6019 1 proof11_25item160)))
    (span_join9 (testY11 25 17) 6020 6024 6036
    (span_join9 (testY11 25 17) 6020 6021 6024
    (spanYofT11 25 17 6020 12041 14021 28019 (by decide +kernel)
  sweepPrefix11_25_17_12041)
    (span_checked9 (testY11 25 17) 6021 3 proof11_25item161))
    (span_join9 (testY11 25 17) 6024 6025 6036
    (spanYofT11 25 17 6024 12049 14005 27986 (by decide +kernel)
  sweepPrefix11_25_17_12049)
    (span_checked9 (testY11 25 17) 6025 11 proof11_25item162))))
    (span_join9 (testY11 25 17) 6036 6049 6057
    (span_join9 (testY11 25 17) 6036 6037 6049
    (spanYofT11 25 17 6036 12073 13957 27889 (by decide +kernel)
  sweepPrefix11_25_17_12073)
    (span_join9 (testY11 25 17) 6037 6048 6049
    (span_checked9 (testY11 25 17) 6037 11 proof11_25item163)
    (spanYofT11 25 17 6048 12097 13909 27794 (by decide +kernel)
  sweepPrefix11_25_17_12097)))
    (span_join9 (testY11 25 17) 6049 6051 6057
    (span_join9 (testY11 25 17) 6049 6050 6051
    (span_checked9 (testY11 25 17) 6049 1 proof11_25item164)
    (spanYofT11 25 17 6050 12101 13901 27778 (by decide +kernel)
  sweepPrefix11_25_17_12101))
    (span_join9 (testY11 25 17) 6051 6056 6057
    (span_checked9 (testY11 25 17) 6051 5 proof11_25item165)
    (spanYofT11 25 17 6056 12113 13877 27731 (by decide +kernel)
  sweepPrefix11_25_17_12113)))))
    (span_join9 (testY11 25 17) 6057 6098 6144
    (span_join9 (testY11 25 17) 6057 6078 6098
    (span_join9 (testY11 25 17) 6057 6074 6078
    (span_checked9 (testY11 25 17) 6057 17 proof11_25item166)
    (span_join9 (testY11 25 17) 6074 6075 6078
    (spanYofT11 25 17 6074 12149 13807 27590 (by decide +kernel)
  sweepPrefix11_25_17_12149)
    (span_checked9 (testY11 25 17) 6075 3 proof11_25item167)))
    (span_join9 (testY11 25 17) 6078 6080 6098
    (span_join9 (testY11 25 17) 6078 6079 6080
    (spanYofT11 25 17 6078 12157 13791 27559 (by decide +kernel)
  sweepPrefix11_25_17_12157)
    (span_checked9 (testY11 25 17) 6079 1 proof11_25item168))
    (span_join9 (testY11 25 17) 6080 6081 6098
    (spanYofT11 25 17 6080 12161 13784 27543 (by decide +kernel)
  sweepPrefix11_25_17_12161)
    (span_checked9 (testY11 25 17) 6081 17 proof11_25item169))))
    (span_join9 (testY11 25 17) 6098 6134 6144
    (span_join9 (testY11 25 17) 6098 6120 6134
    (span_join9 (testY11 25 17) 6098 6099 6120
    (spanYofT11 25 17 6098 12197 13715 27406 (by decide +kernel)
  sweepPrefix11_25_17_12197)
    (span_checked9 (testY11 25 17) 6099 21 proof11_25item170))
    (span_join9 (testY11 25 17) 6120 6121 6134
    (spanYofT11 25 17 6120 12241 13632 27241 (by decide +kernel)
  sweepPrefix11_25_17_12241)
    (span_checked9 (testY11 25 17) 6121 13 proof11_25item171)))
    (span_join9 (testY11 25 17) 6134 6140 6144
    (span_join9 (testY11 25 17) 6134 6135 6140
    (spanYofT11 25 17 6134 12269 13580 27138 (by decide +kernel)
  sweepPrefix11_25_17_12269)
    (span_checked9 (testY11 25 17) 6135 5 proof11_25item172))
    (span_join9 (testY11 25 17) 6140 6141 6144
    (spanYofT11 25 17 6140 12281 13558 27094 (by decide +kernel)
  sweepPrefix11_25_17_12281)
    (span_checked9 (testY11 25 17) 6141 3 proof11_25item173))))))))
    (span_join9 (testY11 25 17) 6144 6476 6890
    (span_join9 (testY11 25 17) 6144 6285 6476
    (span_join9 (testY11 25 17) 6144 6206 6285
    (span_join9 (testY11 25 17) 6144 6187 6206
    (span_join9 (testY11 25 17) 6144 6151 6187
    (span_join9 (testY11 25 17) 6144 6145 6151
    (spanYofT11 25 17 6144 12289 13544 27064 (by decide +kernel)
  sweepPrefix11_25_17_12289)
    (span_join9 (testY11 25 17) 6145 6150 6151
    (span_checked9 (testY11 25 17) 6145 5 proof11_25item174)
    (spanYofT11 25 17 6150 12301 13522 27020 (by decide +kernel)
  sweepPrefix11_25_17_12301)))
    (span_join9 (testY11 25 17) 6151 6165 6187
    (span_join9 (testY11 25 17) 6151 6164 6165
    (span_checked9 (testY11 25 17) 6151 13 proof11_25item175)
    (spanYofT11 25 17 6164 12329 13471 26920 (by decide +kernel)
  sweepPrefix11_25_17_12329))
    (span_join9 (testY11 25 17) 6165 6186 6187
    (span_checked9 (testY11 25 17) 6165 21 proof11_25item176)
    (spanYofT11 25 17 6186 12373 13393 26764 (by decide +kernel)
  sweepPrefix11_25_17_12373))))
    (span_join9 (testY11 25 17) 6187 6200 6206
    (span_join9 (testY11 25 17) 6187 6188 6200
    (span_checked9 (testY11 25 17) 6187 1 proof11_25item177)
    (span_join9 (testY11 25 17) 6188 6189 6200
    (spanYofT11 25 17 6188 12377 13386 26750 (by decide +kernel)
  sweepPrefix11_25_17_12377)
    (span_checked9 (testY11 25 17) 6189 11 proof11_25item178)))
    (span_join9 (testY11 25 17) 6200 6204 6206
    (span_join9 (testY11 25 17) 6200 6201 6204
    (spanYofT11 25 17 6200 12401 13344 26666 (by decide +kernel)
  sweepPrefix11_25_17_12401)
    (span_checked9 (testY11 25 17) 6201 3 proof11_25item179))
    (span_join9 (testY11 25 17) 6204 6205 6206
    (spanYofT11 25 17 6204 12409 13330 26639 (by decide +kernel)
  sweepPrefix11_25_17_12409)
    (span_checked9 (testY11 25 17) 6205 1 proof11_25item180)))))
    (span_join9 (testY11 25 17) 6206 6229 6285
    (span_join9 (testY11 25 17) 6206 6211 6229
    (span_join9 (testY11 25 17) 6206 6207 6211
    (spanYofT11 25 17 6206 12413 13324 26624 (by decide +kernel)
  sweepPrefix11_25_17_12413)
    (span_join9 (testY11 25 17) 6207 6210 6211
    (span_checked9 (testY11 25 17) 6207 3 proof11_25item181)
    (spanYofT11 25 17 6210 12421 13310 26596 (by decide +kernel)
  sweepPrefix11_25_17_12421)))
    (span_join9 (testY11 25 17) 6211 6219 6229
    (span_join9 (testY11 25 17) 6211 6218 6219
    (span_checked9 (testY11 25 17) 6211 7 proof11_25item182)
    (spanYofT11 25 17 6218 12437 13282 26542 (by decide +kernel)
  sweepPrefix11_25_17_12437))
    (span_join9 (testY11 25 17) 6219 6228 6229
    (span_checked9 (testY11 25 17) 6219 9 proof11_25item183)
    (spanYofT11 25 17 6228 12457 13248 26474 (by decide +kernel)
  sweepPrefix11_25_17_12457))))
    (span_join9 (testY11 25 17) 6229 6271 6285
    (span_join9 (testY11 25 17) 6229 6249 6271
    (span_join9 (testY11 25 17) 6229 6248 6249
    (span_checked9 (testY11 25 17) 6229 19 proof11_25item184)
    (spanYofT11 25 17 6248 12497 13181 26339 (by decide +kernel)
  sweepPrefix11_25_17_12497))
    (span_join9 (testY11 25 17) 6249 6270 6271
    (span_checked9 (testY11 25 17) 6249 21 proof11_25item185)
    (spanYofT11 25 17 6270 12541 13108 26194 (by decide +kernel)
  sweepPrefix11_25_17_12541)))
    (span_join9 (testY11 25 17) 6271 6277 6285
    (span_join9 (testY11 25 17) 6271 6276 6277
    (span_checked9 (testY11 25 17) 6271 5 proof11_25item186)
    (spanYofT11 25 17 6276 12553 13088 26155 (by decide +kernel)
  sweepPrefix11_25_17_12553))
    (span_join9 (testY11 25 17) 6277 6284 6285
    (span_checked9 (testY11 25 17) 6277 7 proof11_25item187)
    (spanYofT11 25 17 6284 12569 13062 26103 (by decide +kernel)
  sweepPrefix11_25_17_12569))))))
    (span_join9 (testY11 25 17) 6285 6379 6476
    (span_join9 (testY11 25 17) 6285 6344 6379
    (span_join9 (testY11 25 17) 6285 6294 6344
    (span_join9 (testY11 25 17) 6285 6288 6294
    (span_checked9 (testY11 25 17) 6285 3 proof11_25item188)
    (span_join9 (testY11 25 17) 6288 6289 6294
    (spanYofT11 25 17 6288 12577 13049 26077 (by decide +kernel)
  sweepPrefix11_25_17_12577)
    (span_checked9 (testY11 25 17) 6289 5 proof11_25item189)))
    (span_join9 (testY11 25 17) 6294 6318 6344
    (span_join9 (testY11 25 17) 6294 6295 6318
    (spanYofT11 25 17 6294 12589 13030 26038 (by decide +kernel)
  sweepPrefix11_25_17_12589)
    (span_checked9 (testY11 25 17) 6295 23 proof11_25item190))
    (span_join9 (testY11 25 17) 6318 6319 6344
    (spanYofT11 25 17 6318 12637 12954 25885 (by decide +kernel)
  sweepPrefix11_25_17_12637)
    (span_checked9 (testY11 25 17) 6319 25 proof11_25item191))))
    (span_join9 (testY11 25 17) 6344 6357 6379
    (span_join9 (testY11 25 17) 6344 6345 6357
    (spanYofT11 25 17 6344 12689 12872 25723 (by decide +kernel)
  sweepPrefix11_25_17_12689)
    (span_join9 (testY11 25 17) 6345 6356 6357
    (span_checked9 (testY11 25 17) 6345 11 proof11_25item192)
    (spanYofT11 25 17 6356 12713 12836 25649 (by decide +kernel)
  sweepPrefix11_25_17_12713)))
    (span_join9 (testY11 25 17) 6357 6361 6379
    (span_join9 (testY11 25 17) 6357 6360 6361
    (span_checked9 (testY11 25 17) 6357 3 proof11_25item193)
    (spanYofT11 25 17 6360 12721 12823 25625 (by decide +kernel)
  sweepPrefix11_25_17_12721))
    (span_join9 (testY11 25 17) 6361 6378 6379
    (span_checked9 (testY11 25 17) 6361 17 proof11_25item194)
    (spanYofT11 25 17 6378 12757 12769 25516 (by decide +kernel)
  sweepPrefix11_25_17_12757)))))
    (span_join9 (testY11 25 17) 6379 6426 6476
    (span_join9 (testY11 25 17) 6379 6414 6426
    (span_join9 (testY11 25 17) 6379 6410 6414
    (span_checked9 (testY11 25 17) 6379 31 proof11_25item195)
    (span_join9 (testY11 25 17) 6410 6411 6414
    (spanYofT11 25 17 6410 12821 12674 25326 (by decide +kernel)
  sweepPrefix11_25_17_12821)
    (span_checked9 (testY11 25 17) 6411 3 proof11_25item196)))
    (span_join9 (testY11 25 17) 6414 6420 6426
    (span_join9 (testY11 25 17) 6414 6415 6420
    (spanYofT11 25 17 6414 12829 12662 25303 (by decide +kernel)
  sweepPrefix11_25_17_12829)
    (span_checked9 (testY11 25 17) 6415 5 proof11_25item197))
    (span_join9 (testY11 25 17) 6420 6421 6426
    (spanYofT11 25 17 6420 12841 12645 25267 (by decide +kernel)
  sweepPrefix11_25_17_12841)
    (span_checked9 (testY11 25 17) 6421 5 proof11_25item198))))
    (span_join9 (testY11 25 17) 6426 6458 6476
    (span_join9 (testY11 25 17) 6426 6444 6458
    (span_join9 (testY11 25 17) 6426 6427 6444
    (spanYofT11 25 17 6426 12853 12627 25233 (by decide +kernel)
  sweepPrefix11_25_17_12853)
    (span_checked9 (testY11 25 17) 6427 17 proof11_25item199))
    (span_join9 (testY11 25 17) 6444 6445 6458
    (spanYofT11 25 17 6444 12889 12575 25130 (by decide +kernel)
  sweepPrefix11_25_17_12889)
    (span_checked9 (testY11 25 17) 6445 13 proof11_25item200)))
    (span_join9 (testY11 25 17) 6458 6470 6476
    (span_join9 (testY11 25 17) 6458 6459 6470
    (spanYofT11 25 17 6458 12917 12536 25049 (by decide +kernel)
  sweepPrefix11_25_17_12917)
    (span_checked9 (testY11 25 17) 6459 11 proof11_25item201))
    (span_join9 (testY11 25 17) 6470 6471 6476
    (spanYofT11 25 17 6470 12941 12502 24982 (by decide +kernel)
  sweepPrefix11_25_17_12941)
    (span_checked9 (testY11 25 17) 6471 5 proof11_25item202)))))))
    (span_join9 (testY11 25 17) 6476 6729 6890
    (span_join9 (testY11 25 17) 6476 6620 6729
    (span_join9 (testY11 25 17) 6476 6547 6620
    (span_join9 (testY11 25 17) 6476 6505 6547
    (span_join9 (testY11 25 17) 6476 6477 6505
    (spanYofT11 25 17 6476 12953 12485 24949 (by decide +kernel)
  sweepPrefix11_25_17_12953)
    (span_join9 (testY11 25 17) 6477 6504 6505
    (span_checked9 (testY11 25 17) 6477 27 proof11_25item203)
    (spanYofT11 25 17 6504 13009 12408 24794 (by decide +kernel)
  sweepPrefix11_25_17_13009)))
    (span_join9 (testY11 25 17) 6505 6525 6547
    (span_join9 (testY11 25 17) 6505 6524 6525
    (span_checked9 (testY11 25 17) 6505 19 proof11_25item204)
    (spanYofT11 25 17 6524 13049 12354 24686 (by decide +kernel)
  sweepPrefix11_25_17_13049))
    (span_join9 (testY11 25 17) 6525 6546 6547
    (span_checked9 (testY11 25 17) 6525 21 proof11_25item205)
    (spanYofT11 25 17 6546 13093 12295 24569 (by decide +kernel)
  sweepPrefix11_25_17_13093))))
    (span_join9 (testY11 25 17) 6547 6560 6620
    (span_join9 (testY11 25 17) 6547 6554 6560
    (span_checked9 (testY11 25 17) 6547 7 proof11_25item206)
    (span_join9 (testY11 25 17) 6554 6555 6560
    (spanYofT11 25 17 6554 13109 12274 24526 (by decide +kernel)
  sweepPrefix11_25_17_13109)
    (span_checked9 (testY11 25 17) 6555 5 proof11_25item207)))
    (span_join9 (testY11 25 17) 6560 6608 6620
    (span_join9 (testY11 25 17) 6560 6561 6608
    (spanYofT11 25 17 6560 13121 12258 24495 (by decide +kernel)
  sweepPrefix11_25_17_13121)
    (span_checked9 (testY11 25 17) 6561 47 proof11_25item208))
    (span_join9 (testY11 25 17) 6608 6609 6620
    (spanYofT11 25 17 6608 13217 12134 24249 (by decide +kernel)
  sweepPrefix11_25_17_13217)
    (span_checked9 (testY11 25 17) 6609 11 proof11_25item209)))))
    (span_join9 (testY11 25 17) 6620 6669 6729
    (span_join9 (testY11 25 17) 6620 6625 6669
    (span_join9 (testY11 25 17) 6620 6621 6625
    (spanYofT11 25 17 6620 13241 12104 24188 (by decide +kernel)
  sweepPrefix11_25_17_13241)
    (span_join9 (testY11 25 17) 6621 6624 6625
    (span_checked9 (testY11 25 17) 6621 3 proof11_25item210)
    (spanYofT11 25 17 6624 13249 12094 24168 (by decide +kernel)
  sweepPrefix11_25_17_13249)))
    (span_join9 (testY11 25 17) 6625 6649 6669
    (span_join9 (testY11 25 17) 6625 6648 6649
    (span_checked9 (testY11 25 17) 6625 23 proof11_25item211)
    (spanYofT11 25 17 6648 13297 12035 24049 (by decide +kernel)
  sweepPrefix11_25_17_13297))
    (span_join9 (testY11 25 17) 6649 6668 6669
    (span_checked9 (testY11 25 17) 6649 19 proof11_25item212)
    (spanYofT11 25 17 6668 13337 11986 23951 (by decide +kernel)
  sweepPrefix11_25_17_13337))))
    (span_join9 (testY11 25 17) 6669 6709 6729
    (span_join9 (testY11 25 17) 6669 6691 6709
    (span_join9 (testY11 25 17) 6669 6690 6691
    (span_checked9 (testY11 25 17) 6669 21 proof11_25item213)
    (spanYofT11 25 17 6690 13381 11933 23845 (by decide +kernel)
  sweepPrefix11_25_17_13381))
    (span_join9 (testY11 25 17) 6691 6708 6709
    (span_checked9 (testY11 25 17) 6691 17 proof11_25item214)
    (spanYofT11 25 17 6708 13417 11890 23760 (by decide +kernel)
  sweepPrefix11_25_17_13417)))
    (span_join9 (testY11 25 17) 6709 6711 6729
    (span_join9 (testY11 25 17) 6709 6710 6711
    (span_checked9 (testY11 25 17) 6709 1 proof11_25item215)
    (spanYofT11 25 17 6710 13421 11886 23750 (by decide +kernel)
  sweepPrefix11_25_17_13421))
    (span_join9 (testY11 25 17) 6711 6728 6729
    (span_checked9 (testY11 25 17) 6711 17 proof11_25item216)
    (spanYofT11 25 17 6728 13457 11843 23667 (by decide +kernel)
  sweepPrefix11_25_17_13457))))))
    (span_join9 (testY11 25 17) 6729 6817 6890
    (span_join9 (testY11 25 17) 6729 6788 6817
    (span_join9 (testY11 25 17) 6729 6756 6788
    (span_join9 (testY11 25 17) 6729 6738 6756
    (span_checked9 (testY11 25 17) 6729 9 proof11_25item217)
    (span_join9 (testY11 25 17) 6738 6739 6756
    (spanYofT11 25 17 6738 13477 11820 23621 (by decide +kernel)
  sweepPrefix11_25_17_13477)
    (span_checked9 (testY11 25 17) 6739 17 proof11_25item218)))
    (span_join9 (testY11 25 17) 6756 6776 6788
    (span_join9 (testY11 25 17) 6756 6757 6776
    (spanYofT11 25 17 6756 13513 11779 23538 (by decide +kernel)
  sweepPrefix11_25_17_13513)
    (span_checked9 (testY11 25 17) 6757 19 proof11_25item219))
    (span_join9 (testY11 25 17) 6776 6777 6788
    (spanYofT11 25 17 6776 13553 11734 23447 (by decide +kernel)
  sweepPrefix11_25_17_13553)
    (span_checked9 (testY11 25 17) 6777 11 proof11_25item220))))
    (span_join9 (testY11 25 17) 6788 6799 6817
    (span_join9 (testY11 25 17) 6788 6789 6799
    (spanYofT11 25 17 6788 13577 11707 23393 (by decide +kernel)
  sweepPrefix11_25_17_13577)
    (span_join9 (testY11 25 17) 6789 6798 6799
    (span_checked9 (testY11 25 17) 6789 9 proof11_25item221)
    (spanYofT11 25 17 6798 13597 11685 23349 (by decide +kernel)
  sweepPrefix11_25_17_13597)))
    (span_join9 (testY11 25 17) 6799 6807 6817
    (span_join9 (testY11 25 17) 6799 6806 6807
    (span_checked9 (testY11 25 17) 6799 7 proof11_25item222)
    (spanYofT11 25 17 6806 13613 11667 23314 (by decide +kernel)
  sweepPrefix11_25_17_13613))
    (span_join9 (testY11 25 17) 6807 6816 6817
    (span_checked9 (testY11 25 17) 6807 9 proof11_25item223)
    (spanYofT11 25 17 6816 13633 11645 23270 (by decide +kernel)
  sweepPrefix11_25_17_13633)))))
    (span_join9 (testY11 25 17) 6817 6854 6890
    (span_join9 (testY11 25 17) 6817 6840 6854
    (span_join9 (testY11 25 17) 6817 6834 6840
    (span_checked9 (testY11 25 17) 6817 17 proof11_25item224)
    (span_join9 (testY11 25 17) 6834 6835 6840
    (spanYofT11 25 17 6834 13669 11606 23191 (by decide +kernel)
  sweepPrefix11_25_17_13669)
    (span_checked9 (testY11 25 17) 6835 5 proof11_25item225)))
    (span_join9 (testY11 25 17) 6840 6848 6854
    (span_join9 (testY11 25 17) 6840 6841 6848
    (spanYofT11 25 17 6840 13681 11593 23165 (by decide +kernel)
  sweepPrefix11_25_17_13681)
    (span_checked9 (testY11 25 17) 6841 7 proof11_25item226))
    (span_join9 (testY11 25 17) 6848 6849 6854
    (spanYofT11 25 17 6848 13697 11576 23131 (by decide +kernel)
  sweepPrefix11_25_17_13697)
    (span_checked9 (testY11 25 17) 6849 5 proof11_25item227))))
    (span_join9 (testY11 25 17) 6854 6864 6890
    (span_join9 (testY11 25 17) 6854 6860 6864
    (span_join9 (testY11 25 17) 6854 6855 6860
    (spanYofT11 25 17 6854 13709 11563 23105 (by decide +kernel)
  sweepPrefix11_25_17_13709)
    (span_checked9 (testY11 25 17) 6855 5 proof11_25item228))
    (span_join9 (testY11 25 17) 6860 6861 6864
    (spanYofT11 25 17 6860 13721 11550 23080 (by decide +kernel)
  sweepPrefix11_25_17_13721)
    (span_checked9 (testY11 25 17) 6861 3 proof11_25item229)))
    (span_join9 (testY11 25 17) 6864 6878 6890
    (span_join9 (testY11 25 17) 6864 6865 6878
    (spanYofT11 25 17 6864 13729 11541 23063 (by decide +kernel)
  sweepPrefix11_25_17_13729)
    (span_checked9 (testY11 25 17) 6865 13 proof11_25item230))
    (span_join9 (testY11 25 17) 6878 6879 6890
    (spanYofT11 25 17 6878 13757 11512 23004 (by decide +kernel)
  sweepPrefix11_25_17_13757)
    (span_checked9 (testY11 25 17) 6879 11 proof11_25item231))))))))))
    (span_join9 (testY11 25 17) 6890 8667 22951
    (span_join9 (testY11 25 17) 6890 7681 8667
    (span_join9 (testY11 25 17) 6890 7311 7681
    (span_join9 (testY11 25 17) 6890 7110 7311
    (span_join9 (testY11 25 17) 6890 7004 7110
    (span_join9 (testY11 25 17) 6890 6957 7004
    (span_join9 (testY11 25 17) 6890 6915 6957
    (span_join9 (testY11 25 17) 6890 6891 6915
    (spanYofT11 25 17 6890 13781 11487 22954 (by decide +kernel)
  sweepPrefix11_25_17_13781)
    (span_join9 (testY11 25 17) 6891 6914 6915
    (span_checked9 (testY11 25 17) 6891 23 proof11_25item232)
    (spanYofT11 25 17 6914 13829 11437 22855 (by decide +kernel)
  sweepPrefix11_25_17_13829)))
    (span_join9 (testY11 25 17) 6915 6939 6957
    (span_join9 (testY11 25 17) 6915 6938 6939
    (span_checked9 (testY11 25 17) 6915 23 proof11_25item233)
    (spanYofT11 25 17 6938 13877 11388 22757 (by decide +kernel)
  sweepPrefix11_25_17_13877))
    (span_join9 (testY11 25 17) 6939 6956 6957
    (span_checked9 (testY11 25 17) 6939 17 proof11_25item234)
    (spanYofT11 25 17 6956 13913 11352 22685 (by decide +kernel)
  sweepPrefix11_25_17_13913))))
    (span_join9 (testY11 25 17) 6957 6966 7004
    (span_join9 (testY11 25 17) 6957 6960 6966
    (span_checked9 (testY11 25 17) 6957 3 proof11_25item235)
    (span_join9 (testY11 25 17) 6960 6961 6966
    (spanYofT11 25 17 6960 13921 11344 22669 (by decide +kernel)
  sweepPrefix11_25_17_13921)
    (span_checked9 (testY11 25 17) 6961 5 proof11_25item236)))
    (span_join9 (testY11 25 17) 6966 6998 7004
    (span_join9 (testY11 25 17) 6966 6967 6998
    (spanYofT11 25 17 6966 13933 11332 22645 (by decide +kernel)
  sweepPrefix11_25_17_13933)
    (span_checked9 (testY11 25 17) 6967 31 proof11_25item237))
    (span_join9 (testY11 25 17) 6998 6999 7004
    (spanYofT11 25 17 6998 13997 11269 22519 (by decide +kernel)
  sweepPrefix11_25_17_13997)
    (span_checked9 (testY11 25 17) 6999 5 proof11_25item238)))))
    (span_join9 (testY11 25 17) 7004 7041 7110
    (span_join9 (testY11 25 17) 7004 7015 7041
    (span_join9 (testY11 25 17) 7004 7005 7015
    (spanYofT11 25 17 7004 14009 11258 22495 (by decide +kernel)
  sweepPrefix11_25_17_14009)
    (span_join9 (testY11 25 17) 7005 7014 7015
    (span_checked9 (testY11 25 17) 7005 9 proof11_25item239)
    (spanYofT11 25 17 7014 14029 11238 22457 (by decide +kernel)
  sweepPrefix11_25_17_14029)))
    (span_join9 (testY11 25 17) 7015 7017 7041
    (span_join9 (testY11 25 17) 7015 7016 7017
    (span_checked9 (testY11 25 17) 7015 1 proof11_25item240)
    (spanYofT11 25 17 7016 14033 11234 22450 (by decide +kernel)
  sweepPrefix11_25_17_14033))
    (span_join9 (testY11 25 17) 7017 7040 7041
    (span_checked9 (testY11 25 17) 7017 23 proof11_25item241)
    (spanYofT11 25 17 7040 14081 11189 22357 (by decide +kernel)
  sweepPrefix11_25_17_14081))))
    (span_join9 (testY11 25 17) 7041 7086 7110
    (span_join9 (testY11 25 17) 7041 7074 7086
    (span_checked9 (testY11 25 17) 7041 33 proof11_25item242)
    (span_join9 (testY11 25 17) 7074 7075 7086
    (spanYofT11 25 17 7074 14149 11125 22230 (by decide +kernel)
  sweepPrefix11_25_17_14149)
    (span_checked9 (testY11 25 17) 7075 11 proof11_25item243)))
    (span_join9 (testY11 25 17) 7086 7098 7110
    (span_join9 (testY11 25 17) 7086 7087 7098
    (spanYofT11 25 17 7086 14173 11103 22186 (by decide +kernel)
  sweepPrefix11_25_17_14173)
    (span_checked9 (testY11 25 17) 7087 11 proof11_25item244))
    (span_join9 (testY11 25 17) 7098 7099 7110
    (spanYofT11 25 17 7098 14197 11081 22142 (by decide +kernel)
  sweepPrefix11_25_17_14197)
    (span_checked9 (testY11 25 17) 7099 11 proof11_25item245))))))
    (span_join9 (testY11 25 17) 7110 7224 7311
    (span_join9 (testY11 25 17) 7110 7185 7224
    (span_join9 (testY11 25 17) 7110 7125 7185
    (span_join9 (testY11 25 17) 7110 7111 7125
    (spanYofT11 25 17 7110 14221 11059 22098 (by decide +kernel)
  sweepPrefix11_25_17_14221)
    (span_join9 (testY11 25 17) 7111 7124 7125
    (span_checked9 (testY11 25 17) 7111 13 proof11_25item246)
    (spanYofT11 25 17 7124 14249 11033 22048 (by decide +kernel)
  sweepPrefix11_25_17_14249)))
    (span_join9 (testY11 25 17) 7125 7171 7185
    (span_join9 (testY11 25 17) 7125 7170 7171
    (span_checked9 (testY11 25 17) 7125 45 proof11_25item247)
    (spanYofT11 25 17 7170 14341 10952 21885 (by decide +kernel)
  sweepPrefix11_25_17_14341))
    (span_join9 (testY11 25 17) 7171 7184 7185
    (span_checked9 (testY11 25 17) 7171 13 proof11_25item248)
    (spanYofT11 25 17 7184 14369 10927 21836 (by decide +kernel)
  sweepPrefix11_25_17_14369))))
    (span_join9 (testY11 25 17) 7185 7200 7224
    (span_join9 (testY11 25 17) 7185 7194 7200
    (span_checked9 (testY11 25 17) 7185 9 proof11_25item249)
    (span_join9 (testY11 25 17) 7194 7195 7200
    (spanYofT11 25 17 7194 14389 10910 21801 (by decide +kernel)
  sweepPrefix11_25_17_14389)
    (span_checked9 (testY11 25 17) 7195 5 proof11_25item250)))
    (span_join9 (testY11 25 17) 7200 7218 7224
    (span_join9 (testY11 25 17) 7200 7201 7218
    (spanYofT11 25 17 7200 14401 10900 21781 (by decide +kernel)
  sweepPrefix11_25_17_14401)
    (span_checked9 (testY11 25 17) 7201 17 proof11_25item251))
    (span_join9 (testY11 25 17) 7218 7219 7224
    (spanYofT11 25 17 7218 14437 10869 21719 (by decide +kernel)
  sweepPrefix11_25_17_14437)
    (span_checked9 (testY11 25 17) 7219 5 proof11_25item252)))))
    (span_join9 (testY11 25 17) 7224 7275 7311
    (span_join9 (testY11 25 17) 7224 7267 7275
    (span_join9 (testY11 25 17) 7224 7225 7267
    (spanYofT11 25 17 7224 14449 10859 21699 (by decide +kernel)
  sweepPrefix11_25_17_14449)
    (span_join9 (testY11 25 17) 7225 7266 7267
    (span_checked9 (testY11 25 17) 7225 41 proof11_25item253)
    (spanYofT11 25 17 7266 14533 10788 21559 (by decide +kernel)
  sweepPrefix11_25_17_14533)))
    (span_join9 (testY11 25 17) 7267 7269 7275
    (span_join9 (testY11 25 17) 7267 7268 7269
    (span_checked9 (testY11 25 17) 7267 1 proof11_25item254)
    (spanYofT11 25 17 7268 14537 10785 21552 (by decide +kernel)
  sweepPrefix11_25_17_14537))
    (span_join9 (testY11 25 17) 7269 7274 7275
    (span_checked9 (testY11 25 17) 7269 5 proof11_25item255)
    (spanYofT11 25 17 7274 14549 10775 21532 (by decide +kernel)
  sweepPrefix11_25_17_14549))))
    (span_join9 (testY11 25 17) 7275 7281 7311
    (span_join9 (testY11 25 17) 7275 7279 7281
    (span_join9 (testY11 25 17) 7275 7278 7279
    (span_checked9 (testY11 25 17) 7275 3 proof11_25item256)
    (spanYofT11 25 17 7278 14557 10769 21518 (by decide +kernel)
  sweepPrefix11_25_17_14557))
    (span_join9 (testY11 25 17) 7279 7280 7281
    (span_checked9 (testY11 25 17) 7279 1 proof11_25item257)
    (spanYofT11 25 17 7280 14561 10765 21513 (by decide +kernel)
  sweepPrefix11_25_17_14561)))
    (span_join9 (testY11 25 17) 7281 7297 7311
    (span_join9 (testY11 25 17) 7281 7296 7297
    (span_checked9 (testY11 25 17) 7281 15 proof11_25item258)
    (spanYofT11 25 17 7296 14593 10739 21460 (by decide +kernel)
  sweepPrefix11_25_17_14593))
    (span_join9 (testY11 25 17) 7297 7310 7311
    (span_checked9 (testY11 25 17) 7297 13 proof11_25item259)
    (spanYofT11 25 17 7310 14621 10717 21414 (by decide +kernel)
  sweepPrefix11_25_17_14621)))))))
    (span_join9 (testY11 25 17) 7311 7530 7681
    (span_join9 (testY11 25 17) 7311 7411 7530
    (span_join9 (testY11 25 17) 7311 7368 7411
    (span_join9 (testY11 25 17) 7311 7326 7368
    (span_join9 (testY11 25 17) 7311 7316 7326
    (span_checked9 (testY11 25 17) 7311 5 proof11_25item260)
    (span_join9 (testY11 25 17) 7316 7317 7326
    (spanYofT11 25 17 7316 14633 10707 21395 (by decide +kernel)
  sweepPrefix11_25_17_14633)
    (span_checked9 (testY11 25 17) 7317 9 proof11_25item261)))
    (span_join9 (testY11 25 17) 7326 7334 7368
    (span_join9 (testY11 25 17) 7326 7327 7334
    (spanYofT11 25 17 7326 14653 10691 21363 (by decide +kernel)
  sweepPrefix11_25_17_14653)
    (span_checked9 (testY11 25 17) 7327 7 proof11_25item262))
    (span_join9 (testY11 25 17) 7334 7335 7368
    (spanYofT11 25 17 7334 14669 10678 21338 (by decide +kernel)
  sweepPrefix11_25_17_14669)
    (span_checked9 (testY11 25 17) 7335 33 proof11_25item263))))
    (span_join9 (testY11 25 17) 7368 7377 7411
    (span_join9 (testY11 25 17) 7368 7369 7377
    (spanYofT11 25 17 7368 14737 10625 21231 (by decide +kernel)
  sweepPrefix11_25_17_14737)
    (span_join9 (testY11 25 17) 7369 7376 7377
    (span_checked9 (testY11 25 17) 7369 7 proof11_25item264)
    (spanYofT11 25 17 7376 14753 10612 21206 (by decide +kernel)
  sweepPrefix11_25_17_14753)))
    (span_join9 (testY11 25 17) 7377 7407 7411
    (span_join9 (testY11 25 17) 7377 7406 7407
    (span_checked9 (testY11 25 17) 7377 29 proof11_25item265)
    (spanYofT11 25 17 7406 14813 10566 21114 (by decide +kernel)
  sweepPrefix11_25_17_14813))
    (span_join9 (testY11 25 17) 7407 7410 7411
    (span_checked9 (testY11 25 17) 7407 3 proof11_25item266)
    (spanYofT11 25 17 7410 14821 10560 21101 (by decide +kernel)
  sweepPrefix11_25_17_14821)))))
    (span_join9 (testY11 25 17) 7411 7484 7530
    (span_join9 (testY11 25 17) 7411 7448 7484
    (span_join9 (testY11 25 17) 7411 7434 7448
    (span_checked9 (testY11 25 17) 7411 23 proof11_25item267)
    (span_join9 (testY11 25 17) 7434 7435 7448
    (spanYofT11 25 17 7434 14869 10523 21029 (by decide +kernel)
  sweepPrefix11_25_17_14869)
    (span_checked9 (testY11 25 17) 7435 13 proof11_25item268)))
    (span_join9 (testY11 25 17) 7448 7464 7484
    (span_join9 (testY11 25 17) 7448 7449 7464
    (spanYofT11 25 17 7448 14897 10502 20988 (by decide +kernel)
  sweepPrefix11_25_17_14897)
    (span_checked9 (testY11 25 17) 7449 15 proof11_25item269))
    (span_join9 (testY11 25 17) 7464 7465 7484
    (spanYofT11 25 17 7464 14929 10479 20939 (by decide +kernel)
  sweepPrefix11_25_17_14929)
    (span_checked9 (testY11 25 17) 7465 19 proof11_25item270))))
    (span_join9 (testY11 25 17) 7484 7508 7530
    (span_join9 (testY11 25 17) 7484 7506 7508
    (span_join9 (testY11 25 17) 7484 7485 7506
    (spanYofT11 25 17 7484 14969 10449 20881 (by decide +kernel)
  sweepPrefix11_25_17_14969)
    (span_checked9 (testY11 25 17) 7485 21 proof11_25item271))
    (span_join9 (testY11 25 17) 7506 7507 7508
    (spanYofT11 25 17 7506 15013 10417 20817 (by decide +kernel)
  sweepPrefix11_25_17_15013)
    (span_checked9 (testY11 25 17) 7507 1 proof11_25item272)))
    (span_join9 (testY11 25 17) 7508 7526 7530
    (span_join9 (testY11 25 17) 7508 7509 7526
    (spanYofT11 25 17 7508 15017 10414 20812 (by decide +kernel)
  sweepPrefix11_25_17_15017)
    (span_checked9 (testY11 25 17) 7509 17 proof11_25item273))
    (span_join9 (testY11 25 17) 7526 7527 7530
    (spanYofT11 25 17 7526 15053 10389 20759 (by decide +kernel)
  sweepPrefix11_25_17_15053)
    (span_checked9 (testY11 25 17) 7527 3 proof11_25item274))))))
    (span_join9 (testY11 25 17) 7530 7596 7681
    (span_join9 (testY11 25 17) 7530 7561 7596
    (span_join9 (testY11 25 17) 7530 7537 7561
    (span_join9 (testY11 25 17) 7530 7531 7537
    (spanYofT11 25 17 7530 15061 10383 20748 (by decide +kernel)
  sweepPrefix11_25_17_15061)
    (span_join9 (testY11 25 17) 7531 7536 7537
    (span_checked9 (testY11 25 17) 7531 5 proof11_25item275)
    (spanYofT11 25 17 7536 15073 10374 20731 (by decide +kernel)
  sweepPrefix11_25_17_15073)))
    (span_join9 (testY11 25 17) 7537 7551 7561
    (span_join9 (testY11 25 17) 7537 7550 7551
    (span_checked9 (testY11 25 17) 7537 13 proof11_25item276)
    (spanYofT11 25 17 7550 15101 10354 20692 (by decide +kernel)
  sweepPrefix11_25_17_15101))
    (span_join9 (testY11 25 17) 7551 7560 7561
    (span_checked9 (testY11 25 17) 7551 9 proof11_25item277)
    (spanYofT11 25 17 7560 15121 10340 20664 (by decide +kernel)
  sweepPrefix11_25_17_15121))))
    (span_join9 (testY11 25 17) 7561 7574 7596
    (span_join9 (testY11 25 17) 7561 7568 7574
    (span_checked9 (testY11 25 17) 7561 7 proof11_25item278)
    (span_join9 (testY11 25 17) 7568 7569 7574
    (spanYofT11 25 17 7568 15137 10329 20641 (by decide +kernel)
  sweepPrefix11_25_17_15137)
    (span_checked9 (testY11 25 17) 7569 5 proof11_25item279)))
    (span_join9 (testY11 25 17) 7574 7586 7596
    (span_join9 (testY11 25 17) 7574 7575 7586
    (spanYofT11 25 17 7574 15149 10321 20624 (by decide +kernel)
  sweepPrefix11_25_17_15149)
    (span_checked9 (testY11 25 17) 7575 11 proof11_25item280))
    (span_join9 (testY11 25 17) 7586 7587 7596
    (spanYofT11 25 17 7586 15173 10304 20591 (by decide +kernel)
  sweepPrefix11_25_17_15173)
    (span_checked9 (testY11 25 17) 7587 9 proof11_25item281)))))
    (span_join9 (testY11 25 17) 7596 7635 7681
    (span_join9 (testY11 25 17) 7596 7617 7635
    (span_join9 (testY11 25 17) 7596 7597 7617
    (spanYofT11 25 17 7596 15193 10290 20564 (by decide +kernel)
  sweepPrefix11_25_17_15193)
    (span_join9 (testY11 25 17) 7597 7616 7617
    (span_checked9 (testY11 25 17) 7597 19 proof11_25item282)
    (spanYofT11 25 17 7616 15233 10263 20508 (by decide +kernel)
  sweepPrefix11_25_17_15233)))
    (span_join9 (testY11 25 17) 7617 7621 7635
    (span_join9 (testY11 25 17) 7617 7620 7621
    (span_checked9 (testY11 25 17) 7617 3 proof11_25item283)
    (spanYofT11 25 17 7620 15241 10258 20497 (by decide +kernel)
  sweepPrefix11_25_17_15241))
    (span_join9 (testY11 25 17) 7621 7634 7635
    (span_checked9 (testY11 25 17) 7621 13 proof11_25item284)
    (spanYofT11 25 17 7634 15269 10239 20459 (by decide +kernel)
  sweepPrefix11_25_17_15269))))
    (span_join9 (testY11 25 17) 7635 7657 7681
    (span_join9 (testY11 25 17) 7635 7639 7657
    (span_join9 (testY11 25 17) 7635 7638 7639
    (span_checked9 (testY11 25 17) 7635 3 proof11_25item285)
    (spanYofT11 25 17 7638 15277 10233 20449 (by decide +kernel)
  sweepPrefix11_25_17_15277))
    (span_join9 (testY11 25 17) 7639 7656 7657
    (span_checked9 (testY11 25 17) 7639 17 proof11_25item286)
    (spanYofT11 25 17 7656 15313 10209 20401 (by decide +kernel)
  sweepPrefix11_25_17_15313)))
    (span_join9 (testY11 25 17) 7657 7675 7681
    (span_join9 (testY11 25 17) 7657 7674 7675
    (span_checked9 (testY11 25 17) 7657 17 proof11_25item287)
    (spanYofT11 25 17 7674 15349 10185 20353 (by decide +kernel)
  sweepPrefix11_25_17_15349))
    (span_join9 (testY11 25 17) 7675 7680 7681
    (span_checked9 (testY11 25 17) 7675 5 proof11_25item288)
    (spanYofT11 25 17 7680 15361 10177 20337 (by decide +kernel)
  sweepPrefix11_25_17_15361))))))))
    (span_join9 (testY11 25 17) 7681 8175 8667
    (span_join9 (testY11 25 17) 7681 7940 8175
    (span_join9 (testY11 25 17) 7681 7785 7940
    (span_join9 (testY11 25 17) 7681 7736 7785
    (span_join9 (testY11 25 17) 7681 7700 7736
    (span_join9 (testY11 25 17) 7681 7686 7700
    (span_checked9 (testY11 25 17) 7681 5 proof11_25item289)
    (span_join9 (testY11 25 17) 7686 7687 7700
    (spanYofT11 25 17 7686 15373 10169 20322 (by decide +kernel)
  sweepPrefix11_25_17_15373)
    (span_checked9 (testY11 25 17) 7687 13 proof11_25item290)))
    (span_join9 (testY11 25 17) 7700 7730 7736
    (span_join9 (testY11 25 17) 7700 7701 7730
    (spanYofT11 25 17 7700 15401 10151 20285 (by decide +kernel)
  sweepPrefix11_25_17_15401)
    (span_checked9 (testY11 25 17) 7701 29 proof11_25item291))
    (span_join9 (testY11 25 17) 7730 7731 7736
    (spanYofT11 25 17 7730 15461 10112 20207 (by decide +kernel)
  sweepPrefix11_25_17_15461)
    (span_checked9 (testY11 25 17) 7731 5 proof11_25item292))))
    (span_join9 (testY11 25 17) 7736 7747 7785
    (span_join9 (testY11 25 17) 7736 7737 7747
    (spanYofT11 25 17 7736 15473 10104 20192 (by decide +kernel)
  sweepPrefix11_25_17_15473)
    (span_join9 (testY11 25 17) 7737 7746 7747
    (span_checked9 (testY11 25 17) 7737 9 proof11_25item293)
    (spanYofT11 25 17 7746 15493 10092 20166 (by decide +kernel)
  sweepPrefix11_25_17_15493)))
    (span_join9 (testY11 25 17) 7747 7771 7785
    (span_join9 (testY11 25 17) 7747 7770 7771
    (span_checked9 (testY11 25 17) 7747 23 proof11_25item294)
    (spanYofT11 25 17 7770 15541 10061 20106 (by decide +kernel)
  sweepPrefix11_25_17_15541))
    (span_join9 (testY11 25 17) 7771 7784 7785
    (span_checked9 (testY11 25 17) 7771 13 proof11_25item295)
    (spanYofT11 25 17 7784 15569 10044 20070 (by decide +kernel)
  sweepPrefix11_25_17_15569)))))
    (span_join9 (testY11 25 17) 7785 7868 7940
    (span_join9 (testY11 25 17) 7785 7814 7868
    (span_join9 (testY11 25 17) 7785 7800 7814
    (span_checked9 (testY11 25 17) 7785 15 proof11_25item296)
    (span_join9 (testY11 25 17) 7800 7801 7814
    (spanYofT11 25 17 7800 15601 10024 20031 (by decide +kernel)
  sweepPrefix11_25_17_15601)
    (span_checked9 (testY11 25 17) 7801 13 proof11_25item297)))
    (span_join9 (testY11 25 17) 7814 7866 7868
    (span_join9 (testY11 25 17) 7814 7815 7866
    (spanYofT11 25 17 7814 15629 10007 19996 (by decide +kernel)
  sweepPrefix11_25_17_15629)
    (span_checked9 (testY11 25 17) 7815 51 proof11_25item298))
    (span_join9 (testY11 25 17) 7866 7867 7868
    (spanYofT11 25 17 7866 15733 9943 19870 (by decide +kernel)
  sweepPrefix11_25_17_15733)
    (span_checked9 (testY11 25 17) 7867 1 proof11_25item299))))
    (span_join9 (testY11 25 17) 7868 7904 7940
    (span_join9 (testY11 25 17) 7868 7898 7904
    (span_join9 (testY11 25 17) 7868 7869 7898
    (spanYofT11 25 17 7868 15737 9941 19865 (by decide +kernel)
  sweepPrefix11_25_17_15737)
    (span_checked9 (testY11 25 17) 7869 29 proof11_25item300))
    (span_join9 (testY11 25 17) 7898 7899 7904
    (spanYofT11 25 17 7898 15797 9905 19794 (by decide +kernel)
  sweepPrefix11_25_17_15797)
    (span_checked9 (testY11 25 17) 7899 5 proof11_25item301)))
    (span_join9 (testY11 25 17) 7904 7938 7940
    (span_join9 (testY11 25 17) 7904 7905 7938
    (spanYofT11 25 17 7904 15809 9898 19780 (by decide +kernel)
  sweepPrefix11_25_17_15809)
    (span_checked9 (testY11 25 17) 7905 33 proof11_25item302))
    (span_join9 (testY11 25 17) 7938 7939 7940
    (spanYofT11 25 17 7938 15877 9859 19700 (by decide +kernel)
  sweepPrefix11_25_17_15877)
    (span_checked9 (testY11 25 17) 7939 1 proof11_25item303))))))
    (span_join9 (testY11 25 17) 7940 8048 8175
    (span_join9 (testY11 25 17) 7940 7969 8048
    (span_join9 (testY11 25 17) 7940 7951 7969
    (span_join9 (testY11 25 17) 7940 7941 7951
    (spanYofT11 25 17 7940 15881 9856 19696 (by decide +kernel)
  sweepPrefix11_25_17_15881)
    (span_join9 (testY11 25 17) 7941 7950 7951
    (span_checked9 (testY11 25 17) 7941 9 proof11_25item304)
    (spanYofT11 25 17 7950 15901 9845 19673 (by decide +kernel)
  sweepPrefix11_25_17_15901)))
    (span_join9 (testY11 25 17) 7951 7957 7969
    (span_join9 (testY11 25 17) 7951 7956 7957
    (span_checked9 (testY11 25 17) 7951 5 proof11_25item305)
    (spanYofT11 25 17 7956 15913 9838 19659 (by decide +kernel)
  sweepPrefix11_25_17_15913))
    (span_join9 (testY11 25 17) 7957 7968 7969
    (span_checked9 (testY11 25 17) 7957 11 proof11_25item306)
    (spanYofT11 25 17 7968 15937 9824 19632 (by decide +kernel)
  sweepPrefix11_25_17_15937))))
    (span_join9 (testY11 25 17) 7969 8030 8048
    (span_join9 (testY11 25 17) 7969 8016 8030
    (span_checked9 (testY11 25 17) 7969 47 proof11_25item307)
    (span_join9 (testY11 25 17) 8016 8017 8030
    (spanYofT11 25 17 8016 16033 9770 19524 (by decide +kernel)
  sweepPrefix11_25_17_16033)
    (span_checked9 (testY11 25 17) 8017 13 proof11_25item308)))
    (span_join9 (testY11 25 17) 8030 8034 8048
    (span_join9 (testY11 25 17) 8030 8031 8034
    (spanYofT11 25 17 8030 16061 9754 19493 (by decide +kernel)
  sweepPrefix11_25_17_16061)
    (span_checked9 (testY11 25 17) 8031 3 proof11_25item309))
    (span_join9 (testY11 25 17) 8034 8035 8048
    (spanYofT11 25 17 8034 16069 9750 19484 (by decide +kernel)
  sweepPrefix11_25_17_16069)
    (span_checked9 (testY11 25 17) 8035 13 proof11_25item310)))))
    (span_join9 (testY11 25 17) 8048 8109 8175
    (span_join9 (testY11 25 17) 8048 8095 8109
    (span_join9 (testY11 25 17) 8048 8049 8095
    (spanYofT11 25 17 8048 16097 9735 19452 (by decide +kernel)
  sweepPrefix11_25_17_16097)
    (span_join9 (testY11 25 17) 8049 8094 8095
    (span_checked9 (testY11 25 17) 8049 45 proof11_25item311)
    (spanYofT11 25 17 8094 16189 9685 19353 (by decide +kernel)
  sweepPrefix11_25_17_16189)))
    (span_join9 (testY11 25 17) 8095 8097 8109
    (span_join9 (testY11 25 17) 8095 8096 8097
    (span_checked9 (testY11 25 17) 8095 1 proof11_25item312)
    (spanYofT11 25 17 8096 16193 9683 19348 (by decide +kernel)
  sweepPrefix11_25_17_16193))
    (span_join9 (testY11 25 17) 8097 8108 8109
    (span_checked9 (testY11 25 17) 8097 11 proof11_25item313)
    (spanYofT11 25 17 8108 16217 9670 19323 (by decide +kernel)
  sweepPrefix11_25_17_16217))))
    (span_join9 (testY11 25 17) 8109 8137 8175
    (span_join9 (testY11 25 17) 8109 8115 8137
    (span_join9 (testY11 25 17) 8109 8114 8115
    (span_checked9 (testY11 25 17) 8109 5 proof11_25item314)
    (spanYofT11 25 17 8114 16229 9663 19311 (by decide +kernel)
  sweepPrefix11_25_17_16229))
    (span_join9 (testY11 25 17) 8115 8136 8137
    (span_checked9 (testY11 25 17) 8115 21 proof11_25item315)
    (spanYofT11 25 17 8136 16273 9640 19264 (by decide +kernel)
  sweepPrefix11_25_17_16273)))
    (span_join9 (testY11 25 17) 8137 8167 8175
    (span_join9 (testY11 25 17) 8137 8166 8167
    (span_checked9 (testY11 25 17) 8137 29 proof11_25item316)
    (spanYofT11 25 17 8166 16333 9609 19201 (by decide +kernel)
  sweepPrefix11_25_17_16333))
    (span_join9 (testY11 25 17) 8167 8174 8175
    (span_checked9 (testY11 25 17) 8167 7 proof11_25item317)
    (spanYofT11 25 17 8174 16349 9600 19185 (by decide +kernel)
  sweepPrefix11_25_17_16349)))))))
    (span_join9 (testY11 25 17) 8175 8460 8667
    (span_join9 (testY11 25 17) 8175 8265 8460
    (span_join9 (testY11 25 17) 8175 8208 8265
    (span_join9 (testY11 25 17) 8175 8184 8208
    (span_join9 (testY11 25 17) 8175 8180 8184
    (span_checked9 (testY11 25 17) 8175 5 proof11_25item318)
    (span_join9 (testY11 25 17) 8180 8181 8184
    (spanYofT11 25 17 8180 16361 9594 19172 (by decide +kernel)
  sweepPrefix11_25_17_16361)
    (span_checked9 (testY11 25 17) 8181 3 proof11_25item319)))
    (span_join9 (testY11 25 17) 8184 8190 8208
    (span_join9 (testY11 25 17) 8184 8185 8190
    (spanYofT11 25 17 8184 16369 9590 19164 (by decide +kernel)
  sweepPrefix11_25_17_16369)
    (span_checked9 (testY11 25 17) 8185 5 proof11_25item320))
    (span_join9 (testY11 25 17) 8190 8191 8208
    (spanYofT11 25 17 8190 16381 9584 19151 (by decide +kernel)
  sweepPrefix11_25_17_16381)
    (span_checked9 (testY11 25 17) 8191 17 proof11_25item321))))
    (span_join9 (testY11 25 17) 8208 8227 8265
    (span_join9 (testY11 25 17) 8208 8209 8227
    (spanYofT11 25 17 8208 16417 9565 19115 (by decide +kernel)
  sweepPrefix11_25_17_16417)
    (span_join9 (testY11 25 17) 8209 8226 8227
    (span_checked9 (testY11 25 17) 8209 17 proof11_25item322)
    (spanYofT11 25 17 8226 16453 9547 19078 (by decide +kernel)
  sweepPrefix11_25_17_16453)))
    (span_join9 (testY11 25 17) 8227 8247 8265
    (span_join9 (testY11 25 17) 8227 8246 8247
    (span_checked9 (testY11 25 17) 8227 19 proof11_25item323)
    (spanYofT11 25 17 8246 16493 9527 19038 (by decide +kernel)
  sweepPrefix11_25_17_16493))
    (span_join9 (testY11 25 17) 8247 8264 8265
    (span_checked9 (testY11 25 17) 8247 17 proof11_25item324)
    (spanYofT11 25 17 8264 16529 9509 19002 (by decide +kernel)
  sweepPrefix11_25_17_16529)))))
    (span_join9 (testY11 25 17) 8265 8328 8460
    (span_join9 (testY11 25 17) 8265 8286 8328
    (span_join9 (testY11 25 17) 8265 8276 8286
    (span_checked9 (testY11 25 17) 8265 11 proof11_25item325)
    (span_join9 (testY11 25 17) 8276 8277 8286
    (spanYofT11 25 17 8276 16553 9497 18978 (by decide +kernel)
  sweepPrefix11_25_17_16553)
    (span_checked9 (testY11 25 17) 8277 9 proof11_25item326)))
    (span_join9 (testY11 25 17) 8286 8316 8328
    (span_join9 (testY11 25 17) 8286 8287 8316
    (spanYofT11 25 17 8286 16573 9487 18959 (by decide +kernel)
  sweepPrefix11_25_17_16573)
    (span_checked9 (testY11 25 17) 8287 29 proof11_25item327))
    (span_join9 (testY11 25 17) 8316 8317 8328
    (spanYofT11 25 17 8316 16633 9458 18900 (by decide +kernel)
  sweepPrefix11_25_17_16633)
    (span_checked9 (testY11 25 17) 8317 11 proof11_25item328))))
    (span_join9 (testY11 25 17) 8328 8444 8460
    (span_join9 (testY11 25 17) 8328 8330 8444
    (span_join9 (testY11 25 17) 8328 8329 8330
    (spanYofT11 25 17 8328 16657 9446 18877 (by decide +kernel)
  sweepPrefix11_25_17_16657)
    (span_checked9 (testY11 25 17) 8329 1 proof11_25item329))
    (span_join9 (testY11 25 17) 8330 8331 8444
    (spanYofT11 25 17 8330 16661 9444 18873 (by decide +kernel)
  sweepPrefix11_25_17_16661)
    (span_checked9 (testY11 25 17) 8331 113 proof11_25item330)))
    (span_join9 (testY11 25 17) 8444 8450 8460
    (span_join9 (testY11 25 17) 8444 8445 8450
    (spanYofT11 25 17 8444 16889 9337 18659 (by decide +kernel)
  sweepPrefix11_25_17_16889)
    (span_checked9 (testY11 25 17) 8445 5 proof11_25item331))
    (span_join9 (testY11 25 17) 8450 8451 8460
    (spanYofT11 25 17 8450 16901 9332 18647 (by decide +kernel)
  sweepPrefix11_25_17_16901)
    (span_checked9 (testY11 25 17) 8451 9 proof11_25item332))))))
    (span_join9 (testY11 25 17) 8460 8526 8667
    (span_join9 (testY11 25 17) 8460 8511 8526
    (span_join9 (testY11 25 17) 8460 8469 8511
    (span_join9 (testY11 25 17) 8460 8461 8469
    (spanYofT11 25 17 8460 16921 9323 18629 (by decide +kernel)
  sweepPrefix11_25_17_16921)
    (span_join9 (testY11 25 17) 8461 8468 8469
    (span_checked9 (testY11 25 17) 8461 7 proof11_25item333)
    (spanYofT11 25 17 8468 16937 9315 18615 (by decide +kernel)
  sweepPrefix11_25_17_16937)))
    (span_join9 (testY11 25 17) 8469 8497 8511
    (span_join9 (testY11 25 17) 8469 8496 8497
    (span_checked9 (testY11 25 17) 8469 27 proof11_25item334)
    (spanYofT11 25 17 8496 16993 9290 18564 (by decide +kernel)
  sweepPrefix11_25_17_16993))
    (span_join9 (testY11 25 17) 8497 8510 8511
    (span_checked9 (testY11 25 17) 8497 13 proof11_25item335)
    (spanYofT11 25 17 8510 17021 9278 18539 (by decide +kernel)
  sweepPrefix11_25_17_17021))))
    (span_join9 (testY11 25 17) 8511 8516 8526
    (span_join9 (testY11 25 17) 8511 8514 8516
    (span_checked9 (testY11 25 17) 8511 3 proof11_25item336)
    (span_join9 (testY11 25 17) 8514 8515 8516
    (spanYofT11 25 17 8514 17029 9274 18532 (by decide +kernel)
  sweepPrefix11_25_17_17029)
    (span_checked9 (testY11 25 17) 8515 1 proof11_25item337)))
    (span_join9 (testY11 25 17) 8516 8520 8526
    (span_join9 (testY11 25 17) 8516 8517 8520
    (spanYofT11 25 17 8516 17033 9272 18529 (by decide +kernel)
  sweepPrefix11_25_17_17033)
    (span_checked9 (testY11 25 17) 8517 3 proof11_25item338))
    (span_join9 (testY11 25 17) 8520 8521 8526
    (spanYofT11 25 17 8520 17041 9269 18521 (by decide +kernel)
  sweepPrefix11_25_17_17041)
    (span_checked9 (testY11 25 17) 8521 5 proof11_25item339)))))
    (span_join9 (testY11 25 17) 8526 8605 8667
    (span_join9 (testY11 25 17) 8526 8539 8605
    (span_join9 (testY11 25 17) 8526 8527 8539
    (spanYofT11 25 17 8526 17053 9263 18511 (by decide +kernel)
  sweepPrefix11_25_17_17053)
    (span_join9 (testY11 25 17) 8527 8538 8539
    (span_checked9 (testY11 25 17) 8527 11 proof11_25item340)
    (spanYofT11 25 17 8538 17077 9253 18489 (by decide +kernel)
  sweepPrefix11_25_17_17077)))
    (span_join9 (testY11 25 17) 8539 8559 8605
    (span_join9 (testY11 25 17) 8539 8558 8559
    (span_checked9 (testY11 25 17) 8539 19 proof11_25item341)
    (spanYofT11 25 17 8558 17117 9235 18455 (by decide +kernel)
  sweepPrefix11_25_17_17117))
    (span_join9 (testY11 25 17) 8559 8604 8605
    (span_checked9 (testY11 25 17) 8559 45 proof11_25item342)
    (spanYofT11 25 17 8604 17209 9195 18375 (by decide +kernel)
  sweepPrefix11_25_17_17209))))
    (span_join9 (testY11 25 17) 8605 8647 8667
    (span_join9 (testY11 25 17) 8605 8629 8647
    (span_join9 (testY11 25 17) 8605 8628 8629
    (span_checked9 (testY11 25 17) 8605 23 proof11_25item343)
    (spanYofT11 25 17 8628 17257 9175 18334 (by decide +kernel)
  sweepPrefix11_25_17_17257))
    (span_join9 (testY11 25 17) 8629 8646 8647
    (span_checked9 (testY11 25 17) 8629 17 proof11_25item344)
    (spanYofT11 25 17 8646 17293 9160 18304 (by decide +kernel)
  sweepPrefix11_25_17_17293)))
    (span_join9 (testY11 25 17) 8647 8661 8667
    (span_join9 (testY11 25 17) 8647 8660 8661
    (span_checked9 (testY11 25 17) 8647 13 proof11_25item345)
    (spanYofT11 25 17 8660 17321 9148 18280 (by decide +kernel)
  sweepPrefix11_25_17_17321))
    (span_join9 (testY11 25 17) 8661 8666 8667
    (span_checked9 (testY11 25 17) 8661 5 proof11_25item346)
    (spanYofT11 25 17 8666 17333 9143 18270 (by decide +kernel)
  sweepPrefix11_25_17_17333)))))))))
    (span_join9 (testY11 25 17) 8667 9644 22951
    (span_join9 (testY11 25 17) 8667 9066 9644
    (span_join9 (testY11 25 17) 8667 8857 9066
    (span_join9 (testY11 25 17) 8667 8749 8857
    (span_join9 (testY11 25 17) 8667 8708 8749
    (span_join9 (testY11 25 17) 8667 8688 8708
    (span_join9 (testY11 25 17) 8667 8670 8688
    (span_checked9 (testY11 25 17) 8667 3 proof11_25item347)
    (span_join9 (testY11 25 17) 8670 8671 8688
    (spanYofT11 25 17 8670 17341 9140 18263 (by decide +kernel)
  sweepPrefix11_25_17_17341)
    (span_checked9 (testY11 25 17) 8671 17 proof11_25item348)))
    (span_join9 (testY11 25 17) 8688 8696 8708
    (span_join9 (testY11 25 17) 8688 8689 8696
    (spanYofT11 25 17 8688 17377 9125 18233 (by decide +kernel)
  sweepPrefix11_25_17_17377)
    (span_checked9 (testY11 25 17) 8689 7 proof11_25item349))
    (span_join9 (testY11 25 17) 8696 8697 8708
    (spanYofT11 25 17 8696 17393 9118 18221 (by decide +kernel)
  sweepPrefix11_25_17_17393)
    (span_checked9 (testY11 25 17) 8697 11 proof11_25item350))))
    (span_join9 (testY11 25 17) 8708 8725 8749
    (span_join9 (testY11 25 17) 8708 8709 8725
    (spanYofT11 25 17 8708 17417 9108 18201 (by decide +kernel)
  sweepPrefix11_25_17_17417)
    (span_join9 (testY11 25 17) 8709 8724 8725
    (span_checked9 (testY11 25 17) 8709 15 proof11_25item351)
    (spanYofT11 25 17 8724 17449 9095 18175 (by decide +kernel)
  sweepPrefix11_25_17_17449)))
    (span_join9 (testY11 25 17) 8725 8739 8749
    (span_join9 (testY11 25 17) 8725 8738 8739
    (span_checked9 (testY11 25 17) 8725 13 proof11_25item352)
    (spanYofT11 25 17 8738 17477 9084 18152 (by decide +kernel)
  sweepPrefix11_25_17_17477))
    (span_join9 (testY11 25 17) 8739 8748 8749
    (span_checked9 (testY11 25 17) 8739 9 proof11_25item353)
    (spanYofT11 25 17 8748 17497 9076 18135 (by decide +kernel)
  sweepPrefix11_25_17_17497)))))
    (span_join9 (testY11 25 17) 8749 8804 8857
    (span_join9 (testY11 25 17) 8749 8786 8804
    (span_join9 (testY11 25 17) 8749 8754 8786
    (span_checked9 (testY11 25 17) 8749 5 proof11_25item354)
    (span_join9 (testY11 25 17) 8754 8755 8786
    (spanYofT11 25 17 8754 17509 9071 18126 (by decide +kernel)
  sweepPrefix11_25_17_17509)
    (span_checked9 (testY11 25 17) 8755 31 proof11_25item355)))
    (span_join9 (testY11 25 17) 8786 8790 8804
    (span_join9 (testY11 25 17) 8786 8787 8790
    (spanYofT11 25 17 8786 17573 9045 18075 (by decide +kernel)
  sweepPrefix11_25_17_17573)
    (span_checked9 (testY11 25 17) 8787 3 proof11_25item356))
    (span_join9 (testY11 25 17) 8790 8791 8804
    (spanYofT11 25 17 8790 17581 9042 18068 (by decide +kernel)
  sweepPrefix11_25_17_17581)
    (span_checked9 (testY11 25 17) 8791 13 proof11_25item357))))
    (span_join9 (testY11 25 17) 8804 8829 8857
    (span_join9 (testY11 25 17) 8804 8805 8829
    (spanYofT11 25 17 8804 17609 9031 18046 (by decide +kernel)
  sweepPrefix11_25_17_17609)
    (span_join9 (testY11 25 17) 8805 8828 8829
    (span_checked9 (testY11 25 17) 8805 23 proof11_25item358)
    (spanYofT11 25 17 8828 17657 9012 18009 (by decide +kernel)
  sweepPrefix11_25_17_17657)))
    (span_join9 (testY11 25 17) 8829 8835 8857
    (span_join9 (testY11 25 17) 8829 8834 8835
    (span_checked9 (testY11 25 17) 8829 5 proof11_25item359)
    (spanYofT11 25 17 8834 17669 9007 18000 (by decide +kernel)
  sweepPrefix11_25_17_17669))
    (span_join9 (testY11 25 17) 8835 8856 8857
    (span_checked9 (testY11 25 17) 8835 21 proof11_25item360)
    (spanYofT11 25 17 8856 17713 8990 17965 (by decide +kernel)
  sweepPrefix11_25_17_17713))))))
    (span_join9 (testY11 25 17) 8857 8961 9066
    (span_join9 (testY11 25 17) 8857 8918 8961
    (span_join9 (testY11 25 17) 8857 8880 8918
    (span_join9 (testY11 25 17) 8857 8874 8880
    (span_checked9 (testY11 25 17) 8857 17 proof11_25item361)
    (span_join9 (testY11 25 17) 8874 8875 8880
    (spanYofT11 25 17 8874 17749 8976 17938 (by decide +kernel)
  sweepPrefix11_25_17_17749)
    (span_checked9 (testY11 25 17) 8875 5 proof11_25item362)))
    (span_join9 (testY11 25 17) 8880 8894 8918
    (span_join9 (testY11 25 17) 8880 8881 8894
    (spanYofT11 25 17 8880 17761 8972 17928 (by decide +kernel)
  sweepPrefix11_25_17_17761)
    (span_checked9 (testY11 25 17) 8881 13 proof11_25item363))
    (span_join9 (testY11 25 17) 8894 8895 8918
    (spanYofT11 25 17 8894 17789 8961 17907 (by decide +kernel)
  sweepPrefix11_25_17_17789)
    (span_checked9 (testY11 25 17) 8895 23 proof11_25item364))))
    (span_join9 (testY11 25 17) 8918 8941 8961
    (span_join9 (testY11 25 17) 8918 8919 8941
    (spanYofT11 25 17 8918 17837 8943 17870 (by decide +kernel)
  sweepPrefix11_25_17_17837)
    (span_join9 (testY11 25 17) 8919 8940 8941
    (span_checked9 (testY11 25 17) 8919 21 proof11_25item365)
    (spanYofT11 25 17 8940 17881 8941 17823 (by decide +kernel)
  sweepPrefix11_25_17_17881)))
    (span_join9 (testY11 25 17) 8941 8955 8961
    (span_join9 (testY11 25 17) 8941 8954 8955
    (span_checked9 (testY11 25 17) 8941 13 proof11_25item366)
    (spanYofT11 25 17 8954 17909 8955 17778 (by decide +kernel)
  (combineRun11 25 17 17909 8955 17778 44 (by decide)
   (combineRun11 25 17 17909 8955 8889 43 (by decide)
   proof11_25item367
   proof11_25item368)
   proof11_25item369)))
    (span_join9 (testY11 25 17) 8955 8960 8961
    (span_checked9 (testY11 25 17) 8955 5 proof11_25item370)
    (spanYofT11 25 17 8960 17921 8961 17758 (by decide +kernel)
  sweepPrefix11_25_17_17921)))))
    (span_join9 (testY11 25 17) 8961 9024 9066
    (span_join9 (testY11 25 17) 8961 9006 9024
    (span_join9 (testY11 25 17) 8961 8988 9006
    (span_checked9 (testY11 25 17) 8961 27 proof11_25item371)
    (span_join9 (testY11 25 17) 8988 8989 9006
    (spanYofT11 25 17 8988 17977 8989 17668 (by decide +kernel)
  sweepPrefix11_25_17_17977)
    (span_checked9 (testY11 25 17) 8989 17 proof11_25item372)))
    (span_join9 (testY11 25 17) 9006 9020 9024
    (span_join9 (testY11 25 17) 9006 9007 9020
    (spanYofT11 25 17 9006 18013 9007 17611 (by decide +kernel)
  sweepPrefix11_25_17_18013)
    (span_checked9 (testY11 25 17) 9007 13 proof11_25item373))
    (span_join9 (testY11 25 17) 9020 9021 9024
    (spanYofT11 25 17 9020 18041 9021 17566 (by decide +kernel)
  sweepPrefix11_25_17_18041)
    (span_checked9 (testY11 25 17) 9021 3 proof11_25item374))))
    (span_join9 (testY11 25 17) 9024 9044 9066
    (span_join9 (testY11 25 17) 9024 9038 9044
    (span_join9 (testY11 25 17) 9024 9025 9038
    (spanYofT11 25 17 9024 18049 9025 17554 (by decide +kernel)
  sweepPrefix11_25_17_18049)
    (span_checked9 (testY11 25 17) 9025 13 proof11_25item375))
    (span_join9 (testY11 25 17) 9038 9039 9044
    (spanYofT11 25 17 9038 18077 9039 17509 (by decide +kernel)
  sweepPrefix11_25_17_18077)
    (span_checked9 (testY11 25 17) 9039 5 proof11_25item376)))
    (span_join9 (testY11 25 17) 9044 9048 9066
    (span_join9 (testY11 25 17) 9044 9045 9048
    (spanYofT11 25 17 9044 18089 9045 17490 (by decide +kernel)
  sweepPrefix11_25_17_18089)
    (span_checked9 (testY11 25 17) 9045 3 proof11_25item377))
    (span_join9 (testY11 25 17) 9048 9049 9066
    (spanYofT11 25 17 9048 18097 9049 17478 (by decide +kernel)
  (combineRun11 25 17 18097 9049 17478 44 (by decide)
   (combineRun11 25 17 18097 9049 8739 43 (by decide)
   proof11_25item378
   proof11_25item379)
   proof11_25item380))
    (span_checked9 (testY11 25 17) 9049 17 proof11_25item381)))))))
    (span_join9 (testY11 25 17) 9066 9231 9644
    (span_join9 (testY11 25 17) 9066 9150 9231
    (span_join9 (testY11 25 17) 9066 9117 9150
    (span_join9 (testY11 25 17) 9066 9109 9117
    (span_join9 (testY11 25 17) 9066 9067 9109
    (spanYofT11 25 17 9066 18133 9067 17421 (by decide +kernel)
  sweepPrefix11_25_17_18133)
    (span_join9 (testY11 25 17) 9067 9108 9109
    (span_checked9 (testY11 25 17) 9067 41 proof11_25item382)
    (spanYofT11 25 17 9108 18217 9109 17290 (by decide +kernel)
  (combineRun11 25 17 18217 9109 17290 44 (by decide)
   (combineRun11 25 17 18217 9109 8645 43 (by decide)
   proof11_25item383
   proof11_25item384)
   proof11_25item385))))
    (span_join9 (testY11 25 17) 9109 9115 9117
    (span_join9 (testY11 25 17) 9109 9114 9115
    (span_checked9 (testY11 25 17) 9109 5 proof11_25item386)
    (spanYofT11 25 17 9114 18229 9115 17272 (by decide +kernel)
  (combineRun11 25 17 18229 9115 17272 44 (by decide)
   (combineRun11 25 17 18229 9115 8636 43 (by decide)
   proof11_25item387
   proof11_25item388)
   proof11_25item389)))
    (span_join9 (testY11 25 17) 9115 9116 9117
    (span_checked9 (testY11 25 17) 9115 1 proof11_25item390)
    (spanYofT11 25 17 9116 18233 9117 17265 (by decide +kernel)
  (combineRun11 25 17 18233 9117 17265 44 (by decide)
   (combineRun11 25 17 18233 9117 8632 43 (by decide)
   proof11_25item391
   proof11_25item392)
   proof11_25item393)))))
    (span_join9 (testY11 25 17) 9117 9128 9150
    (span_join9 (testY11 25 17) 9117 9126 9128
    (span_checked9 (testY11 25 17) 9117 9 proof11_25item394)
    (span_join9 (testY11 25 17) 9126 9127 9128
    (spanYofT11 25 17 9126 18253 9127 17234 (by decide +kernel)
  (combineRun11 25 17 18253 9127 17234 44 (by decide)
   (combineRun11 25 17 18253 9127 8617 43 (by decide)
   proof11_25item395
   proof11_25item396)
   proof11_25item397))
    (span_checked9 (testY11 25 17) 9127 1 proof11_25item398)))
    (span_join9 (testY11 25 17) 9128 9144 9150
    (span_join9 (testY11 25 17) 9128 9129 9144
    (spanYofT11 25 17 9128 18257 9129 17228 (by decide +kernel)
  (combineRun11 25 17 18257 9129 17228 44 (by decide)
   (combineRun11 25 17 18257 9129 8614 43 (by decide)
   proof11_25item399
   proof11_25item400)
   proof11_25item401))
    (span_checked9 (testY11 25 17) 9129 15 proof11_25item402))
    (span_join9 (testY11 25 17) 9144 9145 9150
    (spanYofT11 25 17 9144 18289 9145 17179 (by decide +kernel)
  (combineRun11 25 17 18289 9145 17179 44 (by decide)
   (combineRun11 25 17 18289 9145 8589 43 (by decide)
   proof11_25item403
   proof11_25item404)
   proof11_25item405))
    (span_checked9 (testY11 25 17) 9145 5 proof11_25item406)))))
    (span_join9 (testY11 25 17) 9150 9171 9231
    (span_join9 (testY11 25 17) 9150 9157 9171
    (span_join9 (testY11 25 17) 9150 9151 9157
    (spanYofT11 25 17 9150 18301 9151 17161 (by decide +kernel)
  (combineRun11 25 17 18301 9151 17161 44 (by decide)
   (combineRun11 25 17 18301 9151 8580 43 (by decide)
   proof11_25item407
   proof11_25item408)
   proof11_25item409))
    (span_join9 (testY11 25 17) 9151 9156 9157
    (span_checked9 (testY11 25 17) 9151 5 proof11_25item410)
    (spanYofT11 25 17 9156 18313 9157 17142 (by decide +kernel)
  (combineRun11 25 17 18313 9157 17142 44 (by decide)
   (combineRun11 25 17 18313 9157 8571 43 (by decide)
   proof11_25item411
   proof11_25item412)
   proof11_25item413))))
    (span_join9 (testY11 25 17) 9157 9165 9171
    (span_join9 (testY11 25 17) 9157 9164 9165
    (span_checked9 (testY11 25 17) 9157 7 proof11_25item414)
    (spanYofT11 25 17 9164 18329 9165 17118 (by decide +kernel)
  (combineRun11 25 17 18329 9165 17118 44 (by decide)
   (combineRun11 25 17 18329 9165 8559 43 (by decide)
   proof11_25item415
   proof11_25item416)
   proof11_25item417)))
    (span_join9 (testY11 25 17) 9165 9170 9171
    (span_checked9 (testY11 25 17) 9165 5 proof11_25item418)
    (spanYofT11 25 17 9170 18341 9171 17099 (by decide +kernel)
  (combineRun11 25 17 18341 9171 17099 44 (by decide)
   (combineRun11 25 17 18341 9171 8549 43 (by decide)
   proof11_25item419
   proof11_25item420)
   proof11_25item421)))))
    (span_join9 (testY11 25 17) 9171 9201 9231
    (span_join9 (testY11 25 17) 9171 9199 9201
    (span_join9 (testY11 25 17) 9171 9198 9199
    (span_checked9 (testY11 25 17) 9171 27 proof11_25item422)
    (spanYofT11 25 17 9198 18397 9199 17014 (by decide +kernel)
  (combineRun11 25 17 18397 9199 17014 44 (by decide)
   (combineRun11 25 17 18397 9199 8507 43 (by decide)
   proof11_25item423
   proof11_25item424)
   proof11_25item425)))
    (span_join9 (testY11 25 17) 9199 9200 9201
    (span_checked9 (testY11 25 17) 9199 1 proof11_25item426)
    (spanYofT11 25 17 9200 18401 9201 17008 (by decide +kernel)
  (combineRun11 25 17 18401 9201 17008 44 (by decide)
   (combineRun11 25 17 18401 9201 8504 43 (by decide)
   proof11_25item427
   proof11_25item428)
   proof11_25item429))))
    (span_join9 (testY11 25 17) 9201 9217 9231
    (span_join9 (testY11 25 17) 9201 9216 9217
    (span_checked9 (testY11 25 17) 9201 15 proof11_25item430)
    (spanYofT11 25 17 9216 18433 9217 16960 (by decide +kernel)
  (combineRun11 25 17 18433 9217 16960 44 (by decide)
   (combineRun11 25 17 18433 9217 8480 43 (by decide)
   proof11_25item431
   proof11_25item432)
   proof11_25item433)))
    (span_join9 (testY11 25 17) 9217 9230 9231
    (span_checked9 (testY11 25 17) 9217 13 proof11_25item434)
    (spanYofT11 25 17 9230 18461 9231 16917 (by decide +kernel)
  (combineRun11 25 17 18461 9231 16917 44 (by decide)
   (combineRun11 25 17 18461 9231 8458 43 (by decide)
   proof11_25item435
   proof11_25item436)
   proof11_25item437)))))))
    (span_join9 (testY11 25 17) 9231 9396 9644
    (span_join9 (testY11 25 17) 9231 9296 9396
    (span_join9 (testY11 25 17) 9231 9258 9296
    (span_join9 (testY11 25 17) 9231 9240 9258
    (span_checked9 (testY11 25 17) 9231 9 proof11_25item438)
    (span_join9 (testY11 25 17) 9240 9241 9258
    (spanYofT11 25 17 9240 18481 9241 16887 (by decide +kernel)
  (combineRun11 25 17 18481 9241 16887 44 (by decide)
   (combineRun11 25 17 18481 9241 8443 43 (by decide)
   proof11_25item439
   proof11_25item440)
   proof11_25item441))
    (span_checked9 (testY11 25 17) 9241 17 proof11_25item442)))
    (span_join9 (testY11 25 17) 9258 9270 9296
    (span_join9 (testY11 25 17) 9258 9259 9270
    (spanYofT11 25 17 9258 18517 9259 16833 (by decide +kernel)
  (combineRun11 25 17 18517 9259 16833 44 (by decide)
   (combineRun11 25 17 18517 9259 8416 43 (by decide)
   proof11_25item443
   proof11_25item444)
   proof11_25item445))
    (span_checked9 (testY11 25 17) 9259 11 proof11_25item446))
    (span_join9 (testY11 25 17) 9270 9271 9296
    (spanYofT11 25 17 9270 18541 9271 16798 (by decide +kernel)
  (combineRun11 25 17 18541 9271 16798 44 (by decide)
   (combineRun11 25 17 18541 9271 8399 43 (by decide)
   proof11_25item447
   proof11_25item448)
   proof11_25item449))
    (span_checked9 (testY11 25 17) 9271 25 proof11_25item450))))
    (span_join9 (testY11 25 17) 9296 9350 9396
    (span_join9 (testY11 25 17) 9296 9297 9350
    (spanYofT11 25 17 9296 18593 9297 16720 (by decide +kernel)
  proof11_25item451)
    (span_join9 (testY11 25 17) 9297 9318 9350
    (span_checked9 (testY11 25 17) 9297 21 proof11_25item452)
    (span_checked9 (testY11 25 17) 9318 32 proof11_25item453)))
    (span_join9 (testY11 25 17) 9350 9374 9396
    (span_join9 (testY11 25 17) 9350 9356 9374
    (span_checked9 (testY11 25 17) 9350 6 proof11_25item454)
    (span_checked9 (testY11 25 17) 9356 18 proof11_25item455))
    (span_join9 (testY11 25 17) 9374 9378 9396
    (span_checked9 (testY11 25 17) 9374 4 proof11_25item456)
    (span_checked9 (testY11 25 17) 9378 18 proof11_25item457)))))
    (span_join9 (testY11 25 17) 9396 9518 9644
    (span_join9 (testY11 25 17) 9396 9486 9518
    (span_join9 (testY11 25 17) 9396 9398 9486
    (span_checked9 (testY11 25 17) 9396 2 proof11_25item458)
    (span_join9 (testY11 25 17) 9398 9458 9486
    (span_checked9 (testY11 25 17) 9398 60 proof11_25item459)
    (span_checked9 (testY11 25 17) 9458 28 proof11_25item460)))
    (span_join9 (testY11 25 17) 9486 9504 9518
    (span_join9 (testY11 25 17) 9486 9500 9504
    (span_checked9 (testY11 25 17) 9486 14 proof11_25item461)
    (span_checked9 (testY11 25 17) 9500 4 proof11_25item462))
    (span_join9 (testY11 25 17) 9504 9506 9518
    (span_checked9 (testY11 25 17) 9504 2 proof11_25item463)
    (span_checked9 (testY11 25 17) 9506 12 proof11_25item464))))
    (span_join9 (testY11 25 17) 9518 9578 9644
    (span_join9 (testY11 25 17) 9518 9560 9578
    (span_join9 (testY11 25 17) 9518 9534 9560
    (span_checked9 (testY11 25 17) 9518 16 proof11_25item465)
    (span_checked9 (testY11 25 17) 9534 26 proof11_25item466))
    (span_join9 (testY11 25 17) 9560 9570 9578
    (span_checked9 (testY11 25 17) 9560 10 proof11_25item467)
    (span_checked9 (testY11 25 17) 9570 8 proof11_25item468)))
    (span_join9 (testY11 25 17) 9578 9618 9644
    (span_join9 (testY11 25 17) 9578 9606 9618
    (span_checked9 (testY11 25 17) 9578 28 proof11_25item469)
    (span_checked9 (testY11 25 17) 9606 12 proof11_25item470))
    (span_join9 (testY11 25 17) 9618 9636 9644
    (span_checked9 (testY11 25 17) 9618 18 proof11_25item471)
    (span_checked9 (testY11 25 17) 9636 8 proof11_25item472))))))))
    (span_join9 (testY11 25 17) 9644 10508 22951
    (span_join9 (testY11 25 17) 9644 10056 10508
    (span_join9 (testY11 25 17) 9644 9854 10056
    (span_join9 (testY11 25 17) 9644 9738 9854
    (span_join9 (testY11 25 17) 9644 9686 9738
    (span_join9 (testY11 25 17) 9644 9650 9686
    (span_checked9 (testY11 25 17) 9644 6 proof11_25item473)
    (span_join9 (testY11 25 17) 9650 9654 9686
    (span_checked9 (testY11 25 17) 9650 4 proof11_25item474)
    (span_checked9 (testY11 25 17) 9654 32 proof11_25item475)))
    (span_join9 (testY11 25 17) 9686 9720 9738
    (span_join9 (testY11 25 17) 9686 9714 9720
    (span_checked9 (testY11 25 17) 9686 28 proof11_25item476)
    (span_checked9 (testY11 25 17) 9714 6 proof11_25item477))
    (span_join9 (testY11 25 17) 9720 9728 9738
    (span_checked9 (testY11 25 17) 9720 8 proof11_25item478)
    (span_checked9 (testY11 25 17) 9728 10 proof11_25item479))))
    (span_join9 (testY11 25 17) 9738 9776 9854
    (span_join9 (testY11 25 17) 9738 9744 9776
    (span_checked9 (testY11 25 17) 9738 6 proof11_25item480)
    (span_join9 (testY11 25 17) 9744 9770 9776
    (span_checked9 (testY11 25 17) 9744 26 proof11_25item481)
    (span_checked9 (testY11 25 17) 9770 6 proof11_25item482)))
    (span_join9 (testY11 25 17) 9776 9830 9854
    (span_join9 (testY11 25 17) 9776 9788 9830
    (span_checked9 (testY11 25 17) 9776 12 proof11_25item483)
    (span_checked9 (testY11 25 17) 9788 42 proof11_25item484))
    (span_join9 (testY11 25 17) 9830 9840 9854
    (span_checked9 (testY11 25 17) 9830 10 proof11_25item485)
    (span_checked9 (testY11 25 17) 9840 14 proof11_25item486)))))
    (span_join9 (testY11 25 17) 9854 9956 10056
    (span_join9 (testY11 25 17) 9854 9920 9956
    (span_join9 (testY11 25 17) 9854 9858 9920
    (span_checked9 (testY11 25 17) 9854 4 proof11_25item487)
    (span_join9 (testY11 25 17) 9858 9906 9920
    (span_checked9 (testY11 25 17) 9858 48 proof11_25item488)
    (span_checked9 (testY11 25 17) 9906 14 proof11_25item489)))
    (span_join9 (testY11 25 17) 9920 9930 9956
    (span_join9 (testY11 25 17) 9920 9926 9930
    (span_checked9 (testY11 25 17) 9920 6 proof11_25item490)
    (span_checked9 (testY11 25 17) 9926 4 proof11_25item491))
    (span_join9 (testY11 25 17) 9930 9944 9956
    (span_checked9 (testY11 25 17) 9930 14 proof11_25item492)
    (span_checked9 (testY11 25 17) 9944 12 proof11_25item493))))
    (span_join9 (testY11 25 17) 9956 9996 10056
    (span_join9 (testY11 25 17) 9956 9980 9996
    (span_join9 (testY11 25 17) 9956 9968 9980
    (span_checked9 (testY11 25 17) 9956 12 proof11_25item494)
    (span_checked9 (testY11 25 17) 9968 12 proof11_25item495))
    (span_join9 (testY11 25 17) 9980 9986 9996
    (span_checked9 (testY11 25 17) 9980 6 proof11_25item496)
    (span_checked9 (testY11 25 17) 9986 10 proof11_25item497)))
    (span_join9 (testY11 25 17) 9996 10014 10056
    (span_join9 (testY11 25 17) 9996 10010 10014
    (span_checked9 (testY11 25 17) 9996 14 proof11_25item498)
    (span_checked9 (testY11 25 17) 10010 4 proof11_25item499))
    (span_join9 (testY11 25 17) 10014 10050 10056
    (span_checked9 (testY11 25 17) 10014 36 proof11_25item500)
    (span_checked9 (testY11 25 17) 10050 6 proof11_25item501))))))
    (span_join9 (testY11 25 17) 10056 10260 10508
    (span_join9 (testY11 25 17) 10056 10148 10260
    (span_join9 (testY11 25 17) 10056 10088 10148
    (span_join9 (testY11 25 17) 10056 10074 10088
    (span_checked9 (testY11 25 17) 10056 18 proof11_25item502)
    (span_join9 (testY11 25 17) 10074 10080 10088
    (span_checked9 (testY11 25 17) 10074 6 proof11_25item503)
    (span_checked9 (testY11 25 17) 10080 8 proof11_25item504)))
    (span_join9 (testY11 25 17) 10088 10124 10148
    (span_join9 (testY11 25 17) 10088 10116 10124
    (span_checked9 (testY11 25 17) 10088 28 proof11_25item505)
    (span_checked9 (testY11 25 17) 10116 8 proof11_25item506))
    (span_join9 (testY11 25 17) 10124 10134 10148
    (span_checked9 (testY11 25 17) 10124 10 proof11_25item507)
    (span_checked9 (testY11 25 17) 10134 14 proof11_25item508))))
    (span_join9 (testY11 25 17) 10148 10178 10260
    (span_join9 (testY11 25 17) 10148 10166 10178
    (span_checked9 (testY11 25 17) 10148 18 proof11_25item509)
    (span_join9 (testY11 25 17) 10166 10176 10178
    (span_checked9 (testY11 25 17) 10166 10 proof11_25item510)
    (span_checked9 (testY11 25 17) 10176 2 proof11_25item511)))
    (span_join9 (testY11 25 17) 10178 10220 10260
    (span_join9 (testY11 25 17) 10178 10194 10220
    (span_checked9 (testY11 25 17) 10178 16 proof11_25item512)
    (span_checked9 (testY11 25 17) 10194 26 proof11_25item513))
    (span_join9 (testY11 25 17) 10220 10238 10260
    (span_checked9 (testY11 25 17) 10220 18 proof11_25item514)
    (span_checked9 (testY11 25 17) 10238 22 proof11_25item515)))))
    (span_join9 (testY11 25 17) 10260 10374 10508
    (span_join9 (testY11 25 17) 10260 10320 10374
    (span_join9 (testY11 25 17) 10260 10266 10320
    (span_checked9 (testY11 25 17) 10260 6 proof11_25item516)
    (span_join9 (testY11 25 17) 10266 10274 10320
    (span_checked9 (testY11 25 17) 10266 8 proof11_25item517)
    (span_checked9 (testY11 25 17) 10274 46 proof11_25item518)))
    (span_join9 (testY11 25 17) 10320 10346 10374
    (span_join9 (testY11 25 17) 10320 10340 10346
    (span_checked9 (testY11 25 17) 10320 20 proof11_25item519)
    (span_checked9 (testY11 25 17) 10340 6 proof11_25item520))
    (span_join9 (testY11 25 17) 10346 10358 10374
    (span_checked9 (testY11 25 17) 10346 12 proof11_25item521)
    (span_checked9 (testY11 25 17) 10358 16 proof11_25item522))))
    (span_join9 (testY11 25 17) 10374 10428 10508
    (span_join9 (testY11 25 17) 10374 10386 10428
    (span_join9 (testY11 25 17) 10374 10376 10386
    (span_checked9 (testY11 25 17) 10374 2 proof11_25item523)
    (span_checked9 (testY11 25 17) 10376 10 proof11_25item524))
    (span_join9 (testY11 25 17) 10386 10404 10428
    (span_checked9 (testY11 25 17) 10386 18 proof11_25item525)
    (span_checked9 (testY11 25 17) 10404 24 proof11_25item526)))
    (span_join9 (testY11 25 17) 10428 10490 10508
    (span_join9 (testY11 25 17) 10428 10448 10490
    (span_checked9 (testY11 25 17) 10428 20 proof11_25item527)
    (span_checked9 (testY11 25 17) 10448 42 proof11_25item528))
    (span_join9 (testY11 25 17) 10490 10500 10508
    (span_checked9 (testY11 25 17) 10490 10 proof11_25item529)
    (span_checked9 (testY11 25 17) 10500 8 proof11_25item530)))))))
    (span_join9 (testY11 25 17) 10508 11204 22951
    (span_join9 (testY11 25 17) 10508 10760 11204
    (span_join9 (testY11 25 17) 10508 10610 10760
    (span_join9 (testY11 25 17) 10508 10560 10610
    (span_join9 (testY11 25 17) 10508 10530 10560
    (span_checked9 (testY11 25 17) 10508 22 proof11_25item531)
    (span_join9 (testY11 25 17) 10530 10550 10560
    (span_checked9 (testY11 25 17) 10530 20 proof11_25item532)
    (span_checked9 (testY11 25 17) 10550 10 proof11_25item533)))
    (span_join9 (testY11 25 17) 10560 10584 10610
    (span_join9 (testY11 25 17) 10560 10574 10584
    (span_checked9 (testY11 25 17) 10560 14 proof11_25item534)
    (span_checked9 (testY11 25 17) 10574 10 proof11_25item535))
    (span_join9 (testY11 25 17) 10584 10596 10610
    (span_checked9 (testY11 25 17) 10584 12 proof11_25item536)
    (span_checked9 (testY11 25 17) 10596 14 proof11_25item537))))
    (span_join9 (testY11 25 17) 10610 10656 10760
    (span_join9 (testY11 25 17) 10610 10634 10656
    (span_checked9 (testY11 25 17) 10610 24 proof11_25item538)
    (span_join9 (testY11 25 17) 10634 10638 10656
    (span_checked9 (testY11 25 17) 10634 4 proof11_25item539)
    (span_checked9 (testY11 25 17) 10638 18 proof11_25item540)))
    (span_join9 (testY11 25 17) 10656 10698 10760
    (span_join9 (testY11 25 17) 10656 10670 10698
    (span_checked9 (testY11 25 17) 10656 14 proof11_25item541)
    (span_checked9 (testY11 25 17) 10670 28 proof11_25item542))
    (span_join9 (testY11 25 17) 10698 10740 10760
    (span_checked9 (testY11 25 17) 10698 42 proof11_25item543)
    (span_checked9 (testY11 25 17) 10740 20 proof11_25item544)))))
    (span_join9 (testY11 25 17) 10760 10910 11204
    (span_join9 (testY11 25 17) 10760 10808 10910
    (span_join9 (testY11 25 17) 10760 10784 10808
    (span_checked9 (testY11 25 17) 10760 24 proof11_25item545)
    (span_join9 (testY11 25 17) 10784 10794 10808
    (span_checked9 (testY11 25 17) 10784 10 proof11_25item546)
    (span_checked9 (testY11 25 17) 10794 14 proof11_25item547)))
    (span_join9 (testY11 25 17) 10808 10850 10910
    (span_join9 (testY11 25 17) 10808 10830 10850
    (span_checked9 (testY11 25 17) 10808 22 proof11_25item548)
    (span_checked9 (testY11 25 17) 10830 20 proof11_25item549))
    (span_join9 (testY11 25 17) 10850 10886 10910
    (span_checked9 (testY11 25 17) 10850 36 proof11_25item550)
    (span_checked9 (testY11 25 17) 10886 24 proof11_25item551))))
    (span_join9 (testY11 25 17) 10910 11064 11204
    (span_join9 (testY11 25 17) 10910 11006 11064
    (span_join9 (testY11 25 17) 10910 10964 11006
    (span_checked9 (testY11 25 17) 10910 54 proof11_25item552)
    (span_checked9 (testY11 25 17) 10964 42 proof11_25item553))
    (span_join9 (testY11 25 17) 11006 11036 11064
    (span_checked9 (testY11 25 17) 11006 30 proof11_25item554)
    (span_checked9 (testY11 25 17) 11036 28 proof11_25item555)))
    (span_join9 (testY11 25 17) 11064 11138 11204
    (span_join9 (testY11 25 17) 11064 11096 11138
    (span_checked9 (testY11 25 17) 11064 32 proof11_25item556)
    (span_checked9 (testY11 25 17) 11096 42 proof11_25item557))
    (span_join9 (testY11 25 17) 11138 11184 11204
    (span_checked9 (testY11 25 17) 11138 46 proof11_25item558)
    (span_checked9 (testY11 25 17) 11184 20 proof11_25item559))))))
    (span_join9 (testY11 25 17) 11204 11768 22951
    (span_join9 (testY11 25 17) 11204 11426 11768
    (span_join9 (testY11 25 17) 11204 11286 11426
    (span_join9 (testY11 25 17) 11204 11226 11286
    (span_checked9 (testY11 25 17) 11204 22 proof11_25item560)
    (span_join9 (testY11 25 17) 11226 11250 11286
    (span_checked9 (testY11 25 17) 11226 24 proof11_25item561)
    (span_checked9 (testY11 25 17) 11250 36 proof11_25item562)))
    (span_join9 (testY11 25 17) 11286 11348 11426
    (span_join9 (testY11 25 17) 11286 11310 11348
    (span_checked9 (testY11 25 17) 11286 24 proof11_25item563)
    (span_checked9 (testY11 25 17) 11310 38 proof11_25item564))
    (span_join9 (testY11 25 17) 11348 11370 11426
    (span_checked9 (testY11 25 17) 11348 22 proof11_25item565)
    (span_checked9 (testY11 25 17) 11370 56 proof11_25item566))))
    (span_join9 (testY11 25 17) 11426 11558 11768
    (span_join9 (testY11 25 17) 11426 11468 11558
    (span_checked9 (testY11 25 17) 11426 42 proof11_25item567)
    (span_join9 (testY11 25 17) 11468 11510 11558
    (span_checked9 (testY11 25 17) 11468 42 proof11_25item568)
    (span_checked9 (testY11 25 17) 11510 48 proof11_25item569)))
    (span_join9 (testY11 25 17) 11558 11660 11768
    (span_join9 (testY11 25 17) 11558 11600 11660
    (span_checked9 (testY11 25 17) 11558 42 proof11_25item570)
    (span_checked9 (testY11 25 17) 11600 60 proof11_25item571))
    (span_join9 (testY11 25 17) 11660 11708 11768
    (span_checked9 (testY11 25 17) 11660 48 proof11_25item572)
    (span_checked9 (testY11 25 17) 11708 60 proof11_25item573)))))
    (span_join9 (testY11 25 17) 11768 12048 22951
    (span_join9 (testY11 25 17) 11768 11844 12048
    (span_join9 (testY11 25 17) 11768 11790 11844
    (span_checked9 (testY11 25 17) 11768 22 proof11_25item574)
    (span_join9 (testY11 25 17) 11790 11816 11844
    (span_checked9 (testY11 25 17) 11790 26 proof11_25item575)
    (span_checked9 (testY11 25 17) 11816 28 proof11_25item576)))
    (span_join9 (testY11 25 17) 11844 11946 12048
    (span_join9 (testY11 25 17) 11844 11900 11946
    (span_checked9 (testY11 25 17) 11844 56 proof11_25item577)
    (span_checked9 (testY11 25 17) 11900 46 proof11_25item578))
    (span_join9 (testY11 25 17) 11946 11988 12048
    (span_checked9 (testY11 25 17) 11946 42 proof11_25item579)
    (span_checked9 (testY11 25 17) 11988 60 proof11_25item580))))
    (span_join9 (testY11 25 17) 12048 12458 22951
    (span_join9 (testY11 25 17) 12048 12210 12458
    (span_join9 (testY11 25 17) 12048 12090 12210
    (span_checked9 (testY11 25 17) 12048 42 proof11_25item581)
    (span_checked9 (testY11 25 17) 12090 120 proof11_25item582))
    (span_join9 (testY11 25 17) 12210 12296 12458
    (span_checked9 (testY11 25 17) 12210 86 proof11_25item583)
    (span_checked9 (testY11 25 17) 12296 162 proof11_25item584)))
    (span_join9 (testY11 25 17) 12458 15476 22951
    (span_join9 (testY11 25 17) 12458 12626 15476
    (span_checked9 (testY11 25 17) 12458 168 proof11_25item585)
    (span_checked9 (testY11 25 17) 12626 2850 proof11_25item586))
    (span_join9 (testY11 25 17) 15476 20276 22951
    (span_checked9 (testY11 25 17) 15476 4800 proof11_25item587)
    (span_checked9 (testY11 25 17) 20276 2675 proof11_25item588))))))))))))
    (span_checked9 (testX11 25) 8 43 proof11_25item589)))

theorem low11Level26 : Span9 layer11 26 27 :=
  spanLayer11 26 53 (by decide +kernel)
  (span_join9 (testX11 26) 0 8 53
    (span_checked9 (testX11 26) 0 8 proof11_26item0)
    (span_join9 (testX11 26) 8 9 53
    (spanXofY11 26 8 19 92 462 (by decide +kernel)
  (span_join9 (testY11 26 19) 92 186 554
    (span_checked9 (testY11 26 19) 92 94 proof11_26item1)
    (span_checked9 (testY11 26 19) 186 368 proof11_26item2)))
    (span_checked9 (testX11 26) 9 44 proof11_26item3)))

theorem low11Level27 : Span9 layer11 27 28 :=
  spanLayer11 27 55 (by decide +kernel)
  (span_join9 (testX11 27) 0 9 55
    (span_join9 (testX11 27) 0 8 9
    (span_checked9 (testX11 27) 0 8 proof11_26item4)
    (spanXofY11 27 8 19 196 982 (by decide +kernel)
  (span_join9 (testY11 27 19) 196 201 1178
    (span_join9 (testY11 27 19) 196 199 201
    (span_join9 (testY11 27 19) 196 198 199
    (span_checked9 (testY11 27 19) 196 2 proof11_26item5)
    (spanYofT11 27 19 198 397 22708 45380 (by decide +kernel)
  sweepPrefix11_27_19_397))
    (span_join9 (testY11 27 19) 199 200 201
    (span_checked9 (testY11 27 19) 199 1 proof11_26item6)
    (spanYofT11 27 19 200 401 12240 24461 (by decide +kernel)
  sweepPrefix11_27_19_401)))
    (span_join9 (testY11 27 19) 201 300 1178
    (span_join9 (testY11 27 19) 201 224 300
    (span_checked9 (testY11 27 19) 201 23 proof11_26item7)
    (span_checked9 (testY11 27 19) 224 76 proof11_26item8))
    (span_join9 (testY11 27 19) 300 404 1178
    (span_checked9 (testY11 27 19) 300 104 proof11_26item9)
    (span_checked9 (testY11 27 19) 404 774 proof11_26item10))))))
    (span_join9 (testX11 27) 9 22 55
    (span_checked9 (testX11 27) 9 13 proof11_26item11)
    (span_checked9 (testX11 27) 22 33 proof11_26item12)))

theorem low11Level28 : Span9 layer11 28 29 :=
  spanLayer11 28 57 (by decide +kernel)
  (span_join9 (testX11 28) 0 14 57
    (span_checked9 (testX11 28) 0 14 proof11_26item13)
    (span_checked9 (testX11 28) 14 43 proof11_26item14))

theorem low11Level29 : Span9 layer11 29 30 :=
  spanLayer11 29 59 (by decide +kernel)
  (span_join9 (testX11 29) 0 34 59
    (span_checked9 (testX11 29) 0 34 proof11_26item15)
    (span_checked9 (testX11 29) 34 25 proof11_26item16))

theorem low11Level30 : Span9 layer11 30 31 :=
  spanLayer11 30 61 (by decide +kernel)
  (span_join9 (testX11 30) 0 17 61
    (span_checked9 (testX11 30) 0 17 proof11_26item17)
    (span_checked9 (testX11 30) 17 44 proof11_26item18))

theorem low11Level31 : Span9 layer11 31 32 :=
  spanLayer11 31 63 (by decide +kernel)
  (span_join9 (testX11 31) 0 10 63
    (span_checked9 (testX11 31) 0 10 proof11_26item19)
    (span_join9 (testX11 31) 10 11 63
    (spanXofY11 31 10 23 94 470 (by decide +kernel)
  (span_join9 (testY11 31 23) 94 210 564
    (span_checked9 (testY11 31 23) 94 116 proof11_26item20)
    (span_checked9 (testY11 31 23) 210 354 proof11_26item21)))
    (span_checked9 (testX11 31) 11 52 proof11_26item22)))

theorem low11Level32 : Span9 layer11 32 33 :=
  spanLayer11 32 65 (by decide +kernel)
  (span_join9 (testX11 32) 0 10 65
    (span_checked9 (testX11 32) 0 10 proof11_26item23)
    (span_join9 (testX11 32) 10 11 65
    (spanXofY11 32 10 23 151 757 (by decide +kernel)
  (span_join9 (testY11 32 23) 151 204 908
    (span_checked9 (testY11 32 23) 151 53 proof11_26item24)
    (span_checked9 (testY11 32 23) 204 704 proof11_26item25)))
    (span_checked9 (testX11 32) 11 54 proof11_26item26)))

theorem low11Level33 : Span9 layer11 33 34 :=
  spanLayer11 33 67 (by decide +kernel)
  (span_join9 (testX11 33) 0 11 67
    (span_join9 (testX11 33) 0 10 11
    (span_checked9 (testX11 33) 0 10 proof11_26item27)
    (spanXofY11 33 10 23 355 1773 (by decide +kernel)
  (span_join9 (testY11 33 23) 355 410 2128
    (span_join9 (testY11 33 23) 355 367 410
    (span_join9 (testY11 33 23) 355 366 367
    (span_checked9 (testY11 33 23) 355 11 proof11_26item28)
    (spanYofT11 33 23 366 733 14717 29416 (by decide +kernel)
  sweepPrefix11_33_23_733))
    (span_join9 (testY11 33 23) 367 380 410
    (span_checked9 (testY11 33 23) 367 13 proof11_26item29)
    (span_checked9 (testY11 33 23) 380 30 proof11_26item30)))
    (span_join9 (testY11 33 23) 410 548 2128
    (span_join9 (testY11 33 23) 410 440 548
    (span_checked9 (testY11 33 23) 410 30 proof11_26item31)
    (span_checked9 (testY11 33 23) 440 108 proof11_26item32))
    (span_join9 (testY11 33 23) 548 1008 2128
    (span_checked9 (testY11 33 23) 548 460 proof11_26item33)
    (span_checked9 (testY11 33 23) 1008 1120 proof11_26item34))))))
    (span_join9 (testX11 33) 11 20 67
    (span_checked9 (testX11 33) 11 9 proof11_26item35)
    (span_checked9 (testX11 33) 20 47 proof11_26item36)))

theorem low11Level34 : Span9 layer11 34 35 :=
  spanLayer11 34 69 (by decide +kernel)
  (span_join9 (testX11 34) 0 20 69
    (span_checked9 (testX11 34) 0 20 proof11_26item37)
    (span_checked9 (testX11 34) 20 49 proof11_26item38))

theorem low11Level35 : Span9 layer11 35 36 :=
  spanLayer11 35 72 (by decide +kernel)
  (span_join9 (testX11 35) 0 19 72
    (span_checked9 (testX11 35) 0 19 proof11_26item39)
    (span_checked9 (testX11 35) 19 53 proof11_26item40))

theorem low11Level36 : Span9 layer11 36 37 :=
  spanLayer11 36 74 (by decide +kernel)
  (span_join9 (testX11 36) 0 14 74
    (span_checked9 (testX11 36) 0 14 proof11_26item41)
    (span_join9 (testX11 36) 14 19 74
    (span_checked9 (testX11 36) 14 5 proof11_26item42)
    (span_checked9 (testX11 36) 19 55 proof11_26item43)))

theorem low11Level37 : Span9 layer11 37 38 :=
  spanLayer11 37 76 (by decide +kernel)
  (span_join9 (testX11 37) 0 14 76
    (span_checked9 (testX11 37) 0 14 proof11_26item44)
    (span_join9 (testX11 37) 14 17 76
    (span_checked9 (testX11 37) 14 3 proof11_26item45)
    (span_checked9 (testX11 37) 17 59 proof11_26item46)))

theorem low11Level38 : Span9 layer11 38 39 :=
  spanLayer11 38 78 (by decide +kernel)
  (span_join9 (testX11 38) 0 14 78
    (span_join9 (testX11 38) 0 13 14
    (span_checked9 (testX11 38) 0 13 proof11_26item47)
    (spanXofY11 38 13 29 89 449 (by decide +kernel)
  (span_join9 (testY11 38 29) 89 116 538
    (span_checked9 (testY11 38 29) 89 27 proof11_26item48)
    (span_checked9 (testY11 38 29) 116 422 proof11_26item49))))
    (span_join9 (testX11 38) 14 22 78
    (span_checked9 (testX11 38) 14 8 proof11_26item50)
    (span_checked9 (testX11 38) 22 56 proof11_26item51)))

theorem low11Level39 : Span9 layer11 39 40 :=
  spanLayer11 39 80 (by decide +kernel)
  (span_join9 (testX11 39) 0 14 80
    (span_checked9 (testX11 39) 0 14 proof11_26item52)
    (span_join9 (testX11 39) 14 25 80
    (span_checked9 (testX11 39) 14 11 proof11_26item53)
    (span_checked9 (testX11 39) 25 55 proof11_26item54)))

theorem low11Level40 : Span9 layer11 40 41 :=
  spanLayer11 40 82 (by decide +kernel)
  (span_join9 (testX11 40) 0 14 82
    (span_join9 (testX11 40) 0 13 14
    (span_checked9 (testX11 40) 0 13 proof11_26item55)
    (spanXofY11 40 13 29 169 845 (by decide +kernel)
  (span_join9 (testY11 40 29) 169 194 1014
    (span_checked9 (testY11 40 29) 169 25 proof11_26item56)
    (span_checked9 (testY11 40 29) 194 820 proof11_26item57))))
    (span_join9 (testX11 40) 14 20 82
    (span_checked9 (testX11 40) 14 6 proof11_26item58)
    (span_checked9 (testX11 40) 20 62 proof11_26item59)))

theorem low11Level41 : Span9 layer11 41 42 :=
  spanLayer11 41 84 (by decide +kernel)
  (span_join9 (testX11 41) 0 14 84
    (span_join9 (testX11 41) 0 13 14
    (span_checked9 (testX11 41) 0 13 proof11_26item60)
    (spanXofY11 41 13 29 286 1431 (by decide +kernel)
  (span_join9 (testY11 41 29) 286 289 1717
    (span_join9 (testY11 41 29) 286 288 289
    (span_checked9 (testY11 41 29) 286 2 proof11_26item61)
    (spanYofT11 41 29 288 577 43471 86897 (by decide +kernel)
  sweepPrefix11_41_29_577))
    (span_join9 (testY11 41 29) 289 404 1717
    (span_checked9 (testY11 41 29) 289 115 proof11_26item62)
    (span_join9 (testY11 41 29) 404 726 1717
    (span_checked9 (testY11 41 29) 404 322 proof11_26item63)
    (span_checked9 (testY11 41 29) 726 991 proof11_26item64))))))
    (span_join9 (testX11 41) 14 20 84
    (span_checked9 (testX11 41) 14 6 proof11_26item65)
    (span_checked9 (testX11 41) 20 64 proof11_26item66)))

theorem low11Level42 : Span9 layer11 42 43 :=
  spanLayer11 42 86 (by decide +kernel)
  (span_join9 (testX11 42) 0 14 86
    (span_join9 (testX11 42) 0 13 14
    (span_checked9 (testX11 42) 0 13 proof11_42item0)
    (spanXofY11 42 13 29 844 4216 (by decide +kernel)
  (span_join9 (testY11 42 29) 844 937 5060
    (span_join9 (testY11 42 29) 844 871 937
    (span_join9 (testY11 42 29) 844 861 871
    (span_join9 (testY11 42 29) 844 855 861
    (span_join9 (testY11 42 29) 844 854 855
    (span_checked9 (testY11 42 29) 844 10 proof11_42item1)
    (spanYofT11 42 29 854 1709 87834 175579 (by decide +kernel)
  sweepPrefix11_42_29_1709))
    (span_join9 (testY11 42 29) 855 860 861
    (span_checked9 (testY11 42 29) 855 5 proof11_42item2)
    (spanYofT11 42 29 860 1721 57125 114193 (by decide +kernel)
  sweepPrefix11_42_29_1721)))
    (span_join9 (testY11 42 29) 861 867 871
    (span_join9 (testY11 42 29) 861 866 867
    (span_checked9 (testY11 42 29) 861 5 proof11_42item3)
    (spanYofT11 42 29 866 1733 42479 84916 (by decide +kernel)
  sweepPrefix11_42_29_1733))
    (span_join9 (testY11 42 29) 867 870 871
    (span_checked9 (testY11 42 29) 867 3 proof11_42item4)
    (spanYofT11 42 29 870 1741 36339 72643 (by decide +kernel)
  sweepPrefix11_42_29_1741))))
    (span_join9 (testY11 42 29) 871 901 937
    (span_join9 (testY11 42 29) 871 889 901
    (span_join9 (testY11 42 29) 871 888 889
    (span_checked9 (testY11 42 29) 871 17 proof11_42item5)
    (spanYofT11 42 29 888 1777 22235 44448 (by decide +kernel)
  sweepPrefix11_42_29_1777))
    (span_join9 (testY11 42 29) 889 900 901
    (span_checked9 (testY11 42 29) 889 11 proof11_42item6)
    (spanYofT11 42 29 900 1801 17786 35555 (by decide +kernel)
  sweepPrefix11_42_29_1801)))
    (span_join9 (testY11 42 29) 901 931 937
    (span_join9 (testY11 42 29) 901 930 931
    (span_checked9 (testY11 42 29) 901 29 proof11_42item7)
    (spanYofT11 42 29 930 1861 12037 24062 (by decide +kernel)
  (combineRun11 42 29 1861 12037 24062 44 (by decide)
   (combineRun11 42 29 1861 12037 12031 43 (by decide)
   proof11_42item8
   proof11_42item9)
   proof11_42item10)))
    (span_join9 (testY11 42 29) 931 936 937
    (span_checked9 (testY11 42 29) 931 5 proof11_42item11)
    (spanYofT11 42 29 936 1873 11333 22654 (by decide +kernel)
  sweepPrefix11_42_29_1873)))))
    (span_join9 (testY11 42 29) 937 1068 5060
    (span_join9 (testY11 42 29) 937 996 1068
    (span_join9 (testY11 42 29) 937 939 996
    (span_join9 (testY11 42 29) 937 938 939
    (span_checked9 (testY11 42 29) 937 1 proof11_42item12)
    (spanYofT11 42 29 938 1877 11118 22224 (by decide +kernel)
  (combineRun11 42 29 1877 11118 22224 44 (by decide)
   (combineRun11 42 29 1877 11118 11112 43 (by decide)
   proof11_42item13
   proof11_42item14)
   proof11_42item15)))
    (span_join9 (testY11 42 29) 939 966 996
    (span_checked9 (testY11 42 29) 939 27 proof11_42item16)
    (span_checked9 (testY11 42 29) 966 30 proof11_42item17)))
    (span_join9 (testY11 42 29) 996 1008 1068
    (span_join9 (testY11 42 29) 996 998 1008
    (span_checked9 (testY11 42 29) 996 2 proof11_42item18)
    (span_checked9 (testY11 42 29) 998 10 proof11_42item19))
    (span_join9 (testY11 42 29) 1008 1040 1068
    (span_checked9 (testY11 42 29) 1008 32 proof11_42item20)
    (span_checked9 (testY11 42 29) 1040 28 proof11_42item21))))
    (span_join9 (testY11 42 29) 1068 1374 5060
    (span_join9 (testY11 42 29) 1068 1146 1374
    (span_join9 (testY11 42 29) 1068 1080 1146
    (span_checked9 (testY11 42 29) 1068 12 proof11_42item22)
    (span_checked9 (testY11 42 29) 1080 66 proof11_42item23))
    (span_join9 (testY11 42 29) 1146 1236 1374
    (span_checked9 (testY11 42 29) 1146 90 proof11_42item24)
    (span_checked9 (testY11 42 29) 1236 138 proof11_42item25)))
    (span_join9 (testY11 42 29) 1374 1806 5060
    (span_join9 (testY11 42 29) 1374 1518 1806
    (span_checked9 (testY11 42 29) 1374 144 proof11_42item26)
    (span_checked9 (testY11 42 29) 1518 288 proof11_42item27))
    (span_join9 (testY11 42 29) 1806 2198 5060
    (span_checked9 (testY11 42 29) 1806 392 proof11_42item28)
    (span_join9 (testY11 42 29) 2198 4006 5060
    (span_checked9 (testY11 42 29) 2198 1808 proof11_42item29)
    (span_checked9 (testY11 42 29) 4006 1054 proof11_42item30)))))))))
    (span_join9 (testX11 42) 14 15 86
    (spanXofY11 42 14 31 139 698 (by decide +kernel)
  (span_join9 (testY11 42 31) 139 141 837
    (span_join9 (testY11 42 31) 139 140 141
    (span_checked9 (testY11 42 31) 139 1 proof11_42item31)
    (spanYofT11 42 31 140 281 19852 39685 (by decide +kernel)
  sweepPrefix11_42_31_281))
    (span_join9 (testY11 42 31) 141 230 837
    (span_checked9 (testY11 42 31) 141 89 proof11_42item32)
    (span_checked9 (testY11 42 31) 230 607 proof11_42item33))))
    (span_join9 (testX11 42) 15 22 86
    (span_checked9 (testX11 42) 15 7 proof11_42item34)
    (span_checked9 (testX11 42) 22 64 proof11_42item35))))

theorem low11Level43 : Span9 layer11 43 44 :=
  spanLayer11 43 88 (by decide +kernel)
  (span_join9 (testX11 43) 0 15 88
    (span_join9 (testX11 43) 0 14 15
    (span_checked9 (testX11 43) 0 14 proof11_42item36)
    (spanXofY11 43 14 31 201 1005 (by decide +kernel)
  (span_join9 (testY11 43 31) 201 288 1206
    (span_checked9 (testY11 43 31) 201 87 proof11_42item37)
    (span_join9 (testY11 43 31) 288 625 1206
    (span_checked9 (testY11 43 31) 288 337 proof11_42item38)
    (span_checked9 (testY11 43 31) 625 581 proof11_42item39)))))
    (span_join9 (testX11 43) 15 25 88
    (span_checked9 (testX11 43) 15 10 proof11_42item40)
    (span_checked9 (testX11 43) 25 63 proof11_42item41)))

theorem low11Level44 : Span9 layer11 44 45 :=
  spanLayer11 44 90 (by decide +kernel)
  (span_join9 (testX11 44) 0 15 90
    (span_join9 (testX11 44) 0 14 15
    (span_checked9 (testX11 44) 0 14 proof11_42item42)
    (spanXofY11 44 14 31 348 1738 (by decide +kernel)
  (span_join9 (testY11 44 31) 348 506 2086
    (span_join9 (testY11 44 31) 348 366 506
    (span_checked9 (testY11 44 31) 348 18 proof11_42item43)
    (span_checked9 (testY11 44 31) 366 140 proof11_42item44))
    (span_join9 (testY11 44 31) 506 860 2086
    (span_checked9 (testY11 44 31) 506 354 proof11_42item45)
    (span_checked9 (testY11 44 31) 860 1226 proof11_42item46)))))
    (span_join9 (testX11 44) 15 28 90
    (span_checked9 (testX11 44) 15 13 proof11_42item47)
    (span_checked9 (testX11 44) 28 62 proof11_42item48)))

theorem low11Level45 : Span9 layer11 45 46 :=
  spanLayer11 45 92 (by decide +kernel)
  (span_join9 (testX11 45) 0 15 92
    (span_join9 (testX11 45) 0 14 15
    (span_checked9 (testX11 45) 0 14 proof11_45item0)
    (spanXofY11 45 14 31 1149 5740 (by decide +kernel)
  (span_join9 (testY11 45 31) 1149 1219 6889
    (span_join9 (testY11 45 31) 1149 1189 1219
    (span_join9 (testY11 45 31) 1149 1167 1189
    (span_join9 (testY11 45 31) 1149 1155 1167
    (span_join9 (testY11 45 31) 1149 1154 1155
    (span_checked9 (testY11 45 31) 1149 5 proof11_45item1)
    (spanYofT11 45 31 1154 2309 298608 596932 (by decide +kernel)
  sweepPrefix11_45_31_2309))
    (span_join9 (testY11 45 31) 1155 1166 1167
    (span_checked9 (testY11 45 31) 1155 11 proof11_45item2)
    (spanYofT11 45 31 1166 2333 99677 199259 (by decide +kernel)
  sweepPrefix11_45_31_2333)))
    (span_join9 (testY11 45 31) 1167 1179 1189
    (span_join9 (testY11 45 31) 1167 1178 1179
    (span_checked9 (testY11 45 31) 1167 11 proof11_45item3)
    (spanYofT11 45 31 1178 2357 60314 120571 (by decide +kernel)
  sweepPrefix11_45_31_2357))
    (span_join9 (testY11 45 31) 1179 1188 1189
    (span_checked9 (testY11 45 31) 1179 9 proof11_45item4)
    (spanYofT11 45 31 1188 2377 45589 91135 (by decide +kernel)
  sweepPrefix11_45_31_2377))))
    (span_join9 (testY11 45 31) 1189 1195 1219
    (span_join9 (testY11 45 31) 1189 1191 1195
    (span_join9 (testY11 45 31) 1189 1190 1191
    (span_checked9 (testY11 45 31) 1189 1 proof11_45item5)
    (spanYofT11 45 31 1190 2381 43487 86933 (by decide +kernel)
  sweepPrefix11_45_31_2381))
    (span_join9 (testY11 45 31) 1191 1194 1195
    (span_checked9 (testY11 45 31) 1191 3 proof11_45item6)
    (spanYofT11 45 31 1194 2389 39832 79628 (by decide +kernel)
  sweepPrefix11_45_31_2389)))
    (span_join9 (testY11 45 31) 1195 1197 1219
    (span_join9 (testY11 45 31) 1195 1196 1197
    (span_checked9 (testY11 45 31) 1195 1 proof11_45item7)
    (spanYofT11 45 31 1196 2393 38234 76432 (by decide +kernel)
  sweepPrefix11_45_31_2393))
    (span_join9 (testY11 45 31) 1197 1218 1219
    (span_checked9 (testY11 45 31) 1197 21 proof11_45item8)
    (spanYofT11 45 31 1218 2437 26686 53346 (by decide +kernel)
  (combineRun11 45 31 2437 26686 53346 44 (by decide)
   (combineRun11 45 31 2437 26686 26673 43 (by decide)
   proof11_45item9
   proof11_45item10)
   proof11_45item11))))))
    (span_join9 (testY11 45 31) 1219 1400 6889
    (span_join9 (testY11 45 31) 1219 1274 1400
    (span_join9 (testY11 45 31) 1219 1221 1274
    (span_join9 (testY11 45 31) 1219 1220 1221
    (span_checked9 (testY11 45 31) 1219 1 proof11_45item12)
    (spanYofT11 45 31 1220 2441 25986 51948 (by decide +kernel)
  (combineRun11 45 31 2441 25986 51948 44 (by decide)
   (combineRun11 45 31 2441 25986 25974 43 (by decide)
   proof11_45item13
   proof11_45item14)
   proof11_45item15)))
    (span_join9 (testY11 45 31) 1221 1238 1274
    (span_checked9 (testY11 45 31) 1221 17 proof11_45item16)
    (span_checked9 (testY11 45 31) 1238 36 proof11_45item17)))
    (span_join9 (testY11 45 31) 1274 1279 1400
    (span_join9 (testY11 45 31) 1274 1278 1279
    (span_checked9 (testY11 45 31) 1274 4 proof11_45item18)
    (spanYofT11 45 31 1278 2557 15069 30124 (by decide +kernel)
  (combineRun11 45 31 2557 15069 30124 44 (by decide)
   (combineRun11 45 31 2557 15069 15062 43 (by decide)
   proof11_45item19
   proof11_45item20)
   proof11_45item21)))
    (span_join9 (testY11 45 31) 1279 1346 1400
    (span_checked9 (testY11 45 31) 1279 67 proof11_45item22)
    (span_checked9 (testY11 45 31) 1346 54 proof11_45item23))))
    (span_join9 (testY11 45 31) 1400 2246 6889
    (span_join9 (testY11 45 31) 1400 1724 2246
    (span_join9 (testY11 45 31) 1400 1524 1724
    (span_checked9 (testY11 45 31) 1400 124 proof11_45item24)
    (span_checked9 (testY11 45 31) 1524 200 proof11_45item25))
    (span_join9 (testY11 45 31) 1724 1944 2246
    (span_checked9 (testY11 45 31) 1724 220 proof11_45item26)
    (span_checked9 (testY11 45 31) 1944 302 proof11_45item27)))
    (span_join9 (testY11 45 31) 2246 3050 6889
    (span_join9 (testY11 45 31) 2246 2538 3050
    (span_checked9 (testY11 45 31) 2246 292 proof11_45item28)
    (span_checked9 (testY11 45 31) 2538 512 proof11_45item29))
    (span_join9 (testY11 45 31) 3050 3824 6889
    (span_checked9 (testY11 45 31) 3050 774 proof11_45item30)
    (span_checked9 (testY11 45 31) 3824 3065 proof11_45item31))))))))
    (span_join9 (testX11 45) 15 22 92
    (span_checked9 (testX11 45) 15 7 proof11_45item32)
    (span_checked9 (testX11 45) 22 70 proof11_45item33)))

theorem low11Level46 : Span9 layer11 46 47 :=
  spanLayer11 46 94 (by decide +kernel)
  (span_join9 (testX11 46) 0 29 94
    (span_checked9 (testX11 46) 0 29 proof11_46item0)
    (span_checked9 (testX11 46) 29 65 proof11_46item1))

theorem low11Level47 : Span9 layer11 47 48 :=
  spanLayer11 47 96 (by decide +kernel)
  (span_join9 (testX11 47) 0 19 96
    (span_checked9 (testX11 47) 0 19 proof11_46item2)
    (span_join9 (testX11 47) 19 25 96
    (span_checked9 (testX11 47) 19 6 proof11_46item3)
    (span_checked9 (testX11 47) 25 71 proof11_46item4)))

theorem low11Level48 : Span9 layer11 48 49 :=
  spanLayer11 48 98 (by decide +kernel)
  (span_join9 (testX11 48) 0 32 98
    (span_checked9 (testX11 48) 0 32 proof11_46item5)
    (span_checked9 (testX11 48) 32 66 proof11_46item6))

theorem low11Level49 : Span9 layer11 49 50 :=
  spanLayer11 49 100 (by decide +kernel)
  (span_join9 (testX11 49) 0 22 100
    (span_join9 (testX11 49) 0 19 22
    (span_checked9 (testX11 49) 0 19 proof11_46item7)
    (span_checked9 (testX11 49) 19 3 proof11_46item8))
    (span_join9 (testX11 49) 22 38 100
    (span_checked9 (testX11 49) 22 16 proof11_46item9)
    (span_checked9 (testX11 49) 38 62 proof11_46item10)))

theorem low11Level50 : Span9 layer11 50 51 :=
  spanLayer11 50 102 (by decide +kernel)
  (span_join9 (testX11 50) 0 20 102
    (span_checked9 (testX11 50) 0 20 proof11_46item11)
    (span_join9 (testX11 50) 20 29 102
    (span_checked9 (testX11 50) 20 9 proof11_46item12)
    (span_checked9 (testX11 50) 29 73 proof11_46item13)))

theorem low11Level51 : Span9 layer11 51 52 :=
  spanLayer11 51 104 (by decide +kernel)
  (span_join9 (testX11 51) 0 18 104
    (span_join9 (testX11 51) 0 17 18
    (span_checked9 (testX11 51) 0 17 proof11_46item14)
    (spanXofY11 51 17 37 218 1093 (by decide +kernel)
  (span_join9 (testY11 51 37) 218 600 1311
    (span_checked9 (testY11 51 37) 218 382 proof11_46item15)
    (span_checked9 (testY11 51 37) 600 711 proof11_46item16))))
    (span_join9 (testX11 51) 18 22 104
    (span_checked9 (testX11 51) 18 4 proof11_46item17)
    (span_join9 (testX11 51) 22 85 104
    (span_checked9 (testX11 51) 22 63 proof11_46item18)
    (span_checked9 (testX11 51) 85 19 proof11_46item19))))

theorem low11Level52 : Span9 layer11 52 53 :=
  spanLayer11 52 106 (by decide +kernel)
  (span_join9 (testX11 52) 0 18 106
    (span_join9 (testX11 52) 0 17 18
    (span_checked9 (testX11 52) 0 17 proof11_46item20)
    (spanXofY11 52 17 37 324 1621 (by decide +kernel)
  (span_join9 (testY11 52 37) 324 327 1945
    (span_join9 (testY11 52 37) 324 326 327
    (span_checked9 (testY11 52 37) 324 2 proof11_46item21)
    (spanYofT11 52 37 326 653 56464 112884 (by decide +kernel)
  (combineRun11 52 37 653 56464 112884 44 (by decide)
   (combineRun11 52 37 653 56464 56442 43 (by decide)
   proof11_46item22
   proof11_46item23)
   proof11_46item24)))
    (span_join9 (testY11 52 37) 327 850 1945
    (span_checked9 (testY11 52 37) 327 523 proof11_46item25)
    (span_checked9 (testY11 52 37) 850 1095 proof11_46item26)))))
    (span_join9 (testX11 52) 18 25 106
    (span_checked9 (testX11 52) 18 7 proof11_46item27)
    (span_checked9 (testX11 52) 25 81 proof11_46item28)))

theorem low11Level53 : Span9 layer11 53 54 :=
  spanLayer11 53 109 (by decide +kernel)
  (span_join9 (testX11 53) 0 18 109
    (span_join9 (testX11 53) 0 17 18
    (span_checked9 (testX11 53) 0 17 proof11_53item0)
    (spanXofY11 53 17 37 606 3032 (by decide +kernel)
  (span_join9 (testY11 53 37) 606 618 3638
    (span_join9 (testY11 53 37) 606 608 618
    (span_join9 (testY11 53 37) 606 607 608
    (spanYofT11 53 37 606 1213 5030592 10057118 (by decide +kernel)
  sweepPrefix11_53_37_1213)
    (span_checked9 (testY11 53 37) 607 1 proof11_53item1))
    (span_join9 (testY11 53 37) 608 609 618
    (spanYofT11 53 37 608 1217 234597 469004 (by decide +kernel)
  sweepPrefix11_53_37_1217)
    (span_checked9 (testY11 53 37) 609 9 proof11_53item2)))
    (span_join9 (testY11 53 37) 618 1106 3638
    (span_join9 (testY11 53 37) 618 619 1106
    (spanYofT11 53 37 618 1237 41343 82654 (by decide +kernel)
  sweepPrefix11_53_37_1237)
    (span_checked9 (testY11 53 37) 619 487 proof11_53item3))
    (span_join9 (testY11 53 37) 1106 1778 3638
    (span_checked9 (testY11 53 37) 1106 672 proof11_53item4)
    (span_checked9 (testY11 53 37) 1778 1860 proof11_53item5))))))
    (span_join9 (testX11 53) 18 22 109
    (span_checked9 (testX11 53) 18 4 proof11_53item6)
    (span_join9 (testX11 53) 22 50 109
    (span_checked9 (testX11 53) 22 28 proof11_53item7)
    (span_checked9 (testX11 53) 50 59 proof11_53item8))))

theorem low11Level54 : Span9 layer11 54 55 :=
  spanLayer11 54 111 (by decide +kernel)
  (span_join9 (testX11 54) 0 20 111
    (span_join9 (testX11 54) 0 17 20
    (span_checked9 (testX11 54) 0 17 proof11_54item0)
    (span_join9 (testX11 54) 17 18 20
    (spanXofY11 54 17 37 3761 18793 (by decide +kernel)
  (span_join9 (testY11 54 37) 3761 4257 22554
    (span_join9 (testY11 54 37) 3761 3968 4257
    (span_join9 (testY11 54 37) 3761 3859 3968
    (span_join9 (testY11 54 37) 3761 3787 3859
    (span_join9 (testY11 54 37) 3761 3770 3787
    (span_join9 (testY11 54 37) 3761 3765 3770
    (span_join9 (testY11 54 37) 3761 3764 3765
    (span_checked9 (testY11 54 37) 3761 3 proof11_54item1)
    (spanYofT11 54 37 3764 7529 4948764 9893606 (by decide +kernel)
  sweepPrefix11_54_37_7529))
    (span_join9 (testY11 54 37) 3765 3768 3770
    (span_checked9 (testY11 54 37) 3765 3 proof11_54item2)
    (span_join9 (testY11 54 37) 3768 3769 3770
    (spanYofT11 54 37 3768 7537 2417907 4833897 (by decide +kernel)
  sweepPrefix11_54_37_7537)
    (span_checked9 (testY11 54 37) 3769 1 proof11_54item3))))
    (span_join9 (testY11 54 37) 3770 3780 3787
    (span_join9 (testY11 54 37) 3770 3771 3780
    (spanYofT11 54 37 3770 7541 1926160 3850794 (by decide +kernel)
  sweepPrefix11_54_37_7541)
    (span_checked9 (testY11 54 37) 3771 9 proof11_54item4))
    (span_join9 (testY11 54 37) 3780 3781 3787
    (spanYofT11 54 37 3780 7561 956548 1912338 (by decide +kernel)
  sweepPrefix11_54_37_7561)
    (span_join9 (testY11 54 37) 3781 3786 3787
    (span_checked9 (testY11 54 37) 3781 5 proof11_54item5)
    (spanYofT11 54 37 3786 7573 735377 1470171 (by decide +kernel)
  sweepPrefix11_54_37_7573)))))
    (span_join9 (testY11 54 37) 3787 3836 3859
    (span_join9 (testY11 54 37) 3787 3795 3836
    (span_join9 (testY11 54 37) 3787 3794 3795
    (span_checked9 (testY11 54 37) 3787 7 proof11_54item6)
    (spanYofT11 54 37 3794 7589 562579 1124713 (by decide +kernel)
  sweepPrefix11_54_37_7589))
    (span_join9 (testY11 54 37) 3795 3810 3836
    (span_checked9 (testY11 54 37) 3795 15 proof11_54item7)
    (span_join9 (testY11 54 37) 3810 3811 3836
    (spanYofT11 54 37 3810 7621 383490 766677 (by decide +kernel)
  sweepPrefix11_54_37_7621)
    (span_checked9 (testY11 54 37) 3811 25 proof11_54item8))))
    (span_join9 (testY11 54 37) 3836 3840 3859
    (span_join9 (testY11 54 37) 3836 3837 3840
    (spanYofT11 54 37 3836 7673 253693 507185 (by decide +kernel)
  sweepPrefix11_54_37_7673)
    (span_checked9 (testY11 54 37) 3837 3 proof11_54item9))
    (span_join9 (testY11 54 37) 3840 3841 3859
    (spanYofT11 54 37 3840 7681 241230 482269 (by decide +kernel)
  sweepPrefix11_54_37_7681)
    (span_join9 (testY11 54 37) 3841 3858 3859
    (span_checked9 (testY11 54 37) 3841 17 proof11_54item10)
    (spanYofT11 54 37 3858 7717 197760 395365 (by decide +kernel)
  sweepPrefix11_54_37_7717))))))
    (span_join9 (testY11 54 37) 3859 3897 3968
    (span_join9 (testY11 54 37) 3859 3878 3897
    (span_join9 (testY11 54 37) 3859 3871 3878
    (span_join9 (testY11 54 37) 3859 3870 3871
    (span_checked9 (testY11 54 37) 3859 11 proof11_54item11)
    (spanYofT11 54 37 3870 7741 176698 353256 (by decide +kernel)
  sweepPrefix11_54_37_7741))
    (span_join9 (testY11 54 37) 3871 3876 3878
    (span_checked9 (testY11 54 37) 3871 5 proof11_54item12)
    (span_join9 (testY11 54 37) 3876 3877 3878
    (spanYofT11 54 37 3876 7753 167803 335474 (by decide +kernel)
  sweepPrefix11_54_37_7753)
    (span_checked9 (testY11 54 37) 3877 1 proof11_54item13))))
    (span_join9 (testY11 54 37) 3878 3894 3897
    (span_join9 (testY11 54 37) 3878 3879 3894
    (spanYofT11 54 37 3878 7757 165040 329949 (by decide +kernel)
  sweepPrefix11_54_37_7757)
    (span_checked9 (testY11 54 37) 3879 15 proof11_54item14))
    (span_join9 (testY11 54 37) 3894 3895 3897
    (spanYofT11 54 37 3894 7789 145905 291696 (by decide +kernel)
  sweepPrefix11_54_37_7789)
    (span_join9 (testY11 54 37) 3895 3896 3897
    (span_checked9 (testY11 54 37) 3895 1 proof11_54item15)
    (spanYofT11 54 37 3896 7793 143831 287547 (by decide +kernel)
  sweepPrefix11_54_37_7793)))))
    (span_join9 (testY11 54 37) 3897 3936 3968
    (span_join9 (testY11 54 37) 3897 3909 3936
    (span_join9 (testY11 54 37) 3897 3908 3909
    (span_checked9 (testY11 54 37) 3897 11 proof11_54item16)
    (spanYofT11 54 37 3908 7817 132561 265017 (by decide +kernel)
  sweepPrefix11_54_37_7817))
    (span_join9 (testY11 54 37) 3909 3920 3936
    (span_checked9 (testY11 54 37) 3909 11 proof11_54item17)
    (span_join9 (testY11 54 37) 3920 3921 3936
    (spanYofT11 54 37 3920 7841 122984 245870 (by decide +kernel)
  (combineRun11 54 37 7841 122984 245870 44 (by decide)
   (combineRun11 54 37 7841 122984 122935 43 (by decide)
   (combineRun11 54 37 7841 122984 61467 42 (by decide)
   (combineRun11 54 37 7841 122984 30733 41 (by decide)
   proof11_54item18
   proof11_54item19)
   proof11_54item20)
   (combineRun11 54 37 7841 184451 61468 42 (by decide)
   proof11_54item21
   proof11_54item22))
   proof11_54item23))
    (span_checked9 (testY11 54 37) 3921 15 proof11_54item24))))
    (span_join9 (testY11 54 37) 3936 3951 3968
    (span_join9 (testY11 54 37) 3936 3937 3951
    (spanYofT11 54 37 3936 7873 112248 224407 (by decide +kernel)
  sweepPrefix11_54_37_7873)
    (span_join9 (testY11 54 37) 3937 3950 3951
    (span_checked9 (testY11 54 37) 3937 13 proof11_54item25)
    (spanYofT11 54 37 3950 7901 104338 208595 (by decide +kernel)
  sweepPrefix11_54_37_7901)))
    (span_join9 (testY11 54 37) 3951 3966 3968
    (span_checked9 (testY11 54 37) 3951 15 proof11_54item26)
    (span_join9 (testY11 54 37) 3966 3967 3968
    (spanYofT11 54 37 3966 7933 96617 193158 (by decide +kernel)
  sweepPrefix11_54_37_7933)
    (span_checked9 (testY11 54 37) 3967 1 proof11_54item27)))))))
    (span_join9 (testY11 54 37) 3968 4104 4257
    (span_join9 (testY11 54 37) 3968 4034 4104
    (span_join9 (testY11 54 37) 3968 3997 4034
    (span_join9 (testY11 54 37) 3968 3974 3997
    (span_join9 (testY11 54 37) 3968 3969 3974
    (spanYofT11 54 37 3968 7937 95735 191396 (by decide +kernel)
  sweepPrefix11_54_37_7937)
    (span_checked9 (testY11 54 37) 3969 5 proof11_54item28))
    (span_join9 (testY11 54 37) 3974 3975 3997
    (spanYofT11 54 37 3974 7949 93189 186306 (by decide +kernel)
  (combineRun11 54 37 7949 93189 186306 44 (by decide)
   (combineRun11 54 37 7949 93189 93153 43 (by decide)
   (combineRun11 54 37 7949 93189 46576 42 (by decide)
   proof11_54item29
   proof11_54item30)
   proof11_54item31)
   proof11_54item32))
    (span_join9 (testY11 54 37) 3975 3996 3997
    (span_checked9 (testY11 54 37) 3975 21 proof11_54item33)
    (spanYofT11 54 37 3996 7993 84963 169860 (by decide +kernel)
  sweepPrefix11_54_37_7993))))
    (span_join9 (testY11 54 37) 3997 4005 4034
    (span_join9 (testY11 54 37) 3997 4004 4005
    (span_checked9 (testY11 54 37) 3997 7 proof11_54item34)
    (spanYofT11 54 37 4004 8009 82340 164615 (by decide +kernel)
  (combineRun11 54 37 8009 82340 164615 44 (by decide)
   (combineRun11 54 37 8009 82340 82307 43 (by decide)
   proof11_54item35
   proof11_54item36)
   proof11_54item37)))
    (span_join9 (testY11 54 37) 4005 4008 4034
    (span_checked9 (testY11 54 37) 4005 3 proof11_54item38)
    (span_join9 (testY11 54 37) 4008 4009 4034
    (spanYofT11 54 37 4008 8017 81092 162120 (by decide +kernel)
  sweepPrefix11_54_37_8017)
    (span_checked9 (testY11 54 37) 4009 25 proof11_54item39)))))
    (span_join9 (testY11 54 37) 4034 4047 4104
    (span_join9 (testY11 54 37) 4034 4044 4047
    (span_join9 (testY11 54 37) 4034 4035 4044
    (spanYofT11 54 37 4034 8069 73868 147677 (by decide +kernel)
  sweepPrefix11_54_37_8069)
    (span_checked9 (testY11 54 37) 4035 9 proof11_54item40))
    (span_join9 (testY11 54 37) 4044 4045 4047
    (spanYofT11 54 37 4044 8089 71442 142827 (by decide +kernel)
  sweepPrefix11_54_37_8089)
    (span_join9 (testY11 54 37) 4045 4046 4047
    (span_checked9 (testY11 54 37) 4045 1 proof11_54item41)
    (spanYofT11 54 37 4046 8093 70977 141898 (by decide +kernel)
  (combineRun11 54 37 8093 70977 141898 44 (by decide)
   (combineRun11 54 37 8093 70977 70949 43 (by decide)
   (combineRun11 54 37 8093 70977 35474 42 (by decide)
   proof11_54item42
   proof11_54item43)
   proof11_54item44)
   proof11_54item45)))))
    (span_join9 (testY11 54 37) 4047 4051 4104
    (span_join9 (testY11 54 37) 4047 4050 4051
    (span_checked9 (testY11 54 37) 4047 3 proof11_54item46)
    (spanYofT11 54 37 4050 8101 70066 140078 (by decide +kernel)
  sweepPrefix11_54_37_8101))
    (span_join9 (testY11 54 37) 4051 4080 4104
    (span_checked9 (testY11 54 37) 4051 29 proof11_54item47)
    (span_join9 (testY11 54 37) 4080 4081 4104
    (spanYofT11 54 37 4080 8161 63964 127878 (by decide +kernel)
  (combineRun11 54 37 8161 63964 127878 44 (by decide)
   (combineRun11 54 37 8161 63964 63939 43 (by decide)
   (combineRun11 54 37 8161 63964 31969 42 (by decide)
   proof11_54item48
   proof11_54item49)
   proof11_54item50)
   proof11_54item51))
    (span_checked9 (testY11 54 37) 4081 23 proof11_54item52))))))
    (span_join9 (testY11 54 37) 4104 4148 4257
    (span_join9 (testY11 54 37) 4104 4119 4148
    (span_join9 (testY11 54 37) 4104 4116 4119
    (span_join9 (testY11 54 37) 4104 4105 4116
    (spanYofT11 54 37 4104 8209 59849 119651 (by decide +kernel)
  (combineRun11 54 37 8209 59849 119651 44 (by decide)
   (combineRun11 54 37 8209 59849 59825 43 (by decide)
   proof11_54item53
   proof11_54item54)
   proof11_54item55))
    (span_checked9 (testY11 54 37) 4105 11 proof11_54item56))
    (span_join9 (testY11 54 37) 4116 4117 4119
    (spanYofT11 54 37 4116 8233 58000 115954 (by decide +kernel)
  sweepPrefix11_54_37_8233)
    (span_join9 (testY11 54 37) 4117 4118 4119
    (span_checked9 (testY11 54 37) 4117 1 proof11_54item57)
    (spanYofT11 54 37 4118 8237 57703 115362 (by decide +kernel)
  sweepPrefix11_54_37_8237))))
    (span_join9 (testY11 54 37) 4119 4135 4148
    (span_join9 (testY11 54 37) 4119 4134 4135
    (span_checked9 (testY11 54 37) 4119 15 proof11_54item58)
    (spanYofT11 54 37 4134 8269 55448 110853 (by decide +kernel)
  sweepPrefix11_54_37_8269))
    (span_join9 (testY11 54 37) 4135 4136 4148
    (span_checked9 (testY11 54 37) 4135 1 proof11_54item59)
    (span_join9 (testY11 54 37) 4136 4137 4148
    (spanYofT11 54 37 4136 8273 55180 110316 (by decide +kernel)
  sweepPrefix11_54_37_8273)
    (span_checked9 (testY11 54 37) 4137 11 proof11_54item60)))))
    (span_join9 (testY11 54 37) 4148 4189 4257
    (span_join9 (testY11 54 37) 4148 4176 4189
    (span_join9 (testY11 54 37) 4148 4158 4176
    (span_checked9 (testY11 54 37) 4148 10 proof11_54item61)
    (span_checked9 (testY11 54 37) 4158 18 proof11_54item62))
    (span_join9 (testY11 54 37) 4176 4177 4189
    (spanYofT11 54 37 4176 8353 50354 100669 (by decide +kernel)
  (combineRun11 54 37 8353 50354 100669 44 (by decide)
   (combineRun11 54 37 8353 50354 50334 43 (by decide)
   proof11_54item63
   proof11_54item64)
   proof11_54item65))
    (span_join9 (testY11 54 37) 4177 4188 4189
    (span_checked9 (testY11 54 37) 4177 11 proof11_54item66)
    (spanYofT11 54 37 4188 8377 49082 98126 (by decide +kernel)
  sweepPrefix11_54_37_8377))))
    (span_join9 (testY11 54 37) 4189 4250 4257
    (span_join9 (testY11 54 37) 4189 4214 4250
    (span_checked9 (testY11 54 37) 4189 25 proof11_54item67)
    (span_join9 (testY11 54 37) 4214 4215 4250
    (spanYofT11 54 37 4214 8429 46557 93079 (by decide +kernel)
  sweepPrefix11_54_37_8429)
    (span_checked9 (testY11 54 37) 4215 35 proof11_54item68)))
    (span_join9 (testY11 54 37) 4250 4251 4257
    (spanYofT11 54 37 4250 8501 43504 86974 (by decide +kernel)
  (combineRun11 54 37 8501 43504 86974 44 (by decide)
   (combineRun11 54 37 8501 43504 43487 43 (by decide)
   proof11_54item69
   proof11_54item70)
   proof11_54item71))
    (span_join9 (testY11 54 37) 4251 4256 4257
    (span_checked9 (testY11 54 37) 4251 5 proof11_54item72)
    (spanYofT11 54 37 4256 8513 43038 86043 (by decide +kernel)
  (combineRun11 54 37 8513 43038 86043 44 (by decide)
   (combineRun11 54 37 8513 43038 43021 43 (by decide)
   proof11_54item73
   proof11_54item74)
   proof11_54item75)))))))))
    (span_join9 (testY11 54 37) 4257 5366 22554
    (span_join9 (testY11 54 37) 4257 4514 5366
    (span_join9 (testY11 54 37) 4257 4344 4514
    (span_join9 (testY11 54 37) 4257 4290 4344
    (span_join9 (testY11 54 37) 4257 4261 4290
    (span_join9 (testY11 54 37) 4257 4260 4261
    (span_checked9 (testY11 54 37) 4257 3 proof11_54item76)
    (spanYofT11 54 37 4260 8521 42734 85434 (by decide +kernel)
  (combineRun11 54 37 8521 42734 85434 44 (by decide)
   (combineRun11 54 37 8521 42734 42717 43 (by decide)
   proof11_54item77
   proof11_54item78)
   proof11_54item79)))
    (span_join9 (testY11 54 37) 4261 4268 4290
    (span_checked9 (testY11 54 37) 4261 7 proof11_54item80)
    (span_join9 (testY11 54 37) 4268 4269 4290
    (spanYofT11 54 37 4268 8537 42140 84246 (by decide +kernel)
  (combineRun11 54 37 8537 42140 84246 44 (by decide)
   (combineRun11 54 37 8537 42140 42123 43 (by decide)
   proof11_54item81
   proof11_54item82)
   proof11_54item83))
    (span_checked9 (testY11 54 37) 4269 21 proof11_54item84))))
    (span_join9 (testY11 54 37) 4290 4334 4344
    (span_join9 (testY11 54 37) 4290 4291 4334
    (spanYofT11 54 37 4290 8581 40598 81164 (by decide +kernel)
  sweepPrefix11_54_37_8581)
    (span_checked9 (testY11 54 37) 4291 43 proof11_54item85))
    (span_join9 (testY11 54 37) 4334 4335 4344
    (spanYofT11 54 37 4334 8669 37869 75710 (by decide +kernel)
  (combineRun11 54 37 8669 37869 75710 44 (by decide)
   (combineRun11 54 37 8669 37869 37855 43 (by decide)
   proof11_54item86
   proof11_54item87)
   proof11_54item88))
    (span_join9 (testY11 54 37) 4335 4340 4344
    (span_checked9 (testY11 54 37) 4335 5 proof11_54item89)
    (span_checked9 (testY11 54 37) 4340 4 proof11_54item90)))))
    (span_join9 (testY11 54 37) 4344 4424 4514
    (span_join9 (testY11 54 37) 4344 4356 4424
    (span_join9 (testY11 54 37) 4344 4345 4356
    (spanYofT11 54 37 4344 8689 37307 74584 (by decide +kernel)
  (combineRun11 54 37 8689 37307 74584 44 (by decide)
   (combineRun11 54 37 8689 37307 37292 43 (by decide)
   proof11_54item91
   proof11_54item92)
   proof11_54item93))
    (span_checked9 (testY11 54 37) 4345 11 proof11_54item94))
    (span_join9 (testY11 54 37) 4356 4370 4424
    (span_checked9 (testY11 54 37) 4356 14 proof11_54item95)
    (span_join9 (testY11 54 37) 4370 4410 4424
    (span_checked9 (testY11 54 37) 4370 40 proof11_54item96)
    (span_checked9 (testY11 54 37) 4410 14 proof11_54item97))))
    (span_join9 (testY11 54 37) 4424 4446 4514
    (span_join9 (testY11 54 37) 4424 4430 4446
    (span_checked9 (testY11 54 37) 4424 6 proof11_54item98)
    (span_checked9 (testY11 54 37) 4430 16 proof11_54item99))
    (span_join9 (testY11 54 37) 4446 4466 4514
    (span_checked9 (testY11 54 37) 4446 20 proof11_54item100)
    (span_join9 (testY11 54 37) 4466 4500 4514
    (span_checked9 (testY11 54 37) 4466 34 proof11_54item101)
    (span_checked9 (testY11 54 37) 4500 14 proof11_54item102))))))
    (span_join9 (testY11 54 37) 4514 4688 5366
    (span_join9 (testY11 54 37) 4514 4578 4688
    (span_join9 (testY11 54 37) 4514 4521 4578
    (span_join9 (testY11 54 37) 4514 4520 4521
    (span_checked9 (testY11 54 37) 4514 6 proof11_54item103)
    (spanYofT11 54 37 4520 9041 29826 59630 (by decide +kernel)
  sweepPrefix11_54_37_9041))
    (span_join9 (testY11 54 37) 4521 4566 4578
    (span_checked9 (testY11 54 37) 4521 45 proof11_54item104)
    (span_join9 (testY11 54 37) 4566 4567 4578
    (spanYofT11 54 37 4566 9133 28410 56798 (by decide +kernel)
  sweepPrefix11_54_37_9133)
    (span_checked9 (testY11 54 37) 4567 11 proof11_54item105))))
    (span_join9 (testY11 54 37) 4578 4590 4688
    (span_join9 (testY11 54 37) 4578 4580 4590
    (span_checked9 (testY11 54 37) 4578 2 proof11_54item106)
    (span_checked9 (testY11 54 37) 4580 10 proof11_54item107))
    (span_join9 (testY11 54 37) 4590 4610 4688
    (span_checked9 (testY11 54 37) 4590 20 proof11_54item108)
    (span_join9 (testY11 54 37) 4610 4640 4688
    (span_checked9 (testY11 54 37) 4610 30 proof11_54item109)
    (span_checked9 (testY11 54 37) 4640 48 proof11_54item110)))))
    (span_join9 (testY11 54 37) 4688 4986 5366
    (span_join9 (testY11 54 37) 4688 4766 4986
    (span_join9 (testY11 54 37) 4688 4736 4766
    (span_checked9 (testY11 54 37) 4688 48 proof11_54item111)
    (span_checked9 (testY11 54 37) 4736 30 proof11_54item112))
    (span_join9 (testY11 54 37) 4766 4860 4986
    (span_checked9 (testY11 54 37) 4766 94 proof11_54item113)
    (span_join9 (testY11 54 37) 4860 4916 4986
    (span_checked9 (testY11 54 37) 4860 56 proof11_54item114)
    (span_checked9 (testY11 54 37) 4916 70 proof11_54item115))))
    (span_join9 (testY11 54 37) 4986 5214 5366
    (span_join9 (testY11 54 37) 4986 5070 5214
    (span_checked9 (testY11 54 37) 4986 84 proof11_54item116)
    (span_join9 (testY11 54 37) 5070 5156 5214
    (span_checked9 (testY11 54 37) 5070 86 proof11_54item117)
    (span_checked9 (testY11 54 37) 5156 58 proof11_54item118)))
    (span_join9 (testY11 54 37) 5214 5256 5366
    (span_checked9 (testY11 54 37) 5214 42 proof11_54item119)
    (span_join9 (testY11 54 37) 5256 5257 5366
    (spanYofT11 54 37 5256 10513 17617 35221 (by decide +kernel)
  sweepPrefix11_54_37_10513)
    (span_checked9 (testY11 54 37) 5257 109 proof11_54item120)))))))
    (span_join9 (testY11 54 37) 5366 7086 22554
    (span_join9 (testY11 54 37) 5366 5922 7086
    (span_join9 (testY11 54 37) 5366 5630 5922
    (span_join9 (testY11 54 37) 5366 5445 5630
    (span_join9 (testY11 54 37) 5366 5444 5445
    (span_checked9 (testY11 54 37) 5366 78 proof11_54item121)
    (spanYofT11 54 37 5444 10889 16210 32408 (by decide +kernel)
  sweepPrefix11_54_37_10889))
    (span_join9 (testY11 54 37) 5445 5486 5630
    (span_checked9 (testY11 54 37) 5445 41 proof11_54item122)
    (span_join9 (testY11 54 37) 5486 5546 5630
    (span_checked9 (testY11 54 37) 5486 60 proof11_54item123)
    (span_checked9 (testY11 54 37) 5546 84 proof11_54item124))))
    (span_join9 (testY11 54 37) 5630 5808 5922
    (span_join9 (testY11 54 37) 5630 5748 5808
    (span_checked9 (testY11 54 37) 5630 118 proof11_54item125)
    (span_checked9 (testY11 54 37) 5748 60 proof11_54item126))
    (span_join9 (testY11 54 37) 5808 5828 5922
    (span_checked9 (testY11 54 37) 5808 20 proof11_54item127)
    (span_join9 (testY11 54 37) 5828 5900 5922
    (span_checked9 (testY11 54 37) 5828 72 proof11_54item128)
    (span_checked9 (testY11 54 37) 5900 22 proof11_54item129)))))
    (span_join9 (testY11 54 37) 5922 6404 7086
    (span_join9 (testY11 54 37) 5922 6150 6404
    (span_join9 (testY11 54 37) 5922 6050 6150
    (span_checked9 (testY11 54 37) 5922 128 proof11_54item130)
    (span_checked9 (testY11 54 37) 6050 100 proof11_54item131))
    (span_join9 (testY11 54 37) 6150 6248 6404
    (span_checked9 (testY11 54 37) 6150 98 proof11_54item132)
    (span_join9 (testY11 54 37) 6248 6344 6404
    (span_checked9 (testY11 54 37) 6248 96 proof11_54item133)
    (span_checked9 (testY11 54 37) 6344 60 proof11_54item134))))
    (span_join9 (testY11 54 37) 6404 6698 7086
    (span_join9 (testY11 54 37) 6404 6516 6698
    (span_checked9 (testY11 54 37) 6404 112 proof11_54item135)
    (span_checked9 (testY11 54 37) 6516 182 proof11_54item136))
    (span_join9 (testY11 54 37) 6698 6878 7086
    (span_checked9 (testY11 54 37) 6698 180 proof11_54item137)
    (span_join9 (testY11 54 37) 6878 7004 7086
    (span_checked9 (testY11 54 37) 6878 126 proof11_54item138)
    (span_checked9 (testY11 54 37) 7004 82 proof11_54item139))))))
    (span_join9 (testY11 54 37) 7086 8804 22554
    (span_join9 (testY11 54 37) 7086 7746 8804
    (span_join9 (testY11 54 37) 7086 7328 7746
    (span_join9 (testY11 54 37) 7086 7244 7328
    (span_checked9 (testY11 54 37) 7086 158 proof11_54item140)
    (span_checked9 (testY11 54 37) 7244 84 proof11_54item141))
    (span_join9 (testY11 54 37) 7328 7464 7746
    (span_checked9 (testY11 54 37) 7328 136 proof11_54item142)
    (span_join9 (testY11 54 37) 7464 7550 7746
    (span_checked9 (testY11 54 37) 7464 86 proof11_54item143)
    (span_checked9 (testY11 54 37) 7550 196 proof11_54item144))))
    (span_join9 (testY11 54 37) 7746 8190 8804
    (span_join9 (testY11 54 37) 7746 7936 8190
    (span_checked9 (testY11 54 37) 7746 190 proof11_54item145)
    (span_checked9 (testY11 54 37) 7936 254 proof11_54item146))
    (span_join9 (testY11 54 37) 8190 8370 8804
    (span_checked9 (testY11 54 37) 8190 180 proof11_54item147)
    (span_join9 (testY11 54 37) 8370 8594 8804
    (span_checked9 (testY11 54 37) 8370 224 proof11_54item148)
    (span_checked9 (testY11 54 37) 8594 210 proof11_54item149)))))
    (span_join9 (testY11 54 37) 8804 10656 22554
    (span_join9 (testY11 54 37) 8804 9356 10656
    (span_join9 (testY11 54 37) 8804 9198 9356
    (span_checked9 (testY11 54 37) 8804 394 proof11_54item150)
    (span_checked9 (testY11 54 37) 9198 158 proof11_54item151))
    (span_join9 (testY11 54 37) 9356 9804 10656
    (span_checked9 (testY11 54 37) 9356 448 proof11_54item152)
    (span_join9 (testY11 54 37) 9804 10176 10656
    (span_checked9 (testY11 54 37) 9804 372 proof11_54item153)
    (span_checked9 (testY11 54 37) 10176 480 proof11_54item154))))
    (span_join9 (testY11 54 37) 10656 12396 22554
    (span_join9 (testY11 54 37) 10656 11136 12396
    (span_checked9 (testY11 54 37) 10656 480 proof11_54item155)
    (span_join9 (testY11 54 37) 11136 11834 12396
    (span_checked9 (testY11 54 37) 11136 698 proof11_54item156)
    (span_checked9 (testY11 54 37) 11834 562 proof11_54item157)))
    (span_join9 (testY11 54 37) 12396 16504 22554
    (span_checked9 (testY11 54 37) 12396 4108 proof11_54item158)
    (span_join9 (testY11 54 37) 16504 21304 22554
    (span_checked9 (testY11 54 37) 16504 4800 proof11_54item159)
    (span_checked9 (testY11 54 37) 21304 1250 proof11_54item160))))))))))
    (span_checked9 (testX11 54) 18 2 proof11_54item161)))
    (span_join9 (testX11 54) 20 28 111
    (span_join9 (testX11 54) 20 21 28
    (spanXofY11 54 20 43 96 482 (by decide +kernel)
  (span_join9 (testY11 54 43) 96 97 578
    (spanYofT11 54 43 96 193 25925 51830 (by decide +kernel)
  sweepPrefix11_54_43_193)
    (span_checked9 (testY11 54 43) 97 481 proof11_54item162)))
    (span_checked9 (testX11 54) 21 7 proof11_54item163))
    (span_join9 (testX11 54) 28 29 111
    (spanXofY11 54 28 59 36 185 (by decide +kernel)
  (span_join9 (testY11 54 59) 36 37 221
    (spanYofT11 54 59 36 73 69031 138009 (by decide +kernel)
  sweepPrefix11_54_59_73)
    (span_checked9 (testY11 54 59) 37 184 proof11_54item164)))
    (span_checked9 (testX11 54) 29 82 proof11_54item165))))

theorem low11Level55 : Span9 layer11 55 56 :=
  spanLayer11 55 113 (by decide +kernel)
  (span_join9 (testX11 55) 0 20 113
    (span_checked9 (testX11 55) 0 20 proof11_55item0)
    (span_join9 (testX11 55) 20 25 113
    (span_checked9 (testX11 55) 20 5 proof11_55item1)
    (span_checked9 (testX11 55) 25 88 proof11_55item2)))

theorem low11Level56 : Span9 layer11 56 57 :=
  spanLayer11 56 115 (by decide +kernel)
  (span_join9 (testX11 56) 0 20 115
    (span_checked9 (testX11 56) 0 20 proof11_55item3)
    (span_join9 (testX11 56) 20 29 115
    (span_checked9 (testX11 56) 20 9 proof11_55item4)
    (span_checked9 (testX11 56) 29 86 proof11_55item5)))

theorem low11Level57 : Span9 layer11 57 58 :=
  spanLayer11 57 117 (by decide +kernel)
  (span_join9 (testX11 57) 0 22 117
    (span_join9 (testX11 57) 0 19 22
    (span_checked9 (testX11 57) 0 19 proof11_55item6)
    (span_join9 (testX11 57) 19 20 22
    (spanXofY11 57 19 41 286 1429 (by decide +kernel)
  (span_join9 (testY11 57 41) 286 618 1715
    (span_checked9 (testY11 57 41) 286 332 proof11_55item7)
    (span_checked9 (testY11 57 41) 618 1097 proof11_55item8)))
    (span_checked9 (testX11 57) 20 2 proof11_55item9)))
    (span_join9 (testX11 57) 22 25 117
    (span_checked9 (testX11 57) 22 3 proof11_55item10)
    (span_join9 (testX11 57) 25 47 117
    (span_checked9 (testX11 57) 25 22 proof11_55item11)
    (span_checked9 (testX11 57) 47 70 proof11_55item12))))

theorem low11Level58 : Span9 layer11 58 59 :=
  spanLayer11 58 119 (by decide +kernel)
  (span_join9 (testX11 58) 0 20 119
    (span_checked9 (testX11 58) 0 20 proof11_55item13)
    (span_join9 (testX11 58) 20 21 119
    (spanXofY11 58 20 43 187 935 (by decide +kernel)
  (span_join9 (testY11 58 43) 187 764 1122
    (span_checked9 (testY11 58 43) 187 577 proof11_55item14)
    (span_checked9 (testY11 58 43) 764 358 proof11_55item15)))
    (span_checked9 (testX11 58) 21 98 proof11_55item16)))

theorem low11Level59 : Span9 layer11 59 60 :=
  spanLayer11 59 121 (by decide +kernel)
  (span_join9 (testX11 59) 0 20 121
    (span_join9 (testX11 59) 0 19 20
    (span_checked9 (testX11 59) 0 19 proof11_55item17)
    (spanXofY11 59 19 41 871 4355 (by decide +kernel)
  (span_join9 (testY11 59 41) 871 1650 5226
    (span_join9 (testY11 59 41) 871 938 1650
    (span_checked9 (testY11 59 41) 871 67 proof11_55item18)
    (span_join9 (testY11 59 41) 938 1196 1650
    (span_checked9 (testY11 59 41) 938 258 proof11_55item19)
    (span_checked9 (testY11 59 41) 1196 454 proof11_55item20)))
    (span_join9 (testY11 59 41) 1650 2130 5226
    (span_checked9 (testY11 59 41) 1650 480 proof11_55item21)
    (span_join9 (testY11 59 41) 2130 2942 5226
    (span_checked9 (testY11 59 41) 2130 812 proof11_55item22)
    (span_checked9 (testY11 59 41) 2942 2284 proof11_55item23))))))
    (span_join9 (testX11 59) 20 22 121
    (span_checked9 (testX11 59) 20 2 proof11_55item24)
    (span_join9 (testX11 59) 22 49 121
    (span_checked9 (testX11 59) 22 27 proof11_55item25)
    (span_checked9 (testX11 59) 49 72 proof11_55item26))))

theorem low11Level60 : Span9 layer11 60 61 :=
  spanLayer11 60 123 (by decide +kernel)
  (span_join9 (testX11 60) 0 21 123
    (span_join9 (testX11 60) 0 20 21
    (span_checked9 (testX11 60) 0 20 proof11_55item27)
    (spanXofY11 60 20 43 325 1624 (by decide +kernel)
  (span_join9 (testY11 60 43) 325 410 1949
    (span_checked9 (testY11 60 43) 325 85 proof11_55item28)
    (span_join9 (testY11 60 43) 410 804 1949
    (span_checked9 (testY11 60 43) 410 394 proof11_55item29)
    (span_checked9 (testY11 60 43) 804 1145 proof11_55item30)))))
    (span_join9 (testX11 60) 21 29 123
    (span_checked9 (testX11 60) 21 8 proof11_55item31)
    (span_checked9 (testX11 60) 29 94 proof11_55item32)))

theorem low11Level61 : Span9 layer11 61 62 :=
  spanLayer11 61 125 (by decide +kernel)
  (span_join9 (testX11 61) 0 21 125
    (span_join9 (testX11 61) 0 20 21
    (span_checked9 (testX11 61) 0 20 proof11_55item33)
    (spanXofY11 61 20 43 500 2499 (by decide +kernel)
  (span_join9 (testY11 61 43) 500 986 2999
    (span_join9 (testY11 61 43) 500 618 986
    (span_checked9 (testY11 61 43) 500 118 proof11_55item34)
    (span_checked9 (testY11 61 43) 618 368 proof11_55item35))
    (span_join9 (testY11 61 43) 986 2918 2999
    (span_checked9 (testY11 61 43) 986 1932 proof11_55item36)
    (span_checked9 (testY11 61 43) 2918 81 proof11_55item37)))))
    (span_join9 (testX11 61) 21 32 125
    (span_checked9 (testX11 61) 21 11 proof11_55item38)
    (span_checked9 (testX11 61) 32 93 proof11_55item39)))

theorem low11Level62 : Span9 layer11 62 63 :=
  spanLayer11 62 127 (by decide +kernel)
  (span_join9 (testX11 62) 0 20 127
    (span_checked9 (testX11 62) 0 20 proof11_55item40)
    (span_join9 (testX11 62) 20 21 127
    (spanXofY11 62 20 43 1046 5226 (by decide +kernel)
  (span_join9 (testY11 62 43) 1046 2136 6272
    (span_join9 (testY11 62 43) 1046 1236 2136
    (span_checked9 (testY11 62 43) 1046 190 proof11_55item41)
    (span_join9 (testY11 62 43) 1236 1650 2136
    (span_checked9 (testY11 62 43) 1236 414 proof11_55item42)
    (span_checked9 (testY11 62 43) 1650 486 proof11_55item43)))
    (span_join9 (testY11 62 43) 2136 2760 6272
    (span_checked9 (testY11 62 43) 2136 624 proof11_55item44)
    (span_join9 (testY11 62 43) 2760 4786 6272
    (span_checked9 (testY11 62 43) 2760 2026 proof11_55item45)
    (span_checked9 (testY11 62 43) 4786 1486 proof11_55item46)))))
    (span_checked9 (testX11 62) 21 106 proof11_55item47)))

theorem low11Level63 : Span9 layer11 63 64 :=
  spanLayer11 63 129 (by decide +kernel)
  (span_join9 (testX11 63) 0 25 129
    (span_checked9 (testX11 63) 0 25 proof11_55item48)
    (span_join9 (testX11 63) 25 67 129
    (span_checked9 (testX11 63) 25 42 proof11_55item49)
    (span_checked9 (testX11 63) 67 62 proof11_55item50)))

theorem low11Level64 : Span9 layer11 64 65 :=
  spanLayer11 64 131 (by decide +kernel)
  (span_join9 (testX11 64) 0 29 131
    (span_checked9 (testX11 64) 0 29 proof11_55item51)
    (span_checked9 (testX11 64) 29 102 proof11_55item52))

theorem low11Level65 : Span9 layer11 65 66 :=
  spanLayer11 65 133 (by decide +kernel)
  (span_join9 (testX11 65) 0 23 133
    (span_join9 (testX11 65) 0 22 23
    (span_checked9 (testX11 65) 0 22 proof11_55item53)
    (spanXofY11 65 22 47 300 1501 (by decide +kernel)
  (span_join9 (testY11 65 47) 300 438 1801
    (span_checked9 (testY11 65 47) 300 138 proof11_55item54)
    (span_checked9 (testY11 65 47) 438 1363 proof11_55item55))))
    (span_join9 (testX11 65) 23 77 133
    (span_checked9 (testX11 65) 23 54 proof11_55item56)
    (span_checked9 (testX11 65) 77 56 proof11_55item57)))

theorem low11Level66 : Span9 layer11 66 67 :=
  spanLayer11 66 135 (by decide +kernel)
  (span_join9 (testX11 66) 0 23 135
    (span_join9 (testX11 66) 0 22 23
    (span_checked9 (testX11 66) 0 22 proof11_55item58)
    (spanXofY11 66 22 47 414 2072 (by decide +kernel)
  (span_join9 (testY11 66 47) 414 798 2486
    (span_checked9 (testY11 66 47) 414 384 proof11_55item59)
    (span_checked9 (testY11 66 47) 798 1688 proof11_55item60))))
    (span_join9 (testX11 66) 23 68 135
    (span_checked9 (testX11 66) 23 45 proof11_55item61)
    (span_checked9 (testX11 66) 68 67 proof11_55item62)))

theorem low11Level67 : Span9 layer11 67 68 :=
  spanLayer11 67 137 (by decide +kernel)
  (span_join9 (testX11 67) 0 22 137
    (span_checked9 (testX11 67) 0 22 proof11_55item63)
    (span_join9 (testX11 67) 22 23 137
    (spanXofY11 67 22 47 657 3286 (by decide +kernel)
  (span_join9 (testY11 67 47) 657 1356 3943
    (span_join9 (testY11 67 47) 657 897 1356
    (span_checked9 (testY11 67 47) 657 240 proof11_55item64)
    (span_checked9 (testY11 67 47) 897 459 proof11_55item65))
    (span_join9 (testY11 67 47) 1356 3443 3943
    (span_checked9 (testY11 67 47) 1356 2087 proof11_55item66)
    (span_checked9 (testY11 67 47) 3443 500 proof11_55item67))))
    (span_checked9 (testX11 67) 23 114 proof11_55item68)))

theorem low11Level68 : Span9 layer11 68 69 :=
  spanLayer11 68 139 (by decide +kernel)
  (span_join9 (testX11 68) 0 23 139
    (span_join9 (testX11 68) 0 22 23
    (span_checked9 (testX11 68) 0 22 proof11_55item69)
    (spanXofY11 68 22 47 1525 7620 (by decide +kernel)
  (span_join9 (testY11 68 47) 1525 2540 9145
    (span_join9 (testY11 68 47) 1525 1724 2540
    (span_join9 (testY11 68 47) 1525 1554 1724
    (span_checked9 (testY11 68 47) 1525 29 proof11_55item70)
    (span_checked9 (testY11 68 47) 1554 170 proof11_55item71))
    (span_join9 (testY11 68 47) 1724 2066 2540
    (span_checked9 (testY11 68 47) 1724 342 proof11_55item72)
    (span_checked9 (testY11 68 47) 2066 474 proof11_55item73)))
    (span_join9 (testY11 68 47) 2540 3350 9145
    (span_join9 (testY11 68 47) 2540 2963 3350
    (span_checked9 (testY11 68 47) 2540 423 proof11_55item74)
    (span_checked9 (testY11 68 47) 2963 387 proof11_55item75))
    (span_join9 (testY11 68 47) 3350 3999 9145
    (span_checked9 (testY11 68 47) 3350 649 proof11_55item76)
    (span_join9 (testY11 68 47) 3999 8799 9145
    (span_checked9 (testY11 68 47) 3999 4800 proof11_55item77)
    (span_checked9 (testY11 68 47) 8799 346 proof11_55item78)))))))
    (span_join9 (testX11 68) 23 38 139
    (span_checked9 (testX11 68) 23 15 proof11_55item79)
    (span_checked9 (testX11 68) 38 101 proof11_55item80)))

theorem low11Level69 : Span9 layer11 69 70 :=
  spanLayer11 69 141 (by decide +kernel)
  (span_join9 (testX11 69) 0 67 141
    (span_checked9 (testX11 69) 0 67 proof11_55item81)
    (span_checked9 (testX11 69) 67 74 proof11_55item82))

theorem low11Level70 : Span9 layer11 70 71 :=
  spanLayer11 70 144 (by decide +kernel)
  (span_join9 (testX11 70) 0 97 144
    (span_checked9 (testX11 70) 0 97 proof11_55item83)
    (span_checked9 (testX11 70) 97 47 proof11_55item84))

theorem low11Level71 : Span9 layer11 71 72 :=
  spanLayer11 71 146 (by decide +kernel)
  (span_join9 (testX11 71) 0 43 146
    (span_checked9 (testX11 71) 0 43 proof11_55item85)
    (span_checked9 (testX11 71) 43 103 proof11_55item86))

theorem low11Level72 : Span9 layer11 72 73 :=
  spanLayer11 72 148 (by decide +kernel)
  (span_join9 (testX11 72) 0 73 148
    (span_checked9 (testX11 72) 0 73 proof11_72item0)
    (span_checked9 (testX11 72) 73 75 proof11_72item1))

theorem low11Level73 : Span9 layer11 73 74 :=
  spanLayer11 73 150 (by decide +kernel)
  (span_join9 (testX11 73) 0 29 150
    (span_checked9 (testX11 73) 0 29 proof11_72item2)
    (span_join9 (testX11 73) 29 110 150
    (span_checked9 (testX11 73) 29 81 proof11_72item3)
    (span_checked9 (testX11 73) 110 40 proof11_72item4)))

theorem low11Level74 : Span9 layer11 74 75 :=
  spanLayer11 74 152 (by decide +kernel)
  (span_join9 (testX11 74) 0 29 152
    (span_checked9 (testX11 74) 0 29 proof11_72item5)
    (span_join9 (testX11 74) 29 97 152
    (span_checked9 (testX11 74) 29 68 proof11_72item6)
    (span_checked9 (testX11 74) 97 55 proof11_72item7)))

theorem low11Level75 : Span9 layer11 75 76 :=
  spanLayer11 75 154 (by decide +kernel)
  (span_join9 (testX11 75) 0 26 154
    (span_join9 (testX11 75) 0 25 26
    (span_checked9 (testX11 75) 0 25 proof11_72item8)
    (spanXofY11 75 25 53 584 2922 (by decide +kernel)
  (span_join9 (testY11 75 53) 584 2411 3506
    (span_checked9 (testY11 75 53) 584 1827 proof11_72item9)
    (span_checked9 (testY11 75 53) 2411 1095 proof11_72item10))))
    (span_join9 (testX11 75) 26 55 154
    (span_checked9 (testX11 75) 26 29 proof11_72item11)
    (span_checked9 (testX11 75) 55 99 proof11_72item12)))

theorem low11Level76 : Span9 layer11 76 77 :=
  spanLayer11 76 156 (by decide +kernel)
  (span_join9 (testX11 76) 0 26 156
    (span_join9 (testX11 76) 0 25 26
    (span_checked9 (testX11 76) 0 25 proof11_72item13)
    (spanXofY11 76 25 53 980 4899 (by decide +kernel)
  (span_join9 (testY11 76 53) 980 1484 5879
    (span_checked9 (testY11 76 53) 980 504 proof11_72item14)
    (span_join9 (testY11 76 53) 1484 2246 5879
    (span_checked9 (testY11 76 53) 1484 762 proof11_72item15)
    (span_checked9 (testY11 76 53) 2246 3633 proof11_72item16)))))
    (span_join9 (testX11 76) 26 38 156
    (span_checked9 (testX11 76) 26 12 proof11_72item17)
    (span_join9 (testX11 76) 38 39 156
    (spanXofY11 76 38 79 56 285 (by decide +kernel)
  (span_join9 (testY11 76 79) 56 57 341
    (spanYofT11 76 79 56 113 1082984 2165362 (by decide +kernel)
  (combineRun11 76 79 113 1082984 2165362 44 (by decide)
   (combineRun11 76 79 113 1082984 1082681 43 (by decide)
   (combineRun11 76 79 113 1082984 541340 42 (by decide)
   (combineRun11 76 79 113 1082984 270670 41 (by decide)
   (combineRun11 76 79 113 1082984 135335 40 (by decide)
   (combineRun11 76 79 113 1082984 67667 39 (by decide)
   (combineRun11 76 79 113 1082984 33833 38 (by decide)
   (combineRun11 76 79 113 1082984 16916 37 (by decide)
   proof11_72item18
   proof11_72item19)
   proof11_72item20)
   proof11_72item21)
   proof11_72item22)
   proof11_72item23)
   proof11_72item24)
   proof11_72item25)
   proof11_72item26))
    (span_checked9 (testY11 76 79) 57 284 proof11_72item27)))
    (span_checked9 (testX11 76) 39 117 proof11_72item28))))

theorem low11Level77 : Span9 layer11 77 78 :=
  spanLayer11 77 158 (by decide +kernel)
  (span_join9 (testX11 77) 0 26 158
    (span_join9 (testX11 77) 0 25 26
    (span_checked9 (testX11 77) 0 25 proof11_72item29)
    (spanXofY11 77 25 53 2876 14377 (by decide +kernel)
  (span_join9 (testY11 77 53) 2876 4964 17253
    (span_join9 (testY11 77 53) 2876 3500 4964
    (span_join9 (testY11 77 53) 2876 3060 3500
    (span_checked9 (testY11 77 53) 2876 184 proof11_72item30)
    (span_join9 (testY11 77 53) 3060 3236 3500
    (span_checked9 (testY11 77 53) 3060 176 proof11_72item31)
    (span_checked9 (testY11 77 53) 3236 264 proof11_72item32)))
    (span_join9 (testY11 77 53) 3500 4184 4964
    (span_join9 (testY11 77 53) 3500 3840 4184
    (span_checked9 (testY11 77 53) 3500 340 proof11_72item33)
    (span_checked9 (testY11 77 53) 3840 344 proof11_72item34))
    (span_join9 (testY11 77 53) 4184 4604 4964
    (span_checked9 (testY11 77 53) 4184 420 proof11_72item35)
    (span_checked9 (testY11 77 53) 4604 360 proof11_72item36))))
    (span_join9 (testY11 77 53) 4964 6276 17253
    (span_join9 (testY11 77 53) 4964 5468 6276
    (span_checked9 (testY11 77 53) 4964 504 proof11_72item37)
    (span_join9 (testY11 77 53) 5468 5954 6276
    (span_checked9 (testY11 77 53) 5468 486 proof11_72item38)
    (span_checked9 (testY11 77 53) 5954 322 proof11_72item39)))
    (span_join9 (testY11 77 53) 6276 10669 17253
    (span_join9 (testY11 77 53) 6276 6656 10669
    (span_checked9 (testY11 77 53) 6276 380 proof11_72item40)
    (span_checked9 (testY11 77 53) 6656 4013 proof11_72item41))
    (span_join9 (testY11 77 53) 10669 15469 17253
    (span_checked9 (testY11 77 53) 10669 4800 proof11_72item42)
    (span_checked9 (testY11 77 53) 15469 1784 proof11_72item43)))))))
    (span_join9 (testX11 77) 26 55 158
    (span_checked9 (testX11 77) 26 29 proof11_72item44)
    (span_checked9 (testX11 77) 55 103 proof11_72item45)))

theorem low11Level78 : Span9 layer11 78 79 :=
  spanLayer11 78 160 (by decide +kernel)
  (span_join9 (testX11 78) 0 50 160
    (span_checked9 (testX11 78) 0 50 proof11_72item46)
    (span_checked9 (testX11 78) 50 110 proof11_72item47))

theorem low11Level79 : Span9 layer11 79 80 :=
  spanLayer11 79 162 (by decide +kernel)
  (span_join9 (testX11 79) 0 49 162
    (span_checked9 (testX11 79) 0 49 proof11_72item48)
    (span_checked9 (testX11 79) 49 113 proof11_72item49))

theorem low11Level80 : Span9 layer11 80 81 :=
  spanLayer11 80 164 (by decide +kernel)
  (span_join9 (testX11 80) 0 49 164
    (span_checked9 (testX11 80) 0 49 proof11_72item50)
    (span_checked9 (testX11 80) 49 115 proof11_72item51))

theorem low11Level81 : Span9 layer11 81 82 :=
  spanLayer11 81 166 (by decide +kernel)
  (span_join9 (testX11 81) 0 35 166
    (span_checked9 (testX11 81) 0 35 proof11_72item52)
    (span_checked9 (testX11 81) 35 131 proof11_72item53))

theorem low11Level82 : Span9 layer11 82 83 :=
  spanLayer11 82 168 (by decide +kernel)
  (span_join9 (testX11 82) 0 32 168
    (span_checked9 (testX11 82) 0 32 proof11_72item54)
    (span_join9 (testX11 82) 32 67 168
    (span_checked9 (testX11 82) 32 35 proof11_72item55)
    (span_checked9 (testX11 82) 67 101 proof11_72item56)))

theorem low11Level83 : Span9 layer11 83 84 :=
  spanLayer11 83 170 (by decide +kernel)
  (span_join9 (testX11 83) 0 29 170
    (span_checked9 (testX11 83) 0 29 proof11_72item57)
    (span_join9 (testX11 83) 29 77 170
    (span_checked9 (testX11 83) 29 48 proof11_72item58)
    (span_checked9 (testX11 83) 77 93 proof11_72item59)))

theorem low11Level84 : Span9 layer11 84 85 :=
  spanLayer11 84 172 (by decide +kernel)
  (span_join9 (testX11 84) 0 29 172
    (span_join9 (testX11 84) 0 28 29
    (span_checked9 (testX11 84) 0 28 proof11_72item60)
    (spanXofY11 84 28 59 810 4047 (by decide +kernel)
  (span_join9 (testY11 84 59) 810 2205 4857
    (span_checked9 (testY11 84 59) 810 1395 proof11_72item61)
    (span_checked9 (testY11 84 59) 2205 2652 proof11_72item62))))
    (span_join9 (testX11 84) 29 40 172
    (span_checked9 (testX11 84) 29 11 proof11_72item63)
    (span_checked9 (testX11 84) 40 132 proof11_72item64)))

theorem low11Level85 : Span9 layer11 85 86 :=
  spanLayer11 85 174 (by decide +kernel)
  (span_join9 (testX11 85) 0 29 174
    (span_join9 (testX11 85) 0 28 29
    (span_checked9 (testX11 85) 0 28 proof11_72item65)
    (spanXofY11 85 28 59 1461 7304 (by decide +kernel)
  (span_join9 (testY11 85 59) 1461 1734 8765
    (span_checked9 (testY11 85 59) 1461 273 proof11_72item66)
    (span_join9 (testY11 85 59) 1734 6124 8765
    (span_checked9 (testY11 85 59) 1734 4390 proof11_72item67)
    (span_checked9 (testY11 85 59) 6124 2641 proof11_72item68)))))
    (span_join9 (testX11 85) 29 74 174
    (span_checked9 (testX11 85) 29 45 proof11_72item69)
    (span_checked9 (testX11 85) 74 100 proof11_72item70)))

theorem low11Level86 : Span9 layer11 86 87 :=
  spanLayer11 86 176 (by decide +kernel)
  (span_join9 (testX11 86) 0 29 176
    (span_join9 (testX11 86) 0 28 29
    (span_checked9 (testX11 86) 0 28 proof11_86item0)
    (spanXofY11 86 28 59 6823 34103 (by decide +kernel)
  (span_join9 (testY11 86 59) 6823 10544 40926
    (span_join9 (testY11 86 59) 6823 7376 10544
    (span_join9 (testY11 86 59) 6823 6848 7376
    (span_join9 (testY11 86 59) 6823 6825 6848
    (span_join9 (testY11 86 59) 6823 6824 6825
    (span_checked9 (testY11 86 59) 6823 1 proof11_86item1)
    (spanYofT11 86 59 6824 13649 41072541 82124842 (by decide +kernel)
  (combineRun11 86 59 13649 41072541 82124842 44 (by decide)
   (combineRun11 86 59 13649 41072541 41062421 43 (by decide)
   (combineRun11 86 59 13649 41072541 20531210 42 (by decide)
   (combineRun11 86 59 13649 41072541 10265605 41 (by decide)
   (combineRun11 86 59 13649 41072541 5132802 40 (by decide)
   (combineRun11 86 59 13649 41072541 2566401 39 (by decide)
   (combineRun11 86 59 13649 41072541 1283200 38 (by decide)
   (combineRun11 86 59 13649 41072541 641600 37 (by decide)
   (combineRun11 86 59 13649 41072541 320800 36 (by decide)
   (combineRun11 86 59 13649 41072541 160400 35 (by decide)
   (combineRun11 86 59 13649 41072541 80200 34 (by decide)
   (combineRun11 86 59 13649 41072541 40100 33 (by decide)
   (combineRun11 86 59 13649 41072541 20050 32 (by decide)
   (combineRun11 86 59 13649 41072541 10025 31 (by decide)
   proof11_86item2
   proof11_86item3)
   (combineRun11 86 59 13649 41082566 10025 31 (by decide)
   proof11_86item4
   proof11_86item5))
   (combineRun11 86 59 13649 41092591 20050 32 (by decide)
   (combineRun11 86 59 13649 41092591 10025 31 (by decide)
   proof11_86item6
   proof11_86item7)
   (combineRun11 86 59 13649 41102616 10025 31 (by decide)
   proof11_86item8
   proof11_86item9)))
   (combineRun11 86 59 13649 41112641 40100 33 (by decide)
   (combineRun11 86 59 13649 41112641 20050 32 (by decide)
   (combineRun11 86 59 13649 41112641 10025 31 (by decide)
   proof11_86item10
   proof11_86item11)
   (combineRun11 86 59 13649 41122666 10025 31 (by decide)
   proof11_86item12
   proof11_86item13))
   (combineRun11 86 59 13649 41132691 20050 32 (by decide)
   (combineRun11 86 59 13649 41132691 10025 31 (by decide)
   proof11_86item14
   proof11_86item15)
   (combineRun11 86 59 13649 41142716 10025 31 (by decide)
   proof11_86item16
   proof11_86item17))))
   (combineRun11 86 59 13649 41152741 80200 34 (by decide)
   (combineRun11 86 59 13649 41152741 40100 33 (by decide)
   (combineRun11 86 59 13649 41152741 20050 32 (by decide)
   (combineRun11 86 59 13649 41152741 10025 31 (by decide)
   proof11_86item18
   proof11_86item19)
   (combineRun11 86 59 13649 41162766 10025 31 (by decide)
   proof11_86item20
   proof11_86item21))
   (combineRun11 86 59 13649 41172791 20050 32 (by decide)
   (combineRun11 86 59 13649 41172791 10025 31 (by decide)
   proof11_86item22
   proof11_86item23)
   (combineRun11 86 59 13649 41182816 10025 31 (by decide)
   proof11_86item24
   proof11_86item25)))
   (combineRun11 86 59 13649 41192841 40100 33 (by decide)
   (combineRun11 86 59 13649 41192841 20050 32 (by decide)
   (combineRun11 86 59 13649 41192841 10025 31 (by decide)
   proof11_86item26
   proof11_86item27)
   (combineRun11 86 59 13649 41202866 10025 31 (by decide)
   proof11_86item28
   proof11_86item29))
   (combineRun11 86 59 13649 41212891 20050 32 (by decide)
   (combineRun11 86 59 13649 41212891 10025 31 (by decide)
   proof11_86item30
   proof11_86item31)
   (combineRun11 86 59 13649 41222916 10025 31 (by decide)
   proof11_86item32
   proof11_86item33)))))
   (combineRun11 86 59 13649 41232941 160400 35 (by decide)
   (combineRun11 86 59 13649 41232941 80200 34 (by decide)
   (combineRun11 86 59 13649 41232941 40100 33 (by decide)
   (combineRun11 86 59 13649 41232941 20050 32 (by decide)
   (combineRun11 86 59 13649 41232941 10025 31 (by decide)
   proof11_86item34
   proof11_86item35)
   (combineRun11 86 59 13649 41242966 10025 31 (by decide)
   proof11_86item36
   proof11_86item37))
   (combineRun11 86 59 13649 41252991 20050 32 (by decide)
   (combineRun11 86 59 13649 41252991 10025 31 (by decide)
   proof11_86item38
   proof11_86item39)
   proof11_86item40))
   (combineRun11 86 59 13649 41273041 40100 33 (by decide)
   (combineRun11 86 59 13649 41273041 20050 32 (by decide)
   proof11_86item41
   proof11_86item42)
   (combineRun11 86 59 13649 41293091 20050 32 (by decide)
   proof11_86item43
   proof11_86item44)))
   (combineRun11 86 59 13649 41313141 80200 34 (by decide)
   (combineRun11 86 59 13649 41313141 40100 33 (by decide)
   (combineRun11 86 59 13649 41313141 20050 32 (by decide)
   proof11_86item45
   proof11_86item46)
   (combineRun11 86 59 13649 41333191 20050 32 (by decide)
   proof11_86item47
   proof11_86item48))
   (combineRun11 86 59 13649 41353241 40100 33 (by decide)
   (combineRun11 86 59 13649 41353241 20050 32 (by decide)
   proof11_86item49
   proof11_86item50)
   proof11_86item51))))
   (combineRun11 86 59 13649 41393341 320800 36 (by decide)
   (combineRun11 86 59 13649 41393341 160400 35 (by decide)
   (combineRun11 86 59 13649 41393341 80200 34 (by decide)
   (combineRun11 86 59 13649 41393341 40100 33 (by decide)
   proof11_86item52
   proof11_86item53)
   (combineRun11 86 59 13649 41433441 40100 33 (by decide)
   proof11_86item54
   proof11_86item55))
   (combineRun11 86 59 13649 41473541 80200 34 (by decide)
   (combineRun11 86 59 13649 41473541 40100 33 (by decide)
   proof11_86item56
   proof11_86item57)
   (combineRun11 86 59 13649 41513641 40100 33 (by decide)
   proof11_86item58
   proof11_86item59)))
   (combineRun11 86 59 13649 41553741 160400 35 (by decide)
   (combineRun11 86 59 13649 41553741 80200 34 (by decide)
   proof11_86item60
   proof11_86item61)
   (combineRun11 86 59 13649 41633941 80200 34 (by decide)
   proof11_86item62
   proof11_86item63))))
   (combineRun11 86 59 13649 41714141 641600 37 (by decide)
   (combineRun11 86 59 13649 41714141 320800 36 (by decide)
   (combineRun11 86 59 13649 41714141 160400 35 (by decide)
   (combineRun11 86 59 13649 41714141 80200 34 (by decide)
   proof11_86item64
   proof11_86item65)
   proof11_86item66)
   (combineRun11 86 59 13649 41874541 160400 35 (by decide)
   proof11_86item67
   proof11_86item68))
   (combineRun11 86 59 13649 42034941 320800 36 (by decide)
   (combineRun11 86 59 13649 42034941 160400 35 (by decide)
   proof11_86item69
   proof11_86item70)
   proof11_86item71)))
   (combineRun11 86 59 13649 42355741 1283201 38 (by decide)
   (combineRun11 86 59 13649 42355741 641600 37 (by decide)
   (combineRun11 86 59 13649 42355741 320800 36 (by decide)
   proof11_86item72
   proof11_86item73)
   (combineRun11 86 59 13649 42676541 320800 36 (by decide)
   proof11_86item74
   proof11_86item75))
   (combineRun11 86 59 13649 42997341 641601 37 (by decide)
   proof11_86item76
   proof11_86item77)))
   (combineRun11 86 59 13649 43638942 2566401 39 (by decide)
   (combineRun11 86 59 13649 43638942 1283200 38 (by decide)
   proof11_86item78
   proof11_86item79)
   proof11_86item80))
   (combineRun11 86 59 13649 46205343 5132803 40 (by decide)
   (combineRun11 86 59 13649 46205343 2566401 39 (by decide)
   proof11_86item81
   proof11_86item82)
   proof11_86item83))
   (combineRun11 86 59 13649 51338146 10265605 41 (by decide)
   (combineRun11 86 59 13649 51338146 5132802 40 (by decide)
   proof11_86item84
   proof11_86item85)
   proof11_86item86))
   (combineRun11 86 59 13649 61603751 20531211 42 (by decide)
   (combineRun11 86 59 13649 61603751 10265605 41 (by decide)
   proof11_86item87
   proof11_86item88)
   proof11_86item89))
   proof11_86item90)))
    (span_join9 (testY11 86 59) 6825 6834 6848
    (span_checked9 (testY11 86 59) 6825 9 proof11_86item91)
    (span_join9 (testY11 86 59) 6834 6835 6848
    (spanYofT11 86 59 6834 13669 5400536 10798411 (by decide +kernel)
  (combineRun11 86 59 13669 5400536 10798411 44 (by decide)
   (combineRun11 86 59 13669 5400536 5399205 43 (by decide)
   (combineRun11 86 59 13669 5400536 2699602 42 (by decide)
   (combineRun11 86 59 13669 5400536 1349801 41 (by decide)
   (combineRun11 86 59 13669 5400536 674900 40 (by decide)
   (combineRun11 86 59 13669 5400536 337450 39 (by decide)
   (combineRun11 86 59 13669 5400536 168725 38 (by decide)
   (combineRun11 86 59 13669 5400536 84362 37 (by decide)
   (combineRun11 86 59 13669 5400536 42181 36 (by decide)
   (combineRun11 86 59 13669 5400536 21090 35 (by decide)
   (combineRun11 86 59 13669 5400536 10545 34 (by decide)
   proof11_86item92
   proof11_86item93)
   proof11_86item94)
   proof11_86item95)
   proof11_86item96)
   proof11_86item97)
   proof11_86item98)
   proof11_86item99)
   proof11_86item100)
   proof11_86item101)
   proof11_86item102)
   proof11_86item103))
    (span_checked9 (testY11 86 59) 6835 13 proof11_86item104))))
    (span_join9 (testY11 86 59) 6848 6936 7376
    (span_join9 (testY11 86 59) 6848 6860 6936
    (span_checked9 (testY11 86 59) 6848 12 proof11_86item105)
    (span_checked9 (testY11 86 59) 6860 76 proof11_86item106))
    (span_join9 (testY11 86 59) 6936 7086 7376
    (span_checked9 (testY11 86 59) 6936 150 proof11_86item107)
    (span_join9 (testY11 86 59) 7086 7244 7376
    (span_checked9 (testY11 86 59) 7086 158 proof11_86item108)
    (span_checked9 (testY11 86 59) 7244 132 proof11_86item109)))))
    (span_join9 (testY11 86 59) 7376 8994 10544
    (span_join9 (testY11 86 59) 7376 7898 8994
    (span_join9 (testY11 86 59) 7376 7634 7898
    (span_checked9 (testY11 86 59) 7376 258 proof11_86item110)
    (span_checked9 (testY11 86 59) 7634 264 proof11_86item111))
    (span_join9 (testY11 86 59) 7898 8124 8994
    (span_checked9 (testY11 86 59) 7898 226 proof11_86item112)
    (span_join9 (testY11 86 59) 8124 8541 8994
    (span_checked9 (testY11 86 59) 8124 417 proof11_86item113)
    (span_checked9 (testY11 86 59) 8541 453 proof11_86item114))))
    (span_join9 (testY11 86 59) 8994 9590 10544
    (span_join9 (testY11 86 59) 8994 9270 9590
    (span_checked9 (testY11 86 59) 8994 276 proof11_86item115)
    (span_checked9 (testY11 86 59) 9270 320 proof11_86item116))
    (span_join9 (testY11 86 59) 9590 9944 10544
    (span_checked9 (testY11 86 59) 9590 354 proof11_86item117)
    (span_join9 (testY11 86 59) 9944 10178 10544
    (span_checked9 (testY11 86 59) 9944 234 proof11_86item118)
    (span_checked9 (testY11 86 59) 10178 366 proof11_86item119))))))
    (span_join9 (testY11 86 59) 10544 14054 40926
    (span_join9 (testY11 86 59) 10544 12354 14054
    (span_join9 (testY11 86 59) 10544 11204 12354
    (span_join9 (testY11 86 59) 10544 10886 11204
    (span_checked9 (testY11 86 59) 10544 342 proof11_86item120)
    (span_checked9 (testY11 86 59) 10886 318 proof11_86item121))
    (span_join9 (testY11 86 59) 11204 11598 12354
    (span_checked9 (testY11 86 59) 11204 394 proof11_86item122)
    (span_join9 (testY11 86 59) 11598 11946 12354
    (span_checked9 (testY11 86 59) 11598 348 proof11_86item123)
    (span_checked9 (testY11 86 59) 11946 408 proof11_86item124))))
    (span_join9 (testY11 86 59) 12354 13056 14054
    (span_join9 (testY11 86 59) 12354 12674 13056
    (span_checked9 (testY11 86 59) 12354 320 proof11_86item125)
    (span_checked9 (testY11 86 59) 12674 382 proof11_86item126))
    (span_join9 (testY11 86 59) 13056 13349 14054
    (span_checked9 (testY11 86 59) 13056 293 proof11_86item127)
    (span_join9 (testY11 86 59) 13349 13668 14054
    (span_checked9 (testY11 86 59) 13349 319 proof11_86item128)
    (span_checked9 (testY11 86 59) 13668 386 proof11_86item129)))))
    (span_join9 (testY11 86 59) 14054 15892 40926
    (span_join9 (testY11 86 59) 14054 14801 15892
    (span_join9 (testY11 86 59) 14054 14418 14801
    (span_checked9 (testY11 86 59) 14054 364 proof11_86item130)
    (span_checked9 (testY11 86 59) 14418 383 proof11_86item131))
    (span_join9 (testY11 86 59) 14801 15170 15892
    (span_checked9 (testY11 86 59) 14801 369 proof11_86item132)
    (span_join9 (testY11 86 59) 15170 15516 15892
    (span_checked9 (testY11 86 59) 15170 346 proof11_86item133)
    (span_checked9 (testY11 86 59) 15516 376 proof11_86item134))))
    (span_join9 (testY11 86 59) 15892 29992 40926
    (span_join9 (testY11 86 59) 15892 20392 29992
    (span_checked9 (testY11 86 59) 15892 4500 proof11_86item135)
    (span_join9 (testY11 86 59) 20392 25192 29992
    (span_checked9 (testY11 86 59) 20392 4800 proof11_86item136)
    (span_checked9 (testY11 86 59) 25192 4800 proof11_86item137)))
    (span_join9 (testY11 86 59) 29992 34792 40926
    (span_checked9 (testY11 86 59) 29992 4800 proof11_86item138)
    (span_join9 (testY11 86 59) 34792 39592 40926
    (span_checked9 (testY11 86 59) 34792 4800 proof11_86item139)
    (span_checked9 (testY11 86 59) 39592 1334 proof11_86item140)))))))))
    (span_join9 (testX11 86) 29 34 176
    (span_checked9 (testX11 86) 29 5 proof11_86item141)
    (span_join9 (testX11 86) 34 74 176
    (span_checked9 (testX11 86) 34 40 proof11_86item142)
    (span_checked9 (testX11 86) 74 102 proof11_86item143))))

theorem low11Level87 : Span9 layer11 87 88 :=
  spanLayer11 87 178 (by decide +kernel)
  (span_join9 (testX11 87) 0 62 178
    (span_checked9 (testX11 87) 0 62 proof11_87item0)
    (span_checked9 (testX11 87) 62 116 proof11_87item1))

theorem low11Level88 : Span9 layer11 88 89 :=
  spanLayer11 88 181 (by decide +kernel)
  (span_join9 (testX11 88) 0 29 181
    (span_checked9 (testX11 88) 0 29 proof11_87item2)
    (span_join9 (testX11 88) 29 30 181
    (spanXofY11 88 29 61 1674 8367 (by decide +kernel)
  (span_join9 (testY11 88 61) 1674 5478 10041
    (span_checked9 (testY11 88 61) 1674 3804 proof11_87item3)
    (span_checked9 (testY11 88 61) 5478 4563 proof11_87item4)))
    (span_checked9 (testX11 88) 30 151 proof11_87item5)))

theorem low11Level89 : Span9 layer11 89 90 :=
  spanLayer11 89 183 (by decide +kernel)
  (span_join9 (testX11 89) 0 30 183
    (span_join9 (testX11 89) 0 29 30
    (span_checked9 (testX11 89) 0 29 proof11_87item6)
    (spanXofY11 89 29 61 10461 52287 (by decide +kernel)
  (span_join9 (testY11 89 61) 10461 18156 62748
    (span_join9 (testY11 89 61) 10461 12810 18156
    (span_join9 (testY11 89 61) 10461 10940 12810
    (span_join9 (testY11 89 61) 10461 10465 10940
    (span_join9 (testY11 89 61) 10461 10464 10465
    (span_checked9 (testY11 89 61) 10461 3 proof11_87item7)
    (spanYofT11 89 61 10464 20929 42140642 84261231 (by decide +kernel)
  (combineRun11 89 61 20929 42140642 84261231 44 (by decide)
   (combineRun11 89 61 20929 42140642 42130615 43 (by decide)
   (combineRun11 89 61 20929 42140642 21065307 42 (by decide)
   (combineRun11 89 61 20929 42140642 10532653 41 (by decide)
   (combineRun11 89 61 20929 42140642 5266326 40 (by decide)
   (combineRun11 89 61 20929 42140642 2633163 39 (by decide)
   (combineRun11 89 61 20929 42140642 1316581 38 (by decide)
   (combineRun11 89 61 20929 42140642 658290 37 (by decide)
   (combineRun11 89 61 20929 42140642 329145 36 (by decide)
   (combineRun11 89 61 20929 42140642 164572 35 (by decide)
   (combineRun11 89 61 20929 42140642 82286 34 (by decide)
   (combineRun11 89 61 20929 42140642 41143 33 (by decide)
   (combineRun11 89 61 20929 42140642 20571 32 (by decide)
   (combineRun11 89 61 20929 42140642 10285 31 (by decide)
   proof11_87item8
   proof11_87item9)
   (combineRun11 89 61 20929 42150927 10286 31 (by decide)
   proof11_87item10
   proof11_87item11))
   (combineRun11 89 61 20929 42161213 20572 32 (by decide)
   (combineRun11 89 61 20929 42161213 10286 31 (by decide)
   proof11_87item12
   proof11_87item13)
   (combineRun11 89 61 20929 42171499 10286 31 (by decide)
   proof11_87item14
   proof11_87item15)))
   (combineRun11 89 61 20929 42181785 41143 33 (by decide)
   (combineRun11 89 61 20929 42181785 20571 32 (by decide)
   (combineRun11 89 61 20929 42181785 10285 31 (by decide)
   proof11_87item16
   proof11_87item17)
   (combineRun11 89 61 20929 42192070 10286 31 (by decide)
   proof11_87item18
   proof11_87item19))
   (combineRun11 89 61 20929 42202356 20572 32 (by decide)
   proof11_87item20
   proof11_87item21)))
   (combineRun11 89 61 20929 42222928 82286 34 (by decide)
   (combineRun11 89 61 20929 42222928 41143 33 (by decide)
   (combineRun11 89 61 20929 42222928 20571 32 (by decide)
   proof11_87item22
   proof11_87item23)
   proof11_87item24)
   (combineRun11 89 61 20929 42264071 41143 33 (by decide)
   proof11_87item25
   proof11_87item26)))
   (combineRun11 89 61 20929 42305214 164573 35 (by decide)
   (combineRun11 89 61 20929 42305214 82286 34 (by decide)
   proof11_87item27
   proof11_87item28)
   proof11_87item29))
   (combineRun11 89 61 20929 42469787 329145 36 (by decide)
   proof11_87item30
   proof11_87item31))
   proof11_87item32)
   proof11_87item33)
   proof11_87item34)
   proof11_87item35)
   proof11_87item36)
   proof11_87item37)
   proof11_87item38)))
    (span_join9 (testY11 89 61) 10465 10550 10940
    (span_checked9 (testY11 89 61) 10465 85 proof11_87item39)
    (span_join9 (testY11 89 61) 10550 10758 10940
    (span_checked9 (testY11 89 61) 10550 208 proof11_87item40)
    (span_checked9 (testY11 89 61) 10758 182 proof11_87item41))))
    (span_join9 (testY11 89 61) 10940 11598 12810
    (span_join9 (testY11 89 61) 10940 11270 11598
    (span_checked9 (testY11 89 61) 10940 330 proof11_87item42)
    (span_checked9 (testY11 89 61) 11270 328 proof11_87item43))
    (span_join9 (testY11 89 61) 11598 11964 12810
    (span_checked9 (testY11 89 61) 11598 366 proof11_87item44)
    (span_join9 (testY11 89 61) 11964 12390 12810
    (span_checked9 (testY11 89 61) 11964 426 proof11_87item45)
    (span_checked9 (testY11 89 61) 12390 420 proof11_87item46)))))
    (span_join9 (testY11 89 61) 12810 15170 18156
    (span_join9 (testY11 89 61) 12810 13718 15170
    (span_join9 (testY11 89 61) 12810 13278 13718
    (span_checked9 (testY11 89 61) 12810 468 proof11_87item47)
    (span_checked9 (testY11 89 61) 13278 440 proof11_87item48))
    (span_join9 (testY11 89 61) 13718 14214 15170
    (span_checked9 (testY11 89 61) 13718 496 proof11_87item49)
    (span_join9 (testY11 89 61) 14214 14730 15170
    (span_checked9 (testY11 89 61) 14214 516 proof11_87item50)
    (span_checked9 (testY11 89 61) 14730 440 proof11_87item51))))
    (span_join9 (testY11 89 61) 15170 16536 18156
    (span_join9 (testY11 89 61) 15170 15534 16536
    (span_checked9 (testY11 89 61) 15170 364 proof11_87item52)
    (span_join9 (testY11 89 61) 15534 16014 16536
    (span_checked9 (testY11 89 61) 15534 480 proof11_87item53)
    (span_checked9 (testY11 89 61) 16014 522 proof11_87item54)))
    (span_join9 (testY11 89 61) 16536 16904 18156
    (span_checked9 (testY11 89 61) 16536 368 proof11_87item55)
    (span_join9 (testY11 89 61) 16904 17491 18156
    (span_checked9 (testY11 89 61) 16904 587 proof11_87item56)
    (span_checked9 (testY11 89 61) 17491 665 proof11_87item57))))))
    (span_join9 (testY11 89 61) 18156 23114 62748
    (span_join9 (testY11 89 61) 18156 20606 23114
    (span_join9 (testY11 89 61) 18156 19130 20606
    (span_join9 (testY11 89 61) 18156 18594 19130
    (span_checked9 (testY11 89 61) 18156 438 proof11_87item58)
    (span_checked9 (testY11 89 61) 18594 536 proof11_87item59))
    (span_join9 (testY11 89 61) 19130 19604 20606
    (span_checked9 (testY11 89 61) 19130 474 proof11_87item60)
    (span_join9 (testY11 89 61) 19604 20088 20606
    (span_checked9 (testY11 89 61) 19604 484 proof11_87item61)
    (span_checked9 (testY11 89 61) 20088 518 proof11_87item62))))
    (span_join9 (testY11 89 61) 20606 21596 23114
    (span_join9 (testY11 89 61) 20606 21168 21596
    (span_checked9 (testY11 89 61) 20606 562 proof11_87item63)
    (span_checked9 (testY11 89 61) 21168 428 proof11_87item64))
    (span_join9 (testY11 89 61) 21596 22140 23114
    (span_checked9 (testY11 89 61) 21596 544 proof11_87item65)
    (span_join9 (testY11 89 61) 22140 22693 23114
    (span_checked9 (testY11 89 61) 22140 553 proof11_87item66)
    (span_checked9 (testY11 89 61) 22693 421 proof11_87item67)))))
    (span_join9 (testY11 89 61) 23114 36643 62748
    (span_join9 (testY11 89 61) 23114 24204 36643
    (span_join9 (testY11 89 61) 23114 23646 24204
    (span_checked9 (testY11 89 61) 23114 532 proof11_87item68)
    (span_checked9 (testY11 89 61) 23646 558 proof11_87item69))
    (span_join9 (testY11 89 61) 24204 27043 36643
    (span_checked9 (testY11 89 61) 24204 2839 proof11_87item70)
    (span_join9 (testY11 89 61) 27043 31843 36643
    (span_checked9 (testY11 89 61) 27043 4800 proof11_87item71)
    (span_checked9 (testY11 89 61) 31843 4800 proof11_87item72))))
    (span_join9 (testY11 89 61) 36643 51043 62748
    (span_join9 (testY11 89 61) 36643 41443 51043
    (span_checked9 (testY11 89 61) 36643 4800 proof11_87item73)
    (span_join9 (testY11 89 61) 41443 46243 51043
    (span_checked9 (testY11 89 61) 41443 4800 proof11_87item74)
    (span_checked9 (testY11 89 61) 46243 4800 proof11_87item75)))
    (span_join9 (testY11 89 61) 51043 55843 62748
    (span_checked9 (testY11 89 61) 51043 4800 proof11_87item76)
    (span_join9 (testY11 89 61) 55843 60643 62748
    (span_checked9 (testY11 89 61) 55843 4800 proof11_87item77)
    (span_checked9 (testY11 89 61) 60643 2105 proof11_87item78)))))))))
    (span_join9 (testX11 89) 30 50 183
    (span_checked9 (testX11 89) 30 20 proof11_87item79)
    (span_checked9 (testX11 89) 50 133 proof11_87item80)))

theorem low11Level90 : Span9 layer11 90 91 :=
  spanLayer11 90 185 (by decide +kernel)
  (span_join9 (testX11 90) 0 47 185
    (span_checked9 (testX11 90) 0 47 proof11_87item81)
    (span_checked9 (testX11 90) 47 138 proof11_87item82))

theorem low11Level91 : Span9 layer11 91 92 :=
  spanLayer11 91 187 (by decide +kernel)
  (span_join9 (testX11 91) 0 43 187
    (span_checked9 (testX11 91) 0 43 proof11_87item83)
    (span_join9 (testX11 91) 43 113 187
    (span_checked9 (testX11 91) 43 70 proof11_87item84)
    (span_checked9 (testX11 91) 113 74 proof11_87item85)))

theorem low11Level130 : Span9 layer11 130 131 :=
  spanLayer11 130 267 (by decide +kernel)
  (span_join9 (testX11 130) 0 44 267
    (span_join9 (testX11 130) 0 43 44
    (span_checked9 (testX11 130) 0 43 proof11_130item0)
    (spanXofY11 130 43 89 174897 874262 (by decide +kernel)
  (span_join9 (testY11 130 89) 174897 548520 1049159
    (span_join9 (testY11 130 89) 174897 298920 548520
    (span_join9 (testY11 130 89) 174897 178518 298920
    (span_join9 (testY11 130 89) 174897 174974 178518
    (span_join9 (testY11 130 89) 174897 174915 174974
    (span_join9 (testY11 130 89) 174897 174906 174915
    (span_join9 (testY11 130 89) 174897 174900 174906
    (span_checked9 (testY11 130 89) 174897 3 proof11_130item1)
    (span_join9 (testY11 130 89) 174900 174901 174906
    (spanYofT11 130 89 174900 349801 12942736673 25881278340 (by decide +kernel)
  (combineRun11 130 89 349801 12942736673 25881278340 44 (by decide)
   (combineRun11 130 89 349801 12942736673 12940639170 43 (by decide)
   (combineRun11 130 89 349801 12942736673 6470319585 42 (by decide)
   (combineRun11 130 89 349801 12942736673 3235159792 41 (by decide)
   (combineRun11 130 89 349801 12942736673 1617579896 40 (by decide)
   (combineRun11 130 89 349801 12942736673 808789948 39 (by decide)
   (combineRun11 130 89 349801 12942736673 404394974 38 (by decide)
   (combineRun11 130 89 349801 12942736673 202197487 37 (by decide)
   (combineRun11 130 89 349801 12942736673 101098743 36 (by decide)
   (combineRun11 130 89 349801 12942736673 50549371 35 (by decide)
   (combineRun11 130 89 349801 12942736673 25274685 34 (by decide)
   (combineRun11 130 89 349801 12942736673 12637342 33 (by decide)
   (combineRun11 130 89 349801 12942736673 6318671 32 (by decide)
   (combineRun11 130 89 349801 12942736673 3159335 31 (by decide)
   (combineRun11 130 89 349801 12942736673 1579667 30 (by decide)
   (combineRun11 130 89 349801 12942736673 789833 29 (by decide)
   (combineRun11 130 89 349801 12942736673 394916 28 (by decide)
   (combineRun11 130 89 349801 12942736673 197458 27 (by decide)
   (combineRun11 130 89 349801 12942736673 98729 26 (by decide)
   (combineRun11 130 89 349801 12942736673 49364 25 (by decide)
   (combineRun11 130 89 349801 12942736673 24682 24 (by decide)
   (combineRun11 130 89 349801 12942736673 12341 23 (by decide)
   proof11_130item2
   proof11_130item3)
   (combineRun11 130 89 349801 12942749014 12341 23 (by decide)
   proof11_130item4
   proof11_130item5))
   (combineRun11 130 89 349801 12942761355 24682 24 (by decide)
   (combineRun11 130 89 349801 12942761355 12341 23 (by decide)
   proof11_130item6
   proof11_130item7)
   (combineRun11 130 89 349801 12942773696 12341 23 (by decide)
   proof11_130item8
   proof11_130item9)))
   (combineRun11 130 89 349801 12942786037 49365 25 (by decide)
   (combineRun11 130 89 349801 12942786037 24682 24 (by decide)
   (combineRun11 130 89 349801 12942786037 12341 23 (by decide)
   proof11_130item10
   proof11_130item11)
   (combineRun11 130 89 349801 12942798378 12341 23 (by decide)
   proof11_130item12
   proof11_130item13))
   (combineRun11 130 89 349801 12942810719 24683 24 (by decide)
   (combineRun11 130 89 349801 12942810719 12341 23 (by decide)
   proof11_130item14
   proof11_130item15)
   (combineRun11 130 89 349801 12942823060 12342 23 (by decide)
   proof11_130item16
   proof11_130item17))))
   (combineRun11 130 89 349801 12942835402 98729 26 (by decide)
   (combineRun11 130 89 349801 12942835402 49364 25 (by decide)
   (combineRun11 130 89 349801 12942835402 24682 24 (by decide)
   (combineRun11 130 89 349801 12942835402 12341 23 (by decide)
   proof11_130item18
   proof11_130item19)
   (combineRun11 130 89 349801 12942847743 12341 23 (by decide)
   proof11_130item20
   proof11_130item21))
   (combineRun11 130 89 349801 12942860084 24682 24 (by decide)
   (combineRun11 130 89 349801 12942860084 12341 23 (by decide)
   proof11_130item22
   proof11_130item23)
   (combineRun11 130 89 349801 12942872425 12341 23 (by decide)
   proof11_130item24
   proof11_130item25)))
   (combineRun11 130 89 349801 12942884766 49365 25 (by decide)
   (combineRun11 130 89 349801 12942884766 24682 24 (by decide)
   (combineRun11 130 89 349801 12942884766 12341 23 (by decide)
   proof11_130item26
   proof11_130item27)
   (combineRun11 130 89 349801 12942897107 12341 23 (by decide)
   proof11_130item28
   proof11_130item29))
   (combineRun11 130 89 349801 12942909448 24683 24 (by decide)
   (combineRun11 130 89 349801 12942909448 12341 23 (by decide)
   proof11_130item30
   proof11_130item31)
   (combineRun11 130 89 349801 12942921789 12342 23 (by decide)
   proof11_130item32
   proof11_130item33)))))
   (combineRun11 130 89 349801 12942934131 197458 27 (by decide)
   (combineRun11 130 89 349801 12942934131 98729 26 (by decide)
   (combineRun11 130 89 349801 12942934131 49364 25 (by decide)
   (combineRun11 130 89 349801 12942934131 24682 24 (by decide)
   (combineRun11 130 89 349801 12942934131 12341 23 (by decide)
   proof11_130item34
   proof11_130item35)
   (combineRun11 130 89 349801 12942946472 12341 23 (by decide)
   proof11_130item36
   proof11_130item37))
   (combineRun11 130 89 349801 12942958813 24682 24 (by decide)
   (combineRun11 130 89 349801 12942958813 12341 23 (by decide)
   proof11_130item38
   proof11_130item39)
   (combineRun11 130 89 349801 12942971154 12341 23 (by decide)
   proof11_130item40
   proof11_130item41)))
   (combineRun11 130 89 349801 12942983495 49365 25 (by decide)
   (combineRun11 130 89 349801 12942983495 24682 24 (by decide)
   (combineRun11 130 89 349801 12942983495 12341 23 (by decide)
   proof11_130item42
   proof11_130item43)
   (combineRun11 130 89 349801 12942995836 12341 23 (by decide)
   proof11_130item44
   proof11_130item45))
   (combineRun11 130 89 349801 12943008177 24683 24 (by decide)
   (combineRun11 130 89 349801 12943008177 12341 23 (by decide)
   proof11_130item46
   proof11_130item47)
   (combineRun11 130 89 349801 12943020518 12342 23 (by decide)
   proof11_130item48
   proof11_130item49))))
   (combineRun11 130 89 349801 12943032860 98729 26 (by decide)
   (combineRun11 130 89 349801 12943032860 49364 25 (by decide)
   (combineRun11 130 89 349801 12943032860 24682 24 (by decide)
   (combineRun11 130 89 349801 12943032860 12341 23 (by decide)
   proof11_130item50
   proof11_130item51)
   (combineRun11 130 89 349801 12943045201 12341 23 (by decide)
   proof11_130item52
   proof11_130item53))
   (combineRun11 130 89 349801 12943057542 24682 24 (by decide)
   (combineRun11 130 89 349801 12943057542 12341 23 (by decide)
   proof11_130item54
   proof11_130item55)
   (combineRun11 130 89 349801 12943069883 12341 23 (by decide)
   proof11_130item56
   proof11_130item57)))
   (combineRun11 130 89 349801 12943082224 49365 25 (by decide)
   (combineRun11 130 89 349801 12943082224 24682 24 (by decide)
   (combineRun11 130 89 349801 12943082224 12341 23 (by decide)
   proof11_130item58
   proof11_130item59)
   (combineRun11 130 89 349801 12943094565 12341 23 (by decide)
   proof11_130item60
   proof11_130item61))
   (combineRun11 130 89 349801 12943106906 24683 24 (by decide)
   (combineRun11 130 89 349801 12943106906 12341 23 (by decide)
   proof11_130item62
   proof11_130item63)
   (combineRun11 130 89 349801 12943119247 12342 23 (by decide)
   proof11_130item64
   proof11_130item65))))))
   (combineRun11 130 89 349801 12943131589 394917 28 (by decide)
   (combineRun11 130 89 349801 12943131589 197458 27 (by decide)
   (combineRun11 130 89 349801 12943131589 98729 26 (by decide)
   (combineRun11 130 89 349801 12943131589 49364 25 (by decide)
   (combineRun11 130 89 349801 12943131589 24682 24 (by decide)
   (combineRun11 130 89 349801 12943131589 12341 23 (by decide)
   proof11_130item66
   proof11_130item67)
   (combineRun11 130 89 349801 12943143930 12341 23 (by decide)
   proof11_130item68
   proof11_130item69))
   (combineRun11 130 89 349801 12943156271 24682 24 (by decide)
   (combineRun11 130 89 349801 12943156271 12341 23 (by decide)
   proof11_130item70
   proof11_130item71)
   (combineRun11 130 89 349801 12943168612 12341 23 (by decide)
   proof11_130item72
   proof11_130item73)))
   (combineRun11 130 89 349801 12943180953 49365 25 (by decide)
   (combineRun11 130 89 349801 12943180953 24682 24 (by decide)
   (combineRun11 130 89 349801 12943180953 12341 23 (by decide)
   proof11_130item74
   proof11_130item75)
   (combineRun11 130 89 349801 12943193294 12341 23 (by decide)
   proof11_130item76
   proof11_130item77))
   (combineRun11 130 89 349801 12943205635 24683 24 (by decide)
   (combineRun11 130 89 349801 12943205635 12341 23 (by decide)
   proof11_130item78
   proof11_130item79)
   (combineRun11 130 89 349801 12943217976 12342 23 (by decide)
   proof11_130item80
   proof11_130item81))))
   (combineRun11 130 89 349801 12943230318 98729 26 (by decide)
   (combineRun11 130 89 349801 12943230318 49364 25 (by decide)
   (combineRun11 130 89 349801 12943230318 24682 24 (by decide)
   (combineRun11 130 89 349801 12943230318 12341 23 (by decide)
   proof11_130item82
   proof11_130item83)
   (combineRun11 130 89 349801 12943242659 12341 23 (by decide)
   proof11_130item84
   proof11_130item85))
   (combineRun11 130 89 349801 12943255000 24682 24 (by decide)
   (combineRun11 130 89 349801 12943255000 12341 23 (by decide)
   proof11_130item86
   proof11_130item87)
   (combineRun11 130 89 349801 12943267341 12341 23 (by decide)
   proof11_130item88
   proof11_130item89)))
   (combineRun11 130 89 349801 12943279682 49365 25 (by decide)
   (combineRun11 130 89 349801 12943279682 24682 24 (by decide)
   (combineRun11 130 89 349801 12943279682 12341 23 (by decide)
   proof11_130item90
   proof11_130item91)
   (combineRun11 130 89 349801 12943292023 12341 23 (by decide)
   proof11_130item92
   proof11_130item93))
   (combineRun11 130 89 349801 12943304364 24683 24 (by decide)
   (combineRun11 130 89 349801 12943304364 12341 23 (by decide)
   proof11_130item94
   proof11_130item95)
   (combineRun11 130 89 349801 12943316705 12342 23 (by decide)
   proof11_130item96
   proof11_130item97)))))
   (combineRun11 130 89 349801 12943329047 197459 27 (by decide)
   (combineRun11 130 89 349801 12943329047 98729 26 (by decide)
   (combineRun11 130 89 349801 12943329047 49364 25 (by decide)
   (combineRun11 130 89 349801 12943329047 24682 24 (by decide)
   (combineRun11 130 89 349801 12943329047 12341 23 (by decide)
   proof11_130item98
   proof11_130item99)
   (combineRun11 130 89 349801 12943341388 12341 23 (by decide)
   proof11_130item100
   proof11_130item101))
   (combineRun11 130 89 349801 12943353729 24682 24 (by decide)
   (combineRun11 130 89 349801 12943353729 12341 23 (by decide)
   proof11_130item102
   proof11_130item103)
   (combineRun11 130 89 349801 12943366070 12341 23 (by decide)
   proof11_130item104
   proof11_130item105)))
   (combineRun11 130 89 349801 12943378411 49365 25 (by decide)
   (combineRun11 130 89 349801 12943378411 24682 24 (by decide)
   (combineRun11 130 89 349801 12943378411 12341 23 (by decide)
   proof11_130item106
   proof11_130item107)
   (combineRun11 130 89 349801 12943390752 12341 23 (by decide)
   proof11_130item108
   proof11_130item109))
   (combineRun11 130 89 349801 12943403093 24683 24 (by decide)
   (combineRun11 130 89 349801 12943403093 12341 23 (by decide)
   proof11_130item110
   proof11_130item111)
   (combineRun11 130 89 349801 12943415434 12342 23 (by decide)
   proof11_130item112
   proof11_130item113))))
   (combineRun11 130 89 349801 12943427776 98730 26 (by decide)
   (combineRun11 130 89 349801 12943427776 49365 25 (by decide)
   (combineRun11 130 89 349801 12943427776 24682 24 (by decide)
   (combineRun11 130 89 349801 12943427776 12341 23 (by decide)
   proof11_130item114
   proof11_130item115)
   (combineRun11 130 89 349801 12943440117 12341 23 (by decide)
   proof11_130item116
   proof11_130item117))
   (combineRun11 130 89 349801 12943452458 24683 24 (by decide)
   (combineRun11 130 89 349801 12943452458 12341 23 (by decide)
   proof11_130item118
   proof11_130item119)
   (combineRun11 130 89 349801 12943464799 12342 23 (by decide)
   proof11_130item120
   proof11_130item121)))
   (combineRun11 130 89 349801 12943477141 49365 25 (by decide)
   (combineRun11 130 89 349801 12943477141 24682 24 (by decide)
   (combineRun11 130 89 349801 12943477141 12341 23 (by decide)
   proof11_130item122
   proof11_130item123)
   (combineRun11 130 89 349801 12943489482 12341 23 (by decide)
   proof11_130item124
   proof11_130item125))
   (combineRun11 130 89 349801 12943501823 24683 24 (by decide)
   (combineRun11 130 89 349801 12943501823 12341 23 (by decide)
   proof11_130item126
   proof11_130item127)
   (combineRun11 130 89 349801 12943514164 12342 23 (by decide)
   proof11_130item128
   proof11_130item129)))))))
   (combineRun11 130 89 349801 12943526506 789834 29 (by decide)
   (combineRun11 130 89 349801 12943526506 394917 28 (by decide)
   (combineRun11 130 89 349801 12943526506 197458 27 (by decide)
   (combineRun11 130 89 349801 12943526506 98729 26 (by decide)
   (combineRun11 130 89 349801 12943526506 49364 25 (by decide)
   (combineRun11 130 89 349801 12943526506 24682 24 (by decide)
   (combineRun11 130 89 349801 12943526506 12341 23 (by decide)
   proof11_130item130
   proof11_130item131)
   (combineRun11 130 89 349801 12943538847 12341 23 (by decide)
   proof11_130item132
   proof11_130item133))
   (combineRun11 130 89 349801 12943551188 24682 24 (by decide)
   (combineRun11 130 89 349801 12943551188 12341 23 (by decide)
   proof11_130item134
   proof11_130item135)
   (combineRun11 130 89 349801 12943563529 12341 23 (by decide)
   proof11_130item136
   proof11_130item137)))
   (combineRun11 130 89 349801 12943575870 49365 25 (by decide)
   (combineRun11 130 89 349801 12943575870 24682 24 (by decide)
   (combineRun11 130 89 349801 12943575870 12341 23 (by decide)
   proof11_130item138
   proof11_130item139)
   (combineRun11 130 89 349801 12943588211 12341 23 (by decide)
   proof11_130item140
   proof11_130item141))
   (combineRun11 130 89 349801 12943600552 24683 24 (by decide)
   (combineRun11 130 89 349801 12943600552 12341 23 (by decide)
   proof11_130item142
   proof11_130item143)
   (combineRun11 130 89 349801 12943612893 12342 23 (by decide)
   proof11_130item144
   proof11_130item145))))
   (combineRun11 130 89 349801 12943625235 98729 26 (by decide)
   (combineRun11 130 89 349801 12943625235 49364 25 (by decide)
   (combineRun11 130 89 349801 12943625235 24682 24 (by decide)
   (combineRun11 130 89 349801 12943625235 12341 23 (by decide)
   proof11_130item146
   proof11_130item147)
   (combineRun11 130 89 349801 12943637576 12341 23 (by decide)
   proof11_130item148
   proof11_130item149))
   (combineRun11 130 89 349801 12943649917 24682 24 (by decide)
   (combineRun11 130 89 349801 12943649917 12341 23 (by decide)
   proof11_130item150
   proof11_130item151)
   (combineRun11 130 89 349801 12943662258 12341 23 (by decide)
   proof11_130item152
   proof11_130item153)))
   (combineRun11 130 89 349801 12943674599 49365 25 (by decide)
   (combineRun11 130 89 349801 12943674599 24682 24 (by decide)
   (combineRun11 130 89 349801 12943674599 12341 23 (by decide)
   proof11_130item154
   proof11_130item155)
   proof11_130item156)
   (combineRun11 130 89 349801 12943699281 24683 24 (by decide)
   proof11_130item157
   proof11_130item158))))
   (combineRun11 130 89 349801 12943723964 197459 27 (by decide)
   (combineRun11 130 89 349801 12943723964 98729 26 (by decide)
   (combineRun11 130 89 349801 12943723964 49364 25 (by decide)
   (combineRun11 130 89 349801 12943723964 24682 24 (by decide)
   proof11_130item159
   proof11_130item160)
   (combineRun11 130 89 349801 12943748646 24682 24 (by decide)
   proof11_130item161
   proof11_130item162))
   (combineRun11 130 89 349801 12943773328 49365 25 (by decide)
   (combineRun11 130 89 349801 12943773328 24682 24 (by decide)
   proof11_130item163
   proof11_130item164)
   (combineRun11 130 89 349801 12943798010 24683 24 (by decide)
   proof11_130item165
   proof11_130item166)))
   (combineRun11 130 89 349801 12943822693 98730 26 (by decide)
   (combineRun11 130 89 349801 12943822693 49365 25 (by decide)
   (combineRun11 130 89 349801 12943822693 24682 24 (by decide)
   proof11_130item167
   proof11_130item168)
   (combineRun11 130 89 349801 12943847375 24683 24 (by decide)
   proof11_130item169
   proof11_130item170))
   (combineRun11 130 89 349801 12943872058 49365 25 (by decide)
   (combineRun11 130 89 349801 12943872058 24682 24 (by decide)
   proof11_130item171
   proof11_130item172)
   (combineRun11 130 89 349801 12943896740 24683 24 (by decide)
   proof11_130item173
   proof11_130item174)))))
   (combineRun11 130 89 349801 12943921423 394917 28 (by decide)
   (combineRun11 130 89 349801 12943921423 197458 27 (by decide)
   (combineRun11 130 89 349801 12943921423 98729 26 (by decide)
   (combineRun11 130 89 349801 12943921423 49364 25 (by decide)
   (combineRun11 130 89 349801 12943921423 24682 24 (by decide)
   proof11_130item175
   proof11_130item176)
   (combineRun11 130 89 349801 12943946105 24682 24 (by decide)
   proof11_130item177
   proof11_130item178))
   (combineRun11 130 89 349801 12943970787 49365 25 (by decide)
   (combineRun11 130 89 349801 12943970787 24682 24 (by decide)
   proof11_130item179
   proof11_130item180)
   (combineRun11 130 89 349801 12943995469 24683 24 (by decide)
   proof11_130item181
   proof11_130item182)))
   (combineRun11 130 89 349801 12944020152 98729 26 (by decide)
   (combineRun11 130 89 349801 12944020152 49364 25 (by decide)
   (combineRun11 130 89 349801 12944020152 24682 24 (by decide)
   proof11_130item183
   proof11_130item184)
   (combineRun11 130 89 349801 12944044834 24682 24 (by decide)
   proof11_130item185
   proof11_130item186))
   (combineRun11 130 89 349801 12944069516 49365 25 (by decide)
   (combineRun11 130 89 349801 12944069516 24682 24 (by decide)
   proof11_130item187
   proof11_130item188)
   (combineRun11 130 89 349801 12944094198 24683 24 (by decide)
   proof11_130item189
   proof11_130item190))))
   (combineRun11 130 89 349801 12944118881 197459 27 (by decide)
   (combineRun11 130 89 349801 12944118881 98729 26 (by decide)
   (combineRun11 130 89 349801 12944118881 49364 25 (by decide)
   (combineRun11 130 89 349801 12944118881 24682 24 (by decide)
   proof11_130item191
   proof11_130item192)
   (combineRun11 130 89 349801 12944143563 24682 24 (by decide)
   proof11_130item193
   proof11_130item194))
   (combineRun11 130 89 349801 12944168245 49365 25 (by decide)
   (combineRun11 130 89 349801 12944168245 24682 24 (by decide)
   proof11_130item195
   proof11_130item196)
   (combineRun11 130 89 349801 12944192927 24683 24 (by decide)
   proof11_130item197
   proof11_130item198)))
   (combineRun11 130 89 349801 12944217610 98730 26 (by decide)
   (combineRun11 130 89 349801 12944217610 49365 25 (by decide)
   (combineRun11 130 89 349801 12944217610 24682 24 (by decide)
   proof11_130item199
   proof11_130item200)
   (combineRun11 130 89 349801 12944242292 24683 24 (by decide)
   proof11_130item201
   proof11_130item202))
   (combineRun11 130 89 349801 12944266975 49365 25 (by decide)
   (combineRun11 130 89 349801 12944266975 24682 24 (by decide)
   proof11_130item203
   proof11_130item204)
   proof11_130item205))))))
   (combineRun11 130 89 349801 12944316340 1579668 30 (by decide)
   (combineRun11 130 89 349801 12944316340 789834 29 (by decide)
   (combineRun11 130 89 349801 12944316340 394917 28 (by decide)
   (combineRun11 130 89 349801 12944316340 197458 27 (by decide)
   (combineRun11 130 89 349801 12944316340 98729 26 (by decide)
   (combineRun11 130 89 349801 12944316340 49364 25 (by decide)
   proof11_130item206
   proof11_130item207)
   (combineRun11 130 89 349801 12944365704 49365 25 (by decide)
   proof11_130item208
   proof11_130item209))
   (combineRun11 130 89 349801 12944415069 98729 26 (by decide)
   (combineRun11 130 89 349801 12944415069 49364 25 (by decide)
   proof11_130item210
   proof11_130item211)
   (combineRun11 130 89 349801 12944464433 49365 25 (by decide)
   proof11_130item212
   proof11_130item213)))
   (combineRun11 130 89 349801 12944513798 197459 27 (by decide)
   (combineRun11 130 89 349801 12944513798 98729 26 (by decide)
   (combineRun11 130 89 349801 12944513798 49364 25 (by decide)
   proof11_130item214
   proof11_130item215)
   (combineRun11 130 89 349801 12944563162 49365 25 (by decide)
   proof11_130item216
   proof11_130item217))
   (combineRun11 130 89 349801 12944612527 98730 26 (by decide)
   (combineRun11 130 89 349801 12944612527 49365 25 (by decide)
   proof11_130item218
   proof11_130item219)
   (combineRun11 130 89 349801 12944661892 49365 25 (by decide)
   proof11_130item220
   proof11_130item221))))
   (combineRun11 130 89 349801 12944711257 394917 28 (by decide)
   (combineRun11 130 89 349801 12944711257 197458 27 (by decide)
   (combineRun11 130 89 349801 12944711257 98729 26 (by decide)
   (combineRun11 130 89 349801 12944711257 49364 25 (by decide)
   proof11_130item222
   proof11_130item223)
   (combineRun11 130 89 349801 12944760621 49365 25 (by decide)
   proof11_130item224
   proof11_130item225))
   (combineRun11 130 89 349801 12944809986 98729 26 (by decide)
   (combineRun11 130 89 349801 12944809986 49364 25 (by decide)
   proof11_130item226
   proof11_130item227)
   (combineRun11 130 89 349801 12944859350 49365 25 (by decide)
   proof11_130item228
   proof11_130item229)))
   (combineRun11 130 89 349801 12944908715 197459 27 (by decide)
   (combineRun11 130 89 349801 12944908715 98729 26 (by decide)
   (combineRun11 130 89 349801 12944908715 49364 25 (by decide)
   proof11_130item230
   proof11_130item231)
   (combineRun11 130 89 349801 12944958079 49365 25 (by decide)
   proof11_130item232
   proof11_130item233))
   (combineRun11 130 89 349801 12945007444 98730 26 (by decide)
   (combineRun11 130 89 349801 12945007444 49365 25 (by decide)
   proof11_130item234
   proof11_130item235)
   (combineRun11 130 89 349801 12945056809 49365 25 (by decide)
   proof11_130item236
   proof11_130item237)))))
   (combineRun11 130 89 349801 12945106174 789834 29 (by decide)
   (combineRun11 130 89 349801 12945106174 394917 28 (by decide)
   (combineRun11 130 89 349801 12945106174 197458 27 (by decide)
   (combineRun11 130 89 349801 12945106174 98729 26 (by decide)
   proof11_130item238
   proof11_130item239)
   (combineRun11 130 89 349801 12945204903 98729 26 (by decide)
   proof11_130item240
   proof11_130item241))
   (combineRun11 130 89 349801 12945303632 197459 27 (by decide)
   (combineRun11 130 89 349801 12945303632 98729 26 (by decide)
   proof11_130item242
   proof11_130item243)
   (combineRun11 130 89 349801 12945402361 98730 26 (by decide)
   proof11_130item244
   proof11_130item245)))
   (combineRun11 130 89 349801 12945501091 394917 28 (by decide)
   (combineRun11 130 89 349801 12945501091 197458 27 (by decide)
   (combineRun11 130 89 349801 12945501091 98729 26 (by decide)
   proof11_130item246
   proof11_130item247)
   (combineRun11 130 89 349801 12945599820 98729 26 (by decide)
   proof11_130item248
   proof11_130item249))
   (combineRun11 130 89 349801 12945698549 197459 27 (by decide)
   (combineRun11 130 89 349801 12945698549 98729 26 (by decide)
   proof11_130item250
   proof11_130item251)
   (combineRun11 130 89 349801 12945797278 98730 26 (by decide)
   proof11_130item252
   proof11_130item253))))))
   (combineRun11 130 89 349801 12945896008 3159336 31 (by decide)
   (combineRun11 130 89 349801 12945896008 1579668 30 (by decide)
   (combineRun11 130 89 349801 12945896008 789834 29 (by decide)
   (combineRun11 130 89 349801 12945896008 394917 28 (by decide)
   (combineRun11 130 89 349801 12945896008 197458 27 (by decide)
   (combineRun11 130 89 349801 12945896008 98729 26 (by decide)
   proof11_130item254
   proof11_130item255)
   (combineRun11 130 89 349801 12945994737 98729 26 (by decide)
   proof11_130item256
   proof11_130item257))
   (combineRun11 130 89 349801 12946093466 197459 27 (by decide)
   (combineRun11 130 89 349801 12946093466 98729 26 (by decide)
   proof11_130item258
   proof11_130item259)
   (combineRun11 130 89 349801 12946192195 98730 26 (by decide)
   proof11_130item260
   proof11_130item261)))
   (combineRun11 130 89 349801 12946290925 394917 28 (by decide)
   (combineRun11 130 89 349801 12946290925 197458 27 (by decide)
   (combineRun11 130 89 349801 12946290925 98729 26 (by decide)
   proof11_130item262
   proof11_130item263)
   proof11_130item264)
   (combineRun11 130 89 349801 12946488383 197459 27 (by decide)
   proof11_130item265
   proof11_130item266)))
   (combineRun11 130 89 349801 12946685842 789834 29 (by decide)
   (combineRun11 130 89 349801 12946685842 394917 28 (by decide)
   (combineRun11 130 89 349801 12946685842 197458 27 (by decide)
   proof11_130item267
   proof11_130item268)
   (combineRun11 130 89 349801 12946883300 197459 27 (by decide)
   proof11_130item269
   proof11_130item270))
   (combineRun11 130 89 349801 12947080759 394917 28 (by decide)
   (combineRun11 130 89 349801 12947080759 197458 27 (by decide)
   proof11_130item271
   proof11_130item272)
   (combineRun11 130 89 349801 12947278217 197459 27 (by decide)
   proof11_130item273
   proof11_130item274))))
   (combineRun11 130 89 349801 12947475676 1579668 30 (by decide)
   (combineRun11 130 89 349801 12947475676 789834 29 (by decide)
   (combineRun11 130 89 349801 12947475676 394917 28 (by decide)
   (combineRun11 130 89 349801 12947475676 197458 27 (by decide)
   proof11_130item275
   proof11_130item276)
   (combineRun11 130 89 349801 12947673134 197459 27 (by decide)
   proof11_130item277
   proof11_130item278))
   (combineRun11 130 89 349801 12947870593 394917 28 (by decide)
   (combineRun11 130 89 349801 12947870593 197458 27 (by decide)
   proof11_130item279
   proof11_130item280)
   (combineRun11 130 89 349801 12948068051 197459 27 (by decide)
   proof11_130item281
   proof11_130item282)))
   (combineRun11 130 89 349801 12948265510 789834 29 (by decide)
   (combineRun11 130 89 349801 12948265510 394917 28 (by decide)
   proof11_130item283
   proof11_130item284)
   (combineRun11 130 89 349801 12948660427 394917 28 (by decide)
   proof11_130item285
   proof11_130item286)))))
   (combineRun11 130 89 349801 12949055344 6318671 32 (by decide)
   (combineRun11 130 89 349801 12949055344 3159335 31 (by decide)
   (combineRun11 130 89 349801 12949055344 1579667 30 (by decide)
   (combineRun11 130 89 349801 12949055344 789833 29 (by decide)
   (combineRun11 130 89 349801 12949055344 394916 28 (by decide)
   proof11_130item287
   proof11_130item288)
   (combineRun11 130 89 349801 12949450260 394917 28 (by decide)
   proof11_130item289
   proof11_130item290))
   (combineRun11 130 89 349801 12949845177 789834 29 (by decide)
   (combineRun11 130 89 349801 12949845177 394917 28 (by decide)
   proof11_130item291
   proof11_130item292)
   (combineRun11 130 89 349801 12950240094 394917 28 (by decide)
   proof11_130item293
   proof11_130item294)))
   (combineRun11 130 89 349801 12950635011 1579668 30 (by decide)
   (combineRun11 130 89 349801 12950635011 789834 29 (by decide)
   (combineRun11 130 89 349801 12950635011 394917 28 (by decide)
   proof11_130item295
   proof11_130item296)
   proof11_130item297)
   (combineRun11 130 89 349801 12951424845 789834 29 (by decide)
   proof11_130item298
   proof11_130item299)))
   (combineRun11 130 89 349801 12952214679 3159336 31 (by decide)
   (combineRun11 130 89 349801 12952214679 1579668 30 (by decide)
   (combineRun11 130 89 349801 12952214679 789834 29 (by decide)
   proof11_130item300
   proof11_130item301)
   (combineRun11 130 89 349801 12953004513 789834 29 (by decide)
   proof11_130item302
   proof11_130item303))
   (combineRun11 130 89 349801 12953794347 1579668 30 (by decide)
   (combineRun11 130 89 349801 12953794347 789834 29 (by decide)
   proof11_130item304
   proof11_130item305)
   (combineRun11 130 89 349801 12954584181 789834 29 (by decide)
   proof11_130item306
   proof11_130item307)))))
   (combineRun11 130 89 349801 12955374015 12637343 33 (by decide)
   (combineRun11 130 89 349801 12955374015 6318671 32 (by decide)
   (combineRun11 130 89 349801 12955374015 3159335 31 (by decide)
   (combineRun11 130 89 349801 12955374015 1579667 30 (by decide)
   proof11_130item308
   proof11_130item309)
   (combineRun11 130 89 349801 12956953682 1579668 30 (by decide)
   proof11_130item310
   proof11_130item311))
   (combineRun11 130 89 349801 12958533350 3159336 31 (by decide)
   (combineRun11 130 89 349801 12958533350 1579668 30 (by decide)
   proof11_130item312
   proof11_130item313)
   (combineRun11 130 89 349801 12960113018 1579668 30 (by decide)
   proof11_130item314
   proof11_130item315)))
   (combineRun11 130 89 349801 12961692686 6318672 32 (by decide)
   (combineRun11 130 89 349801 12961692686 3159336 31 (by decide)
   proof11_130item316
   proof11_130item317)
   (combineRun11 130 89 349801 12964852022 3159336 31 (by decide)
   proof11_130item318
   proof11_130item319))))
   (combineRun11 130 89 349801 12968011358 25274686 34 (by decide)
   (combineRun11 130 89 349801 12968011358 12637343 33 (by decide)
   (combineRun11 130 89 349801 12968011358 6318671 32 (by decide)
   (combineRun11 130 89 349801 12968011358 3159335 31 (by decide)
   proof11_130item320
   proof11_130item321)
   proof11_130item322)
   (combineRun11 130 89 349801 12974330029 6318672 32 (by decide)
   proof11_130item323
   proof11_130item324))
   (combineRun11 130 89 349801 12980648701 12637343 33 (by decide)
   proof11_130item325
   proof11_130item326)))
   (combineRun11 130 89 349801 12993286044 50549372 35 (by decide)
   (combineRun11 130 89 349801 12993286044 25274686 34 (by decide)
   (combineRun11 130 89 349801 12993286044 12637343 33 (by decide)
   proof11_130item327
   proof11_130item328)
   proof11_130item329)
   proof11_130item330))
   (combineRun11 130 89 349801 13043835416 101098744 36 (by decide)
   (combineRun11 130 89 349801 13043835416 50549372 35 (by decide)
   proof11_130item331
   proof11_130item332)
   proof11_130item333))
   proof11_130item334)
   proof11_130item335)
   proof11_130item336)
   proof11_130item337)
   proof11_130item338)
   proof11_130item339)
   proof11_130item340))
    (span_checked9 (testY11 130 89) 174901 5 proof11_130item341)))
    (span_join9 (testY11 130 89) 174906 174907 174915
    (spanYofT11 130 89 174906 349813 4456724068 8912003621 (by decide +kernel)
  (combineRun11 130 89 349813 4456724068 8912003621 44 (by decide)
   (combineRun11 130 89 349813 4456724068 4456001810 43 (by decide)
   (combineRun11 130 89 349813 4456724068 2228000905 42 (by decide)
   (combineRun11 130 89 349813 4456724068 1114000452 41 (by decide)
   (combineRun11 130 89 349813 4456724068 557000226 40 (by decide)
   (combineRun11 130 89 349813 4456724068 278500113 39 (by decide)
   (combineRun11 130 89 349813 4456724068 139250056 38 (by decide)
   (combineRun11 130 89 349813 4456724068 69625028 37 (by decide)
   (combineRun11 130 89 349813 4456724068 34812514 36 (by decide)
   (combineRun11 130 89 349813 4456724068 17406257 35 (by decide)
   (combineRun11 130 89 349813 4456724068 8703128 34 (by decide)
   (combineRun11 130 89 349813 4456724068 4351564 33 (by decide)
   (combineRun11 130 89 349813 4456724068 2175782 32 (by decide)
   (combineRun11 130 89 349813 4456724068 1087891 31 (by decide)
   (combineRun11 130 89 349813 4456724068 543945 30 (by decide)
   (combineRun11 130 89 349813 4456724068 271972 29 (by decide)
   (combineRun11 130 89 349813 4456724068 135986 28 (by decide)
   (combineRun11 130 89 349813 4456724068 67993 27 (by decide)
   (combineRun11 130 89 349813 4456724068 33996 26 (by decide)
   (combineRun11 130 89 349813 4456724068 16998 25 (by decide)
   (combineRun11 130 89 349813 4456724068 8499 24 (by decide)
   proof11_130item342
   proof11_130item343)
   (combineRun11 130 89 349813 4456732567 8499 24 (by decide)
   proof11_130item344
   proof11_130item345))
   (combineRun11 130 89 349813 4456741066 16998 25 (by decide)
   (combineRun11 130 89 349813 4456741066 8499 24 (by decide)
   proof11_130item346
   proof11_130item347)
   (combineRun11 130 89 349813 4456749565 8499 24 (by decide)
   proof11_130item348
   proof11_130item349)))
   (combineRun11 130 89 349813 4456758064 33997 26 (by decide)
   (combineRun11 130 89 349813 4456758064 16998 25 (by decide)
   (combineRun11 130 89 349813 4456758064 8499 24 (by decide)
   proof11_130item350
   proof11_130item351)
   (combineRun11 130 89 349813 4456766563 8499 24 (by decide)
   proof11_130item352
   proof11_130item353))
   (combineRun11 130 89 349813 4456775062 16999 25 (by decide)
   (combineRun11 130 89 349813 4456775062 8499 24 (by decide)
   proof11_130item354
   proof11_130item355)
   (combineRun11 130 89 349813 4456783561 8500 24 (by decide)
   proof11_130item356
   proof11_130item357))))
   (combineRun11 130 89 349813 4456792061 67993 27 (by decide)
   (combineRun11 130 89 349813 4456792061 33996 26 (by decide)
   (combineRun11 130 89 349813 4456792061 16998 25 (by decide)
   (combineRun11 130 89 349813 4456792061 8499 24 (by decide)
   proof11_130item358
   proof11_130item359)
   (combineRun11 130 89 349813 4456800560 8499 24 (by decide)
   proof11_130item360
   proof11_130item361))
   (combineRun11 130 89 349813 4456809059 16998 25 (by decide)
   (combineRun11 130 89 349813 4456809059 8499 24 (by decide)
   proof11_130item362
   proof11_130item363)
   (combineRun11 130 89 349813 4456817558 8499 24 (by decide)
   proof11_130item364
   proof11_130item365)))
   (combineRun11 130 89 349813 4456826057 33997 26 (by decide)
   (combineRun11 130 89 349813 4456826057 16998 25 (by decide)
   (combineRun11 130 89 349813 4456826057 8499 24 (by decide)
   proof11_130item366
   proof11_130item367)
   proof11_130item368)
   (combineRun11 130 89 349813 4456843055 16999 25 (by decide)
   proof11_130item369
   proof11_130item370))))
   (combineRun11 130 89 349813 4456860054 135986 28 (by decide)
   (combineRun11 130 89 349813 4456860054 67993 27 (by decide)
   (combineRun11 130 89 349813 4456860054 33996 26 (by decide)
   (combineRun11 130 89 349813 4456860054 16998 25 (by decide)
   proof11_130item371
   proof11_130item372)
   (combineRun11 130 89 349813 4456877052 16998 25 (by decide)
   proof11_130item373
   proof11_130item374))
   (combineRun11 130 89 349813 4456894050 33997 26 (by decide)
   (combineRun11 130 89 349813 4456894050 16998 25 (by decide)
   proof11_130item375
   proof11_130item376)
   proof11_130item377))
   (combineRun11 130 89 349813 4456928047 67993 27 (by decide)
   (combineRun11 130 89 349813 4456928047 33996 26 (by decide)
   proof11_130item378
   proof11_130item379)
   (combineRun11 130 89 349813 4456962043 33997 26 (by decide)
   proof11_130item380
   proof11_130item381))))
   (combineRun11 130 89 349813 4456996040 271973 29 (by decide)
   (combineRun11 130 89 349813 4456996040 135986 28 (by decide)
   (combineRun11 130 89 349813 4456996040 67993 27 (by decide)
   (combineRun11 130 89 349813 4456996040 33996 26 (by decide)
   proof11_130item382
   proof11_130item383)
   proof11_130item384)
   (combineRun11 130 89 349813 4457064033 67993 27 (by decide)
   proof11_130item385
   proof11_130item386))
   (combineRun11 130 89 349813 4457132026 135987 28 (by decide)
   (combineRun11 130 89 349813 4457132026 67993 27 (by decide)
   proof11_130item387
   proof11_130item388)
   proof11_130item389)))
   (combineRun11 130 89 349813 4457268013 543946 30 (by decide)
   (combineRun11 130 89 349813 4457268013 271973 29 (by decide)
   (combineRun11 130 89 349813 4457268013 135986 28 (by decide)
   proof11_130item390
   proof11_130item391)
   proof11_130item392)
   (combineRun11 130 89 349813 4457539986 271973 29 (by decide)
   proof11_130item393
   proof11_130item394)))
   (combineRun11 130 89 349813 4457811959 1087891 31 (by decide)
   (combineRun11 130 89 349813 4457811959 543945 30 (by decide)
   proof11_130item395
   proof11_130item396)
   proof11_130item397))
   (combineRun11 130 89 349813 4458899850 2175782 32 (by decide)
   proof11_130item398
   proof11_130item399))
   proof11_130item400)
   proof11_130item401)
   proof11_130item402)
   proof11_130item403)
   proof11_130item404)
   proof11_130item405)
   proof11_130item406)
   proof11_130item407)
   proof11_130item408)
   proof11_130item409)
   proof11_130item410))
    (span_join9 (testY11 130 89) 174907 174914 174915
    (span_checked9 (testY11 130 89) 174907 7 proof11_130item411)
    (spanYofT11 130 89 174914 349829 2378008842 4755246924 (by decide +kernel)
  (combineRun11 130 89 349829 2378008842 4755246924 44 (by decide)
   (combineRun11 130 89 349829 2378008842 2377623462 43 (by decide)
   (combineRun11 130 89 349829 2378008842 1188811731 42 (by decide)
   (combineRun11 130 89 349829 2378008842 594405865 41 (by decide)
   (combineRun11 130 89 349829 2378008842 297202932 40 (by decide)
   (combineRun11 130 89 349829 2378008842 148601466 39 (by decide)
   (combineRun11 130 89 349829 2378008842 74300733 38 (by decide)
   (combineRun11 130 89 349829 2378008842 37150366 37 (by decide)
   (combineRun11 130 89 349829 2378008842 18575183 36 (by decide)
   (combineRun11 130 89 349829 2378008842 9287591 35 (by decide)
   (combineRun11 130 89 349829 2378008842 4643795 34 (by decide)
   (combineRun11 130 89 349829 2378008842 2321897 33 (by decide)
   (combineRun11 130 89 349829 2378008842 1160948 32 (by decide)
   (combineRun11 130 89 349829 2378008842 580474 31 (by decide)
   (combineRun11 130 89 349829 2378008842 290237 30 (by decide)
   (combineRun11 130 89 349829 2378008842 145118 29 (by decide)
   (combineRun11 130 89 349829 2378008842 72559 28 (by decide)
   (combineRun11 130 89 349829 2378008842 36279 27 (by decide)
   (combineRun11 130 89 349829 2378008842 18139 26 (by decide)
   (combineRun11 130 89 349829 2378008842 9069 25 (by decide)
   proof11_130item412
   proof11_130item413)
   (combineRun11 130 89 349829 2378017911 9070 25 (by decide)
   proof11_130item414
   proof11_130item415))
   (combineRun11 130 89 349829 2378026981 18140 26 (by decide)
   proof11_130item416
   proof11_130item417))
   (combineRun11 130 89 349829 2378045121 36280 27 (by decide)
   proof11_130item418
   proof11_130item419))
   proof11_130item420)
   proof11_130item421)
   proof11_130item422)
   proof11_130item423)
   proof11_130item424)
   proof11_130item425)
   proof11_130item426)
   proof11_130item427)
   proof11_130item428)
   proof11_130item429)
   proof11_130item430)
   proof11_130item431)
   proof11_130item432)
   proof11_130item433)
   proof11_130item434)
   proof11_130item435)))))
    (span_join9 (testY11 130 89) 174915 174920 174974
    (span_join9 (testY11 130 89) 174915 174918 174920
    (span_checked9 (testY11 130 89) 174915 3 proof11_130item436)
    (span_join9 (testY11 130 89) 174918 174919 174920
    (spanYofT11 130 89 174918 349837 1928331374 3856037736 (by decide +kernel)
  (combineRun11 130 89 349837 1928331374 3856037736 44 (by decide)
   (combineRun11 130 89 349837 1928331374 1928018868 43 (by decide)
   (combineRun11 130 89 349837 1928331374 964009434 42 (by decide)
   (combineRun11 130 89 349837 1928331374 482004717 41 (by decide)
   (combineRun11 130 89 349837 1928331374 241002358 40 (by decide)
   (combineRun11 130 89 349837 1928331374 120501179 39 (by decide)
   (combineRun11 130 89 349837 1928331374 60250589 38 (by decide)
   (combineRun11 130 89 349837 1928331374 30125294 37 (by decide)
   (combineRun11 130 89 349837 1928331374 15062647 36 (by decide)
   (combineRun11 130 89 349837 1928331374 7531323 35 (by decide)
   (combineRun11 130 89 349837 1928331374 3765661 34 (by decide)
   (combineRun11 130 89 349837 1928331374 1882830 33 (by decide)
   (combineRun11 130 89 349837 1928331374 941415 32 (by decide)
   (combineRun11 130 89 349837 1928331374 470707 31 (by decide)
   (combineRun11 130 89 349837 1928331374 235353 30 (by decide)
   (combineRun11 130 89 349837 1928331374 117676 29 (by decide)
   (combineRun11 130 89 349837 1928331374 58838 28 (by decide)
   (combineRun11 130 89 349837 1928331374 29419 27 (by decide)
   (combineRun11 130 89 349837 1928331374 14709 26 (by decide)
   (combineRun11 130 89 349837 1928331374 7354 25 (by decide)
   proof11_130item437
   proof11_130item438)
   (combineRun11 130 89 349837 1928338728 7355 25 (by decide)
   proof11_130item439
   proof11_130item440))
   (combineRun11 130 89 349837 1928346083 14710 26 (by decide)
   (combineRun11 130 89 349837 1928346083 7355 25 (by decide)
   proof11_130item441
   proof11_130item442)
   proof11_130item443))
   (combineRun11 130 89 349837 1928360793 29419 27 (by decide)
   (combineRun11 130 89 349837 1928360793 14709 26 (by decide)
   proof11_130item444
   proof11_130item445)
   proof11_130item446))
   (combineRun11 130 89 349837 1928390212 58838 28 (by decide)
   proof11_130item447
   proof11_130item448))
   proof11_130item449)
   proof11_130item450)
   proof11_130item451)
   proof11_130item452)
   proof11_130item453)
   proof11_130item454)
   proof11_130item455)
   proof11_130item456)
   proof11_130item457)
   proof11_130item458)
   proof11_130item459)
   proof11_130item460)
   proof11_130item461)
   proof11_130item462)
   proof11_130item463))
    (span_checked9 (testY11 130 89) 174919 1 proof11_130item464)))
    (span_join9 (testY11 130 89) 174920 174956 174974
    (span_join9 (testY11 130 89) 174920 174921 174956
    (spanYofT11 130 89 174920 349841 1761763803 3522956583 (by decide +kernel)
  (combineRun11 130 89 349841 1761763803 3522956583 44 (by decide)
   (combineRun11 130 89 349841 1761763803 1761478291 43 (by decide)
   (combineRun11 130 89 349841 1761763803 880739145 42 (by decide)
   (combineRun11 130 89 349841 1761763803 440369572 41 (by decide)
   (combineRun11 130 89 349841 1761763803 220184786 40 (by decide)
   (combineRun11 130 89 349841 1761763803 110092393 39 (by decide)
   (combineRun11 130 89 349841 1761763803 55046196 38 (by decide)
   (combineRun11 130 89 349841 1761763803 27523098 37 (by decide)
   (combineRun11 130 89 349841 1761763803 13761549 36 (by decide)
   (combineRun11 130 89 349841 1761763803 6880774 35 (by decide)
   (combineRun11 130 89 349841 1761763803 3440387 34 (by decide)
   (combineRun11 130 89 349841 1761763803 1720193 33 (by decide)
   (combineRun11 130 89 349841 1761763803 860096 32 (by decide)
   (combineRun11 130 89 349841 1761763803 430048 31 (by decide)
   (combineRun11 130 89 349841 1761763803 215024 30 (by decide)
   (combineRun11 130 89 349841 1761763803 107512 29 (by decide)
   (combineRun11 130 89 349841 1761763803 53756 28 (by decide)
   (combineRun11 130 89 349841 1761763803 26878 27 (by decide)
   (combineRun11 130 89 349841 1761763803 13439 26 (by decide)
   (combineRun11 130 89 349841 1761763803 6719 25 (by decide)
   proof11_130item465
   proof11_130item466)
   (combineRun11 130 89 349841 1761770522 6720 25 (by decide)
   proof11_130item467
   proof11_130item468))
   (combineRun11 130 89 349841 1761777242 13439 26 (by decide)
   proof11_130item469
   proof11_130item470))
   (combineRun11 130 89 349841 1761790681 26878 27 (by decide)
   proof11_130item471
   proof11_130item472))
   (combineRun11 130 89 349841 1761817559 53756 28 (by decide)
   proof11_130item473
   proof11_130item474))
   proof11_130item475)
   proof11_130item476)
   proof11_130item477)
   proof11_130item478)
   proof11_130item479)
   proof11_130item480)
   proof11_130item481)
   proof11_130item482)
   proof11_130item483)
   proof11_130item484)
   proof11_130item485)
   proof11_130item486)
   proof11_130item487)
   proof11_130item488)
   proof11_130item489))
    (span_checked9 (testY11 130 89) 174921 35 proof11_130item490))
    (span_join9 (testY11 130 89) 174956 174957 174974
    (spanYofT11 130 89 174956 349913 689674347 1379125157 (by decide +kernel)
  (combineRun11 130 89 349913 689674347 1379125157 44 (by decide)
   (combineRun11 130 89 349913 689674347 689562578 43 (by decide)
   (combineRun11 130 89 349913 689674347 344781289 42 (by decide)
   (combineRun11 130 89 349913 689674347 172390644 41 (by decide)
   (combineRun11 130 89 349913 689674347 86195322 40 (by decide)
   (combineRun11 130 89 349913 689674347 43097661 39 (by decide)
   (combineRun11 130 89 349913 689674347 21548830 38 (by decide)
   (combineRun11 130 89 349913 689674347 10774415 37 (by decide)
   (combineRun11 130 89 349913 689674347 5387207 36 (by decide)
   (combineRun11 130 89 349913 689674347 2693603 35 (by decide)
   (combineRun11 130 89 349913 689674347 1346801 34 (by decide)
   (combineRun11 130 89 349913 689674347 673400 33 (by decide)
   (combineRun11 130 89 349913 689674347 336700 32 (by decide)
   (combineRun11 130 89 349913 689674347 168350 31 (by decide)
   (combineRun11 130 89 349913 689674347 84175 30 (by decide)
   (combineRun11 130 89 349913 689674347 42087 29 (by decide)
   (combineRun11 130 89 349913 689674347 21043 28 (by decide)
   (combineRun11 130 89 349913 689674347 10521 27 (by decide)
   proof11_130item491
   proof11_130item492)
   proof11_130item493)
   proof11_130item494)
   proof11_130item495)
   proof11_130item496)
   proof11_130item497)
   proof11_130item498)
   proof11_130item499)
   proof11_130item500)
   proof11_130item501)
   proof11_130item502)
   proof11_130item503)
   proof11_130item504)
   proof11_130item505)
   proof11_130item506)
   proof11_130item507)
   proof11_130item508)
   proof11_130item509))
    (span_checked9 (testY11 130 89) 174957 17 proof11_130item510)))))
    (span_join9 (testY11 130 89) 174974 175530 178518
    (span_join9 (testY11 130 89) 174974 175046 175530
    (span_join9 (testY11 130 89) 174974 174975 175046
    (spanYofT11 130 89 174974 349949 528821600 1057471799 (by decide +kernel)
  (combineRun11 130 89 349949 528821600 1057471799 44 (by decide)
   (combineRun11 130 89 349949 528821600 528735899 43 (by decide)
   (combineRun11 130 89 349949 528821600 264367949 42 (by decide)
   (combineRun11 130 89 349949 528821600 132183974 41 (by decide)
   (combineRun11 130 89 349949 528821600 66091987 40 (by decide)
   (combineRun11 130 89 349949 528821600 33045993 39 (by decide)
   (combineRun11 130 89 349949 528821600 16522996 38 (by decide)
   (combineRun11 130 89 349949 528821600 8261498 37 (by decide)
   (combineRun11 130 89 349949 528821600 4130749 36 (by decide)
   (combineRun11 130 89 349949 528821600 2065374 35 (by decide)
   (combineRun11 130 89 349949 528821600 1032687 34 (by decide)
   (combineRun11 130 89 349949 528821600 516343 33 (by decide)
   (combineRun11 130 89 349949 528821600 258171 32 (by decide)
   (combineRun11 130 89 349949 528821600 129085 31 (by decide)
   (combineRun11 130 89 349949 528821600 64542 30 (by decide)
   proof11_130item511
   proof11_130item512)
   proof11_130item513)
   proof11_130item514)
   proof11_130item515)
   proof11_130item516)
   proof11_130item517)
   proof11_130item518)
   proof11_130item519)
   proof11_130item520)
   proof11_130item521)
   proof11_130item522)
   proof11_130item523)
   proof11_130item524)
   proof11_130item525)
   proof11_130item526))
    (span_join9 (testY11 130 89) 174975 175016 175046
    (span_checked9 (testY11 130 89) 174975 41 proof11_130item527)
    (span_checked9 (testY11 130 89) 175016 30 proof11_130item528)))
    (span_join9 (testY11 130 89) 175046 175140 175530
    (span_checked9 (testY11 130 89) 175046 94 proof11_130item529)
    (span_join9 (testY11 130 89) 175140 175308 175530
    (span_checked9 (testY11 130 89) 175140 168 proof11_130item530)
    (span_checked9 (testY11 130 89) 175308 222 proof11_130item531))))
    (span_join9 (testY11 130 89) 175530 176240 178518
    (span_join9 (testY11 130 89) 175530 175733 176240
    (span_checked9 (testY11 130 89) 175530 203 proof11_130item532)
    (span_join9 (testY11 130 89) 175733 176040 176240
    (span_checked9 (testY11 130 89) 175733 307 proof11_130item533)
    (span_checked9 (testY11 130 89) 176040 200 proof11_130item534)))
    (span_join9 (testY11 130 89) 176240 176916 178518
    (span_join9 (testY11 130 89) 176240 176540 176916
    (span_checked9 (testY11 130 89) 176240 300 proof11_130item535)
    (span_checked9 (testY11 130 89) 176540 376 proof11_130item536))
    (span_join9 (testY11 130 89) 176916 177440 178518
    (span_checked9 (testY11 130 89) 176916 524 proof11_130item537)
    (span_checked9 (testY11 130 89) 177440 1078 proof11_130item538))))))
    (span_join9 (testY11 130 89) 178518 236520 298920
    (span_join9 (testY11 130 89) 178518 202920 236520
    (span_join9 (testY11 130 89) 178518 188620 202920
    (span_join9 (testY11 130 89) 178518 180500 188620
    (span_checked9 (testY11 130 89) 178518 1982 proof11_130item539)
    (span_join9 (testY11 130 89) 180500 184094 188620
    (span_checked9 (testY11 130 89) 180500 3594 proof11_130item540)
    (span_checked9 (testY11 130 89) 184094 4526 proof11_130item541)))
    (span_join9 (testY11 130 89) 188620 193370 202920
    (span_checked9 (testY11 130 89) 188620 4750 proof11_130item542)
    (span_join9 (testY11 130 89) 193370 198170 202920
    (span_checked9 (testY11 130 89) 193370 4800 proof11_130item543)
    (span_checked9 (testY11 130 89) 198170 4750 proof11_130item544))))
    (span_join9 (testY11 130 89) 202920 217320 236520
    (span_join9 (testY11 130 89) 202920 207720 217320
    (span_checked9 (testY11 130 89) 202920 4800 proof11_130item545)
    (span_join9 (testY11 130 89) 207720 212520 217320
    (span_checked9 (testY11 130 89) 207720 4800 proof11_130item546)
    (span_checked9 (testY11 130 89) 212520 4800 proof11_130item547)))
    (span_join9 (testY11 130 89) 217320 226920 236520
    (span_join9 (testY11 130 89) 217320 222120 226920
    (span_checked9 (testY11 130 89) 217320 4800 proof11_130item548)
    (span_checked9 (testY11 130 89) 222120 4800 proof11_130item549))
    (span_join9 (testY11 130 89) 226920 231720 236520
    (span_checked9 (testY11 130 89) 226920 4800 proof11_130item550)
    (span_checked9 (testY11 130 89) 231720 4800 proof11_130item551)))))
    (span_join9 (testY11 130 89) 236520 265320 298920
    (span_join9 (testY11 130 89) 236520 250920 265320
    (span_join9 (testY11 130 89) 236520 241320 250920
    (span_checked9 (testY11 130 89) 236520 4800 proof11_130item552)
    (span_join9 (testY11 130 89) 241320 246120 250920
    (span_checked9 (testY11 130 89) 241320 4800 proof11_130item553)
    (span_checked9 (testY11 130 89) 246120 4800 proof11_130item554)))
    (span_join9 (testY11 130 89) 250920 255720 265320
    (span_checked9 (testY11 130 89) 250920 4800 proof11_130item555)
    (span_join9 (testY11 130 89) 255720 260520 265320
    (span_checked9 (testY11 130 89) 255720 4800 proof11_130item556)
    (span_checked9 (testY11 130 89) 260520 4800 proof11_130item557))))
    (span_join9 (testY11 130 89) 265320 279720 298920
    (span_join9 (testY11 130 89) 265320 270120 279720
    (span_checked9 (testY11 130 89) 265320 4800 proof11_130item558)
    (span_join9 (testY11 130 89) 270120 274920 279720
    (span_checked9 (testY11 130 89) 270120 4800 proof11_130item559)
    (span_checked9 (testY11 130 89) 274920 4800 proof11_130item560)))
    (span_join9 (testY11 130 89) 279720 289320 298920
    (span_join9 (testY11 130 89) 279720 284520 289320
    (span_checked9 (testY11 130 89) 279720 4800 proof11_130item561)
    (span_checked9 (testY11 130 89) 284520 4800 proof11_130item562))
    (span_join9 (testY11 130 89) 289320 294120 298920
    (span_checked9 (testY11 130 89) 289320 4800 proof11_130item563)
    (span_checked9 (testY11 130 89) 294120 4800 proof11_130item564)))))))
    (span_join9 (testY11 130 89) 298920 423720 548520
    (span_join9 (testY11 130 89) 298920 361320 423720
    (span_join9 (testY11 130 89) 298920 327720 361320
    (span_join9 (testY11 130 89) 298920 313320 327720
    (span_join9 (testY11 130 89) 298920 303720 313320
    (span_checked9 (testY11 130 89) 298920 4800 proof11_130item565)
    (span_join9 (testY11 130 89) 303720 308520 313320
    (span_checked9 (testY11 130 89) 303720 4800 proof11_130item566)
    (span_checked9 (testY11 130 89) 308520 4800 proof11_130item567)))
    (span_join9 (testY11 130 89) 313320 318120 327720
    (span_checked9 (testY11 130 89) 313320 4800 proof11_130item568)
    (span_join9 (testY11 130 89) 318120 322920 327720
    (span_checked9 (testY11 130 89) 318120 4800 proof11_130item569)
    (span_checked9 (testY11 130 89) 322920 4800 proof11_130item570))))
    (span_join9 (testY11 130 89) 327720 342120 361320
    (span_join9 (testY11 130 89) 327720 332520 342120
    (span_checked9 (testY11 130 89) 327720 4800 proof11_130item571)
    (span_join9 (testY11 130 89) 332520 337320 342120
    (span_checked9 (testY11 130 89) 332520 4800 proof11_130item572)
    (span_checked9 (testY11 130 89) 337320 4800 proof11_130item573)))
    (span_join9 (testY11 130 89) 342120 351720 361320
    (span_join9 (testY11 130 89) 342120 346920 351720
    (span_checked9 (testY11 130 89) 342120 4800 proof11_130item574)
    (span_checked9 (testY11 130 89) 346920 4800 proof11_130item575))
    (span_join9 (testY11 130 89) 351720 356520 361320
    (span_checked9 (testY11 130 89) 351720 4800 proof11_130item576)
    (span_checked9 (testY11 130 89) 356520 4800 proof11_130item577)))))
    (span_join9 (testY11 130 89) 361320 390120 423720
    (span_join9 (testY11 130 89) 361320 375720 390120
    (span_join9 (testY11 130 89) 361320 366120 375720
    (span_checked9 (testY11 130 89) 361320 4800 proof11_130item578)
    (span_join9 (testY11 130 89) 366120 370920 375720
    (span_checked9 (testY11 130 89) 366120 4800 proof11_130item579)
    (span_checked9 (testY11 130 89) 370920 4800 proof11_130item580)))
    (span_join9 (testY11 130 89) 375720 380520 390120
    (span_checked9 (testY11 130 89) 375720 4800 proof11_130item581)
    (span_join9 (testY11 130 89) 380520 385320 390120
    (span_checked9 (testY11 130 89) 380520 4800 proof11_130item582)
    (span_checked9 (testY11 130 89) 385320 4800 proof11_130item583))))
    (span_join9 (testY11 130 89) 390120 404520 423720
    (span_join9 (testY11 130 89) 390120 394920 404520
    (span_checked9 (testY11 130 89) 390120 4800 proof11_130item584)
    (span_join9 (testY11 130 89) 394920 399720 404520
    (span_checked9 (testY11 130 89) 394920 4800 proof11_130item585)
    (span_checked9 (testY11 130 89) 399720 4800 proof11_130item586)))
    (span_join9 (testY11 130 89) 404520 414120 423720
    (span_join9 (testY11 130 89) 404520 409320 414120
    (span_checked9 (testY11 130 89) 404520 4800 proof11_130item587)
    (span_checked9 (testY11 130 89) 409320 4800 proof11_130item588))
    (span_join9 (testY11 130 89) 414120 418920 423720
    (span_checked9 (testY11 130 89) 414120 4800 proof11_130item589)
    (span_checked9 (testY11 130 89) 418920 4800 proof11_130item590))))))
    (span_join9 (testY11 130 89) 423720 486120 548520
    (span_join9 (testY11 130 89) 423720 452520 486120
    (span_join9 (testY11 130 89) 423720 438120 452520
    (span_join9 (testY11 130 89) 423720 428520 438120
    (span_checked9 (testY11 130 89) 423720 4800 proof11_130item591)
    (span_join9 (testY11 130 89) 428520 433320 438120
    (span_checked9 (testY11 130 89) 428520 4800 proof11_130item592)
    (span_checked9 (testY11 130 89) 433320 4800 proof11_130item593)))
    (span_join9 (testY11 130 89) 438120 442920 452520
    (span_checked9 (testY11 130 89) 438120 4800 proof11_130item594)
    (span_join9 (testY11 130 89) 442920 447720 452520
    (span_checked9 (testY11 130 89) 442920 4800 proof11_130item595)
    (span_checked9 (testY11 130 89) 447720 4800 proof11_130item596))))
    (span_join9 (testY11 130 89) 452520 466920 486120
    (span_join9 (testY11 130 89) 452520 457320 466920
    (span_checked9 (testY11 130 89) 452520 4800 proof11_130item597)
    (span_join9 (testY11 130 89) 457320 462120 466920
    (span_checked9 (testY11 130 89) 457320 4800 proof11_130item598)
    (span_checked9 (testY11 130 89) 462120 4800 proof11_130item599)))
    (span_join9 (testY11 130 89) 466920 476520 486120
    (span_join9 (testY11 130 89) 466920 471720 476520
    (span_checked9 (testY11 130 89) 466920 4800 proof11_130item600)
    (span_checked9 (testY11 130 89) 471720 4800 proof11_130item601))
    (span_join9 (testY11 130 89) 476520 481320 486120
    (span_checked9 (testY11 130 89) 476520 4800 proof11_130item602)
    (span_checked9 (testY11 130 89) 481320 4800 proof11_130item603)))))
    (span_join9 (testY11 130 89) 486120 514920 548520
    (span_join9 (testY11 130 89) 486120 500520 514920
    (span_join9 (testY11 130 89) 486120 490920 500520
    (span_checked9 (testY11 130 89) 486120 4800 proof11_130item604)
    (span_join9 (testY11 130 89) 490920 495720 500520
    (span_checked9 (testY11 130 89) 490920 4800 proof11_130item605)
    (span_checked9 (testY11 130 89) 495720 4800 proof11_130item606)))
    (span_join9 (testY11 130 89) 500520 505320 514920
    (span_checked9 (testY11 130 89) 500520 4800 proof11_130item607)
    (span_join9 (testY11 130 89) 505320 510120 514920
    (span_checked9 (testY11 130 89) 505320 4800 proof11_130item608)
    (span_checked9 (testY11 130 89) 510120 4800 proof11_130item609))))
    (span_join9 (testY11 130 89) 514920 529320 548520
    (span_join9 (testY11 130 89) 514920 519720 529320
    (span_checked9 (testY11 130 89) 514920 4800 proof11_130item610)
    (span_join9 (testY11 130 89) 519720 524520 529320
    (span_checked9 (testY11 130 89) 519720 4800 proof11_130item611)
    (span_checked9 (testY11 130 89) 524520 4800 proof11_130item612)))
    (span_join9 (testY11 130 89) 529320 538920 548520
    (span_join9 (testY11 130 89) 529320 534120 538920
    (span_checked9 (testY11 130 89) 529320 4800 proof11_130item613)
    (span_checked9 (testY11 130 89) 534120 4800 proof11_130item614))
    (span_join9 (testY11 130 89) 538920 543720 548520
    (span_checked9 (testY11 130 89) 538920 4800 proof11_130item615)
    (span_checked9 (testY11 130 89) 543720 4800 proof11_130item616))))))))
    (span_join9 (testY11 130 89) 548520 798120 1049159
    (span_join9 (testY11 130 89) 548520 673320 798120
    (span_join9 (testY11 130 89) 548520 610920 673320
    (span_join9 (testY11 130 89) 548520 577320 610920
    (span_join9 (testY11 130 89) 548520 562920 577320
    (span_join9 (testY11 130 89) 548520 553320 562920
    (span_checked9 (testY11 130 89) 548520 4800 proof11_130item617)
    (span_join9 (testY11 130 89) 553320 558120 562920
    (span_checked9 (testY11 130 89) 553320 4800 proof11_130item618)
    (span_checked9 (testY11 130 89) 558120 4800 proof11_130item619)))
    (span_join9 (testY11 130 89) 562920 567720 577320
    (span_checked9 (testY11 130 89) 562920 4800 proof11_130item620)
    (span_join9 (testY11 130 89) 567720 572520 577320
    (span_checked9 (testY11 130 89) 567720 4800 proof11_130item621)
    (span_checked9 (testY11 130 89) 572520 4800 proof11_130item622))))
    (span_join9 (testY11 130 89) 577320 591720 610920
    (span_join9 (testY11 130 89) 577320 582120 591720
    (span_checked9 (testY11 130 89) 577320 4800 proof11_130item623)
    (span_join9 (testY11 130 89) 582120 586920 591720
    (span_checked9 (testY11 130 89) 582120 4800 proof11_130item624)
    (span_checked9 (testY11 130 89) 586920 4800 proof11_130item625)))
    (span_join9 (testY11 130 89) 591720 601320 610920
    (span_join9 (testY11 130 89) 591720 596520 601320
    (span_checked9 (testY11 130 89) 591720 4800 proof11_130item626)
    (span_checked9 (testY11 130 89) 596520 4800 proof11_130item627))
    (span_join9 (testY11 130 89) 601320 606120 610920
    (span_checked9 (testY11 130 89) 601320 4800 proof11_130item628)
    (span_checked9 (testY11 130 89) 606120 4800 proof11_130item629)))))
    (span_join9 (testY11 130 89) 610920 639720 673320
    (span_join9 (testY11 130 89) 610920 625320 639720
    (span_join9 (testY11 130 89) 610920 615720 625320
    (span_checked9 (testY11 130 89) 610920 4800 proof11_130item630)
    (span_join9 (testY11 130 89) 615720 620520 625320
    (span_checked9 (testY11 130 89) 615720 4800 proof11_130item631)
    (span_checked9 (testY11 130 89) 620520 4800 proof11_130item632)))
    (span_join9 (testY11 130 89) 625320 630120 639720
    (span_checked9 (testY11 130 89) 625320 4800 proof11_130item633)
    (span_join9 (testY11 130 89) 630120 634920 639720
    (span_checked9 (testY11 130 89) 630120 4800 proof11_130item634)
    (span_checked9 (testY11 130 89) 634920 4800 proof11_130item635))))
    (span_join9 (testY11 130 89) 639720 654120 673320
    (span_join9 (testY11 130 89) 639720 644520 654120
    (span_checked9 (testY11 130 89) 639720 4800 proof11_130item636)
    (span_join9 (testY11 130 89) 644520 649320 654120
    (span_checked9 (testY11 130 89) 644520 4800 proof11_130item637)
    (span_checked9 (testY11 130 89) 649320 4800 proof11_130item638)))
    (span_join9 (testY11 130 89) 654120 663720 673320
    (span_join9 (testY11 130 89) 654120 658920 663720
    (span_checked9 (testY11 130 89) 654120 4800 proof11_130item639)
    (span_checked9 (testY11 130 89) 658920 4800 proof11_130item640))
    (span_join9 (testY11 130 89) 663720 668520 673320
    (span_checked9 (testY11 130 89) 663720 4800 proof11_130item641)
    (span_checked9 (testY11 130 89) 668520 4800 proof11_130item642))))))
    (span_join9 (testY11 130 89) 673320 735720 798120
    (span_join9 (testY11 130 89) 673320 702120 735720
    (span_join9 (testY11 130 89) 673320 687720 702120
    (span_join9 (testY11 130 89) 673320 678120 687720
    (span_checked9 (testY11 130 89) 673320 4800 proof11_130item643)
    (span_join9 (testY11 130 89) 678120 682920 687720
    (span_checked9 (testY11 130 89) 678120 4800 proof11_130item644)
    (span_checked9 (testY11 130 89) 682920 4800 proof11_130item645)))
    (span_join9 (testY11 130 89) 687720 692520 702120
    (span_checked9 (testY11 130 89) 687720 4800 proof11_130item646)
    (span_join9 (testY11 130 89) 692520 697320 702120
    (span_checked9 (testY11 130 89) 692520 4800 proof11_130item647)
    (span_checked9 (testY11 130 89) 697320 4800 proof11_130item648))))
    (span_join9 (testY11 130 89) 702120 716520 735720
    (span_join9 (testY11 130 89) 702120 706920 716520
    (span_checked9 (testY11 130 89) 702120 4800 proof11_130item649)
    (span_join9 (testY11 130 89) 706920 711720 716520
    (span_checked9 (testY11 130 89) 706920 4800 proof11_130item650)
    (span_checked9 (testY11 130 89) 711720 4800 proof11_130item651)))
    (span_join9 (testY11 130 89) 716520 726120 735720
    (span_join9 (testY11 130 89) 716520 721320 726120
    (span_checked9 (testY11 130 89) 716520 4800 proof11_130item652)
    (span_checked9 (testY11 130 89) 721320 4800 proof11_130item653))
    (span_join9 (testY11 130 89) 726120 730920 735720
    (span_checked9 (testY11 130 89) 726120 4800 proof11_130item654)
    (span_checked9 (testY11 130 89) 730920 4800 proof11_130item655)))))
    (span_join9 (testY11 130 89) 735720 764520 798120
    (span_join9 (testY11 130 89) 735720 750120 764520
    (span_join9 (testY11 130 89) 735720 740520 750120
    (span_checked9 (testY11 130 89) 735720 4800 proof11_130item656)
    (span_join9 (testY11 130 89) 740520 745320 750120
    (span_checked9 (testY11 130 89) 740520 4800 proof11_130item657)
    (span_checked9 (testY11 130 89) 745320 4800 proof11_130item658)))
    (span_join9 (testY11 130 89) 750120 754920 764520
    (span_checked9 (testY11 130 89) 750120 4800 proof11_130item659)
    (span_join9 (testY11 130 89) 754920 759720 764520
    (span_checked9 (testY11 130 89) 754920 4800 proof11_130item660)
    (span_checked9 (testY11 130 89) 759720 4800 proof11_130item661))))
    (span_join9 (testY11 130 89) 764520 778920 798120
    (span_join9 (testY11 130 89) 764520 769320 778920
    (span_checked9 (testY11 130 89) 764520 4800 proof11_130item662)
    (span_join9 (testY11 130 89) 769320 774120 778920
    (span_checked9 (testY11 130 89) 769320 4800 proof11_130item663)
    (span_checked9 (testY11 130 89) 774120 4800 proof11_130item664)))
    (span_join9 (testY11 130 89) 778920 788520 798120
    (span_join9 (testY11 130 89) 778920 783720 788520
    (span_checked9 (testY11 130 89) 778920 4800 proof11_130item665)
    (span_checked9 (testY11 130 89) 783720 4800 proof11_130item666))
    (span_join9 (testY11 130 89) 788520 793320 798120
    (span_checked9 (testY11 130 89) 788520 4800 proof11_130item667)
    (span_checked9 (testY11 130 89) 793320 4800 proof11_130item668)))))))
    (span_join9 (testY11 130 89) 798120 922920 1049159
    (span_join9 (testY11 130 89) 798120 860520 922920
    (span_join9 (testY11 130 89) 798120 826920 860520
    (span_join9 (testY11 130 89) 798120 812520 826920
    (span_join9 (testY11 130 89) 798120 802920 812520
    (span_checked9 (testY11 130 89) 798120 4800 proof11_130item669)
    (span_join9 (testY11 130 89) 802920 807720 812520
    (span_checked9 (testY11 130 89) 802920 4800 proof11_130item670)
    (span_checked9 (testY11 130 89) 807720 4800 proof11_130item671)))
    (span_join9 (testY11 130 89) 812520 817320 826920
    (span_checked9 (testY11 130 89) 812520 4800 proof11_130item672)
    (span_join9 (testY11 130 89) 817320 822120 826920
    (span_checked9 (testY11 130 89) 817320 4800 proof11_130item673)
    (span_checked9 (testY11 130 89) 822120 4800 proof11_130item674))))
    (span_join9 (testY11 130 89) 826920 841320 860520
    (span_join9 (testY11 130 89) 826920 831720 841320
    (span_checked9 (testY11 130 89) 826920 4800 proof11_130item675)
    (span_join9 (testY11 130 89) 831720 836520 841320
    (span_checked9 (testY11 130 89) 831720 4800 proof11_130item676)
    (span_checked9 (testY11 130 89) 836520 4800 proof11_130item677)))
    (span_join9 (testY11 130 89) 841320 850920 860520
    (span_join9 (testY11 130 89) 841320 846120 850920
    (span_checked9 (testY11 130 89) 841320 4800 proof11_130item678)
    (span_checked9 (testY11 130 89) 846120 4800 proof11_130item679))
    (span_join9 (testY11 130 89) 850920 855720 860520
    (span_checked9 (testY11 130 89) 850920 4800 proof11_130item680)
    (span_checked9 (testY11 130 89) 855720 4800 proof11_130item681)))))
    (span_join9 (testY11 130 89) 860520 889320 922920
    (span_join9 (testY11 130 89) 860520 874920 889320
    (span_join9 (testY11 130 89) 860520 865320 874920
    (span_checked9 (testY11 130 89) 860520 4800 proof11_130item682)
    (span_join9 (testY11 130 89) 865320 870120 874920
    (span_checked9 (testY11 130 89) 865320 4800 proof11_130item683)
    (span_checked9 (testY11 130 89) 870120 4800 proof11_130item684)))
    (span_join9 (testY11 130 89) 874920 879720 889320
    (span_checked9 (testY11 130 89) 874920 4800 proof11_130item685)
    (span_join9 (testY11 130 89) 879720 884520 889320
    (span_checked9 (testY11 130 89) 879720 4800 proof11_130item686)
    (span_checked9 (testY11 130 89) 884520 4800 proof11_130item687))))
    (span_join9 (testY11 130 89) 889320 903720 922920
    (span_join9 (testY11 130 89) 889320 894120 903720
    (span_checked9 (testY11 130 89) 889320 4800 proof11_130item688)
    (span_join9 (testY11 130 89) 894120 898920 903720
    (span_checked9 (testY11 130 89) 894120 4800 proof11_130item689)
    (span_checked9 (testY11 130 89) 898920 4800 proof11_130item690)))
    (span_join9 (testY11 130 89) 903720 913320 922920
    (span_join9 (testY11 130 89) 903720 908520 913320
    (span_checked9 (testY11 130 89) 903720 4800 proof11_130item691)
    (span_checked9 (testY11 130 89) 908520 4800 proof11_130item692))
    (span_join9 (testY11 130 89) 913320 918120 922920
    (span_checked9 (testY11 130 89) 913320 4800 proof11_130item693)
    (span_checked9 (testY11 130 89) 918120 4800 proof11_130item694))))))
    (span_join9 (testY11 130 89) 922920 985320 1049159
    (span_join9 (testY11 130 89) 922920 951720 985320
    (span_join9 (testY11 130 89) 922920 937320 951720
    (span_join9 (testY11 130 89) 922920 927720 937320
    (span_checked9 (testY11 130 89) 922920 4800 proof11_130item695)
    (span_join9 (testY11 130 89) 927720 932520 937320
    (span_checked9 (testY11 130 89) 927720 4800 proof11_130item696)
    (span_checked9 (testY11 130 89) 932520 4800 proof11_130item697)))
    (span_join9 (testY11 130 89) 937320 942120 951720
    (span_checked9 (testY11 130 89) 937320 4800 proof11_130item698)
    (span_join9 (testY11 130 89) 942120 946920 951720
    (span_checked9 (testY11 130 89) 942120 4800 proof11_130item699)
    (span_checked9 (testY11 130 89) 946920 4800 proof11_130item700))))
    (span_join9 (testY11 130 89) 951720 966120 985320
    (span_join9 (testY11 130 89) 951720 956520 966120
    (span_checked9 (testY11 130 89) 951720 4800 proof11_130item701)
    (span_join9 (testY11 130 89) 956520 961320 966120
    (span_checked9 (testY11 130 89) 956520 4800 proof11_130item702)
    (span_checked9 (testY11 130 89) 961320 4800 proof11_130item703)))
    (span_join9 (testY11 130 89) 966120 975720 985320
    (span_join9 (testY11 130 89) 966120 970920 975720
    (span_checked9 (testY11 130 89) 966120 4800 proof11_130item704)
    (span_checked9 (testY11 130 89) 970920 4800 proof11_130item705))
    (span_join9 (testY11 130 89) 975720 980520 985320
    (span_checked9 (testY11 130 89) 975720 4800 proof11_130item706)
    (span_checked9 (testY11 130 89) 980520 4800 proof11_130item707)))))
    (span_join9 (testY11 130 89) 985320 1018920 1049159
    (span_join9 (testY11 130 89) 985320 999720 1018920
    (span_join9 (testY11 130 89) 985320 990120 999720
    (span_checked9 (testY11 130 89) 985320 4800 proof11_130item708)
    (span_join9 (testY11 130 89) 990120 994920 999720
    (span_checked9 (testY11 130 89) 990120 4800 proof11_130item709)
    (span_checked9 (testY11 130 89) 994920 4800 proof11_130item710)))
    (span_join9 (testY11 130 89) 999720 1009320 1018920
    (span_join9 (testY11 130 89) 999720 1004520 1009320
    (span_checked9 (testY11 130 89) 999720 4800 proof11_130item711)
    (span_checked9 (testY11 130 89) 1004520 4800 proof11_130item712))
    (span_join9 (testY11 130 89) 1009320 1014120 1018920
    (span_checked9 (testY11 130 89) 1009320 4800 proof11_130item713)
    (span_checked9 (testY11 130 89) 1014120 4800 proof11_130item714))))
    (span_join9 (testY11 130 89) 1018920 1033320 1049159
    (span_join9 (testY11 130 89) 1018920 1023720 1033320
    (span_checked9 (testY11 130 89) 1018920 4800 proof11_130item715)
    (span_join9 (testY11 130 89) 1023720 1028520 1033320
    (span_checked9 (testY11 130 89) 1023720 4800 proof11_130item716)
    (span_checked9 (testY11 130 89) 1028520 4800 proof11_130item717)))
    (span_join9 (testY11 130 89) 1033320 1042920 1049159
    (span_join9 (testY11 130 89) 1033320 1038120 1042920
    (span_checked9 (testY11 130 89) 1033320 4800 proof11_130item718)
    (span_checked9 (testY11 130 89) 1038120 4800 proof11_130item719))
    (span_join9 (testY11 130 89) 1042920 1047720 1049159
    (span_checked9 (testY11 130 89) 1042920 4800 proof11_130item720)
    (span_checked9 (testY11 130 89) 1047720 1439 proof11_130item721)))))))))))
    (span_join9 (testX11 130) 44 55 267
    (span_checked9 (testX11 130) 44 11 proof11_130item722)
    (span_join9 (testX11 130) 55 113 267
    (span_checked9 (testX11 130) 55 58 proof11_130item723)
    (span_checked9 (testX11 130) 113 154 proof11_130item724))))

theorem low11Level165 : Span9 layer11 165 166 :=
  spanLayer11 165 339 (by decide +kernel)
  (span_join9 (testX11 165) 0 68 339
    (span_join9 (testX11 165) 0 55 68
    (span_checked9 (testX11 165) 0 55 proof11_165item0)
    (span_join9 (testX11 165) 55 56 68
    (spanXofY11 165 55 113 291772 1458564 (by decide +kernel)
  (span_join9 (testY11 165 113) 291772 1021322 1750336
    (span_join9 (testY11 165 113) 291772 656522 1021322
    (span_join9 (testY11 165 113) 291772 474122 656522
    (span_join9 (testY11 165 113) 291772 382922 474122
    (span_join9 (testY11 165 113) 291772 334922 382922
    (span_join9 (testY11 165 113) 291772 310922 334922
    (span_join9 (testY11 165 113) 291772 301322 310922
    (span_join9 (testY11 165 113) 291772 296522 301322
    (span_checked9 (testY11 165 113) 291772 4750 proof11_165item1)
    (span_checked9 (testY11 165 113) 296522 4800 proof11_165item2))
    (span_join9 (testY11 165 113) 301322 306122 310922
    (span_checked9 (testY11 165 113) 301322 4800 proof11_165item3)
    (span_checked9 (testY11 165 113) 306122 4800 proof11_165item4)))
    (span_join9 (testY11 165 113) 310922 320522 334922
    (span_join9 (testY11 165 113) 310922 315722 320522
    (span_checked9 (testY11 165 113) 310922 4800 proof11_165item5)
    (span_checked9 (testY11 165 113) 315722 4800 proof11_165item6))
    (span_join9 (testY11 165 113) 320522 325322 334922
    (span_checked9 (testY11 165 113) 320522 4800 proof11_165item7)
    (span_join9 (testY11 165 113) 325322 330122 334922
    (span_checked9 (testY11 165 113) 325322 4800 proof11_165item8)
    (span_checked9 (testY11 165 113) 330122 4800 proof11_165item9)))))
    (span_join9 (testY11 165 113) 334922 358922 382922
    (span_join9 (testY11 165 113) 334922 344522 358922
    (span_join9 (testY11 165 113) 334922 339722 344522
    (span_checked9 (testY11 165 113) 334922 4800 proof11_165item10)
    (span_checked9 (testY11 165 113) 339722 4800 proof11_165item11))
    (span_join9 (testY11 165 113) 344522 349322 358922
    (span_checked9 (testY11 165 113) 344522 4800 proof11_165item12)
    (span_join9 (testY11 165 113) 349322 354122 358922
    (span_checked9 (testY11 165 113) 349322 4800 proof11_165item13)
    (span_checked9 (testY11 165 113) 354122 4800 proof11_165item14))))
    (span_join9 (testY11 165 113) 358922 368522 382922
    (span_join9 (testY11 165 113) 358922 363722 368522
    (span_checked9 (testY11 165 113) 358922 4800 proof11_165item15)
    (span_checked9 (testY11 165 113) 363722 4800 proof11_165item16))
    (span_join9 (testY11 165 113) 368522 373322 382922
    (span_checked9 (testY11 165 113) 368522 4800 proof11_165item17)
    (span_join9 (testY11 165 113) 373322 378122 382922
    (span_checked9 (testY11 165 113) 373322 4800 proof11_165item18)
    (span_checked9 (testY11 165 113) 378122 4800 proof11_165item19))))))
    (span_join9 (testY11 165 113) 382922 426122 474122
    (span_join9 (testY11 165 113) 382922 402122 426122
    (span_join9 (testY11 165 113) 382922 392522 402122
    (span_join9 (testY11 165 113) 382922 387722 392522
    (span_checked9 (testY11 165 113) 382922 4800 proof11_165item20)
    (span_checked9 (testY11 165 113) 387722 4800 proof11_165item21))
    (span_join9 (testY11 165 113) 392522 397322 402122
    (span_checked9 (testY11 165 113) 392522 4800 proof11_165item22)
    (span_checked9 (testY11 165 113) 397322 4800 proof11_165item23)))
    (span_join9 (testY11 165 113) 402122 411722 426122
    (span_join9 (testY11 165 113) 402122 406922 411722
    (span_checked9 (testY11 165 113) 402122 4800 proof11_165item24)
    (span_checked9 (testY11 165 113) 406922 4800 proof11_165item25))
    (span_join9 (testY11 165 113) 411722 416522 426122
    (span_checked9 (testY11 165 113) 411722 4800 proof11_165item26)
    (span_join9 (testY11 165 113) 416522 421322 426122
    (span_checked9 (testY11 165 113) 416522 4800 proof11_165item27)
    (span_checked9 (testY11 165 113) 421322 4800 proof11_165item28)))))
    (span_join9 (testY11 165 113) 426122 450122 474122
    (span_join9 (testY11 165 113) 426122 435722 450122
    (span_join9 (testY11 165 113) 426122 430922 435722
    (span_checked9 (testY11 165 113) 426122 4800 proof11_165item29)
    (span_checked9 (testY11 165 113) 430922 4800 proof11_165item30))
    (span_join9 (testY11 165 113) 435722 440522 450122
    (span_checked9 (testY11 165 113) 435722 4800 proof11_165item31)
    (span_join9 (testY11 165 113) 440522 445322 450122
    (span_checked9 (testY11 165 113) 440522 4800 proof11_165item32)
    (span_checked9 (testY11 165 113) 445322 4800 proof11_165item33))))
    (span_join9 (testY11 165 113) 450122 459722 474122
    (span_join9 (testY11 165 113) 450122 454922 459722
    (span_checked9 (testY11 165 113) 450122 4800 proof11_165item34)
    (span_checked9 (testY11 165 113) 454922 4800 proof11_165item35))
    (span_join9 (testY11 165 113) 459722 464522 474122
    (span_checked9 (testY11 165 113) 459722 4800 proof11_165item36)
    (span_join9 (testY11 165 113) 464522 469322 474122
    (span_checked9 (testY11 165 113) 464522 4800 proof11_165item37)
    (span_checked9 (testY11 165 113) 469322 4800 proof11_165item38)))))))
    (span_join9 (testY11 165 113) 474122 565322 656522
    (span_join9 (testY11 165 113) 474122 517322 565322
    (span_join9 (testY11 165 113) 474122 493322 517322
    (span_join9 (testY11 165 113) 474122 483722 493322
    (span_join9 (testY11 165 113) 474122 478922 483722
    (span_checked9 (testY11 165 113) 474122 4800 proof11_165item39)
    (span_checked9 (testY11 165 113) 478922 4800 proof11_165item40))
    (span_join9 (testY11 165 113) 483722 488522 493322
    (span_checked9 (testY11 165 113) 483722 4800 proof11_165item41)
    (span_checked9 (testY11 165 113) 488522 4800 proof11_165item42)))
    (span_join9 (testY11 165 113) 493322 502922 517322
    (span_join9 (testY11 165 113) 493322 498122 502922
    (span_checked9 (testY11 165 113) 493322 4800 proof11_165item43)
    (span_checked9 (testY11 165 113) 498122 4800 proof11_165item44))
    (span_join9 (testY11 165 113) 502922 507722 517322
    (span_checked9 (testY11 165 113) 502922 4800 proof11_165item45)
    (span_join9 (testY11 165 113) 507722 512522 517322
    (span_checked9 (testY11 165 113) 507722 4800 proof11_165item46)
    (span_checked9 (testY11 165 113) 512522 4800 proof11_165item47)))))
    (span_join9 (testY11 165 113) 517322 541322 565322
    (span_join9 (testY11 165 113) 517322 526922 541322
    (span_join9 (testY11 165 113) 517322 522122 526922
    (span_checked9 (testY11 165 113) 517322 4800 proof11_165item48)
    (span_checked9 (testY11 165 113) 522122 4800 proof11_165item49))
    (span_join9 (testY11 165 113) 526922 531722 541322
    (span_checked9 (testY11 165 113) 526922 4800 proof11_165item50)
    (span_join9 (testY11 165 113) 531722 536522 541322
    (span_checked9 (testY11 165 113) 531722 4800 proof11_165item51)
    (span_checked9 (testY11 165 113) 536522 4800 proof11_165item52))))
    (span_join9 (testY11 165 113) 541322 550922 565322
    (span_join9 (testY11 165 113) 541322 546122 550922
    (span_checked9 (testY11 165 113) 541322 4800 proof11_165item53)
    (span_checked9 (testY11 165 113) 546122 4800 proof11_165item54))
    (span_join9 (testY11 165 113) 550922 555722 565322
    (span_checked9 (testY11 165 113) 550922 4800 proof11_165item55)
    (span_join9 (testY11 165 113) 555722 560522 565322
    (span_checked9 (testY11 165 113) 555722 4800 proof11_165item56)
    (span_checked9 (testY11 165 113) 560522 4800 proof11_165item57))))))
    (span_join9 (testY11 165 113) 565322 608522 656522
    (span_join9 (testY11 165 113) 565322 584522 608522
    (span_join9 (testY11 165 113) 565322 574922 584522
    (span_join9 (testY11 165 113) 565322 570122 574922
    (span_checked9 (testY11 165 113) 565322 4800 proof11_165item58)
    (span_checked9 (testY11 165 113) 570122 4800 proof11_165item59))
    (span_join9 (testY11 165 113) 574922 579722 584522
    (span_checked9 (testY11 165 113) 574922 4800 proof11_165item60)
    (span_checked9 (testY11 165 113) 579722 4800 proof11_165item61)))
    (span_join9 (testY11 165 113) 584522 594122 608522
    (span_join9 (testY11 165 113) 584522 589322 594122
    (span_checked9 (testY11 165 113) 584522 4800 proof11_165item62)
    (span_checked9 (testY11 165 113) 589322 4800 proof11_165item63))
    (span_join9 (testY11 165 113) 594122 598922 608522
    (span_checked9 (testY11 165 113) 594122 4800 proof11_165item64)
    (span_join9 (testY11 165 113) 598922 603722 608522
    (span_checked9 (testY11 165 113) 598922 4800 proof11_165item65)
    (span_checked9 (testY11 165 113) 603722 4800 proof11_165item66)))))
    (span_join9 (testY11 165 113) 608522 632522 656522
    (span_join9 (testY11 165 113) 608522 618122 632522
    (span_join9 (testY11 165 113) 608522 613322 618122
    (span_checked9 (testY11 165 113) 608522 4800 proof11_165item67)
    (span_checked9 (testY11 165 113) 613322 4800 proof11_165item68))
    (span_join9 (testY11 165 113) 618122 622922 632522
    (span_checked9 (testY11 165 113) 618122 4800 proof11_165item69)
    (span_join9 (testY11 165 113) 622922 627722 632522
    (span_checked9 (testY11 165 113) 622922 4800 proof11_165item70)
    (span_checked9 (testY11 165 113) 627722 4800 proof11_165item71))))
    (span_join9 (testY11 165 113) 632522 642122 656522
    (span_join9 (testY11 165 113) 632522 637322 642122
    (span_checked9 (testY11 165 113) 632522 4800 proof11_165item72)
    (span_checked9 (testY11 165 113) 637322 4800 proof11_165item73))
    (span_join9 (testY11 165 113) 642122 646922 656522
    (span_checked9 (testY11 165 113) 642122 4800 proof11_165item74)
    (span_join9 (testY11 165 113) 646922 651722 656522
    (span_checked9 (testY11 165 113) 646922 4800 proof11_165item75)
    (span_checked9 (testY11 165 113) 651722 4800 proof11_165item76))))))))
    (span_join9 (testY11 165 113) 656522 838922 1021322
    (span_join9 (testY11 165 113) 656522 747722 838922
    (span_join9 (testY11 165 113) 656522 699722 747722
    (span_join9 (testY11 165 113) 656522 675722 699722
    (span_join9 (testY11 165 113) 656522 666122 675722
    (span_join9 (testY11 165 113) 656522 661322 666122
    (span_checked9 (testY11 165 113) 656522 4800 proof11_165item77)
    (span_checked9 (testY11 165 113) 661322 4800 proof11_165item78))
    (span_join9 (testY11 165 113) 666122 670922 675722
    (span_checked9 (testY11 165 113) 666122 4800 proof11_165item79)
    (span_checked9 (testY11 165 113) 670922 4800 proof11_165item80)))
    (span_join9 (testY11 165 113) 675722 685322 699722
    (span_join9 (testY11 165 113) 675722 680522 685322
    (span_checked9 (testY11 165 113) 675722 4800 proof11_165item81)
    (span_checked9 (testY11 165 113) 680522 4800 proof11_165item82))
    (span_join9 (testY11 165 113) 685322 690122 699722
    (span_checked9 (testY11 165 113) 685322 4800 proof11_165item83)
    (span_join9 (testY11 165 113) 690122 694922 699722
    (span_checked9 (testY11 165 113) 690122 4800 proof11_165item84)
    (span_checked9 (testY11 165 113) 694922 4800 proof11_165item85)))))
    (span_join9 (testY11 165 113) 699722 723722 747722
    (span_join9 (testY11 165 113) 699722 709322 723722
    (span_join9 (testY11 165 113) 699722 704522 709322
    (span_checked9 (testY11 165 113) 699722 4800 proof11_165item86)
    (span_checked9 (testY11 165 113) 704522 4800 proof11_165item87))
    (span_join9 (testY11 165 113) 709322 714122 723722
    (span_checked9 (testY11 165 113) 709322 4800 proof11_165item88)
    (span_join9 (testY11 165 113) 714122 718922 723722
    (span_checked9 (testY11 165 113) 714122 4800 proof11_165item89)
    (span_checked9 (testY11 165 113) 718922 4800 proof11_165item90))))
    (span_join9 (testY11 165 113) 723722 733322 747722
    (span_join9 (testY11 165 113) 723722 728522 733322
    (span_checked9 (testY11 165 113) 723722 4800 proof11_165item91)
    (span_checked9 (testY11 165 113) 728522 4800 proof11_165item92))
    (span_join9 (testY11 165 113) 733322 738122 747722
    (span_checked9 (testY11 165 113) 733322 4800 proof11_165item93)
    (span_join9 (testY11 165 113) 738122 742922 747722
    (span_checked9 (testY11 165 113) 738122 4800 proof11_165item94)
    (span_checked9 (testY11 165 113) 742922 4800 proof11_165item95))))))
    (span_join9 (testY11 165 113) 747722 790922 838922
    (span_join9 (testY11 165 113) 747722 766922 790922
    (span_join9 (testY11 165 113) 747722 757322 766922
    (span_join9 (testY11 165 113) 747722 752522 757322
    (span_checked9 (testY11 165 113) 747722 4800 proof11_165item96)
    (span_checked9 (testY11 165 113) 752522 4800 proof11_165item97))
    (span_join9 (testY11 165 113) 757322 762122 766922
    (span_checked9 (testY11 165 113) 757322 4800 proof11_165item98)
    (span_checked9 (testY11 165 113) 762122 4800 proof11_165item99)))
    (span_join9 (testY11 165 113) 766922 776522 790922
    (span_join9 (testY11 165 113) 766922 771722 776522
    (span_checked9 (testY11 165 113) 766922 4800 proof11_165item100)
    (span_checked9 (testY11 165 113) 771722 4800 proof11_165item101))
    (span_join9 (testY11 165 113) 776522 781322 790922
    (span_checked9 (testY11 165 113) 776522 4800 proof11_165item102)
    (span_join9 (testY11 165 113) 781322 786122 790922
    (span_checked9 (testY11 165 113) 781322 4800 proof11_165item103)
    (span_checked9 (testY11 165 113) 786122 4800 proof11_165item104)))))
    (span_join9 (testY11 165 113) 790922 814922 838922
    (span_join9 (testY11 165 113) 790922 800522 814922
    (span_join9 (testY11 165 113) 790922 795722 800522
    (span_checked9 (testY11 165 113) 790922 4800 proof11_165item105)
    (span_checked9 (testY11 165 113) 795722 4800 proof11_165item106))
    (span_join9 (testY11 165 113) 800522 805322 814922
    (span_checked9 (testY11 165 113) 800522 4800 proof11_165item107)
    (span_join9 (testY11 165 113) 805322 810122 814922
    (span_checked9 (testY11 165 113) 805322 4800 proof11_165item108)
    (span_checked9 (testY11 165 113) 810122 4800 proof11_165item109))))
    (span_join9 (testY11 165 113) 814922 824522 838922
    (span_join9 (testY11 165 113) 814922 819722 824522
    (span_checked9 (testY11 165 113) 814922 4800 proof11_165item110)
    (span_checked9 (testY11 165 113) 819722 4800 proof11_165item111))
    (span_join9 (testY11 165 113) 824522 829322 838922
    (span_checked9 (testY11 165 113) 824522 4800 proof11_165item112)
    (span_join9 (testY11 165 113) 829322 834122 838922
    (span_checked9 (testY11 165 113) 829322 4800 proof11_165item113)
    (span_checked9 (testY11 165 113) 834122 4800 proof11_165item114)))))))
    (span_join9 (testY11 165 113) 838922 930122 1021322
    (span_join9 (testY11 165 113) 838922 882122 930122
    (span_join9 (testY11 165 113) 838922 858122 882122
    (span_join9 (testY11 165 113) 838922 848522 858122
    (span_join9 (testY11 165 113) 838922 843722 848522
    (span_checked9 (testY11 165 113) 838922 4800 proof11_165item115)
    (span_checked9 (testY11 165 113) 843722 4800 proof11_165item116))
    (span_join9 (testY11 165 113) 848522 853322 858122
    (span_checked9 (testY11 165 113) 848522 4800 proof11_165item117)
    (span_checked9 (testY11 165 113) 853322 4800 proof11_165item118)))
    (span_join9 (testY11 165 113) 858122 867722 882122
    (span_join9 (testY11 165 113) 858122 862922 867722
    (span_checked9 (testY11 165 113) 858122 4800 proof11_165item119)
    (span_checked9 (testY11 165 113) 862922 4800 proof11_165item120))
    (span_join9 (testY11 165 113) 867722 872522 882122
    (span_checked9 (testY11 165 113) 867722 4800 proof11_165item121)
    (span_join9 (testY11 165 113) 872522 877322 882122
    (span_checked9 (testY11 165 113) 872522 4800 proof11_165item122)
    (span_checked9 (testY11 165 113) 877322 4800 proof11_165item123)))))
    (span_join9 (testY11 165 113) 882122 906122 930122
    (span_join9 (testY11 165 113) 882122 891722 906122
    (span_join9 (testY11 165 113) 882122 886922 891722
    (span_checked9 (testY11 165 113) 882122 4800 proof11_165item124)
    (span_checked9 (testY11 165 113) 886922 4800 proof11_165item125))
    (span_join9 (testY11 165 113) 891722 896522 906122
    (span_checked9 (testY11 165 113) 891722 4800 proof11_165item126)
    (span_join9 (testY11 165 113) 896522 901322 906122
    (span_checked9 (testY11 165 113) 896522 4800 proof11_165item127)
    (span_checked9 (testY11 165 113) 901322 4800 proof11_165item128))))
    (span_join9 (testY11 165 113) 906122 915722 930122
    (span_join9 (testY11 165 113) 906122 910922 915722
    (span_checked9 (testY11 165 113) 906122 4800 proof11_165item129)
    (span_checked9 (testY11 165 113) 910922 4800 proof11_165item130))
    (span_join9 (testY11 165 113) 915722 920522 930122
    (span_checked9 (testY11 165 113) 915722 4800 proof11_165item131)
    (span_join9 (testY11 165 113) 920522 925322 930122
    (span_checked9 (testY11 165 113) 920522 4800 proof11_165item132)
    (span_checked9 (testY11 165 113) 925322 4800 proof11_165item133))))))
    (span_join9 (testY11 165 113) 930122 973322 1021322
    (span_join9 (testY11 165 113) 930122 949322 973322
    (span_join9 (testY11 165 113) 930122 939722 949322
    (span_join9 (testY11 165 113) 930122 934922 939722
    (span_checked9 (testY11 165 113) 930122 4800 proof11_165item134)
    (span_checked9 (testY11 165 113) 934922 4800 proof11_165item135))
    (span_join9 (testY11 165 113) 939722 944522 949322
    (span_checked9 (testY11 165 113) 939722 4800 proof11_165item136)
    (span_checked9 (testY11 165 113) 944522 4800 proof11_165item137)))
    (span_join9 (testY11 165 113) 949322 958922 973322
    (span_join9 (testY11 165 113) 949322 954122 958922
    (span_checked9 (testY11 165 113) 949322 4800 proof11_165item138)
    (span_checked9 (testY11 165 113) 954122 4800 proof11_165item139))
    (span_join9 (testY11 165 113) 958922 963722 973322
    (span_checked9 (testY11 165 113) 958922 4800 proof11_165item140)
    (span_join9 (testY11 165 113) 963722 968522 973322
    (span_checked9 (testY11 165 113) 963722 4800 proof11_165item141)
    (span_checked9 (testY11 165 113) 968522 4800 proof11_165item142)))))
    (span_join9 (testY11 165 113) 973322 997322 1021322
    (span_join9 (testY11 165 113) 973322 982922 997322
    (span_join9 (testY11 165 113) 973322 978122 982922
    (span_checked9 (testY11 165 113) 973322 4800 proof11_165item143)
    (span_checked9 (testY11 165 113) 978122 4800 proof11_165item144))
    (span_join9 (testY11 165 113) 982922 987722 997322
    (span_checked9 (testY11 165 113) 982922 4800 proof11_165item145)
    (span_join9 (testY11 165 113) 987722 992522 997322
    (span_checked9 (testY11 165 113) 987722 4800 proof11_165item146)
    (span_checked9 (testY11 165 113) 992522 4800 proof11_165item147))))
    (span_join9 (testY11 165 113) 997322 1006922 1021322
    (span_join9 (testY11 165 113) 997322 1002122 1006922
    (span_checked9 (testY11 165 113) 997322 4800 proof11_165item148)
    (span_checked9 (testY11 165 113) 1002122 4800 proof11_165item149))
    (span_join9 (testY11 165 113) 1006922 1011722 1021322
    (span_checked9 (testY11 165 113) 1006922 4800 proof11_165item150)
    (span_join9 (testY11 165 113) 1011722 1016522 1021322
    (span_checked9 (testY11 165 113) 1011722 4800 proof11_165item151)
    (span_checked9 (testY11 165 113) 1016522 4800 proof11_165item152)))))))))
    (span_join9 (testY11 165 113) 1021322 1386122 1750336
    (span_join9 (testY11 165 113) 1021322 1203722 1386122
    (span_join9 (testY11 165 113) 1021322 1112522 1203722
    (span_join9 (testY11 165 113) 1021322 1064522 1112522
    (span_join9 (testY11 165 113) 1021322 1040522 1064522
    (span_join9 (testY11 165 113) 1021322 1030922 1040522
    (span_join9 (testY11 165 113) 1021322 1026122 1030922
    (span_checked9 (testY11 165 113) 1021322 4800 proof11_165item153)
    (span_checked9 (testY11 165 113) 1026122 4800 proof11_165item154))
    (span_join9 (testY11 165 113) 1030922 1035722 1040522
    (span_checked9 (testY11 165 113) 1030922 4800 proof11_165item155)
    (span_checked9 (testY11 165 113) 1035722 4800 proof11_165item156)))
    (span_join9 (testY11 165 113) 1040522 1050122 1064522
    (span_join9 (testY11 165 113) 1040522 1045322 1050122
    (span_checked9 (testY11 165 113) 1040522 4800 proof11_165item157)
    (span_checked9 (testY11 165 113) 1045322 4800 proof11_165item158))
    (span_join9 (testY11 165 113) 1050122 1054922 1064522
    (span_checked9 (testY11 165 113) 1050122 4800 proof11_165item159)
    (span_join9 (testY11 165 113) 1054922 1059722 1064522
    (span_checked9 (testY11 165 113) 1054922 4800 proof11_165item160)
    (span_checked9 (testY11 165 113) 1059722 4800 proof11_165item161)))))
    (span_join9 (testY11 165 113) 1064522 1088522 1112522
    (span_join9 (testY11 165 113) 1064522 1074122 1088522
    (span_join9 (testY11 165 113) 1064522 1069322 1074122
    (span_checked9 (testY11 165 113) 1064522 4800 proof11_165item162)
    (span_checked9 (testY11 165 113) 1069322 4800 proof11_165item163))
    (span_join9 (testY11 165 113) 1074122 1078922 1088522
    (span_checked9 (testY11 165 113) 1074122 4800 proof11_165item164)
    (span_join9 (testY11 165 113) 1078922 1083722 1088522
    (span_checked9 (testY11 165 113) 1078922 4800 proof11_165item165)
    (span_checked9 (testY11 165 113) 1083722 4800 proof11_165item166))))
    (span_join9 (testY11 165 113) 1088522 1098122 1112522
    (span_join9 (testY11 165 113) 1088522 1093322 1098122
    (span_checked9 (testY11 165 113) 1088522 4800 proof11_165item167)
    (span_checked9 (testY11 165 113) 1093322 4800 proof11_165item168))
    (span_join9 (testY11 165 113) 1098122 1102922 1112522
    (span_checked9 (testY11 165 113) 1098122 4800 proof11_165item169)
    (span_join9 (testY11 165 113) 1102922 1107722 1112522
    (span_checked9 (testY11 165 113) 1102922 4800 proof11_165item170)
    (span_checked9 (testY11 165 113) 1107722 4800 proof11_165item171))))))
    (span_join9 (testY11 165 113) 1112522 1155722 1203722
    (span_join9 (testY11 165 113) 1112522 1131722 1155722
    (span_join9 (testY11 165 113) 1112522 1122122 1131722
    (span_join9 (testY11 165 113) 1112522 1117322 1122122
    (span_checked9 (testY11 165 113) 1112522 4800 proof11_165item172)
    (span_checked9 (testY11 165 113) 1117322 4800 proof11_165item173))
    (span_join9 (testY11 165 113) 1122122 1126922 1131722
    (span_checked9 (testY11 165 113) 1122122 4800 proof11_165item174)
    (span_checked9 (testY11 165 113) 1126922 4800 proof11_165item175)))
    (span_join9 (testY11 165 113) 1131722 1141322 1155722
    (span_join9 (testY11 165 113) 1131722 1136522 1141322
    (span_checked9 (testY11 165 113) 1131722 4800 proof11_165item176)
    (span_checked9 (testY11 165 113) 1136522 4800 proof11_165item177))
    (span_join9 (testY11 165 113) 1141322 1146122 1155722
    (span_checked9 (testY11 165 113) 1141322 4800 proof11_165item178)
    (span_join9 (testY11 165 113) 1146122 1150922 1155722
    (span_checked9 (testY11 165 113) 1146122 4800 proof11_165item179)
    (span_checked9 (testY11 165 113) 1150922 4800 proof11_165item180)))))
    (span_join9 (testY11 165 113) 1155722 1179722 1203722
    (span_join9 (testY11 165 113) 1155722 1165322 1179722
    (span_join9 (testY11 165 113) 1155722 1160522 1165322
    (span_checked9 (testY11 165 113) 1155722 4800 proof11_165item181)
    (span_checked9 (testY11 165 113) 1160522 4800 proof11_165item182))
    (span_join9 (testY11 165 113) 1165322 1170122 1179722
    (span_checked9 (testY11 165 113) 1165322 4800 proof11_165item183)
    (span_join9 (testY11 165 113) 1170122 1174922 1179722
    (span_checked9 (testY11 165 113) 1170122 4800 proof11_165item184)
    (span_checked9 (testY11 165 113) 1174922 4800 proof11_165item185))))
    (span_join9 (testY11 165 113) 1179722 1189322 1203722
    (span_join9 (testY11 165 113) 1179722 1184522 1189322
    (span_checked9 (testY11 165 113) 1179722 4800 proof11_165item186)
    (span_checked9 (testY11 165 113) 1184522 4800 proof11_165item187))
    (span_join9 (testY11 165 113) 1189322 1194122 1203722
    (span_checked9 (testY11 165 113) 1189322 4800 proof11_165item188)
    (span_join9 (testY11 165 113) 1194122 1198922 1203722
    (span_checked9 (testY11 165 113) 1194122 4800 proof11_165item189)
    (span_checked9 (testY11 165 113) 1198922 4800 proof11_165item190)))))))
    (span_join9 (testY11 165 113) 1203722 1294922 1386122
    (span_join9 (testY11 165 113) 1203722 1246922 1294922
    (span_join9 (testY11 165 113) 1203722 1222922 1246922
    (span_join9 (testY11 165 113) 1203722 1213322 1222922
    (span_join9 (testY11 165 113) 1203722 1208522 1213322
    (span_checked9 (testY11 165 113) 1203722 4800 proof11_165item191)
    (span_checked9 (testY11 165 113) 1208522 4800 proof11_165item192))
    (span_join9 (testY11 165 113) 1213322 1218122 1222922
    (span_checked9 (testY11 165 113) 1213322 4800 proof11_165item193)
    (span_checked9 (testY11 165 113) 1218122 4800 proof11_165item194)))
    (span_join9 (testY11 165 113) 1222922 1232522 1246922
    (span_join9 (testY11 165 113) 1222922 1227722 1232522
    (span_checked9 (testY11 165 113) 1222922 4800 proof11_165item195)
    (span_checked9 (testY11 165 113) 1227722 4800 proof11_165item196))
    (span_join9 (testY11 165 113) 1232522 1237322 1246922
    (span_checked9 (testY11 165 113) 1232522 4800 proof11_165item197)
    (span_join9 (testY11 165 113) 1237322 1242122 1246922
    (span_checked9 (testY11 165 113) 1237322 4800 proof11_165item198)
    (span_checked9 (testY11 165 113) 1242122 4800 proof11_165item199)))))
    (span_join9 (testY11 165 113) 1246922 1270922 1294922
    (span_join9 (testY11 165 113) 1246922 1256522 1270922
    (span_join9 (testY11 165 113) 1246922 1251722 1256522
    (span_checked9 (testY11 165 113) 1246922 4800 proof11_165item200)
    (span_checked9 (testY11 165 113) 1251722 4800 proof11_165item201))
    (span_join9 (testY11 165 113) 1256522 1261322 1270922
    (span_checked9 (testY11 165 113) 1256522 4800 proof11_165item202)
    (span_join9 (testY11 165 113) 1261322 1266122 1270922
    (span_checked9 (testY11 165 113) 1261322 4800 proof11_165item203)
    (span_checked9 (testY11 165 113) 1266122 4800 proof11_165item204))))
    (span_join9 (testY11 165 113) 1270922 1280522 1294922
    (span_join9 (testY11 165 113) 1270922 1275722 1280522
    (span_checked9 (testY11 165 113) 1270922 4800 proof11_165item205)
    (span_checked9 (testY11 165 113) 1275722 4800 proof11_165item206))
    (span_join9 (testY11 165 113) 1280522 1285322 1294922
    (span_checked9 (testY11 165 113) 1280522 4800 proof11_165item207)
    (span_join9 (testY11 165 113) 1285322 1290122 1294922
    (span_checked9 (testY11 165 113) 1285322 4800 proof11_165item208)
    (span_checked9 (testY11 165 113) 1290122 4800 proof11_165item209))))))
    (span_join9 (testY11 165 113) 1294922 1338122 1386122
    (span_join9 (testY11 165 113) 1294922 1314122 1338122
    (span_join9 (testY11 165 113) 1294922 1304522 1314122
    (span_join9 (testY11 165 113) 1294922 1299722 1304522
    (span_checked9 (testY11 165 113) 1294922 4800 proof11_165item210)
    (span_checked9 (testY11 165 113) 1299722 4800 proof11_165item211))
    (span_join9 (testY11 165 113) 1304522 1309322 1314122
    (span_checked9 (testY11 165 113) 1304522 4800 proof11_165item212)
    (span_checked9 (testY11 165 113) 1309322 4800 proof11_165item213)))
    (span_join9 (testY11 165 113) 1314122 1323722 1338122
    (span_join9 (testY11 165 113) 1314122 1318922 1323722
    (span_checked9 (testY11 165 113) 1314122 4800 proof11_165item214)
    (span_checked9 (testY11 165 113) 1318922 4800 proof11_165item215))
    (span_join9 (testY11 165 113) 1323722 1328522 1338122
    (span_checked9 (testY11 165 113) 1323722 4800 proof11_165item216)
    (span_join9 (testY11 165 113) 1328522 1333322 1338122
    (span_checked9 (testY11 165 113) 1328522 4800 proof11_165item217)
    (span_checked9 (testY11 165 113) 1333322 4800 proof11_165item218)))))
    (span_join9 (testY11 165 113) 1338122 1362122 1386122
    (span_join9 (testY11 165 113) 1338122 1347722 1362122
    (span_join9 (testY11 165 113) 1338122 1342922 1347722
    (span_checked9 (testY11 165 113) 1338122 4800 proof11_165item219)
    (span_checked9 (testY11 165 113) 1342922 4800 proof11_165item220))
    (span_join9 (testY11 165 113) 1347722 1352522 1362122
    (span_checked9 (testY11 165 113) 1347722 4800 proof11_165item221)
    (span_join9 (testY11 165 113) 1352522 1357322 1362122
    (span_checked9 (testY11 165 113) 1352522 4800 proof11_165item222)
    (span_checked9 (testY11 165 113) 1357322 4800 proof11_165item223))))
    (span_join9 (testY11 165 113) 1362122 1371722 1386122
    (span_join9 (testY11 165 113) 1362122 1366922 1371722
    (span_checked9 (testY11 165 113) 1362122 4800 proof11_165item224)
    (span_checked9 (testY11 165 113) 1366922 4800 proof11_165item225))
    (span_join9 (testY11 165 113) 1371722 1376522 1386122
    (span_checked9 (testY11 165 113) 1371722 4800 proof11_165item226)
    (span_join9 (testY11 165 113) 1376522 1381322 1386122
    (span_checked9 (testY11 165 113) 1376522 4800 proof11_165item227)
    (span_checked9 (testY11 165 113) 1381322 4800 proof11_165item228))))))))
    (span_join9 (testY11 165 113) 1386122 1568522 1750336
    (span_join9 (testY11 165 113) 1386122 1477322 1568522
    (span_join9 (testY11 165 113) 1386122 1429322 1477322
    (span_join9 (testY11 165 113) 1386122 1405322 1429322
    (span_join9 (testY11 165 113) 1386122 1395722 1405322
    (span_join9 (testY11 165 113) 1386122 1390922 1395722
    (span_checked9 (testY11 165 113) 1386122 4800 proof11_165item229)
    (span_checked9 (testY11 165 113) 1390922 4800 proof11_165item230))
    (span_join9 (testY11 165 113) 1395722 1400522 1405322
    (span_checked9 (testY11 165 113) 1395722 4800 proof11_165item231)
    (span_checked9 (testY11 165 113) 1400522 4800 proof11_165item232)))
    (span_join9 (testY11 165 113) 1405322 1414922 1429322
    (span_join9 (testY11 165 113) 1405322 1410122 1414922
    (span_checked9 (testY11 165 113) 1405322 4800 proof11_165item233)
    (span_checked9 (testY11 165 113) 1410122 4800 proof11_165item234))
    (span_join9 (testY11 165 113) 1414922 1419722 1429322
    (span_checked9 (testY11 165 113) 1414922 4800 proof11_165item235)
    (span_join9 (testY11 165 113) 1419722 1424522 1429322
    (span_checked9 (testY11 165 113) 1419722 4800 proof11_165item236)
    (span_checked9 (testY11 165 113) 1424522 4800 proof11_165item237)))))
    (span_join9 (testY11 165 113) 1429322 1453322 1477322
    (span_join9 (testY11 165 113) 1429322 1438922 1453322
    (span_join9 (testY11 165 113) 1429322 1434122 1438922
    (span_checked9 (testY11 165 113) 1429322 4800 proof11_165item238)
    (span_checked9 (testY11 165 113) 1434122 4800 proof11_165item239))
    (span_join9 (testY11 165 113) 1438922 1443722 1453322
    (span_checked9 (testY11 165 113) 1438922 4800 proof11_165item240)
    (span_join9 (testY11 165 113) 1443722 1448522 1453322
    (span_checked9 (testY11 165 113) 1443722 4800 proof11_165item241)
    (span_checked9 (testY11 165 113) 1448522 4800 proof11_165item242))))
    (span_join9 (testY11 165 113) 1453322 1462922 1477322
    (span_join9 (testY11 165 113) 1453322 1458122 1462922
    (span_checked9 (testY11 165 113) 1453322 4800 proof11_165item243)
    (span_checked9 (testY11 165 113) 1458122 4800 proof11_165item244))
    (span_join9 (testY11 165 113) 1462922 1467722 1477322
    (span_checked9 (testY11 165 113) 1462922 4800 proof11_165item245)
    (span_join9 (testY11 165 113) 1467722 1472522 1477322
    (span_checked9 (testY11 165 113) 1467722 4800 proof11_165item246)
    (span_checked9 (testY11 165 113) 1472522 4800 proof11_165item247))))))
    (span_join9 (testY11 165 113) 1477322 1520522 1568522
    (span_join9 (testY11 165 113) 1477322 1496522 1520522
    (span_join9 (testY11 165 113) 1477322 1486922 1496522
    (span_join9 (testY11 165 113) 1477322 1482122 1486922
    (span_checked9 (testY11 165 113) 1477322 4800 proof11_165item248)
    (span_checked9 (testY11 165 113) 1482122 4800 proof11_165item249))
    (span_join9 (testY11 165 113) 1486922 1491722 1496522
    (span_checked9 (testY11 165 113) 1486922 4800 proof11_165item250)
    (span_checked9 (testY11 165 113) 1491722 4800 proof11_165item251)))
    (span_join9 (testY11 165 113) 1496522 1506122 1520522
    (span_join9 (testY11 165 113) 1496522 1501322 1506122
    (span_checked9 (testY11 165 113) 1496522 4800 proof11_165item252)
    (span_checked9 (testY11 165 113) 1501322 4800 proof11_165item253))
    (span_join9 (testY11 165 113) 1506122 1510922 1520522
    (span_checked9 (testY11 165 113) 1506122 4800 proof11_165item254)
    (span_join9 (testY11 165 113) 1510922 1515722 1520522
    (span_checked9 (testY11 165 113) 1510922 4800 proof11_165item255)
    (span_checked9 (testY11 165 113) 1515722 4800 proof11_165item256)))))
    (span_join9 (testY11 165 113) 1520522 1544522 1568522
    (span_join9 (testY11 165 113) 1520522 1530122 1544522
    (span_join9 (testY11 165 113) 1520522 1525322 1530122
    (span_checked9 (testY11 165 113) 1520522 4800 proof11_165item257)
    (span_checked9 (testY11 165 113) 1525322 4800 proof11_165item258))
    (span_join9 (testY11 165 113) 1530122 1534922 1544522
    (span_checked9 (testY11 165 113) 1530122 4800 proof11_165item259)
    (span_join9 (testY11 165 113) 1534922 1539722 1544522
    (span_checked9 (testY11 165 113) 1534922 4800 proof11_165item260)
    (span_checked9 (testY11 165 113) 1539722 4800 proof11_165item261))))
    (span_join9 (testY11 165 113) 1544522 1554122 1568522
    (span_join9 (testY11 165 113) 1544522 1549322 1554122
    (span_checked9 (testY11 165 113) 1544522 4800 proof11_165item262)
    (span_checked9 (testY11 165 113) 1549322 4800 proof11_165item263))
    (span_join9 (testY11 165 113) 1554122 1558922 1568522
    (span_checked9 (testY11 165 113) 1554122 4800 proof11_165item264)
    (span_join9 (testY11 165 113) 1558922 1563722 1568522
    (span_checked9 (testY11 165 113) 1558922 4800 proof11_165item265)
    (span_checked9 (testY11 165 113) 1563722 4800 proof11_165item266)))))))
    (span_join9 (testY11 165 113) 1568522 1659722 1750336
    (span_join9 (testY11 165 113) 1568522 1611722 1659722
    (span_join9 (testY11 165 113) 1568522 1587722 1611722
    (span_join9 (testY11 165 113) 1568522 1578122 1587722
    (span_join9 (testY11 165 113) 1568522 1573322 1578122
    (span_checked9 (testY11 165 113) 1568522 4800 proof11_165item267)
    (span_checked9 (testY11 165 113) 1573322 4800 proof11_165item268))
    (span_join9 (testY11 165 113) 1578122 1582922 1587722
    (span_checked9 (testY11 165 113) 1578122 4800 proof11_165item269)
    (span_checked9 (testY11 165 113) 1582922 4800 proof11_165item270)))
    (span_join9 (testY11 165 113) 1587722 1597322 1611722
    (span_join9 (testY11 165 113) 1587722 1592522 1597322
    (span_checked9 (testY11 165 113) 1587722 4800 proof11_165item271)
    (span_checked9 (testY11 165 113) 1592522 4800 proof11_165item272))
    (span_join9 (testY11 165 113) 1597322 1602122 1611722
    (span_checked9 (testY11 165 113) 1597322 4800 proof11_165item273)
    (span_join9 (testY11 165 113) 1602122 1606922 1611722
    (span_checked9 (testY11 165 113) 1602122 4800 proof11_165item274)
    (span_checked9 (testY11 165 113) 1606922 4800 proof11_165item275)))))
    (span_join9 (testY11 165 113) 1611722 1635722 1659722
    (span_join9 (testY11 165 113) 1611722 1621322 1635722
    (span_join9 (testY11 165 113) 1611722 1616522 1621322
    (span_checked9 (testY11 165 113) 1611722 4800 proof11_165item276)
    (span_checked9 (testY11 165 113) 1616522 4800 proof11_165item277))
    (span_join9 (testY11 165 113) 1621322 1626122 1635722
    (span_checked9 (testY11 165 113) 1621322 4800 proof11_165item278)
    (span_join9 (testY11 165 113) 1626122 1630922 1635722
    (span_checked9 (testY11 165 113) 1626122 4800 proof11_165item279)
    (span_checked9 (testY11 165 113) 1630922 4800 proof11_165item280))))
    (span_join9 (testY11 165 113) 1635722 1645322 1659722
    (span_join9 (testY11 165 113) 1635722 1640522 1645322
    (span_checked9 (testY11 165 113) 1635722 4800 proof11_165item281)
    (span_checked9 (testY11 165 113) 1640522 4800 proof11_165item282))
    (span_join9 (testY11 165 113) 1645322 1650122 1659722
    (span_checked9 (testY11 165 113) 1645322 4800 proof11_165item283)
    (span_join9 (testY11 165 113) 1650122 1654922 1659722
    (span_checked9 (testY11 165 113) 1650122 4800 proof11_165item284)
    (span_checked9 (testY11 165 113) 1654922 4800 proof11_165item285))))))
    (span_join9 (testY11 165 113) 1659722 1702922 1750336
    (span_join9 (testY11 165 113) 1659722 1678922 1702922
    (span_join9 (testY11 165 113) 1659722 1669322 1678922
    (span_join9 (testY11 165 113) 1659722 1664522 1669322
    (span_checked9 (testY11 165 113) 1659722 4800 proof11_165item286)
    (span_checked9 (testY11 165 113) 1664522 4800 proof11_165item287))
    (span_join9 (testY11 165 113) 1669322 1674122 1678922
    (span_checked9 (testY11 165 113) 1669322 4800 proof11_165item288)
    (span_checked9 (testY11 165 113) 1674122 4800 proof11_165item289)))
    (span_join9 (testY11 165 113) 1678922 1688522 1702922
    (span_join9 (testY11 165 113) 1678922 1683722 1688522
    (span_checked9 (testY11 165 113) 1678922 4800 proof11_165item290)
    (span_checked9 (testY11 165 113) 1683722 4800 proof11_165item291))
    (span_join9 (testY11 165 113) 1688522 1693322 1702922
    (span_checked9 (testY11 165 113) 1688522 4800 proof11_165item292)
    (span_join9 (testY11 165 113) 1693322 1698122 1702922
    (span_checked9 (testY11 165 113) 1693322 4800 proof11_165item293)
    (span_checked9 (testY11 165 113) 1698122 4800 proof11_165item294)))))
    (span_join9 (testY11 165 113) 1702922 1726922 1750336
    (span_join9 (testY11 165 113) 1702922 1712522 1726922
    (span_join9 (testY11 165 113) 1702922 1707722 1712522
    (span_checked9 (testY11 165 113) 1702922 4800 proof11_165item295)
    (span_checked9 (testY11 165 113) 1707722 4800 proof11_165item296))
    (span_join9 (testY11 165 113) 1712522 1717322 1726922
    (span_checked9 (testY11 165 113) 1712522 4800 proof11_165item297)
    (span_join9 (testY11 165 113) 1717322 1722122 1726922
    (span_checked9 (testY11 165 113) 1717322 4800 proof11_165item298)
    (span_checked9 (testY11 165 113) 1722122 4800 proof11_165item299))))
    (span_join9 (testY11 165 113) 1726922 1736522 1750336
    (span_join9 (testY11 165 113) 1726922 1731722 1736522
    (span_checked9 (testY11 165 113) 1726922 4800 proof11_165item300)
    (span_checked9 (testY11 165 113) 1731722 4800 proof11_165item301))
    (span_join9 (testY11 165 113) 1736522 1741322 1750336
    (span_checked9 (testY11 165 113) 1736522 4800 proof11_165item302)
    (span_join9 (testY11 165 113) 1741322 1746122 1750336
    (span_checked9 (testY11 165 113) 1741322 4800 proof11_165item303)
    (span_checked9 (testY11 165 113) 1746122 4214 proof11_165item304)))))))))))
    (span_checked9 (testX11 165) 56 12 proof11_165item305)))
    (span_join9 (testX11 165) 68 112 339
    (span_join9 (testX11 165) 68 82 112
    (span_checked9 (testX11 165) 68 14 proof11_165item306)
    (span_checked9 (testX11 165) 82 30 proof11_165item307))
    (span_join9 (testX11 165) 112 164 339
    (span_checked9 (testX11 165) 112 52 proof11_165item308)
    (span_checked9 (testX11 165) 164 175 proof11_165item309))))

theorem hiLevel11_92 : Span9 highLayer11 92 93 :=
  spanHigh11 92 189 (by decide +kernel)
  (span_join9 (testHigh11 92) 0 95 189
    (span_checked9 (testHigh11 92) 0 95 hi11_92item0)
    (span_checked9 (testHigh11 92) 95 94 hi11_92item1))

theorem hiLevel11_93 : Span9 highLayer11 93 94 :=
  spanHigh11 93 191 (by decide +kernel)
  (span_join9 (testHigh11 93) 0 80 191
    (span_checked9 (testHigh11 93) 0 80 hi11_92item2)
    (span_checked9 (testHigh11 93) 80 111 hi11_92item3))

theorem hiLevel11_94 : Span9 highLayer11 94 95 :=
  spanHigh11 94 193 (by decide +kernel)
  (span_join9 (testHigh11 94) 0 68 193
    (span_checked9 (testHigh11 94) 0 68 hi11_92item4)
    (span_checked9 (testHigh11 94) 68 125 hi11_92item5))

theorem hiLevel11_95 : Span9 highLayer11 95 96 :=
  spanHigh11 95 195 (by decide +kernel)
  (span_join9 (testHigh11 95) 0 53 195
    (span_checked9 (testHigh11 95) 0 53 hi11_92item6)
    (span_checked9 (testHigh11 95) 53 142 hi11_92item7))

theorem hiLevel11_96 : Span9 highLayer11 96 97 :=
  spanHigh11 96 197 (by decide +kernel)
  (span_join9 (testHigh11 96) 0 49 197
    (span_checked9 (testHigh11 96) 0 49 hi11_92item8)
    (span_checked9 (testHigh11 96) 49 148 hi11_92item9))

theorem hiLevel11_97 : Span9 highLayer11 97 98 :=
  spanHigh11 97 199 (by decide +kernel)
  (span_join9 (testHigh11 97) 0 33 199
    (span_join9 (testHigh11 97) 0 32 33
    (span_checked9 (testHigh11 97) 0 32 hi11_92item10)
    (spanHighOfBlock11 97 32 67 201 (by decide +kernel)
    (span_checked9 (yBlock11 97 67) 0 201 hi11_92item11)))
    (span_join9 (testHigh11 97) 33 88 199
    (span_checked9 (testHigh11 97) 33 55 hi11_92item12)
    (span_checked9 (testHigh11 97) 88 111 hi11_92item13)))

theorem hiLevel11_98 : Span9 highLayer11 98 99 :=
  spanHigh11 98 201 (by decide +kernel)
  (span_join9 (testHigh11 98) 0 95 201
    (span_checked9 (testHigh11 98) 0 95 hi11_92item14)
    (span_checked9 (testHigh11 98) 95 106 hi11_92item15))

theorem hiLevel11_99 : Span9 highLayer11 99 100 :=
  spanHigh11 99 203 (by decide +kernel)
  (span_join9 (testHigh11 99) 0 73 203
    (span_checked9 (testHigh11 99) 0 73 hi11_92item16)
    (span_checked9 (testHigh11 99) 73 130 hi11_92item17))

theorem hiLevel11_100 : Span9 highLayer11 100 101 :=
  spanHigh11 100 205 (by decide +kernel)
  (span_join9 (testHigh11 100) 0 64 205
    (span_checked9 (testHigh11 100) 0 64 hi11_92item18)
    (span_checked9 (testHigh11 100) 64 141 hi11_92item19))

theorem hiLevel11_101 : Span9 highLayer11 101 102 :=
  spanHigh11 101 207 (by decide +kernel)
  (span_join9 (testHigh11 101) 0 49 207
    (span_checked9 (testHigh11 101) 0 49 hi11_92item20)
    (span_checked9 (testHigh11 101) 49 158 hi11_92item21))

theorem hiLevel11_102 : Span9 highLayer11 102 103 :=
  spanHigh11 102 209 (by decide +kernel)
  (span_join9 (testHigh11 102) 0 35 209
    (span_checked9 (testHigh11 102) 0 35 hi11_92item22)
    (span_join9 (testHigh11 102) 35 77 209
    (span_checked9 (testHigh11 102) 35 42 hi11_92item23)
    (span_checked9 (testHigh11 102) 77 132 hi11_92item24)))

theorem hiLevel11_103 : Span9 highLayer11 103 104 :=
  spanHigh11 103 211 (by decide +kernel)
  (span_join9 (testHigh11 103) 0 35 211
    (span_join9 (testHigh11 103) 0 34 35
    (span_checked9 (testHigh11 103) 0 34 hi11_92item25)
    (spanHighOfBlock11 103 34 71 275 (by decide +kernel)
    (span_join9 (yBlock11 103 71) 0 256 275
    (span_checked9 (yBlock11 103 71) 0 256 hi11_92item26)
    (span_checked9 (yBlock11 103 71) 256 19 hi11_92item27))))
    (span_join9 (testHigh11 103) 35 67 211
    (span_checked9 (testHigh11 103) 35 32 hi11_92item28)
    (span_checked9 (testHigh11 103) 67 144 hi11_92item29)))

theorem hiLevel11_104 : Span9 highLayer11 104 105 :=
  spanHigh11 104 213 (by decide +kernel)
  (span_join9 (testHigh11 104) 0 82 213
    (span_checked9 (testHigh11 104) 0 82 hi11_92item30)
    (span_checked9 (testHigh11 104) 82 131 hi11_92item31))

theorem hiLevel11_105 : Span9 highLayer11 105 106 :=
  spanHigh11 105 216 (by decide +kernel)
  (span_join9 (testHigh11 105) 0 38 216
    (span_checked9 (testHigh11 105) 0 38 hi11_92item32)
    (span_join9 (testHigh11 105) 38 112 216
    (span_checked9 (testHigh11 105) 38 74 hi11_92item33)
    (span_checked9 (testHigh11 105) 112 104 hi11_92item34)))

theorem hiLevel11_106 : Span9 highLayer11 106 107 :=
  spanHigh11 106 218 (by decide +kernel)
  (span_join9 (testHigh11 106) 0 36 218
    (span_join9 (testHigh11 106) 0 35 36
    (span_checked9 (testHigh11 106) 0 35 hi11_92item35)
    (spanHighOfBlock11 106 35 73 326 (by decide +kernel)
    (span_join9 (yBlock11 106 73) 0 256 326
    (span_checked9 (yBlock11 106 73) 0 256 hi11_92item36)
    (span_checked9 (yBlock11 106 73) 256 70 hi11_92item37))))
    (span_join9 (testHigh11 106) 36 182 218
    (span_checked9 (testHigh11 106) 36 146 hi11_92item38)
    (span_checked9 (testHigh11 106) 182 36 hi11_92item39)))

theorem hiLevel11_107 : Span9 highLayer11 107 108 :=
  spanHigh11 107 220 (by decide +kernel)
  (span_checked9 (testHigh11 107) 0 220 hi11_92item40)

theorem hiLevel11_108 : Span9 highLayer11 108 109 := by
  intro i hl hu
  rw [show i=108 by omega]
  exact hi11_92item41

theorem hiLevel11_109 : Span9 highLayer11 109 110 := by
  intro i hl hu
  rw [show i=109 by omega]
  exact hi11_92item42

theorem hiLevel11_110 : Span9 highLayer11 110 111 := by
  intro i hl hu
  rw [show i=110 by omega]
  exact hi11_92item43

theorem hiLevel11_111 : Span9 highLayer11 111 112 :=
  spanHigh11 111 228 (by decide +kernel)
  (span_checked9 (testHigh11 111) 0 228 hi11_92item44)

theorem hiLevel11_112 : Span9 highLayer11 112 113 :=
  spanHigh11 112 230 (by decide +kernel)
  (span_checked9 (testHigh11 112) 0 230 hi11_92item45)

theorem hiLevel11_113 : Span9 highLayer11 113 114 :=
  spanHigh11 113 232 (by decide +kernel)
  (span_join9 (testHigh11 113) 0 43 232
    (span_checked9 (testHigh11 113) 0 43 hi11_92item46)
    (span_checked9 (testHigh11 113) 43 189 hi11_92item47))

theorem hiLevel11_114 : Span9 highLayer11 114 115 :=
  spanHigh11 114 234 (by decide +kernel)
  (span_join9 (testHigh11 114) 0 38 234
    (span_checked9 (testHigh11 114) 0 38 hi11_92item48)
    (span_join9 (testHigh11 114) 38 39 234
    (spanHighOfBlock11 114 38 79 182 (by decide +kernel)
    (span_checked9 (yBlock11 114 79) 0 182 hi11_92item49))
    (span_checked9 (testHigh11 114) 39 195 hi11_92item50)))

theorem hiLevel11_115 : Span9 highLayer11 115 116 :=
  spanHigh11 115 236 (by decide +kernel)
  (span_join9 (testHigh11 115) 0 38 236
    (span_checked9 (testHigh11 115) 0 38 hi11_92item51)
    (span_join9 (testHigh11 115) 38 39 236
    (spanHighOfBlock11 115 38 79 599 (by decide +kernel)
    (span_join9 (yBlock11 115 79) 0 256 599
    (span_checked9 (yBlock11 115 79) 0 256 hi11_92item52)
    (span_join9 (yBlock11 115 79) 256 512 599
    (span_checked9 (yBlock11 115 79) 256 256 hi11_92item53)
    (span_checked9 (yBlock11 115 79) 512 87 hi11_92item54))))
    (span_checked9 (testHigh11 115) 39 197 hi11_92item55)))

theorem hiLevel11_116 : Span9 highLayer11 116 117 := by
  intro i hl hu
  rw [show i=116 by omega]
  exact hi11_92item56

theorem hiLevel11_117 : Span9 highLayer11 117 118 := by
  intro i hl hu
  rw [show i=117 by omega]
  exact hi11_92item57

theorem hiLevel11_118 : Span9 highLayer11 118 119 :=
  spanHigh11 118 242 (by decide +kernel)
  (span_checked9 (testHigh11 118) 0 242 hi11_92item58)

theorem hiLevel11_119 : Span9 highLayer11 119 120 :=
  spanHigh11 119 244 (by decide +kernel)
  (span_join9 (testHigh11 119) 0 145 244
    (span_checked9 (testHigh11 119) 0 145 hi11_92item59)
    (span_checked9 (testHigh11 119) 145 99 hi11_92item60))

theorem hiLevel11_120 : Span9 highLayer11 120 121 := by
  intro i hl hu
  rw [show i=120 by omega]
  exact hi11_92item61

theorem hiLevel11_121 : Span9 highLayer11 121 122 := by
  intro i hl hu
  rw [show i=121 by omega]
  exact hi11_92item62

theorem hiLevel11_122 : Span9 highLayer11 122 123 := by
  intro i hl hu
  rw [show i=122 by omega]
  exact hi11_92item63

theorem hiLevel11_123 : Span9 highLayer11 123 124 := by
  intro i hl hu
  rw [show i=123 by omega]
  exact hi11_92item64

theorem hiLevel11_124 : Span9 highLayer11 124 125 := by
  intro i hl hu
  rw [show i=124 by omega]
  exact hi11_92item65

theorem hiLevel11_125 : Span9 highLayer11 125 126 := by
  intro i hl hu
  rw [show i=125 by omega]
  exact hi11_92item66

theorem hiLevel11_126 : Span9 highLayer11 126 127 := by
  intro i hl hu
  rw [show i=126 by omega]
  exact hi11_92item67

theorem hiLevel11_127 : Span9 highLayer11 127 128 :=
  spanHigh11 127 261 (by decide +kernel)
  (span_checked9 (testHigh11 127) 0 261 hi11_92item68)

theorem hiLevel11_128 : Span9 highLayer11 128 129 :=
  spanHigh11 128 263 (by decide +kernel)
  (span_join9 (testHigh11 128) 0 43 263
    (span_checked9 (testHigh11 128) 0 43 hi11_92item69)
    (span_join9 (testHigh11 128) 43 44 263
    (spanHighOfBlock11 128 43 89 164 (by decide +kernel)
    (span_checked9 (yBlock11 128 89) 0 164 hi11_92item70))
    (span_checked9 (testHigh11 128) 44 219 hi11_92item71)))

theorem hiLevel11_129 : Span9 highLayer11 129 130 :=
  spanHigh11 129 265 (by decide +kernel)
  (span_join9 (testHigh11 129) 0 43 265
    (span_checked9 (testHigh11 129) 0 43 hi11_92item72)
    (span_join9 (testHigh11 129) 43 44 265
    (spanHighOfBlock11 129 43 89 327 (by decide +kernel)
    (span_join9 (yBlock11 129 89) 0 256 327
    (span_checked9 (yBlock11 129 89) 0 256 hi11_92item73)
    (span_checked9 (yBlock11 129 89) 256 71 hi11_92item74)))
    (span_checked9 (testHigh11 129) 44 221 hi11_92item75)))

theorem hiLevel11_131 : Span9 highLayer11 131 132 := by
  intro i hl hu
  rw [show i=131 by omega]
  exact hi11_131item0

theorem hiLevel11_132 : Span9 highLayer11 132 133 := by
  intro i hl hu
  rw [show i=132 by omega]
  exact hi11_131item1

theorem hiLevel11_133 : Span9 highLayer11 133 134 := by
  intro i hl hu
  rw [show i=133 by omega]
  exact hi11_131item2

theorem hiLevel11_134 : Span9 highLayer11 134 135 := by
  intro i hl hu
  rw [show i=134 by omega]
  exact hi11_131item3

theorem hiLevel11_135 : Span9 highLayer11 135 136 := by
  intro i hl hu
  rw [show i=135 by omega]
  exact hi11_131item4

theorem hiLevel11_136 : Span9 highLayer11 136 137 := by
  intro i hl hu
  rw [show i=136 by omega]
  exact hi11_131item5

theorem hiLevel11_137 : Span9 highLayer11 137 138 := by
  intro i hl hu
  rw [show i=137 by omega]
  exact hi11_131item6

theorem hiLevel11_138 : Span9 highLayer11 138 139 := by
  intro i hl hu
  rw [show i=138 by omega]
  exact hi11_131item7

theorem hiLevel11_139 : Span9 highLayer11 139 140 := by
  intro i hl hu
  rw [show i=139 by omega]
  exact hi11_131item8

theorem hiLevel11_140 : Span9 highLayer11 140 141 := by
  intro i hl hu
  rw [show i=140 by omega]
  exact hi11_131item9

theorem hiLevel11_141 : Span9 highLayer11 141 142 :=
  spanHigh11 141 290 (by decide +kernel)
  (span_join9 (testHigh11 141) 0 47 290
    (span_checked9 (testHigh11 141) 0 47 hi11_131item10)
    (span_join9 (testHigh11 141) 47 48 290
    (spanHighOfBlock11 141 47 97 577 (by decide +kernel)
    (span_join9 (yBlock11 141 97) 0 256 577
    (span_checked9 (yBlock11 141 97) 0 256 hi11_131item11)
    (span_join9 (yBlock11 141 97) 256 512 577
    (span_checked9 (yBlock11 141 97) 256 256 hi11_131item12)
    (span_checked9 (yBlock11 141 97) 512 65 hi11_131item13))))
    (span_checked9 (testHigh11 141) 48 242 hi11_131item14)))

theorem hiLevel11_142 : Span9 highLayer11 142 143 := by
  intro i hl hu
  rw [show i=142 by omega]
  exact hi11_131item15

theorem hiLevel11_143 : Span9 highLayer11 143 144 := by
  intro i hl hu
  rw [show i=143 by omega]
  exact hi11_131item16

theorem hiLevel11_144 : Span9 highLayer11 144 145 := by
  intro i hl hu
  rw [show i=144 by omega]
  exact hi11_131item17

theorem hiLevel11_145 : Span9 highLayer11 145 146 := by
  intro i hl hu
  rw [show i=145 by omega]
  exact hi11_131item18

theorem hiLevel11_146 : Span9 highLayer11 146 147 := by
  intro i hl hu
  rw [show i=146 by omega]
  exact hi11_131item19

theorem hiLevel11_147 : Span9 highLayer11 147 148 :=
  spanHigh11 147 302 (by decide +kernel)
  (span_join9 (testHigh11 147) 0 49 302
    (span_checked9 (testHigh11 147) 0 49 hi11_131item20)
    (span_join9 (testHigh11 147) 49 50 302
    (spanHighOfBlock11 147 49 101 826 (by decide +kernel)
    (span_join9 (yBlock11 147 101) 0 512 826
    (span_join9 (yBlock11 147 101) 0 256 512
    (span_checked9 (yBlock11 147 101) 0 256 hi11_131item21)
    (span_checked9 (yBlock11 147 101) 256 256 hi11_131item22))
    (span_join9 (yBlock11 147 101) 512 768 826
    (span_checked9 (yBlock11 147 101) 512 256 hi11_131item23)
    (span_checked9 (yBlock11 147 101) 768 58 hi11_131item24))))
    (span_checked9 (testHigh11 147) 50 252 hi11_131item25)))

theorem hiLevel11_148 : Span9 highLayer11 148 149 := by
  intro i hl hu
  rw [show i=148 by omega]
  exact hi11_131item26

theorem hiLevel11_149 : Span9 highLayer11 149 150 := by
  intro i hl hu
  rw [show i=149 by omega]
  exact hi11_131item27

theorem hiLevel11_150 : Span9 highLayer11 150 151 :=
  spanHigh11 150 308 (by decide +kernel)
  (span_join9 (testHigh11 150) 0 50 308
    (span_checked9 (testHigh11 150) 0 50 hi11_131item28)
    (span_join9 (testHigh11 150) 50 51 308
    (spanHighOfBlock11 150 50 103 1022 (by decide +kernel)
    (span_join9 (yBlock11 150 103) 0 512 1022
    (span_join9 (yBlock11 150 103) 0 256 512
    (span_checked9 (yBlock11 150 103) 0 256 hi11_131item29)
    (span_checked9 (yBlock11 150 103) 256 256 hi11_131item30))
    (span_join9 (yBlock11 150 103) 512 768 1022
    (span_checked9 (yBlock11 150 103) 512 256 hi11_131item31)
    (span_checked9 (yBlock11 150 103) 768 254 hi11_131item32))))
    (span_checked9 (testHigh11 150) 51 257 hi11_131item33)))

theorem hiLevel11_151 : Span9 highLayer11 151 152 := by
  intro i hl hu
  rw [show i=151 by omega]
  exact hi11_131item34

theorem hiLevel11_152 : Span9 highLayer11 152 153 := by
  intro i hl hu
  rw [show i=152 by omega]
  exact hi11_131item35

theorem hiLevel11_153 : Span9 highLayer11 153 154 := by
  intro i hl hu
  rw [show i=153 by omega]
  exact hi11_131item36

theorem hiLevel11_154 : Span9 highLayer11 154 155 := by
  intro i hl hu
  rw [show i=154 by omega]
  exact hi11_131item37

theorem hiLevel11_155 : Span9 highLayer11 155 156 := by
  intro i hl hu
  rw [show i=155 by omega]
  exact hi11_131item38

theorem hiLevel11_156 : Span9 highLayer11 156 157 :=
  spanHigh11 156 320 (by decide +kernel)
  (span_join9 (testHigh11 156) 0 52 320
    (span_checked9 (testHigh11 156) 0 52 hi11_131item39)
    (span_join9 (testHigh11 156) 52 53 320
    (spanHighOfBlock11 156 52 107 1777 (by decide +kernel)
    (span_join9 (yBlock11 156 107) 0 768 1777
    (span_join9 (yBlock11 156 107) 0 256 768
    (span_checked9 (yBlock11 156 107) 0 256 hi11_131item40)
    (span_join9 (yBlock11 156 107) 256 512 768
    (span_checked9 (yBlock11 156 107) 256 256 hi11_131item41)
    (span_checked9 (yBlock11 156 107) 512 256 hi11_131item42)))
    (span_join9 (yBlock11 156 107) 768 1280 1777
    (span_join9 (yBlock11 156 107) 768 1024 1280
    (span_checked9 (yBlock11 156 107) 768 256 hi11_131item43)
    (span_checked9 (yBlock11 156 107) 1024 256 hi11_131item44))
    (span_join9 (yBlock11 156 107) 1280 1536 1777
    (span_checked9 (yBlock11 156 107) 1280 256 hi11_131item45)
    (span_checked9 (yBlock11 156 107) 1536 241 hi11_131item46)))))
    (span_checked9 (testHigh11 156) 53 267 hi11_131item47)))

theorem hiLevel11_157 : Span9 highLayer11 157 158 := by
  intro i hl hu
  rw [show i=157 by omega]
  exact hi11_131item48

theorem hiLevel11_158 : Span9 highLayer11 158 159 := by
  intro i hl hu
  rw [show i=158 by omega]
  exact hi11_131item49

theorem hiLevel11_159 : Span9 highLayer11 159 160 :=
  spanHigh11 159 327 (by decide +kernel)
  (span_join9 (testHigh11 159) 0 53 327
    (span_checked9 (testHigh11 159) 0 53 hi11_131item50)
    (span_join9 (testHigh11 159) 53 54 327
    (spanHighOfBlock11 159 53 109 2652 (by decide +kernel)
    (span_join9 (yBlock11 159 109) 0 1280 2652
    (span_join9 (yBlock11 159 109) 0 512 1280
    (span_join9 (yBlock11 159 109) 0 256 512
    (span_checked9 (yBlock11 159 109) 0 256 hi11_131item51)
    (span_checked9 (yBlock11 159 109) 256 256 hi11_131item52))
    (span_join9 (yBlock11 159 109) 512 768 1280
    (span_checked9 (yBlock11 159 109) 512 256 hi11_131item53)
    (span_join9 (yBlock11 159 109) 768 1024 1280
    (span_checked9 (yBlock11 159 109) 768 256 hi11_131item54)
    (span_checked9 (yBlock11 159 109) 1024 256 hi11_131item55))))
    (span_join9 (yBlock11 159 109) 1280 2048 2652
    (span_join9 (yBlock11 159 109) 1280 1536 2048
    (span_checked9 (yBlock11 159 109) 1280 256 hi11_131item56)
    (span_join9 (yBlock11 159 109) 1536 1792 2048
    (span_checked9 (yBlock11 159 109) 1536 256 hi11_131item57)
    (span_checked9 (yBlock11 159 109) 1792 256 hi11_131item58)))
    (span_join9 (yBlock11 159 109) 2048 2304 2652
    (span_checked9 (yBlock11 159 109) 2048 256 hi11_131item59)
    (span_join9 (yBlock11 159 109) 2304 2560 2652
    (span_checked9 (yBlock11 159 109) 2304 256 hi11_131item60)
    (span_checked9 (yBlock11 159 109) 2560 92 hi11_131item61))))))
    (span_checked9 (testHigh11 159) 54 273 hi11_131item62)))

theorem hiLevel11_160 : Span9 highLayer11 160 161 := by
  intro i hl hu
  rw [show i=160 by omega]
  exact hi11_131item63

theorem hiLevel11_161 : Span9 highLayer11 161 162 := by
  intro i hl hu
  rw [show i=161 by omega]
  exact hi11_131item64

theorem hiLevel11_162 : Span9 highLayer11 162 163 := by
  intro i hl hu
  rw [show i=162 by omega]
  exact hi11_131item65

theorem hiLevel11_163 : Span9 highLayer11 163 164 := by
  intro i hl hu
  rw [show i=163 by omega]
  exact hi11_131item66

theorem hiLevel11_164 : Span9 highLayer11 164 165 := by
  intro i hl hu
  rw [show i=164 by omega]
  exact hi11_131item67

theorem hiLevel11_166 : Span9 highLayer11 166 167 := by
  intro i hl hu
  rw [show i=166 by omega]
  exact hi11_166item0

theorem hiLevel11_167 : Span9 highLayer11 167 168 := by
  intro i hl hu
  rw [show i=167 by omega]
  exact hi11_166item1

theorem hiLevel11_168 : Span9 highLayer11 168 169 := by
  intro i hl hu
  rw [show i=168 by omega]
  exact hi11_166item2

theorem hiLevel11_169 : Span9 highLayer11 169 170 := by
  intro i hl hu
  rw [show i=169 by omega]
  exact hi11_166item3

theorem hiLevel11_170 : Span9 highLayer11 170 171 := by
  intro i hl hu
  rw [show i=170 by omega]
  exact hi11_166item4

theorem hiLevel11_171 : Span9 highLayer11 171 172 := by
  intro i hl hu
  rw [show i=171 by omega]
  exact hi11_166item5

theorem hiLevel11_172 : Span9 highLayer11 172 173 := by
  intro i hl hu
  rw [show i=172 by omega]
  exact hi11_166item6

theorem hiLevel11_173 : Span9 highLayer11 173 174 := by
  intro i hl hu
  rw [show i=173 by omega]
  exact hi11_166item7

theorem hiLevel11_174 : Span9 highLayer11 174 175 := by
  intro i hl hu
  rw [show i=174 by omega]
  exact hi11_166item8

theorem hiLevel11_175 : Span9 highLayer11 175 176 := by
  intro i hl hu
  rw [show i=175 by omega]
  exact hi11_166item9

theorem hiLevel11_176 : Span9 highLayer11 176 177 := by
  intro i hl hu
  rw [show i=176 by omega]
  exact hi11_166item10

theorem hiLevel11_177 : Span9 highLayer11 177 178 := by
  intro i hl hu
  rw [show i=177 by omega]
  exact hi11_166item11

theorem hiLevel11_178 : Span9 highLayer11 178 179 := by
  intro i hl hu
  rw [show i=178 by omega]
  exact hi11_166item12

theorem hiLevel11_179 : Span9 highLayer11 179 180 := by
  intro i hl hu
  rw [show i=179 by omega]
  exact hi11_166item13

theorem hiLevel11_180 : Span9 highLayer11 180 181 := by
  intro i hl hu
  rw [show i=180 by omega]
  exact hi11_166item14

theorem hiLevel11_181 : Span9 highLayer11 181 182 := by
  intro i hl hu
  rw [show i=181 by omega]
  exact hi11_166item15

theorem hiLevel11_182 : Span9 highLayer11 182 183 := by
  intro i hl hu
  rw [show i=182 by omega]
  exact hi11_166item16

theorem hiLevel11_183 : Span9 highLayer11 183 184 := by
  intro i hl hu
  rw [show i=183 by omega]
  exact hi11_166item17

theorem hiLevel11_184 : Span9 highLayer11 184 185 := by
  intro i hl hu
  rw [show i=184 by omega]
  exact hi11_166item18

theorem hiLevel11_185 : Span9 highLayer11 185 186 :=
  spanHigh11 185 380 (by decide +kernel)
  (span_checked9 (testHigh11 185) 0 380 hi11_166item19)

theorem hiLevel11_186 : Span9 highLayer11 186 187 := by
  intro i hl hu
  rw [show i=186 by omega]
  exact hi11_166item20

theorem hiLevel11_187 : Span9 highLayer11 187 188 := by
  intro i hl hu
  rw [show i=187 by omega]
  exact hi11_166item21

theorem hiLevel11_188 : Span9 highLayer11 188 189 := by
  intro i hl hu
  rw [show i=188 by omega]
  exact hi11_166item22

theorem hiLevel11_189 : Span9 highLayer11 189 190 := by
  intro i hl hu
  rw [show i=189 by omega]
  exact hi11_166item23

theorem hiLevel11_190 : Span9 highLayer11 190 191 := by
  intro i hl hu
  rw [show i=190 by omega]
  exact hi11_166item24

theorem hiLevel11_191 : Span9 highLayer11 191 192 :=
  spanHigh11 191 392 (by decide +kernel)
  (span_join9 (testHigh11 191) 0 64 392
    (span_checked9 (testHigh11 191) 0 64 hi11_166item25)
    (span_join9 (testHigh11 191) 64 65 392
    (spanHighOfBlock11 191 64 131 2671 (by decide +kernel)
    (span_join9 (yBlock11 191 131) 0 1280 2671
    (span_join9 (yBlock11 191 131) 0 512 1280
    (span_join9 (yBlock11 191 131) 0 256 512
    (span_checked9 (yBlock11 191 131) 0 256 hi11_166item26)
    (span_checked9 (yBlock11 191 131) 256 256 hi11_166item27))
    (span_join9 (yBlock11 191 131) 512 768 1280
    (span_checked9 (yBlock11 191 131) 512 256 hi11_166item28)
    (span_join9 (yBlock11 191 131) 768 1024 1280
    (span_checked9 (yBlock11 191 131) 768 256 hi11_166item29)
    (span_checked9 (yBlock11 191 131) 1024 256 hi11_166item30))))
    (span_join9 (yBlock11 191 131) 1280 2048 2671
    (span_join9 (yBlock11 191 131) 1280 1536 2048
    (span_checked9 (yBlock11 191 131) 1280 256 hi11_166item31)
    (span_join9 (yBlock11 191 131) 1536 1792 2048
    (span_checked9 (yBlock11 191 131) 1536 256 hi11_166item32)
    (span_checked9 (yBlock11 191 131) 1792 256 hi11_166item33)))
    (span_join9 (yBlock11 191 131) 2048 2304 2671
    (span_checked9 (yBlock11 191 131) 2048 256 hi11_166item34)
    (span_join9 (yBlock11 191 131) 2304 2560 2671
    (span_checked9 (yBlock11 191 131) 2304 256 hi11_166item35)
    (span_checked9 (yBlock11 191 131) 2560 111 hi11_166item36))))))
    (span_checked9 (testHigh11 191) 65 327 hi11_166item37)))

theorem hiLevel11_192 : Span9 highLayer11 192 193 := by
  intro i hl hu
  rw [show i=192 by omega]
  exact hi11_166item38

theorem hiLevel11_193 : Span9 highLayer11 193 194 := by
  intro i hl hu
  rw [show i=193 by omega]
  exact hi11_166item39

theorem hiLevel11_194 : Span9 highLayer11 194 195 := by
  intro i hl hu
  rw [show i=194 by omega]
  exact hi11_166item40

theorem hiLevel11_195 : Span9 highLayer11 195 196 := by
  intro i hl hu
  rw [show i=195 by omega]
  exact hi11_166item41

theorem hiLevel11_196 : Span9 highLayer11 196 197 := by
  intro i hl hu
  rw [show i=196 by omega]
  exact hi11_166item42

theorem hiLevel11_197 : Span9 highLayer11 197 198 := by
  intro i hl hu
  rw [show i=197 by omega]
  exact hi11_166item43

theorem hiLevel11_198 : Span9 highLayer11 198 199 := by
  intro i hl hu
  rw [show i=198 by omega]
  exact hi11_166item44

theorem hiLevel11_199 : Span9 highLayer11 199 200 :=
  spanHigh11 199 409 (by decide +kernel)
  (span_checked9 (testHigh11 199) 0 409 hi11_166item45)

theorem hiLevel11_200 : Span9 highLayer11 200 201 :=
  spanHigh11 200 411 (by decide +kernel)
  (span_join9 (testHigh11 200) 0 67 411
    (span_checked9 (testHigh11 200) 0 67 hi11_200item0)
    (span_join9 (testHigh11 200) 67 68 411
    (spanHighOfBlock11 200 67 137 34277 (by decide +kernel)
    (span_join9 (yBlock11 200 137) 0 17152 34277
    (span_join9 (yBlock11 200 137) 0 8448 17152
    (span_join9 (yBlock11 200 137) 0 4096 8448
    (span_join9 (yBlock11 200 137) 0 2048 4096
    (span_join9 (yBlock11 200 137) 0 1024 2048
    (span_join9 (yBlock11 200 137) 0 512 1024
    (span_join9 (yBlock11 200 137) 0 256 512
    (span_checked9 (yBlock11 200 137) 0 256 hi11_200item1)
    (span_checked9 (yBlock11 200 137) 256 256 hi11_200item2))
    (span_join9 (yBlock11 200 137) 512 768 1024
    (span_checked9 (yBlock11 200 137) 512 256 hi11_200item3)
    (span_checked9 (yBlock11 200 137) 768 256 hi11_200item4)))
    (span_join9 (yBlock11 200 137) 1024 1536 2048
    (span_join9 (yBlock11 200 137) 1024 1280 1536
    (span_checked9 (yBlock11 200 137) 1024 256 hi11_200item5)
    (span_checked9 (yBlock11 200 137) 1280 256 hi11_200item6))
    (span_join9 (yBlock11 200 137) 1536 1792 2048
    (span_checked9 (yBlock11 200 137) 1536 256 hi11_200item7)
    (span_checked9 (yBlock11 200 137) 1792 256 hi11_200item8))))
    (span_join9 (yBlock11 200 137) 2048 3072 4096
    (span_join9 (yBlock11 200 137) 2048 2560 3072
    (span_join9 (yBlock11 200 137) 2048 2304 2560
    (span_checked9 (yBlock11 200 137) 2048 256 hi11_200item9)
    (span_checked9 (yBlock11 200 137) 2304 256 hi11_200item10))
    (span_join9 (yBlock11 200 137) 2560 2816 3072
    (span_checked9 (yBlock11 200 137) 2560 256 hi11_200item11)
    (span_checked9 (yBlock11 200 137) 2816 256 hi11_200item12)))
    (span_join9 (yBlock11 200 137) 3072 3584 4096
    (span_join9 (yBlock11 200 137) 3072 3328 3584
    (span_checked9 (yBlock11 200 137) 3072 256 hi11_200item13)
    (span_checked9 (yBlock11 200 137) 3328 256 hi11_200item14))
    (span_join9 (yBlock11 200 137) 3584 3840 4096
    (span_checked9 (yBlock11 200 137) 3584 256 hi11_200item15)
    (span_checked9 (yBlock11 200 137) 3840 256 hi11_200item16)))))
    (span_join9 (yBlock11 200 137) 4096 6144 8448
    (span_join9 (yBlock11 200 137) 4096 5120 6144
    (span_join9 (yBlock11 200 137) 4096 4608 5120
    (span_join9 (yBlock11 200 137) 4096 4352 4608
    (span_checked9 (yBlock11 200 137) 4096 256 hi11_200item17)
    (span_checked9 (yBlock11 200 137) 4352 256 hi11_200item18))
    (span_join9 (yBlock11 200 137) 4608 4864 5120
    (span_checked9 (yBlock11 200 137) 4608 256 hi11_200item19)
    (span_checked9 (yBlock11 200 137) 4864 256 hi11_200item20)))
    (span_join9 (yBlock11 200 137) 5120 5632 6144
    (span_join9 (yBlock11 200 137) 5120 5376 5632
    (span_checked9 (yBlock11 200 137) 5120 256 hi11_200item21)
    (span_checked9 (yBlock11 200 137) 5376 256 hi11_200item22))
    (span_join9 (yBlock11 200 137) 5632 5888 6144
    (span_checked9 (yBlock11 200 137) 5632 256 hi11_200item23)
    (span_checked9 (yBlock11 200 137) 5888 256 hi11_200item24))))
    (span_join9 (yBlock11 200 137) 6144 7168 8448
    (span_join9 (yBlock11 200 137) 6144 6656 7168
    (span_join9 (yBlock11 200 137) 6144 6400 6656
    (span_checked9 (yBlock11 200 137) 6144 256 hi11_200item25)
    (span_checked9 (yBlock11 200 137) 6400 256 hi11_200item26))
    (span_join9 (yBlock11 200 137) 6656 6912 7168
    (span_checked9 (yBlock11 200 137) 6656 256 hi11_200item27)
    (span_checked9 (yBlock11 200 137) 6912 256 hi11_200item28)))
    (span_join9 (yBlock11 200 137) 7168 7680 8448
    (span_join9 (yBlock11 200 137) 7168 7424 7680
    (span_checked9 (yBlock11 200 137) 7168 256 hi11_200item29)
    (span_checked9 (yBlock11 200 137) 7424 256 hi11_200item30))
    (span_join9 (yBlock11 200 137) 7680 7936 8448
    (span_checked9 (yBlock11 200 137) 7680 256 hi11_200item31)
    (span_join9 (yBlock11 200 137) 7936 8192 8448
    (span_checked9 (yBlock11 200 137) 7936 256 hi11_200item32)
    (span_checked9 (yBlock11 200 137) 8192 256 hi11_200item33)))))))
    (span_join9 (yBlock11 200 137) 8448 12800 17152
    (span_join9 (yBlock11 200 137) 8448 10496 12800
    (span_join9 (yBlock11 200 137) 8448 9472 10496
    (span_join9 (yBlock11 200 137) 8448 8960 9472
    (span_join9 (yBlock11 200 137) 8448 8704 8960
    (span_checked9 (yBlock11 200 137) 8448 256 hi11_200item34)
    (span_checked9 (yBlock11 200 137) 8704 256 hi11_200item35))
    (span_join9 (yBlock11 200 137) 8960 9216 9472
    (span_checked9 (yBlock11 200 137) 8960 256 hi11_200item36)
    (span_checked9 (yBlock11 200 137) 9216 256 hi11_200item37)))
    (span_join9 (yBlock11 200 137) 9472 9984 10496
    (span_join9 (yBlock11 200 137) 9472 9728 9984
    (span_checked9 (yBlock11 200 137) 9472 256 hi11_200item38)
    (span_checked9 (yBlock11 200 137) 9728 256 hi11_200item39))
    (span_join9 (yBlock11 200 137) 9984 10240 10496
    (span_checked9 (yBlock11 200 137) 9984 256 hi11_200item40)
    (span_checked9 (yBlock11 200 137) 10240 256 hi11_200item41))))
    (span_join9 (yBlock11 200 137) 10496 11520 12800
    (span_join9 (yBlock11 200 137) 10496 11008 11520
    (span_join9 (yBlock11 200 137) 10496 10752 11008
    (span_checked9 (yBlock11 200 137) 10496 256 hi11_200item42)
    (span_checked9 (yBlock11 200 137) 10752 256 hi11_200item43))
    (span_join9 (yBlock11 200 137) 11008 11264 11520
    (span_checked9 (yBlock11 200 137) 11008 256 hi11_200item44)
    (span_checked9 (yBlock11 200 137) 11264 256 hi11_200item45)))
    (span_join9 (yBlock11 200 137) 11520 12032 12800
    (span_join9 (yBlock11 200 137) 11520 11776 12032
    (span_checked9 (yBlock11 200 137) 11520 256 hi11_200item46)
    (span_checked9 (yBlock11 200 137) 11776 256 hi11_200item47))
    (span_join9 (yBlock11 200 137) 12032 12288 12800
    (span_checked9 (yBlock11 200 137) 12032 256 hi11_200item48)
    (span_join9 (yBlock11 200 137) 12288 12544 12800
    (span_checked9 (yBlock11 200 137) 12288 256 hi11_200item49)
    (span_checked9 (yBlock11 200 137) 12544 256 hi11_200item50))))))
    (span_join9 (yBlock11 200 137) 12800 14848 17152
    (span_join9 (yBlock11 200 137) 12800 13824 14848
    (span_join9 (yBlock11 200 137) 12800 13312 13824
    (span_join9 (yBlock11 200 137) 12800 13056 13312
    (span_checked9 (yBlock11 200 137) 12800 256 hi11_200item51)
    (span_checked9 (yBlock11 200 137) 13056 256 hi11_200item52))
    (span_join9 (yBlock11 200 137) 13312 13568 13824
    (span_checked9 (yBlock11 200 137) 13312 256 hi11_200item53)
    (span_checked9 (yBlock11 200 137) 13568 256 hi11_200item54)))
    (span_join9 (yBlock11 200 137) 13824 14336 14848
    (span_join9 (yBlock11 200 137) 13824 14080 14336
    (span_checked9 (yBlock11 200 137) 13824 256 hi11_200item55)
    (span_checked9 (yBlock11 200 137) 14080 256 hi11_200item56))
    (span_join9 (yBlock11 200 137) 14336 14592 14848
    (span_checked9 (yBlock11 200 137) 14336 256 hi11_200item57)
    (span_checked9 (yBlock11 200 137) 14592 256 hi11_200item58))))
    (span_join9 (yBlock11 200 137) 14848 15872 17152
    (span_join9 (yBlock11 200 137) 14848 15360 15872
    (span_join9 (yBlock11 200 137) 14848 15104 15360
    (span_checked9 (yBlock11 200 137) 14848 256 hi11_200item59)
    (span_checked9 (yBlock11 200 137) 15104 256 hi11_200item60))
    (span_join9 (yBlock11 200 137) 15360 15616 15872
    (span_checked9 (yBlock11 200 137) 15360 256 hi11_200item61)
    (span_checked9 (yBlock11 200 137) 15616 256 hi11_200item62)))
    (span_join9 (yBlock11 200 137) 15872 16384 17152
    (span_join9 (yBlock11 200 137) 15872 16128 16384
    (span_checked9 (yBlock11 200 137) 15872 256 hi11_200item63)
    (span_checked9 (yBlock11 200 137) 16128 256 hi11_200item64))
    (span_join9 (yBlock11 200 137) 16384 16640 17152
    (span_checked9 (yBlock11 200 137) 16384 256 hi11_200item65)
    (span_join9 (yBlock11 200 137) 16640 16896 17152
    (span_checked9 (yBlock11 200 137) 16640 256 hi11_200item66)
    (span_checked9 (yBlock11 200 137) 16896 256 hi11_200item67))))))))
    (span_join9 (yBlock11 200 137) 17152 25600 34277
    (span_join9 (yBlock11 200 137) 17152 21248 25600
    (span_join9 (yBlock11 200 137) 17152 19200 21248
    (span_join9 (yBlock11 200 137) 17152 18176 19200
    (span_join9 (yBlock11 200 137) 17152 17664 18176
    (span_join9 (yBlock11 200 137) 17152 17408 17664
    (span_checked9 (yBlock11 200 137) 17152 256 hi11_200item68)
    (span_checked9 (yBlock11 200 137) 17408 256 hi11_200item69))
    (span_join9 (yBlock11 200 137) 17664 17920 18176
    (span_checked9 (yBlock11 200 137) 17664 256 hi11_200item70)
    (span_checked9 (yBlock11 200 137) 17920 256 hi11_200item71)))
    (span_join9 (yBlock11 200 137) 18176 18688 19200
    (span_join9 (yBlock11 200 137) 18176 18432 18688
    (span_checked9 (yBlock11 200 137) 18176 256 hi11_200item72)
    (span_checked9 (yBlock11 200 137) 18432 256 hi11_200item73))
    (span_join9 (yBlock11 200 137) 18688 18944 19200
    (span_checked9 (yBlock11 200 137) 18688 256 hi11_200item74)
    (span_checked9 (yBlock11 200 137) 18944 256 hi11_200item75))))
    (span_join9 (yBlock11 200 137) 19200 20224 21248
    (span_join9 (yBlock11 200 137) 19200 19712 20224
    (span_join9 (yBlock11 200 137) 19200 19456 19712
    (span_checked9 (yBlock11 200 137) 19200 256 hi11_200item76)
    (span_checked9 (yBlock11 200 137) 19456 256 hi11_200item77))
    (span_join9 (yBlock11 200 137) 19712 19968 20224
    (span_checked9 (yBlock11 200 137) 19712 256 hi11_200item78)
    (span_checked9 (yBlock11 200 137) 19968 256 hi11_200item79)))
    (span_join9 (yBlock11 200 137) 20224 20736 21248
    (span_join9 (yBlock11 200 137) 20224 20480 20736
    (span_checked9 (yBlock11 200 137) 20224 256 hi11_200item80)
    (span_checked9 (yBlock11 200 137) 20480 256 hi11_200item81))
    (span_join9 (yBlock11 200 137) 20736 20992 21248
    (span_checked9 (yBlock11 200 137) 20736 256 hi11_200item82)
    (span_checked9 (yBlock11 200 137) 20992 256 hi11_200item83)))))
    (span_join9 (yBlock11 200 137) 21248 23296 25600
    (span_join9 (yBlock11 200 137) 21248 22272 23296
    (span_join9 (yBlock11 200 137) 21248 21760 22272
    (span_join9 (yBlock11 200 137) 21248 21504 21760
    (span_checked9 (yBlock11 200 137) 21248 256 hi11_200item84)
    (span_checked9 (yBlock11 200 137) 21504 256 hi11_200item85))
    (span_join9 (yBlock11 200 137) 21760 22016 22272
    (span_checked9 (yBlock11 200 137) 21760 256 hi11_200item86)
    (span_checked9 (yBlock11 200 137) 22016 256 hi11_200item87)))
    (span_join9 (yBlock11 200 137) 22272 22784 23296
    (span_join9 (yBlock11 200 137) 22272 22528 22784
    (span_checked9 (yBlock11 200 137) 22272 256 hi11_200item88)
    (span_checked9 (yBlock11 200 137) 22528 256 hi11_200item89))
    (span_join9 (yBlock11 200 137) 22784 23040 23296
    (span_checked9 (yBlock11 200 137) 22784 256 hi11_200item90)
    (span_checked9 (yBlock11 200 137) 23040 256 hi11_200item91))))
    (span_join9 (yBlock11 200 137) 23296 24320 25600
    (span_join9 (yBlock11 200 137) 23296 23808 24320
    (span_join9 (yBlock11 200 137) 23296 23552 23808
    (span_checked9 (yBlock11 200 137) 23296 256 hi11_200item92)
    (span_checked9 (yBlock11 200 137) 23552 256 hi11_200item93))
    (span_join9 (yBlock11 200 137) 23808 24064 24320
    (span_checked9 (yBlock11 200 137) 23808 256 hi11_200item94)
    (span_checked9 (yBlock11 200 137) 24064 256 hi11_200item95)))
    (span_join9 (yBlock11 200 137) 24320 24832 25600
    (span_join9 (yBlock11 200 137) 24320 24576 24832
    (span_checked9 (yBlock11 200 137) 24320 256 hi11_200item96)
    (span_checked9 (yBlock11 200 137) 24576 256 hi11_200item97))
    (span_join9 (yBlock11 200 137) 24832 25088 25600
    (span_checked9 (yBlock11 200 137) 24832 256 hi11_200item98)
    (span_join9 (yBlock11 200 137) 25088 25344 25600
    (span_checked9 (yBlock11 200 137) 25088 256 hi11_200item99)
    (span_checked9 (yBlock11 200 137) 25344 256 hi11_200item100)))))))
    (span_join9 (yBlock11 200 137) 25600 29952 34277
    (span_join9 (yBlock11 200 137) 25600 27648 29952
    (span_join9 (yBlock11 200 137) 25600 26624 27648
    (span_join9 (yBlock11 200 137) 25600 26112 26624
    (span_join9 (yBlock11 200 137) 25600 25856 26112
    (span_checked9 (yBlock11 200 137) 25600 256 hi11_200item101)
    (span_checked9 (yBlock11 200 137) 25856 256 hi11_200item102))
    (span_join9 (yBlock11 200 137) 26112 26368 26624
    (span_checked9 (yBlock11 200 137) 26112 256 hi11_200item103)
    (span_checked9 (yBlock11 200 137) 26368 256 hi11_200item104)))
    (span_join9 (yBlock11 200 137) 26624 27136 27648
    (span_join9 (yBlock11 200 137) 26624 26880 27136
    (span_checked9 (yBlock11 200 137) 26624 256 hi11_200item105)
    (span_checked9 (yBlock11 200 137) 26880 256 hi11_200item106))
    (span_join9 (yBlock11 200 137) 27136 27392 27648
    (span_checked9 (yBlock11 200 137) 27136 256 hi11_200item107)
    (span_checked9 (yBlock11 200 137) 27392 256 hi11_200item108))))
    (span_join9 (yBlock11 200 137) 27648 28672 29952
    (span_join9 (yBlock11 200 137) 27648 28160 28672
    (span_join9 (yBlock11 200 137) 27648 27904 28160
    (span_checked9 (yBlock11 200 137) 27648 256 hi11_200item109)
    (span_checked9 (yBlock11 200 137) 27904 256 hi11_200item110))
    (span_join9 (yBlock11 200 137) 28160 28416 28672
    (span_checked9 (yBlock11 200 137) 28160 256 hi11_200item111)
    (span_checked9 (yBlock11 200 137) 28416 256 hi11_200item112)))
    (span_join9 (yBlock11 200 137) 28672 29184 29952
    (span_join9 (yBlock11 200 137) 28672 28928 29184
    (span_checked9 (yBlock11 200 137) 28672 256 hi11_200item113)
    (span_checked9 (yBlock11 200 137) 28928 256 hi11_200item114))
    (span_join9 (yBlock11 200 137) 29184 29440 29952
    (span_checked9 (yBlock11 200 137) 29184 256 hi11_200item115)
    (span_join9 (yBlock11 200 137) 29440 29696 29952
    (span_checked9 (yBlock11 200 137) 29440 256 hi11_200item116)
    (span_checked9 (yBlock11 200 137) 29696 256 hi11_200item117))))))
    (span_join9 (yBlock11 200 137) 29952 32000 34277
    (span_join9 (yBlock11 200 137) 29952 30976 32000
    (span_join9 (yBlock11 200 137) 29952 30464 30976
    (span_join9 (yBlock11 200 137) 29952 30208 30464
    (span_checked9 (yBlock11 200 137) 29952 256 hi11_200item118)
    (span_checked9 (yBlock11 200 137) 30208 256 hi11_200item119))
    (span_join9 (yBlock11 200 137) 30464 30720 30976
    (span_checked9 (yBlock11 200 137) 30464 256 hi11_200item120)
    (span_checked9 (yBlock11 200 137) 30720 256 hi11_200item121)))
    (span_join9 (yBlock11 200 137) 30976 31488 32000
    (span_join9 (yBlock11 200 137) 30976 31232 31488
    (span_checked9 (yBlock11 200 137) 30976 256 hi11_200item122)
    (span_checked9 (yBlock11 200 137) 31232 256 hi11_200item123))
    (span_join9 (yBlock11 200 137) 31488 31744 32000
    (span_checked9 (yBlock11 200 137) 31488 256 hi11_200item124)
    (span_checked9 (yBlock11 200 137) 31744 256 hi11_200item125))))
    (span_join9 (yBlock11 200 137) 32000 33024 34277
    (span_join9 (yBlock11 200 137) 32000 32512 33024
    (span_join9 (yBlock11 200 137) 32000 32256 32512
    (span_checked9 (yBlock11 200 137) 32000 256 hi11_200item126)
    (span_checked9 (yBlock11 200 137) 32256 256 hi11_200item127))
    (span_join9 (yBlock11 200 137) 32512 32768 33024
    (span_checked9 (yBlock11 200 137) 32512 256 hi11_200item128)
    (span_checked9 (yBlock11 200 137) 32768 256 hi11_200item129)))
    (span_join9 (yBlock11 200 137) 33024 33536 34277
    (span_join9 (yBlock11 200 137) 33024 33280 33536
    (span_checked9 (yBlock11 200 137) 33024 256 hi11_200item130)
    (span_checked9 (yBlock11 200 137) 33280 256 hi11_200item131))
    (span_join9 (yBlock11 200 137) 33536 33792 34277
    (span_checked9 (yBlock11 200 137) 33536 256 hi11_200item132)
    (span_join9 (yBlock11 200 137) 33792 34048 34277
    (span_checked9 (yBlock11 200 137) 33792 256 hi11_200item133)
    (span_checked9 (yBlock11 200 137) 34048 229 hi11_200item134))))))))))
    (span_checked9 (testHigh11 200) 68 343 hi11_200item135)))

theorem hiLevel11_201 : Span9 highLayer11 201 202 := by
  intro i hl hu
  rw [show i=201 by omega]
  exact hi11_201item0

theorem hiLevel11_202 : Span9 highLayer11 202 203 :=
  spanHigh11 202 415 (by decide +kernel)
  (span_checked9 (testHigh11 202) 0 415 hi11_201item1)

theorem hiLevel11_203 : Span9 highLayer11 203 204 := by
  intro i hl hu
  rw [show i=203 by omega]
  exact hi11_201item2

theorem hiLevel11_204 : Span9 highLayer11 204 205 := by
  intro i hl hu
  rw [show i=204 by omega]
  exact hi11_201item3

theorem hiLevel11_205 : Span9 highLayer11 205 206 := by
  intro i hl hu
  rw [show i=205 by omega]
  exact hi11_201item4

theorem hiLevel11_206 : Span9 highLayer11 206 207 := by
  intro i hl hu
  rw [show i=206 by omega]
  exact hi11_201item5

theorem hiLevel11_207 : Span9 highLayer11 207 208 := by
  intro i hl hu
  rw [show i=207 by omega]
  exact hi11_201item6

theorem hiLevel11_208 : Span9 highLayer11 208 209 := by
  intro i hl hu
  rw [show i=208 by omega]
  exact hi11_201item7

theorem hiLevel11_209 : Span9 highLayer11 209 210 := by
  intro i hl hu
  rw [show i=209 by omega]
  exact hi11_201item8

theorem hiLevel11_210 : Span9 highLayer11 210 211 := by
  intro i hl hu
  rw [show i=210 by omega]
  exact hi11_201item9

theorem hiLevel11_211 : Span9 highLayer11 211 212 := by
  intro i hl hu
  rw [show i=211 by omega]
  exact hi11_201item10

theorem hiLevel11_212 : Span9 highLayer11 212 213 := by
  intro i hl hu
  rw [show i=212 by omega]
  exact hi11_201item11

theorem hiLevel11_213 : Span9 highLayer11 213 214 := by
  intro i hl hu
  rw [show i=213 by omega]
  exact hi11_201item12

theorem hiLevel11_214 : Span9 highLayer11 214 215 := by
  intro i hl hu
  rw [show i=214 by omega]
  exact hi11_201item13

theorem hiLevel11_215 : Span9 highLayer11 215 216 := by
  intro i hl hu
  rw [show i=215 by omega]
  exact hi11_201item14

theorem hiLevel11_216 : Span9 highLayer11 216 217 :=
  spanHigh11 216 444 (by decide +kernel)
  (span_checked9 (testHigh11 216) 0 444 hi11_201item15)

theorem hiLevel11_217 : Span9 highLayer11 217 218 :=
  spanHigh11 217 446 (by decide +kernel)
  (span_join9 (testHigh11 217) 0 115 446
    (span_checked9 (testHigh11 217) 0 115 hi11_201item16)
    (span_checked9 (testHigh11 217) 115 331 hi11_201item17))

theorem hiLevel11_218 : Span9 highLayer11 218 219 := by
  intro i hl hu
  rw [show i=218 by omega]
  exact hi11_201item18

theorem hiLevel11_219 : Span9 highLayer11 219 220 :=
  spanHigh11 219 450 (by decide +kernel)
  (span_checked9 (testHigh11 219) 0 450 hi11_201item19)

theorem hiLevel11_220 : Span9 highLayer11 220 221 := by
  intro i hl hu
  rw [show i=220 by omega]
  exact hi11_201item20

theorem hiLevel11_221 : Span9 highLayer11 221 222 := by
  intro i hl hu
  rw [show i=221 by omega]
  exact hi11_201item21

theorem hiLevel11_222 : Span9 highLayer11 222 223 := by
  intro i hl hu
  rw [show i=222 by omega]
  exact hi11_201item22

theorem hiLevel11_223 : Span9 highLayer11 223 224 := by
  intro i hl hu
  rw [show i=223 by omega]
  exact hi11_201item23

theorem hiLevel11_224 : Span9 highLayer11 224 225 := by
  intro i hl hu
  rw [show i=224 by omega]
  exact hi11_201item24

theorem hiLevel11_225 : Span9 highLayer11 225 226 := by
  intro i hl hu
  rw [show i=225 by omega]
  exact hi11_201item25

theorem hiLevel11_226 : Span9 highLayer11 226 227 := by
  intro i hl hu
  rw [show i=226 by omega]
  exact hi11_201item26

theorem hiLevel11_227 : Span9 highLayer11 227 228 :=
  spanHigh11 227 466 (by decide +kernel)
  (span_checked9 (testHigh11 227) 0 466 hi11_201item27)

theorem hiLevel11_228 : Span9 highLayer11 228 229 :=
  spanHigh11 228 469 (by decide +kernel)
  (span_checked9 (testHigh11 228) 0 469 hi11_201item28)

theorem hiLevel11_229 : Span9 highLayer11 229 230 :=
  spanHigh11 229 471 (by decide +kernel)
  (span_join9 (testHigh11 229) 0 77 471
    (span_checked9 (testHigh11 229) 0 77 hi11_201item29)
    (span_join9 (testHigh11 229) 77 78 471
    (spanHighOfBlock11 229 77 157 5536 (by decide +kernel)
    (span_join9 (yBlock11 229 157) 0 2816 5536
    (span_join9 (yBlock11 229 157) 0 1280 2816
    (span_join9 (yBlock11 229 157) 0 512 1280
    (span_join9 (yBlock11 229 157) 0 256 512
    (span_checked9 (yBlock11 229 157) 0 256 hi11_201item30)
    (span_checked9 (yBlock11 229 157) 256 256 hi11_201item31))
    (span_join9 (yBlock11 229 157) 512 768 1280
    (span_checked9 (yBlock11 229 157) 512 256 hi11_201item32)
    (span_join9 (yBlock11 229 157) 768 1024 1280
    (span_checked9 (yBlock11 229 157) 768 256 hi11_201item33)
    (span_checked9 (yBlock11 229 157) 1024 256 hi11_201item34))))
    (span_join9 (yBlock11 229 157) 1280 2048 2816
    (span_join9 (yBlock11 229 157) 1280 1536 2048
    (span_checked9 (yBlock11 229 157) 1280 256 hi11_201item35)
    (span_join9 (yBlock11 229 157) 1536 1792 2048
    (span_checked9 (yBlock11 229 157) 1536 256 hi11_201item36)
    (span_checked9 (yBlock11 229 157) 1792 256 hi11_201item37)))
    (span_join9 (yBlock11 229 157) 2048 2304 2816
    (span_checked9 (yBlock11 229 157) 2048 256 hi11_201item38)
    (span_join9 (yBlock11 229 157) 2304 2560 2816
    (span_checked9 (yBlock11 229 157) 2304 256 hi11_201item39)
    (span_checked9 (yBlock11 229 157) 2560 256 hi11_201item40)))))
    (span_join9 (yBlock11 229 157) 2816 4096 5536
    (span_join9 (yBlock11 229 157) 2816 3328 4096
    (span_join9 (yBlock11 229 157) 2816 3072 3328
    (span_checked9 (yBlock11 229 157) 2816 256 hi11_201item41)
    (span_checked9 (yBlock11 229 157) 3072 256 hi11_201item42))
    (span_join9 (yBlock11 229 157) 3328 3584 4096
    (span_checked9 (yBlock11 229 157) 3328 256 hi11_201item43)
    (span_join9 (yBlock11 229 157) 3584 3840 4096
    (span_checked9 (yBlock11 229 157) 3584 256 hi11_201item44)
    (span_checked9 (yBlock11 229 157) 3840 256 hi11_201item45))))
    (span_join9 (yBlock11 229 157) 4096 4864 5536
    (span_join9 (yBlock11 229 157) 4096 4352 4864
    (span_checked9 (yBlock11 229 157) 4096 256 hi11_201item46)
    (span_join9 (yBlock11 229 157) 4352 4608 4864
    (span_checked9 (yBlock11 229 157) 4352 256 hi11_201item47)
    (span_checked9 (yBlock11 229 157) 4608 256 hi11_201item48)))
    (span_join9 (yBlock11 229 157) 4864 5120 5536
    (span_checked9 (yBlock11 229 157) 4864 256 hi11_201item49)
    (span_join9 (yBlock11 229 157) 5120 5376 5536
    (span_checked9 (yBlock11 229 157) 5120 256 hi11_201item50)
    (span_checked9 (yBlock11 229 157) 5376 160 hi11_201item51)))))))
    (span_checked9 (testHigh11 229) 78 393 hi11_201item52)))

theorem hiLevel11_230 : Span9 highLayer11 230 231 := by
  intro i hl hu
  rw [show i=230 by omega]
  exact hi11_201item53

theorem hiLevel11_231 : Span9 highLayer11 231 232 := by
  intro i hl hu
  rw [show i=231 by omega]
  exact hi11_201item54

theorem hiLevel11_232 : Span9 highLayer11 232 233 := by
  intro i hl hu
  rw [show i=232 by omega]
  exact hi11_201item55

theorem hiLevel11_233 : Span9 highLayer11 233 234 := by
  intro i hl hu
  rw [show i=233 by omega]
  exact hi11_201item56

theorem hiLevel11_234 : Span9 highLayer11 234 235 := by
  intro i hl hu
  rw [show i=234 by omega]
  exact hi11_201item57

theorem hiLevel11_235 : Span9 highLayer11 235 236 := by
  intro i hl hu
  rw [show i=235 by omega]
  exact hi11_201item58

theorem hiLevel11_236 : Span9 highLayer11 236 237 :=
  spanHigh11 236 485 (by decide +kernel)
  (span_checked9 (testHigh11 236) 0 485 hi11_201item59)

theorem hiLevel11_237 : Span9 highLayer11 237 238 :=
  spanHigh11 237 487 (by decide +kernel)
  (span_checked9 (testHigh11 237) 0 487 hi11_201item60)

theorem hiLevel11_238 : Span9 highLayer11 238 239 := by
  intro i hl hu
  rw [show i=238 by omega]
  exact hi11_201item61

theorem hiLevel11_239 : Span9 highLayer11 239 240 := by
  intro i hl hu
  rw [show i=239 by omega]
  exact hi11_201item62

theorem hiLevel11_240 : Span9 highLayer11 240 241 := by
  intro i hl hu
  rw [show i=240 by omega]
  exact hi11_201item63

theorem hiLevel11_241 : Span9 highLayer11 241 242 := by
  intro i hl hu
  rw [show i=241 by omega]
  exact hi11_201item64

theorem hiLevel11_242 : Span9 highLayer11 242 243 :=
  spanHigh11 242 497 (by decide +kernel)
  (span_checked9 (testHigh11 242) 0 497 hi11_201item65)

theorem hiLevel11_243 : Span9 highLayer11 243 244 :=
  spanHigh11 243 499 (by decide +kernel)
  (span_join9 (testHigh11 243) 0 383 499
    (span_checked9 (testHigh11 243) 0 383 hi11_201item66)
    (span_checked9 (testHigh11 243) 383 116 hi11_201item67))

theorem hiLevel11_244 : Span9 highLayer11 244 245 := by
  intro i hl hu
  rw [show i=244 by omega]
  exact hi11_201item68

theorem hiLevel11_245 : Span9 highLayer11 245 246 := by
  intro i hl hu
  rw [show i=245 by omega]
  exact hi11_201item69

theorem hiLevel11_246 : Span9 highLayer11 246 247 := by
  intro i hl hu
  rw [show i=246 by omega]
  exact hi11_201item70

theorem hiLevel11_247 : Span9 highLayer11 247 248 := by
  intro i hl hu
  rw [show i=247 by omega]
  exact hi11_201item71

theorem hiLevel11_248 : Span9 highLayer11 248 249 := by
  intro i hl hu
  rw [show i=248 by omega]
  exact hi11_201item72

theorem hiLevel11_249 : Span9 highLayer11 249 250 := by
  intro i hl hu
  rw [show i=249 by omega]
  exact hi11_201item73

theorem hiLevel11_250 : Span9 highLayer11 250 251 := by
  intro i hl hu
  rw [show i=250 by omega]
  exact hi11_201item74

theorem hiLevel11_251 : Span9 highLayer11 251 252 := by
  intro i hl hu
  rw [show i=251 by omega]
  exact hi11_201item75

theorem hiLevel11_252 : Span9 highLayer11 252 253 :=
  spanHigh11 252 518 (by decide +kernel)
  (span_join9 (testHigh11 252) 0 89 518
    (span_checked9 (testHigh11 252) 0 89 hi11_201item76)
    (span_checked9 (testHigh11 252) 89 429 hi11_201item77))

theorem hiLevel11_253 : Span9 highLayer11 253 254 := by
  intro i hl hu
  rw [show i=253 by omega]
  exact hi11_201item78

theorem hiLevel11_254 : Span9 highLayer11 254 255 := by
  intro i hl hu
  rw [show i=254 by omega]
  exact hi11_201item79

theorem hiLevel11_255 : Span9 highLayer11 255 256 := by
  intro i hl hu
  rw [show i=255 by omega]
  exact hi11_201item80

theorem hiLevel11_256 : Span9 highLayer11 256 257 := by
  intro i hl hu
  rw [show i=256 by omega]
  exact hi11_201item81

theorem hiLevel11_257 : Span9 highLayer11 257 258 := by
  intro i hl hu
  rw [show i=257 by omega]
  exact hi11_201item82

theorem hiLevel11_258 : Span9 highLayer11 258 259 := by
  intro i hl hu
  rw [show i=258 by omega]
  exact hi11_201item83

theorem hiLevel11_259 : Span9 highLayer11 259 260 := by
  intro i hl hu
  rw [show i=259 by omega]
  exact hi11_201item84

theorem hiLevel11_260 : Span9 highLayer11 260 261 := by
  intro i hl hu
  rw [show i=260 by omega]
  exact hi11_201item85

theorem hiLevel11_261 : Span9 highLayer11 261 262 :=
  spanHigh11 261 536 (by decide +kernel)
  (span_join9 (testHigh11 261) 0 88 536
    (span_checked9 (testHigh11 261) 0 88 hi11_201item86)
    (span_join9 (testHigh11 261) 88 89 536
    (spanHighOfBlock11 261 88 179 5005 (by decide +kernel)
    (span_join9 (yBlock11 261 179) 0 2560 5005
    (span_join9 (yBlock11 261 179) 0 1280 2560
    (span_join9 (yBlock11 261 179) 0 512 1280
    (span_join9 (yBlock11 261 179) 0 256 512
    (span_checked9 (yBlock11 261 179) 0 256 hi11_201item87)
    (span_checked9 (yBlock11 261 179) 256 256 hi11_201item88))
    (span_join9 (yBlock11 261 179) 512 768 1280
    (span_checked9 (yBlock11 261 179) 512 256 hi11_201item89)
    (span_join9 (yBlock11 261 179) 768 1024 1280
    (span_checked9 (yBlock11 261 179) 768 256 hi11_201item90)
    (span_checked9 (yBlock11 261 179) 1024 256 hi11_201item91))))
    (span_join9 (yBlock11 261 179) 1280 1792 2560
    (span_join9 (yBlock11 261 179) 1280 1536 1792
    (span_checked9 (yBlock11 261 179) 1280 256 hi11_201item92)
    (span_checked9 (yBlock11 261 179) 1536 256 hi11_201item93))
    (span_join9 (yBlock11 261 179) 1792 2048 2560
    (span_checked9 (yBlock11 261 179) 1792 256 hi11_201item94)
    (span_join9 (yBlock11 261 179) 2048 2304 2560
    (span_checked9 (yBlock11 261 179) 2048 256 hi11_201item95)
    (span_checked9 (yBlock11 261 179) 2304 256 hi11_201item96)))))
    (span_join9 (yBlock11 261 179) 2560 3840 5005
    (span_join9 (yBlock11 261 179) 2560 3072 3840
    (span_join9 (yBlock11 261 179) 2560 2816 3072
    (span_checked9 (yBlock11 261 179) 2560 256 hi11_201item97)
    (span_checked9 (yBlock11 261 179) 2816 256 hi11_201item98))
    (span_join9 (yBlock11 261 179) 3072 3328 3840
    (span_checked9 (yBlock11 261 179) 3072 256 hi11_201item99)
    (span_join9 (yBlock11 261 179) 3328 3584 3840
    (span_checked9 (yBlock11 261 179) 3328 256 hi11_201item100)
    (span_checked9 (yBlock11 261 179) 3584 256 hi11_201item101))))
    (span_join9 (yBlock11 261 179) 3840 4352 5005
    (span_join9 (yBlock11 261 179) 3840 4096 4352
    (span_checked9 (yBlock11 261 179) 3840 256 hi11_201item102)
    (span_checked9 (yBlock11 261 179) 4096 256 hi11_201item103))
    (span_join9 (yBlock11 261 179) 4352 4608 5005
    (span_checked9 (yBlock11 261 179) 4352 256 hi11_201item104)
    (span_join9 (yBlock11 261 179) 4608 4864 5005
    (span_checked9 (yBlock11 261 179) 4608 256 hi11_201item105)
    (span_checked9 (yBlock11 261 179) 4864 141 hi11_201item106)))))))
    (span_checked9 (testHigh11 261) 89 447 hi11_201item107)))

theorem hiLevel11_262 : Span9 highLayer11 262 263 := by
  intro i hl hu
  rw [show i=262 by omega]
  exact hi11_201item108

theorem hiLevel11_263 : Span9 highLayer11 263 264 := by
  intro i hl hu
  rw [show i=263 by omega]
  exact hi11_201item109

theorem hiLevel11_264 : Span9 highLayer11 264 265 :=
  spanHigh11 264 543 (by decide +kernel)
  (span_join9 (testHigh11 264) 0 89 543
    (span_checked9 (testHigh11 264) 0 89 hi11_201item110)
    (span_join9 (testHigh11 264) 89 90 543
    (spanHighOfBlock11 264 89 181 7372 (by decide +kernel)
    (span_join9 (yBlock11 264 181) 0 3584 7372
    (span_join9 (yBlock11 264 181) 0 1792 3584
    (span_join9 (yBlock11 264 181) 0 768 1792
    (span_join9 (yBlock11 264 181) 0 256 768
    (span_checked9 (yBlock11 264 181) 0 256 hi11_201item111)
    (span_join9 (yBlock11 264 181) 256 512 768
    (span_checked9 (yBlock11 264 181) 256 256 hi11_201item112)
    (span_checked9 (yBlock11 264 181) 512 256 hi11_201item113)))
    (span_join9 (yBlock11 264 181) 768 1280 1792
    (span_join9 (yBlock11 264 181) 768 1024 1280
    (span_checked9 (yBlock11 264 181) 768 256 hi11_201item114)
    (span_checked9 (yBlock11 264 181) 1024 256 hi11_201item115))
    (span_join9 (yBlock11 264 181) 1280 1536 1792
    (span_checked9 (yBlock11 264 181) 1280 256 hi11_201item116)
    (span_checked9 (yBlock11 264 181) 1536 256 hi11_201item117))))
    (span_join9 (yBlock11 264 181) 1792 2560 3584
    (span_join9 (yBlock11 264 181) 1792 2048 2560
    (span_checked9 (yBlock11 264 181) 1792 256 hi11_201item118)
    (span_join9 (yBlock11 264 181) 2048 2304 2560
    (span_checked9 (yBlock11 264 181) 2048 256 hi11_201item119)
    (span_checked9 (yBlock11 264 181) 2304 256 hi11_201item120)))
    (span_join9 (yBlock11 264 181) 2560 3072 3584
    (span_join9 (yBlock11 264 181) 2560 2816 3072
    (span_checked9 (yBlock11 264 181) 2560 256 hi11_201item121)
    (span_checked9 (yBlock11 264 181) 2816 256 hi11_201item122))
    (span_join9 (yBlock11 264 181) 3072 3328 3584
    (span_checked9 (yBlock11 264 181) 3072 256 hi11_201item123)
    (span_checked9 (yBlock11 264 181) 3328 256 hi11_201item124)))))
    (span_join9 (yBlock11 264 181) 3584 5376 7372
    (span_join9 (yBlock11 264 181) 3584 4352 5376
    (span_join9 (yBlock11 264 181) 3584 3840 4352
    (span_checked9 (yBlock11 264 181) 3584 256 hi11_201item125)
    (span_join9 (yBlock11 264 181) 3840 4096 4352
    (span_checked9 (yBlock11 264 181) 3840 256 hi11_201item126)
    (span_checked9 (yBlock11 264 181) 4096 256 hi11_201item127)))
    (span_join9 (yBlock11 264 181) 4352 4864 5376
    (span_join9 (yBlock11 264 181) 4352 4608 4864
    (span_checked9 (yBlock11 264 181) 4352 256 hi11_201item128)
    (span_checked9 (yBlock11 264 181) 4608 256 hi11_201item129))
    (span_join9 (yBlock11 264 181) 4864 5120 5376
    (span_checked9 (yBlock11 264 181) 4864 256 hi11_201item130)
    (span_checked9 (yBlock11 264 181) 5120 256 hi11_201item131))))
    (span_join9 (yBlock11 264 181) 5376 6400 7372
    (span_join9 (yBlock11 264 181) 5376 5888 6400
    (span_join9 (yBlock11 264 181) 5376 5632 5888
    (span_checked9 (yBlock11 264 181) 5376 256 hi11_201item132)
    (span_checked9 (yBlock11 264 181) 5632 256 hi11_201item133))
    (span_join9 (yBlock11 264 181) 5888 6144 6400
    (span_checked9 (yBlock11 264 181) 5888 256 hi11_201item134)
    (span_checked9 (yBlock11 264 181) 6144 256 hi11_201item135)))
    (span_join9 (yBlock11 264 181) 6400 6912 7372
    (span_join9 (yBlock11 264 181) 6400 6656 6912
    (span_checked9 (yBlock11 264 181) 6400 256 hi11_201item136)
    (span_checked9 (yBlock11 264 181) 6656 256 hi11_201item137))
    (span_join9 (yBlock11 264 181) 6912 7168 7372
    (span_checked9 (yBlock11 264 181) 6912 256 hi11_201item138)
    (span_checked9 (yBlock11 264 181) 7168 204 hi11_201item139)))))))
    (span_checked9 (testHigh11 264) 90 453 hi11_201item140)))

theorem hiLevel11_265 : Span9 highLayer11 265 266 := by
  intro i hl hu
  rw [show i=265 by omega]
  exact hi11_201item141

theorem hiLevel11_266 : Span9 highLayer11 266 267 := by
  intro i hl hu
  rw [show i=266 by omega]
  exact hi11_201item142

theorem hiLevel11_267 : Span9 highLayer11 267 268 := by
  intro i hl hu
  rw [show i=267 by omega]
  exact hi11_201item143

theorem hiLevel11_268 : Span9 highLayer11 268 269 := by
  intro i hl hu
  rw [show i=268 by omega]
  exact hi11_201item144

theorem hiLevel11_269 : Span9 highLayer11 269 270 := by
  intro i hl hu
  rw [show i=269 by omega]
  exact hi11_201item145

theorem hiLevel11_270 : Span9 highLayer11 270 271 := by
  intro i hl hu
  rw [show i=270 by omega]
  exact hi11_201item146

theorem hiLevel11_271 : Span9 highLayer11 271 272 := by
  intro i hl hu
  rw [show i=271 by omega]
  exact hi11_201item147

theorem hiLevel11_272 : Span9 highLayer11 272 273 := by
  intro i hl hu
  rw [show i=272 by omega]
  exact hi11_201item148

theorem hiLevel11_273 : Span9 highLayer11 273 274 := by
  intro i hl hu
  rw [show i=273 by omega]
  exact hi11_201item149

theorem hiLevel11_274 : Span9 highLayer11 274 275 := by
  intro i hl hu
  rw [show i=274 by omega]
  exact hi11_201item150

theorem hiLevel11_275 : Span9 highLayer11 275 276 := by
  intro i hl hu
  rw [show i=275 by omega]
  exact hi11_201item151

theorem hiLevel11_276 : Span9 highLayer11 276 277 := by
  intro i hl hu
  rw [show i=276 by omega]
  exact hi11_276item0

theorem hiLevel11_277 : Span9 highLayer11 277 278 := by
  intro i hl hu
  rw [show i=277 by omega]
  exact hi11_276item1

theorem hiLevel11_278 : Span9 highLayer11 278 279 :=
  spanHigh11 278 571 (by decide +kernel)
  (span_checked9 (testHigh11 278) 0 571 hi11_276item2)

theorem hiLevel11_279 : Span9 highLayer11 279 280 := by
  intro i hl hu
  rw [show i=279 by omega]
  exact hi11_276item3

theorem hiLevel11_280 : Span9 highLayer11 280 281 := by
  intro i hl hu
  rw [show i=280 by omega]
  exact hi11_276item4

theorem hiLevel11_281 : Span9 highLayer11 281 282 :=
  spanHigh11 281 578 (by decide +kernel)
  (span_checked9 (testHigh11 281) 0 578 hi11_276item5)

theorem hiLevel11_282 : Span9 highLayer11 282 283 := by
  intro i hl hu
  rw [show i=282 by omega]
  exact hi11_276item6

theorem hiLevel11_283 : Span9 highLayer11 283 284 := by
  intro i hl hu
  rw [show i=283 by omega]
  exact hi11_276item7

theorem hiLevel11_284 : Span9 highLayer11 284 285 := by
  intro i hl hu
  rw [show i=284 by omega]
  exact hi11_276item8

theorem hiLevel11_285 : Span9 highLayer11 285 286 := by
  intro i hl hu
  rw [show i=285 by omega]
  exact hi11_276item9

theorem hiLevel11_286 : Span9 highLayer11 286 287 := by
  intro i hl hu
  rw [show i=286 by omega]
  exact hi11_276item10

theorem hiLevel11_287 : Span9 highLayer11 287 288 :=
  spanHigh11 287 590 (by decide +kernel)
  (span_join9 (testHigh11 287) 0 97 590
    (span_checked9 (testHigh11 287) 0 97 hi11_276item11)
    (span_join9 (testHigh11 287) 97 98 590
    (spanHighOfBlock11 287 97 197 3162 (by decide +kernel)
    (span_join9 (yBlock11 287 197) 0 1536 3162
    (span_join9 (yBlock11 287 197) 0 768 1536
    (span_join9 (yBlock11 287 197) 0 256 768
    (span_checked9 (yBlock11 287 197) 0 256 hi11_276item12)
    (span_join9 (yBlock11 287 197) 256 512 768
    (span_checked9 (yBlock11 287 197) 256 256 hi11_276item13)
    (span_checked9 (yBlock11 287 197) 512 256 hi11_276item14)))
    (span_join9 (yBlock11 287 197) 768 1024 1536
    (span_checked9 (yBlock11 287 197) 768 256 hi11_276item15)
    (span_join9 (yBlock11 287 197) 1024 1280 1536
    (span_checked9 (yBlock11 287 197) 1024 256 hi11_276item16)
    (span_checked9 (yBlock11 287 197) 1280 256 hi11_276item17))))
    (span_join9 (yBlock11 287 197) 1536 2304 3162
    (span_join9 (yBlock11 287 197) 1536 1792 2304
    (span_checked9 (yBlock11 287 197) 1536 256 hi11_276item18)
    (span_join9 (yBlock11 287 197) 1792 2048 2304
    (span_checked9 (yBlock11 287 197) 1792 256 hi11_276item19)
    (span_checked9 (yBlock11 287 197) 2048 256 hi11_276item20)))
    (span_join9 (yBlock11 287 197) 2304 2816 3162
    (span_join9 (yBlock11 287 197) 2304 2560 2816
    (span_checked9 (yBlock11 287 197) 2304 256 hi11_276item21)
    (span_checked9 (yBlock11 287 197) 2560 256 hi11_276item22))
    (span_join9 (yBlock11 287 197) 2816 3072 3162
    (span_checked9 (yBlock11 287 197) 2816 256 hi11_276item23)
    (span_checked9 (yBlock11 287 197) 3072 90 hi11_276item24))))))
    (span_checked9 (testHigh11 287) 98 492 hi11_276item25)))

theorem hiLevel11_288 : Span9 highLayer11 288 289 := by
  intro i hl hu
  rw [show i=288 by omega]
  exact hi11_276item26

theorem hiLevel11_289 : Span9 highLayer11 289 290 := by
  intro i hl hu
  rw [show i=289 by omega]
  exact hi11_276item27

theorem hiLevel11_290 : Span9 highLayer11 290 291 := by
  intro i hl hu
  rw [show i=290 by omega]
  exact hi11_276item28

theorem hiLevel11_291 : Span9 highLayer11 291 292 := by
  intro i hl hu
  rw [show i=291 by omega]
  exact hi11_276item29

theorem hiLevel11_292 : Span9 highLayer11 292 293 := by
  intro i hl hu
  rw [show i=292 by omega]
  exact hi11_276item30

theorem hiLevel11_293 : Span9 highLayer11 293 294 := by
  intro i hl hu
  rw [show i=293 by omega]
  exact hi11_276item31

theorem hiLevel11_294 : Span9 highLayer11 294 295 := by
  intro i hl hu
  rw [show i=294 by omega]
  exact hi11_276item32

theorem hiLevel11_295 : Span9 highLayer11 295 296 := by
  intro i hl hu
  rw [show i=295 by omega]
  exact hi11_276item33

theorem hiLevel11_296 : Span9 highLayer11 296 297 := by
  intro i hl hu
  rw [show i=296 by omega]
  exact hi11_276item34

theorem hiLevel11_297 : Span9 highLayer11 297 298 := by
  intro i hl hu
  rw [show i=297 by omega]
  exact hi11_276item35

theorem hiLevel11_298 : Span9 highLayer11 298 299 := by
  intro i hl hu
  rw [show i=298 by omega]
  exact hi11_276item36

theorem hiLevel11_299 : Span9 highLayer11 299 300 := by
  intro i hl hu
  rw [show i=299 by omega]
  exact hi11_276item37

theorem hiLevel11_300 : Span9 highLayer11 300 301 := by
  intro i hl hu
  rw [show i=300 by omega]
  exact hi11_276item38

theorem hiLevel11_301 : Span9 highLayer11 301 302 := by
  intro i hl hu
  rw [show i=301 by omega]
  exact hi11_276item39

theorem hiLevel11_302 : Span9 highLayer11 302 303 := by
  intro i hl hu
  rw [show i=302 by omega]
  exact hi11_276item40

theorem hiLevel11_303 : Span9 highLayer11 303 304 := by
  intro i hl hu
  rw [show i=303 by omega]
  exact hi11_276item41

theorem hiLevel11_304 : Span9 highLayer11 304 305 := by
  intro i hl hu
  rw [show i=304 by omega]
  exact hi11_276item42

theorem hiLevel11_305 : Span9 highLayer11 305 306 := by
  intro i hl hu
  rw [show i=305 by omega]
  exact hi11_276item43

theorem hiLevel11_306 : Span9 highLayer11 306 307 := by
  intro i hl hu
  rw [show i=306 by omega]
  exact hi11_276item44

theorem hiLevel11_307 : Span9 highLayer11 307 308 := by
  intro i hl hu
  rw [show i=307 by omega]
  exact hi11_276item45

theorem hiLevel11_308 : Span9 highLayer11 308 309 := by
  intro i hl hu
  rw [show i=308 by omega]
  exact hi11_276item46

theorem hiLevel11_309 : Span9 highLayer11 309 310 := by
  intro i hl hu
  rw [show i=309 by omega]
  exact hi11_276item47

theorem hiLevel11_310 : Span9 highLayer11 310 311 := by
  intro i hl hu
  rw [show i=310 by omega]
  exact hi11_276item48

theorem hiLevel11_311 : Span9 highLayer11 311 312 := by
  intro i hl hu
  rw [show i=311 by omega]
  exact hi11_276item49

theorem hiLevel11_312 : Span9 highLayer11 312 313 := by
  intro i hl hu
  rw [show i=312 by omega]
  exact hi11_276item50

theorem hiLevel11_313 : Span9 highLayer11 313 314 := by
  intro i hl hu
  rw [show i=313 by omega]
  exact hi11_276item51

theorem hiLevel11_314 : Span9 highLayer11 314 315 := by
  intro i hl hu
  rw [show i=314 by omega]
  exact hi11_276item52

theorem hiLevel11_315 : Span9 highLayer11 315 316 := by
  intro i hl hu
  rw [show i=315 by omega]
  exact hi11_276item53

theorem hiLevel11_316 : Span9 highLayer11 316 317 := by
  intro i hl hu
  rw [show i=316 by omega]
  exact hi11_276item54

theorem hiLevel11_317 : Span9 highLayer11 317 318 := by
  intro i hl hu
  rw [show i=317 by omega]
  exact hi11_276item55

theorem hiLevel11_318 : Span9 highLayer11 318 319 := by
  intro i hl hu
  rw [show i=318 by omega]
  exact hi11_276item56

theorem hiLevel11_319 : Span9 highLayer11 319 320 := by
  intro i hl hu
  rw [show i=319 by omega]
  exact hi11_276item57

theorem hiLevel11_320 : Span9 highLayer11 320 321 := by
  intro i hl hu
  rw [show i=320 by omega]
  exact hi11_276item58

theorem hiLevel11_321 : Span9 highLayer11 321 322 := by
  intro i hl hu
  rw [show i=321 by omega]
  exact hi11_276item59

theorem hiLevel11_322 : Span9 highLayer11 322 323 := by
  intro i hl hu
  rw [show i=322 by omega]
  exact hi11_276item60

theorem hiLevel11_323 : Span9 highLayer11 323 324 := by
  intro i hl hu
  rw [show i=323 by omega]
  exact hi11_276item61

theorem hiLevel11_324 : Span9 highLayer11 324 325 := by
  intro i hl hu
  rw [show i=324 by omega]
  exact hi11_276item62

theorem hiLevel11_325 : Span9 highLayer11 325 326 := by
  intro i hl hu
  rw [show i=325 by omega]
  exact hi11_276item63

theorem hiLevel11_326 : Span9 highLayer11 326 327 := by
  intro i hl hu
  rw [show i=326 by omega]
  exact hi11_276item64

theorem hiLevel11_327 : Span9 highLayer11 327 328 := by
  intro i hl hu
  rw [show i=327 by omega]
  exact hi11_276item65

theorem hiLevel11_328 : Span9 highLayer11 328 329 := by
  intro i hl hu
  rw [show i=328 by omega]
  exact hi11_276item66

theorem hiLevel11_329 : Span9 highLayer11 329 330 := by
  intro i hl hu
  rw [show i=329 by omega]
  exact hi11_276item67

theorem hiLevel11_330 : Span9 highLayer11 330 331 := by
  intro i hl hu
  rw [show i=330 by omega]
  exact hi11_276item68

theorem hiLevel11_331 : Span9 highLayer11 331 332 := by
  intro i hl hu
  rw [show i=331 by omega]
  exact hi11_276item69

theorem hiLevel11_332 : Span9 highLayer11 332 333 := by
  intro i hl hu
  rw [show i=332 by omega]
  exact hi11_276item70

theorem hiLevel11_333 : Span9 highLayer11 333 334 := by
  intro i hl hu
  rw [show i=333 by omega]
  exact hi11_276item71

theorem hiLevel11_334 : Span9 highLayer11 334 335 := by
  intro i hl hu
  rw [show i=334 by omega]
  exact hi11_276item72

theorem hiLevel11_335 : Span9 highLayer11 335 336 := by
  intro i hl hu
  rw [show i=335 by omega]
  exact hi11_276item73

theorem hiLevel11_336 : Span9 highLayer11 336 337 := by
  intro i hl hu
  rw [show i=336 by omega]
  exact hi11_276item74

theorem hiLevel11_337 : Span9 highLayer11 337 338 := by
  intro i hl hu
  rw [show i=337 by omega]
  exact hi11_276item75

theorem hiLevel11_338 : Span9 highLayer11 338 339 := by
  intro i hl hu
  rw [show i=338 by omega]
  exact hi11_276item76

theorem hiLevel11_339 : Span9 highLayer11 339 340 := by
  intro i hl hu
  rw [show i=339 by omega]
  exact hi11_276item77

theorem hiLevel11_340 : Span9 highLayer11 340 341 := by
  intro i hl hu
  rw [show i=340 by omega]
  exact hi11_276item78

theorem hiLevel11_341 : Span9 highLayer11 341 342 := by
  intro i hl hu
  rw [show i=341 by omega]
  exact hi11_276item79

theorem hiLevel11_342 : Span9 highLayer11 342 343 := by
  intro i hl hu
  rw [show i=342 by omega]
  exact hi11_276item80

theorem hiLevel11_343 : Span9 highLayer11 343 344 := by
  intro i hl hu
  rw [show i=343 by omega]
  exact hi11_276item81

theorem hiLevel11_344 : Span9 highLayer11 344 345 := by
  intro i hl hu
  rw [show i=344 by omega]
  exact hi11_276item82

theorem hiLevel11_345 : Span9 highLayer11 345 346 := by
  intro i hl hu
  rw [show i=345 by omega]
  exact hi11_276item83

theorem hiLevel11_346 : Span9 highLayer11 346 347 := by
  intro i hl hu
  rw [show i=346 by omega]
  exact hi11_276item84

theorem hiLevel11_347 : Span9 highLayer11 347 348 := by
  intro i hl hu
  rw [show i=347 by omega]
  exact hi11_276item85

theorem hiLevel11_348 : Span9 highLayer11 348 349 := by
  intro i hl hu
  rw [show i=348 by omega]
  exact hi11_276item86

theorem hiLevel11_349 : Span9 highLayer11 349 350 := by
  intro i hl hu
  rw [show i=349 by omega]
  exact hi11_276item87

theorem hiLevel11_350 : Span9 highLayer11 350 351 := by
  intro i hl hu
  rw [show i=350 by omega]
  exact hi11_276item88

theorem hiLevel11_351 : Span9 highLayer11 351 352 := by
  intro i hl hu
  rw [show i=351 by omega]
  exact hi11_276item89

theorem hiLevel11_352 : Span9 highLayer11 352 353 := by
  intro i hl hu
  rw [show i=352 by omega]
  exact hi11_276item90

theorem hiLevel11_353 : Span9 highLayer11 353 354 := by
  intro i hl hu
  rw [show i=353 by omega]
  exact hi11_276item91

theorem hiLevel11_354 : Span9 highLayer11 354 355 := by
  intro i hl hu
  rw [show i=354 by omega]
  exact hi11_276item92

theorem hiLevel11_355 : Span9 highLayer11 355 356 := by
  intro i hl hu
  rw [show i=355 by omega]
  exact hi11_276item93

theorem hiLevel11_356 : Span9 highLayer11 356 357 := by
  intro i hl hu
  rw [show i=356 by omega]
  exact hi11_276item94

theorem hiLevel11_357 : Span9 highLayer11 357 358 := by
  intro i hl hu
  rw [show i=357 by omega]
  exact hi11_276item95

theorem hiLevel11_358 : Span9 highLayer11 358 359 := by
  intro i hl hu
  rw [show i=358 by omega]
  exact hi11_276item96

theorem hiLevel11_359 : Span9 highLayer11 359 360 := by
  intro i hl hu
  rw [show i=359 by omega]
  exact hi11_276item97

theorem hiLevel11_360 : Span9 highLayer11 360 361 := by
  intro i hl hu
  rw [show i=360 by omega]
  exact hi11_276item98

theorem hiLevel11_361 : Span9 highLayer11 361 362 := by
  intro i hl hu
  rw [show i=361 by omega]
  exact hi11_276item99

theorem hiLevel11_362 : Span9 highLayer11 362 363 := by
  intro i hl hu
  rw [show i=362 by omega]
  exact hi11_276item100

theorem hiLevel11_363 : Span9 highLayer11 363 364 := by
  intro i hl hu
  rw [show i=363 by omega]
  exact hi11_276item101

theorem hiLevel11_364 : Span9 highLayer11 364 365 := by
  intro i hl hu
  rw [show i=364 by omega]
  exact hi11_276item102

theorem hiLevel11_365 : Span9 highLayer11 365 366 := by
  intro i hl hu
  rw [show i=365 by omega]
  exact hi11_276item103

theorem hiLevel11_366 : Span9 highLayer11 366 367 := by
  intro i hl hu
  rw [show i=366 by omega]
  exact hi11_276item104

theorem hiLevel11_367 : Span9 highLayer11 367 368 := by
  intro i hl hu
  rw [show i=367 by omega]
  exact hi11_276item105

theorem hiLevel11_368 : Span9 highLayer11 368 369 := by
  intro i hl hu
  rw [show i=368 by omega]
  exact hi11_276item106

theorem hiLevel11_369 : Span9 highLayer11 369 370 := by
  intro i hl hu
  rw [show i=369 by omega]
  exact hi11_276item107

theorem hiLevel11_370 : Span9 highLayer11 370 371 := by
  intro i hl hu
  rw [show i=370 by omega]
  exact hi11_276item108

theorem hiLevel11_371 : Span9 highLayer11 371 372 := by
  intro i hl hu
  rw [show i=371 by omega]
  exact hi11_276item109

theorem hiLevel11_372 : Span9 highLayer11 372 373 := by
  intro i hl hu
  rw [show i=372 by omega]
  exact hi11_276item110

theorem hiLevel11_373 : Span9 highLayer11 373 374 := by
  intro i hl hu
  rw [show i=373 by omega]
  exact hi11_276item111

theorem hiLevel11_374 : Span9 highLayer11 374 375 := by
  intro i hl hu
  rw [show i=374 by omega]
  exact hi11_276item112

theorem hiLevel11_375 : Span9 highLayer11 375 376 := by
  intro i hl hu
  rw [show i=375 by omega]
  exact hi11_276item113

theorem hiLevel11_376 : Span9 highLayer11 376 377 := by
  intro i hl hu
  rw [show i=376 by omega]
  exact hi11_276item114

theorem hiLevel11_377 : Span9 highLayer11 377 378 := by
  intro i hl hu
  rw [show i=377 by omega]
  exact hi11_276item115

theorem hiLevel11_378 : Span9 highLayer11 378 379 := by
  intro i hl hu
  rw [show i=378 by omega]
  exact hi11_276item116

theorem hiLevel11_379 : Span9 highLayer11 379 380 := by
  intro i hl hu
  rw [show i=379 by omega]
  exact hi11_276item117

theorem hiLevel11_380 : Span9 highLayer11 380 381 := by
  intro i hl hu
  rw [show i=380 by omega]
  exact hi11_276item118

theorem hiLevel11_381 : Span9 highLayer11 381 382 := by
  intro i hl hu
  rw [show i=381 by omega]
  exact hi11_276item119

theorem hiLevel11_382 : Span9 highLayer11 382 383 := by
  intro i hl hu
  rw [show i=382 by omega]
  exact hi11_276item120

theorem hiLevel11_383 : Span9 highLayer11 383 384 := by
  intro i hl hu
  rw [show i=383 by omega]
  exact hi11_276item121

theorem hiLevel11_384 : Span9 highLayer11 384 385 := by
  intro i hl hu
  rw [show i=384 by omega]
  exact hi11_276item122

theorem hiLevel11_385 : Span9 highLayer11 385 386 := by
  intro i hl hu
  rw [show i=385 by omega]
  exact hi11_276item123

theorem hiLevel11_386 : Span9 highLayer11 386 387 := by
  intro i hl hu
  rw [show i=386 by omega]
  exact hi11_276item124

theorem hiLevel11_387 : Span9 highLayer11 387 388 := by
  intro i hl hu
  rw [show i=387 by omega]
  exact hi11_276item125

theorem hiLevel11_388 : Span9 highLayer11 388 389 := by
  intro i hl hu
  rw [show i=388 by omega]
  exact hi11_276item126

theorem hiLevel11_389 : Span9 highLayer11 389 390 := by
  intro i hl hu
  rw [show i=389 by omega]
  exact hi11_276item127

theorem hiLevel11_390 : Span9 highLayer11 390 391 := by
  intro i hl hu
  rw [show i=390 by omega]
  exact hi11_276item128

theorem hiLevel11_391 : Span9 highLayer11 391 392 := by
  intro i hl hu
  rw [show i=391 by omega]
  exact hi11_276item129

theorem hiLevel11_392 : Span9 highLayer11 392 393 := by
  intro i hl hu
  rw [show i=392 by omega]
  exact hi11_276item130

theorem hiLevel11_393 : Span9 highLayer11 393 394 := by
  intro i hl hu
  rw [show i=393 by omega]
  exact hi11_276item131

theorem hiLevel11_394 : Span9 highLayer11 394 395 := by
  intro i hl hu
  rw [show i=394 by omega]
  exact hi11_276item132

theorem hiLevel11_395 : Span9 highLayer11 395 396 := by
  intro i hl hu
  rw [show i=395 by omega]
  exact hi11_276item133

theorem hiLevel11_396 : Span9 highLayer11 396 397 := by
  intro i hl hu
  rw [show i=396 by omega]
  exact hi11_276item134

theorem hiLevel11_397 : Span9 highLayer11 397 398 := by
  intro i hl hu
  rw [show i=397 by omega]
  exact hi11_276item135

theorem hiLevel11_398 : Span9 highLayer11 398 399 := by
  intro i hl hu
  rw [show i=398 by omega]
  exact hi11_276item136

theorem hiLevel11_399 : Span9 highLayer11 399 400 := by
  intro i hl hu
  rw [show i=399 by omega]
  exact hi11_276item137

theorem hiLevel11_400 : Span9 highLayer11 400 401 := by
  intro i hl hu
  rw [show i=400 by omega]
  exact hi11_276item138

theorem hiLevel11_401 : Span9 highLayer11 401 402 := by
  intro i hl hu
  rw [show i=401 by omega]
  exact hi11_276item139

theorem hiLevel11_402 : Span9 highLayer11 402 403 := by
  intro i hl hu
  rw [show i=402 by omega]
  exact hi11_276item140

theorem hiLevel11_403 : Span9 highLayer11 403 404 := by
  intro i hl hu
  rw [show i=403 by omega]
  exact hi11_276item141

theorem hiLevel11_404 : Span9 highLayer11 404 405 := by
  intro i hl hu
  rw [show i=404 by omega]
  exact hi11_276item142

theorem hiLevel11_405 : Span9 highLayer11 405 406 := by
  intro i hl hu
  rw [show i=405 by omega]
  exact hi11_276item143

theorem hiLevel11_406 : Span9 highLayer11 406 407 := by
  intro i hl hu
  rw [show i=406 by omega]
  exact hi11_276item144

theorem hiLevel11_407 : Span9 highLayer11 407 408 := by
  intro i hl hu
  rw [show i=407 by omega]
  exact hi11_276item145

theorem hiLevel11_408 : Span9 highLayer11 408 409 := by
  intro i hl hu
  rw [show i=408 by omega]
  exact hi11_276item146

theorem hiLevel11_409 : Span9 highLayer11 409 410 := by
  intro i hl hu
  rw [show i=409 by omega]
  exact hi11_276item147

theorem hiLevel11_410 : Span9 highLayer11 410 411 := by
  intro i hl hu
  rw [show i=410 by omega]
  exact hi11_276item148

theorem hiLevel11_411 : Span9 highLayer11 411 412 := by
  intro i hl hu
  rw [show i=411 by omega]
  exact hi11_276item149

theorem hiLevel11_412 : Span9 highLayer11 412 413 := by
  intro i hl hu
  rw [show i=412 by omega]
  exact hi11_276item150

theorem hiLevel11_413 : Span9 highLayer11 413 414 := by
  intro i hl hu
  rw [show i=413 by omega]
  exact hi11_276item151

theorem hiLevel11_414 : Span9 highLayer11 414 415 := by
  intro i hl hu
  rw [show i=414 by omega]
  exact hi11_276item152

theorem hiLevel11_415 : Span9 highLayer11 415 416 := by
  intro i hl hu
  rw [show i=415 by omega]
  exact hi11_415item0

theorem hiLevel11_416 : Span9 highLayer11 416 417 := by
  intro i hl hu
  rw [show i=416 by omega]
  exact hi11_415item1

theorem hiLevel11_417 : Span9 highLayer11 417 418 := by
  intro i hl hu
  rw [show i=417 by omega]
  exact hi11_415item2

theorem hiLevel11_418 : Span9 highLayer11 418 419 := by
  intro i hl hu
  rw [show i=418 by omega]
  exact hi11_415item3

theorem hiLevel11_419 : Span9 highLayer11 419 420 := by
  intro i hl hu
  rw [show i=419 by omega]
  exact hi11_415item4

theorem hiLevel11_420 : Span9 highLayer11 420 421 := by
  intro i hl hu
  rw [show i=420 by omega]
  exact hi11_415item5

theorem hiLevel11_421 : Span9 highLayer11 421 422 := by
  intro i hl hu
  rw [show i=421 by omega]
  exact hi11_415item6

theorem hiLevel11_422 : Span9 highLayer11 422 423 := by
  intro i hl hu
  rw [show i=422 by omega]
  exact hi11_415item7

theorem hiLevel11_423 : Span9 highLayer11 423 424 := by
  intro i hl hu
  rw [show i=423 by omega]
  exact hi11_415item8

theorem hiLevel11_424 : Span9 highLayer11 424 425 := by
  intro i hl hu
  rw [show i=424 by omega]
  exact hi11_415item9

theorem hiLevel11_425 : Span9 highLayer11 425 426 := by
  intro i hl hu
  rw [show i=425 by omega]
  exact hi11_415item10

theorem hiLevel11_426 : Span9 highLayer11 426 427 := by
  intro i hl hu
  rw [show i=426 by omega]
  exact hi11_415item11

theorem hiLevel11_427 : Span9 highLayer11 427 428 := by
  intro i hl hu
  rw [show i=427 by omega]
  exact hi11_415item12

theorem hiLevel11_428 : Span9 highLayer11 428 429 := by
  intro i hl hu
  rw [show i=428 by omega]
  exact hi11_415item13

theorem hiLevel11_429 : Span9 highLayer11 429 430 := by
  intro i hl hu
  rw [show i=429 by omega]
  exact hi11_415item14

theorem hiLevel11_430 : Span9 highLayer11 430 431 := by
  intro i hl hu
  rw [show i=430 by omega]
  exact hi11_415item15

theorem hiLevel11_431 : Span9 highLayer11 431 432 := by
  intro i hl hu
  rw [show i=431 by omega]
  exact hi11_415item16

theorem hiLevel11_432 : Span9 highLayer11 432 433 := by
  intro i hl hu
  rw [show i=432 by omega]
  exact hi11_415item17

theorem hiLevel11_433 : Span9 highLayer11 433 434 := by
  intro i hl hu
  rw [show i=433 by omega]
  exact hi11_415item18

theorem hiLevel11_434 : Span9 highLayer11 434 435 := by
  intro i hl hu
  rw [show i=434 by omega]
  exact hi11_415item19

theorem hiLevel11_435 : Span9 highLayer11 435 436 := by
  intro i hl hu
  rw [show i=435 by omega]
  exact hi11_415item20

theorem hiLevel11_436 : Span9 highLayer11 436 437 := by
  intro i hl hu
  rw [show i=436 by omega]
  exact hi11_415item21

theorem hiLevel11_437 : Span9 highLayer11 437 438 := by
  intro i hl hu
  rw [show i=437 by omega]
  exact hi11_415item22

theorem hiLevel11_438 : Span9 highLayer11 438 439 := by
  intro i hl hu
  rw [show i=438 by omega]
  exact hi11_415item23

theorem hiLevel11_439 : Span9 highLayer11 439 440 := by
  intro i hl hu
  rw [show i=439 by omega]
  exact hi11_415item24

theorem hiLevel11_440 : Span9 highLayer11 440 441 := by
  intro i hl hu
  rw [show i=440 by omega]
  exact hi11_415item25

theorem hiLevel11_441 : Span9 highLayer11 441 442 := by
  intro i hl hu
  rw [show i=441 by omega]
  exact hi11_415item26

theorem hiLevel11_442 : Span9 highLayer11 442 443 := by
  intro i hl hu
  rw [show i=442 by omega]
  exact hi11_415item27

theorem hiLevel11_443 : Span9 highLayer11 443 444 := by
  intro i hl hu
  rw [show i=443 by omega]
  exact hi11_415item28

theorem hiLevel11_444 : Span9 highLayer11 444 445 := by
  intro i hl hu
  rw [show i=444 by omega]
  exact hi11_415item29

theorem hiLevel11_445 : Span9 highLayer11 445 446 := by
  intro i hl hu
  rw [show i=445 by omega]
  exact hi11_415item30

theorem hiLevel11_446 : Span9 highLayer11 446 447 := by
  intro i hl hu
  rw [show i=446 by omega]
  exact hi11_415item31

theorem hiLevel11_447 : Span9 highLayer11 447 448 := by
  intro i hl hu
  rw [show i=447 by omega]
  exact hi11_415item32

theorem hiLevel11_448 : Span9 highLayer11 448 449 := by
  intro i hl hu
  rw [show i=448 by omega]
  exact hi11_415item33

theorem hiLevel11_449 : Span9 highLayer11 449 450 := by
  intro i hl hu
  rw [show i=449 by omega]
  exact hi11_415item34

theorem hiLevel11_450 : Span9 highLayer11 450 451 := by
  intro i hl hu
  rw [show i=450 by omega]
  exact hi11_415item35

theorem hiLevel11_451 : Span9 highLayer11 451 452 := by
  intro i hl hu
  rw [show i=451 by omega]
  exact hi11_415item36

theorem hiLevel11_452 : Span9 highLayer11 452 453 := by
  intro i hl hu
  rw [show i=452 by omega]
  exact hi11_415item37

theorem hiLevel11_453 : Span9 highLayer11 453 454 := by
  intro i hl hu
  rw [show i=453 by omega]
  exact hi11_415item38

theorem hiLevel11_454 : Span9 highLayer11 454 455 := by
  intro i hl hu
  rw [show i=454 by omega]
  exact hi11_415item39

theorem hiLevel11_455 : Span9 highLayer11 455 456 := by
  intro i hl hu
  rw [show i=455 by omega]
  exact hi11_415item40

theorem hiLevel11_456 : Span9 highLayer11 456 457 := by
  intro i hl hu
  rw [show i=456 by omega]
  exact hi11_415item41

theorem hiLevel11_457 : Span9 highLayer11 457 458 := by
  intro i hl hu
  rw [show i=457 by omega]
  exact hi11_415item42

theorem hiLevel11_458 : Span9 highLayer11 458 459 := by
  intro i hl hu
  rw [show i=458 by omega]
  exact hi11_415item43

theorem hiLevel11_459 : Span9 highLayer11 459 460 := by
  intro i hl hu
  rw [show i=459 by omega]
  exact hi11_415item44

theorem hiLevel11_460 : Span9 highLayer11 460 461 := by
  intro i hl hu
  rw [show i=460 by omega]
  exact hi11_415item45

theorem hiLevel11_461 : Span9 highLayer11 461 462 := by
  intro i hl hu
  rw [show i=461 by omega]
  exact hi11_415item46

theorem hiLevel11_462 : Span9 highLayer11 462 463 := by
  intro i hl hu
  rw [show i=462 by omega]
  exact hi11_415item47

theorem hiLevel11_463 : Span9 highLayer11 463 464 := by
  intro i hl hu
  rw [show i=463 by omega]
  exact hi11_415item48

theorem hiLevel11_464 : Span9 highLayer11 464 465 := by
  intro i hl hu
  rw [show i=464 by omega]
  exact hi11_415item49

theorem hiLevel11_465 : Span9 highLayer11 465 466 := by
  intro i hl hu
  rw [show i=465 by omega]
  exact hi11_415item50

theorem hiLevel11_466 : Span9 highLayer11 466 467 := by
  intro i hl hu
  rw [show i=466 by omega]
  exact hi11_415item51

theorem hiLevel11_467 : Span9 highLayer11 467 468 := by
  intro i hl hu
  rw [show i=467 by omega]
  exact hi11_415item52

theorem hiLevel11_468 : Span9 highLayer11 468 469 := by
  intro i hl hu
  rw [show i=468 by omega]
  exact hi11_415item53

theorem hiLevel11_469 : Span9 highLayer11 469 470 := by
  intro i hl hu
  rw [show i=469 by omega]
  exact hi11_415item54

theorem hiLevel11_470 : Span9 highLayer11 470 471 := by
  intro i hl hu
  rw [show i=470 by omega]
  exact hi11_415item55

theorem hiLevel11_471 : Span9 highLayer11 471 472 := by
  intro i hl hu
  rw [show i=471 by omega]
  exact hi11_415item56

theorem hiLevel11_472 : Span9 highLayer11 472 473 := by
  intro i hl hu
  rw [show i=472 by omega]
  exact hi11_415item57

theorem hiLevel11_473 : Span9 highLayer11 473 474 := by
  intro i hl hu
  rw [show i=473 by omega]
  exact hi11_415item58

theorem hiLevel11_474 : Span9 highLayer11 474 475 := by
  intro i hl hu
  rw [show i=474 by omega]
  exact hi11_415item59

theorem hiLevel11_475 : Span9 highLayer11 475 476 := by
  intro i hl hu
  rw [show i=475 by omega]
  exact hi11_415item60

theorem hiLevel11_476 : Span9 highLayer11 476 477 := by
  intro i hl hu
  rw [show i=476 by omega]
  exact hi11_415item61

theorem hiLevel11_477 : Span9 highLayer11 477 478 := by
  intro i hl hu
  rw [show i=477 by omega]
  exact hi11_415item62

theorem hiLevel11_478 : Span9 highLayer11 478 479 := by
  intro i hl hu
  rw [show i=478 by omega]
  exact hi11_415item63

theorem hiLevel11_479 : Span9 highLayer11 479 480 := by
  intro i hl hu
  rw [show i=479 by omega]
  exact hi11_415item64

theorem hiLevel11_480 : Span9 highLayer11 480 481 := by
  intro i hl hu
  rw [show i=480 by omega]
  exact hi11_415item65

theorem hiLevel11_481 : Span9 highLayer11 481 482 := by
  intro i hl hu
  rw [show i=481 by omega]
  exact hi11_415item66

theorem hiLevel11_482 : Span9 highLayer11 482 483 := by
  intro i hl hu
  rw [show i=482 by omega]
  exact hi11_415item67

theorem hiLevel11_483 : Span9 highLayer11 483 484 := by
  intro i hl hu
  rw [show i=483 by omega]
  exact hi11_415item68

theorem hiLevel11_484 : Span9 highLayer11 484 485 := by
  intro i hl hu
  rw [show i=484 by omega]
  exact hi11_415item69

theorem hiLevel11_485 : Span9 highLayer11 485 486 := by
  intro i hl hu
  rw [show i=485 by omega]
  exact hi11_415item70

theorem hiLevel11_486 : Span9 highLayer11 486 487 := by
  intro i hl hu
  rw [show i=486 by omega]
  exact hi11_415item71

theorem hiLevel11_487 : Span9 highLayer11 487 488 := by
  intro i hl hu
  rw [show i=487 by omega]
  exact hi11_415item72

theorem hiLevel11_488 : Span9 highLayer11 488 489 := by
  intro i hl hu
  rw [show i=488 by omega]
  exact hi11_415item73

theorem hiLevel11_489 : Span9 highLayer11 489 490 := by
  intro i hl hu
  rw [show i=489 by omega]
  exact hi11_415item74

theorem hiLevel11_490 : Span9 highLayer11 490 491 := by
  intro i hl hu
  rw [show i=490 by omega]
  exact hi11_415item75

theorem hiLevel11_491 : Span9 highLayer11 491 492 := by
  intro i hl hu
  rw [show i=491 by omega]
  exact hi11_415item76

theorem hiLevel11_492 : Span9 highLayer11 492 493 := by
  intro i hl hu
  rw [show i=492 by omega]
  exact hi11_415item77

theorem hiLevel11_493 : Span9 highLayer11 493 494 := by
  intro i hl hu
  rw [show i=493 by omega]
  exact hi11_415item78

theorem hiLevel11_494 : Span9 highLayer11 494 495 := by
  intro i hl hu
  rw [show i=494 by omega]
  exact hi11_415item79

theorem hiLevel11_495 : Span9 highLayer11 495 496 := by
  intro i hl hu
  rw [show i=495 by omega]
  exact hi11_415item80

theorem hiLevel11_496 : Span9 highLayer11 496 497 := by
  intro i hl hu
  rw [show i=496 by omega]
  exact hi11_415item81

theorem hiLevel11_497 : Span9 highLayer11 497 498 := by
  intro i hl hu
  rw [show i=497 by omega]
  exact hi11_415item82

theorem hiLevel11_498 : Span9 highLayer11 498 499 := by
  intro i hl hu
  rw [show i=498 by omega]
  exact hi11_415item83

theorem hiLevel11_499 : Span9 highLayer11 499 500 := by
  intro i hl hu
  rw [show i=499 by omega]
  exact hi11_415item84

theorem hiLevel11_500 : Span9 highLayer11 500 501 := by
  intro i hl hu
  rw [show i=500 by omega]
  exact hi11_415item85

theorem hiLevel11_501 : Span9 highLayer11 501 502 := by
  intro i hl hu
  rw [show i=501 by omega]
  exact hi11_415item86

theorem hiLevel11_502 : Span9 highLayer11 502 503 := by
  intro i hl hu
  rw [show i=502 by omega]
  exact hi11_415item87

theorem hiLevel11_503 : Span9 highLayer11 503 504 := by
  intro i hl hu
  rw [show i=503 by omega]
  exact hi11_415item88

theorem hiLevel11_504 : Span9 highLayer11 504 505 := by
  intro i hl hu
  rw [show i=504 by omega]
  exact hi11_415item89

theorem hiLevel11_505 : Span9 highLayer11 505 506 := by
  intro i hl hu
  rw [show i=505 by omega]
  exact hi11_415item90

theorem hiLevel11_506 : Span9 highLayer11 506 507 := by
  intro i hl hu
  rw [show i=506 by omega]
  exact hi11_415item91

theorem hiLevel11_507 : Span9 highLayer11 507 508 := by
  intro i hl hu
  rw [show i=507 by omega]
  exact hi11_415item92

theorem hiLevel11_508 : Span9 highLayer11 508 509 := by
  intro i hl hu
  rw [show i=508 by omega]
  exact hi11_415item93

theorem hiLevel11_509 : Span9 highLayer11 509 510 := by
  intro i hl hu
  rw [show i=509 by omega]
  exact hi11_415item94

theorem hiLevel11_510 : Span9 highLayer11 510 511 := by
  intro i hl hu
  rw [show i=510 by omega]
  exact hi11_415item95

theorem hiLevel11_511 : Span9 highLayer11 511 512 := by
  intro i hl hu
  rw [show i=511 by omega]
  exact hi11_415item96

theorem hiLevel11_512 : Span9 highLayer11 512 513 := by
  intro i hl hu
  rw [show i=512 by omega]
  exact hi11_415item97

theorem hiLevel11_513 : Span9 highLayer11 513 514 := by
  intro i hl hu
  rw [show i=513 by omega]
  exact hi11_415item98

theorem hiLevel11_514 : Span9 highLayer11 514 515 := by
  intro i hl hu
  rw [show i=514 by omega]
  exact hi11_415item99

theorem hiLevel11_515 : Span9 highLayer11 515 516 := by
  intro i hl hu
  rw [show i=515 by omega]
  exact hi11_415item100

theorem hiLevel11_516 : Span9 highLayer11 516 517 := by
  intro i hl hu
  rw [show i=516 by omega]
  exact hi11_415item101

theorem hiLevel11_517 : Span9 highLayer11 517 518 := by
  intro i hl hu
  rw [show i=517 by omega]
  exact hi11_415item102

theorem hiLevel11_518 : Span9 highLayer11 518 519 := by
  intro i hl hu
  rw [show i=518 by omega]
  exact hi11_415item103

theorem hiLevel11_519 : Span9 highLayer11 519 520 := by
  intro i hl hu
  rw [show i=519 by omega]
  exact hi11_415item104

theorem hiLevel11_520 : Span9 highLayer11 520 521 := by
  intro i hl hu
  rw [show i=520 by omega]
  exact hi11_415item105

theorem hiLevel11_521 : Span9 highLayer11 521 522 := by
  intro i hl hu
  rw [show i=521 by omega]
  exact hi11_415item106

theorem hiLevel11_522 : Span9 highLayer11 522 523 := by
  intro i hl hu
  rw [show i=522 by omega]
  exact hi11_415item107

theorem hiLevel11_523 : Span9 highLayer11 523 524 := by
  intro i hl hu
  rw [show i=523 by omega]
  exact hi11_415item108

theorem hiLevel11_524 : Span9 highLayer11 524 525 := by
  intro i hl hu
  rw [show i=524 by omega]
  exact hi11_415item109

theorem hiLevel11_525 : Span9 highLayer11 525 526 := by
  intro i hl hu
  rw [show i=525 by omega]
  exact hi11_415item110

theorem hiLevel11_526 : Span9 highLayer11 526 527 := by
  intro i hl hu
  rw [show i=526 by omega]
  exact hi11_415item111

theorem hiLevel11_527 : Span9 highLayer11 527 528 := by
  intro i hl hu
  rw [show i=527 by omega]
  exact hi11_415item112

theorem hiLevel11_528 : Span9 highLayer11 528 529 := by
  intro i hl hu
  rw [show i=528 by omega]
  exact hi11_415item113

theorem hiLevel11_529 : Span9 highLayer11 529 530 := by
  intro i hl hu
  rw [show i=529 by omega]
  exact hi11_415item114

theorem hiLevel11_530 : Span9 highLayer11 530 531 := by
  intro i hl hu
  rw [show i=530 by omega]
  exact hi11_415item115

theorem hiLevel11_531 : Span9 highLayer11 531 532 := by
  intro i hl hu
  rw [show i=531 by omega]
  exact hi11_415item116

theorem hiLevel11_532 : Span9 highLayer11 532 533 := by
  intro i hl hu
  rw [show i=532 by omega]
  exact hi11_415item117

theorem hiLevel11_533 : Span9 highLayer11 533 534 := by
  intro i hl hu
  rw [show i=533 by omega]
  exact hi11_415item118

theorem hiLevel11_534 : Span9 highLayer11 534 535 := by
  intro i hl hu
  rw [show i=534 by omega]
  exact hi11_415item119

theorem hiLevel11_535 : Span9 highLayer11 535 536 := by
  intro i hl hu
  rw [show i=535 by omega]
  exact hi11_415item120

theorem hiLevel11_536 : Span9 highLayer11 536 537 := by
  intro i hl hu
  rw [show i=536 by omega]
  exact hi11_415item121

theorem hiLevel11_537 : Span9 highLayer11 537 538 := by
  intro i hl hu
  rw [show i=537 by omega]
  exact hi11_415item122

theorem hiLevel11_538 : Span9 highLayer11 538 539 := by
  intro i hl hu
  rw [show i=538 by omega]
  exact hi11_415item123

theorem hiLevel11_539 : Span9 highLayer11 539 540 := by
  intro i hl hu
  rw [show i=539 by omega]
  exact hi11_415item124

theorem hiLevel11_540 : Span9 highLayer11 540 541 := by
  intro i hl hu
  rw [show i=540 by omega]
  exact hi11_415item125

theorem hiLevel11_541 : Span9 highLayer11 541 542 := by
  intro i hl hu
  rw [show i=541 by omega]
  exact hi11_415item126

theorem hiLevel11_542 : Span9 highLayer11 542 543 := by
  intro i hl hu
  rw [show i=542 by omega]
  exact hi11_415item127

theorem hiLevel11_543 : Span9 highLayer11 543 544 := by
  intro i hl hu
  rw [show i=543 by omega]
  exact hi11_415item128

theorem hiLevel11_544 : Span9 highLayer11 544 545 := by
  intro i hl hu
  rw [show i=544 by omega]
  exact hi11_415item129

theorem hiLevel11_545 : Span9 highLayer11 545 546 := by
  intro i hl hu
  rw [show i=545 by omega]
  exact hi11_415item130

theorem hiLevel11_546 : Span9 highLayer11 546 547 := by
  intro i hl hu
  rw [show i=546 by omega]
  exact hi11_415item131

theorem hiLevel11_547 : Span9 highLayer11 547 548 := by
  intro i hl hu
  rw [show i=547 by omega]
  exact hi11_415item132

theorem hiLevel11_548 : Span9 highLayer11 548 549 := by
  intro i hl hu
  rw [show i=548 by omega]
  exact hi11_415item133

theorem hiLevel11_549 : Span9 highLayer11 549 550 := by
  intro i hl hu
  rw [show i=549 by omega]
  exact hi11_415item134

theorem hiLevel11_550 : Span9 highLayer11 550 551 := by
  intro i hl hu
  rw [show i=550 by omega]
  exact hi11_415item135

theorem hiLevel11_551 : Span9 highLayer11 551 552 := by
  intro i hl hu
  rw [show i=551 by omega]
  exact hi11_415item136

theorem hiLevel11_552 : Span9 highLayer11 552 553 := by
  intro i hl hu
  rw [show i=552 by omega]
  exact hi11_415item137

theorem hiLevel11_553 : Span9 highLayer11 553 554 := by
  intro i hl hu
  rw [show i=553 by omega]
  exact hi11_415item138

theorem hiLevel11_554 : Span9 highLayer11 554 555 := by
  intro i hl hu
  rw [show i=554 by omega]
  exact hi11_415item139

theorem hiLevel11_555 : Span9 highLayer11 555 556 := by
  intro i hl hu
  rw [show i=555 by omega]
  exact hi11_415item140

theorem hiLevel11_556 : Span9 highLayer11 556 557 := by
  intro i hl hu
  rw [show i=556 by omega]
  exact hi11_415item141

theorem hiLevel11_557 : Span9 highLayer11 557 558 := by
  intro i hl hu
  rw [show i=557 by omega]
  exact hi11_415item142

theorem hiLevel11_558 : Span9 highLayer11 558 559 := by
  intro i hl hu
  rw [show i=558 by omega]
  exact hi11_415item143

theorem hiLevel11_559 : Span9 highLayer11 559 560 := by
  intro i hl hu
  rw [show i=559 by omega]
  exact hi11_415item144

theorem hiLevel11_560 : Span9 highLayer11 560 561 := by
  intro i hl hu
  rw [show i=560 by omega]
  exact hi11_415item145

theorem hiLevel11_561 : Span9 highLayer11 561 562 := by
  intro i hl hu
  rw [show i=561 by omega]
  exact hi11_415item146

theorem hiLevel11_562 : Span9 highLayer11 562 563 := by
  intro i hl hu
  rw [show i=562 by omega]
  exact hi11_415item147

theorem hiLevel11_563 : Span9 highLayer11 563 564 := by
  intro i hl hu
  rw [show i=563 by omega]
  exact hi11_415item148

theorem hiLevel11_564 : Span9 highLayer11 564 565 := by
  intro i hl hu
  rw [show i=564 by omega]
  exact hi11_415item149

theorem hiLevel11_565 : Span9 highLayer11 565 566 := by
  intro i hl hu
  rw [show i=565 by omega]
  exact hi11_415item150

theorem hiLevel11_566 : Span9 highLayer11 566 567 := by
  intro i hl hu
  rw [show i=566 by omega]
  exact hi11_415item151

theorem hiLevel11_567 : Span9 highLayer11 567 568 := by
  intro i hl hu
  rw [show i=567 by omega]
  exact hi11_415item152

theorem hiLevel11_568 : Span9 highLayer11 568 569 := by
  intro i hl hu
  rw [show i=568 by omega]
  exact hi11_415item153

theorem hiLevel11_569 : Span9 highLayer11 569 570 := by
  intro i hl hu
  rw [show i=569 by omega]
  exact hi11_415item154

theorem hiLevel11_570 : Span9 highLayer11 570 571 := by
  intro i hl hu
  rw [show i=570 by omega]
  exact hi11_415item155

theorem hiLevel11_571 : Span9 highLayer11 571 572 := by
  intro i hl hu
  rw [show i=571 by omega]
  exact hi11_415item156

theorem hiLevel11_572 : Span9 highLayer11 572 573 := by
  intro i hl hu
  rw [show i=572 by omega]
  exact hi11_415item157

theorem hiLevel11_573 : Span9 highLayer11 573 574 := by
  intro i hl hu
  rw [show i=573 by omega]
  exact hi11_415item158

theorem hiLevel11_574 : Span9 highLayer11 574 575 := by
  intro i hl hu
  rw [show i=574 by omega]
  exact hi11_415item159

theorem hiLevel11_575 : Span9 highLayer11 575 576 := by
  intro i hl hu
  rw [show i=575 by omega]
  exact hi11_415item160

theorem hiLevel11_576 : Span9 highLayer11 576 577 := by
  intro i hl hu
  rw [show i=576 by omega]
  exact hi11_415item161

theorem hiLevel11_577 : Span9 highLayer11 577 578 := by
  intro i hl hu
  rw [show i=577 by omega]
  exact hi11_415item162

theorem hiLevel11_578 : Span9 highLayer11 578 579 := by
  intro i hl hu
  rw [show i=578 by omega]
  exact hi11_415item163

theorem hiLevel11_579 : Span9 highLayer11 579 580 := by
  intro i hl hu
  rw [show i=579 by omega]
  exact hi11_415item164

theorem hiLevel11_580 : Span9 highLayer11 580 581 := by
  intro i hl hu
  rw [show i=580 by omega]
  exact hi11_415item165

theorem hiLevel11_581 : Span9 highLayer11 581 582 := by
  intro i hl hu
  rw [show i=581 by omega]
  exact hi11_415item166

theorem hiLevel11_582 : Span9 highLayer11 582 583 := by
  intro i hl hu
  rw [show i=582 by omega]
  exact hi11_415item167

theorem hiLevel11_583 : Span9 highLayer11 583 584 := by
  intro i hl hu
  rw [show i=583 by omega]
  exact hi11_415item168

theorem hiLevel11_584 : Span9 highLayer11 584 585 := by
  intro i hl hu
  rw [show i=584 by omega]
  exact hi11_415item169

theorem hiLevel11_585 : Span9 highLayer11 585 586 := by
  intro i hl hu
  rw [show i=585 by omega]
  exact hi11_415item170

theorem hiLevel11_586 : Span9 highLayer11 586 587 := by
  intro i hl hu
  rw [show i=586 by omega]
  exact hi11_415item171

theorem hiLevel11_587 : Span9 highLayer11 587 588 := by
  intro i hl hu
  rw [show i=587 by omega]
  exact hi11_415item172

theorem hiLevel11_588 : Span9 highLayer11 588 589 := by
  intro i hl hu
  rw [show i=588 by omega]
  exact hi11_415item173

theorem hiLevel11_589 : Span9 highLayer11 589 590 := by
  intro i hl hu
  rw [show i=589 by omega]
  exact hi11_415item174

theorem hiLevel11_590 : Span9 highLayer11 590 591 := by
  intro i hl hu
  rw [show i=590 by omega]
  exact hi11_415item175

theorem hiLevel11_591 : Span9 highLayer11 591 592 := by
  intro i hl hu
  rw [show i=591 by omega]
  exact hi11_415item176

theorem hiLevel11_592 : Span9 highLayer11 592 593 := by
  intro i hl hu
  rw [show i=592 by omega]
  exact hi11_415item177

theorem hiLevel11_593 : Span9 highLayer11 593 594 := by
  intro i hl hu
  rw [show i=593 by omega]
  exact hi11_415item178

theorem hiLevel11_594 : Span9 highLayer11 594 595 := by
  intro i hl hu
  rw [show i=594 by omega]
  exact hi11_415item179

theorem hiLevel11_595 : Span9 highLayer11 595 596 := by
  intro i hl hu
  rw [show i=595 by omega]
  exact hi11_415item180

theorem hiLevel11_596 : Span9 highLayer11 596 597 := by
  intro i hl hu
  rw [show i=596 by omega]
  exact hi11_415item181

theorem hiLevel11_597 : Span9 highLayer11 597 598 := by
  intro i hl hu
  rw [show i=597 by omega]
  exact hi11_415item182

theorem hiLevel11_598 : Span9 highLayer11 598 599 := by
  intro i hl hu
  rw [show i=598 by omega]
  exact hi11_415item183

theorem hiLevel11_599 : Span9 highLayer11 599 600 := by
  intro i hl hu
  rw [show i=599 by omega]
  exact hi11_415item184

theorem hiLevel11_600 : Span9 highLayer11 600 601 := by
  intro i hl hu
  rw [show i=600 by omega]
  exact hi11_415item185

theorem hiLevel11_601 : Span9 highLayer11 601 602 := by
  intro i hl hu
  rw [show i=601 by omega]
  exact hi11_415item186

theorem hiLevel11_602 : Span9 highLayer11 602 603 := by
  intro i hl hu
  rw [show i=602 by omega]
  exact hi11_415item187

theorem hiLevel11_603 : Span9 highLayer11 603 604 := by
  intro i hl hu
  rw [show i=603 by omega]
  exact hi11_415item188

theorem hiLevel11_604 : Span9 highLayer11 604 605 := by
  intro i hl hu
  rw [show i=604 by omega]
  exact hi11_415item189

theorem hiLevel11_605 : Span9 highLayer11 605 606 := by
  intro i hl hu
  rw [show i=605 by omega]
  exact hi11_415item190

theorem hiLevel11_606 : Span9 highLayer11 606 607 := by
  intro i hl hu
  rw [show i=606 by omega]
  exact hi11_415item191

theorem hiLevel11_607 : Span9 highLayer11 607 608 := by
  intro i hl hu
  rw [show i=607 by omega]
  exact hi11_415item192

theorem hiLevel11_608 : Span9 highLayer11 608 609 := by
  intro i hl hu
  rw [show i=608 by omega]
  exact hi11_415item193

theorem hiLevel11_609 : Span9 highLayer11 609 610 := by
  intro i hl hu
  rw [show i=609 by omega]
  exact hi11_415item194

theorem hiLevel11_610 : Span9 highLayer11 610 611 := by
  intro i hl hu
  rw [show i=610 by omega]
  exact hi11_415item195

theorem hiLevel11_611 : Span9 highLayer11 611 612 := by
  intro i hl hu
  rw [show i=611 by omega]
  exact hi11_415item196

theorem hiLevel11_612 : Span9 highLayer11 612 613 := by
  intro i hl hu
  rw [show i=612 by omega]
  exact hi11_415item197

theorem hiLevel11_613 : Span9 highLayer11 613 614 := by
  intro i hl hu
  rw [show i=613 by omega]
  exact hi11_415item198

theorem hiLevel11_614 : Span9 highLayer11 614 615 := by
  intro i hl hu
  rw [show i=614 by omega]
  exact hi11_415item199

theorem hiLevel11_615 : Span9 highLayer11 615 616 := by
  intro i hl hu
  rw [show i=615 by omega]
  exact hi11_415item200

theorem hiLevel11_616 : Span9 highLayer11 616 617 := by
  intro i hl hu
  rw [show i=616 by omega]
  exact hi11_415item201

theorem hiLevel11_617 : Span9 highLayer11 617 618 := by
  intro i hl hu
  rw [show i=617 by omega]
  exact hi11_415item202

theorem full_span11 : Span9 any11 13 618 :=
  (span_join9 any11 13 315 618
    (span_join9 any11 13 164 315
    (span_join9 any11 13 88 164
    (span_join9 any11 13 50 88
    (span_join9 any11 13 31 50
    (span_join9 any11 13 22 31
    (span_join9 any11 13 17 22
    (span_join9 any11 13 15 17
    (span_join9 any11 13 14 15
    (ordinary11 low11Level13)
    (ordinary11 low11Level14))
    (span_join9 any11 15 16 17
    (ordinary11 low11Level15)
    (ordinary11 low11Level16)))
    (span_join9 any11 17 19 22
    (span_join9 any11 17 18 19
    (ordinary11 low11Level17)
    (ordinary11 low11Level18))
    (span_join9 any11 19 20 22
    (ordinary11 low11Level19)
    (span_join9 any11 20 21 22
    (ordinary11 low11Level20)
    (ordinary11 low11Level21)))))
    (span_join9 any11 22 26 31
    (span_join9 any11 22 24 26
    (span_join9 any11 22 23 24
    (ordinary11 low11Level22)
    (ordinary11 low11Level23))
    (span_join9 any11 24 25 26
    (ordinary11 low11Level24)
    (ordinary11 low11Level25)))
    (span_join9 any11 26 28 31
    (span_join9 any11 26 27 28
    (ordinary11 low11Level26)
    (ordinary11 low11Level27))
    (span_join9 any11 28 29 31
    (ordinary11 low11Level28)
    (span_join9 any11 29 30 31
    (ordinary11 low11Level29)
    (ordinary11 low11Level30))))))
    (span_join9 any11 31 40 50
    (span_join9 any11 31 35 40
    (span_join9 any11 31 33 35
    (span_join9 any11 31 32 33
    (ordinary11 low11Level31)
    (ordinary11 low11Level32))
    (span_join9 any11 33 34 35
    (ordinary11 low11Level33)
    (ordinary11 low11Level34)))
    (span_join9 any11 35 37 40
    (span_join9 any11 35 36 37
    (ordinary11 low11Level35)
    (ordinary11 low11Level36))
    (span_join9 any11 37 38 40
    (ordinary11 low11Level37)
    (span_join9 any11 38 39 40
    (ordinary11 low11Level38)
    (ordinary11 low11Level39)))))
    (span_join9 any11 40 45 50
    (span_join9 any11 40 42 45
    (span_join9 any11 40 41 42
    (ordinary11 low11Level40)
    (ordinary11 low11Level41))
    (span_join9 any11 42 43 45
    (ordinary11 low11Level42)
    (span_join9 any11 43 44 45
    (ordinary11 low11Level43)
    (ordinary11 low11Level44))))
    (span_join9 any11 45 47 50
    (span_join9 any11 45 46 47
    (ordinary11 low11Level45)
    (ordinary11 low11Level46))
    (span_join9 any11 47 48 50
    (ordinary11 low11Level47)
    (span_join9 any11 48 49 50
    (ordinary11 low11Level48)
    (ordinary11 low11Level49)))))))
    (span_join9 any11 50 69 88
    (span_join9 any11 50 59 69
    (span_join9 any11 50 54 59
    (span_join9 any11 50 52 54
    (span_join9 any11 50 51 52
    (ordinary11 low11Level50)
    (ordinary11 low11Level51))
    (span_join9 any11 52 53 54
    (ordinary11 low11Level52)
    (ordinary11 low11Level53)))
    (span_join9 any11 54 56 59
    (span_join9 any11 54 55 56
    (ordinary11 low11Level54)
    (ordinary11 low11Level55))
    (span_join9 any11 56 57 59
    (ordinary11 low11Level56)
    (span_join9 any11 57 58 59
    (ordinary11 low11Level57)
    (ordinary11 low11Level58)))))
    (span_join9 any11 59 64 69
    (span_join9 any11 59 61 64
    (span_join9 any11 59 60 61
    (ordinary11 low11Level59)
    (ordinary11 low11Level60))
    (span_join9 any11 61 62 64
    (ordinary11 low11Level61)
    (span_join9 any11 62 63 64
    (ordinary11 low11Level62)
    (ordinary11 low11Level63))))
    (span_join9 any11 64 66 69
    (span_join9 any11 64 65 66
    (ordinary11 low11Level64)
    (ordinary11 low11Level65))
    (span_join9 any11 66 67 69
    (ordinary11 low11Level66)
    (span_join9 any11 67 68 69
    (ordinary11 low11Level67)
    (ordinary11 low11Level68))))))
    (span_join9 any11 69 78 88
    (span_join9 any11 69 73 78
    (span_join9 any11 69 71 73
    (span_join9 any11 69 70 71
    (ordinary11 low11Level69)
    (ordinary11 low11Level70))
    (span_join9 any11 71 72 73
    (ordinary11 low11Level71)
    (ordinary11 low11Level72)))
    (span_join9 any11 73 75 78
    (span_join9 any11 73 74 75
    (ordinary11 low11Level73)
    (ordinary11 low11Level74))
    (span_join9 any11 75 76 78
    (ordinary11 low11Level75)
    (span_join9 any11 76 77 78
    (ordinary11 low11Level76)
    (ordinary11 low11Level77)))))
    (span_join9 any11 78 83 88
    (span_join9 any11 78 80 83
    (span_join9 any11 78 79 80
    (ordinary11 low11Level78)
    (ordinary11 low11Level79))
    (span_join9 any11 80 81 83
    (ordinary11 low11Level80)
    (span_join9 any11 81 82 83
    (ordinary11 low11Level81)
    (ordinary11 low11Level82))))
    (span_join9 any11 83 85 88
    (span_join9 any11 83 84 85
    (ordinary11 low11Level83)
    (ordinary11 low11Level84))
    (span_join9 any11 85 86 88
    (ordinary11 low11Level85)
    (span_join9 any11 86 87 88
    (ordinary11 low11Level86)
    (ordinary11 low11Level87))))))))
    (span_join9 any11 88 126 164
    (span_join9 any11 88 107 126
    (span_join9 any11 88 97 107
    (span_join9 any11 88 92 97
    (span_join9 any11 88 90 92
    (span_join9 any11 88 89 90
    (ordinary11 low11Level88)
    (ordinary11 low11Level89))
    (span_join9 any11 90 91 92
    (ordinary11 low11Level90)
    (ordinary11 low11Level91)))
    (span_join9 any11 92 94 97
    (span_join9 any11 92 93 94
    (upper11 hiLevel11_92)
    (upper11 hiLevel11_93))
    (span_join9 any11 94 95 97
    (upper11 hiLevel11_94)
    (span_join9 any11 95 96 97
    (upper11 hiLevel11_95)
    (upper11 hiLevel11_96)))))
    (span_join9 any11 97 102 107
    (span_join9 any11 97 99 102
    (span_join9 any11 97 98 99
    (upper11 hiLevel11_97)
    (upper11 hiLevel11_98))
    (span_join9 any11 99 100 102
    (upper11 hiLevel11_99)
    (span_join9 any11 100 101 102
    (upper11 hiLevel11_100)
    (upper11 hiLevel11_101))))
    (span_join9 any11 102 104 107
    (span_join9 any11 102 103 104
    (upper11 hiLevel11_102)
    (upper11 hiLevel11_103))
    (span_join9 any11 104 105 107
    (upper11 hiLevel11_104)
    (span_join9 any11 105 106 107
    (upper11 hiLevel11_105)
    (upper11 hiLevel11_106))))))
    (span_join9 any11 107 116 126
    (span_join9 any11 107 111 116
    (span_join9 any11 107 109 111
    (span_join9 any11 107 108 109
    (upper11 hiLevel11_107)
    (upper11 hiLevel11_108))
    (span_join9 any11 109 110 111
    (upper11 hiLevel11_109)
    (upper11 hiLevel11_110)))
    (span_join9 any11 111 113 116
    (span_join9 any11 111 112 113
    (upper11 hiLevel11_111)
    (upper11 hiLevel11_112))
    (span_join9 any11 113 114 116
    (upper11 hiLevel11_113)
    (span_join9 any11 114 115 116
    (upper11 hiLevel11_114)
    (upper11 hiLevel11_115)))))
    (span_join9 any11 116 121 126
    (span_join9 any11 116 118 121
    (span_join9 any11 116 117 118
    (upper11 hiLevel11_116)
    (upper11 hiLevel11_117))
    (span_join9 any11 118 119 121
    (upper11 hiLevel11_118)
    (span_join9 any11 119 120 121
    (upper11 hiLevel11_119)
    (upper11 hiLevel11_120))))
    (span_join9 any11 121 123 126
    (span_join9 any11 121 122 123
    (upper11 hiLevel11_121)
    (upper11 hiLevel11_122))
    (span_join9 any11 123 124 126
    (upper11 hiLevel11_123)
    (span_join9 any11 124 125 126
    (upper11 hiLevel11_124)
    (upper11 hiLevel11_125)))))))
    (span_join9 any11 126 145 164
    (span_join9 any11 126 135 145
    (span_join9 any11 126 130 135
    (span_join9 any11 126 128 130
    (span_join9 any11 126 127 128
    (upper11 hiLevel11_126)
    (upper11 hiLevel11_127))
    (span_join9 any11 128 129 130
    (upper11 hiLevel11_128)
    (upper11 hiLevel11_129)))
    (span_join9 any11 130 132 135
    (span_join9 any11 130 131 132
    (ordinary11 low11Level130)
    (upper11 hiLevel11_131))
    (span_join9 any11 132 133 135
    (upper11 hiLevel11_132)
    (span_join9 any11 133 134 135
    (upper11 hiLevel11_133)
    (upper11 hiLevel11_134)))))
    (span_join9 any11 135 140 145
    (span_join9 any11 135 137 140
    (span_join9 any11 135 136 137
    (upper11 hiLevel11_135)
    (upper11 hiLevel11_136))
    (span_join9 any11 137 138 140
    (upper11 hiLevel11_137)
    (span_join9 any11 138 139 140
    (upper11 hiLevel11_138)
    (upper11 hiLevel11_139))))
    (span_join9 any11 140 142 145
    (span_join9 any11 140 141 142
    (upper11 hiLevel11_140)
    (upper11 hiLevel11_141))
    (span_join9 any11 142 143 145
    (upper11 hiLevel11_142)
    (span_join9 any11 143 144 145
    (upper11 hiLevel11_143)
    (upper11 hiLevel11_144))))))
    (span_join9 any11 145 154 164
    (span_join9 any11 145 149 154
    (span_join9 any11 145 147 149
    (span_join9 any11 145 146 147
    (upper11 hiLevel11_145)
    (upper11 hiLevel11_146))
    (span_join9 any11 147 148 149
    (upper11 hiLevel11_147)
    (upper11 hiLevel11_148)))
    (span_join9 any11 149 151 154
    (span_join9 any11 149 150 151
    (upper11 hiLevel11_149)
    (upper11 hiLevel11_150))
    (span_join9 any11 151 152 154
    (upper11 hiLevel11_151)
    (span_join9 any11 152 153 154
    (upper11 hiLevel11_152)
    (upper11 hiLevel11_153)))))
    (span_join9 any11 154 159 164
    (span_join9 any11 154 156 159
    (span_join9 any11 154 155 156
    (upper11 hiLevel11_154)
    (upper11 hiLevel11_155))
    (span_join9 any11 156 157 159
    (upper11 hiLevel11_156)
    (span_join9 any11 157 158 159
    (upper11 hiLevel11_157)
    (upper11 hiLevel11_158))))
    (span_join9 any11 159 161 164
    (span_join9 any11 159 160 161
    (upper11 hiLevel11_159)
    (upper11 hiLevel11_160))
    (span_join9 any11 161 162 164
    (upper11 hiLevel11_161)
    (span_join9 any11 162 163 164
    (upper11 hiLevel11_162)
    (upper11 hiLevel11_163)))))))))
    (span_join9 any11 164 239 315
    (span_join9 any11 164 201 239
    (span_join9 any11 164 182 201
    (span_join9 any11 164 173 182
    (span_join9 any11 164 168 173
    (span_join9 any11 164 166 168
    (span_join9 any11 164 165 166
    (upper11 hiLevel11_164)
    (ordinary11 low11Level165))
    (span_join9 any11 166 167 168
    (upper11 hiLevel11_166)
    (upper11 hiLevel11_167)))
    (span_join9 any11 168 170 173
    (span_join9 any11 168 169 170
    (upper11 hiLevel11_168)
    (upper11 hiLevel11_169))
    (span_join9 any11 170 171 173
    (upper11 hiLevel11_170)
    (span_join9 any11 171 172 173
    (upper11 hiLevel11_171)
    (upper11 hiLevel11_172)))))
    (span_join9 any11 173 177 182
    (span_join9 any11 173 175 177
    (span_join9 any11 173 174 175
    (upper11 hiLevel11_173)
    (upper11 hiLevel11_174))
    (span_join9 any11 175 176 177
    (upper11 hiLevel11_175)
    (upper11 hiLevel11_176)))
    (span_join9 any11 177 179 182
    (span_join9 any11 177 178 179
    (upper11 hiLevel11_177)
    (upper11 hiLevel11_178))
    (span_join9 any11 179 180 182
    (upper11 hiLevel11_179)
    (span_join9 any11 180 181 182
    (upper11 hiLevel11_180)
    (upper11 hiLevel11_181))))))
    (span_join9 any11 182 191 201
    (span_join9 any11 182 186 191
    (span_join9 any11 182 184 186
    (span_join9 any11 182 183 184
    (upper11 hiLevel11_182)
    (upper11 hiLevel11_183))
    (span_join9 any11 184 185 186
    (upper11 hiLevel11_184)
    (upper11 hiLevel11_185)))
    (span_join9 any11 186 188 191
    (span_join9 any11 186 187 188
    (upper11 hiLevel11_186)
    (upper11 hiLevel11_187))
    (span_join9 any11 188 189 191
    (upper11 hiLevel11_188)
    (span_join9 any11 189 190 191
    (upper11 hiLevel11_189)
    (upper11 hiLevel11_190)))))
    (span_join9 any11 191 196 201
    (span_join9 any11 191 193 196
    (span_join9 any11 191 192 193
    (upper11 hiLevel11_191)
    (upper11 hiLevel11_192))
    (span_join9 any11 193 194 196
    (upper11 hiLevel11_193)
    (span_join9 any11 194 195 196
    (upper11 hiLevel11_194)
    (upper11 hiLevel11_195))))
    (span_join9 any11 196 198 201
    (span_join9 any11 196 197 198
    (upper11 hiLevel11_196)
    (upper11 hiLevel11_197))
    (span_join9 any11 198 199 201
    (upper11 hiLevel11_198)
    (span_join9 any11 199 200 201
    (upper11 hiLevel11_199)
    (upper11 hiLevel11_200)))))))
    (span_join9 any11 201 220 239
    (span_join9 any11 201 210 220
    (span_join9 any11 201 205 210
    (span_join9 any11 201 203 205
    (span_join9 any11 201 202 203
    (upper11 hiLevel11_201)
    (upper11 hiLevel11_202))
    (span_join9 any11 203 204 205
    (upper11 hiLevel11_203)
    (upper11 hiLevel11_204)))
    (span_join9 any11 205 207 210
    (span_join9 any11 205 206 207
    (upper11 hiLevel11_205)
    (upper11 hiLevel11_206))
    (span_join9 any11 207 208 210
    (upper11 hiLevel11_207)
    (span_join9 any11 208 209 210
    (upper11 hiLevel11_208)
    (upper11 hiLevel11_209)))))
    (span_join9 any11 210 215 220
    (span_join9 any11 210 212 215
    (span_join9 any11 210 211 212
    (upper11 hiLevel11_210)
    (upper11 hiLevel11_211))
    (span_join9 any11 212 213 215
    (upper11 hiLevel11_212)
    (span_join9 any11 213 214 215
    (upper11 hiLevel11_213)
    (upper11 hiLevel11_214))))
    (span_join9 any11 215 217 220
    (span_join9 any11 215 216 217
    (upper11 hiLevel11_215)
    (upper11 hiLevel11_216))
    (span_join9 any11 217 218 220
    (upper11 hiLevel11_217)
    (span_join9 any11 218 219 220
    (upper11 hiLevel11_218)
    (upper11 hiLevel11_219))))))
    (span_join9 any11 220 229 239
    (span_join9 any11 220 224 229
    (span_join9 any11 220 222 224
    (span_join9 any11 220 221 222
    (upper11 hiLevel11_220)
    (upper11 hiLevel11_221))
    (span_join9 any11 222 223 224
    (upper11 hiLevel11_222)
    (upper11 hiLevel11_223)))
    (span_join9 any11 224 226 229
    (span_join9 any11 224 225 226
    (upper11 hiLevel11_224)
    (upper11 hiLevel11_225))
    (span_join9 any11 226 227 229
    (upper11 hiLevel11_226)
    (span_join9 any11 227 228 229
    (upper11 hiLevel11_227)
    (upper11 hiLevel11_228)))))
    (span_join9 any11 229 234 239
    (span_join9 any11 229 231 234
    (span_join9 any11 229 230 231
    (upper11 hiLevel11_229)
    (upper11 hiLevel11_230))
    (span_join9 any11 231 232 234
    (upper11 hiLevel11_231)
    (span_join9 any11 232 233 234
    (upper11 hiLevel11_232)
    (upper11 hiLevel11_233))))
    (span_join9 any11 234 236 239
    (span_join9 any11 234 235 236
    (upper11 hiLevel11_234)
    (upper11 hiLevel11_235))
    (span_join9 any11 236 237 239
    (upper11 hiLevel11_236)
    (span_join9 any11 237 238 239
    (upper11 hiLevel11_237)
    (upper11 hiLevel11_238))))))))
    (span_join9 any11 239 277 315
    (span_join9 any11 239 258 277
    (span_join9 any11 239 248 258
    (span_join9 any11 239 243 248
    (span_join9 any11 239 241 243
    (span_join9 any11 239 240 241
    (upper11 hiLevel11_239)
    (upper11 hiLevel11_240))
    (span_join9 any11 241 242 243
    (upper11 hiLevel11_241)
    (upper11 hiLevel11_242)))
    (span_join9 any11 243 245 248
    (span_join9 any11 243 244 245
    (upper11 hiLevel11_243)
    (upper11 hiLevel11_244))
    (span_join9 any11 245 246 248
    (upper11 hiLevel11_245)
    (span_join9 any11 246 247 248
    (upper11 hiLevel11_246)
    (upper11 hiLevel11_247)))))
    (span_join9 any11 248 253 258
    (span_join9 any11 248 250 253
    (span_join9 any11 248 249 250
    (upper11 hiLevel11_248)
    (upper11 hiLevel11_249))
    (span_join9 any11 250 251 253
    (upper11 hiLevel11_250)
    (span_join9 any11 251 252 253
    (upper11 hiLevel11_251)
    (upper11 hiLevel11_252))))
    (span_join9 any11 253 255 258
    (span_join9 any11 253 254 255
    (upper11 hiLevel11_253)
    (upper11 hiLevel11_254))
    (span_join9 any11 255 256 258
    (upper11 hiLevel11_255)
    (span_join9 any11 256 257 258
    (upper11 hiLevel11_256)
    (upper11 hiLevel11_257))))))
    (span_join9 any11 258 267 277
    (span_join9 any11 258 262 267
    (span_join9 any11 258 260 262
    (span_join9 any11 258 259 260
    (upper11 hiLevel11_258)
    (upper11 hiLevel11_259))
    (span_join9 any11 260 261 262
    (upper11 hiLevel11_260)
    (upper11 hiLevel11_261)))
    (span_join9 any11 262 264 267
    (span_join9 any11 262 263 264
    (upper11 hiLevel11_262)
    (upper11 hiLevel11_263))
    (span_join9 any11 264 265 267
    (upper11 hiLevel11_264)
    (span_join9 any11 265 266 267
    (upper11 hiLevel11_265)
    (upper11 hiLevel11_266)))))
    (span_join9 any11 267 272 277
    (span_join9 any11 267 269 272
    (span_join9 any11 267 268 269
    (upper11 hiLevel11_267)
    (upper11 hiLevel11_268))
    (span_join9 any11 269 270 272
    (upper11 hiLevel11_269)
    (span_join9 any11 270 271 272
    (upper11 hiLevel11_270)
    (upper11 hiLevel11_271))))
    (span_join9 any11 272 274 277
    (span_join9 any11 272 273 274
    (upper11 hiLevel11_272)
    (upper11 hiLevel11_273))
    (span_join9 any11 274 275 277
    (upper11 hiLevel11_274)
    (span_join9 any11 275 276 277
    (upper11 hiLevel11_275)
    (upper11 hiLevel11_276)))))))
    (span_join9 any11 277 296 315
    (span_join9 any11 277 286 296
    (span_join9 any11 277 281 286
    (span_join9 any11 277 279 281
    (span_join9 any11 277 278 279
    (upper11 hiLevel11_277)
    (upper11 hiLevel11_278))
    (span_join9 any11 279 280 281
    (upper11 hiLevel11_279)
    (upper11 hiLevel11_280)))
    (span_join9 any11 281 283 286
    (span_join9 any11 281 282 283
    (upper11 hiLevel11_281)
    (upper11 hiLevel11_282))
    (span_join9 any11 283 284 286
    (upper11 hiLevel11_283)
    (span_join9 any11 284 285 286
    (upper11 hiLevel11_284)
    (upper11 hiLevel11_285)))))
    (span_join9 any11 286 291 296
    (span_join9 any11 286 288 291
    (span_join9 any11 286 287 288
    (upper11 hiLevel11_286)
    (upper11 hiLevel11_287))
    (span_join9 any11 288 289 291
    (upper11 hiLevel11_288)
    (span_join9 any11 289 290 291
    (upper11 hiLevel11_289)
    (upper11 hiLevel11_290))))
    (span_join9 any11 291 293 296
    (span_join9 any11 291 292 293
    (upper11 hiLevel11_291)
    (upper11 hiLevel11_292))
    (span_join9 any11 293 294 296
    (upper11 hiLevel11_293)
    (span_join9 any11 294 295 296
    (upper11 hiLevel11_294)
    (upper11 hiLevel11_295))))))
    (span_join9 any11 296 305 315
    (span_join9 any11 296 300 305
    (span_join9 any11 296 298 300
    (span_join9 any11 296 297 298
    (upper11 hiLevel11_296)
    (upper11 hiLevel11_297))
    (span_join9 any11 298 299 300
    (upper11 hiLevel11_298)
    (upper11 hiLevel11_299)))
    (span_join9 any11 300 302 305
    (span_join9 any11 300 301 302
    (upper11 hiLevel11_300)
    (upper11 hiLevel11_301))
    (span_join9 any11 302 303 305
    (upper11 hiLevel11_302)
    (span_join9 any11 303 304 305
    (upper11 hiLevel11_303)
    (upper11 hiLevel11_304)))))
    (span_join9 any11 305 310 315
    (span_join9 any11 305 307 310
    (span_join9 any11 305 306 307
    (upper11 hiLevel11_305)
    (upper11 hiLevel11_306))
    (span_join9 any11 307 308 310
    (upper11 hiLevel11_307)
    (span_join9 any11 308 309 310
    (upper11 hiLevel11_308)
    (upper11 hiLevel11_309))))
    (span_join9 any11 310 312 315
    (span_join9 any11 310 311 312
    (upper11 hiLevel11_310)
    (upper11 hiLevel11_311))
    (span_join9 any11 312 313 315
    (upper11 hiLevel11_312)
    (span_join9 any11 313 314 315
    (upper11 hiLevel11_313)
    (upper11 hiLevel11_314))))))))))
    (span_join9 any11 315 466 618
    (span_join9 any11 315 390 466
    (span_join9 any11 315 352 390
    (span_join9 any11 315 333 352
    (span_join9 any11 315 324 333
    (span_join9 any11 315 319 324
    (span_join9 any11 315 317 319
    (span_join9 any11 315 316 317
    (upper11 hiLevel11_315)
    (upper11 hiLevel11_316))
    (span_join9 any11 317 318 319
    (upper11 hiLevel11_317)
    (upper11 hiLevel11_318)))
    (span_join9 any11 319 321 324
    (span_join9 any11 319 320 321
    (upper11 hiLevel11_319)
    (upper11 hiLevel11_320))
    (span_join9 any11 321 322 324
    (upper11 hiLevel11_321)
    (span_join9 any11 322 323 324
    (upper11 hiLevel11_322)
    (upper11 hiLevel11_323)))))
    (span_join9 any11 324 328 333
    (span_join9 any11 324 326 328
    (span_join9 any11 324 325 326
    (upper11 hiLevel11_324)
    (upper11 hiLevel11_325))
    (span_join9 any11 326 327 328
    (upper11 hiLevel11_326)
    (upper11 hiLevel11_327)))
    (span_join9 any11 328 330 333
    (span_join9 any11 328 329 330
    (upper11 hiLevel11_328)
    (upper11 hiLevel11_329))
    (span_join9 any11 330 331 333
    (upper11 hiLevel11_330)
    (span_join9 any11 331 332 333
    (upper11 hiLevel11_331)
    (upper11 hiLevel11_332))))))
    (span_join9 any11 333 342 352
    (span_join9 any11 333 337 342
    (span_join9 any11 333 335 337
    (span_join9 any11 333 334 335
    (upper11 hiLevel11_333)
    (upper11 hiLevel11_334))
    (span_join9 any11 335 336 337
    (upper11 hiLevel11_335)
    (upper11 hiLevel11_336)))
    (span_join9 any11 337 339 342
    (span_join9 any11 337 338 339
    (upper11 hiLevel11_337)
    (upper11 hiLevel11_338))
    (span_join9 any11 339 340 342
    (upper11 hiLevel11_339)
    (span_join9 any11 340 341 342
    (upper11 hiLevel11_340)
    (upper11 hiLevel11_341)))))
    (span_join9 any11 342 347 352
    (span_join9 any11 342 344 347
    (span_join9 any11 342 343 344
    (upper11 hiLevel11_342)
    (upper11 hiLevel11_343))
    (span_join9 any11 344 345 347
    (upper11 hiLevel11_344)
    (span_join9 any11 345 346 347
    (upper11 hiLevel11_345)
    (upper11 hiLevel11_346))))
    (span_join9 any11 347 349 352
    (span_join9 any11 347 348 349
    (upper11 hiLevel11_347)
    (upper11 hiLevel11_348))
    (span_join9 any11 349 350 352
    (upper11 hiLevel11_349)
    (span_join9 any11 350 351 352
    (upper11 hiLevel11_350)
    (upper11 hiLevel11_351)))))))
    (span_join9 any11 352 371 390
    (span_join9 any11 352 361 371
    (span_join9 any11 352 356 361
    (span_join9 any11 352 354 356
    (span_join9 any11 352 353 354
    (upper11 hiLevel11_352)
    (upper11 hiLevel11_353))
    (span_join9 any11 354 355 356
    (upper11 hiLevel11_354)
    (upper11 hiLevel11_355)))
    (span_join9 any11 356 358 361
    (span_join9 any11 356 357 358
    (upper11 hiLevel11_356)
    (upper11 hiLevel11_357))
    (span_join9 any11 358 359 361
    (upper11 hiLevel11_358)
    (span_join9 any11 359 360 361
    (upper11 hiLevel11_359)
    (upper11 hiLevel11_360)))))
    (span_join9 any11 361 366 371
    (span_join9 any11 361 363 366
    (span_join9 any11 361 362 363
    (upper11 hiLevel11_361)
    (upper11 hiLevel11_362))
    (span_join9 any11 363 364 366
    (upper11 hiLevel11_363)
    (span_join9 any11 364 365 366
    (upper11 hiLevel11_364)
    (upper11 hiLevel11_365))))
    (span_join9 any11 366 368 371
    (span_join9 any11 366 367 368
    (upper11 hiLevel11_366)
    (upper11 hiLevel11_367))
    (span_join9 any11 368 369 371
    (upper11 hiLevel11_368)
    (span_join9 any11 369 370 371
    (upper11 hiLevel11_369)
    (upper11 hiLevel11_370))))))
    (span_join9 any11 371 380 390
    (span_join9 any11 371 375 380
    (span_join9 any11 371 373 375
    (span_join9 any11 371 372 373
    (upper11 hiLevel11_371)
    (upper11 hiLevel11_372))
    (span_join9 any11 373 374 375
    (upper11 hiLevel11_373)
    (upper11 hiLevel11_374)))
    (span_join9 any11 375 377 380
    (span_join9 any11 375 376 377
    (upper11 hiLevel11_375)
    (upper11 hiLevel11_376))
    (span_join9 any11 377 378 380
    (upper11 hiLevel11_377)
    (span_join9 any11 378 379 380
    (upper11 hiLevel11_378)
    (upper11 hiLevel11_379)))))
    (span_join9 any11 380 385 390
    (span_join9 any11 380 382 385
    (span_join9 any11 380 381 382
    (upper11 hiLevel11_380)
    (upper11 hiLevel11_381))
    (span_join9 any11 382 383 385
    (upper11 hiLevel11_382)
    (span_join9 any11 383 384 385
    (upper11 hiLevel11_383)
    (upper11 hiLevel11_384))))
    (span_join9 any11 385 387 390
    (span_join9 any11 385 386 387
    (upper11 hiLevel11_385)
    (upper11 hiLevel11_386))
    (span_join9 any11 387 388 390
    (upper11 hiLevel11_387)
    (span_join9 any11 388 389 390
    (upper11 hiLevel11_388)
    (upper11 hiLevel11_389))))))))
    (span_join9 any11 390 428 466
    (span_join9 any11 390 409 428
    (span_join9 any11 390 399 409
    (span_join9 any11 390 394 399
    (span_join9 any11 390 392 394
    (span_join9 any11 390 391 392
    (upper11 hiLevel11_390)
    (upper11 hiLevel11_391))
    (span_join9 any11 392 393 394
    (upper11 hiLevel11_392)
    (upper11 hiLevel11_393)))
    (span_join9 any11 394 396 399
    (span_join9 any11 394 395 396
    (upper11 hiLevel11_394)
    (upper11 hiLevel11_395))
    (span_join9 any11 396 397 399
    (upper11 hiLevel11_396)
    (span_join9 any11 397 398 399
    (upper11 hiLevel11_397)
    (upper11 hiLevel11_398)))))
    (span_join9 any11 399 404 409
    (span_join9 any11 399 401 404
    (span_join9 any11 399 400 401
    (upper11 hiLevel11_399)
    (upper11 hiLevel11_400))
    (span_join9 any11 401 402 404
    (upper11 hiLevel11_401)
    (span_join9 any11 402 403 404
    (upper11 hiLevel11_402)
    (upper11 hiLevel11_403))))
    (span_join9 any11 404 406 409
    (span_join9 any11 404 405 406
    (upper11 hiLevel11_404)
    (upper11 hiLevel11_405))
    (span_join9 any11 406 407 409
    (upper11 hiLevel11_406)
    (span_join9 any11 407 408 409
    (upper11 hiLevel11_407)
    (upper11 hiLevel11_408))))))
    (span_join9 any11 409 418 428
    (span_join9 any11 409 413 418
    (span_join9 any11 409 411 413
    (span_join9 any11 409 410 411
    (upper11 hiLevel11_409)
    (upper11 hiLevel11_410))
    (span_join9 any11 411 412 413
    (upper11 hiLevel11_411)
    (upper11 hiLevel11_412)))
    (span_join9 any11 413 415 418
    (span_join9 any11 413 414 415
    (upper11 hiLevel11_413)
    (upper11 hiLevel11_414))
    (span_join9 any11 415 416 418
    (upper11 hiLevel11_415)
    (span_join9 any11 416 417 418
    (upper11 hiLevel11_416)
    (upper11 hiLevel11_417)))))
    (span_join9 any11 418 423 428
    (span_join9 any11 418 420 423
    (span_join9 any11 418 419 420
    (upper11 hiLevel11_418)
    (upper11 hiLevel11_419))
    (span_join9 any11 420 421 423
    (upper11 hiLevel11_420)
    (span_join9 any11 421 422 423
    (upper11 hiLevel11_421)
    (upper11 hiLevel11_422))))
    (span_join9 any11 423 425 428
    (span_join9 any11 423 424 425
    (upper11 hiLevel11_423)
    (upper11 hiLevel11_424))
    (span_join9 any11 425 426 428
    (upper11 hiLevel11_425)
    (span_join9 any11 426 427 428
    (upper11 hiLevel11_426)
    (upper11 hiLevel11_427)))))))
    (span_join9 any11 428 447 466
    (span_join9 any11 428 437 447
    (span_join9 any11 428 432 437
    (span_join9 any11 428 430 432
    (span_join9 any11 428 429 430
    (upper11 hiLevel11_428)
    (upper11 hiLevel11_429))
    (span_join9 any11 430 431 432
    (upper11 hiLevel11_430)
    (upper11 hiLevel11_431)))
    (span_join9 any11 432 434 437
    (span_join9 any11 432 433 434
    (upper11 hiLevel11_432)
    (upper11 hiLevel11_433))
    (span_join9 any11 434 435 437
    (upper11 hiLevel11_434)
    (span_join9 any11 435 436 437
    (upper11 hiLevel11_435)
    (upper11 hiLevel11_436)))))
    (span_join9 any11 437 442 447
    (span_join9 any11 437 439 442
    (span_join9 any11 437 438 439
    (upper11 hiLevel11_437)
    (upper11 hiLevel11_438))
    (span_join9 any11 439 440 442
    (upper11 hiLevel11_439)
    (span_join9 any11 440 441 442
    (upper11 hiLevel11_440)
    (upper11 hiLevel11_441))))
    (span_join9 any11 442 444 447
    (span_join9 any11 442 443 444
    (upper11 hiLevel11_442)
    (upper11 hiLevel11_443))
    (span_join9 any11 444 445 447
    (upper11 hiLevel11_444)
    (span_join9 any11 445 446 447
    (upper11 hiLevel11_445)
    (upper11 hiLevel11_446))))))
    (span_join9 any11 447 456 466
    (span_join9 any11 447 451 456
    (span_join9 any11 447 449 451
    (span_join9 any11 447 448 449
    (upper11 hiLevel11_447)
    (upper11 hiLevel11_448))
    (span_join9 any11 449 450 451
    (upper11 hiLevel11_449)
    (upper11 hiLevel11_450)))
    (span_join9 any11 451 453 456
    (span_join9 any11 451 452 453
    (upper11 hiLevel11_451)
    (upper11 hiLevel11_452))
    (span_join9 any11 453 454 456
    (upper11 hiLevel11_453)
    (span_join9 any11 454 455 456
    (upper11 hiLevel11_454)
    (upper11 hiLevel11_455)))))
    (span_join9 any11 456 461 466
    (span_join9 any11 456 458 461
    (span_join9 any11 456 457 458
    (upper11 hiLevel11_456)
    (upper11 hiLevel11_457))
    (span_join9 any11 458 459 461
    (upper11 hiLevel11_458)
    (span_join9 any11 459 460 461
    (upper11 hiLevel11_459)
    (upper11 hiLevel11_460))))
    (span_join9 any11 461 463 466
    (span_join9 any11 461 462 463
    (upper11 hiLevel11_461)
    (upper11 hiLevel11_462))
    (span_join9 any11 463 464 466
    (upper11 hiLevel11_463)
    (span_join9 any11 464 465 466
    (upper11 hiLevel11_464)
    (upper11 hiLevel11_465)))))))))
    (span_join9 any11 466 542 618
    (span_join9 any11 466 504 542
    (span_join9 any11 466 485 504
    (span_join9 any11 466 475 485
    (span_join9 any11 466 470 475
    (span_join9 any11 466 468 470
    (span_join9 any11 466 467 468
    (upper11 hiLevel11_466)
    (upper11 hiLevel11_467))
    (span_join9 any11 468 469 470
    (upper11 hiLevel11_468)
    (upper11 hiLevel11_469)))
    (span_join9 any11 470 472 475
    (span_join9 any11 470 471 472
    (upper11 hiLevel11_470)
    (upper11 hiLevel11_471))
    (span_join9 any11 472 473 475
    (upper11 hiLevel11_472)
    (span_join9 any11 473 474 475
    (upper11 hiLevel11_473)
    (upper11 hiLevel11_474)))))
    (span_join9 any11 475 480 485
    (span_join9 any11 475 477 480
    (span_join9 any11 475 476 477
    (upper11 hiLevel11_475)
    (upper11 hiLevel11_476))
    (span_join9 any11 477 478 480
    (upper11 hiLevel11_477)
    (span_join9 any11 478 479 480
    (upper11 hiLevel11_478)
    (upper11 hiLevel11_479))))
    (span_join9 any11 480 482 485
    (span_join9 any11 480 481 482
    (upper11 hiLevel11_480)
    (upper11 hiLevel11_481))
    (span_join9 any11 482 483 485
    (upper11 hiLevel11_482)
    (span_join9 any11 483 484 485
    (upper11 hiLevel11_483)
    (upper11 hiLevel11_484))))))
    (span_join9 any11 485 494 504
    (span_join9 any11 485 489 494
    (span_join9 any11 485 487 489
    (span_join9 any11 485 486 487
    (upper11 hiLevel11_485)
    (upper11 hiLevel11_486))
    (span_join9 any11 487 488 489
    (upper11 hiLevel11_487)
    (upper11 hiLevel11_488)))
    (span_join9 any11 489 491 494
    (span_join9 any11 489 490 491
    (upper11 hiLevel11_489)
    (upper11 hiLevel11_490))
    (span_join9 any11 491 492 494
    (upper11 hiLevel11_491)
    (span_join9 any11 492 493 494
    (upper11 hiLevel11_492)
    (upper11 hiLevel11_493)))))
    (span_join9 any11 494 499 504
    (span_join9 any11 494 496 499
    (span_join9 any11 494 495 496
    (upper11 hiLevel11_494)
    (upper11 hiLevel11_495))
    (span_join9 any11 496 497 499
    (upper11 hiLevel11_496)
    (span_join9 any11 497 498 499
    (upper11 hiLevel11_497)
    (upper11 hiLevel11_498))))
    (span_join9 any11 499 501 504
    (span_join9 any11 499 500 501
    (upper11 hiLevel11_499)
    (upper11 hiLevel11_500))
    (span_join9 any11 501 502 504
    (upper11 hiLevel11_501)
    (span_join9 any11 502 503 504
    (upper11 hiLevel11_502)
    (upper11 hiLevel11_503)))))))
    (span_join9 any11 504 523 542
    (span_join9 any11 504 513 523
    (span_join9 any11 504 508 513
    (span_join9 any11 504 506 508
    (span_join9 any11 504 505 506
    (upper11 hiLevel11_504)
    (upper11 hiLevel11_505))
    (span_join9 any11 506 507 508
    (upper11 hiLevel11_506)
    (upper11 hiLevel11_507)))
    (span_join9 any11 508 510 513
    (span_join9 any11 508 509 510
    (upper11 hiLevel11_508)
    (upper11 hiLevel11_509))
    (span_join9 any11 510 511 513
    (upper11 hiLevel11_510)
    (span_join9 any11 511 512 513
    (upper11 hiLevel11_511)
    (upper11 hiLevel11_512)))))
    (span_join9 any11 513 518 523
    (span_join9 any11 513 515 518
    (span_join9 any11 513 514 515
    (upper11 hiLevel11_513)
    (upper11 hiLevel11_514))
    (span_join9 any11 515 516 518
    (upper11 hiLevel11_515)
    (span_join9 any11 516 517 518
    (upper11 hiLevel11_516)
    (upper11 hiLevel11_517))))
    (span_join9 any11 518 520 523
    (span_join9 any11 518 519 520
    (upper11 hiLevel11_518)
    (upper11 hiLevel11_519))
    (span_join9 any11 520 521 523
    (upper11 hiLevel11_520)
    (span_join9 any11 521 522 523
    (upper11 hiLevel11_521)
    (upper11 hiLevel11_522))))))
    (span_join9 any11 523 532 542
    (span_join9 any11 523 527 532
    (span_join9 any11 523 525 527
    (span_join9 any11 523 524 525
    (upper11 hiLevel11_523)
    (upper11 hiLevel11_524))
    (span_join9 any11 525 526 527
    (upper11 hiLevel11_525)
    (upper11 hiLevel11_526)))
    (span_join9 any11 527 529 532
    (span_join9 any11 527 528 529
    (upper11 hiLevel11_527)
    (upper11 hiLevel11_528))
    (span_join9 any11 529 530 532
    (upper11 hiLevel11_529)
    (span_join9 any11 530 531 532
    (upper11 hiLevel11_530)
    (upper11 hiLevel11_531)))))
    (span_join9 any11 532 537 542
    (span_join9 any11 532 534 537
    (span_join9 any11 532 533 534
    (upper11 hiLevel11_532)
    (upper11 hiLevel11_533))
    (span_join9 any11 534 535 537
    (upper11 hiLevel11_534)
    (span_join9 any11 535 536 537
    (upper11 hiLevel11_535)
    (upper11 hiLevel11_536))))
    (span_join9 any11 537 539 542
    (span_join9 any11 537 538 539
    (upper11 hiLevel11_537)
    (upper11 hiLevel11_538))
    (span_join9 any11 539 540 542
    (upper11 hiLevel11_539)
    (span_join9 any11 540 541 542
    (upper11 hiLevel11_540)
    (upper11 hiLevel11_541))))))))
    (span_join9 any11 542 580 618
    (span_join9 any11 542 561 580
    (span_join9 any11 542 551 561
    (span_join9 any11 542 546 551
    (span_join9 any11 542 544 546
    (span_join9 any11 542 543 544
    (upper11 hiLevel11_542)
    (upper11 hiLevel11_543))
    (span_join9 any11 544 545 546
    (upper11 hiLevel11_544)
    (upper11 hiLevel11_545)))
    (span_join9 any11 546 548 551
    (span_join9 any11 546 547 548
    (upper11 hiLevel11_546)
    (upper11 hiLevel11_547))
    (span_join9 any11 548 549 551
    (upper11 hiLevel11_548)
    (span_join9 any11 549 550 551
    (upper11 hiLevel11_549)
    (upper11 hiLevel11_550)))))
    (span_join9 any11 551 556 561
    (span_join9 any11 551 553 556
    (span_join9 any11 551 552 553
    (upper11 hiLevel11_551)
    (upper11 hiLevel11_552))
    (span_join9 any11 553 554 556
    (upper11 hiLevel11_553)
    (span_join9 any11 554 555 556
    (upper11 hiLevel11_554)
    (upper11 hiLevel11_555))))
    (span_join9 any11 556 558 561
    (span_join9 any11 556 557 558
    (upper11 hiLevel11_556)
    (upper11 hiLevel11_557))
    (span_join9 any11 558 559 561
    (upper11 hiLevel11_558)
    (span_join9 any11 559 560 561
    (upper11 hiLevel11_559)
    (upper11 hiLevel11_560))))))
    (span_join9 any11 561 570 580
    (span_join9 any11 561 565 570
    (span_join9 any11 561 563 565
    (span_join9 any11 561 562 563
    (upper11 hiLevel11_561)
    (upper11 hiLevel11_562))
    (span_join9 any11 563 564 565
    (upper11 hiLevel11_563)
    (upper11 hiLevel11_564)))
    (span_join9 any11 565 567 570
    (span_join9 any11 565 566 567
    (upper11 hiLevel11_565)
    (upper11 hiLevel11_566))
    (span_join9 any11 567 568 570
    (upper11 hiLevel11_567)
    (span_join9 any11 568 569 570
    (upper11 hiLevel11_568)
    (upper11 hiLevel11_569)))))
    (span_join9 any11 570 575 580
    (span_join9 any11 570 572 575
    (span_join9 any11 570 571 572
    (upper11 hiLevel11_570)
    (upper11 hiLevel11_571))
    (span_join9 any11 572 573 575
    (upper11 hiLevel11_572)
    (span_join9 any11 573 574 575
    (upper11 hiLevel11_573)
    (upper11 hiLevel11_574))))
    (span_join9 any11 575 577 580
    (span_join9 any11 575 576 577
    (upper11 hiLevel11_575)
    (upper11 hiLevel11_576))
    (span_join9 any11 577 578 580
    (upper11 hiLevel11_577)
    (span_join9 any11 578 579 580
    (upper11 hiLevel11_578)
    (upper11 hiLevel11_579)))))))
    (span_join9 any11 580 599 618
    (span_join9 any11 580 589 599
    (span_join9 any11 580 584 589
    (span_join9 any11 580 582 584
    (span_join9 any11 580 581 582
    (upper11 hiLevel11_580)
    (upper11 hiLevel11_581))
    (span_join9 any11 582 583 584
    (upper11 hiLevel11_582)
    (upper11 hiLevel11_583)))
    (span_join9 any11 584 586 589
    (span_join9 any11 584 585 586
    (upper11 hiLevel11_584)
    (upper11 hiLevel11_585))
    (span_join9 any11 586 587 589
    (upper11 hiLevel11_586)
    (span_join9 any11 587 588 589
    (upper11 hiLevel11_587)
    (upper11 hiLevel11_588)))))
    (span_join9 any11 589 594 599
    (span_join9 any11 589 591 594
    (span_join9 any11 589 590 591
    (upper11 hiLevel11_589)
    (upper11 hiLevel11_590))
    (span_join9 any11 591 592 594
    (upper11 hiLevel11_591)
    (span_join9 any11 592 593 594
    (upper11 hiLevel11_592)
    (upper11 hiLevel11_593))))
    (span_join9 any11 594 596 599
    (span_join9 any11 594 595 596
    (upper11 hiLevel11_594)
    (upper11 hiLevel11_595))
    (span_join9 any11 596 597 599
    (upper11 hiLevel11_596)
    (span_join9 any11 597 598 599
    (upper11 hiLevel11_597)
    (upper11 hiLevel11_598))))))
    (span_join9 any11 599 608 618
    (span_join9 any11 599 603 608
    (span_join9 any11 599 601 603
    (span_join9 any11 599 600 601
    (upper11 hiLevel11_599)
    (upper11 hiLevel11_600))
    (span_join9 any11 601 602 603
    (upper11 hiLevel11_601)
    (upper11 hiLevel11_602)))
    (span_join9 any11 603 605 608
    (span_join9 any11 603 604 605
    (upper11 hiLevel11_603)
    (upper11 hiLevel11_604))
    (span_join9 any11 605 606 608
    (upper11 hiLevel11_605)
    (span_join9 any11 606 607 608
    (upper11 hiLevel11_606)
    (upper11 hiLevel11_607)))))
    (span_join9 any11 608 613 618
    (span_join9 any11 608 610 613
    (span_join9 any11 608 609 610
    (upper11 hiLevel11_608)
    (upper11 hiLevel11_609))
    (span_join9 any11 610 611 613
    (upper11 hiLevel11_610)
    (span_join9 any11 611 612 613
    (upper11 hiLevel11_611)
    (upper11 hiLevel11_612))))
    (span_join9 any11 613 615 618
    (span_join9 any11 613 614 615
    (upper11 hiLevel11_613)
    (upper11 hiLevel11_614))
    (span_join9 any11 615 616 618
    (upper11 hiLevel11_615)
    (span_join9 any11 616 617 618
    (upper11 hiLevel11_616)
    (upper11 hiLevel11_617)))))))))))
#print axioms low11Level13
#print axioms low11Level14
#print axioms low11Level15
#print axioms low11Level16
#print axioms low11Level17
#print axioms low11Level18
#print axioms low11Level19
#print axioms low11Level20
#print axioms low11Level21
#print axioms low11Level22
#print axioms low11Level23
#print axioms low11Level24
#print axioms low11Level25
#print axioms low11Level26
#print axioms low11Level27
#print axioms low11Level28
#print axioms low11Level29
#print axioms low11Level30
#print axioms low11Level31
#print axioms low11Level32
#print axioms low11Level33
#print axioms low11Level34
#print axioms low11Level35
#print axioms low11Level36
#print axioms low11Level37
#print axioms low11Level38
#print axioms low11Level39
#print axioms low11Level40
#print axioms low11Level41
#print axioms low11Level42
#print axioms low11Level43
#print axioms low11Level44
#print axioms low11Level45
#print axioms low11Level46
#print axioms low11Level47
#print axioms low11Level48
#print axioms low11Level49
#print axioms low11Level50
#print axioms low11Level51
#print axioms low11Level52
#print axioms low11Level53
#print axioms low11Level54
#print axioms low11Level55
#print axioms low11Level56
#print axioms low11Level57
#print axioms low11Level58
#print axioms low11Level59
#print axioms low11Level60
#print axioms low11Level61
#print axioms low11Level62
#print axioms low11Level63
#print axioms low11Level64
#print axioms low11Level65
#print axioms low11Level66
#print axioms low11Level67
#print axioms low11Level68
#print axioms low11Level69
#print axioms low11Level70
#print axioms low11Level71
#print axioms low11Level72
#print axioms low11Level73
#print axioms low11Level74
#print axioms low11Level75
#print axioms low11Level76
#print axioms low11Level77
#print axioms low11Level78
#print axioms low11Level79
#print axioms low11Level80
#print axioms low11Level81
#print axioms low11Level82
#print axioms low11Level83
#print axioms low11Level84
#print axioms low11Level85
#print axioms low11Level86
#print axioms low11Level87
#print axioms low11Level88
#print axioms low11Level89
#print axioms low11Level90
#print axioms low11Level91
#print axioms low11Level130
#print axioms low11Level165
#print axioms hiLevel11_92
#print axioms hiLevel11_93
#print axioms hiLevel11_94
#print axioms hiLevel11_95
#print axioms hiLevel11_96
#print axioms hiLevel11_97
#print axioms hiLevel11_98
#print axioms hiLevel11_99
#print axioms hiLevel11_100
#print axioms hiLevel11_101
#print axioms hiLevel11_102
#print axioms hiLevel11_103
#print axioms hiLevel11_104
#print axioms hiLevel11_105
#print axioms hiLevel11_106
#print axioms hiLevel11_107
#print axioms hiLevel11_108
#print axioms hiLevel11_109
#print axioms hiLevel11_110
#print axioms hiLevel11_111
#print axioms hiLevel11_112
#print axioms hiLevel11_113
#print axioms hiLevel11_114
#print axioms hiLevel11_115
#print axioms hiLevel11_116
#print axioms hiLevel11_117
#print axioms hiLevel11_118
#print axioms hiLevel11_119
#print axioms hiLevel11_120
#print axioms hiLevel11_121
#print axioms hiLevel11_122
#print axioms hiLevel11_123
#print axioms hiLevel11_124
#print axioms hiLevel11_125
#print axioms hiLevel11_126
#print axioms hiLevel11_127
#print axioms hiLevel11_128
#print axioms hiLevel11_129
#print axioms hiLevel11_131
#print axioms hiLevel11_132
#print axioms hiLevel11_133
#print axioms hiLevel11_134
#print axioms hiLevel11_135
#print axioms hiLevel11_136
#print axioms hiLevel11_137
#print axioms hiLevel11_138
#print axioms hiLevel11_139
#print axioms hiLevel11_140
#print axioms hiLevel11_141
#print axioms hiLevel11_142
#print axioms hiLevel11_143
#print axioms hiLevel11_144
#print axioms hiLevel11_145
#print axioms hiLevel11_146
#print axioms hiLevel11_147
#print axioms hiLevel11_148
#print axioms hiLevel11_149
#print axioms hiLevel11_150
#print axioms hiLevel11_151
#print axioms hiLevel11_152
#print axioms hiLevel11_153
#print axioms hiLevel11_154
#print axioms hiLevel11_155
#print axioms hiLevel11_156
#print axioms hiLevel11_157
#print axioms hiLevel11_158
#print axioms hiLevel11_159
#print axioms hiLevel11_160
#print axioms hiLevel11_161
#print axioms hiLevel11_162
#print axioms hiLevel11_163
#print axioms hiLevel11_164
#print axioms hiLevel11_166
#print axioms hiLevel11_167
#print axioms hiLevel11_168
#print axioms hiLevel11_169
#print axioms hiLevel11_170
#print axioms hiLevel11_171
#print axioms hiLevel11_172
#print axioms hiLevel11_173
#print axioms hiLevel11_174
#print axioms hiLevel11_175
#print axioms hiLevel11_176
#print axioms hiLevel11_177
#print axioms hiLevel11_178
#print axioms hiLevel11_179
#print axioms hiLevel11_180
#print axioms hiLevel11_181
#print axioms hiLevel11_182
#print axioms hiLevel11_183
#print axioms hiLevel11_184
#print axioms hiLevel11_185
#print axioms hiLevel11_186
#print axioms hiLevel11_187
#print axioms hiLevel11_188
#print axioms hiLevel11_189
#print axioms hiLevel11_190
#print axioms hiLevel11_191
#print axioms hiLevel11_192
#print axioms hiLevel11_193
#print axioms hiLevel11_194
#print axioms hiLevel11_195
#print axioms hiLevel11_196
#print axioms hiLevel11_197
#print axioms hiLevel11_198
#print axioms hiLevel11_199
#print axioms hiLevel11_200
#print axioms hiLevel11_201
#print axioms hiLevel11_202
#print axioms hiLevel11_203
#print axioms hiLevel11_204
#print axioms hiLevel11_205
#print axioms hiLevel11_206
#print axioms hiLevel11_207
#print axioms hiLevel11_208
#print axioms hiLevel11_209
#print axioms hiLevel11_210
#print axioms hiLevel11_211
#print axioms hiLevel11_212
#print axioms hiLevel11_213
#print axioms hiLevel11_214
#print axioms hiLevel11_215
#print axioms hiLevel11_216
#print axioms hiLevel11_217
#print axioms hiLevel11_218
#print axioms hiLevel11_219
#print axioms hiLevel11_220
#print axioms hiLevel11_221
#print axioms hiLevel11_222
#print axioms hiLevel11_223
#print axioms hiLevel11_224
#print axioms hiLevel11_225
#print axioms hiLevel11_226
#print axioms hiLevel11_227
#print axioms hiLevel11_228
#print axioms hiLevel11_229
#print axioms hiLevel11_230
#print axioms hiLevel11_231
#print axioms hiLevel11_232
#print axioms hiLevel11_233
#print axioms hiLevel11_234
#print axioms hiLevel11_235
#print axioms hiLevel11_236
#print axioms hiLevel11_237
#print axioms hiLevel11_238
#print axioms hiLevel11_239
#print axioms hiLevel11_240
#print axioms hiLevel11_241
#print axioms hiLevel11_242
#print axioms hiLevel11_243
#print axioms hiLevel11_244
#print axioms hiLevel11_245
#print axioms hiLevel11_246
#print axioms hiLevel11_247
#print axioms hiLevel11_248
#print axioms hiLevel11_249
#print axioms hiLevel11_250
#print axioms hiLevel11_251
#print axioms hiLevel11_252
#print axioms hiLevel11_253
#print axioms hiLevel11_254
#print axioms hiLevel11_255
#print axioms hiLevel11_256
#print axioms hiLevel11_257
#print axioms hiLevel11_258
#print axioms hiLevel11_259
#print axioms hiLevel11_260
#print axioms hiLevel11_261
#print axioms hiLevel11_262
#print axioms hiLevel11_263
#print axioms hiLevel11_264
#print axioms hiLevel11_265
#print axioms hiLevel11_266
#print axioms hiLevel11_267
#print axioms hiLevel11_268
#print axioms hiLevel11_269
#print axioms hiLevel11_270
#print axioms hiLevel11_271
#print axioms hiLevel11_272
#print axioms hiLevel11_273
#print axioms hiLevel11_274
#print axioms hiLevel11_275
#print axioms hiLevel11_276
#print axioms hiLevel11_277
#print axioms hiLevel11_278
#print axioms hiLevel11_279
#print axioms hiLevel11_280
#print axioms hiLevel11_281
#print axioms hiLevel11_282
#print axioms hiLevel11_283
#print axioms hiLevel11_284
#print axioms hiLevel11_285
#print axioms hiLevel11_286
#print axioms hiLevel11_287
#print axioms hiLevel11_288
#print axioms hiLevel11_289
#print axioms hiLevel11_290
#print axioms hiLevel11_291
#print axioms hiLevel11_292
#print axioms hiLevel11_293
#print axioms hiLevel11_294
#print axioms hiLevel11_295
#print axioms hiLevel11_296
#print axioms hiLevel11_297
#print axioms hiLevel11_298
#print axioms hiLevel11_299
#print axioms hiLevel11_300
#print axioms hiLevel11_301
#print axioms hiLevel11_302
#print axioms hiLevel11_303
#print axioms hiLevel11_304
#print axioms hiLevel11_305
#print axioms hiLevel11_306
#print axioms hiLevel11_307
#print axioms hiLevel11_308
#print axioms hiLevel11_309
#print axioms hiLevel11_310
#print axioms hiLevel11_311
#print axioms hiLevel11_312
#print axioms hiLevel11_313
#print axioms hiLevel11_314
#print axioms hiLevel11_315
#print axioms hiLevel11_316
#print axioms hiLevel11_317
#print axioms hiLevel11_318
#print axioms hiLevel11_319
#print axioms hiLevel11_320
#print axioms hiLevel11_321
#print axioms hiLevel11_322
#print axioms hiLevel11_323
#print axioms hiLevel11_324
#print axioms hiLevel11_325
#print axioms hiLevel11_326
#print axioms hiLevel11_327
#print axioms hiLevel11_328
#print axioms hiLevel11_329
#print axioms hiLevel11_330
#print axioms hiLevel11_331
#print axioms hiLevel11_332
#print axioms hiLevel11_333
#print axioms hiLevel11_334
#print axioms hiLevel11_335
#print axioms hiLevel11_336
#print axioms hiLevel11_337
#print axioms hiLevel11_338
#print axioms hiLevel11_339
#print axioms hiLevel11_340
#print axioms hiLevel11_341
#print axioms hiLevel11_342
#print axioms hiLevel11_343
#print axioms hiLevel11_344
#print axioms hiLevel11_345
#print axioms hiLevel11_346
#print axioms hiLevel11_347
#print axioms hiLevel11_348
#print axioms hiLevel11_349
#print axioms hiLevel11_350
#print axioms hiLevel11_351
#print axioms hiLevel11_352
#print axioms hiLevel11_353
#print axioms hiLevel11_354
#print axioms hiLevel11_355
#print axioms hiLevel11_356
#print axioms hiLevel11_357
#print axioms hiLevel11_358
#print axioms hiLevel11_359
#print axioms hiLevel11_360
#print axioms hiLevel11_361
#print axioms hiLevel11_362
#print axioms hiLevel11_363
#print axioms hiLevel11_364
#print axioms hiLevel11_365
#print axioms hiLevel11_366
#print axioms hiLevel11_367
#print axioms hiLevel11_368
#print axioms hiLevel11_369
#print axioms hiLevel11_370
#print axioms hiLevel11_371
#print axioms hiLevel11_372
#print axioms hiLevel11_373
#print axioms hiLevel11_374
#print axioms hiLevel11_375
#print axioms hiLevel11_376
#print axioms hiLevel11_377
#print axioms hiLevel11_378
#print axioms hiLevel11_379
#print axioms hiLevel11_380
#print axioms hiLevel11_381
#print axioms hiLevel11_382
#print axioms hiLevel11_383
#print axioms hiLevel11_384
#print axioms hiLevel11_385
#print axioms hiLevel11_386
#print axioms hiLevel11_387
#print axioms hiLevel11_388
#print axioms hiLevel11_389
#print axioms hiLevel11_390
#print axioms hiLevel11_391
#print axioms hiLevel11_392
#print axioms hiLevel11_393
#print axioms hiLevel11_394
#print axioms hiLevel11_395
#print axioms hiLevel11_396
#print axioms hiLevel11_397
#print axioms hiLevel11_398
#print axioms hiLevel11_399
#print axioms hiLevel11_400
#print axioms hiLevel11_401
#print axioms hiLevel11_402
#print axioms hiLevel11_403
#print axioms hiLevel11_404
#print axioms hiLevel11_405
#print axioms hiLevel11_406
#print axioms hiLevel11_407
#print axioms hiLevel11_408
#print axioms hiLevel11_409
#print axioms hiLevel11_410
#print axioms hiLevel11_411
#print axioms hiLevel11_412
#print axioms hiLevel11_413
#print axioms hiLevel11_414
#print axioms hiLevel11_415
#print axioms hiLevel11_416
#print axioms hiLevel11_417
#print axioms hiLevel11_418
#print axioms hiLevel11_419
#print axioms hiLevel11_420
#print axioms hiLevel11_421
#print axioms hiLevel11_422
#print axioms hiLevel11_423
#print axioms hiLevel11_424
#print axioms hiLevel11_425
#print axioms hiLevel11_426
#print axioms hiLevel11_427
#print axioms hiLevel11_428
#print axioms hiLevel11_429
#print axioms hiLevel11_430
#print axioms hiLevel11_431
#print axioms hiLevel11_432
#print axioms hiLevel11_433
#print axioms hiLevel11_434
#print axioms hiLevel11_435
#print axioms hiLevel11_436
#print axioms hiLevel11_437
#print axioms hiLevel11_438
#print axioms hiLevel11_439
#print axioms hiLevel11_440
#print axioms hiLevel11_441
#print axioms hiLevel11_442
#print axioms hiLevel11_443
#print axioms hiLevel11_444
#print axioms hiLevel11_445
#print axioms hiLevel11_446
#print axioms hiLevel11_447
#print axioms hiLevel11_448
#print axioms hiLevel11_449
#print axioms hiLevel11_450
#print axioms hiLevel11_451
#print axioms hiLevel11_452
#print axioms hiLevel11_453
#print axioms hiLevel11_454
#print axioms hiLevel11_455
#print axioms hiLevel11_456
#print axioms hiLevel11_457
#print axioms hiLevel11_458
#print axioms hiLevel11_459
#print axioms hiLevel11_460
#print axioms hiLevel11_461
#print axioms hiLevel11_462
#print axioms hiLevel11_463
#print axioms hiLevel11_464
#print axioms hiLevel11_465
#print axioms hiLevel11_466
#print axioms hiLevel11_467
#print axioms hiLevel11_468
#print axioms hiLevel11_469
#print axioms hiLevel11_470
#print axioms hiLevel11_471
#print axioms hiLevel11_472
#print axioms hiLevel11_473
#print axioms hiLevel11_474
#print axioms hiLevel11_475
#print axioms hiLevel11_476
#print axioms hiLevel11_477
#print axioms hiLevel11_478
#print axioms hiLevel11_479
#print axioms hiLevel11_480
#print axioms hiLevel11_481
#print axioms hiLevel11_482
#print axioms hiLevel11_483
#print axioms hiLevel11_484
#print axioms hiLevel11_485
#print axioms hiLevel11_486
#print axioms hiLevel11_487
#print axioms hiLevel11_488
#print axioms hiLevel11_489
#print axioms hiLevel11_490
#print axioms hiLevel11_491
#print axioms hiLevel11_492
#print axioms hiLevel11_493
#print axioms hiLevel11_494
#print axioms hiLevel11_495
#print axioms hiLevel11_496
#print axioms hiLevel11_497
#print axioms hiLevel11_498
#print axioms hiLevel11_499
#print axioms hiLevel11_500
#print axioms hiLevel11_501
#print axioms hiLevel11_502
#print axioms hiLevel11_503
#print axioms hiLevel11_504
#print axioms hiLevel11_505
#print axioms hiLevel11_506
#print axioms hiLevel11_507
#print axioms hiLevel11_508
#print axioms hiLevel11_509
#print axioms hiLevel11_510
#print axioms hiLevel11_511
#print axioms hiLevel11_512
#print axioms hiLevel11_513
#print axioms hiLevel11_514
#print axioms hiLevel11_515
#print axioms hiLevel11_516
#print axioms hiLevel11_517
#print axioms hiLevel11_518
#print axioms hiLevel11_519
#print axioms hiLevel11_520
#print axioms hiLevel11_521
#print axioms hiLevel11_522
#print axioms hiLevel11_523
#print axioms hiLevel11_524
#print axioms hiLevel11_525
#print axioms hiLevel11_526
#print axioms hiLevel11_527
#print axioms hiLevel11_528
#print axioms hiLevel11_529
#print axioms hiLevel11_530
#print axioms hiLevel11_531
#print axioms hiLevel11_532
#print axioms hiLevel11_533
#print axioms hiLevel11_534
#print axioms hiLevel11_535
#print axioms hiLevel11_536
#print axioms hiLevel11_537
#print axioms hiLevel11_538
#print axioms hiLevel11_539
#print axioms hiLevel11_540
#print axioms hiLevel11_541
#print axioms hiLevel11_542
#print axioms hiLevel11_543
#print axioms hiLevel11_544
#print axioms hiLevel11_545
#print axioms hiLevel11_546
#print axioms hiLevel11_547
#print axioms hiLevel11_548
#print axioms hiLevel11_549
#print axioms hiLevel11_550
#print axioms hiLevel11_551
#print axioms hiLevel11_552
#print axioms hiLevel11_553
#print axioms hiLevel11_554
#print axioms hiLevel11_555
#print axioms hiLevel11_556
#print axioms hiLevel11_557
#print axioms hiLevel11_558
#print axioms hiLevel11_559
#print axioms hiLevel11_560
#print axioms hiLevel11_561
#print axioms hiLevel11_562
#print axioms hiLevel11_563
#print axioms hiLevel11_564
#print axioms hiLevel11_565
#print axioms hiLevel11_566
#print axioms hiLevel11_567
#print axioms hiLevel11_568
#print axioms hiLevel11_569
#print axioms hiLevel11_570
#print axioms hiLevel11_571
#print axioms hiLevel11_572
#print axioms hiLevel11_573
#print axioms hiLevel11_574
#print axioms hiLevel11_575
#print axioms hiLevel11_576
#print axioms hiLevel11_577
#print axioms hiLevel11_578
#print axioms hiLevel11_579
#print axioms hiLevel11_580
#print axioms hiLevel11_581
#print axioms hiLevel11_582
#print axioms hiLevel11_583
#print axioms hiLevel11_584
#print axioms hiLevel11_585
#print axioms hiLevel11_586
#print axioms hiLevel11_587
#print axioms hiLevel11_588
#print axioms hiLevel11_589
#print axioms hiLevel11_590
#print axioms hiLevel11_591
#print axioms hiLevel11_592
#print axioms hiLevel11_593
#print axioms hiLevel11_594
#print axioms hiLevel11_595
#print axioms hiLevel11_596
#print axioms hiLevel11_597
#print axioms hiLevel11_598
#print axioms hiLevel11_599
#print axioms hiLevel11_600
#print axioms hiLevel11_601
#print axioms hiLevel11_602
#print axioms hiLevel11_603
#print axioms hiLevel11_604
#print axioms hiLevel11_605
#print axioms hiLevel11_606
#print axioms hiLevel11_607
#print axioms hiLevel11_608
#print axioms hiLevel11_609
#print axioms hiLevel11_610
#print axioms hiLevel11_611
#print axioms hiLevel11_612
#print axioms hiLevel11_613
#print axioms hiLevel11_614
#print axioms hiLevel11_615
#print axioms hiLevel11_616
#print axioms hiLevel11_617
#print axioms full_span11
end OeisA245212
