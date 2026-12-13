import A245212Round7
import A245212R17Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem SF_zero17 (p : ℕ) : S (p^0)=1 ∧ F (p^0)=1 := by norm_num [S,F,P]

theorem ep3 : Nat.Prime 3 := by decide

theorem ep3_1 : S (3^1)=4 ∧ F (3^1)=7 := by
  have hi:=SF_zero17 3
  rw [S_step ep3 0,F_step ep3 0,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_2 : S (3^2)=13 ∧ F (3^2)=34 := by
  have hi:=ep3_1
  rw [S_step ep3 1,F_step ep3 1,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_3 : S (3^3)=40 ∧ F (3^3)=142 := by
  have hi:=ep3_2
  rw [S_step ep3 2,F_step ep3 2,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep3_4 : S (3^4)=121 ∧ F (3^4)=547 := by
  have hi:=ep3_3
  rw [S_step ep3 3,F_step ep3 3,hi.1,hi.2,P_pp ep3]
  norm_num

theorem ep5 : Nat.Prime 5 := by decide

theorem ep5_1 : S (5^1)=6 ∧ F (5^1)=11 := by
  have hi:=SF_zero17 5
  rw [S_step ep5 0,F_step ep5 0,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_2 : S (5^2)=31 ∧ F (5^2)=86 := by
  have hi:=ep5_1
  rw [S_step ep5 1,F_step ep5 1,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_3 : S (5^3)=156 ∧ F (5^3)=586 := by
  have hi:=ep5_2
  rw [S_step ep5 2,F_step ep5 2,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_4 : S (5^4)=781 ∧ F (5^4)=3711 := by
  have hi:=ep5_3
  rw [S_step ep5 3,F_step ep5 3,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_5 : S (5^5)=3906 ∧ F (5^5)=22461 := by
  have hi:=ep5_4
  rw [S_step ep5 4,F_step ep5 4,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep5_6 : S (5^6)=19531 ∧ F (5^6)=131836 := by
  have hi:=ep5_5
  rw [S_step ep5 5,F_step ep5 5,hi.1,hi.2,P_pp ep5]
  norm_num

theorem ep7 : Nat.Prime 7 := by decide

theorem ep7_1 : S (7^1)=8 ∧ F (7^1)=15 := by
  have hi:=SF_zero17 7
  rw [S_step ep7 0,F_step ep7 0,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_2 : S (7^2)=57 ∧ F (7^2)=162 := by
  have hi:=ep7_1
  rw [S_step ep7 1,F_step ep7 1,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_3 : S (7^3)=400 ∧ F (7^3)=1534 := by
  have hi:=ep7_2
  rw [S_step ep7 2,F_step ep7 2,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_4 : S (7^4)=2801 ∧ F (7^4)=13539 := by
  have hi:=ep7_3
  rw [S_step ep7 3,F_step ep7 3,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_5 : S (7^5)=19608 ∧ F (7^5)=114381 := by
  have hi:=ep7_4
  rw [S_step ep7 4,F_step ep7 4,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_6 : S (7^6)=137257 ∧ F (7^6)=937924 := by
  have hi:=ep7_5
  rw [S_step ep7 5,F_step ep7 5,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_7 : S (7^7)=960800 ∧ F (7^7)=7526268 := by
  have hi:=ep7_6
  rw [S_step ep7 6,F_step ep7 6,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_8 : S (7^8)=6725601 ∧ F (7^8)=59409477 := by
  have hi:=ep7_7
  rw [S_step ep7 7,F_step ep7 7,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_9 : S (7^9)=47079208 ∧ F (7^9)=462945547 := by
  have hi:=ep7_8
  rw [S_step ep7 8,F_step ep7 8,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep7_10 : S (7^10)=329554457 ∧ F (7^10)=3570173286 := by
  have hi:=ep7_9
  rw [S_step ep7 9,F_step ep7 9,hi.1,hi.2,P_pp ep7]
  norm_num

theorem ep31 : Nat.Prime 31 := by decide

theorem ep31_1 : S (31^1)=32 ∧ F (31^1)=63 := by
  have hi:=SF_zero17 31
  rw [S_step ep31 0,F_step ep31 0,hi.1,hi.2,P_pp ep31]
  norm_num

theorem ep31_2 : S (31^2)=993 ∧ F (31^2)=2946 := by
  have hi:=ep31_1
  rw [S_step ep31 1,F_step ep31 1,hi.1,hi.2,P_pp ep31]
  norm_num

theorem rate4_3_1 : 7815/10000≤r17 4 3 (3^1) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_1.1,ep3_1.2];norm_num

theorem rate4_3_2 : 834/1000≤r17 4 3 (3^2) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_2.1,ep3_2.2];norm_num

theorem rate6_3_2 : 634/1000≤r17 6 5 (3^2) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_2.1,ep3_2.2];norm_num

theorem rate4_3_4 : 998/1000≤r17 4 3 (3^4) := by
  rw [r17,f17_pp ep3,i17_pp,ep3_4.1,ep3_4.2];norm_num

theorem rate4_5_1 : 8472/10000≤r17 4 3 (5^1) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_1.1,ep5_1.2];norm_num

theorem rate4_5_2 : 9067/10000≤r17 4 3 (5^2) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_2.1,ep5_2.2];norm_num

theorem rate4_5_3 : 9706/10000≤r17 4 3 (5^3) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_3.1,ep5_3.2];norm_num

theorem rate2_5_2 : 10603/10000≤r17 2 1 (5^2) := by
  rw [r17,f17_pp ep5,i17_pp,ep5_2.1,ep5_2.2];norm_num

theorem gain4_5_5 {d : ℕ} (hd : 5≤d) : 1054/1000≤r17 4 3 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_5.2];norm_num

theorem gain4_5_6 {d : ℕ} (hd : 6≤d) : 108/100≤r17 4 3 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_6.2];norm_num

theorem gain2_5_4 {d : ℕ} (hd : 4≤d) : 11/10≤r17 2 1 (5^d) := by
  refine le_trans ?_ (r17sat ep5 _ _ hd)
  rw [f17_pp ep5,ep5_4.2];norm_num

theorem gain2_31_2 {d : ℕ} (hd : 2≤d) : 101/100≤r17 2 1 (31^d) := by
  refine le_trans ?_ (r17sat ep31 _ _ hd)
  rw [f17_pp ep31,ep31_2.2];norm_num

theorem gain4_7_4 {d : ℕ} (hd : 4≤d) : 10187/10000≤r17 4 3 (7^d) := by
  refine le_trans ?_ (r17sat ep7 _ _ hd)
  rw [f17_pp ep7,ep7_4.2];norm_num

theorem gain4_7_10 {d : ℕ} (hd : 10≤d) : 1097/1000≤r17 4 3 (7^d) := by
  refine le_trans ?_ (r17sat ep7 _ _ hd)
  rw [f17_pp ep7,ep7_10.2];norm_num

#print axioms SF_zero17
#print axioms ep3
#print axioms ep3_1
#print axioms ep3_2
#print axioms ep3_3
#print axioms ep3_4
#print axioms ep5
#print axioms ep5_1
#print axioms ep5_2
#print axioms ep5_3
#print axioms ep5_4
#print axioms ep5_5
#print axioms ep5_6
#print axioms ep7
#print axioms ep7_1
#print axioms ep7_2
#print axioms ep7_3
#print axioms ep7_4
#print axioms ep7_5
#print axioms ep7_6
#print axioms ep7_7
#print axioms ep7_8
#print axioms ep7_9
#print axioms ep7_10
#print axioms ep31
#print axioms ep31_1
#print axioms ep31_2
#print axioms rate4_3_1
#print axioms rate4_3_2
#print axioms rate6_3_2
#print axioms rate4_3_4
#print axioms rate4_5_1
#print axioms rate4_5_2
#print axioms rate4_5_3
#print axioms rate2_5_2
#print axioms gain4_5_5
#print axioms gain4_5_6
#print axioms gain2_5_4
#print axioms gain2_31_2
#print axioms gain4_7_4
#print axioms gain4_7_10
end OeisA245212
