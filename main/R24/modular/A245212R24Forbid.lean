import A245212Cascade23
import A245212R24Weighted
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def Strict24 (n A B C:ℕ) := ∀ q:ℕ,q.Prime→q∣2*C*n.divisors.card→B*(q-1)<A

theorem State23.top24 (v:State23 s u e x) {q:ℕ} (hq:q∈s)
    (hb:∀ i∈s,i≤q) (hz:z24 s e x (tau22 u e) A B C=0) :
    q∣2*C*(num23 s u e x).divisors.card := by
  have hp:=v.near.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣(C:ℤ)*tau22 u e*d22 s e x:=by
    unfold z24 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
  have hj:q∣2*C*(num23 s u e x).divisors.card*(x*(tot22 s)^2) := by
    apply Int.natCast_dvd_natCast.mp
    rw [v.tau]
    rw [v.near.d] at ht
    push_cast at ht ⊢
    convert ht using 1;ring
  have hc:q.Coprime (tot22 s):=by
    apply Nat.Coprime.prod_right
    intro i hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.near.hp i hi).one_lt) hd
    exact (Nat.sub_lt (v.near.hp i hi).pos Nat.one_pos).not_ge ((hb i hi).trans this)
  exact (hp.dvd_mul.mp hj).resolve_right
    (hp.coprime_iff_not_dvd.mp ((v.near.cop q hq).mul_right (hc.pow_right _)))

theorem State23.rise24 (v:State23 s u e x) (hs:s.Nonempty)
    (h:Strict24 (num23 s u e x) A B C)
    (hz:z24 s e x (tau22 u e) A B C=0) :
    (B:ℤ)*c22 s x*slope22 s (y22 e) <
    (A:ℤ)*tau22 u e*k22 s x*slope22 s (w22 e) := by
  let q:=s.max' hs
  have hq:q∈s:=max'_mem s hs
  have hb:∀ i∈s,i≤q:=fun i hi=>le_max' s i hi
  have ht:=h q (v.near.hp q hq) (v.top24 hq hb hz)
  have hu:A≤A*tau22 u e:=Nat.le_mul_of_pos_right _ v.far.tau_pos
  unfold slope22
  rw [mul_sum,mul_sum]
  refine sum_lt_sum_of_nonempty hs (fun i hi=>?_)
  have h1:B*(i-1)<A*tau22 u e:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hb i hi) 1)).trans_lt (ht.trans_le hu)
  have h2:(B:ℤ)*b22 i<(A:ℤ)*tau22 u e:=by
    have h3:=Int.ofNat_lt.mpr h1
    push_cast [Nat.cast_sub (v.near.hp i hi).one_le] at h3
    exact h3
  have h3:=(v.near.rest hi).ub
  have h4:=mul_le_mul_of_nonneg_right (fs5 v.near.hx) (prod_pos (v.near.rest hi).pb).le
  have h5:=mul_le_mul_of_nonneg_left h3 (f5_pos v.near.hx).le
  have h6:=mul_lt_mul_of_pos_right h2 (mul_pos (Int.natCast_pos.mpr v.near.pr)
    (mul_pos (s5_pos v.near.hx) (prod_pos (v.near.rest hi).pb)))
  have h7:=mul_le_mul_of_nonneg_left (h4.trans h5)
    (show 0≤(A:ℤ)*tau22 u e*rad22 s by positivity)
  unfold c22 k22 w22
  rw [←mul_prod_erase s b22 hi,prod_mul_distrib,←mul_assoc _ (∏ z∈s.erase i,u22 e z)]
  apply mul_lt_mul_of_pos_right _ (prod_pos (v.near.rest hi).py)
  linarith only [h6,h7]

#print axioms State23.top24
#print axioms State23.rise24
end OeisA245212
