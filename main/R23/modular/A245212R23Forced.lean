import A245212Radical22
import A245212R23Residual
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


def gain23 (s:Finset ℕ) (e:ℕ→ℕ) (x t i:ℕ) :=
  ((t:ℤ)*core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.force23 (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z23 s e x t=0) :
    q∣t ∨ q∣x.divisors.card ∨ ∃ j∈s, q∣e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣(t:ℤ)*d22 s e x:=by
    unfold z23 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hj:q∣t*(2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e) := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
  rcases hp.dvd_mul.mp hj with h|ht'
  · exact Or.inl h
  right
  have hn2:¬ q∣2:=fun hd=>by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
  have hnx:=hp.coprime_iff_not_dvd.mp (v.cop q hq)
  have hnb:¬ q∣(tot22 s)^2:=by
    have hc:q.Coprime (tot22 s):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.hp i hi).one_lt) hd
      have:=hb i hi;omega
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  rcases hp.dvd_mul.mp ht' with h|h
  · have hr:=(hp.dvd_mul.mp h).resolve_right hnb
    exact Or.inl ((hp.dvd_mul.mp ((hp.dvd_mul.mp hr).resolve_left hn2)).resolve_left hnx)
  · right
    by_contra! hn
    have hc:q.Coprime (tau22 s e):=by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hp.coprime_iff_not_dvd.mpr (hn i hi)
    exact hp.coprime_iff_not_dvd.mp hc h


theorem Block22.tangent23 (v:Block22 s e x)
    (hr:0<res23 s e x t) (hz:z23 s e x t=0) :
    ∑ i∈s,gain23 s e x t i<0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  unfold res23 at hr
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain23 s e x t i=(t:ℤ)*k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain23 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,hr,h4]

theorem Block22.inc23 (v:Block22 s e x) (ht:1≤t) (i:ℕ) (hi:i∈s) :
    gain22 s e x i ≤ gain23 s e x t i:=by
  unfold gain22 gain23
  have h0:=le_mul_of_one_le_left (v.core i hi).le (show 1≤(t:ℤ) by exact_mod_cast ht)
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le

#print axioms Block22.force23
#print axioms Block22.tangent23
#print axioms Block22.inc23
end OeisA245212
