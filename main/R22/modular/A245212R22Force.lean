import A245212Box21
import A245212R22Block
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.force (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z22 s e x=0) :
    q∣x.divisors.card ∨ ∃ j∈s, q≤e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣d22 s e x:=by
    unfold z22 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht':q∣2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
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
      apply hp.coprime_iff_not_dvd.mpr
      exact fun hh=>(hn i hi).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hh)
    exact hp.coprime_iff_not_dvd.mp hc h

def core22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  k22 s x * ∏ j∈s.erase i,u22 e j

def gain22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  (core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.core (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    0<core22 s e x i :=
  mul_pos v.pk (prod_pos fun j hj=>((v.rest hi).pb j hj).trans_le ((v.rest hi).bu j hj))

theorem Block22.ub (v:Block22 s e x) :
    ∏ i∈s,b22 i≤ ∏ i∈s,u22 e i :=
  prod_le_prod (fun i hi=>(v.pb i hi).le) v.bu

theorem Block22.forceTau (v:Block22 s e x) {q:ℕ} (hq:q∈s)
    (hb:∀ p∈s,p≤q) (ht:q∣x.divisors.card) (i:ℕ) (hi:i∈s) :
    0<gain22 s e x i := by
  have h1: b22 i*S x<F x :=
    (mul_le_mul_of_nonneg_right (show b22 i≤(q:ℤ)-1 by unfold b22;have:=hb i hi;omega)
      (s5_pos v.hx).le).trans_lt (tau_prime_forces_ratio20 (v.hp q hq) v.hx ht)
  have h2:=mul_lt_mul_of_pos_left h1 (Int.natCast_pos.mpr v.pr)
  have h3:=mul_lt_mul_of_pos_right h2 (prod_pos (v.rest hi).pb)
  have h4:=mul_le_mul_of_nonneg_left (v.rest hi).ub v.pk.le
  unfold gain22
  refine mul_pos (sub_pos.mpr ?_) (prod_pos (v.rest hi).py)
  unfold c22 core22
  rw [←mul_prod_erase s b22 hi]
  unfold k22 at *
  linarith only [h3,h4]

#print axioms Block22.force
#print axioms Block22.core
#print axioms Block22.ub
#print axioms Block22.forceTau
end OeisA245212
