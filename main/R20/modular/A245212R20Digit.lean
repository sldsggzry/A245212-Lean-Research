import A245212Supply19
import A245212R20Projection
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


theorem Hit18.digitOne20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hc:(p:ℤ)∣C20 k p) : k+1=p ∨ k+1=2*p := by
  have hl:=h.pmin hp hd
  rw [raw20] at hc
  have ht : (p:ℤ)∣((k:ℤ)+1)*2^(k+1):=by
    rw [show ((k:ℤ)+1)*2^(k+1)=((k:ℤ)+1-p)*2^(k+1)+p+p*(2^(k+1)-1) by ring]
    exact dvd_add hc (dvd_mul_right _ _)
  have hp2 : p.Coprime (2^(k+1)):=(Nat.coprime_two_right.mpr (h.odd.of_dvd_nat hd)).pow_right _
  have hs : p∣k+1:=hp2.dvd_of_dvd_mul_right (by exact_mod_cast ht)
  obtain ⟨s,hs⟩:=hs
  have ha : s≤2:=by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [←hs];omega
  rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>omega

theorem Hit18.digitTwo20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hc:(p:ℤ)^2∣C20 k p) : p=5 ∧ k=9 := by
  have hp' : (p:ℤ)≠0:=by exact_mod_cast hp.ne_zero
  rcases h.digitOne20 hp hd ((dvd_pow_self _ (by decide:2≠0)).trans hc) with h1|h2
  · have he : (k:ℤ)+1=p:=by exact_mod_cast h1
    rw [raw20,he,sub_self,zero_mul,zero_add,pow_two] at hc
    have ht : (p:ℤ)∣1:=(mul_dvd_mul_iff_left hp').mp (by simpa using hc)
    exact (hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast ht))).elim
  · have he : (k:ℤ)+1=2*p:=by exact_mod_cast h2
    rw [raw20,he,h2,Nat.mul_comm 2 p,pow_mul,show (2:ℤ)*p-p=p by ring,
      show (p:ℤ)*(2^p)^2+p=p*((2^p)^2+1) by ring,pow_two (p:ℤ)] at hc
    have ht : (p:ℤ)∣((2:ℤ)^p)^2+1:=(mul_dvd_mul_iff_left hp').mp hc
    have hf : (p:ℤ)∣5:=by
      rw [show (5:ℤ)=((2:ℤ)^p)^2+1-(2^p-2)*(2^p+2) by ring]
      exact dvd_sub ht (dvd_mul_of_dvd_left (binomial18 hp) _)
    have hh : p=5:=(Nat.prime_dvd_prime_iff_eq hp ep5).mp (by exact_mod_cast hf)
    omega

theorem Hit18.digitFour20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    ¬(p:ℤ)^4∣C20 k p := by
  intro hc
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 hp hd ((pow_dvd_pow _ (by decide:2≤4)).trans hc)
  norm_num [C20,E18,M18] at hc

theorem Hit18.fiveNine20 {m e x:ℕ} (h:Hit18 9 m) (v:Split17 m 5 e x) (he:0<e) :
    e=1 ∧ (2:ℤ)∣F x := by
  have h1 : e=1:=by
    by_contra! h2
    have h3 : 1≤f17 x:=by
      rw [f17,one_le_div (by exact_mod_cast p5_pos v.pos)]
      exact_mod_cast P_le_F v.pos
    have hv : f17 (5^2)≤f17 m:=by
      rw [v.eq,f17_mul (v.cop.pow_left _)]
      exact (f17_mono ep5 (by omega:2≤e)).trans
        (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep5.pos)).le h3)
    have ht:=(mul_le_mul_of_nonneg_left hv (f17_pos (by decide:0<2^9)).le).trans_lt h.fm
    rw [f17_pp ep5,f17_pp Nat.prime_two,F_two,ep5_2.2] at ht
    norm_num at ht
  subst e
  refine ⟨rfl,?_⟩
  have hh:=h.line
  rw [H,v.s,v.f,ep5_1.1,ep5_1.2] at hh
  norm_num [M18,E18] at hh
  omega

#print axioms Hit18.digitOne20
#print axioms Hit18.digitTwo20
#print axioms Hit18.digitFour20
#print axioms Hit18.fiveNine20
end OeisA245212
