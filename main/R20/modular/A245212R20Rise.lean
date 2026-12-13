import A245212Supply19
import A245212R20Period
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


theorem grow20 {p x:ℕ} (h:(x:ℤ) ≡ 1 [ZMOD (p:ℤ)]) (d:ℕ) :
    (x:ℤ)^(p^d) ≡ 1 [ZMOD (p:ℤ)^(d+1)] := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    let y:ℤ:=(x:ℤ)^(p^d)
    have hy : y ≡ 1 [ZMOD (p:ℤ)]:=by simpa [y] using h.pow (p^d)
    have hs : (p:ℤ)∣∑ i∈Finset.range p,y^i:=by
      have hz : (p:ℤ)∣∑ i∈Finset.range p,(y^i-1):=by
        apply Finset.dvd_sum;intro i _
        exact Int.modEq_iff_dvd.mp (by simpa using (hy.pow i).symm)
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hz
      simpa using dvd_add hz (dvd_refl (p:ℤ))
    have ht:=mul_dvd_mul hs (Int.modEq_iff_dvd.mp ih.symm)
    change (p:ℤ)*(p:ℤ)^(d+1)∣(∑ i∈Finset.range p,y^i)*(y-1) at ht
    rw [geom_sum_mul,mul_comm (p:ℤ),←pow_succ] at ht
    rw [pow_succ p,pow_mul]
    exact (Int.modEq_iff_dvd.mpr ht).symm

theorem raise20 {p q b c d:ℕ} (hp:p.Prime) (hc:p.Coprime q) (hbc:b≤c)
    (hq:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) (hb:b ≡ c [MOD p^d]) :
    (q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^(d+1)] := by
  obtain ⟨u,hu⟩:=(Nat.modEq_iff_dvd' hbc).mp hb
  have ht : c=u*p^d+b:=by rw [Nat.mul_comm];omega
  rw [ht,pow_add (q:ℤ)] at hq ⊢
  have hh:=Int.modEq_iff_dvd.mp hq
  rw [←sub_one_mul,←Nat.cast_pow q b] at hh
  have hz:=Int.modEq_iff_dvd.mpr (stripN19 (hc.pow_right b) hh)
  have ha:=(frobenius20 hp (q^u) d)
  rw [Nat.cast_pow,←pow_mul] at ha
  have hs:=grow20 (x:=q^u) (p:=p) (by rw [Nat.cast_pow];exact (hz.trans ha).symm) d
  rw [Nat.cast_pow,←pow_mul] at hs
  simpa using (hs.symm.mul_right ((q:ℤ)^b))

#print axioms grow20
#print axioms raise20
end OeisA245212
