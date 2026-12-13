import A245212Supply19
import A245212R20Count
import A245212R20Witness
import A245212R20Digits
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


theorem Hit18.crossOne20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) (hz:¬p∣k+1) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧
      (¬p∣b ∨ ¬(q:ℤ)^b ≡ 1 [ZMOD (p:ℤ)]) := by
  obtain ⟨e,x,v⟩:=split17 h.pos hp
  have he:=v.powpos hd
  by_contra! hb
  have hw : Quiet20 (p^1) x:=by
    apply local_clocks20 hp (h.odd.of_dvd_nat hd) v.pos v.cop (by decide)
    intro q b hq hb' hv
    rw [pow_one]
    have hne:q≠p:=by intro hh;subst q;exact v.clear (hv.pd hb')
    exact hb q b hq hne hb' (v.right.trans hv)
  have hc:=hw.obstruction h v he (by decide)
  rw [pow_one] at hc
  exact hz ((h.digitIff20 hp hd).mp hc)

theorem Hit18.collapse20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m)
    (hz:∀ q b:ℕ, q.Prime → q≠p → 0<b → Part17 m (q^b) → p*(p-1)∣b) :
    k+1=p ∨ k+1=2*p := by
  apply h.digitOne20 hp hd
  rw [h.digitIff20 hp hd]
  by_contra hu
  obtain ⟨q,b,hq,hn,hb,hv,hc⟩:=h.crossOne20 hp hd hu
  have hh:=hz q b hq hn hb hv
  rcases hc with hc|hc
  · exact hc ((dvd_mul_right _ _).trans hh)
  · obtain ⟨u,he⟩:=(dvd_mul_left _ _).trans hh
    apply hc;rw [he,pow_mul]
    simpa using (fermat20 hp ((Nat.coprime_primes hp hq).mpr (Ne.symm hn))).pow u

theorem clock_obstruction20 {k m:ℕ} (ho:Odd m) (ha:a (2^k*m)=(σ 1 (2^k*m):ℤ))
    {p:ℕ} (hp:p.Prime) (hd:p∣m) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧ ¬p^2*(p-1)∣b := by
  have h0 : 0<m:=by have:=Nat.odd_iff.mp ho;omega
  exact (show Hit18 k m from ⟨ho,hp.one_lt.trans_le (Nat.le_of_dvd h0 hd),ha⟩).cross20 hp hd

theorem conjecture_clock20 (k:ℕ) {m:ℕ} (ho:Odd m)
    (hs:1<m → ∃ p:ℕ, p.Prime ∧ p∣m ∧
      ∀ q b:ℕ, q.Prime → q≠p → 0<b → Part17 m (q^b) → p^2*(p-1)∣b) :
    a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t:ℕ, 2^k*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1:m=1
  · exact ⟨k,by simp [h1]⟩
  obtain ⟨p,hp,hd,hx⟩:=hs (by have:=Nat.odd_iff.mp ho;omega)
  obtain ⟨q,b,hq,hn,hb,hv,hf⟩:=clock_obstruction20 ho ha hp hd
  exact (hf (hx q b hq hn hb hv)).elim

theorem two_indices20 {p q x:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q) (hx:0<x)
    (hc:(p*q).Coprime x) (hu:¬p∣q-1) (hf:¬(p:ℤ)∣F x) (hg:¬(q:ℤ)∣F x)
    (T:Finset (ℕ×ℕ)) (h:∀ t∈T, 0<t.1 ∧ 0<t.2 ∧
      a (p^t.1*(q^t.2*x))=(σ 1 (p^t.1*(q^t.2*x)):ℤ)) :
    T.card≤q+2*p-4 := by
  have hv:¬(p:ℤ)∣(q:ℤ)-1:=by
    rw [←Nat.cast_one (R:=ℤ),←Nat.cast_sub hq.one_le]
    exact mt Int.natCast_dvd_natCast.mp hu
  have hw:¬(q:ℤ)∣(p:ℤ)-1:=by
    rw [←Nat.cast_one (R:=ℤ),←Nat.cast_sub hp.one_le]
    intro hh
    have ht:=Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Int.natCast_dvd_natCast.mp hh)
    omega
  have v:Grid20 p q x:=⟨hp,hq,hx,(Nat.coprime_primes hp hq).mpr hl.ne,
    hc.of_dvd_left (dvd_mul_right _ _),hc.of_dvd_left (dvd_mul_left _ _),hv,hw,hf,hg⟩
  exact v.count T (fun t ht=>⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2⟩)

#print axioms Hit18.crossOne20
#print axioms Hit18.collapse20
#print axioms clock_obstruction20
#print axioms conjecture_clock20
#print axioms two_indices20
end OeisA245212
