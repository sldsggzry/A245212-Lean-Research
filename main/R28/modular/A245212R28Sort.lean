import A245212Quartet26
import A245212R28Assemble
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


theorem sorted28 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:Odd n)
    (hs:n.primeFactors.card=3) :
    ∃ p l r i j k:ℕ, Trio28 p l r i j k := by
  let s:=n.primeFactors
  have hs0:s.card=3:=hs
  obtain ⟨p,hp,hmin⟩:=Finset.exists_min_image s (fun q=>n.factorization q)
    (card_pos.mp (by omega:0<s.card))
  let u:=s.erase p
  have hu:u.card=2:=by rw [show u=s.erase p by rfl,card_erase_of_mem hp,hs0]
  obtain ⟨l,hl,hmin'⟩:=Finset.exists_min_image u (fun q=>n.factorization q)
    (card_pos.mp (by omega:0<u.card))
  have hc:(u.erase l).card=1:=by rw [card_erase_of_mem hl,hu]
  obtain ⟨r,hr⟩:=card_eq_one.mp hc
  have hr':r∈u.erase l:=by rw [hr];simp
  obtain ⟨hrl,hru⟩:=mem_erase.mp hr'
  obtain ⟨hrp,hrs⟩:=mem_erase.mp hru
  obtain ⟨hlp,hls⟩:=mem_erase.mp hl
  have pp:=Nat.mem_primeFactors.mp hp
  have ll:=Nat.mem_primeFactors.mp hls
  have rr:=Nat.mem_primeFactors.mp hrs
  have he:n=p^n.factorization p * (l^n.factorization l*r^n.factorization r):=by
    calc
      n = ∏ q∈s,q^n.factorization q := Nat.prod_primeFactors_pow_factorization h.ne'
      _ = p^n.factorization p * ∏ q∈u,q^n.factorization q :=
        (Finset.mul_prod_erase s (fun q=>q^n.factorization q) hp).symm
      _ = _ := by rw [←Finset.mul_prod_erase u (fun q=>q^n.factorization q) hl,hr,prod_singleton]
  exact ⟨p,l,r,n.factorization p,n.factorization l,n.factorization r,
    pp.1,ll.1,rr.1,hn.of_dvd_nat pp.2.1,hn.of_dvd_nat ll.2.1,hn.of_dvd_nat rr.2.1,
    hlp.symm,hrp.symm,hrl.symm,support_pos hp,hmin l hls,hmin' r hru,by rw [←he];exact ha⟩

theorem odd_support28 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:Odd n) (hne:1<n) :
    4≤n.primeFactors.card := by
  have hw:¬∃ j:ℕ,n=2^j:=by
    rintro ⟨j,rfl⟩
    rcases j with _|j
    · simp at hne
    · have hh:=hn.of_dvd_nat (dvd_pow_self 2 (Nat.succ_pos j).ne')
      rw [Nat.odd_iff] at hh;omega
  have hs:=three_blocks6 h hw ha
  by_contra! hx
  obtain ⟨p,l,r,i,j,k,v⟩:=sorted28 h ha hn (by omega)
  exact v.impossible

/-- No prespecified height or exponent bound in this theorem. -/
theorem conjecture_odd_three28 (n:ℕ) (h:0<n) (ho:Odd n) (hs:n.primeFactors.card≤3) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases ht:n=1
  · exact ⟨0,ht⟩
  have:=odd_support28 h ha ho (by omega)
  omega

#print axioms sorted28
#print axioms odd_support28
#print axioms conjecture_odd_three28
end OeisA245212
