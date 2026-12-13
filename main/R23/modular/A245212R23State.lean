import A245212Radical22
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


def num23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := (size22 s e*x)*size22 u e
structure State23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  near:Block22 s e x
  far:Block22 u e x
  dis:Disjoint s u

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem Block22.primes (v:Block22 s e x) : (size22 s e).primeFactors=s := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    by_contra h
    have hc:p.Coprime (size22 s e):=by
      apply Nat.Coprime.prod_right;intro q hq
      exact ((Nat.coprime_primes hp (v.hp q hq)).mpr
        (by intro he;subst q;exact h hq)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hc hd
  · intro hp
    exact ⟨v.hp p hp,(dvd_pow_self _ (v.he p hp).ne').trans
      (dvd_prod_of_mem (fun i=>i^e i) hp),v.pn.ne'⟩

theorem Block22.unit (v:Block22 s e x) : Block22 s e 1 :=
  ⟨v.hp,v.he,by decide,fun _ _=>Nat.coprime_one_right _⟩

theorem Block22.copx (v:Block22 s e x) : (size22 s e).Coprime x :=
  Nat.Coprime.prod_left fun i hi=>(v.cop i hi).pow_left _

theorem Block22.tc (v:Block22 s e x) : (size22 s e).divisors.card=tau22 s e := by
  simpa using v.unit.tau

theorem Block22.tau_pos (_v:Block22 s e x) : 0<tau22 s e :=
  prod_pos fun _ _=>Nat.succ_pos _

theorem Block22.tau_two (v:Block22 s e x) (hs:s.Nonempty) : 2≤tau22 s e := by
  rw [←v.tc]
  have hb:=tau_floor6 v.pn
  rw [v.primes] at hb
  exact (show 2^1≤2^s.card from Nat.pow_le_pow_right (by decide) (card_pos.mpr hs)).trans hb

theorem State23.cop (v:State23 s u e x) : (size22 s e*x).Coprime (size22 u e) := by
  refine Nat.Coprime.mul_left ?_ v.far.copx.symm
  apply Nat.Coprime.prod_left
  intro i hi
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro j hj
  exact ((Nat.coprime_primes (v.near.hp i hi) (v.far.hp j hj)).mpr
    (by intro he;subst j;exact Finset.disjoint_left.mp v.dis hi hj)).pow_right _

theorem State23.pos (v:State23 s u e x) : 0<num23 s u e x :=
  Nat.mul_pos (Nat.mul_pos v.near.pn v.near.hx) v.far.pn

theorem State23.tau (v:State23 s u e x) :
    (num23 s u e x).divisors.card=(size22 s e*x).divisors.card*tau22 u e := by
  rw [num23,v.cop.card_divisors_mul,v.far.tc]

theorem State23.absorb (v:State23 s u e x) (hp:p∈s) :
    State23 (s.erase p) u e (p^e p*x) := by
  refine ⟨v.near.split hp,⟨v.far.hp,v.far.he,(v.near.split hp).hx,?_⟩,
    Disjoint.mono_left (erase_subset _ _) v.dis⟩
  intro i hi
  exact (((Nat.coprime_primes (v.far.hp i hi) (v.near.hp p hp)).mpr
    (by intro hh;subst i;exact Finset.disjoint_left.mp v.dis hp hi)).pow_right _).mul_right
      (v.far.cop i hi)

theorem State23.n_absorb (_v:State23 s u e x) (hp:p∈s) :
    num23 (s.erase p) u e (p^e p*x)=num23 s u e x := by
  rw [num23,num23,cut22 hp]

theorem State23.fresh (v:State23 s u e x) (hp:p∈u) : p∉s:=
  fun h=>Finset.disjoint_left.mp v.dis h hp

theorem State23.notice (v:State23 s u e x) (hp:p∈u) :
    State23 (insert p s) (u.erase p) e x := by
  have aux:∀ {f:ℕ→Prop}, f p→(∀ i∈s,f i)→∀ i∈insert p s,f i:=by
    intro f h1 h2 i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact h1
    · exact h2 i hh
  refine ⟨⟨aux (v.far.hp p hp) v.near.hp,aux (v.far.he p hp) v.near.he,
    v.near.hx,aux (v.far.cop p hp) v.near.cop⟩,v.far.rest hp,?_⟩
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (mem_insert.mp hi).elim (mem_erase.mp hj).1
    (fun h=>Finset.disjoint_left.mp v.dis h (mem_of_mem_erase hj))

theorem State23.n_notice (v:State23 s u e x) (hp:p∈u) :
    num23 (insert p s) (u.erase p) e x=num23 s u e x := by
  rw [num23,num23,size22,prod_insert (v.fresh hp)]
  have h:size22 u e=p^e p*size22 (u.erase p) e:=(mul_prod_erase _ (fun i=>i^e i) hp).symm
  rw [h];unfold size22;ring

#print axioms Block22.primes
#print axioms Block22.unit
#print axioms Block22.copx
#print axioms Block22.tc
#print axioms Block22.tau_pos
#print axioms Block22.tau_two
#print axioms State23.cop
#print axioms State23.pos
#print axioms State23.tau
#print axioms State23.absorb
#print axioms State23.n_absorb
#print axioms State23.fresh
#print axioms State23.notice
#print axioms State23.n_notice
end OeisA245212
