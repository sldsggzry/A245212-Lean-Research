import A245212Integer17
import A245212R18Content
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

/-- An odd block missing on the full integer. The tests agree at every lower level. -/
def External18 (k m : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0<e ∧ Part17 m (p^e) ∧
    ¬(p:ℤ)^e∣S (2^k*m) ∧ ¬(p:ℤ)^e∣F (2^k*m) ∧
    ∀ i : ℕ, i≤e → ((p:ℤ)^i∣S (2^k*m) ↔ (p:ℤ)^i∣F (2^k*m))

theorem Hit18.external {k m : ℕ} (h : Hit18 k m) (hs : ¬m∣σ 1 (2^k*m)) :
    External18 k m := by
  obtain ⟨p,e,hp,he,hx,hh⟩:=missed_block17 h.pos hs
  have hall (i : ℕ) (hi : i≤e) : ((p:ℤ)^i∣S (2^k*m) ↔ (p:ℤ)^i∣F (2^k*m)) := by
    have ht:=paired_divisors17 h.full h.eq
      ((Nat.pow_dvd_pow p hi).trans (hx.dvd.trans (dvd_mul_left _ _)))
    rw [Nat.cast_pow] at ht
    exact ht
  have hss : ¬(p:ℤ)^e∣S (2^k*m) := fun ht => hh (by exact_mod_cast ht)
  exact ⟨p,e,hp,h.odd.of_dvd_nat (hx.pd he),he,hx,hss,mt (hall e le_rfl).mpr hss,hall⟩

theorem Hit18.external_iff {k m : ℕ} (h : Hit18 k m) :
    External18 k m ↔ ¬m∣σ 1 (2^k*m) := by
  refine ⟨?_,h.external⟩
  rintro ⟨p,e,_,_,_,hx,hy,_⟩ hs
  exact hy (by exact_mod_cast hx.dvd.trans hs)

theorem move_power18 {p e a b c : ℕ} (hp : p.Prime)
    (hd : p^e∣c*(a*b)) (hu : ¬p^e∣c*b) (hc : a.Coprime b) :
    p∣a ∧ p^e∣c*a := by
  have ha : p∣a:=by
    by_contra! h
    rw [Nat.mul_left_comm] at hd
    exact hu (((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_left hd)
  have hb:=hc.of_dvd_left ha
  rw [←Nat.mul_assoc] at hd
  exact ⟨ha,(hb.pow_left _).dvd_of_dvd_mul_right hd⟩

/-- When the full dyadic factor has filled all odd gaps, two directed gaps
on m can be filled only by different primes in the two coprime factors. -/
def FirstGap18 (k m p : ℕ) : Prop :=
  p.Prime ∧ p∣A18 k ∧ ∃ e : ℕ, 0<e ∧ Part17 m (p^e) ∧
    ¬(p:ℤ)^e∣S m ∧ (p:ℤ)^e∣F m

def SecondGap18 (k m q : ℕ) : Prop :=
  q.Prime ∧ q∣B18 k ∧ ∃ f : ℕ, 0<f ∧ Part17 m (q^f) ∧
    ¬(q:ℤ)^f∣F m ∧ (q:ℤ)^f∣S m

theorem Index18.firstGap {k m c d j : ℕ} (v : Index18 k m c d j) (hs : m∣σ 1 (2^k*m)) :
    ∃ p, FirstGap18 k m p := by
  obtain ⟨p,e,hp,he,hx,hq⟩:=missed_block17 v.hit.pos v.hit.missS
  have hd := (v.fullS hx.dvd).mp (by exact_mod_cast hx.dvd.trans hs)
  have hu : ¬(↑(p^e:ℕ):ℤ)∣S m:=fun h=>hq (by exact_mod_cast h)
  obtain ⟨ha,hb⟩:=move_power18 hp hd (mt (v.mS hx.dvd).mpr hu) (A18.cop _)
  exact ⟨p,hp,ha,e,he,hx,by rw [←Nat.cast_pow];exact hu,
    by rw [←Nat.cast_pow];exact (v.mF hx.dvd).mpr hb⟩

theorem Index18.secondGap {k m c d j : ℕ} (v : Index18 k m c d j) (hs : m∣σ 1 (2^k*m))
    (hf : ¬(m:ℤ)∣F m) : ∃ q, SecondGap18 k m q := by
  have h0 : ((F m).toNat:ℤ)=F m:=Int.toNat_of_nonneg (f5_pos v.hit.pos).le
  have ht : ¬m∣(F m).toNat := by
    intro h;apply hf;rw [←h0];exact_mod_cast h
  obtain ⟨p,e,hp,he,hx,hq⟩:=missed_block17 v.hit.pos ht
  have hd := (v.fullS hx.dvd).mp (by exact_mod_cast hx.dvd.trans hs)
  rw [Nat.mul_comm (A18 k)] at hd
  have hu : ¬(↑(p^e:ℕ):ℤ)∣F m:=by
    intro h;rw [←h0] at h;exact hq (by exact_mod_cast h)
  obtain ⟨ha,hb⟩:=move_power18 hp hd (mt (v.mF hx.dvd).mpr hu) (A18.cop _).symm
  exact ⟨p,hp,ha,e,he,hx,by rw [←Nat.cast_pow];exact hu,
    by rw [←Nat.cast_pow];exact (v.mS hx.dvd).mpr hb⟩

theorem Hit18.dichotomy {k m : ℕ} (h : Hit18 k m) :
    External18 k m ∨
    (∃ p, FirstGap18 k m p ∧ ((∃ q, p≠q ∧ SecondGap18 k m q) ∨
      ((m:ℤ)∣F m ∧ ((k:ℤ)^2-2*k-1)*M18 k < (k:ℤ)*(k+1)*((m.divisors.card:ℤ)-2)))) := by
  by_cases hs : m∣σ 1 (2^k*m)
  · obtain ⟨c,d,j,v⟩:=h.index
    obtain ⟨p,hp⟩:=v.firstGap hs
    refine Or.inr ⟨p,hp,?_⟩
    by_cases hf : (m:ℤ)∣F m
    · exact Or.inr ⟨hf,h.mass hf⟩
    obtain ⟨q,hq⟩:=v.secondGap hs hf
    have hn : p≠q:=by
      intro h';subst q
      exact hp.1.coprime_iff_not_dvd.mp ((A18.cop _).of_dvd_left hp.2.1) hq.2.1
    exact Or.inl ⟨q,hn,hq⟩
  exact Or.inl (h.external hs)

theorem Hit18.paired {k m : ℕ} (h : Hit18 k m) (hk : 6≤k)
    (hc : m.divisors.card ≤ 2^k+1) :
    External18 k m ∨ (∃ p q, p≠q ∧ FirstGap18 k m p ∧ SecondGap18 k m q) := by
  rcases h.dichotomy with he | ⟨p,hp,⟨q,hne,hq⟩ | ⟨hf,_⟩⟩
  · exact Or.inl he
  · exact Or.inr ⟨p,q,hne,hp,hq⟩
  · have := h.heavy hk hf;omega
#print axioms Hit18.external
#print axioms Hit18.external_iff
#print axioms move_power18
#print axioms Index18.firstGap
#print axioms Index18.secondGap
#print axioms Hit18.dichotomy
#print axioms Hit18.paired
end OeisA245212
