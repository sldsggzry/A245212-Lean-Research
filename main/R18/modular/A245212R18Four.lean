import A245212Integer17
import A245212R18Pair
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

theorem fourth_local18 {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : ¬(2:ℤ)∣S (p^e)) (hf : ¬(2:ℤ)∣F (p^e)) : 4∣e := by
  obtain ⟨t,ht⟩:=oddEX17 hp ho hs
  rcases Nat.even_or_odd t with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨a,by omega⟩
  · exact (hf (by rw [show e=4*a+2 by omega];exact evenF17 hp ho a)).elim

theorem four_step18 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (4:ℤ)∣S (p^(4*t))-1 ∧ (4:ℤ)∣(p:ℤ)^(4*t)-1 := by
  have ho' : Odd (p:ℤ):=by exact_mod_cast ho
  have h0 : (2:ℤ)∣1+(p:ℤ):=even_iff_two_dvd.mp (odd_one.add_odd ho')
  have h3 : (4:ℤ)∣S (p^3):=fourS17 hp ho 0
  have h4 : (4:ℤ)∣(p:ℤ)^4-1:=by
    have h5 : (2:ℤ)∣(p:ℤ)-1:=by omega
    have ht : (2:ℤ)*2∣(1+(p:ℤ))*(p-1:ℤ):=mul_dvd_mul h0 h5
    have hh:=dvd_mul_of_dvd_left ht ((p:ℤ)^2+1)
    ring_nf at hh;exact hh
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [show 4*(t+1)=4*t+3+1 by omega,S_block hp (4*t) 3]
    constructor
    · rw [add_sub_right_comm];exact dvd_add ih.1 (dvd_mul_of_dvd_right h3 _)
    · rw [show 4*t+3+1=4*t+4 by omega,pow_add,
        show (p:ℤ)^(4*t)*p^4-1=(p:ℤ)^(4*t)*(p^4-1)+(p^(4*t)-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right h4 _) ih.2

theorem four_mul18 {a b : ℤ} (ha : 4∣a-1) (hb : 4∣b-1) : 4∣a*b-1 := by
  rw [show a*b-1=a*(b-1)+(a-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hb _) ha

theorem four_global18 {m : ℕ} (ho : Odd m)
    (hs : ¬(2:ℤ)∣S m) (hf : ¬(2:ℤ)∣F m) :
    (4:ℤ)∣S m-1 ∧ (4:ℤ)∣(m:ℤ)-1 ∧ 4∣m.divisors.card-1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp [S]
  | prime_pow p e hp he =>
    have hop:=ho.of_dvd_nat (dvd_pow_self p he.ne')
    obtain ⟨t,rfl⟩:=fourth_local18 hp hop hs hf
    have h:=four_step18 hp hop t
    rw [Nat.cast_pow,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
    exact ⟨h.1,h.2,by omega⟩
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs ⊢
    rw [F_mul hc] at hf
    obtain ⟨a,b,c⟩:=ix (ho.of_dvd_nat (dvd_mul_right _ _))
      (fun h=>hs (dvd_mul_of_dvd_left h _)) (fun h=>hf (dvd_mul_of_dvd_left h _))
    obtain ⟨d,e,f⟩:=iy (ho.of_dvd_nat (dvd_mul_left _ _))
      (fun h=>hs (dvd_mul_of_dvd_right h _)) (fun h=>hf (dvd_mul_of_dvd_right h _))
    rw [Nat.cast_mul,hc.card_divisors_mul]
    refine ⟨four_mul18 a d,four_mul18 b e,?_⟩
    have tx : 1≤x.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    have ty : 1≤y.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    have ht:=four_mul18 (a:=x.divisors.card) (b:=y.divisors.card) (by omega) (by omega)
    rw [←Nat.cast_mul] at ht
    omega

theorem Hit18.twin {k m : ℕ} (h : Hit18 k m) (hs : ¬(2:ℤ)∣S m) : ¬(2:ℤ)∣F m := by
  have hh:=(show (2:ℤ)∣2^(k+1) from dvd_pow_self _ (by omega)).trans (dyadic_obstruction k h.odd h.eq)
  intro hf;exact hs (by simpa using dvd_sub hf hh)

theorem Index18.four {k m c d j : ℕ} (v : Index18 k m c d j)
    (hs : ¬(2:ℤ)∣S m) : 4∣j := by
  obtain ⟨a,b,hτ⟩:=four_global18 v.hit.odd hs (v.hit.twin hs)
  have hτ0 : 1≤m.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.hit.pos.ne'⟩⟩
  have hh : (4:ℤ)∣OeisA245212.P m-S m:=by
    have hp:=four_mul18 (b:=m.divisors.card) b (by omega)
    unfold OeisA245212.P;omega
  rw [v.first,←Nat.cast_mul,←Nat.cast_mul] at hh
  have he : 4∣c*(B18 k*j):=by exact_mod_cast hh
  have hco:=(Nat.coprime_two_left.mpr (v.hit.odd.of_dvd_nat v.cm)).pow_left 2
  have hb : ¬2∣B18 k := fun h=>odd_coeff18 k (by exact_mod_cast h)
  have hc:=(Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left 2
  exact hc.dvd_of_dvd_mul_left (hco.dvd_of_dvd_mul_left he)
#print axioms fourth_local18
#print axioms four_step18
#print axioms four_mul18
#print axioms four_global18
#print axioms Hit18.twin
#print axioms Index18.four
end OeisA245212
