import A245212Integer17
import A245212R18Gap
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

theorem Hit18.pmin {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime) (hd : p∣m) :
    k<2*p := by
  obtain ⟨e,b,hx⟩:=split17 h.pos hp
  have hh:=h.weight
  unfold H at hh
  have hf : (k:ℤ)*F m<((k:ℤ)+1)*P m:=by linarith only [hh,s5_pos h.pos]
  have hq : (k:ℚ)*f17 m<k+1 := by
    rw [f17,←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast p5_pos h.pos)]
    exact_mod_cast hf
  have hb : 1≤f17 b:=by
    rw [f17,one_le_div (by exact_mod_cast p5_pos hx.pos)]
    exact_mod_cast P_le_F hx.pos
  have ht : f17 (p^1)≤f17 m:=by
    rw [hx.eq,f17_mul (hx.cop.pow_left _)]
    exact (f17_mono hp (hx.powpos hd)).trans
      (le_mul_of_one_le_right (f17_pos (Nat.pow_pos hp.pos)).le hb)
  have ht':= (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans_lt hq
  have hp' : (0:ℚ)<p:=by exact_mod_cast hp.pos
  rw [f17_pp hp,pponeF17 hp,←mul_div_assoc,div_lt_iff₀ (by positivity)] at ht'
  push_cast at ht'
  exact_mod_cast (by linarith only [ht'] : (k:ℚ)<2*p)

/-- The special case of the prime binomial congruence needed for the common factor. -/
theorem binomial18 {p : ℕ} (hp : p.Prime) : (p:ℤ)∣(2:ℤ)^p-2 := by
  have he:=Nat.sum_range_choose p
  rw [Finset.sum_range_succ,Nat.choose_self] at he
  have h0 : 0∈Finset.range p:=Finset.mem_range.mpr hp.pos
  have h1:=Finset.add_sum_erase (Finset.range p) (fun i=>p.choose i) h0
  rw [Nat.choose_zero_right] at h1
  have hd : p∣∑ i∈(Finset.range p).erase 0,p.choose i:=by
    apply Finset.dvd_sum;intro i hi
    obtain ⟨hne,hi⟩:=Finset.mem_erase.mp hi
    have hl:=Finset.mem_range.mp hi
    have hh : p∣p.choose i*i := by
      have ht:=Nat.add_one_mul_choose_eq (p-1) (i-1)
      rw [Nat.sub_add_cancel hp.pos,Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at ht
      rw [←ht];exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp hh).resolve_right (fun h=>hl.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h))
  have he' : (2:ℕ)^p=1+(∑ i∈(Finset.range p).erase 0,p.choose i)+1:=by omega
  have he'' : (2:ℤ)^p=1+((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ)+1:=by exact_mod_cast he'
  rw [he'',show 1+((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ)+1-2
      = ((∑ i∈(Finset.range p).erase 0,p.choose i:ℕ):ℤ) by ring]
  exact_mod_cast hd

theorem Hit18.exception {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime)
    (hd : p∣m) (hu : p∣U18 k) : k=5 ∧ p=3 := by
  have hl:=h.pmin hp hd
  rw [U18.eq] at hu
  have ht:=hu.trans (Nat.gcd_dvd_right _ _)
  have hs:=hu.trans (Nat.gcd_dvd_left _ _)
  have hs' : (p:ℤ)∣(M18 k:ℤ):=by exact_mod_cast hs
  rw [M18.raw] at hs'
  have hb:=binomial18 hp
  have he : k+1=p ∨ k+1=2*p:=by
    obtain ⟨s,hs⟩:=ht
    have ha : s≤2 := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [←hs];omega
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>omega
  rcases he with he|he
  · rw [he] at hs'
    have hh : (p:ℤ)∣1:=by simpa using dvd_sub hs' hb
    exact (hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hh))).elim
  · rw [he,Nat.mul_comm,pow_mul] at hs'
    have hh : (p:ℤ)∣3 := by
      have hi:=dvd_sub hs' (dvd_mul_of_dvd_left hb ((2:ℤ)^p+2))
      rw [show (3:ℤ)=((2:ℤ)^p)^2-1-(2^p-2)*(2^p+2) by ring];exact hi
    have hp3 : p=3:= (Nat.dvd_prime ep3).mp (by exact_mod_cast hh) |>.resolve_left hp.ne_one
    omega

theorem Hit18.exceptionOnce {m : ℕ} (h : Hit18 5 m) : ¬3^2∣m := by
  intro hd
  obtain ⟨e,b,hx⟩:=split17 h.pos ep3
  have he : 2≤e:=by
    by_contra! he
    rw [hx.eq] at hd
    have he' : 3∣b := by
      rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · norm_num at hd;omega
      · norm_num at hd;omega
    exact hx.clear he'
  have hb : 1≤f17 b:=by
    rw [f17,one_le_div (by exact_mod_cast p5_pos hx.pos)]
    exact_mod_cast P_le_F hx.pos
  have ht : f17 (3^2)≤f17 m:=by
    rw [hx.eq,f17_mul (hx.cop.pow_left _)]
    exact (f17_mono ep3 he).trans (le_mul_of_one_le_right (f17_pos (Nat.pow_pos ep3.pos)).le hb)
  have hq:=(mul_le_mul_of_nonneg_left ht (f17_pos (by norm_num : 0<2^5)).le).trans_lt h.fm
  rw [f17_pp ep3,f17_pp Nat.prime_two,ep3_2.2,F_two] at hq
  norm_num at hq
#print axioms Hit18.pmin
#print axioms binomial18
#print axioms Hit18.exception
#print axioms Hit18.exceptionOnce
end OeisA245212
