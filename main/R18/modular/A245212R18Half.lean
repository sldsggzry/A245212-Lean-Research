import A245212Integer17
import A245212R18Band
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

theorem Hit18.notpower {k m : ℕ} (h : Hit18 k m) : ¬∃ i : ℕ, 2^k*m=2^i := by
  rintro ⟨i,hi⟩
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h.big.ne'
  have hu : p∣2^i:=hi ▸ (hd.trans (dvd_mul_left _ _))
  have h2 : p=2:=(Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hu) |>.resolve_left hp.ne_one
  have ho:=Nat.odd_iff.mp h.odd
  subst p;omega

theorem Covered18.bound2 {k m z : ℕ} (h : Covered18 k m z) : 2*2^k<z := by
  have hv:=(solution_band6 h.toHit18.full h.toHit18.notpower h.eq).2.2.1
  rw [h.fullEq,Nat.cast_mul,←mul_assoc] at hv
  have hh:=lt_of_mul_lt_mul_right hv (Int.natCast_nonneg m)
  exact_mod_cast hh

theorem Covered18.high9 {k m z : ℕ} (h : Covered18 k m z) (hk : 9≤k) :
    2*z<5*2^k := by
  have hh:=h.toHit18.im hk
  rw [h.val,f17_pp Nat.prime_two,F_two] at hh
  have hv:= (div_lt_iff₀ (by exact_mod_cast M18.pos k : (0:ℚ)<M18 k)).mp hh
  have hs : M18 k<2*2^k:=by
    rw [M18,pow_succ]
    have : 0<2^k:=by positivity
    omega
  have hs' : (M18 k:ℚ)<2*(2:ℚ)^k:=by exact_mod_cast hs
  norm_num at hv
  have h5 : (2:ℚ)*z<5*2^k:=by linarith only [hv,hs',Nat.cast_nonneg (α:=ℚ) (M18 k)]
  exact_mod_cast h5

theorem Covered18.high4 {k m z : ℕ} (h : Covered18 k m z) (hk : 4≤k) :
    2*z<7*2^k := by
  have hh:=h.toHit18.im hk
  rw [h.val,f17_pp Nat.prime_two,F_two] at hh
  have hv:= (div_lt_iff₀ (by exact_mod_cast M18.pos k : (0:ℚ)<M18 k)).mp hh
  have hs : M18 k<2*2^k:=by
    rw [M18,pow_succ]
    have : 0<2^k:=by positivity
    omega
  have hs' : (M18 k:ℚ)<2*(2:ℚ)^k:=by exact_mod_cast hs
  norm_num at hv
  have h5 : (2:ℚ)*z<7*2^k:=by linarith only [hv,hs',Nat.cast_nonneg (α:=ℚ) (M18 k)]
  exact_mod_cast h5

theorem Covered18.eight {m : ℕ} (h : Covered18 8 m 640) : False := by
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  have h7 : 7∣m:=by omega
  obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep7
  have ha:=hx.powpos h7
  have h1 : a=1:=by
    by_contra! he
    have hz:=r17sat ep7 2 1 (show 2≤a by omega)
    have hr:=h.toHit18.ratio (by decide : 0<2) 1
    rw [hi,hx.r,f17_pp Nat.prime_two,F_two] at hr
    have hm:=mul_le_mul hz (z17_min hx.pos) (by norm_num) (r17_pos 2 1 (Nat.pow_pos ep7.pos)).le
    rw [mul_one,f17_pp ep7,ep7_2.2] at hm
    exact (hm.trans_lt hr).not_ge (by norm_num)
  subst a
  have hd : D (2^8*m)=0:=sub_eq_zero.mpr h.eq
  have hc:=(Nat.coprime_two_left.mpr h.odd).pow_left 8
  rw [D_eq h.toHit18.full,h.fullEq,F_mul hc,P_mul hc,P_pp Nat.prime_two,F_two,
    hx.f,ep7_1.2,P] at hd
  norm_num at hd
  ring_nf at hd
  have hh : 3∣m:=by omega
  have :=h.toHit18.pmin ep3 hh
  omega

theorem Covered18.seven {m : ℕ} (h : Covered18 7 m 320) : False := by
  have hv:=h.value
  norm_num [M18] at hv
  have :=h.toHit18.pmin ep3 (by omega)
  omega

theorem Covered18.half {k m z : ℕ} (h : Covered18 k m z) (hd : 2^k∣2*z) :
    (k=2 ∨ k=4 ∨ k=6) ∧ 2*z=5*2^k := by
  rcases Nat.lt_or_ge k 4 with hk|hk
  · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact (h.notfull (one_dvd _)).elim
    · exact h.one.elim
    · rw [h.two];norm_num
    · exact h.three.elim
  have hl:=h.bound2
  have hu:=h.high4 hk
  obtain ⟨a,ha⟩:=hd
  have hl' : 4<a:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    rw [←ha];omega
  have hu' : a<7:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    rw [←ha];omega
  have he : a=5:=by
    by_contra! hh
    have : a=6:=by omega
    rw [this] at ha
    exact h.notfull ⟨3,by omega⟩
  have h5 : 2*z=5*2^k:=by rw [ha,he,Nat.mul_comm]
  have hk' : k<9:=by
    by_contra! hh
    exact (h.high9 hh).ne h5
  refine ⟨?_,h5⟩
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp
  · exact h.five.elim
  · simp
  · norm_num at h5
    have : z=320:=by omega
    subst z;exact h.seven.elim
  · norm_num at h5
    have : z=640:=by omega
    subst z;exact h.eight.elim

theorem Hit18.half {k m : ℕ} (h : Hit18 k m) (hd : 2^k*m∣2*σ 1 (2^k*m)) :
    (k=2 ∨ k=4 ∨ k=6) ∧ 2*S (2^k*m)=5*(↑(2^k*m:ℕ):ℤ) := by
  have hh : m∣σ 1 (2^k*m):=(Nat.coprime_two_right.mpr h.odd).dvd_of_dvd_mul_left
    ((dvd_mul_left m (2^k)).trans hd)
  obtain ⟨z,hz⟩:=h.covered (mt h.external_iff.mp (not_not.mpr hh))
  have he : σ 1 (2^k*m)=z*m := by exact_mod_cast hz.fullEq
  rw [he,←Nat.mul_assoc,Nat.mul_dvd_mul_iff_right h.pos] at hd
  obtain ⟨hk,h5⟩:=hz.half hd
  refine ⟨hk,?_⟩
  have hx : 2*(z:ℤ)=5*(2:ℤ)^k:=by exact_mod_cast h5
  rw [hz.fullEq,Nat.cast_mul,Nat.cast_pow]
  push_cast;linarith only [congrArg (fun w:ℤ=>w*m) hx]
#print axioms Hit18.notpower
#print axioms Covered18.bound2
#print axioms Covered18.high9
#print axioms Covered18.high4
#print axioms Covered18.eight
#print axioms Covered18.seven
#print axioms Covered18.half
#print axioms Hit18.half
end OeisA245212
