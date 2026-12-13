import A245212Integer17
import A245212R18Small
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

theorem low_one18 {p : ℕ} (hp : p.Prime) (hl : 5≤p) :
    84/100 ≤ r17 4 3 (p^1) := by
  have h : (5:ℚ)≤p := by exact_mod_cast hl
  obtain ⟨t,ht,ht'⟩:=exists_nonneg_add_of_le h
  rw [parone17 hp,←ht']
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem Hit18.budget {k m : ℕ} (h : Hit18 k m)
    (hk : 1≤k) (h3 : ¬3∣m) (hs : ¬(4:ℤ)∣S m) :
    84/100*(906/1000)≤d17 m := by
  have ht : (4:ℤ)∣F m-S m:=
    (show (2:ℤ)^2∣2^(k+1) from pow_dvd_pow _ (by omega)).trans (dyadic_obstruction k h.odd h.eq)
  have hf : ¬(4:ℤ)∣F m:=by omega
  have hu : Charge17 4 3 (84/100) (906/1000) m:=by
    apply combine_charge17 (by norm_num) (by norm_num) h.pos
    intro p e hp he hx
    have hd:=hx.pd he
    have ho:=h.odd.of_dvd_nat hd
    have hl : 5≤p:=by
      have hp3 : p≠3:=by intro he;exact h3 (he ▸ hd)
      have h2:=hp.two_le
      have hpo:=Nat.odd_iff.mp ho;omega
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|hh
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using low_one18 hp hl)
    · exact charge_f17 (evenF17 hp ho 0) (loss_two5 hp hl)
    · exact (hs ((fourS17 hp ho 0).trans hx.sd)).elim
    · exact charge_zero17 (quartic17 hp (by omega) hh (Or.inl hl))
  simpa using budget17 (r:=1) (s:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hf hu

theorem Covered18.five {m z : ℕ} (h : Covered18 5 m z) : False := by
  have hl:=h.low
  have hh:=h.high
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num [M18] at hh hl
  have hi : (z:ℚ)<91:=by linarith only [hh]
  have hi' : z<91:=by exact_mod_cast hi
  have hv:=h.value
  have hi:=h.val
  norm_num [M18] at hv hi
  have h3 : ¬3∣m:=by
    intro h3
    have h7 : ¬7∣m:=by
      intro h7
      obtain ⟨a,t,hx⟩:=split17 h.toHit18.pos ep3
      obtain ⟨b,u,hy⟩:=split17 hx.pos ep7
      have hx' := (twomin17 hx hy (hx.powpos h3) (hy.powpos (hx.from_prime ep7 (by decide) h7))).trans_eq hi
      rw [i17_pp,i17_pp,ep3_1.1,ep7_1.1] at hx'
      norm_num at hx'
      linarith only [hx',show (z:ℚ)<91 by exact_mod_cast hi']
    have h7z : 7∣z:=by
      have hd : (7:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
      exact (ep7.dvd_mul.mp (by exact_mod_cast hd : 7∣z*m)).resolve_right h7
    have h3z : 3∣z:=by
      have hd : (9:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
      have hh : 9∣z*m:=by exact_mod_cast hd
      obtain ⟨t,he⟩:=h3
      rw [he,mul_left_comm] at hh
      have hk : 3∣z*t:=(Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp hh
      exact (ep3.dvd_mul.mp hk).resolve_right (fun ht=>h.toHit18.exceptionOnce
        (by rw [he,pow_two];exact Nat.mul_dvd_mul_left _ ht))
    have hx:=(h.toHit18.strict ep3 h3).trans_eq hi
    rw [i17_pp,ep3_1.1] at hx
    norm_num at hx
    have hb : (84:ℚ)<z:=by linarith only [hx]
    have hb' : 84<z:=by exact_mod_cast hb
    omega
  have hd : (9:ℤ)∣(z:ℤ)*m:=by rw [←hv];omega
  have h9 : 9∣z:=((ep3.coprime_iff_not_dvd.mpr h3).pow_left 2).dvd_of_dvd_mul_right
    (by exact_mod_cast hd : 9∣z*m)
  rcases (show z=72 ∨ z=81 ∨ z=90 by omega) with rfl|rfl|rfl
  · norm_num at hv hi
    have hx:=(h.toHit18.strict ep7 (by omega)).trans_eq hi
    rw [i17_pp,ep7_1.1] at hx;norm_num at hx
  · have hh:=h.oddmod (by decide)
    norm_num [M18] at hh
  · norm_num at hv hi
    have ho:=Nat.odd_iff.mp h.odd
    have hb:=h.toHit18.budget (by decide) h3 (by omega)
    have hg:=h.toHit18.ratio (by decide : 0<4) 3
    rw [hi,f17_pp Nat.prime_two,F_two] at hg
    exact (hb.trans_lt hg).not_ge (by norm_num)

theorem Hit18.firstOdd {k m : ℕ} (h : Hit18 k m) (hk : k=0 ∨ k=1 ∨ k=3 ∨ k=5) :
    External18 k m := by
  by_contra he
  obtain ⟨z,hz⟩:=h.covered he
  rcases hk with rfl|rfl|rfl|rfl
  · exact hz.notfull (one_dvd _)
  · exact hz.one
  · exact hz.three
  · exact hz.five
#print axioms low_one18
#print axioms Hit18.budget
#print axioms Covered18.five
#print axioms Hit18.firstOdd
end OeisA245212
