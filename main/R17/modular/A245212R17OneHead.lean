import A245212Round7
import A245212R17Powers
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

theorem Eq17.one_no5 {m : ℕ} (h : Eq17 1 m) : ¬Part17 m (5^1) := by
  rintro ⟨y,hc,hy⟩
  have hs:=h.sm
  have hf:=h.fm
  have ht : ¬(4:ℤ) ∣ S m := dynS17 h
  rw [hy,S_mul hc,ep5_1.1] at hs ht
  rw [hy,F_mul hc,ep5_1.2] at hf
  norm_num at hs hf ht
  have ho : Odd y:=h.odd.of_dvd_nat (by rw [hy];exact dvd_mul_left _ _)
  have hy0 : ¬(2:ℤ)∣S y := by omega
  have hd : 5∣σ 1 y := by exact_mod_cast (by omega : (5:ℤ)∣S y)
  obtain ⟨hq,hr⟩:=firstAll17 (Or.inr rfl) ho hy0 hd
  have hty : 5∣(5*y).divisors.card := by
    rw [pow_one] at hc
    rw [hc.card_divisors_mul]
    exact dvd_mul_of_dvd_right hq _
  obtain ⟨a,ha⟩:=hty
  obtain ⟨b,hb⟩:=hr
  rw [ha,hb] at hf
  push_cast at hf
  ring_nf at hf
  have he : 5 ∣ y := by omega
  rw [pow_one] at hc
  exact ep5.coprime_iff_not_dvd.mp hc he

theorem Eq17.one_avoid {m : ℕ} (h : Eq17 1 m) (h5 : ¬5∣m) : ¬5∣m.divisors.card := by
  rintro ⟨y,hy⟩
  have hf:=h.fm
  rw [hy] at hf
  norm_num at hf
  ring_nf at hf
  omega

theorem Eq17.one_min {m p : ℕ} (h : Eq17 1 m) (hp : p.Prime) (hx : Part17 m (p^1)) :
    13≤p := by
  have h2:=hp.two_le
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat (hx.pd (by decide)))
  have nh : ¬(4:ℤ)∣S (p^1) := fun h4 => dynS17 h (h4.trans hx.sd)
  rw [pponeS17 hp] at nh
  have h5 : p≠5 := by rintro rfl;exact h.one_no5 hx
  have h9 : p≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  omega

theorem Eq17.one_charge {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 5) : Charge17 4 3 (931/1000) (906/1000) t := by
  apply combine_charge17 (by norm_num) (by norm_num) ht
  intro p e hp he hh
  have hd:=hc.trans hh
  have h5:=hl p hp (hh.pd he)
  have ho:=h.odd.of_dvd_nat (hd.pd he)
  rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|h4
  · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0)
      (by simpa using loss_one13 hp (h.one_min hp hd))
  · exact charge_f17 (evenF17 hp ho 0) (loss_two5 hp h5)
  · exact (dynS17 h ((fourS17 hp ho 0).trans hd.sd)).elim
  · exact charge_zero17 (quartic17 hp (by omega) h4 (Or.inl h5))

theorem Eq17.one_gain {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 5) {i j : ℕ}
    (hs : ¬(2:ℤ)^(i+1) ∣ S t) (hf : ¬(2:ℤ)^(j+1)∣F t) :
    (931/1000)^i*(906/1000)^j ≤ d17 t :=
  budget17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hf (h.one_charge ht hc hl)

theorem Eq17.one_pure {m t : ℕ} (h : Eq17 1 m) (ht : 0<t)
    (hc : Part17 m t) (hl : Large17 t 7) (h5 : ¬5∣m) (hf : ¬(2:ℤ)∣F t) :
    85/100 ≤ g17 t := by
  have hb : Charge17 6 5 (85/100) 1 t := by
    apply combine_charge17 (by norm_num) (by norm_num) ht
    intro p e hp he hh
    have hd:=hc.trans hh
    have h7:=hl p hp (hh.pd he)
    have ho:=h.odd.of_dvd_nat (hd.pd he)
    rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ 8≤e by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h8
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0)
        (by simpa using loss_sx13 hp (h.one_min hp hd))
    · exact (hf ((evenF17 hp ho 0).trans hh.fd)).elim
    · exact (dynS17 h ((fourS17 hp ho 0).trans hd.sd)).elim
    · exact (h.one_avoid h5 (hd.td hp)).elim
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 2)
        (by simpa using sextic_five17 hp h7)
    · exact (hf ((evenF17 hp ho 1).trans hh.fd)).elim
    · exact (dynS17 h ((fourS17 hp ho 1).trans hd.sd)).elim
    · exact charge_zero17 (sextic17 hp (by omega) h8)
  have hs : ¬(4:ℤ)∣S t:=fun hh => dynS17 h (hh.trans hc.sd)
  simpa using (budget17 (r:=1) (s:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs (by simpa using hf) hb)
#print axioms Eq17.one_no5
#print axioms Eq17.one_avoid
#print axioms Eq17.one_min
#print axioms Eq17.one_charge
#print axioms Eq17.one_gain
#print axioms Eq17.one_pure
end OeisA245212
