import A245212R14All
import A245212R15Many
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

theorem Cut15.singleton_slope {s h B T p} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hl : locks15 s h B T = {p}) (he : join15 one15 s (app15 B T h)=2)
    (hh : join15 one15 s (full15 h)=2) :
    3≤p ∧ p≤h p ∧ (∀ i ∈ s.erase p, h i<p) ∧
      ff15 (s.erase p) (app15 B T h) < ((p:ℚ)-1)*ss15 (s.erase p) (app15 B T h) := by
  let w := app15 B T h
  have hpl : p∈locks15 s h B T := by simp [hl]
  obtain ⟨hp,hL⟩:=memLocks15.mp hpl
  obtain ⟨hpr,h2⟩:=c.val _ hp
  have hu := (ubounds15 hpr.two_le h2).1
  have hg := (c.gain (C:=one15) zero_le_one zero_lt_one).trans
    (c.midLe (C:=one15) zero_le_one zero_lt_one).1
  rw [he,hh,hl,Finset.sum_singleton,gain15,show one15.s=1 from rfl,one_mul] at hg
  have hs : rise15 one15 s w p ≤ ss15 s w := by
    by_contra! ht
    have hpos := mul_pos hu (sub_pos.mpr ht)
    change 2+u15 p (h p)*(rise15 one15 s w p-ss15 s w)≤2 at hg
    linarith
  have hs0 : 0<ss15 s w := ss_pos15 (fun _ hi => (c.basic hi).1)
  have hrest : ∀ i ∈ s.erase p, h i<p := by
    intro i hi
    obtain ⟨hne,his⟩:=Finset.mem_erase.mp hi
    have hlo : 5*p+1>6*h i := lt_of_not_ge (fun hle => by
      have ht : 5/4*ss15 s w≤rise15 one15 s w p := c.large_gain hr hp his hne hle
      linarith)
    have := hpr.two_le
    omega
  have hn : (s.erase p).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem hp];omega
  obtain ⟨i,hi⟩:=hn
  have hi' := hrest i hi
  have hi2 := (c.val i (Finset.mem_of_mem_erase hi)).2
  have hp3 : 3≤p := by omega
  have hp2 : ¬p ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0<2) h;omega)
  have hph : p≤h p := by
    have hmax : ∀ q ∈ locks15 s h B T, q≤p := by simp [hl]
    rcases c.force (oneAdmiss15 c.b).2.2.2.2.1 hpl hmax he with hd|hd|⟨q,hq,hd⟩
    · exact (hp2 hd).elim
    · exact (hpr.not_dvd_one hd).elim
    have := (c.val q hq).2
    have hle := Nat.le_of_dvd (by omega : 0<h q) hd
    by_cases hqp : q=p
    · rwa [hqp] at hle
    · exact (hrest q (Finset.mem_erase.mpr ⟨hqp,hq⟩)).not_ge hle |>.elim
  refine ⟨hp3,hph,hrest,?_⟩
  have hd : (0:ℚ)<p-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
  have hs' : ff15 (s.erase p) w ≤ ((p:ℚ)-1)*ss15 (s.erase p) w := by
    rw [rise15,ss_erase15 hp,show one15.f=1 from rfl,one_mul,mul_comm (w p).s] at hs
    have hh' := (div_le_iff₀ hd).mp (le_of_mul_le_mul_right hs (c.basic hp).1.2.2.1)
    rwa [mul_comm] at hh'
  apply lt_of_le_of_ne hs'
  intro heq
  change ff15 (s.erase p) w=((p:ℚ)-1)*ss15 (s.erase p) w at heq
  have hw : w p=sat15 p (h p) := c.app hL
  change join15 one15 s w=2 at he
  rw [join15,ff_erase15 hp,ss_erase15 hp,hw] at he
  simp only [one15,sat15,one_mul,A15] at he
  have hr' : X15 p * ff15 (s.erase p) w = 2 := by
    have haux : B15 p (h p)/((p:ℚ)-1)*ff15 (s.erase p) w =
       B15 p (h p)*ss15 (s.erase p) w := by rw [heq];field_simp
    linarith only [he,haux]
  rw [X15,div_mul_eq_mul_div,div_eq_iff hd.ne'] at hr'
  have hden : ¬p ∣ dd15 (s.erase p) w := by
    rw [dd15,(Nat.prime_iff.mp hpr).dvd_finsetProd_iff]
    rintro ⟨q,hq,hqd⟩
    obtain ⟨hne,hqs⟩:=Finset.mem_erase.mp hq
    obtain ⟨hqr,hq2⟩:=c.val q hqs
    have hq0 := Nat.not_dvd_of_pos_of_lt (show 0<h q by omega) (hrest q hq)
    unfold w app15 at hqd
    split_ifs at hqd with hfar hhi
    · exact hq0 hqd
    · have ht : q∈locks15 s h B T := memLocks15.mpr ⟨hqs,le_of_not_gt hfar,hhi⟩
      rw [hl,Finset.mem_singleton] at ht
      exact hne ht
    · change p ∣ h q*q^(h q-1) at hqd
      have hdiv := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hqd).resolve_left hq0)
      exact hne ((Nat.dvd_prime hqr).mp hdiv |>.resolve_left hpr.ne_one).symm
  obtain ⟨_,a,_,ha,_⟩:=prodInt15 (s:=s.erase p) (w:=w)
    (fun i hi => (c.basic (Finset.mem_of_mem_erase hi)).2.2.1)
  have hdiv : p ∣ 2*(p-1)*dd15 (s.erase p) w := by
    refine ⟨a,?_⟩
    apply (Nat.cast_injective (R:=ℚ))
    push_cast [Nat.cast_sub hpr.one_lt.le]
    rw [←ha,←mul_assoc,hr']
  rw [hpr.dvd_mul,hpr.dvd_mul] at hdiv
  exact (hdiv.resolve_right hden).elim hp2
    (Nat.not_dvd_of_pos_of_lt (show 0<p-1 by omega) (by omega))

def core15 (p H t : ℕ) : W15 := ⟨A15 p H,B15 p H/t,H*(p-1)^2*t⟩

structure Core15 (s : Finset ℕ) (h : ℕ → ℕ) (p H t : ℕ) : Prop where
  val : Valid15 s h
  prime : p.Prime
  base : 3≤p
  large : p≤H
  tpos : 0<t
  tsmall : t<p
  small : ∀ i ∈ s, h i<p
  resonance : join15 (core15 p H t) s (full15 h)=2
  slope : (t:ℚ)*ff15 s (full15 h) < ((p:ℚ)-1)*ss15 s (full15 h)
#print axioms Cut15.singleton_slope
end OeisA245212
