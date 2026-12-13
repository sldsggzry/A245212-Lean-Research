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

theorem Split17.ilow {n p e b : ℕ} (h : Split17 n p e b) {j : ℕ} (hl : j≤e) :
    i17 (p^j)≤ i17 n := by
  rw [h.i]
  exact (i17_mono h.pr hl).trans (le_mul_of_one_le_right
    (i17_pos (Nat.pow_pos h.pr.pos)).le (i17_one h.pos))

theorem pmin17 {p n : ℕ} (hn : 0<n) (hp : p.Prime) (hd : p∣n) : i17 (p^1)≤ i17 n := by
  obtain ⟨e,b,h⟩:=split17 hn hp
  exact h.ilow (h.powpos hd)

theorem twomin17 {n p q a b e d r : ℕ} (hx : Split17 n p e a) (hy : Split17 a q d b)
    {s : ℕ} (hr : r≤e) (hs : s≤d) : i17 (p^r)*i17 (q^s)≤ i17 n := by
  rw [hx.i]
  exact mul_le_mul (i17_mono hx.pr hr) (hy.ilow hs)
    (i17_pos (Nat.pow_pos hy.pr.pos)).le (i17_pos (Nat.pow_pos hx.pr.pos)).le

theorem cube_no17 {m : ℕ} (h : Eq17 3 m) : False := by
  have hm:=h.sm
  norm_num at hm
  have hi:=h.im
  norm_num at hi
  have hs : ¬(16:ℤ)∣S m:=dynS17 h
  have hp5 : 5∣m := by omega
  obtain ⟨b,x,h5⟩:=split17 h.pos ep5
  have hb:=h5.powpos hp5
  have he : Even b := by
    rcases Nat.even_or_odd b with he|he
    · exact he
    have hd := (oddplus17 ep5 b he).trans h5.left.sd
    have hp3 : 3∣m := by omega
    obtain ⟨a,y,h3⟩:=split17 h5.pos ep3
    have ha:=h3.powpos (h5.from_prime ep3 (by decide) hp3)
    have he1 : b=1 := by
      by_contra! hn
      have hi' := (twomin17 h5 h3 (show 2≤b by omega) ha).trans_eq hi
      rw [i17_pp,i17_pp,ep5_2.1,ep3_1.1] at hi'
      norm_num at hi'
    have he2 : a=1 := by
      by_contra! hn
      have hi' := (twomin17 h5 h3 hb (show 2≤a by omega)).trans_eq hi
      rw [i17_pp,i17_pp,ep5_1.1,ep3_2.1] at hi'
      norm_num at hi'
    subst b;subst a
    have hy : y=1 := by
      by_contra! hn
      have hy0:=h3.pos
      have ht:=strict_i17 (show 1<y by omega)
      rw [h5.i,h3.i,i17_pp,i17_pp,ep5_1.1,ep3_1.1] at hi
      norm_num at hi;linarith
    exfalso
    have h8 : (8:ℤ)∣F m := by
      have ht:=h.fm
      norm_num at ht
      have hh : (8:ℤ)∣49*F m := by rw [ht];ring_nf;omega
      omega
    rw [h5.f,h3.f,hy,ep5_1.2,ep3_1.2,show F 1=1 by norm_num [F,P]] at h8
    norm_num at h8
  have hc:=h.z3
  rw [z17,h5.r 2 1] at hc
  by_cases ht : 4≤b
  · have hh:=mul_le_mul (gain2_5_4 ht) (z17_min h5.pos) (by norm_num)
      (r17_pos 2 1 (Nat.pow_pos ep5.pos (n:=b))).le
    exact (hh.trans_lt hc).not_ge (by norm_num)
  have hb2 : b=2 := by obtain ⟨d,hd⟩:=he;omega
  subst b
  have h31 : 31∣m := by rw [h5.s,ep5_2.1] at hm;omega
  obtain ⟨c,y,h31s⟩:=split17 h5.pos ep31
  have hcp:=h31s.powpos (h5.from_prime ep31 (by decide) h31)
  have hc2 : 2≤c := by
    by_contra! hn
    have hh:=h31s.left.sd.trans h5.right.sd
    rw [show c=1 by omega,ep31_1.1] at hh
    omega
  rw [h31s.r 2 1] at hc
  have hi' := mul_le_mul (gain2_31_2 hc2) (z17_min h31s.pos) (by norm_num)
    (r17_pos 2 1 (Nat.pow_pos ep31.pos (n:=c))).le
  have hj := mul_le_mul rate2_5_2 hi' (by norm_num) (r17_pos 2 1 (Nat.pow_pos ep5.pos)).le
  exact (hj.trans_lt hc).not_ge (by norm_num)

theorem regular_one17 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0<e)
    (hs : ¬(2:ℤ)∣S (p^e)) (hf : ¬(2:ℤ)∣F (p^e)) : 4≤e := by
  have ht:=oddEX17 hp ho hs
  obtain ⟨t,ht⟩:=ht
  by_contra! hn
  exact hf (by rw [show e=2 by omega];exact evenF17 hp ho 0)

theorem gain3_low17 {a : ℕ} (ha : a=0 ∨ 4≤a) : 998/1000 ≤ d17 (3^a) := by
  rcases ha with rfl|h
  · rw [pow_zero,d17,r17_one];norm_num
  rcases eq_or_lt_of_le h with he|he
  · rw [←he];exact rate4_3_4
  exact (by norm_num : (998:ℚ)/1000 ≤ 1).trans (quartic17 ep3 le_rfl h (Or.inr he))

theorem zero_no17 {m : ℕ} (h : Eq17 0 m) : False := by
  have hs : ¬(2:ℤ)∣S m:=by simpa using dynS17 h
  have hf : ¬(2:ℤ)∣F m:=by simpa using dynF17 h
  obtain ⟨a,t,ht⟩:=split17 h.pos ep3
  have he : a=0 ∨ 4≤a:=by
    rcases Nat.eq_zero_or_pos a with h0|ha
    · exact Or.inl h0
    exact Or.inr (regular_one17 ep3 (by decide) ha
      (fun h1 => hs (h1.trans ht.left.sd)) (fun h1 => hf (h1.trans ht.left.fd)))
  have hR : Charge17 4 3 1 1 t := by
    apply combine_charge17 (by norm_num) (by norm_num) ht.pos
    intro p e hp hx hh
    have hd := (ht.right.trans hh)
    have ho := h.odd.of_dvd_nat (hd.pd hx)
    have h4 := regular_one17 hp ho hx (fun h1 => hs (h1.trans hd.sd)) (fun h1 => hf (h1.trans hd.fd))
    have h3 : p≠3 := by
      intro he
      exact ht.clear (he ▸ hh.pd hx)
    have hp2:=hp.two_le
    rw [Nat.odd_iff] at ho
    exact charge_zero17 (quartic17 hp (by omega) h4 (Or.inl (by omega)))
  obtain ⟨i,j,_,_,hl⟩:=hR
  simp only [one_pow,one_mul] at hl
  have hr:=h.r0
  rw [ht.d] at hr
  have hx:=mul_le_mul (gain3_low17 he) hl (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
  exact (hx.trans_lt hr).not_ge (by norm_num)
#print axioms Split17.ilow
#print axioms pmin17
#print axioms twomin17
#print axioms cube_no17
#print axioms regular_one17
#print axioms gain3_low17
#print axioms zero_no17
end OeisA245212
