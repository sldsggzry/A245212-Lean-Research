import A245212Denominator18
import A245212R19Seven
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

theorem witness19 (G : ℕ→ℤ) (hg : G 1=1)
    (mul : ∀ {x y : ℕ}, x.Coprime y → G (x*y)=G x*G y)
    {n : ℕ} (hn : 0<n) (hh : ¬S n ≡ G n [ZMOD 3]) :
    ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 n (p^e) ∧ ¬S (p^e) ≡ G (p^e) [ZMOD 3] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hh (by simp [hg,S])).elim
  | prime_pow p e hp he => exact ⟨p,e,hp,he,Part17.refl _,hh⟩
  | coprime x y hx hy hc ix iy =>
    by_cases h : S x ≡ G x [ZMOD 3]
    · have hh' : ¬S y ≡ G y [ZMOD 3]:=by
        intro h1;apply hh;rw [S_mul hc,mul hc];exact h.mul h1
      obtain ⟨p,e,hp,he,hw,hq⟩:=iy (by omega) hh'
      exact ⟨p,e,hp,he,(show Part17 (x*y) y from ⟨_,hc.symm,Nat.mul_comm _ _⟩).trans hw,hq⟩
    · obtain ⟨p,e,hp,he,hw,hq⟩:=ix (by omega) h
      exact ⟨p,e,hp,he,(show Part17 (x*y) x from ⟨_,hc,rfl⟩).trans hw,hq⟩

theorem unit19 {p : ℕ} (h3 : ¬3∣p) : (p:ℤ) ≡ 1 [ZMOD 3] ∨ (p:ℤ) ≡ -1 [ZMOD 3] := by
  unfold Int.ModEq;omega

theorem minus19 {p e : ℕ} (hp : p.Prime) (hm : (p:ℤ) ≡ -1 [ZMOD 3])
    (hs : ¬(3:ℤ)∣S (p^e)) :
    Even e ∧ S (p^e) ≡ 1 [ZMOD 3] ∧ (p:ℤ)^e ≡ 1 [ZMOD 3] := by
  have hg:=S_geom hp e
  rw [pow_succ] at hg
  have ht:=((hm.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (S (p^e))))
  rw [hg] at ht
  have hu:=((Int.ModEq.refl (n:=3) ((p:ℤ)^e)).mul hm).sub (Int.ModEq.refl 1)
  have hf:=(hu.symm.trans ht)
  ring_nf at hf
  rcases Nat.even_or_odd e with he|he
  · have hp':=(hm.pow e).trans (show (-1:ℤ)^e ≡ 1 [ZMOD 3] by rw [he.neg_one_pow])
    refine ⟨he,?_,hp'⟩
    unfold Int.ModEq at *;omega
  · have hp':=(hm.pow e).trans (show (-1:ℤ)^e ≡ -1 [ZMOD 3] by rw [he.neg_one_pow])
    unfold Int.ModEq at *;omega

theorem faultA19 {p e : ℕ} (hp : p.Prime) (h3 : ¬3∣p)
    (hs : ¬(3:ℤ)∣S (p^e)) (hd : ¬S (p^e) ≡ ((p^e:ℕ):ℤ) [ZMOD 3]) :
    p%3=1 ∧ e%3=1 ∧ (3:ℤ)∣F (p^e) := by
  rw [Nat.cast_pow] at hd
  rcases unit19 h3 with hu|hu
  · obtain ⟨h1,h2⟩:=linear17 (d:=3) hp hu e
    have hh:=hu.pow e
    rw [one_pow] at hh
    have h0 : e%3=1:=by unfold Int.ModEq at *;omega
    have h3' : (3:ℤ)∣(e:ℤ)+2:=by omega
    have hf:=h2.dvd_iff.mpr (dvd_mul_of_dvd_right h3' _)
    exact ⟨by unfold Int.ModEq at hu;omega,h0,by omega⟩
  · obtain ⟨_,a,b⟩:=minus19 hp hu hs
    exact (hd (a.trans b.symm)).elim

theorem faultB19 {p e : ℕ} (hp : p.Prime) (h3 : ¬3∣p)
    (hs : ¬(3:ℤ)∣S (p^e)) (ht : ¬(3:ℤ)∣P (p^e))
    (hd : ¬S (p^e) ≡ P (p^e) [ZMOD 3]) :
    p%3=2 ∧ e%6=4 ∧ (3:ℤ)∣F (p^e) := by
  have hh:=H_coeff hp e
  rcases unit19 h3 with hu|hu
  · have h0:=((hu.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e))))
    rw [hh,sub_self,zero_mul] at h0
    exact (hd (by unfold Int.ModEq at *;omega)).elim
  obtain ⟨he,ha,hb⟩:=minus19 hp hu hs
  have hb':=hb.mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_mul,←P_pp hp e] at hb'
  have hu':=(hu.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e)))
  rw [hh,H] at hu'
  obtain ⟨t,ht'⟩:=he
  have h1 : (p:ℤ)%3=2:=by unfold Int.ModEq at hu;omega
  have h2 : e%3=1:=by unfold Int.ModEq at *;omega
  have h3 : e%6=4:=by omega
  norm_num at hu'
  exact ⟨by omega,h3,by unfold Int.ModEq at *;omega⟩
#print axioms witness19
#print axioms unit19
#print axioms minus19
#print axioms faultA19
#print axioms faultB19
end OeisA245212
