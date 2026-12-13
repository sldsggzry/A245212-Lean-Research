import A245212Supply19
import A245212R20Digit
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


theorem local_clocks20 {p x d:ℕ} (hp:p.Prime) (ho:Odd p) (hx:0<x) (hc:p.Coprime x)
    (hd:0<d)
    (h:∀ q b:ℕ, q.Prime → 0<b → Part17 x (q^b) → p^d∣b ∧ (q:ℤ)^b ≡ 1 [ZMOD (p:ℤ)]) :
    Quiet20 (p^d) x := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => constructor <;>simp [P,S,F]
  | prime_pow q b hq hb =>
    have hq':=hc.of_dvd_right (dvd_pow_self q hb.ne')
    exact (period20 hp ho hq hq' hd).mpr (h q b hq hb (Part17.refl _))
  | coprime x y hx hy hxy ix iy =>
    have ha:Part17 (x*y) x:=⟨_,hxy,rfl⟩
    have hb:Part17 (x*y) y:=⟨_,hxy.symm,Nat.mul_comm _ _⟩
    exact (ix (by omega) (hc.of_dvd_right ha.dvd) (fun q b hq hpos hv=>h q b hq hpos (ha.trans hv))).mul
      (iy (by omega) (hc.of_dvd_right hb.dvd) (fun q b hq hpos hv=>h q b hq hpos (hb.trans hv))) hxy

theorem odd_four20 {x:ℕ} (ho:Odd x)
    (h:∀ q b:ℕ, q.Prime → 0<b → Part17 x (q^b) → b%4≠2 ∧ b%4≠3) : Odd (F x) := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp [F,P]
  | prime_pow q b hq hb =>
    have h4:=h q b hq hb (Part17.refl _)
    have hq':=ho.of_dvd_nat (dvd_pow_self q hb.ne')
    rw [Int.odd_iff]
    rcases Nat.even_or_odd b with ⟨u,hu⟩|⟨u,hu⟩
    · rw [show b=2*u by omega,(F_mod_two hq hq' _).1];omega
    · rw [hu,(F_mod_two hq hq' _).2];omega
  | coprime x y hx hy hxy ix iy =>
    have ha:Part17 (x*y) x:=⟨_,hxy,rfl⟩
    have hb:Part17 (x*y) y:=⟨_,hxy.symm,Nat.mul_comm _ _⟩
    rw [F_mul hxy]
    exact (ix (ho.of_dvd_nat ha.dvd) (fun q b hq hpos hv=>h q b hq hpos (ha.trans hv))).mul
      (iy (ho.of_dvd_nat hb.dvd) (fun q b hq hpos hv=>h q b hq hpos (hb.trans hv)))

theorem no_quiet20 {k m p e x:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (w:Quiet20 (p^2) x) :
    p=5 ∧ k=9 ∧ e=1 ∧ ∃ q b:ℕ, q.Prime ∧ 0<b ∧ Part17 x (q^b) ∧ (b%4=2 ∨ b%4=3) := by
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 v.pr (v.left.pd he) (w.obstruction h v he (by decide))
  obtain ⟨he,hf⟩:=h.fiveNine20 v he
  refine ⟨rfl,rfl,he,?_⟩
  by_contra! hh
  have hu:=Int.odd_iff.mp (odd_four20 (h.odd.of_dvd_nat v.right.dvd) hh)
  omega

theorem Hit18.cross20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    ∃ q b:ℕ, q.Prime ∧ q≠p ∧ 0<b ∧ Part17 m (q^b) ∧ ¬p^2*(p-1)∣b := by
  obtain ⟨e,x,v⟩:=split17 h.pos hp
  have he:=v.powpos hd
  by_contra! hb
  have hh (q b:ℕ) (hq:q.Prime) (hb':0<b) (hv:Part17 x (q^b)) : p^2*(p-1)∣b:=by
    have hne : q≠p:=by intro h';subst q;exact v.clear (hv.pd hb')
    exact hb q b hq hne hb' (v.right.trans hv)
  have hw : Quiet20 (p^2) x:=by
    apply local_clocks20 hp (h.odd.of_dvd_nat hd) v.pos v.cop (by decide)
    intro q b hq hb' hv
    have h0:=hh q b hq hb' hv
    refine ⟨(dvd_mul_right _ _).trans h0,?_⟩
    obtain ⟨a,ha⟩:=(dvd_mul_left (p-1) (p^2)).trans h0
    rw [ha,pow_mul]
    simpa using (fermat20 hp (v.cop.of_dvd_right (hv.pd hb'))).pow a
  obtain ⟨rfl,_,_,q,b,hq,hb',hv,hr⟩:=no_quiet20 h v he hw
  have : 4∣b:=(show 4∣5^2*(5-1) by decide).trans (hh q b hq hb' hv)
  omega

#print axioms local_clocks20
#print axioms odd_four20
#print axioms no_quiet20
#print axioms Hit18.cross20
end OeisA245212
