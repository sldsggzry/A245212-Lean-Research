import A245212R14All
import A245212R15Gap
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

def locks15 (s : Finset ℕ) (h : ℕ → ℕ) (B T : ℕ) :=
  s.filter (fun p => p≤B ∧ T<p^(h p))

theorem memLocks15 {s h B T p} :
    p ∈ locks15 s h B T ↔ p∈s ∧ hi15 B T p (h p) := Finset.mem_filter

theorem forceDen15 {C : W15} {s : Finset ℕ} {w : ℕ → W15} {p : ℕ}
    (hc : num15 C) (hw : ∀ i ∈ s, num15 (w i)) (hp : p∈s)
    (hnum : ∃ a b : ℕ, (w p).f*(w p).d=(p:ℚ)*a ∧ (w p).s*(w p).d=(p:ℚ)*b)
    (he : join15 C s w = 2) :
    p ∣ 2 * (C.d * dd15 s w) := by
  obtain ⟨_,u,v,hu,hv⟩:=hc
  obtain ⟨_,f,g,hf,hg⟩:=prodInt15 (s:=s.erase p) (w:=w)
    (fun i hi => hw i (Finset.mem_of_mem_erase hi))
  obtain ⟨a,b,ha,hb⟩:=hnum
  have hd : dd15 s w = (w p).d * dd15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).d) hp).symm
  have hF : ff15 s w = (w p).f * ff15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).f) hp).symm
  have hS : ss15 s w = (w p).s * ss15 (s.erase p) w :=
    (Finset.mul_prod_erase _ (fun i => (w i).s) hp).symm
  have ht : (2:ℚ)*((C.d:ℚ)*dd15 s w) = (p:ℚ)*(u*(a:ℚ)*f+v*(b:ℚ)*g) := by
    rw [← he,join15,hF,hS,hd,Nat.cast_mul]
    calc
      _ = (C.f*C.d)*((w p).f*(w p).d)*(ff15 (s.erase p) w*dd15 (s.erase p) w)+
          (C.s*C.d)*((w p).s*(w p).d)*(ss15 (s.erase p) w*dd15 (s.erase p) w) := by ring
      _ = _ := by rw [hu,ha,hf,hv,hb,hg];ring
  exact ⟨u*a*f+v*b*g,by exact_mod_cast ht⟩

/-- In any exact resonance, the largest base whose exponential
correction was removed has to occur in a denominator elsewhere. -/
theorem Cut15.force {s h B T C p} (c : Cut15 s h B T) (hc : num15 C)
    (hp : p∈locks15 s h B T) (hm : ∀ q ∈ locks15 s h B T, q≤p)
    (he : join15 C s (app15 B T h)=2) :
    p ∣ 2 ∨ p ∣ C.d ∨ ∃ q ∈ s, p ∣ h q := by
  let w:=app15 B T h
  obtain ⟨hps,hL⟩:=memLocks15.mp hp
  obtain ⟨hpr,hh⟩:=c.val _ hps
  have hnum : ∃ a b : ℕ, (w p).f*(w p).d=(p:ℚ)*a ∧ (w p).s*(w p).d=(p:ℚ)*b := by
    unfold w
    rw [c.app hL]
    exact (satNum15 hpr.two_le hh).2
  have hd := forceDen15 hc (w:=w) (fun _ hi => (c.basic hi).2.2.1) hps hnum he
  rw [hpr.dvd_mul,hpr.dvd_mul,dd15,(Nat.prime_iff.mp hpr).dvd_finsetProd_iff] at hd
  rcases hd with h2|hc'|⟨q,hq,hd⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl hc')
  refine Or.inr (Or.inr ⟨q,hq,?_⟩)
  have hqr := (c.val q hq).1
  unfold w app15 at hd
  split_ifs at hd with hfar hlo
  · exact hd
  · change p ∣ h q*(q-1)^2 at hd
    have hqle := hm q (memLocks15.mpr ⟨hq,le_of_not_gt hfar,hlo⟩)
    have hq' := hqr.two_le
    exact (hpr.dvd_mul.mp hd).resolve_right (fun hh' =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0<q-1) (by omega : q-1<p) (hpr.dvd_of_dvd_pow hh'))
  · change p ∣ h q*q^(h q-1) at hd
    refine (hpr.dvd_mul.mp hd).resolve_right (fun hh' => ?_)
    have hhq := (Nat.dvd_prime hqr).mp (hpr.dvd_of_dvd_pow hh')
    have heq := hhq.resolve_left hpr.ne_one
    subst q
    exact hlo hL.2
#print axioms memLocks15
#print axioms forceDen15
#print axioms Cut15.force
end OeisA245212
