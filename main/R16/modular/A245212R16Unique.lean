import A245212Support15
import A245212R16Weight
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

def Hit16 (n : ℕ) := 0<n ∧ a n=(σ 1 n : ℤ)

theorem coordinate_strict16 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p<q)
    {e : ℕ} (he : 0<e) :
    (p:ℤ)^e*F (q^e)<(q:ℤ)^e*F (p^e) ∧ (p:ℤ)^e*S (q^e)<(q:ℤ)^e*S (p^e) := by
  have aux (k : ℕ) :
      (p:ℤ)^k*F (q^k) ≤ (q:ℤ)^k*F (p^k) ∧ (p:ℤ)^k*S (q^k)≤(q:ℤ)^k*S (p^k) →
      (p:ℤ)^(k+1)*F (q^(k+1))<(q:ℤ)^(k+1)*F (p^(k+1)) ∧
      (p:ℤ)^(k+1)*S (q^(k+1))<(q:ℤ)^(k+1)*S (p^(k+1)) := by
    rintro ⟨hf,hs⟩
    have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
    have hqp : (p:ℤ)<q := by exact_mod_cast h
    have hq0 : (0:ℤ)<q := by linarith
    have hf0 := mul_pos (pow_pos hq0 k) (f5_pos (Nat.pow_pos hp.pos (n:=k)))
    have hs0 := mul_pos (pow_pos hq0 k) (s5_pos (Nat.pow_pos hp.pos (n:=k)))
    have h1 := (mul_le_mul_of_nonneg_left hf hp0.le).trans_lt (mul_lt_mul_of_pos_right hqp hf0)
    have h2 := (mul_le_mul_of_nonneg_left hs hp0.le).trans_lt (mul_lt_mul_of_pos_right hqp hs0)
    rw [F_step hq,F_step hp,S_step hq,S_step hp,P_pp hq,P_pp hp,pow_succ (p:ℤ),pow_succ (q:ℤ)]
    constructor <;> linarith only [h1,h2]
  induction e with
  | zero => omega
  | succ k ih =>
    apply aux
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp
    · exact ⟨(ih hk).1.le,(ih hk).2.le⟩

theorem remove16 {b p e : ℕ} (hb : 0<b) (hp : p.Prime) (hc : p.Coprime b)
    (ha : Hit16 (p^e*b)) :
    F (p^e)*F b + S (p^e)*S b = (p:ℤ)^e*(2*((e:ℤ)+1)*P b) := by
  have he : D (p^e*b)=0 := sub_eq_zero.mpr ha.2
  rw [D_eq (Nat.mul_pos (Nat.pow_pos hp.pos) hb),P_mul (hc.pow_left _),P_pp hp,
    F_mul (hc.pow_left _),S_mul (hc.pow_left _)] at he
  linarith only [he]

theorem no_pair16 {b p q e : ℕ} (hb : 0<b) (hp : p.Prime) (hq : q.Prime) (h : p<q)
    (hc : p.Coprime b) (hd : q.Coprime b) (he : 0<e)
    (ha : Hit16 (p^e*b)) (ha' : Hit16 (q^e*b)) : False := by
  obtain ⟨hf,hs⟩:=coordinate_strict16 hp hq h he
  have hh := add_lt_add (mul_lt_mul_of_pos_right hf (f5_pos hb)) (mul_lt_mul_of_pos_right hs (s5_pos hb))
  rw [mul_assoc,mul_assoc ((p:ℤ)^e) (S (q^e)),mul_assoc ((q:ℤ)^e) (F (p^e)),
    mul_assoc ((q:ℤ)^e) (S (p^e)),←mul_add,←mul_add,remove16 hb hp hc ha,remove16 hb hq hd ha'] at hh
  linarith only [hh]

/-- For a fixed cofactor and exponent the entire prime base is
uniquely determined. No upper bound on either prime is required. -/
theorem base_unique16 {b p q e : ℕ} (hb : 0<b) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime b) (hd : q.Coprime b) (he : 0<e)
    (ha : Hit16 (p^e*b)) (ha' : Hit16 (q^e*b)) : p=q := by
  apply le_antisymm
  · exact le_of_not_gt (fun h => no_pair16 hb hq hp h hd hc he ha' ha)
  · exact le_of_not_gt (fun h => no_pair16 hb hp hq h hc hd he ha ha')
#print axioms coordinate_strict16
#print axioms remove16
#print axioms no_pair16
#print axioms base_unique16
end OeisA245212
