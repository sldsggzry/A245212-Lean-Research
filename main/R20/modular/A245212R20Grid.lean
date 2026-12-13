import A245212Supply19
import A245212R20Permutation
import A245212R20Extract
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


structure Grid20 (p q x:ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  pos : 0<x
  pq : p.Coprime q
  px : p.Coprime x
  qx : q.Coprime x
  pu : ¬(p:ℤ)∣(q:ℤ)-1
  qu : ¬(q:ℤ)∣(p:ℤ)-1
  pf : ¬(p:ℤ)∣F x
  qf : ¬(q:ℤ)∣F x

theorem Grid20.flip {p q x:ℕ} (v:Grid20 p q x) : Grid20 q p x:=
  ⟨v.hq,v.hp,v.pos,v.pq.symm,v.qx,v.px,v.qu,v.pu,v.qf,v.pf⟩

theorem Grid20.cop {p q x:ℕ} (v:Grid20 p q x) (b:ℕ) : p.Coprime (q^b*x) :=
  (v.pq.pow_right b).mul_right v.px

theorem Grid20.tail {p q x:ℕ} (v:Grid20 p q x) (b:ℕ) : 0<q^b*x :=
  Nat.mul_pos (Nat.pow_pos v.hq.pos) v.pos

structure Hit20 (p q x e b:ℕ) : Prop where
  he : 0<e
  hb : 0<b
  eq : a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)

theorem Hit20.flip {p q x e b:ℕ} (h:Hit20 p q x e b) : Hit20 q p x b e :=
  ⟨h.hb,h.he,by rw [Nat.mul_left_comm];exact h.eq⟩

theorem Grid20.weight {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b) :
    (p:ℤ)^e∣W20 (F x) (-((p:ℤ)-1)*S x) q b := by
  have hv:Split17 (p^e*(q^b*x)) p e (q^b*x):=⟨v.hp,v.tail _,v.cop _,rfl⟩
  have hu:=obstruction20 hv h.he h.eq
  rw [F_mul (v.qx.pow_left _),S_mul (v.qx.pow_left _)] at hu
  rw [W20,show F x*F (q^b)+(-((p:ℤ)-1)*S x)*S (q^b)
    =F (q^b)*F x-((p:ℤ)-1)*(S (q^b)*S x) by ring]
  exact hu

theorem Grid20.lock {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hq:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) : b ≡ c [MOD p^min e f] := by
  have hb:=(pow_dvd_pow (p:ℤ) (min_le_left e f)).trans (v.weight h)
  have hc:=(pow_dvd_pow (p:ℤ) (min_le_right e f)).trans (v.weight h')
  exact weight_down20 v.hp v.hq v.pq v.pf v.pu hq (Int.modEq_iff_dvd.mpr (dvd_sub hc hb))

theorem Grid20.index {p q x e f b c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (h0:e%(q-1)=f%(q-1)) : e ≡ f [MOD q^min b c] := by
  apply v.flip.lock h.flip h'.flip
  have ha (u:ℕ) : (p:ℤ)^u ≡ (p:ℤ)^(u%(q-1)) [ZMOD (q:ℤ)]:=by
    have hs:=section20 v.hq v.pq.symm (u%(q-1)) (u/(q-1)) 0
    rw [Nat.mod_add_div,Nat.mul_zero,Nat.add_zero] at hs;exact hs
  exact (ha e).trans (by rw [h0];exact (ha f).symm)

#print axioms Grid20.flip
#print axioms Grid20.cop
#print axioms Grid20.tail
#print axioms Hit20.flip
#print axioms Grid20.weight
#print axioms Grid20.lock
#print axioms Grid20.index
end OeisA245212
