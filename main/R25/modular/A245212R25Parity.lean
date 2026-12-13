import A245212Hybrid24
import A245212R25Double
import A245212R25Cost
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


variable {p H x ℓ a:ℕ}

theorem odd_binary25 (k:ℕ) : Odd (F (2^k)) := by
  rw [F_two,pow_succ]
  exact ⟨(k:ℤ)*2^k,by ring⟩

theorem Resonance23.parity25 (v:Resonance23 p H 2 x) {c m:ℤ}
    (hc:0<c) (hm:Odd m) (hf:F x=c*m) (hs:2*c∣S x) (ht:2*c∣P x) : False := by
  have hop:Odd (p:ℤ):=by
    have ho:=odds17 v.pr (by have:=v.six25;omega)
    rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  have hy:Even (b22 p):=by
    obtain ⟨u,hu⟩:=hop;exact ⟨u,by unfold b22;rw [hu];ring⟩
  obtain ⟨d,hd⟩:=hs
  obtain ⟨b,hb⟩:=ht
  have h0:=v.eq
  rw [hf,hd,hb] at h0
  norm_num at h0
  have h1:(p:ℤ)*(b22 p*H-1)*m=4*b*b22 p^2*H-p*b22 p*d:=by
    apply mul_left_cancel₀ hc.ne'
    linarith only [h0]
  have h2:Odd (b22 p*H-1):=by
    obtain ⟨u,hu⟩:=hy
    exact ⟨u*H-1,by rw [hu];ring⟩
  have h3:=Int.odd_iff.mp ((hop.mul h2).mul hm)
  rw [h1] at h3
  obtain ⟨u,hu⟩:=hy
  have h4:4*b*b22 p^2*H-p*b22 p*d=2*(2*b*b22 p^2*H-p*u*d):=by rw [hu];ring
  rw [h4] at h3
  omega

theorem Resonance23.oddExponent25 {k:ℕ}
    (v:Resonance23 p H 2 (2^k*ℓ^a)) (hl:ℓ.Prime) (ho:Odd ℓ) : Even a := by
  rcases Nat.even_or_odd a with h|h
  · exact h
  obtain ⟨c,m,hc,hm,hf,hs,ht⟩:=odd_gain25 hl ho h
  have hcp:=(Nat.coprime_two_left.mpr (ho.pow (n:=a))).pow_left k
  apply (v.parity25 hc ((odd_binary25 k).mul hm) ?_ ?_ ?_).elim
  · rw [F_mul hcp,hf];ring
  · rw [S_mul hcp];exact dvd_mul_of_dvd_right hs _
  · rw [P_mul hcp,P_pp hl];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht _) _

#print axioms odd_binary25
#print axioms Resonance23.parity25
#print axioms Resonance23.oddExponent25
end OeisA245212
