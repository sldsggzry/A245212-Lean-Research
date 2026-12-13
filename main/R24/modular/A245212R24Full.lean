import A245212Cascade23
import A245212R24Phase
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Resonance23.all_small24 (v:Resonance23 p H t n) {q:ℕ} (hq:q.Prime)
    (hd:q∣2*coefC24 p H t*n.divisors.card) : q≤H := by
  have ht:=v.tp
  have hh:=v.large24
  have h2:=v.pr.two_le
  have hc:n.divisors.card≤p-2:=by
    have h1:=Nat.mul_le_mul_right n.divisors.card v.far
    exact Nat.le_of_mul_le_mul_left (h1.trans v.small) (by decide:0<2)
  have hn:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  unfold coefC24 at hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · rcases hq.dvd_mul.mp hd with hd|hd
    · have:=Nat.le_of_dvd (by decide:0<2) hd;omega
    rcases hq.dvd_mul.mp hd with hd|hd
    · rcases hq.dvd_mul.mp hd with hd|hd
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.pr.one_lt) (hq.dvd_of_dvd_pow hd);omega
      · exact Nat.le_of_dvd v.hpos hd
    · have:=Nat.le_of_dvd (by have:=v.far;omega:0<t) hd;omega
  · have:=Nat.le_of_dvd hn hd;omega

theorem Resonance23.higher24 (v:Resonance23 p H t n) :
    coefB24 p*(H-1)<coefA24 p H t := by
  have h0:=v.large24
  have h1:=v.tp
  have h2:=v.far
  have h4:2≤p-1:=by omega
  have h5:1<(p-1)*H:=(show 1<p-1 by omega).trans_le (Nat.le_mul_of_pos_right _ v.hpos)
  have h7:(p-1)*(H-1)<(p-1)*H-1:=by rw [Nat.mul_sub,Nat.mul_one];omega
  have h8:=Nat.le_mul_of_pos_left ((p-1)*H-1) (by omega:0<t)
  unfold coefB24 coefA24
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (h7.trans_le h8) v.pr.pos

theorem Resonance23.final24 (v:Resonance23 p H t n) :
    Fit24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t) ∧
    Strict24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t) := by
  refine ⟨⟨lt_of_le_of_lt (Nat.zero_le _) v.higher24,v.scale24,v.cpos24,v.noLoss24.ge⟩,?_⟩
  intro q hq hd
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (v.all_small24 hq hd) 1)).trans_lt v.higher24

#print axioms Resonance23.all_small24
#print axioms Resonance23.higher24
#print axioms Resonance23.final24
end OeisA245212
