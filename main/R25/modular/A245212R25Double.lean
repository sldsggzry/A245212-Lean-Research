import A245212Hybrid24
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


variable {p e:ℕ}

theorem F_double25 (hp:p.Prime) (a:ℕ) :
    F (p^(2*a+1))=(1+(p:ℤ)^(a+1))*F (p^a)+
      ((a:ℤ)+1)*(p:ℤ)^(a+1)*S (p^a) := by
  have h0:0<(p:ℤ)-1:=by have:=hp.two_le;omega
  apply mul_left_cancel₀ (sq_pos_of_pos h0).ne'
  have h1:=F_exact21 hp (2*a+1)
  rw [show 2*a+1+1=(a+1)+(a+1) by omega,pow_add (p:ℤ)] at h1
  push_cast at h1
  have h2:=congrArg (fun z:ℤ=>(1+(p:ℤ)^(a+1))*z) (F_exact21 hp a)
  have h3:=congrArg (fun z:ℤ=>((a:ℤ)+1)*(p:ℤ)^(a+1)*((p:ℤ)-1)*z) (S_geom hp a)
  linarith only [h1,h2,h3]

theorem odd_square25 {u:ℤ} (hu:Odd u) : ∃ m:ℤ,1+u^2=2*m ∧ Odd m := by
  obtain ⟨a,ha⟩:=hu
  exact ⟨2*(a^2+a)+1,by rw [ha];ring,⟨a^2+a,rfl⟩⟩

theorem odd_gain25 (hp:p.Prime) (ho:Odd p) (he:Odd e) :
    ∃ c m:ℤ, 0<c ∧ Odd m ∧ F (p^e)=c*m ∧ 2*c∣S (p^e) ∧ 2*c∣((e:ℤ)+1) := by
  have hop:Odd (p:ℤ):=by rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    obtain ⟨a,rfl⟩:=he
    rcases Nat.even_or_odd a with ha|ha
    · have hf:= (F_mod_two hp ho a).2
      have hs:= S_odd_power hp ho a
      refine ⟨1,F (p^(2*a+1)),by decide,?_,by ring,?_,?_⟩
      · rw [Int.odd_iff,Nat.even_iff] at *
        omega
      · rw [mul_one];exact even_iff_two_dvd.mp hs
      · omega
    obtain ⟨c,m,hc,hm,hf,hs,he⟩:=ih a (by omega) ha
    obtain ⟨t,ht⟩:=ha
    obtain ⟨z,hz,hzo⟩:=odd_square25 (hop.pow : Odd ((p:ℤ)^(t+1)))
    rw [←pow_mul,show (t+1)*2=a+1 by omega] at hz
    have h1:S (p^(2*a+1))=(1+(p:ℤ)^(a+1))*S (p^a):=by
      rw [show 2*a+1=a+a+1 by omega,S_block hp];ring
    obtain ⟨d,hd⟩:=hs
    obtain ⟨g,hg⟩:=he
    refine ⟨2*c,z*m+((a:ℤ)+1)*(p:ℤ)^(a+1)*d,by positivity,
      (hzo.mul hm).add_even ((show Even ((a:ℤ)+1) from ⟨(t:ℤ)+1,by omega⟩).mul_right _ |>.mul_right _),?_,?_,?_⟩
    · rw [F_double25 hp,hz,hf,hd];ring
    · exact ⟨z*d,by rw [h1,hz,hd];ring⟩
    · exact ⟨g,by push_cast;linarith only [hg]⟩

#print axioms F_double25
#print axioms odd_square25
#print axioms odd_gain25
end OeisA245212
