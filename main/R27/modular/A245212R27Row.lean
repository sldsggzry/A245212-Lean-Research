import A245212Quartet26
import A245212R27Probe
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


theorem stride27 {y G t:ℕ} (hy:0<y) (ht:0<t) (hd:y∣t*G) :
    ∃ a:ℕ, t=(y/Nat.gcd y G)*(a+1) := by
  obtain ⟨x,hx⟩:=hd
  have he:(y:ℤ)*x=(G:ℤ)*t:=by rw [←Nat.cast_mul,←hx,mul_comm,Nat.cast_mul]
  obtain ⟨j,hj,_,h0⟩:=primitive18 hy (Int.natCast_pos.mpr ht) he
  obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [ha] at h0
  exact ⟨a,by exact_mod_cast h0⟩

theorem test27_sound {G C U y t:ℕ} (hr:test27 G C U y=true) (hy:0<y)
    (ht:2≤t) (h4:y∣t*G) (h5:t*y*(y*U-G)∣y*C-t*G)
    (h6:t*(G+y*(y*U-G))≤y*C) (hg:0<G) : False := by
  let g:=y/Nat.gcd y G
  have hgp:0<g:=Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hy)
  obtain ⟨a,ha⟩:=stride27 hy (by omega:0<t) h4
  have hb:t≤y*C/(G+y*(y*U-G)):=(Nat.le_div_iff_mul_le (by omega)).mpr h6
  have hc:a+1≤y*C/(G+y*(y*U-G))/g:=by
    apply (Nat.le_div_iff_mul_le hgp).mpr
    rw [mul_comm,←ha];exact hb
  unfold test27 at hr
  dsimp only at hr
  have hw:=band26_sound hr (show a<y*C/(G+y*(y*U-G))/g from hc)
  rw [←ha,pass27,show Nat.ble t 1=false by
    cases hu:Nat.ble t 1 with
    | false => rfl
    | true => have:=Nat.le_of_ble_eq_true hu;omega,
    show Nat.beq (Nat.mod (y*C-t*G) (t*y*(y*U-G))) 0=true from
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h5)] at hw
  contradiction
theorem row27_sound {G C T U y t:ℕ} (hr:row27 G C T=true)
    (hU:U=T-G) (h0:0<U) (h1:2*U<C) (h2:G<y*U) (h3:2*(y*U-G)<C)
    (ht:2≤t) (h4:y∣t*G) (h5:t*y*(y*U-G)∣y*C-t*G)
    (h6:t*(G+y*(y*U-G))≤y*C) (hg:0<G) : False := by
  have hlo:G/U<y:=(Nat.div_lt_iff_lt_mul h0).mpr h2
  have hhi:y≤(2*G+C)/(2*U):=(Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_left_comm];omega)
  have hb:Nat.ble C (2*U)=false:=by
    cases hbc:Nat.ble C (2*U) with
    | false => rfl
    | true => exact (h1.not_ge (Nat.le_of_ble_eq_true hbc)).elim
  unfold row27 at hr
  dsimp only at hr
  rw [←hU,hb,show Nat.beq U 0=false by
    cases he:Nat.beq U 0 with
    | false => rfl
    | true => exact (h0.ne' (Nat.beq_eq.mp he)).elim] at hr
  change band26 (fun a=>test27 G C U (G/U+1+a)) ((2*G+C)/(2*U)-G/U)=true at hr
  have ht':=band26_sound hr (show y-(G/U+1)<(2*G+C)/(2*U)-G/U by omega)
  rw [Nat.add_sub_of_le (by omega:G/U+1≤y)] at ht'
  exact test27_sound ht' ((Nat.zero_le _).trans_lt hlo) ht h4 h5 h6 hg

#print axioms stride27
#print axioms test27_sound
#print axioms row27_sound
end OeisA245212
