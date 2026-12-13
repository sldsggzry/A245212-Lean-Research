import A245212Support15
import A245212R16Unique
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

def Ray16 (L b n : ℕ) : Prop :=
  ∃ e : ℕ, 0<e ∧ ∃ p : ℕ, p.Prime ∧ 6*L+1<p ∧ p.Coprime b ∧ n=p^e*b

theorem geo16 {E : Finset ℕ} (hp : ∀ e∈E, 0<e) {Z : ℚ} (hz : 0<Z) :
    (∑ e∈E, (1/(Z+1))^e) ≤ 1/Z := by
  let z:=1/(Z+1)
  have hz0 : 0<z := by unfold z;positivity
  have hz1 : z<1 := by unfold z;rw [div_lt_iff₀ (by positivity)];linarith
  let m:=E.sup id + 1
  have hs : E⊆(Finset.range m).erase 0 :=
    fun i hi => Finset.mem_erase.mpr ⟨(hp i hi).ne',
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => z^e) hs
    (fun i _ _ => (pow_pos hz0 i).le)).trans
  have h0 : 0∈Finset.range m := Finset.mem_range.mpr (Nat.succ_pos _)
  have hh := geom_sum_mul z m
  rw [←Finset.add_sum_erase _ (fun i => z^i) h0,pow_zero] at hh
  apply (le_div_iff₀ hz).mpr
  have hx : z*(Z+1)=1 := div_mul_cancel₀ _ (by positivity : Z+1≠0)
  have hm:=congrArg (fun v:ℚ => v*(Z+1)) hh
  have hb:=congrArg (fun v:ℚ => v*(1+∑ i∈(Finset.range m).erase 0,z^i)) hx
  nlinarith only [hm,hb,mul_nonneg (pow_pos hz0 m).le (by linarith : 0≤Z+1)]

theorem ray_mass16 {A : Finset ℕ} {L b : ℕ} (hL : 0<L) (hb : 0<b)
    (hA : ∀ n∈A, Hit16 n) (h : ∀ n∈A, Ray16 L b n) :
    (∑ n∈A,W16 n)≤(1/(3*L:ℚ))*W16 b := by
  let e (n : ℕ) := if hn : n∈A then Classical.choose (h n hn) else 1
  have hs (n) (hn : n∈A) :
      0<e n ∧ ∃ p : ℕ, p.Prime ∧ 6*L+1<p ∧ p.Coprime b ∧ n=p^(e n)*b := by
    rw [show e n=Classical.choose (h n hn) by unfold e; rw [dif_pos hn]]
    exact Classical.choose_spec (h n hn)
  have hinj : Set.InjOn e (A : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨he',p,hp,_,hc,hpn⟩:=hs n hn
    obtain ⟨_,q,hq,_,hd,hqm⟩:=hs m hm
    rw [←he] at hqm
    have h1 : Hit16 (p^(e n)*b) := hpn ▸ hA n hn
    have h2 : Hit16 (q^(e n)*b) := hqm ▸ hA m hm
    have hpq := base_unique16 hb hp hq hc hd he' h1 h2
    exact hpn.trans (by rw [hpq,hqm.symm])
  let z:=1/(3*(L:ℚ)+1)
  have ht : 0<(3*L:ℚ) := by positivity
  have hz (i) (hi : i∈A.image e) : 0 < i := by
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hi
    exact (hs n hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (geo16 hz ht) (W16_pos hb).le)
  rw [Finset.sum_image hinj,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨_,p,hp,hl,_,he⟩:=hs n hn
  have hpp : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hp' : (6:ℚ)*L+2≤p := by exact_mod_cast hl
  have hl' : atom16 p≤z := by
    rw [atom16,if_neg (by omega : p≠2)]
    unfold z
    rw [div_le_div_iff₀ hpp (by positivity)]
    linarith
  have h0 : 0≤atom16 p := by rw [atom16,if_neg (by omega : p≠2)];positivity
  have hm := (W16_pp hp hb (e n)).trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0 hl' _) (W16_pos hb).le)
  rwa [←he] at hm
#print axioms geo16
#print axioms ray_mass16
end OeisA245212
