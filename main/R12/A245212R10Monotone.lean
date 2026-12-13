import A245212R9All
import A245212R10Verify
import A245212R10Split
import A245212R10Dual

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


theorem prefix_growth10 {l u : ℕ} (h : l≤u) (D E : ℕ) :
    (D*u+E)*l^2 ≤ (D*l+E)*u^2 := by
  linarith only [Nat.mul_le_mul_left (D*l*u) h, Nat.mul_le_mul_left E (Nat.pow_le_pow_left h 2)]

theorem bot_scale10 {l u : ℕ} (h : l≤u) (A D E : ℕ) :
    bot10 A D E l * u^2 ≤ bot10 A D E u * l^2 := by
  unfold bot10
  rw [Nat.sub_mul,Nat.sub_mul,mul_right_comm A]
  exact Nat.sub_le_sub_left (prefix_growth10 h D E) _

theorem bot_pos10 {l u A D E : ℕ} (h : l≤u) (hl : 0<l) (ha : 0<bot10 A D E l) :
    0<bot10 A D E u := by
  have h1 := lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos (hl.trans_le h) (n:=2)))
    (bot_scale10 h A D E)
  exact Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul] at h1;omega)

theorem last_antitone10 {l u A D E : ℕ} (h : l≤u) (hl : 0<l)
    (ha : 0<bot10 A D E l) (B F : ℕ) :
    last10 A B D E F u ≤ last10 A B D E F l := by
  have hn : top10 B E F u*l^2 ≤ top10 B E F l*u^2 := by
    unfold top10
    linarith only [prefix_growth10 h E F]
  let v:=last10 A B D E F u
  apply (Nat.le_div_iff_mul_le ha).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hl.trans_le h) (n:=2))
  calc
    v*bot10 A D E l*u^2 ≤ v*bot10 A D E u*l^2 := by
      rw [mul_assoc,mul_assoc]
      exact Nat.mul_le_mul_left _ (bot_scale10 h A D E)
    _ ≤ top10 B E F u*l^2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := hn

theorem bot_start10 {A D E y t : ℕ} (ha : 0<A) (he : E≤D) (hy : y<t) (ht : Odd t)
    (hp : 0<bot10 A D E t) :
    firstT10 y A D E ≤ t/2 ∧ 0<bot10 A D E (2*firstT10 y A D E+1) := by
  have hdt : D<A*t := by
    by_contra! hl
    have hh := Nat.mul_le_mul_right t hl
    unfold bot10 at hp
    have hi : A*t^2≤D*t := by rw [sq,←mul_assoc];exact hh
    omega
  let z:=max (y+1) (D/A+1)
  let j:=z/2
  have hzt : z≤t := max_le hy ((Nat.div_lt_iff_lt_mul ha).mpr (by rwa [mul_comm]))
  have hd : D<A*(2*j+1) := by
    rw [mul_comm]
    apply (Nat.div_lt_iff_lt_mul ha).mp
    have hh : D/A+1≤z := le_max_right _ _
    unfold j
    omega
  rw [Nat.odd_iff] at ht
  change (if bot10 A D E (2*j+1)==0 then j+1 else j)≤t/2 ∧
    0<bot10 A D E (2*(if bot10 A D E (2*j+1)==0 then j+1 else j)+1)
  have hj : j≤t/2 := by unfold j;omega
  split
  · rename_i hb
    have hb' : bot10 A D E (2*j+1)=0 := beq_iff_eq.mp hb
    constructor
    · by_contra! hu
      have hh : 2*j+1=t := by omega
      rw [hh] at hb'
      omega
    · let l:=2*(j+1)+1
      have h1 : A+D≤A*l := by unfold l;linarith only [hd,Nat.zero_le A]
      have h2 : E<A*l := by unfold l;linarith only [hd,he,Nat.zero_le A]
      change 0<bot10 A D E l
      unfold bot10
      apply Nat.sub_pos_of_lt
      linarith only [Nat.mul_le_mul_right l h1,h2]
  · rename_i hb
    exact ⟨hj,Nat.pos_of_ne_zero (fun hu => hb (beq_iff_eq.mpr hu))⟩

structure Pair10 (A B D E F t r : ℕ) : Prop where
  ha : 0<A
  ht : t.Prime
  hr : r.Prime
  ot : Odd t
  tr : t<r
  hp : 0<bot10 A D E t
  eq : top10 B E F t = bot10 A D E t*r
  symm : A*t^2*r=B*pos10 t r+D*mix10 t r

theorem last_eq10 {A B D E F t r : ℕ} (p : Pair10 A B D E F t r) :
    last10 A B D E F t = r := by
  rw [last10,p.eq,Nat.mul_div_cancel_left _ p.hp]

theorem odd_index10 {t : ℕ} (h : Odd t) : 2*(t/2)+1=t := by
  rw [Nat.odd_iff] at h;omega

theorem direct_fails10 {A B D E F t r : ℕ} (p : Pair10 A B D E F t r) :
    direct10 A B D E F (t/2)=false := by
  unfold direct10
  simp only [odd_index10 p.ot,p.eq,Nat.mul_div_cancel_left _ p.hp,
    Nat.mul_mod_right,candidate9_prime p.ht,candidate9_prime p.hr,p.tr.not_ge]
  rfl

theorem panel_fails10 {A B D E F t r i n : ℕ} (p : Pair10 A B D E F t r)
    (hl : i≤t/2) (hu : t/2 < i+n)
    (hg : 0<bot10 A D E (2*i+1)) (m : ℕ) :
    panel10 A B D E F (m*B%A) (m*D%A) i n=false := by
  let l:=2*i+1
  let u:=2*(i+n)+1
  let R:=last10 A B D E F l
  let r0:=max l (last10 A B D E F u)
  have ho:=odd_index10 p.ot
  have hl0 : 0<l:=Nat.succ_pos _
  have hlt : l≤t:=by unfold l;omega
  have htu : t≤u:=by unfold u;omega
  have hlr := hlt.trans_lt p.tr
  have hR : r≤R := by rw [←last_eq10 p]; exact last_antitone10 hlt hl0 hg B F
  have hr : r0≤r := max_le hlr.le (by
    rw [←last_eq10 p];exact last_antitone10 htu p.ht.pos p.hp B F)
  have hh := mix10_mono hl0 (le_trans hl0 (le_max_left _ _)) hlt hr
  have hh' := mix10_mono p.ht.pos p.hr.pos htu hR
  have hid := dual10_fails (Nat.mod_lt (m*B) p.ha) (Nat.mod_lt (m*D) p.ha)
    hh.1 hh'.1 hh.2 hh'.2 (duo_multiple10 m p.symm)
  change (R≤l || dual10 A (m*B%A) (m*D%A) (pos10 l r0) (mix10 l r0)
    (pos10 u R) (mix10 u R)) = false
  rw [hid,Bool.or_false,decide_eq_false_iff_not]
  exact (hlr.trans_le hR).not_ge

theorem walk_fails10 {A B D E F t r i n : ℕ} (p : Pair10 A B D E F t r)
    (hl : i≤t/2) (hu : t/2 < i+n)
    (hg : 0<bot10 A D E (2*i+1)) (m k : ℕ) :
    walk10 A B D E F (m*B%A) (m*D%A) k i n=false := by
  induction k generalizing i n with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := span_checked9 (direct10 A B D E F) i n h _ hl hu
    rw [direct_fails10 p] at hh
    contradiction
  | succ k ih =>
    rw [walk10]
    split
    · apply Bool.eq_false_iff.mpr
      intro h
      have hh := span_checked9 (direct10 A B D E F) i n h _ hl hu
      rw [direct_fails10 p] at hh
      contradiction
    rw [panel_fails10 p hl hu hg m,Bool.false_or]
    by_cases ht : t/2 < i+n/2
    · rw [ih hl ht hg,Bool.false_and]
    · have hg' : 0<bot10 A D E (2*(i+n/2)+1) := bot_pos10 (by omega) (Nat.succ_pos _) hg
      rw [ih (i:=i+n/2) (n:=n-n/2) (by omega) (by omega) hg',Bool.and_false]
#print axioms prefix_growth10
#print axioms bot_scale10
#print axioms bot_pos10
#print axioms last_antitone10
#print axioms bot_start10
#print axioms last_eq10
#print axioms odd_index10
#print axioms direct_fails10
#print axioms panel_fails10
#print axioms walk_fails10
end OeisA245212
