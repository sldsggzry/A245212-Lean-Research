import A245212R13All
import A245212R14Basis

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Full local factorization in the existing exact-support notation. -/
theorem blocks14 {n : ℕ} (hn : 0<n) :
    F n=SupportProd (fun q e => F (q^e)) n ∧ S n=SupportProd (fun q e => S (q^e)) n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [SupportProd,F,P,S]
  | prime_pow p e hp he =>
    rw [SupportProd.pp _ hp he,SupportProd.pp _ hp he]
    exact ⟨rfl,rfl⟩
  | coprime x y hx hy hxy ix iy =>
    have hx' : 0<x := by omega
    have hy' : 0<y := by omega
    rw [F_mul hxy,S_mul hxy,SupportProd.mul _ hx' hy' hxy,SupportProd.mul _ hx' hy' hxy,
      (ix hx').1,(ix hx').2,(iy hy').1,(iy hy').2]
    exact ⟨rfl,rfl⟩

theorem anyProd14 {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℤ) :
    (p:ℤ) ∣ ∏ q ∈ s, f q ↔ ∃ q ∈ s, (p:ℤ) ∣ f q := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Int.natCast_dvd,Int.natAbs_one,
      Finset.notMem_empty,false_and,exists_false,iff_false] using hp.not_dvd_one
  | @insert a s ha ih =>
    have h (x y : ℤ) : (p:ℤ) ∣ x*y ↔ (p:ℤ)∣x ∨ (p:ℤ)∣y := by
      simp only [Int.natCast_dvd,Int.natAbs_mul,hp.dvd_mul]
    rw [Finset.prod_insert ha,h,ih,Finset.exists_mem_insert]

/-- Neither local factor supplies its own base. -/
theorem no_self14 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (¬(p:ℤ) ∣ F (p^e)) ∧ (¬(p:ℤ) ∣ S (p^e)) := by
  induction e with
  | zero => norm_num [F,P,S,Int.natCast_dvd,hp.not_dvd_one]
  | succ e ih =>
    have hd : (p:ℤ) ∣ (p:ℤ)^(e+1) := by rw [pow_succ];exact dvd_mul_left _ _
    rw [F_step hp,P_pp hp,S_step hp,Int.dvd_add_left (dvd_mul_of_dvd_left hd _),
      Int.dvd_add_left hd]
    exact ih

def donates14 (f : ℕ → ℤ) (p n q : ℕ) :=
  q ∈ n.primeFactors ∧ (p:ℤ) ∣ f (q^(n.factorization q))

/-- Each F source must be distinct from each sigma source, and
neither can be the receiving prime. -/
theorem separate14 {n p q r : ℕ} (hn : 0<n) (hp : p.Prime)
    (hpt : ¬p ∣ n.divisors.card) (hf : donates14 F p n q) (hs : donates14 S p n r) :
    q≠p ∧ r≠p ∧ q≠r := by
  refine ⟨fun h => by subst q; exact (no_self14 hp _).1 hf.2,
    fun h => by subst r; exact (no_self14 hp _).2 hs.2,?_⟩
  intro h
  subst r
  have hh : p ∣ n.factorization q+1 := by
    exact_mod_cast local_common14 (Nat.mem_primeFactors.mp hf.1).1 _ hf.2 hs.2
  apply hpt
  rw [Nat.card_divisors hn.ne']
  exact hh.trans (Finset.dvd_prod_of_mem (fun i => n.factorization i+1) hf.1)

/-- For every p dividing n but not tau(n), either all local factors
are units modulo p, or the two nonempty source sets are disjoint. -/
theorem paired14 {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hd : p ∣ n)
    (hpt : ¬p ∣ n.divisors.card) (ha : a n = (σ 1 n : ℤ)) :
    ((∀ q, ¬donates14 F p n q) ∧ (∀ q, ¬donates14 S p n q)) ∨
    ((∃ q, donates14 F p n q) ∧ (∃ r, donates14 S p n r) ∧
      ∀ q r, donates14 F p n q → donates14 S p n r → q≠p ∧ r≠p ∧ q≠r) := by
  have he : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at he
  have ht : (p:ℤ) ∣ F n + S n := by
    rw [show F n + S n = 2*P n by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _) _
  have hh : (p:ℤ) ∣ F n ↔ (p:ℤ) ∣ S n :=
    ⟨fun h => (Int.dvd_add_right h).mp ht,fun h => (Int.dvd_add_left h).mp ht⟩
  rw [(blocks14 hn).1,(blocks14 hn).2,SupportProd,SupportProd,anyProd14 hp,anyProd14 hp] at hh
  change (∃ q, donates14 F p n q) ↔ (∃ q, donates14 S p n q) at hh
  by_cases h : ∃ q, donates14 F p n q
  · exact Or.inr ⟨h,hh.mp h,fun _ _ => separate14 hn hp hpt⟩
  · exact Or.inl ⟨fun _ hf => h ⟨_,hf⟩,fun _ hs => h (hh.mpr ⟨_,hs⟩)⟩
#print axioms blocks14
#print axioms anyProd14
#print axioms no_self14
#print axioms separate14
#print axioms paired14
end OeisA245212
