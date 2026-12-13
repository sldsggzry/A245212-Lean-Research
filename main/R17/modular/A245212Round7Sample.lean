import A245212Round7

namespace OeisA245212
open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-! ## A concrete unbounded family removed by two endpoint quotients.

For these fixed h,x,y and the 2112 order, the penultimate variable
runs through a closed interval of length 100,000,000. No search or
cap is imposed on the final prime r.
-/

def sampleU7 : ℕ := 36*89^2*349801
def sampleV7 : ℕ := rf 2 89*rf 1 349801
def sampleW7 : ℕ := rs 2 89*rs 1 349801
def sampleI7 : ℕ := 36000000001
def sampleJ7 : ℕ := 36100000001
def sampleT7 (x : ℕ) : ℕ := tailChoice7 130 1 1 sampleU7 sampleV7 sampleW7 x

theorem sample_quotients7 :
    0<tailGap7 130 1 1 sampleU7 sampleV7 sampleW7 sampleI7 ∧
    sampleT7 sampleI7=56192017604 ∧ sampleT7 sampleJ7=56010365050 ∧
    (boxValue7 1 1 sampleV7 sampleW7 sampleI7 (sampleT7 sampleJ7)-1)/period7 130=62 ∧
    boxValue7 1 1 sampleV7 sampleW7 sampleJ7 (sampleT7 sampleI7)/period7 130=62 := by
  decide +kernel

theorem sample_prefix_primes7 : Nat.Prime 89 ∧ Nat.Prime 349801 := by
  rw [Nat.prime_def_minFac,Nat.prime_def_minFac]
  decide +kernel

theorem sample_exclusion7 {z r : ℕ} (hz : z.Prime) (hr : r.Prime)
    (hlo : 36000000001≤z) (hhi : z≤36100000001) (hzr : z<r) :
    a (2^129*(89^2*349801*z*r^2)) ≠ (σ 1 (2^129*(89^2*349801*z*r^2)) : ℤ) := by
  intro ha
  obtain ⟨hx,hy⟩ := sample_prefix_primes7
  have ho : signatureOK 3 [(89,1),(349801,0),(z,0),(r,1)] :=
    ⟨by decide,hx,by decide,by decide,hy,by decide,by omega,hz,
      hz.odd_of_ne_two (by omega),hzr,hr,hr.odd_of_ne_two (by omega),True.intro⟩
  obtain ⟨hm,hf⟩ := sig_fp ho
  have hm' : Odd (89^2*349801*z*r^2) := by
    simpa only [sigM,Nat.reduceAdd,mul_one,pow_one,mul_assoc] using hm
  have hf' : Fingerprint (89^2*349801*z*r^2)
      (↑(sampleU7*z^1*r^(1+1))) (↑(sampleV7*rf 1 z*rf (1+1) r))
      (↑(sampleW7*rs 1 z*rs (1+1) r)) := by
    simpa only [sigT,sigM,sigF,sigS,Nat.reduceAdd,Nat.reduceMul,sampleU7,sampleV7,sampleW7,mul_one,pow_one,
      mul_assoc,show (1+2)*((0+2)*((0+2)*(1+2)))=36 by rfl] using hf
  have hm1 : 1<89^2*349801*z*r^2 := by
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (by decide) hz.one_lt.le)
      (Nat.one_le_pow _ _ hr.pos)
  obtain ⟨hg,_,_,hl,hu⟩ := sample_quotients7
  have h := rectangle_test7 (i:=sampleI7) (j:=sampleJ7) (e:=1) (d:=1)
    (u:=sampleU7) (v:=sampleV7) (w:=sampleW7) (x:=z) (y:=r)
    hm' hm1 ha hf' (by decide) (by decide) (by decide) hlo hhi hr.pos hg
  change (boxValue7 1 1 sampleV7 sampleW7 sampleI7 (sampleT7 sampleJ7)-1)/period7 130 <
    boxValue7 1 1 sampleV7 sampleW7 sampleJ7 (sampleT7 sampleI7)/period7 130 at h
  rw [hl,hu] at h
  exact (lt_irrefl _ h)

#print axioms sample_quotients7
#print axioms sample_prefix_primes7
#print axioms sample_exclusion7

end OeisA245212
