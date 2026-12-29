import Conjectures.Goldbach.LocalLegendreSeparatedTrace
import Conjectures.Goldbach.LocalLegendreFactorCensus

/-! Exact summation of the centered trace across consecutive square intervals.
The finite density bound preserves the loss from the rows below the threshold. -/
noncomputable section
open Finset Real Classical
namespace LocalLegendre.BlockTrace
open IntervalSieve RotatedFactors TwoHoles

def rowPrimes (n : ℕ) := ((interval (n^2) (2*n)).filter Nat.Prime).card

def deficit (n Q : ℕ) (z D : ℝ) : ℤ :=
  let T := separatedValues (n^2) (2*n) z Q D
  36*(T.card:ℤ)-∑m∈T,(signal m+2)^2

theorem deficit_eq {n Q : ℕ} {z D : ℝ} (hn : 1≤n) (hz : 3<z) (cut : z≤(n:ℝ)^2+1) :
    deficit n Q z D=36*(rowPrimes n:ℤ) := by
  let T := separatedValues (n^2) (2*n) z Q D
  have main := signed_trace_count (h:=2*n) (Q:=Q) (D:=D) (Nat.one_le_pow _ _ hn) hz (by exact_mod_cast cut)
  change 36*(rowPrimes n:ℤ)=32*(T.card:ℤ)-4*(∑m∈T,signal m)-(∑m∈T,(signal m)^2) at main
  change 36*(T.card:ℤ)-(∑m∈T,(signal m+2)^2)=36*(rowPrimes n:ℤ)
  have shift (s : ℤ) : (s+2)^2=s^2+4*s+4 := by ring
  simp_rw [shift,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  linarith only [main]

private theorem row_count (n : ℕ) : rowPrimes n=((n+1)^2).primeCounting-(n^2).primeCounting := by
  have same : (interval (n^2) (2*n)).filter Nat.Prime=(Ioc (n^2) ((n+1)^2)).filter Nat.Prime := by
    ext m
    simp only [interval,mem_filter,mem_Ioc]
    have endpt : (n+1)^2=n^2+2*n+1 := by ring
    have non : ¬((n+1)^2).Prime := Nat.Prime.not_prime_pow (by decide)
    constructor
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨a,by omega⟩,c⟩
    · rintro ⟨⟨a,b⟩,c⟩
      have ne : m≠(n+1)^2 := fun eqn => non (eqn ▸ c)
      exact ⟨⟨a,by omega⟩,c⟩
  exact (congrArg Finset.card same).trans (FactorCensus.strip_card ..)

theorem telescope (N K : ℕ) :
    (∑i∈range K,(rowPrimes (N+i):ℝ))=(((N+K)^2).primeCounting:ℝ)-(N^2).primeCounting := by
  induction K with
  | zero => simp
  | succ K ih =>
    have inc := Nat.monotone_primeCounting (Nat.pow_le_pow_left (Nat.le_succ (N+K)) 2)
    rw [sum_range_succ,ih,row_count,Nat.cast_sub inc]
    simp only [Nat.add_succ]
    ring

/-- If the mean is at least c and each value at most U, the proportion at or
above λ is at least (c-λ)/(U-λ) whenever U>λ. -/
theorem level_count (K : ℕ) (f : ℕ → ℝ) (c U cutoff : ℝ)
    (mean : c*K≤∑i∈range K,f i) (cap : ∀ i∈range K,f i≤U) :
    (c-cutoff)*K≤(U-cutoff)*(((range K).filter (fun i => cutoff≤f i)).card:ℝ) := by
  let G := (range K).filter (fun i => cutoff≤f i)
  have add := sum_sdiff (f:=f) (show G⊆range K from filter_subset ..)
  have high := sum_le_sum (s:=G) (fun i hi => cap i (mem_filter.mp hi).1)
  have low := sum_le_sum (s:=range K \ G) (f:=f) (g:=fun _ => cutoff) (fun i hi =>
    le_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)))
  have size := card_sdiff_add_card_eq_card (show G⊆range K from filter_subset ..)
  rw [card_range] at size
  have sz : (((range K \ G).card:ℝ)+(G.card:ℝ))=K := by exact_mod_cast size
  simp only [sum_const,nsmul_eq_mul] at high low
  change (c-cutoff)*K≤(U-cutoff)*(G.card:ℝ)
  linarith only [mean,high,low,add,congrArg (fun x : ℝ => x*cutoff) sz]

#print axioms deficit_eq
#print axioms telescope
#print axioms level_count
end LocalLegendre.BlockTrace
