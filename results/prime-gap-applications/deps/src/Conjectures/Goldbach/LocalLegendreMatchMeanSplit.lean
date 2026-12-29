import Conjectures.Goldbach.LocalLegendreMatchMeanRows

/-! Exact transposition of row counts and the loss from small first primes. -/

noncomputable section
namespace LocalLegendre.MatchMean
open Finset Real Filter
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {i j k l n m r p q d N M a h A B : ℕ} {x y c t u z L : ℝ}
variable {S P Q : Finset ℕ} {f g : ℕ → ℝ} {b : Bool}
variable {H K D A₀ B₀ : ℕ} {α β ε C δ : ℝ}

open AnalyticNumberTheory.SieveMethods hiding e
open AnalyticNumberTheory.PrimeDistribution
variable {U V I J : Finset ℕ} {e : ℕ} {s t₀ y₀ ξ : ℝ}

def band (a b : ℝ) := primeFinset b \ primeFinset a

def total (N : ℕ) (P : Finset ℕ) := ∑p∈P,((support N p).card:ℝ)

def mass (P : Finset ℕ) := ∑p∈P,1/(p:ℝ)

theorem band_iff : p∈band x y ↔ p.Prime ∧ x<p ∧ (p:ℝ)≤y := by
  rw [band,Finset.mem_sdiff,mem_primeFinset_iff,mem_primeFinset_iff]
  exact ⟨fun ⟨⟨l,r⟩,h⟩ => ⟨l,lt_of_not_ge (fun t => h ⟨l,t⟩),r⟩,
    fun ⟨l,r,t⟩ => ⟨⟨l,t⟩,fun h => r.not_ge h.2⟩⟩

theorem prime_card (x : ℝ) : ((primeFinset x).card:ℝ) = primePi x := by
  rw [primeFinset,Nat.primesLE_card_eq_primeCounting,primePi]

theorem counting (N : ℕ) : count N = total N (primeFinset (2*N)) := by
  have row (n : ℕ) (hn : n∈rows N) : ((heads n).card:ℝ) =
      ∑p∈primeFinset (2*N), if p∈heads n then (1:ℝ) else 0 := by
    have e : (primeFinset (2*N)).filter (·∈heads n) = heads n := by
      ext p
      rw [mem_filter]
      refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
      obtain ⟨q,h⟩ := head_iff.mp hp
      have u := (sides h).1.trans (mem_Ico.mp hn).2.le
      exact mem_primeFinset_iff.mpr ⟨h.1,by exact_mod_cast u⟩
    rw [←sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
  rw [count,sum_congr rfl row,sum_comm,total]
  exact sum_congr rfl fun _ _ => by rw [support,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem split_total (N : ℕ) (x : ℝ) :
    total N (band x N) ≤ count N ∧
    count N ≤ total N (band x (2*N)) + N*primePi x := by
  rw [counting]
  constructor
  · have s : band x N ⊆ primeFinset (2*N) := by
      intro p hp
      obtain ⟨a,_,b⟩ := band_iff.mp hp
      exact mem_primeFinset_iff.mpr ⟨a,b.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])⟩
    exact sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)
  have s : primeFinset (2*N) ⊆ band x (2*N) ∪ primeFinset x := by
    intro p hp
    by_cases h : p∈primeFinset x
    · exact mem_union_right _ h
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have d : Disjoint (band x (2*N)) (primeFinset x) :=
    disjoint_left.mpr (fun _ e => (Finset.mem_sdiff.mp e).2)
  unfold total
  apply (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans
  rw [sum_union d]
  apply add_le_add_right
  have b (p : ℕ) (_ : p∈primeFinset x) : ((support N p).card:ℝ)≤N := by
    apply Nat.cast_le.mpr
    apply (card_le_card (filter_subset ..)).trans
    rw [rows,Nat.card_Ico]
    omega
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul,prime_card,mul_comm]

#print axioms band_iff
#print axioms prime_card
#print axioms counting
#print axioms split_total
end LocalLegendre.MatchMean
