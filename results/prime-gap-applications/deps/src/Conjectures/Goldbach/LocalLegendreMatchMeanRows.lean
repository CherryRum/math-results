import Conjectures.Goldbach.LocalLegendreMatchMeanEuler
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-! Row incidence parameterised by the smaller prime and its dyadic cofactor interval. -/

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

def limit : ℝ := 50428/100000

def links (n p q : ℕ) := p.Prime ∧ q.Prime ∧ p<q ∧
  (n:ℝ)^limit ≤ p ∧ n^2<p*q ∧ p*q<(n+1)^2

def heads (n : ℕ) := (Nat.primesLE n).filter fun p => ∃q,links n p q
def rows (N : ℕ) := Ico N (2*N)
def support (N p : ℕ) := (rows N).filter (fun n => p∈heads n)
def count (N : ℕ) : ℝ := ∑n∈rows N,((heads n).card:ℝ)
def scale (N p : ℕ) := (N:ℝ)^2/p
def box (N p : ℕ) := primeFinset (4*scale N p) \ primeFinset (scale N p)

theorem sides (l : links n p q) : p≤n ∧ n<q := by
  obtain ⟨_,_,r,_,a,b⟩ := l
  constructor
  · by_contra! e
    exact b.not_ge (by rw [sq];exact Nat.mul_le_mul e (e.trans r))
  by_contra! e
  exact a.not_ge (by rw [sq];exact Nat.mul_le_mul (r.le.trans e) e)

theorem head_iff : p∈heads n ↔ ∃q,links n p q := by
  rw [heads,mem_filter]
  exact ⟨And.right,fun ⟨q,h⟩ => ⟨Nat.mem_primesLE.mpr ⟨(sides h).1,h.1⟩,q,h⟩⟩

theorem box_iff (pp : 0<p) : q∈box N p ↔ q.Prime ∧ N^2<p*q ∧ p*q≤(2*N)^2 := by
  have hp : 0<(p:ℝ) := by positivity
  have a : scale N p < (q:ℝ) ↔ N^2<p*q := by
    rw [scale,div_lt_iff₀ hp,mul_comm (q:ℝ)]
    exact_mod_cast Iff.rfl
  have b : (q:ℝ)≤4*scale N p ↔ p*q≤(2*N)^2 := by
    rw [scale,←mul_div_assoc,le_div_iff₀ hp,mul_comm (q:ℝ),
      show 4*(N:ℝ)^2=(2*N:ℝ)^2 by ring]
    exact_mod_cast Iff.rfl
  rw [box,Finset.mem_sdiff,mem_primeFinset_iff,mem_primeFinset_iff,←a,←b]
  exact ⟨fun ⟨⟨l,r⟩,h⟩ => ⟨l,lt_of_not_ge (fun t => h ⟨l,t⟩),r⟩,
    fun ⟨l,r,t⟩ => ⟨⟨l,t⟩,fun h => r.not_ge h.2⟩⟩

theorem row_root (l : links n p q) : (p*q).sqrt=n :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr l.2.2.2.2.2))
    (le_of_not_gt (fun e => l.2.2.2.2.1.not_ge (Nat.sqrt_lt'.mp e).le))

theorem visits (N p : ℕ) : support N p ⊆ (box N p).image (fun q => (p*q).sqrt) := by
  intro n hn
  obtain ⟨hr,hp⟩ := mem_filter.mp hn
  obtain ⟨l,r⟩ := mem_Ico.mp hr
  obtain ⟨q,h⟩ := head_iff.mp hp
  have root := row_root h
  obtain ⟨pp,qp,_,_,x,y⟩ := h
  exact mem_image.mpr ⟨q,(box_iff pp.pos).mpr ⟨qp,(Nat.pow_le_pow_left l _).trans_lt x,
    y.le.trans (Nat.pow_le_pow_left r _)⟩,root⟩

theorem visits_card (N p : ℕ) : (support N p).card ≤ (box N p).card :=
  (card_le_card (visits N p)).trans card_image_le

#print axioms sides
#print axioms head_iff
#print axioms box_iff
#print axioms row_root
#print axioms visits
#print axioms visits_card
end LocalLegendre.MatchMean
