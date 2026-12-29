import Conjectures.Goldbach.LocalLegendreMatchMeanSplit
import Conjectures.Goldbach.LocalLegendreMatchMeanTrack

/-! Evaluate the prime cofactor population with an error uniform over the whole moving band. -/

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

theorem scales (h : regular x c δ) (e : p∈band (cut x c) (2*x)) :
    x/2≤x^2/p ∧ x^2/p≤x*(c*log x) := by
  obtain ⟨pp,l,r⟩ := band_iff.mp e
  have xp : 0<x := by linarith only [h.1]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr pp.pos
  have cp : 0<c*log x := by linarith only [h.2.2.1]
  rw [cut,div_lt_iff₀ cp] at l
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left r xp.le],
    by linarith only [mul_le_mul_of_nonneg_left l.le xp.le]⟩

theorem cut_high (h : regular x c δ) (eu : δ≤1/10) (l : 3≤log x) :
    (2*x)^limit ≤ cut x c := by
  have xp : 0<x := by linarith only [h.1]
  have a : 0<cut x c := by linarith only [h.2.2.2.1]
  have b : cut x c≤4*x*(c*log x) :=
    (location h).1.trans ((show x/2 ≤2*x by linarith).trans (location h).2)
  have low := (h.2.2.2.2 _ le_rfl b).1.1
  rw [←Real.log_le_log_iff (by positivity : 0<(2*x)^limit) a,Real.log_rpow (by positivity),
    Real.log_mul (by norm_num) xp.ne',limit]
  have k := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [low,l,k,mul_le_mul_of_nonneg_right eu (show 0≤log x by linarith)]

theorem box_card (N p : ℕ) : ((box N p).card:ℝ) = primePi (4*scale N p)-primePi (scale N p) := by
  have sub : primeFinset (scale N p)⊆primeFinset (4*scale N p) := by
    intro q hq
    obtain ⟨pp,u⟩ := mem_primeFinset_iff.mp hq
    exact mem_primeFinset_iff.mpr ⟨pp,by linarith [Nat.cast_nonneg (α:=ℝ) q]⟩
  rw [box,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),prime_card,prime_card]

theorem evaluate (h : regular N c δ) (e : p∈band (cut N c) (2*N)) :
    (3-5*δ)*scale N p ≤ (box N p).card*log N ∧
    (box N p).card*log N ≤ (3+5*δ)*scale N p := by
  obtain ⟨l,u⟩ := scales h e
  obtain ⟨⟨a,b⟩,d,f⟩ := local_pnt h (y:=scale N p) l u
  rw [box_card]
  constructor <;> linarith only [a,b,d,f]

#print axioms scales
#print axioms cut_high
#print axioms box_card
#print axioms evaluate
end LocalLegendre.MatchMean
