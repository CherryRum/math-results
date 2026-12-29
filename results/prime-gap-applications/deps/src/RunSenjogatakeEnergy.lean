import RunSenjogatakeCompare
noncomputable section
namespace LocalLegendre.RunSenjogatake
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)


def localCost (N r : ℕ) (Y u : ℝ) :=
  (rad N Y*|RunKaze.smooth (atoms N) angle wt (tube (scale N Y)) u-r|)^2

theorem point (f : Size N Y) (a : Place N Y r J (x i)) :
    localCost N r Y (x i)≤
    8/scale N Y*((val (probe N Y) x i)^2/scale N Y)+288/(scale N Y)^2 := by
  obtain ⟨l,j⟩ := mem_Ico.mp a.row
  have y := bounds f
  have d := RunNami.compare (probe N Y) f.start l j
    ((support f).le.trans (by linarith only [y.2.2.2.2,(RunAinodake.shape f).pos]))
    (RunAinodake.place f a)
  unfold localCost
  rw [←y.2.2.2.1]
  apply le_trans (RunNami.square d (2/scale N Y))
  unfold RunNami.val
  exact le_of_eq (by ring)

theorem bound (hr : RealWeil) (f : Size N Y) (p : 16≤ log N)
    (d : readout (kernel (probe N Y) (probe N Y)) 0≤ scale N Y*(3*log N))
    (a : ∀i∈S,Place N Y (R i) (A i) (x i)) (g : Spaced S A Y) :
    ∑i∈S,localCost N (R i) Y (x i)≤256*(log N)^2 := by
  have v := RunAinodake.cardinal f a g
  have t := (bounds f).2.2.1
  have r := signed _ hr t (by linarith only [p] : 0<3*log N) d v (cross hr f a g)
  have h := sum_le_sum (s:=S) fun i j => point f (a i j)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  apply le_trans h
  have q : 1≤ scale N Y := by
    linarith only [(bounds f).1,show (8:ℝ)≤N by exact_mod_cast f.start]
  have z : (S.card:ℝ)*(288/(scale N Y)^2)≤288 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [v,q]
  have k := mul_le_mul_of_nonneg_left r (by positivity : 0≤8/scale N Y)
  rw [show 8/scale N Y*(2*(scale N Y*(3*log N)*(3*log N+16)))=
    16*(3*log N)*(3*log N+16) by field_simp;ring] at k
  nlinarith only [k,z,p]

#print axioms point
#print axioms bound
end LocalLegendre.RunSenjogatake
