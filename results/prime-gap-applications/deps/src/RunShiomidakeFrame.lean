import RunShiomidakeWidth
import RunNamiLength
noncomputable section
namespace LocalLegendre.RunShiomidake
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

variable {w : ℕ}


structure Panel (N w : ℕ) (S : Finset ℕ) (R A B : ℕ → ℕ) : Prop where
  start : 8≤N
  pos : 0< w
  small : 4*w≤N
  rows : ∀i∈S,R i∈Ico N (2*N)
  segments : ∀i∈S,Segment (R i) (A i) (B i)
  short : ∀i∈S,B i≤A i+w
  first : Set.InjOn A S
  second : Set.InjOn B S

theorem edges (f : Panel N w S R A B) (h : i∈S) :
    cut (A i)≤ cut (B i) ∧ cut (B i)-cut (A i)≤ rad N (spanAt w 0) ∧
    RunKaze.clear (atoms N) angle (cut (A i)) (cut (B i)) (rad N (spanAt w (depthAt w))) := by
  have p : 0<N := by have := f.start;omega
  obtain ⟨l,r⟩ := mem_Ico.mp (f.rows i h)
  have u := f.segments i h
  obtain ⟨a,b,_,_⟩ := midpoints (p.trans_le l) u
  have j := log_le_log (RunNami.half_pos _) b
  have k : B i<(2*N+4)^2 := u.2.2.trans_le (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨j,?_,fun n z => ⟨fine p f.pos (u.2.1.trans_lt k) z,fine p f.pos k z⟩⟩
  have e : (N:ℝ)^2≤ half (A i) :=
    le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr l) 2) a
  have y := (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr j)).trans (upper_log (RunNami.half_pos _) b)
  rw [start,rad,le_div_iff₀ (by positivity)]
  unfold cut
  have v : half (B i)≤ half (A i)+w := by
    unfold half
    linarith only [show (B i:ℝ)≤A i+(w:ℝ) by exact_mod_cast f.short i h]
  linarith only [v,y]

theorem endpoints (f : Panel N w S R A B) (h : i∈S) :
    Segment (R i) (A i) (A i) ∧ Segment (R i) (B i) (B i) := by
  obtain ⟨a,l,r⟩ := f.segments i h
  exact ⟨⟨a,le_rfl,l.trans_lt r⟩,⟨a.trans l,le_rfl,r⟩⟩

#print axioms edges
#print axioms endpoints
end LocalLegendre.RunShiomidake
