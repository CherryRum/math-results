import RunAsahidakeMesh
noncomputable section
namespace LocalLegendre.RunAsahidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y r₁ r₂ c : ℝ}
open MeasureTheory

variable {A D₁ U₁ w : ℝ} {f : ℝ → ℝ}

variable (g : Grid)

theorem endOnly (e : mid g x y=∅) (t : i∈g.select x y) : g.atPoint i=y := by
  apply le_antisymm ((g.mem x y i).mp t).2.2
  by_contra! l
  have z : i∈mid g x y := Finset.mem_filter.mpr ⟨t,l⟩
  simp [e] at z

theorem endpoints (l : x≤ y) (e : mid g x y=∅) :
    total g f x y=f y*(g.F y-g.F x) ∧ g.F y-g.F x≤ g.step := by
  have c : ((g.select x y).card:ℝ)≤1 := by
    exact_mod_cast Finset.card_le_one.mpr (fun _ a _ b =>
      g.inj ((endOnly g e a).trans (endOnly g e b).symm))
  rw [←g.increments x y l,total,Finset.sum_congr (rfl : g.select x y=g.select x y)
    (g:=fun _ => f y) (fun i t => congrArg f (endOnly g e t)),Finset.sum_const,nsmul_eq_mul]
  exact ⟨by ring,mul_le_of_le_one_right g.pos c⟩

theorem integrable (h : ContinuousOn f (Set.Icc x y)) (u : x≤ r₁) (v : r₁≤ r₂) (w : r₂≤ y) :
    IntervalIntegrable f volume r₁ r₂ := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le v]
  exact h.mono (Set.Icc_subset_Icc u w)

theorem between (l : x≤ y) (h : ContinuousOn f (Set.Icc x y))
    (b : AntitoneOn f (Set.Icc x y)) :
    (y-x)*f y≤(∫z in x..y,f z) ∧ (∫z in x..y,f z)≤(y-x)*f x := by
  have u := integrable h le_rfl l le_rfl
  have a := intervalIntegral.integral_mono_on l
    (intervalIntegrable_const (c:=f y)) u (fun _ t => b t (Set.right_mem_Icc.mpr l) t.2)
  have c := intervalIntegral.integral_mono_on l u
    (intervalIntegrable_const (c:=f x)) (fun _ t => b (Set.left_mem_Icc.mpr l) t t.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at a c
  exact ⟨a,c⟩

theorem leaf (l : x≤ y) (h : ContinuousOn f (Set.Icc x y))
    (b : AntitoneOn f (Set.Icc x y)) (v : g.step≤δ)
    (a : ∀z∈Set.Icc x y,|err g z|≤δ) (e : mid g x y=∅) :
    |rem g f x y|≤2*δ*(f x-f y) := by
  obtain ⟨m,n⟩ := endpoints (f:=f) g l e
  obtain ⟨r,s⟩ := between l h b
  have i := (abs_le.mp (a x (Set.left_mem_Icc.mpr l))).2
  have j := (abs_le.mp (a y (Set.right_mem_Icc.mpr l))).1
  have d := sub_nonneg.mpr (b (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l)
  have p : -2*δ≤ err g x-(y-x) := by unfold err at *;linarith only [j,n,v]
  have w := mul_le_mul_of_nonneg_right p d
  have z := mul_le_mul_of_nonneg_right (show err g x≤2*δ by linarith only [i,g.pos,v]) d
  unfold rem
  unfold err at w z ⊢
  rw [abs_le]
  constructor <;> linarith only [m,r,s,w,z]

#print axioms endOnly
#print axioms endpoints
#print axioms integrable
#print axioms between
#print axioms leaf
end LocalLegendre.RunAsahidake
