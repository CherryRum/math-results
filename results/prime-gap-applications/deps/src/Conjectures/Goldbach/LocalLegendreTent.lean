import Conjectures.Goldbach.LocalLegendreHaarSigned

/-! Doubling both the interval length and the averaging width produces a
triangular weight. Its refinement compares two full-width signed averages. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar

def tent (a h : ℕ) : ℝ := ∑ i ∈ range h, (shortCount (a+i) h : ℝ)
def fullJump (a h : ℕ) : ℝ := ∑ i ∈ range h, raw (a+i) h
def density (a h : ℕ) : ℝ := tent a h / (h:ℝ)^2

private theorem count_twice (a h : ℕ) :
    (shortCount a (h+h):ℝ) = shortCount a h + (shortCount (a+h) h:ℝ) := by
  exact_mod_cast (join a h h).symm

theorem jump_eq (a h : ℕ) : fullJump a h = tent (a+h) h - tent a h := by
  unfold tent fullJump
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [raw,detail,Int.cast_sub,Int.cast_natCast]
  rw [show a+i+h=a+h+i by omega]

theorem tent_refine (a h : ℕ) :
    tent a (h+h) = tent a h + 2*tent (a+h) h + tent (a+2*h) h := by
  unfold tent
  rw [sum_range_add]
  simp only [count_twice,show ∀ i:ℕ, a+(h+i)=a+h+i by omega,
    show ∀ i:ℕ, a+h+i+h=a+2*h+i by omega,show ∀ i:ℕ, a+i+h=a+h+i by omega,
    show ∀ i:ℕ, a+h+(h+i)=a+2*h+i by omega]
  rw [sum_add_distrib,sum_add_distrib]
  ring

theorem density_step (a h : ℕ) (hp : 0<h) :
    density a (h+h) = density a h + (3*fullJump a h + fullJump (a+h) h)/(4*(h:ℝ)^2) := by
  have pos : (h:ℝ)≠0 := by exact_mod_cast hp.ne'
  rw [jump_eq,jump_eq,density,density,tent_refine,Nat.cast_add,show a+h+h=a+2*h by omega]
  field_simp
  ring

theorem tent_chain (a N d : ℕ) (np : 0<N) :
    density a (span N d) = density a N +
      ∑ j ∈ range d, (3*fullJump a (span N j)+fullJump (a+span N j) (span N j))/(4*(span N j:ℝ)^2) := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    rw [show span N (d+1)=span N d+span N d by simp only [span,pow_succ]; ring,
      density_step a _ (by unfold span; positivity),ih,sum_range_succ,add_assoc]

theorem count_contained {a b h k : ℕ} (start : a≤b) (stop : b+h≤a+k) :
    shortCount b h ≤ shortCount a k := by
  apply card_le_card
  intro p hp
  obtain ⟨inside,prime⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp inside
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨start.trans_lt lo,hi.trans stop⟩,prime⟩

theorem empty_tent {N : ℕ} (empty : rowPrimes N=0) : density (N^2) N=0 := by
  have each (i : ℕ) (hi : i∈range N) : shortCount (N^2+i) N=0 := by
    have small := count_contained (Nat.le_add_right (N^2) i)
      (show N^2+i+N≤N^2+2*N by have := mem_range.mp hi; omega)
    change _≤rowPrimes N at small
    omega
  have z : tent (N^2) N=0 := sum_eq_zero (fun i hi => by rw [each i hi,Nat.cast_zero])
  simp only [density,z,zero_div]

def rootScore (a h : ℕ) : ℝ := (3*fullJump a h+fullJump (a+h) h)/4

theorem forced_root {N d : ℕ} {u : ℝ} (np : 0<N) (empty : rowPrimes N=0)
    (supply : (d:ℝ)*u < density (N^2) (span N d)) :
    ∃j < d, u*(span N j:ℝ)^2 < rootScore (N^2) (span N j) := by
  by_contra! noJump
  have each (j : ℕ) (hj : j∈range d) :
      (3*fullJump (N^2) (span N j)+fullJump (N^2+span N j) (span N j))/(4*(span N j:ℝ)^2)≤u := by
    have upper := noJump j (mem_range.mp hj)
    dsimp [rootScore] at upper
    have hp : 0<(span N j:ℝ) := by unfold span; positivity
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [upper]
  have bound := sum_le_sum each
  rw [tent_chain _ _ _ np,empty_tent empty,zero_add] at supply
  simp only [sum_const,card_range,nsmul_eq_mul] at bound
  exact supply.not_ge bound

/-- A large terminal density forces an excess averaged across all h shifts
on one scale, starting at the square or one width to its right. -/
theorem forced_scale {N d : ℕ} {u : ℝ} (np : 0<N) (empty : rowPrimes N=0)
    (supply : (d:ℝ)*u < density (N^2) (span N d)) :
    ∃ j < d, ∃ a ∈ ({N^2,N^2+span N j}:Finset ℕ), u*(span N j:ℝ)^2 < fullJump a (span N j) := by
  obtain ⟨j,hj,large⟩ := forced_root np empty supply
  refine ⟨j,hj,?_⟩
  by_contra! low
  have l := low (N^2) (by simp)
  have r := low (N^2+span N j) (by simp)
  dsimp [rootScore] at large
  linarith only [large,l,r]

#print axioms tent_refine
#print axioms forced_scale
end LocalLegendre.BlockTrace.HalfHaar
