import RunFurenkoResult
noncomputable section
namespace LocalLegendre.RunTakkobu
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}

open RunSaroma (meanLine raw)
variable {V₁ : Finset ℕ}

open RunSounkyo (step tags loc ready sample)
open RunUtonai (row cols column density)

open RunFurenko (Grid arrange total)


structure Bounds (n F a b : ℕ) : Prop where
  lower : n^2≤ a
  order : a≤ b
  upper : b≤2*n^2
  near : (b:ℝ)≤(1+1/F)*(n:ℝ)^2
  span : (b:ℝ)-a≤F*n*(log n)^2

theorem cover (g : Grid n F) (s : Bounds n F a b) (j : i∈band n F) :
    row a b i⊆tags n 1 (F+1) := by
  intro q e
  obtain ⟨l,r⟩ := mem_Ioc.mp j
  have h := g.large
  have d := (Nat.div_lt_iff_lt_mul (by omega : 0<F)).mp l
  have t : 0< i := (Nat.zero_le _).trans_lt l
  obtain ⟨a₁,a₂,a₃⟩ := (RunUtonai.member t).mp e
  have p := g.mass.1
  have u : n< q := by
    by_contra! v
    have w := Nat.mul_le_mul r v
    linarith only [w,a₂,s.lower]
  have y : (q:ℝ)≤(F+1)*n := by
    have k : (n:ℝ)≤ i*(F:ℝ) := by exact_mod_cast d.le
    have z := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) q)
    have m : (i:ℝ)*q≤ b := by exact_mod_cast a₃
    have v := mul_le_mul_of_nonneg_left (m.trans s.near) (Nat.cast_nonneg (α:=ℝ) F)
    have f := (arrange g).1
    rw [show (F:ℝ)*((1+1/F)*(n:ℝ)^2)=(F+1)*n^2 by field_simp] at v
    apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ))
    linarith only [v,z]
  rw [RunSounkyo.mem p,loc,lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact ⟨a₁,by exact_mod_cast u,y⟩

theorem included (g : Grid n F) (s : Bounds n F a b)
    (v : q∈tags n (1+1/F) F) : n< q ∧ b≤ n*q ∧ q≤F*n := by
  have p := g.mass.1
  have h := (RunSounkyo.mem p).mp v
  rw [loc,lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  have t : (n:ℝ)< q := by
    linarith only [h.2.1,mul_nonneg (arrange g).2.1.le (Nat.cast_nonneg (α:=ℝ) n)]
  have k : (b:ℝ)≤ n*(q:ℝ) := by
    linarith only [s.near,mul_le_mul_of_nonneg_left h.2.1.le (Nat.cast_nonneg (α:=ℝ) n)]
  exact ⟨by exact_mod_cast t,by exact_mod_cast k,by exact_mod_cast h.2.2⟩

#print axioms cover
#print axioms included
end LocalLegendre.RunTakkobu
