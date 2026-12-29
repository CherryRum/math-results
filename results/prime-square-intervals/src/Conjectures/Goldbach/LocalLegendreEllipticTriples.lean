module

public import Conjectures.Goldbach.LocalLegendreHyperbolaScan
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
namespace LocalGoldbach.EllipticTriples

/-- The cubic after using X = 2m and doubling each ordinate on the hyperbolas. -/
def model {K : Type*} [CommRing K] (A B C : K) : WeierstrassCurve K :=
  ⟨0,A+B+C,0,A*B+B*C+C*A,A*B*C⟩

theorem model_equation {K : Type*} [CommRing K] (A B C X Y : K) :
    (model A B C).toAffine.Equation X Y ↔ Y^2=(X+A)*(X+B)*(X+C) := by
  rw [WeierstrassCurve.Affine.equation_iff]; dsimp [model]; constructor <;> intro h <;> linear_combination h

theorem discriminant {K : Type*} [CommRing K] (A B C : K) :
    (model A B C).Δ = 16*(A-B)^2*(A-C)^2*(B-C)^2 := by
  simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,model]; ring

theorem elliptic {K : Type*} [Field K] {A B C : K}
    (h2 : (2:K) ≠ 0) (hAB : A≠B) (hAC : A≠C) (hBC : B≠C) :
    (model A B C).IsElliptic := by
  constructor
  rw [discriminant,show (16:K)=2^4 by norm_num]
  exact isUnit_iff_ne_zero.mpr (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ h2) (pow_ne_zero _ (sub_ne_zero.mpr hAB)))
    (pow_ne_zero _ (sub_ne_zero.mpr hAC))) (pow_ne_zero _ (sub_ne_zero.mpr hBC)))

theorem from_row {m a b c u v w : ℕ} (ha : ConicBox.Hyperbola m a u)
    (hb : ConicBox.Hyperbola m b v) (hc : ConicBox.Hyperbola m c w) :
    (model (2*(a:ℚ)^2) (2*(b:ℚ)^2) (2*(c:ℚ)^2)).toAffine.Equation (2*(m:ℚ)) (8*(u:ℚ)*v*w) := by
  rw [model_equation]
  have lift (x y : ℕ) (h : ConicBox.Hyperbola m x y) : 2*(m:ℚ)+2*(x:ℚ)^2 = (2*(y:ℚ))^2 := by
    unfold ConicBox.Hyperbola at h
    exact_mod_cast (by nlinarith only [h] : 2*m+2*x^2=(2*y)^2)
  rw [lift _ _ ha,lift _ _ hb,lift _ _ hc]; ring

/-- A rational point on the cubic with nonzero ordinate yields three rational
squares at the doubled abscissa by the tangent formula. Integrality is separate. -/
theorem tangent_lift {K : Type*} [Field K] {A B C X Y : K} (h2 : (2:K)≠0) (hY : Y≠0)
    (h : (model A B C).toAffine.Equation X Y) :
    let s := ((X+B)*(X+C)+(X+A)*(X+C)+(X+A)*(X+B))/(2*Y)
    let X' := s^2-(A+B+C)-2*X
    IsSquare (X'+A) ∧ IsSquare (X'+B) ∧ IsSquare (X'+C) := by
  rw [model_equation] at h
  dsimp only
  have root (a b c : K) (he : Y^2=(X+a)*(X+b)*(X+c)) :
      (((X+b)*(X+c)+(X+a)*(X+c)+(X+a)*(X+b))/(2*Y))^2-(a+b+c)-2*X+a =
        (((X+a)^2-(a-b)*(a-c))/(2*Y))^2 := by
    field_simp [h2,hY]
    linear_combination -4*(a+b+c+2*X-a)*he
  refine ⟨⟨_,(root A B C h).trans (pow_two _)⟩,⟨((X+B)^2-(B-A)*(B-C))/(2*Y),?_⟩,⟨((X+C)^2-(C-B)*(C-A))/(2*Y),?_⟩⟩
  · convert (root B A C (by rw [h]; ring)).trans (pow_two _) using 1; ring
  · convert (root C B A (by rw [h]; ring)).trans (pow_two _) using 1; ring

open Finset
section FieldCount
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def roots (a : F) : ℕ := (univ.filter fun y : F => y^2=a).card

/-- Count ordered lifts, including all choices of signs and the ramified fibers. -/
def tripleCount (A B C : F) : ℕ := ∑ X : F, roots (X+A)*roots (X+B)*roots (X+C)

def pointCount (A B C : F) : ℕ := 1 + ∑ X : F, roots ((X+A)*(X+B)*(X+C))

private theorem roots_char (hF : ringChar F≠2) (x : F) :
    (roots x:ℤ)=quadraticChar F x+1 := by
  simpa only [roots,Set.toFinset_ofPred] using quadraticChar_card_sqrts hF x

private theorem linear_sum (hF : ringChar F≠2) (a : F) :
    ∑ x : F, quadraticChar F (x+a)=0 := by
  exact (Equiv.sum_comp (Equiv.addRight a) (quadraticChar F)).trans (quadraticChar_sum_zero hF)

theorem pair_sum (hF : ringChar F≠2) {a b : F} (h : a≠b) :
    ∑ x : F, quadraticChar F (x+a)*quadraticChar F (x+b) = -1 := by
  let perm := ((Equiv.addRight b).trans (Equiv.divLeft₀ (a-b) (sub_ne_zero.mpr h))).trans (Equiv.addRight 1)
  have total := (perm.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have expand (x : F) : quadraticChar F (perm x) =
      quadraticChar F (x+a)*quadraticChar F (x+b)+(if x= -b then 1 else 0) := by
    change quadraticChar F ((a-b)/(x+b)+1)=_
    by_cases hz : x= -b
    · simp [hz]
    · have hn : x+b≠0 := by intro he; exact hz (eq_neg_of_add_eq_zero_left he)
      have he : x+a = ((a-b)/(x+b)+1)*(x+b) := by field_simp; ring
      calc
        _ = quadraticChar F (((a-b)/(x+b)+1)*(x+b)^2) := by
          rw [map_mul,quadraticChar_sq_one' hn,mul_one]
        _ = _ := by rw [pow_two,← mul_assoc ((a-b)/(x+b)+1),←he,map_mul,ite_eq_right hz,add_zero]
  simp_rw [expand] at total
  rw [sum_add_distrib] at total
  have hone : (∑ x : F, if x = -b then (1:ℤ) else 0) = 1 := by simp
  rw [hone] at total
  linarith only [total]

/-- Exact point count for every odd finite field and every triple with distinct
shifts. The definition of pointCount includes the point at infinity. -/
theorem triple_count_eq (hF : ringChar F≠2) {A B C : F} (hab : A≠B) (hac : A≠C) (hbc : B≠C) :
    tripleCount A B C + 4 = pointCount A B C := by
  change (∑ x : F, roots (x+A)*roots (x+B)*roots (x+C)) + 4 =
    1 + ∑ x : F, roots ((x+A)*(x+B)*(x+C))
  zify
  simp_rw [roots_char hF,map_mul]
  have expand (a b c : ℤ) : (a+1)*(b+1)*(c+1) =
      (a*b*c+1)+a*b+a*c+b*c+a+b+c := by ring
  simp_rw [expand]
  simp only [sum_add_distrib]
  linarith only [pair_sum hF hab,pair_sum hF hac,pair_sum hF hbc,
    linear_sum hF A, linear_sum hF B, linear_sum hF C]

end FieldCount

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- If all three squared columns are distinct modulo five, there is no
simultaneous lift, for any centre. The associated curve has four points. -/
theorem mod_five : ∀ a b c : ZMod 5, a^2≠b^2 → a^2≠c^2 → b^2≠c^2 →
    tripleCount (2*a^2) (2*b^2) (2*c^2)=0 ∧ pointCount (2*a^2) (2*b^2) (2*c^2)=4 := by
  decide +kernel

#print axioms mod_five
#print axioms triple_count_eq
#print axioms tangent_lift
end LocalGoldbach.EllipticTriples
