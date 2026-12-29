module

public import Conjectures.Goldbach.LocalLegendreEllipticTriples
public import Conjectures.Goldbach.LocalLegendreQuarticCard

@[expose] public section
namespace LocalLegendre.QuarticMoment
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "χ" => quadraticChar (ZMod p)

/-- The excess over p+1 of the point count on y²=x³+Ax. -/
def excess (a : ZMod p) : ℤ := ∑ x : ZMod p, χ x * χ (x^2+a)

private theorem zero_mass (ch : ringChar (ZMod p)≠2) : excess (0:ZMod p)=0 := by
  have e (x : ZMod p) : χ x * χ (x^2+0)=χ x := by
    by_cases h : x=0
    · simp [h]
    · simp [quadraticChar_sq_one' h]
  simpa only [excess,e] using quadraticChar_sum_zero ch

private theorem chi_sq_sum : ∑ x : ZMod p, χ x ^ 2 = (p:ℤ)-1 := by
  have e (x : ZMod p) : χ x^2 = 1-(if x=0 then 1 else 0) := by
    by_cases h : x=0
    · simp [h]
    · rw [ite_eq_right h,sub_zero,quadraticChar_sq_one h]
  simp only [e,sum_sub_distrib]
  simp

private theorem correlation (ch : ringChar (ZMod p)≠2) (a b : ZMod p) :
    ∑ u : ZMod p, χ (u+a)*χ (u+b) = (if a=b then (p:ℤ) else 0)-1 := by
  by_cases h : a=b
  · subst b
    simpa [←sq] using (Equiv.sum_comp (Equiv.addRight a) (fun u : ZMod p => χ u^2)).trans chi_sq_sum
  · simpa [h] using LocalGoldbach.EllipticTriples.pair_sum ch h

private theorem expand (a : ZMod p) :
    excess a^2 = ∑ x : ZMod p, ∑ y : ZMod p, χ x*χ y*(χ (a+x^2)*χ (a+y^2)) := by
  rw [excess,pow_two,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [add_comm a _,add_comm a _]
  ring

/-- Exact second moment over all coefficients. The two diagonal terms are
y=x and y=-x. The singular coefficient has zero excess. -/
theorem second_moment (ch : ringChar (ZMod p)≠2) (minus : χ (-1)=1) :
    ∑ a : ZMod p, excess a^2=2*(p:ℤ)*(p-1) := by
  classical
  have h2 : (2:ZMod p)≠0 := by
    have ne : p≠2 := by simpa only [ZMod.ringChar_zmod_n] using ch
    exact_mod_cast (show ¬ p ∣ 2 from fun h => ne (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out : p.Prime).ne_one)) |> (ZMod.natCast_eq_zero_iff 2 p).not.mpr
  have diag (x y : ZMod p) : χ x * χ y * (if x^2=y^2 then (p:ℤ) else 0) =
      (if y=x then (p:ℤ)*χ x^2 else 0)+(if y= -x then (p:ℤ)*χ x^2 else 0) := by
    by_cases x0 : x=0
    · simp [x0]
    have nx : -x≠x := fun h => x0 ((mul_eq_zero.mp (show (2:ZMod p)*x=0 by linear_combination -h)).resolve_left h2)
    by_cases same : y=x
    · subst y; simp [Ne.symm nx]; ring
    by_cases opp : y= -x
    · subst y
      rw [show χ (-x)=χ x by rw [←neg_one_mul x,map_mul,minus,one_mul]]
      simp [same]; ring
    · have ns : x^2≠y^2 := by intro e; rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;> grind
      simp [ns,same,opp]
  have inner (x y : ZMod p) :
      ∑ a : ZMod p, χ x*χ y*(χ (a+x^2)*χ (a+y^2)) =
      (if y=x then (p:ℤ)*χ x^2 else 0)+(if y= -x then (p:ℤ)*χ x^2 else 0)-χ x*χ y := by
    rw [←mul_sum,correlation ch,mul_sub,mul_one,diag]
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p, χ x*χ y*(χ (a+x^2)*χ (a+y^2)) := by
      simp_rw [expand]
      rw [sum_comm]
      apply sum_congr rfl
      intro _ _
      rw [sum_comm]
    _ = _ := by
      simp_rw [inner,sum_sub_distrib,sum_add_distrib,←mul_sum,quadraticChar_sum_zero ch,mul_zero]
      simp [←mul_sum]
      change (p:ℤ)*(∑ x : ZMod p,χ x^2)+p*(∑ x : ZMod p,χ x^2)=_
      rw [chi_sq_sum]; ring

/-- A square rescaling of the coefficient changes the sign by χ(u). -/
theorem change_scale (a u : ZMod p) (un : u≠0) :
    excess (a*u^2) = χ u * excess a := by
  let e := Equiv.mulLeft₀ u un
  rw [excess,←Equiv.sum_comp e]
  change (∑ x : ZMod p, χ (u*x)*χ ((u*x)^2+a*u^2))=_
  rw [excess,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show (u*x)^2+a*u^2=u^2*(x^2+a) by ring,map_mul,map_mul,quadraticChar_sq_one' un,one_mul]
  ring

/-- Jacobsthal's sum of two squares from the second moment and the two
square classes of coefficients. -/
theorem pair_squares (ch : ringChar (ZMod p)≠2) (minus : χ (-1)=1)
    {g : ZMod p} (ng : χ g= -1) : excess (1:ZMod p)^2+excess g^2=4*(p:ℤ) := by
  classical
  have gn : g≠0 := by rintro rfl; simp at ng
  have scaled (a u : ZMod p) (un : u≠0) : excess (a*u^2)^2=excess a^2 := by
    rw [change_scale _ _ un,mul_pow,quadraticChar_sq_one un,one_mul]
  let C := excess (1:ZMod p)^2+excess g^2
  have at_a (a : ZMod p) : excess a^2+excess (g*a)^2 = C - (if a=0 then C else 0) := by
    by_cases az : a=0
    · simp [az,zero_mass ch]
    rw [ite_eq_right az,sub_zero]
    by_cases square : IsSquare a
    · obtain ⟨u,sq⟩ := square
      rw [←pow_two] at sq
      have un : u≠0 := by rintro rfl; simp [sq] at az
      have h := scaled 1 u un
      simpa only [sq,one_mul,scaled _ _ un,C] using congrArg (·+excess g^2) (by simpa using h : excess (u^2)^2=excess (1:ZMod p)^2)
    · have h : IsSquare (g*a) := (quadraticChar_one_iff_isSquare (mul_ne_zero gn az)).mp (by
        rw [map_mul,ng,quadraticChar_neg_one_iff_not_isSquare.mpr square]; norm_num)
      obtain ⟨u,sq⟩ := h
      rw [←pow_two] at sq
      have un : u≠0 := by rintro rfl; simp [mul_ne_zero gn az] at sq
      have vu : u/g≠0 := div_ne_zero un gn
      have ga : a=g*(u/g)^2 := by field_simp; linear_combination sq
      have h1 : excess a^2=excess g^2 := ga ▸ scaled g (u/g) vu
      have h2 : excess (g*a)^2=excess (1:ZMod p)^2 := by simpa [sq] using scaled 1 u un
      dsimp [C]; rw [h1,h2,add_comm]
  have total := congrArg (fun f : ZMod p → ℤ => ∑ a,f a) (funext at_a)
  change (∑ a : ZMod p, (excess a^2+excess (g*a)^2))=∑ a : ZMod p, (C-if a=0 then C else 0) at total
  have perm := Equiv.sum_comp (Equiv.mulLeft₀ g gn) (fun a : ZMod p => excess a^2)
  change (∑ a : ZMod p, excess (g*a)^2)=_ at perm
  rw [sum_add_distrib,perm,second_moment ch minus,sum_sub_distrib] at total
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true] at total
  have pos : 0<(p:ℤ)-1 := by have h := (Fact.out : p.Prime).two_le; omega
  change C=4*p
  exact mul_right_cancel₀ (ne_of_gt pos) (show C*((p:ℤ)-1)=(4*p)*((p:ℤ)-1) by nlinarith only [total])

#print axioms second_moment
#print axioms pair_squares
end LocalLegendre.QuarticMoment
