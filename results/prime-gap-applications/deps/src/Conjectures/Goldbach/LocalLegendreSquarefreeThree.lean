import Conjectures.Goldbach.LocalLegendreWeightedInterval
import Conjectures.Goldbach.LocalLegendreSquareDivisorTail

/-! Remove repeated prime factors from the weighted P₃ supply using the
geometry of a single square interval. -/
noncomputable section
open Finset Filter Real AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.IntervalSieve

def squarefreeThree (a h : ℕ) (z : ℝ) :=
  (roughThree a h z).filter Squarefree

private theorem exceptions {n a h d : ℕ} {z : ℝ} (lo : n^2≤a) (hi : a+h<(n+1)^2)
    (dz : (d:ℝ)<z) :
    roughThree a h z \ squarefreeThree a h z ⊆ SquareDivisorTail.tail n d := by
  intro m hm
  obtain ⟨good,missing⟩ := mem_sdiff.mp hm
  have nsf : ¬Squarefree m := fun sf => missing (mem_filter.mpr ⟨good,sf⟩)
  obtain ⟨row,cop⟩ := mem_filter.mp (mem_filter.mp good).1
  obtain ⟨low,high⟩ := mem_Ioc.mp row
  have mp : 0<m := by omega
  rw [Nat.squarefree_iff_prime_squarefree] at nsf
  push Not at nsf
  obtain ⟨p,prime,dvd⟩ := nsf
  have pdv : p∣m := (dvd_mul_right p p).trans dvd
  have pc : p.Coprime (primeProdLT z) := cop.coprime_dvd_left pdv
  have zp : z≤(p:ℝ) := le_of_not_gt fun small =>
    prime.coprime_iff_not_dvd.mp pc ((prime_dvd_primeProdLT_iff prime).mpr small)
  have bound := Nat.le_of_dvd mp dvd
  have cut : p≤n+1 := by
    by_contra! above
    nlinarith only [Nat.pow_le_pow_left above.le 2,bound,high,hi]
  have inside : m∈FactorVariance.window n := by
    rw [FactorVariance.window_eq]; exact mem_Ioo.mpr ⟨by omega,by omega⟩
  exact mem_filter.mpr ⟨inside,p,mem_Ioc.mpr ⟨by exact_mod_cast dz.trans_le zp,cut⟩,by simpa [pow_two] using dvd⟩

private theorem row_scale : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- Across the entire row at most 8(n+1)^(4/5) of the rough P₃ values
can be lost on removing repeated prime factors, also for any single subrow. -/
theorem repeat_cost : ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ, n^2≤a → a+h<(n+1)^2 →
    let x := (n:ℝ)+1
    let z := x^(20/81:ℝ)
    ((roughThree a h z \ squarefreeThree a h z).card:ℝ) ≤ 8*x^(4/5:ℝ) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp row_scale
  filter_upwards [grow.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with n two hn
  intro a h lo hi x z
  have xp : 1<x := by dsimp [x]; linarith only [show (1:ℝ)≤n by exact_mod_cast hn]
  have xpos : 0<x := by linarith
  let u := x^(1/5:ℝ)
  let v := x^(4/5:ℝ)
  let d := ⌊u⌋₊
  let B := ⌈v⌉₊
  change 2≤u at two
  have d0 : 0<d := Nat.floor_pos.mpr (by linarith)
  have dlow : u≤2*(d:ℝ) := by linarith only [Nat.lt_floor_add_one u,two]
  have dz : (d:ℝ)<z := (Nat.floor_le (by linarith : 0≤u)).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt xp (by norm_num))
  have vv : 1≤v := Real.one_le_rpow xp.le (by norm_num)
  have Bhigh : (B:ℝ)≤2*v := by linarith only [Nat.ceil_lt_add_one (by linarith : 0≤v),vv]
  have cut : (n+1)^2≤B^3 := by
    have val : x^2≤v^3 := by
      dsimp [v]; rw [←Real.rpow_mul_natCast xpos.le,←Real.rpow_two x]
      exact Real.rpow_le_rpow_of_exponent_le xp.le (by norm_num)
    have cmp := val.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil v) 3)
    dsimp only [x] at cmp
    exact_mod_cast cmp
  have row := SquareDivisorTail.bound d0 cut
  have asReal : ((SquareDivisorTail.tail n d).card:ℝ)≤2*(n:ℝ)/d+2*B := by
    have lifted := (Rat.cast_le (K:=ℝ)).mpr row
    push_cast at lifted
    exact lifted
  have split : u*v=x := by dsimp [u,v]; rw [←Real.rpow_add xpos]; norm_num
  have nh : (n:ℝ)≤x := by dsimp only [x]; linarith
  have frac : 2*(n:ℝ)/d≤4*v := by
    apply (div_le_iff₀ (by exact_mod_cast d0)).mpr
    linarith only [mul_le_mul_of_nonneg_right dlow (by linarith : 0≤v),split,nh]
  have sub := card_le_card (exceptions lo hi dz)
  calc _ ≤ ((SquareDivisorTail.tail n d).card:ℝ) := by exact_mod_cast sub
       _ ≤ 8*v := by linarith only [asReal,frac,Bhigh]

/-- There are at least c h/log(n+1) squarefree rough P₃ values in every
eligible subrow, uniformly in the choice of its endpoints. -/
theorem squarefree_three_subrows : ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a h : ℕ, n^2≤a → a+h<(n+1)^2 → A*((n:ℝ)+1)^(398/405:ℝ)*log ((n:ℝ)+1)≤h →
    c*h≤((squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ))).card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨b,A,bp,ap,main⟩ := weighted_subrows
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<398/405-4/5)).comp row_scale
  refine ⟨b/2,A,by positivity,ap,?_⟩
  filter_upwards [main,repeat_cost,grow.eventually_ge_atTop (16/(b*A))] with n W E big
  intro a h lo hi len
  let x := (n:ℝ)+1
  let z := x^(20/81:ℝ)
  let G := roughThree a h z
  let F := squarefreeThree a h z
  have xp : 0<x := by dsimp [x]; positivity
  have lp : 0≤log x := log_nonneg (by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have supply := W a h lo hi len
  change b*h≤(G.card:ℝ)*log x at supply
  have cost := E a h lo hi
  change ((G\F).card:ℝ)≤8*x^(4/5:ℝ) at cost
  have decomp : ((G\F).card:ℝ)+F.card=G.card := by exact_mod_cast card_sdiff_add_card_eq_card (show F⊆G from filter_subset ..)
  change 16/(b*A)≤x^(398/405-4/5:ℝ) at big
  have enough := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos bp ap)).mp big) (Real.rpow_nonneg xp.le (4/5))
  have prod : x^(398/405-4/5:ℝ)*x^(4/5:ℝ)=x^(398/405:ℝ) := by rw [←Real.rpow_add xp]; norm_num
  have small : 16*x^(4/5:ℝ)≤b*A*x^(398/405:ℝ) := by linarith only [enough,congrArg (fun v : ℝ => b*A*v) prod]
  change A*x^(398/405:ℝ)*log x≤h at len
  change b/2*h≤(F.card:ℝ)*log x
  linarith only [supply,congrArg (·*log x) decomp,mul_le_mul_of_nonneg_right cost lp,
    mul_le_mul_of_nonneg_right small lp,mul_le_mul_of_nonneg_left len bp.le]

/-- An exponent-only length threshold; the unknown length constant is
absorbed by the gap 1/405 in the exponent. -/
theorem subrows_power : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ,
    n^2≤a → a+h<(n+1)^2 → ((n:ℝ)+1)^(133/135:ℝ)≤h →
    c*h≤((squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ))).card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨c,A,cp,ap,H⟩ := squarefree_three_subrows
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/405)).bound (show 0<1/A by positivity)
  refine ⟨c,cp,?_⟩
  filter_upwards [H,row_scale.eventually small] with n main sm
  intro a h lo hi len
  let x := (n:ℝ)+1
  have xp : 0<x := by dsimp [x]; positivity
  have lp := log_nonneg (show 1≤x by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n])
  change ‖log x‖≤1/A*‖x^(1/405:ℝ)‖ at sm
  rw [Real.norm_of_nonneg lp,Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at sm
  apply main a h lo hi
  apply le_trans _ len
  have bound := mul_le_mul_of_nonneg_left sm (show 0≤A*x^(398/405:ℝ) by positivity)
  have eqn : x^(398/405:ℝ)*x^(1/405:ℝ)=x^(133/135:ℝ) := by rw [←Real.rpow_add xp]; norm_num
  change A*x^(398/405:ℝ)*log x≤x^(133/135:ℝ)
  convert bound using 1
  rw [←eqn]; field_simp

#print axioms squarefree_three_subrows
#print axioms subrows_power
end LocalLegendre.IntervalSieve
