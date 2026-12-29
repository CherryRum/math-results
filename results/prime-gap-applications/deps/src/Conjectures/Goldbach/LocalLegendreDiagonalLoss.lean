import Conjectures.Goldbach.LocalLegendreRotatedFactors
import Conjectures.Goldbach.LocalLegendreCofactorWeights

noncomputable section
open Finset Real Filter Classical
namespace LocalLegendre.RotatedFactors
open FactorTracks IntervalSieve

def covered (n a h : ℕ) (D : ℝ) :=
  (cofactors n).biUnion (fun k => (points a h k D).image (fun v => k*v.1*v.2))

private theorem finite_sum {n a h : ℕ} {D U : ℝ} (np : 0<n) (dp : 0≤D) (up : 0<U)
    (lo : n^2≤a) (len : h≤2*n) :
    let K := cofactors n
    ((covered n a h D).card:ℝ) ≤ (U+10+D^2*sqrt (limit n)/n)*K.card+
      (36*h/U)*(∑k∈K,1/(k:ℝ))+(4*D^2*h/(n*U))*(∑k∈K,1/sqrt k) := by
  intro K
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have lb : 1≤limit n := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)
  let cols := fun k => (points a h k D).image (fun v => k*v.1*v.2)
  have term (k : ℕ) (hk : k∈K) : ((cols k).card:ℝ) ≤ U+10+D^2*sqrt (limit n)/n+
      36*h/U*(1/(k:ℝ))+(4*D^2*h/(n*U))*(1/sqrt k) := by
    have kp := cofactor_pos hk
    have kr : (0:ℝ)<k := by exact_mod_cast kp
    have kmax : (k:ℝ)≤limit n := by
      rcases mem_insert.mp hk with eqn|mem
      · simpa [eqn] using lb
      · exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp mem).1).trans (Nat.floor_le (zero_le_one.trans lb))
    have s := Real.sqrt_pos.mpr kr
    have cross : D^2*sqrt k/n*(4*h/(k*U))=(4*D^2*h/(n*U))*(1/sqrt k) := by
      field_simp [s.ne',kr.ne',nr.ne',up.ne']
      nlinarith only [congrArg (fun t : ℝ => 4*D^2*(h:ℝ)*t) (Real.sq_sqrt kr.le)]
    have large := local_cap np kp dp up lo len
    have mx := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt kmax) (sq_nonneg D)) nr.le
    have card : (cols k).card≤(points a h k D).card := card_image_le
    apply (Nat.cast_le.mpr card).trans (large.trans ?_)
    calc _ = U+10+D^2*sqrt k/n+36*h/U*(1/(k:ℝ))+D^2*sqrt k/n*(4*h/(k*U)) := by ring
         _ ≤ _ := by rw [cross]; linarith only [mx]
  have cap : ((covered n a h D).card:ℝ)≤∑k∈K,((cols k).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=K) (t:=cols))
  have sum := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at sum
  exact cap.trans (sum.trans_eq (by ring))

/-- A uniform bound for the removed values after rotating the factor pair
coordinates. Only the cofactor sum uses primality. -/
theorem scaled_loss : ∃ C : ℝ, 1≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ, ∀ D U : ℝ,
    n^2≤a → h≤2*n → 0≤D → 0<U →
    let x := (n:ℝ)+1
    let L := limit n
    ((covered n a h D).card:ℝ)*log x ≤
      C*((U+10)*L+2*D^2+8*D^2*h/(L*U))+
      (36*h/U)*(1+log x)*log x := by
  obtain ⟨C,c1,H⟩ := cofactor_weights
  refine ⟨C,c1,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n bounds hn
  intro a h D U lo len dp up x L
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have xp : 0<x := by dsimp [x]; positivity
  have xl : 1≤x := by dsimp [x]; linarith
  have lp := log_nonneg xl
  have limitp : 0<L := Real.rpow_pos_of_pos xp _
  have Cp : 0<C := by linarith
  let K := cofactors n
  obtain ⟨invroot,count,recip⟩ := bounds
  change (∑k∈K,1/sqrt k)*log x≤C*x^(1/3:ℝ) at invroot
  change (K.card:ℝ)*log x≤C*L at count
  change (∑k∈K,1/(k:ℝ))≤1+log x at recip
  have root : sqrt L=x^(1/3:ℝ) := by
    change sqrt (x^(2/3:ℝ))=x^(1/3:ℝ)
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul xp.le]; norm_num
  have cube : L*sqrt L=x := by rw [root]; change x^(2/3:ℝ)*x^(1/3:ℝ)=x; rw [←Real.rpow_add xp]; norm_num
  have nx : x≤2*n := by dsimp only [x]; linarith only [show (1:ℝ)≤n by exact_mod_cast hn]
  have ratio : L*sqrt L/n≤2 := (div_le_iff₀ nr).mpr (by rw [cube]; linarith)
  have smaller : sqrt L/n≤2/L := by
    apply (div_le_div_iff₀ nr limitp).mpr
    linarith only [cube,nx]
  have two : (D^2*sqrt L/n)*(C*L)≤C*(2*D^2) := by
    calc _ = (C*D^2)*(L*sqrt L/n) := by ring
         _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ratio (mul_nonneg Cp.le (sq_nonneg D))]
  have four : (4*D^2*h/(n*U))*(C*sqrt L)≤C*(8*D^2*h/(L*U)) := by
    calc _ = (4*D^2*h*C/U)*(sqrt L/n) := by ring
         _ ≤ (4*D^2*h*C/U)*(2/L) := mul_le_mul_of_nonneg_left smaller (by positivity)
         _ = _ := by ring
  have total := mul_le_mul_of_nonneg_right (finite_sum (n:=n) hn dp up lo len) lp
  change ((covered n a h D).card:ℝ)*log x≤
    ((U+10+D^2*sqrt L/n)*K.card+(36*h/U)*(∑k∈K,1/(k:ℝ))+(4*D^2*h/(n*U))*(∑k∈K,1/sqrt k))*log x at total
  have first := mul_le_mul_of_nonneg_left count (show 0≤U+10+D^2*sqrt L/n by positivity)
  have mid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left recip (show 0≤36*(h:ℝ)/U by positivity)) lp
  rw [←root] at invroot
  have last := mul_le_mul_of_nonneg_left invroot (show 0≤4*D^2*h/(n*U) by positivity)
  linarith only [total,first,mid,last,two,four]

end LocalLegendre.RotatedFactors
