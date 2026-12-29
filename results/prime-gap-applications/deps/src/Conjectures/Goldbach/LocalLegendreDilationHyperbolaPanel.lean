import Conjectures.Goldbach.LocalLegendreDilationCoreEndpoints
import Conjectures.Goldbach.LocalLegendreDilationWideSawtooth

/-! Count factor pairs in a hyperbolic strip with prescribed coordinate
divisors. The fractional-part error has a cube-root saving on balanced
dyadic panels. The main term is independent of the fractional parts. -/
noncomputable section
open Finset Real AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.AnalyticTools.Summation
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

def points (A B d e L U : ℕ) :=
  (Ioc L U).sigma fun t => Ioc (A/(d*e*t)) (B/(d*e*t))

theorem mem_points {A B d e L U t s : ℕ} (dp : 0<d) (ep : 0<e) (tp : 0<t) :
    (⟨t,s⟩ : Σ _ : ℕ, ℕ)∈points A B d e L U ↔
    L<t ∧ t≤U ∧ A<(d*t)*(e*s) ∧ (d*t)*(e*s)≤B := by
  have gp : 0<d*e*t := by positivity
  simp only [points,mem_sigma,mem_Ioc,Nat.div_lt_iff_lt_mul gp,Nat.le_div_iff_mul_le gp]
  rw [show s*(d*e*t)=(d*t)*(e*s) by ring]
  tauto

private theorem saw_bound {x : ℝ} (big : 1≤x) {D L U : ℕ}
    (dp : 0<D) (dl : D≤L) (lu : L≤U) (ud : U≤2*D) (square : (D:ℝ)^9≤x^5) :
    |∑t∈Ioc L U,sawtooth (x/t)|≤700*x^(1/3:ℝ) := by
  have z : 0≤x := zero_le_one.trans big
  apply sawtooth_wide (one_le_rpow big (by norm_num)) _ dp dl lu ud square
  rw [←Real.rpow_natCast,←Real.rpow_mul z]; norm_num

/-- A finite lattice estimate for arbitrary prescribed coordinate divisors
d and e. Every counted point represents the pair (d*t,e*s). -/
theorem discrepancy_wide {A B d e D L U : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (Dpos : 0<D)
    (dl : D≤L) (lu : L≤U) (ud : U≤2*D) (fit : (d*e)^5*D^9≤A^5) :
    |((points A B d e L U).card:ℝ)-
      ((B:ℝ)-A)/(d*e)*(∑t∈Ioc L U,1/(t:ℝ))| ≤ 1400*((B:ℝ)/(d*e))^(1/3:ℝ) := by
  let g := d*e
  have gp : 0<g := Nat.mul_pos dp ep
  have gr : 0<(g:ℝ) := Nat.cast_pos.mpr gp
  let x : ℝ := (A:ℝ)/g
  let y : ℝ := (B:ℝ)/g
  have xy : x≤y := div_le_div_of_nonneg_right (by exact_mod_cast ab) gr.le
  have sq : (D:ℝ)^9≤x^5 := by
    dsimp [x]; rw [div_pow]; apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [mul_comm ((d*e)^5)] using fit : D^9*g^5≤A^5)
  have x1 : 1≤x := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by dsimp [x]; positivity)
    rw [one_pow]
    exact (one_le_pow₀ (show 1≤(D:ℝ) by exact_mod_cast Dpos) (n:=9)).trans sq
  let T := Ioc L U
  have floor (v t : ℕ) :
      ((v/(g*t):ℕ):ℝ)=(v:ℝ)/g/t-1/2-sawtooth ((v:ℝ)/g/t) := by
    have f := nat_floor_eq_sub_half_sub_sawtooth (by positivity : 0≤(v:ℝ)/g/t)
    rw [Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_natCast,Nat.div_div_eq_div_mul] at f
    exact f
  have each (t : ℕ) (_ : t∈T) : (((Ioc (A/(g*t)) (B/(g*t))).card):ℝ) =
      (y-x)*(1/(t:ℝ))+sawtooth (x/t)-sawtooth (y/t) := by
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right ab),floor,floor]
    dsimp [x,y]; ring
  have idn : ((points A B d e L U).card:ℝ)-(y-x)*(∑t∈T,1/(t:ℝ))=
      (∑t∈T,sawtooth (x/t))-(∑t∈T,sawtooth (y/t)) := by
    unfold points
    rw [card_sigma,Nat.cast_sum]
    change (∑t∈T,(((Ioc (A/(g*t)) (B/(g*t))).card):ℝ))-_=_
    rw [sum_congr rfl each,sum_sub_distrib,sum_add_distrib,←mul_sum]; ring
  have sx := saw_bound x1 Dpos dl lu ud sq
  have sy := saw_bound (x1.trans xy) Dpos dl lu ud (sq.trans (pow_le_pow_left₀ (zero_le_one.trans x1) xy 5))
  have cmp := rpow_le_rpow (zero_le_one.trans x1) xy (by norm_num : (0:ℝ)≤1/3)
  have dif : ((B:ℝ)-A)/(d*e)=y-x := by dsimp [y,x,g]; push_cast; ring
  rw [dif]
  change |((points A B d e L U).card:ℝ)-(y-x)*(∑t∈T,1/(t:ℝ))| ≤ _
  rw [idn]
  have yy : (B:ℝ)/((d:ℝ)*e)=y := by simp [y,g]
  rw [yy]
  apply (abs_sub _ _).trans
  change |∑t∈T,sawtooth (x/t)|≤_ at sx
  change |∑t∈T,sawtooth (y/t)|≤_ at sy
  linarith only [sx,sy,cmp]

theorem wide_fit_of_square {g D A : ℕ} (dp : 0<D) (fit : g*D^2≤A) : g^5*D^9≤A^5 := by
  have h := Nat.pow_le_pow_left fit 5
  rw [mul_pow,←pow_mul] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right dp (by decide : 9≤2*5))).trans h

theorem discrepancy {A B d e D L U : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (Dpos : 0<D)
    (dl : D≤L) (lu : L≤U) (ud : U≤2*D) (fit : d*e*D^2≤A) :
    |((points A B d e L U).card:ℝ)-
      ((B:ℝ)-A)/(d*e)*(∑t∈Ioc L U,1/(t:ℝ))| ≤ 1400*((B:ℝ)/(d*e))^(1/3:ℝ) := by
  exact discrepancy_wide dp ep ab Dpos dl lu ud (wide_fit_of_square Dpos fit)

private theorem harmonic_log {L U : ℕ} (lp : 0<L) (lu : L≤U) :
    let h := ∑t∈Ioc L U,1/(t:ℝ)
    h ≤ log (U:ℝ)-log L ∧ log (U:ℝ)-log L ≤ h+1/L-1/U := by
  dsimp only
  induction U,lu using Nat.le_induction with
  | base => simp
  | succ u lu ih =>
    have ur : 0<(u:ℝ) := Nat.cast_pos.mpr (lp.trans_le lu)
    have arg : 0<((u:ℝ)+1)/u := by positivity
    have a := one_sub_inv_le_log_of_pos arg
    have b := log_le_sub_one_of_pos arg
    rw [log_div (by positivity) ur.ne'] at a b
    have f : 1-(((u:ℝ)+1)/u)⁻¹=1/(u+1) := by field_simp; ring
    have f' : ((u:ℝ)+1)/u-1=1/u := by field_simp; ring
    rw [f] at a; rw [f'] at b
    rw [sum_Ioc_succ_top lu]; push_cast
    constructor <;> linarith only [ih.1,ih.2,a,b]

theorem dyadic_density_wide {A B d e D : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (Dpos : 0<D)
    (fit : (d*e)^5*D^9≤A^5) :
    |((points A B d e D (2*D)).card:ℝ)-((B:ℝ)-A)/(d*e)*log 2| ≤
      1400*((B:ℝ)/(d*e))^(1/3:ℝ)+((B:ℝ)-A)/(d*e)/D := by
  let w : ℝ := ((B:ℝ)-A)/(d*e)
  let h := ∑t∈Ioc D (2*D),1/(t:ℝ)
  have wr : 0≤w := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ab)) (by positivity)
  have lu : D≤2*D := by omega
  obtain ⟨a,b⟩ := harmonic_log Dpos lu
  have idn : log ((2*D:ℕ):ℝ)-log D=log 2 := by
    push_cast; rw [log_mul (by norm_num) (by exact_mod_cast Dpos.ne')]; ring
  rw [idn] at a b
  have near : |h-log 2|≤1/D := by
    rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith only [b,show 0≤1/((2*D:ℕ):ℝ) by positivity]
  have e1 := discrepancy_wide dp ep ab Dpos le_rfl lu le_rfl fit
  have tri := abs_sub_le ((points A B d e D (2*D)).card:ℝ) (w*h) (w*log 2)
  rw [←mul_sub,abs_mul,abs_of_nonneg wr] at tri
  exact tri.trans (add_le_add e1 ((mul_le_mul_of_nonneg_left near wr).trans_eq (by ring)))

theorem dyadic_density {A B d e D : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (Dpos : 0<D)
    (fit : d*e*D^2≤A) :
    |((points A B d e D (2*D)).card:ℝ)-((B:ℝ)-A)/(d*e)*log 2| ≤
      1400*((B:ℝ)/(d*e))^(1/3:ℝ)+((B:ℝ)-A)/(d*e)/D := by
  exact dyadic_density_wide dp ep ab Dpos (wide_fit_of_square Dpos fit)

/-- At a specified 121-bit square root, the number of integer pairs with
coordinate divisors 16 and 9 is pinned down to an explicit interval. -/
theorem sample_panel :
    let N : ℕ := 2^120
    let D : ℕ := 2^115
    |((points (N^2) (N^2+2*N) 16 9 D (2*D)).card:ℝ)-(2*(N:ℝ)/144)*log 2| ≤ (2:ℝ)^91 := by
  intro N D
  have b := dyadic_density (A:=N^2) (B:=N^2+2*N) (d:=16) (e:=9) (D:=D)
    (by decide) (by decide) (by omega) (by dsimp [D]; positivity) (by norm_num [N,D])
  push_cast at b
  rw [show (N:ℝ)^2+2*N-N^2=2*N by ring,show (16:ℝ)*9=144 by norm_num] at b
  apply b.trans
  have lim : ((N:ℝ)^2+2*N)/144≤((2:ℝ)^79)^3 := by norm_num [N]
  have pos : 0≤((N:ℝ)^2+2*N)/144 := by positivity
  have v := rpow_le_rpow pos lim (by norm_num : (0:ℝ)≤1/3)
  rw [←rpow_natCast ((2:ℝ)^79) 3,←rpow_mul (by positivity : 0≤(2:ℝ)^79)] at v
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(1/3)=1 by norm_num,rpow_one] at v
  have extra : 2*(N:ℝ)/144/D≤1 := by norm_num [N,D]
  linarith only [v,extra,show (1400:ℝ)*2^79+1≤2^91 by norm_num]

#print axioms sample_panel
#print axioms discrepancy
#print axioms dyadic_density
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
