import Conjectures.Goldbach.LocalLegendreDilationHyperbolaPanel

/-! Use the same physical factor band W < u ≤ 2W for every modulus d.
Rounding the top of the rescaled band adds at most one lattice column. -/
noncomputable section
open Finset Real
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

def fixedPoints (A B d e W : ℕ) := points A B d e (W/d) (2*W/d)

theorem mem_fixed {A B d e W t s : ℕ} (dp : 0<d) (ep : 0<e) (tp : 0<t) :
    (⟨t,s⟩ : Σ _ : ℕ, ℕ)∈fixedPoints A B d e W ↔
    W<d*t ∧ d*t≤2*W ∧ A<(d*t)*(e*s) ∧ (d*t)*(e*s)≤B := by
  rw [fixedPoints,mem_points dp ep tp,Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp,Nat.mul_comm t d]

private theorem column {A B g t : ℕ} (ab : A≤B) (gp : 0<g) (tp : 0<t) :
    ((Ioc (A/(g*t)) (B/(g*t))).card:ℝ)≤((B:ℝ)-A)/(g*t)+1 := by
  have mp : 0<g*t := by positivity
  have mr : 0<(g:ℝ)*t := by positivity
  have l : (A:ℝ)<((A/(g*t):ℕ)+1:ℝ)*((g:ℝ)*t) := by
    exact_mod_cast (by simpa only [Nat.mul_comm (g*t)] using Nat.lt_mul_div_succ A mp)
  have u : ((B/(g*t):ℕ):ℝ)*((g:ℝ)*t)≤B := by exact_mod_cast Nat.div_mul_le_self B (g*t)
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right ab),
    show ((B:ℝ)-A)/(g*t)+1=((B:ℝ)-A+g*t)/(g*t) by field_simp]
  apply (le_div_iff₀ mr).mpr
  linarith only [l,u]

theorem fixed_density_wide {A B d e W : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (dw : d≤W)
    (fit : (d*e)^5*(W/d)^9≤A^5) :
    |((fixedPoints A B d e W).card:ℝ)-((B:ℝ)-A)/(d*e)*log 2| ≤
      1400*((B:ℝ)/(d*e))^(1/3:ℝ)+2*(((B:ℝ)-A)/(d*e))/(W/d:ℕ)+1 := by
  let D := W/d
  have Dp : 0<D := Nat.div_pos dw dp
  let v : ℝ := ((B:ℝ)-A)/((d:ℝ)*e)
  have vp : 0≤v := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ab)) (by positivity)
  let err : ℝ := 1400*((B:ℝ)/((d:ℝ)*e))^(1/3:ℝ)
  have kernel := dyadic_density_wide dp ep ab Dp fit
  change |((points A B d e D (2*D)).card:ℝ)-v*log 2|≤err+v/D at kernel
  change |((points A B d e D (2*W/d)).card:ℝ)-v*log 2|≤err+2*v/D+1
  have lo := Nat.div_mul_le_self W d
  have up := Nat.lt_mul_div_succ W dp
  change D*d≤W at lo
  change W<d*(D+1) at up
  have bot : 2*D≤2*W/d := (Nat.le_div_iff_mul_le dp).mpr (by nlinarith only [lo])
  have top : 2*W/d<2*D+2 := (Nat.div_lt_iff_lt_mul dp).mpr (by nlinarith only [up])
  have pos : 0≤v/(D:ℝ) := by positivity
  obtain even|odd : 2*W/d=2*D ∨ 2*W/d=2*D+1 := by omega
  · rw [even]; exact kernel.trans (by linarith only [pos,show 2*v/(D:ℝ)=2*(v/D) by ring])
  · rw [odd]
    let t := 2*D+1
    let c := (Ioc (A/(d*e*t)) (B/(d*e*t))).card
    have expand : (points A B d e D (2*D+1)).card=(points A B d e D (2*D)).card+c := by
      simp only [points,card_sigma,sum_Ioc_succ_top (by omega : D≤2*D),c,t]
    have cc := column ab (Nat.mul_pos dp ep) (show 0<t by dsimp [t]; omega)
    change (c:ℝ)≤_ at cc
    have de : ((B:ℝ)-A)/(((d*e:ℕ):ℝ)*t)=v/(t:ℝ) := by dsimp [v]; push_cast; ring
    rw [de] at cc
    have dt : (D:ℝ)≤t := by exact_mod_cast (show D≤t by dsimp [t]; omega)
    have bound := cc.trans (add_le_add (div_le_div_of_nonneg_left vp (Nat.cast_pos.mpr Dp) dt) (le_refl 1))
    rw [expand,Nat.cast_add,show ((points A B d e D (2*D)).card:ℝ)+c-v*log 2=
      (((points A B d e D (2*D)).card:ℝ)-v*log 2)+c by ring]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c)]
    linarith only [kernel,bound,show 2*v/(D:ℝ)=2*(v/D) by ring]

theorem fixed_density {A B d e W : ℕ} (dp : 0<d) (ep : 0<e) (ab : A≤B) (dw : d≤W)
    (fit : d*e*(W/d)^2≤A) :
    |((fixedPoints A B d e W).card:ℝ)-((B:ℝ)-A)/(d*e)*log 2| ≤
      1400*((B:ℝ)/(d*e))^(1/3:ℝ)+2*(((B:ℝ)-A)/(d*e))/(W/d:ℕ)+1 := by
  exact fixed_density_wide dp ep ab dw (wide_fit_of_square (Nat.div_pos dw dp) fit)

/-- In the square row, the lower-end condition is automatic for e ≤ d,
with arbitrary W ≤ N and d ≤ W. -/
theorem square_panel {N W d e : ℕ} (ep : 0<e) (ed : e≤d) (dw : d≤W) (wn : W≤N) :
    |((fixedPoints (N^2) (N^2+2*N) d e W).card:ℝ)-2*(N:ℝ)/(d*e)*log 2| ≤
      1400*((N^2+2*(N:ℝ))/(d*e))^(1/3:ℝ)+4*(N:ℝ)/(d*e)/(W/d:ℕ)+1 := by
  have dp := ep.trans_le ed
  have fit : d*e*(W/d)^2≤N^2 := by
    have uv := (Nat.div_mul_le_self W d).trans wn
    have h := Nat.pow_le_pow_left uv 2
    calc d*e*(W/d)^2 ≤ d*d*(W/d)^2 := by gcongr
         _ = ((W/d)*d)^2 := by ring
         _ ≤ _ := h
  have est := fixed_density dp ep (Nat.le_add_right (N^2) (2*N)) dw fit
  push_cast at est
  rw [show (N:ℝ)^2+2*N-N^2=2*N by ring] at est
  exact est.trans_eq (by ring)

theorem square_panel_wide {N W d e : ℕ} (dp : 0<d) (ep : 0<e) (en : e^5≤N) (dw : d≤W) (wn : W≤N) :
    |((fixedPoints (N^2) (N^2+2*N) d e W).card:ℝ)-2*(N:ℝ)/(d*e)*log 2| ≤
      1400*((N^2+2*(N:ℝ))/(d*e))^(1/3:ℝ)+4*(N:ℝ)/(d*e)/(W/d:ℕ)+1 := by
  let D := W/d
  have base := (Nat.div_mul_le_self W d).trans wn
  have fit : (d*e)^5*D^9≤(N^2)^5 := by
    rw [mul_pow]
    calc d^5*e^5*D^9 ≤ d^9*e^5*D^9 := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right dp (by decide : 5≤9)))
         _ = e^5*(D*d)^9 := by ring
         _ ≤ N*N^9 := Nat.mul_le_mul en (Nat.pow_le_pow_left base 9)
         _ = _ := by ring
  have est := fixed_density_wide dp ep (Nat.le_add_right (N^2) (2*N)) dw fit
  push_cast at est
  rw [show (N:ℝ)^2+2*N-N^2=2*N by ring] at est
  exact est.trans_eq (by ring)

#print axioms square_panel_wide
#print axioms fixed_density
#print axioms square_panel
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
