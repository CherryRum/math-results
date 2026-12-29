import Conjectures.Goldbach.LocalLegendreDilationFixedPanel
import Conjectures.Goldbach.LocalLegendreDilationTensorSieve

/-! Upper bound for pairs of primes in a fixed band of the square row. -/
noncomputable section
open Finset Real
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

def physical (N W : ℕ) := fixedPoints (N^2) (N^2+2*N) 1 1 W

theorem first_pos {A B d e W : ℕ} {x : Lattice} (h : x∈fixedPoints A B d e W) : 0<x.1 :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_sigma.mp h).1).1

theorem mem_physical {N W u v : ℕ} : (⟨u,v⟩ : Lattice)∈physical N W ↔
    W<u ∧ u≤2*W ∧ N^2<u*v ∧ u*v≤N^2+2*N := by
  by_cases hp : 0<u
  · simpa only [physical,one_mul] using (mem_fixed (A:=N^2) (B:=N^2+2*N) (W:=W)
      (s:=v) (by decide : 0<1) (by decide : 0<1) hp)
  · exact ⟨fun h => (hp (first_pos h)).elim,fun h => (hp ((Nat.zero_le _).trans_lt h.1)).elim⟩

theorem divCount_physical {N W d e : ℕ} (dp : 0<d) (ep : 0<e) :
    divCount (physical N W) d e=(fixedPoints (N^2) (N^2+2*N) d e W).card := by
  symm
  apply card_bij (fun x _ => (⟨d*x.1,e*x.2⟩ : Lattice))
  · rintro ⟨t,s⟩ h
    exact mem_filter.mpr ⟨mem_physical.mpr ((mem_fixed dp ep (first_pos h)).mp h),
      dvd_mul_right ..,dvd_mul_right ..⟩
  · rintro ⟨t,s⟩ _ ⟨u,v⟩ _ eq
    have a : t=u := Nat.eq_of_mul_eq_mul_left dp (congrArg (fun x : Lattice => x.1) eq)
    have b : s=v := Nat.eq_of_mul_eq_mul_left ep (congrArg (fun x : Lattice => x.2) eq)
    subst u; subst v; rfl
  · rintro ⟨u,v⟩ h
    obtain ⟨hp,⟨t,ht⟩,⟨s,hs⟩⟩ := mem_filter.mp h
    change u=d*t at ht
    change v=e*s at hs
    subst u; subst v
    have m := mem_physical.mp hp
    have tp : 0<t := by
      by_contra! no
      have : t=0 := by omega
      simp [this] at m
    exact ⟨⟨t,s⟩,(mem_fixed dp ep tp).mpr m,rfl⟩

theorem prime_panel {N W z : ℕ} (z2 : 2≤z) (zw : z^2≤W) (zn : z^10≤N) (wn : W≤N) :
    ((primePairs (physical N W) z).card:ℝ) ≤
    (2*N*log 2)/(log z)^2+(z:ℝ)^4*(1400*((N:ℝ)^2+2*N)^(1/3:ℝ)+8*N/W+1) := by
  apply selberg_pair_bound _ z2 (by positivity) (by positivity)
  intro d e dp dz ep ez
  rw [divCount_physical dp ep,show 2*(N:ℝ)*log 2/(d*e)=2*N/(d*e)*log 2 by ring]
  have en : e^5≤N := (Nat.pow_le_pow_left ez 5).trans (by simpa [←pow_mul] using zn)
  have dw := dz.trans zw
  apply (square_panel_wide dp ep en dw wn).trans
  have jr := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.div_pos dw dp)
  have wp := Nat.cast_pos (α:=ℝ) |>.mpr (dp.trans_le dw)
  have unit : (1:ℝ)≤(d:ℝ)*e := by exact_mod_cast (Nat.mul_pos dp ep)
  have frac : ((N:ℝ)^2+2*N)/(d*e)≤N^2+2*N := div_le_self (by positivity) unit
  have a := Real.rpow_le_rpow (by positivity) frac (by norm_num : (0:ℝ)≤1/3)
  have ceil : W ≤ 2*(d*e)*(W/d) := by
    have up := Nat.lt_mul_div_succ W dp
    have pos := Nat.div_pos dw dp
    calc W ≤ d*(W/d+1) := up.le
         _ ≤ d*(2*(W/d)) := Nat.mul_le_mul_left _ (by omega)
         _ ≤ e*(d*(2*(W/d))) := Nat.le_mul_of_pos_left _ ep
         _ = _ := by ring
  have cmp : (W:ℝ)≤2*((d:ℝ)*e)*(W/d:ℕ) := by exact_mod_cast ceil
  have b : 4*(N:ℝ)/(d*e)/(W/d:ℕ)≤8*N/W := by
    rw [div_div,(div_le_div_iff₀ (by positivity) wp)]
    nlinarith only [mul_le_mul_of_nonneg_left cmp (show 0≤4*(N:ℝ) by positivity)]
  linarith only [a,b]

#print axioms prime_panel
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
