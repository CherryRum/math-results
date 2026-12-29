import RunAinodakeScale
noncomputable section
namespace LocalLegendre.RunAinodake
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)


structure Place (N : ℕ) (Y : ℝ) (r J : ℕ) (u : ℝ) : Prop where
  row : r∈Ico N (2*N)
  endpt : Segment r J J
  reach : u∈Set.Icc (cut J-2*rad N Y) (cut J+2*rad N Y)

theorem place (f : Size N Y) (a : Place N Y r J u) : localAt N r u := by
  obtain ⟨i,j⟩ := mem_Ico.mp a.row
  obtain ⟨l,_,v,_⟩ := frame (fit f).1 i j a.endpt
  have y := (bounds f).2.2.2.2
  exact ⟨by linarith only [l,a.reach.1,y],by linarith only [v,a.reach.2,y]⟩

theorem outer (f : Size N Y) (a : Place N Y r J u)
    (b : Place N Y s K v) : exp (v-u) ≤ 8 := by
  have n : (4:ℝ) ≤ N := by linarith only [show (8:ℝ)≤N by exact_mod_cast f.start]
  have t : (0:ℝ)<N := by linarith
  have z : 2*pad N ≤ 1/2 := by
    rw [pad,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have e := (mem_Ico.mp a.row).1
  have y := (mem_Ico.mp b.row).2
  have hr : 0 < r := by have := f.start;omega
  have k := log_le_log (Nat.cast_pos.mpr (by omega : 0 < s+1))
    (Nat.cast_le.mpr (show s+1 ≤ 2*r by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at k
  rw [← exp_log (by norm_num : (0:ℝ)<8),exp_le_exp,
    show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [k,z,(place f a).1,(place f b).2,Real.log_two_gt_d9]


theorem extent (i : r∈Ico N (2*N)) (a : Segment r J J) :
    J<(2*N)^2 ∧ half J≤4*(N:ℝ)^2 := by
  have u := (mem_Ico.mp i).2
  have v := a.2.2.trans_le (Nat.pow_le_pow_left (show r+1≤2*N by omega) 2)
  have y : (J:ℝ)+1≤(2*(N:ℝ))^2 := by exact_mod_cast v
  exact ⟨v,by unfold half;linarith only [y]⟩

theorem gap (f : Size N Y) (a : Place N Y r J u)
    (b : Place N Y s K v) (l : J+step Y≤K) : rad N Y≤ v-u := by
  obtain ⟨p,y,_,i,_⟩ := fit f
  have l₁ : half J≤ half K := by unfold half;gcongr;omega
  have w := RunNami.dist _ _ _ (half_pos J) l₁ (extent b.row b.endpt).2
  change half K-half J≤4*(N:ℝ)^2*(cut K-cut J) at w
  have d : 20*Y≤4*(N:ℝ)^2*(cut K-cut J) := by
    unfold half at w
    linarith only [w,show (J:ℝ)+step Y≤K by exact_mod_cast l,i]
  have j : 5*rad N Y≤ cut K-cut J := by
    rw [rad,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [d]
  linarith only [j,a.reach.2,b.reach.1]

#print axioms place
#print axioms outer
#print axioms extent
#print axioms gap
end LocalLegendre.RunAinodake
