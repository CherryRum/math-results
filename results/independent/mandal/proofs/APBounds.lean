import AnalyticNumberTheory.SieveMethods.BrunTitchmarshFull
import Mathlib.NumberTheory.LSeries.WeakPNT
open AnalyticNumberTheory.SieveMethods AnalyticNumberTheory.PrimeDistribution
open Nat Finset Filter Real
open scoped Topology

noncomputable section
namespace Mandal
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {X m a r N : ℕ}

def scale (X : ℕ) : ℝ := X / Real.log X

def primesAP (X m a : ℕ) := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ a [MOD m])

lemma asPi (X m a : ℕ) : ((primesAP X m a).card : ℝ) = piAP X m a := by
  simp [primesAP,piAP,primeCountingAP]

lemma scale_pos (h : 1 < X) : 0 < scale X :=
  div_pos (by positivity) (Real.log_pos (by exact_mod_cast h))

lemma fixedAP (hm : 0 < m) (ha : a.Coprime m) :
    Tendsto (fun X : ℕ => ((primesAP X m a).card:ℝ)*Real.log X/X) atTop (𝓝 (m.totient:ℝ)⁻¹) := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have e (X : ℕ) : Ioc 0 X = Icc 1 X := by ext i;simp;omega
  simpa only [Function.comp_def,Nat.floor_natCast,e,primesAP] using h

lemma lower : ∀ᶠ X : ℕ in atTop, 49/100*scale X ≤ ((primesAP X 4 1).card : ℝ) := by
  have h := fixedAP (m := 4) (a := 1) (by decide) (by decide)
  have u : (49:ℝ)/100 < ((4:ℕ).totient:ℝ)⁻¹ := by rw [show (4:ℕ).totient = 2 by decide];norm_num
  filter_upwards [h.eventually (lt_mem_nhds u),eventually_gt_atTop 1] with X hX hx
  have xp : (1:ℝ) < X := by exact_mod_cast hx
  unfold scale
  rw [←mul_div_assoc,div_le_iff₀ (Real.log_pos xp)]
  exact ((lt_div_iff₀ (by linarith : 0 < (X:ℝ))).mp hX).le

def SmallAP (X : ℕ) := ∀ m : ℕ, 0 < m → m ≤ 4*1024^2 → ∀ a : ℕ, a.Coprime m →
    ((primesAP X m a).card : ℝ) ≤ 102/100*scale X/m.totient

lemma smallAP_eventually : ∀ᶠ X : ℕ in atTop, SmallAP X := by
  have h : ∀ᶠ X : ℕ in atTop, ∀ m ∈ Icc 1 (4*1024^2), ∀ a ∈ range m, a.Coprime m →
      ((primesAP X m a).card:ℝ) ≤ 102/100*scale X/m.totient := by
    rw [eventually_all_finset]
    intro m j
    rw [eventually_all_finset]
    intro a _
    by_cases c : a.Coprime m
    · have mp : 0 < m := (mem_Icc.mp j).1
      have t : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr mp
      have u : (m.totient:ℝ)⁻¹ < 102/100/m.totient := by
        rw [←one_div];exact div_lt_div_of_pos_right (by norm_num) t
      filter_upwards [(fixedAP mp c).eventually (gt_mem_nhds u),eventually_gt_atTop 1]
        with X v hx _
      have xp : (1:ℝ) < X := by exact_mod_cast hx
      have lp := Real.log_pos xp
      have b := (div_lt_iff₀ (show (0:ℝ) < X by linarith)).mp v
      unfold scale
      rw [←mul_div_assoc,div_right_comm,le_div_iff₀ lp]
      apply b.le.trans
      exact le_of_eq (by ring)
    exact Eventually.of_forall fun _ d => (c d).elim
  filter_upwards [h] with X u m mp ms a ha
  have e : primesAP X m a = primesAP X m (a%m) := by
    ext p; unfold primesAP;rw [mem_filter,mem_filter];simp only [Nat.ModEq,mod_mod]
  rw [e]
  exact u m (mem_Icc.mpr ⟨mp,ms⟩) _ (mem_range.mpr (Nat.mod_lt _ mp))
    ((Nat.mod_modEq a m).gcd_eq.trans ha)

lemma bt (hx : 1 < X) (hm : 0 < m) (h : m^2 ≤ X) (a : ℕ) :
    ((primesAP X m a).card:ℝ) ≤ 4 * scale X / m.totient := by
  have mx : m < X := by nlinarith
  have xp : (1:ℝ) < X := by exact_mod_cast hx
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have tp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have y : (m:ℝ) < X := by exact_mod_cast mx
  have z := brun_titchmarsh_two (a:=a) (x:=0) le_rfl hm y
  rw [zero_add,show piAP 0 m a = 0 by simp [piAP,primeCountingAP],sub_zero] at z
  rw [asPi]
  apply z.trans
  have lp := Real.log_pos xp
  have v : 2*Real.log m ≤ Real.log X := by
    have u := Real.log_le_log (show 0 < (m:ℝ)^2 by positivity)
      (show (m:ℝ)^2 ≤ X by exact_mod_cast h)
    simpa only [Real.log_pow,cast_ofNat] using u
  rw [Real.log_div (by linarith) mp.ne']
  unfold scale
  have hp : 0 < Real.log X - Real.log m := by linarith
  rw [←mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ 2*(X:ℝ)*m.totient by positivity)]


lemma discard (h : 4000^2 ≤ X) :
    ((primesAP (X/1000) 4 1).card : ℝ) ≤ 1/500 * scale X := by
  have u : (4000:ℝ)^2 ≤ X := by exact_mod_cast h
  have xp : (1:ℝ) < X := by linarith
  have z := brun_titchmarsh_two (a:=1) (q:=4) (x:=0) (y:=(X:ℝ)/1000)
    le_rfl (by decide) (by norm_num;linarith)
  rw [zero_add,show piAP 0 4 1 = 0 by simp [piAP,primeCountingAP],sub_zero,
    show Nat.totient 4 = 2 by decide,Nat.cast_ofNat,Nat.cast_ofNat,
    show (X:ℝ)/1000/4 = X/4000 by ring] at z
  have eq : ⌊(X:ℝ)/1000⌋₊ = X/1000 := by
    rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num,Nat.floor_div_natCast,Nat.floor_natCast]
  have e : piAP ((X:ℝ)/1000) 4 1 = ((primesAP (X/1000) 4 1).card : ℝ) := by
    unfold piAP primeCountingAP
    rw [eq];rfl
  rw [←e]
  apply z.trans
  have v : 2*Real.log 4000 ≤ Real.log X := by
    have a := Real.log_le_log (by norm_num) u
    rw [Real.log_pow,Nat.cast_ofNat] at a
    exact a
  have lp := Real.log_pos xp
  rw [Real.log_div (by linarith) (by norm_num)]
  have hp : 0 < Real.log X - Real.log 4000 := by linarith
  unfold scale
  rw [←mul_div_assoc (1/500:ℝ),div_le_div_iff₀ (by positivity) lp]
  nlinarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (X:ℝ) by positivity)]

end Mandal
