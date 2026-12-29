import RunAbashiriLocal
noncomputable section
namespace LocalLegendre.RunAbashiri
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

open RunSaroma (fluct centered meanLine raw inner rightEnd leftEnd floorLoss discrepancy jump interior)


def drift (n d a b i : ℕ) :=
  floorLoss a b i-floorLoss a b (i+d)-d*(second n a b (i+d)-length a b (i+d))

def unitCost (n d : ℕ) := (n:ℝ)^2*d*(log n)^2

theorem endCap (g : Frame n F M a b) (y : (d:ℝ)*M*log n≤ n)
    (s : S⊆band n F) (r : S.card≤ d) (f : ℕ → ℕ) :
    |∑i∈S,fluct n d (f i)*raw n a b i|≤ unitCost n d := by
  have h := sum_le_sum (fun i l => cap g (s l) d (f i))
  rw [sum_const,nsmul_eq_mul] at h
  apply le_trans (abs_sum_le_sum_abs _ _) (h.trans _)
  have z : (d:ℝ)*M≤ n := by
    linarith only [y,mul_le_mul_of_nonneg_left g.tall (by positivity : (0:ℝ)≤ d*(M:ℝ))]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) (by positivity))
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0≤(n:ℝ)*d*(log n)^2)]

theorem bound (g : Frame n F M a b) (y : (d:ℝ)*M*log n≤ n) (h : i∈inner n F d) :
    |drift n d a b i|≤3*(n:ℝ) := by
  have v (m : ℕ) (j : m∈band n F) : |floorLoss a b m|≤(n:ℝ) :=
    RunYakushidake.floorCost (mem_Ioc.mp j).2 ((Nat.zero_le _).trans_lt (mem_Ioc.mp j).1)
  obtain ⟨u,t⟩ := interior h
  have x := mul_le_mul_of_nonneg_left (secondCap g t).2.2 (Nat.cast_nonneg (α:=ℝ) d)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),←abs_mul,abs_of_nonneg
    (Nat.cast_nonneg (α:=ℝ) d)] at x
  rw [drift,abs_le]
  obtain ⟨i₁,i₂⟩ := abs_le.mp (v _ u)
  obtain ⟨j₁,j₂⟩ := abs_le.mp (v _ t)
  obtain ⟨k₁,k₂⟩ := abs_le.mp x
  constructor <;> linarith only [i₁,i₂,j₁,j₂,k₁,k₂,y]

theorem total (g : Frame n F M a b) (y : (d:ℝ)*M*log n≤ n) :
    |∑i∈inner n F d,fluct n d i*drift n d a b i|≤3*unitCost n d := by
  have l (i) (j : i∈inner n F d) :
      |fluct n d i*drift n d a b i|≤(d:ℝ)*log n*(3*n) := by
    rw [abs_mul]
    exact mul_le_mul (firstCap g.tall _ _) (bound g y j) (abs_nonneg _) (by positivity)
  have h := sum_le_sum l
  rw [sum_const,nsmul_eq_mul] at h
  have v := card_le_card (show inner n F d⊆Ioc (n/F) n from filter_subset _ _)
  rw [Nat.card_Ioc] at v
  have t := v.trans (Nat.sub_le n _)
  apply le_trans (abs_sum_le_sum_abs _ _) (h.trans _)
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (by positivity))
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left g.tall (by positivity : 0≤(n:ℝ)^2*d*log n)]

#print axioms endCap
#print axioms bound
#print axioms total
end LocalLegendre.RunAbashiri
