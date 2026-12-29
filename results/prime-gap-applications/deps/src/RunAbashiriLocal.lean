import RunSaromaResult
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


structure Frame (n F M a b : ℕ) : Prop where
  tall : 1≤ log n
  order : a≤ b
  narrow : ∀i∈band n F,b/i≤ a/i+M

theorem frame (y : 1≤ log n) (g : Fits n F K w a b) :
    Frame n F (scale F K*w) a b :=
  ⟨y,g.order,fun _ h => RunYakushidake.quotient g h⟩

theorem crude (J K : ℕ) : 0≤ count J K ∧ count J K≤((K-J:ℕ):ℝ) := by
  have t := card_le_card (filter_subset Nat.Prime (Ioc J K))
  rw [Nat.card_Ioc] at t
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr t⟩

theorem firstCap (h : 1≤ log n) (d i : ℕ) : |fluct n d i|≤ d*log n := by
  obtain ⟨a,b⟩ := crude (i-d) i
  have c := b.trans (Nat.cast_le.mpr (show i-(i-d)≤ d by omega))
  have l := log_natCast_nonneg n
  rw [fluct,RunYakushidake.first,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right c l,mul_nonneg a l,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d),Nat.cast_nonneg (α:=ℝ) d]

theorem secondCap (g : Frame n F M a b) (h : i∈band n F) :
    0≤ second n a b i ∧ second n a b i≤M*log n ∧
    |second n a b i-length a b i|≤M*log n := by
  obtain ⟨x,y⟩ := crude (a/i) (b/i)
  have v : a/i≤ b/i := Nat.div_le_div_right g.order
  have t : ((b/i-a/i:ℕ):ℝ)≤M := by
    have := g.narrow i h
    exact_mod_cast (show b/i-a/i≤M by omega)
  have q := log_natCast_nonneg n
  have m := mul_le_mul_of_nonneg_right (y.trans t) q
  have z := mul_nonneg x q
  refine ⟨z,m,?_⟩
  rw [abs_le,RunYakushidake.length,←Nat.cast_sub v,RunYakushidake.second]
  constructor <;> linarith only [m,z,t,
    Nat.cast_nonneg (α:=ℝ) (b/i-a/i),mul_le_mul_of_nonneg_left g.tall (Nat.cast_nonneg (α:=ℝ) M)]

theorem cap (g : Frame n F M a b) (h : i∈band n F) (d j : ℕ) :
    |fluct n d j*raw n a b i|≤(n:ℝ)*d*M*(log n)^2 := by
  obtain ⟨l,u,_⟩ := secondCap g h
  rw [raw,abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) l)]
  refine le_trans (mul_le_mul (firstCap g.tall d j) (mul_le_mul
    (Nat.cast_le.mpr (mem_Ioc.mp h).2) u l (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) l) (by positivity)) ?_
  exact le_of_eq (by ring)

#print axioms frame
#print axioms crude
#print axioms firstCap
#print axioms secondCap
#print axioms cap
end LocalLegendre.RunAbashiri
