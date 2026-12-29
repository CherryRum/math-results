import RunYakushidakeResult
noncomputable section
namespace LocalLegendre.RunTakaozan
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length mass)


def pool (n F : ℕ) := (band n F).filter Nat.Prime
def back (d i : ℕ) := (Ioc (i-d) i).filter Nat.Prime
def cross (n a b p : ℕ) := (p:ℝ)*count (a/p) (b/p)*(log n)^2
def sumPairs (n F a b : ℕ) := ∑p∈pool n F,cross n a b p
def spine (n F d p : ℕ) := (band n F).filter (fun i => p∈back d i)
def slide (n F d a b p : ℕ) := ∑i∈spine n F d p,cross n a b i

theorem inclusion (f : 0<F) (t : 2*F*d≤ n) (j : i∈band n F) :
    back d i⊆pool n (2*F) := by
  intro p u
  obtain ⟨y,h⟩ := mem_filter.mp u
  obtain ⟨r,s⟩ := mem_Ioc.mp y
  obtain ⟨l,k⟩ := mem_Ioc.mp j
  have a := (Nat.div_lt_iff_lt_mul f).mp l
  have b : i< p+d := by omega
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_,s.trans k⟩,h⟩
  linarith only [a,t,Nat.mul_lt_mul_of_pos_right b f]

theorem identity (f : 0<F) (t : 2*F*d≤ n) (a b : ℕ) :
    (∑p∈pool n (2*F),slide n F d a b p)=mass n F d a b := by
  unfold slide spine
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i u
  rw [←sum_filter,show ((pool n (2*F)).filter fun p => p∈back d i)=back d i by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h => inclusion f t u h))]
  rw [sum_const,nsmul_eq_mul]
  unfold cross first second count back
  ring

theorem span (n F d p : ℕ) :
    spine n F d p⊆Finset.Ico p (p+d) := by
  intro i j
  obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp j).2).1
  exact mem_Ico.mpr ⟨b,by omega⟩

theorem full (m : p∈pool n F) (t : p+d≤ n) :
    spine n F d p=Finset.Ico p (p+d) := by
  apply Subset.antisymm (span _ _ _ _)
  intro i j
  obtain ⟨r,s⟩ := mem_Ico.mp j
  obtain ⟨x,h⟩ := mem_filter.mp m
  have b := (mem_Ioc.mp x).1
  have l := h.pos
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨b.trans_le r,by omega⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,r⟩,h⟩⟩

#print axioms inclusion
#print axioms identity
#print axioms span
#print axioms full
end LocalLegendre.RunTakaozan
