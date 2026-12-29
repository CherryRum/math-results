import RunAinodakeEndpoints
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


def Spaced (S : Finset ℕ) (A : ℕ → ℕ) (Y : ℝ) :=
  ∀i∈S,∀j∈S,i≠j → A i+step Y≤A j ∨ A j+step Y≤A i

theorem apart (h : i%m=j%m) (l : i< j) : i+m≤ j := by
  have k := Nat.mod_add_div i m
  have v := Nat.mod_add_div j m
  have y : i/m< j/m := by
    by_contra! e
    have := Nat.mul_le_mul_left m e
    omega
  have z := Nat.mul_le_mul_left m (show i/m+1≤ j/m from y)
  rw [Nat.mul_add,Nat.mul_one] at z
  omega

theorem fiber (Y : ℝ) (i : Set.InjOn A S) (d : ℕ) :
    Spaced (S.filter fun j => A j%step Y=d) A Y := by
  intro a j b k h
  obtain ⟨p,u⟩ := mem_filter.mp j
  obtain ⟨q,v⟩ := mem_filter.mp k
  have t : A a≠A b := fun e => h (i p q e)
  rcases lt_or_gt_of_ne t with e|e
  · exact Or.inl (apart (u.trans v.symm) e)
  exact Or.inr (apart (v.trans u.symm) e)

theorem cardinal (f : Size N Y) (a : ∀i∈S,Place N Y (R i) (A i) (x i))
    (g : Spaced S A Y) : (S.card:ℝ)≤ scale N Y := by
  let I i := Ico (A i) (A i+step Y)
  have q : (S:Set ℕ).PairwiseDisjoint I := by
    intro i u j v e
    apply disjoint_left.mpr
    intro t a c
    obtain ⟨w,y⟩ := mem_Ico.mp a
    obtain ⟨z,d⟩ := mem_Ico.mp c
    rcases g i u j v e with r|r <;> omega
  have j : S.biUnion I⊆range ((2*N)^2+step Y) := by
    intro t b
    obtain ⟨i,u,z⟩ := mem_biUnion.mp b
    have o := (extent (a i u).row (a i u).endpt).1
    have c := (mem_Ico.mp z).2
    exact mem_range.mpr (by omega)
  have t := card_le_card j
  rw [card_biUnion q,card_range] at t
  have d (i) : (I i).card = step Y := by simp [I]
  simp only [d,sum_const,nsmul_eq_mul] at t
  have w : (S.card:ℝ)*step Y≤(2*(N:ℝ))^2+step Y := by exact_mod_cast t
  obtain ⟨_,y,_,l,h⟩ := fit f
  have p : (8:ℝ)≤N := by exact_mod_cast f.start
  rw [scale,le_div_iff₀ y]
  nlinarith only [p,f.high,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) S.card),h,w]

#print axioms apart
#print axioms fiber
#print axioms cardinal
end LocalLegendre.RunAinodake
