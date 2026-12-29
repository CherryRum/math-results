import RunTakaozanResult
noncomputable section
namespace LocalLegendre.RunNantaisan
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length)

open RunTakaozan (pad sumPairs)


open RunTakaozan (pool cross)
variable {m₁ : ℕ}


def composites (a b : ℕ) := (Ioc a b).filter fun m => ¬m.Prime ∧ 1< m
def central (n F a b : ℕ) := (composites a b).filter
  (fun m => m.minFac∈pool n F ∧ (m/m.minFac).Prime)
def column (a b p : ℕ) := (Ioc (a/p) (b/p)).filter Nat.Prime
def unit (m : ℕ) := (m.minFac:ℝ)/m
def total (S : Finset ℕ) := ∑m∈S,unit m
def amount (a b : ℕ) := total (composites a b)

theorem least (j : p.Prime) (k : q.Prime) (l : p≤ q) : (p*q).minFac=p := by
  have m : 1< p*q := by nlinarith only [j.two_le,k.two_le]
  have r := Nat.minFac_prime m.ne'
  apply le_antisymm (Nat.minFac_le_of_dvd j.two_le (Nat.dvd_mul_right _ _))
  rcases r.dvd_mul.mp (Nat.minFac_dvd _) with a|a
  · exact (j.minFac_eq.ge.trans (Nat.minFac_le_of_dvd r.two_le a) : p≤(p*q).minFac)
  exact l.trans (k.minFac_eq.ge.trans (Nat.minFac_le_of_dvd r.two_le a) : q≤(p*q).minFac)

theorem inside (j : p.Prime) : q∈column a b p ↔ a< p*q ∧ p*q≤ b ∧ q.Prime := by
  rw [column,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul j.pos,Nat.le_div_iff_mul_le j.pos,mul_comm q p]
  tauto

theorem product (e : n^2≤ a) (u : p∈pool n F) (v : q∈column a b p) :
    p*q∈central n F a b ∧ (p*q).minFac=p := by
  obtain ⟨i,j⟩ := mem_filter.mp u
  obtain ⟨r,t,k⟩ := (inside j).mp v
  have l := (mem_Ioc.mp i).2
  have x : p≤ q := by
    by_contra! y
    have c := Nat.mul_le_mul l (y.le.trans l)
    nlinarith only [c,r,e]
  have h := least j k x
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨r,t⟩,Nat.not_prime_mul j.ne_one k.ne_one,
    by nlinarith only [j.two_le,k.two_le]⟩,?_⟩,h⟩
  rw [h,Nat.mul_div_cancel_left _ j.pos]
  exact ⟨u,k⟩

theorem inverse (v : m∈central n F a b) :
    m.minFac∈pool n F ∧ m/m.minFac∈column a b m.minFac ∧ m.minFac*(m/m.minFac)=m := by
  obtain ⟨j,l,r⟩ := mem_filter.mp v
  have e := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  refine ⟨l,?_,e⟩
  rw [inside (mem_filter.mp l).2,e]
  exact ⟨(mem_Ioc.mp (mem_filter.mp j).1).1,(mem_Ioc.mp (mem_filter.mp j).1).2,r⟩

#print axioms least
#print axioms inside
#print axioms product
#print axioms inverse
end LocalLegendre.RunNantaisan
