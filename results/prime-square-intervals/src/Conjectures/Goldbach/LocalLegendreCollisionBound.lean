module

public import Conjectures.Goldbach.LocalLegendreHyperbolaScan

@[expose] public section
namespace LocalGoldbach.CollisionBound
open ConicBox Finset

/-- Candidate centres after discarding multiples of the wheel's primes. -/
def centres (n W : ℕ) := (Ico (n^2+1) ((n+1)^2)).filter
  fun m => m%8=7 ∧ m.Coprime W

def multiplicity (n m : ℕ) : ℤ := (columns n m).card

def primitive (n m : ℕ) : ℤ := ((columns n m).filter fun x => x.Coprime (firstY n x)).card

/-- Ordered pairs and triples with a primitive first column. -/
def pairs (n m : ℕ) : ℤ := primitive n m * (multiplicity n m-1)

def triples (n m : ℕ) : ℤ := pairs n m * (multiplicity n m-2)

def primeCount (n W : ℕ) : ℕ := ((centres n W).filter Nat.Prime).card

private theorem per_centre {n m : ℕ} {R : ℤ} (lo : n^2<m) (hi : m<(n+1)^2)
    (hm : m%8=7) (hR : 2≤R) (hr : multiplicity n m≤R) :
    (R-1)*(primitive n m-pairs n m)+triples n m ≤ if m.Prime then R-1 else 0 := by
  let w := primitive n m
  let r := multiplicity n m
  have hw : 0≤w := by dsimp [w,primitive]; positivity
  have hwr : w≤r := by
    dsimp [w,r,primitive,multiplicity]
    exact_mod_cast card_le_card (filter_subset _ _)
  have hid : (R-1)*(primitive n m-pairs n m)+triples n m = w*(r-2)*(r-R) := by
    dsimp [w,r,pairs,triples]; ring
  rw [hid]
  change r≤R at hr
  by_cases hz : w=0
  · rw [hz]; split <;> simp; omega
  by_cases hs : r=1
  · have hw1 : w=1 := by omega
    have hp : m.Prime := by
      apply (columnTest_iff lo hi (by omega) (Or.inr hm)).mp
      simp only [columnTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      change ((columns n m).card : ℤ)=1 at hs
      refine ⟨by exact_mod_cast hs,?_⟩
      have hcard : 0<((columns n m).filter fun x => x.Coprime (firstY n x)).card := by
        change (((columns n m).filter fun x => x.Coprime (firstY n x)).card : ℤ)=1 at hw1
        omega
      obtain ⟨x,hx⟩ := card_pos.mp hcard
      exact ⟨x,mem_filter.mp hx⟩
    rw [ite_eq_left hp,hs,hw1]; omega
  have hn : w*(r-2)*(r-R)≤0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hw (by omega)) (by omega)
  split <;> omega

/-- A certified lower bound for the number of primes in the selected portion
of a square gap. Neither moment uses a primality test. -/
theorem lower_bound (n W : ℕ) (R : ℤ) (hR : 2≤R)
    (cap : ∀ m ∈ centres n W, multiplicity n m≤R) :
    (R-1)*((∑ m ∈ centres n W, primitive n m)-(∑ m ∈ centres n W, pairs n m))+
    (∑ m ∈ centres n W, triples n m) ≤ (R-1)*(primeCount n W:ℤ) := by
  have per (m : ℕ) (hm : m ∈ centres n W) :
      (R-1)*(primitive n m-pairs n m)+triples n m ≤ if m.Prime then R-1 else 0 := by
    obtain ⟨hi,h8,_⟩ := mem_filter.mp hm
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact per_centre hl hr h8 hR (cap _ hm)
  have H := sum_le_sum per
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_ite,Finset.sum_const,
    nsmul_eq_mul,mul_zero,add_zero] at H
  unfold primeCount
  convert H using 1; ring


#print axioms lower_bound
end LocalGoldbach.CollisionBound
