import AnalyticNumberTheory.SieveMethods.PrimePairEight
import Conjectures.Goldbach.LocalLegendreIntervalSieve

/-! An elementary mean bound for the local factors in the prime-pair upper bound. -/

noncomputable section
namespace LocalLegendre.MatchMean
open Finset Real Filter
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {i j k l n m r p q d N M a h A B : ℕ} {x y c t u z L : ℝ}
variable {S P Q : Finset ℕ} {f g : ℕ → ℝ} {b : Bool}
variable {H K D A₀ B₀ : ℕ} {α β ε C δ : ℝ}

open AnalyticNumberTheory.SieveMethods hiding e
open AnalyticNumberTheory.PrimeDistribution
variable {U V I J : Finset ℕ} {e : ℕ} {s t₀ y₀ ξ : ℝ}

def bump (p : ℕ) : ℝ := 1/((p:ℝ)-2)
def localFactor (P : Finset ℕ) (m : ℕ) := ∏p∈P, (1 + if p∣m then bump p else 0)
def correction (p : ℕ) : ℝ := 1+bump p/p
def oddSet (P : Finset ℕ) := ∀p∈P,p.Prime ∧ 2<p

theorem bump_pos (h : 2<p) : 0<bump p := by
  have l : (2:ℝ)<p := by exact_mod_cast h
  exact one_div_pos.mpr (sub_pos.mpr l)

theorem local_nn (s : oddSet P) (m : ℕ) : 0≤localFactor P m := by
  apply prod_nonneg
  intro p hp
  have l := bump_pos (s p hp).2
  split <;> positivity

theorem cancel (s : oddSet P) (pp : p.Prime) (np : p∉P) (m : ℕ) :
    localFactor P (p*m) = localFactor P m := by
  apply prod_congr rfl
  intro q hq
  have qp := (s _ hq).1
  have nd : ¬q∣p := fun d => np ((Nat.prime_dvd_prime_iff_eq qp pp).mp d ▸ hq)
  simp only [qp.dvd_mul,nd,false_or]

theorem pack (s : oddSet P) (pp : p.Prime) (np : p∉P) (H : ℕ) :
    (∑m∈(Ioc 0 H).filter (p∣·),localFactor P m) ≤
      ∑k∈Ioc 0 (H/p),localFactor P k := by
  let A := (Ioc 0 H).filter (p∣·)
  have eq (m : ℕ) (hm : m∈A) : p*(m/p)=m := Nat.mul_div_cancel' (mem_filter.mp hm).2
  have inj : Set.InjOn (fun m => m/p) A := fun i hi j hj e =>
    (eq _ hi).symm.trans ((congrArg (p * ·) e).trans (eq _ hj))
  have sub : A.image (·/p)⊆Ioc 0 (H/p) := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨b,d⟩ := mem_filter.mp hm
    obtain ⟨l,r⟩ := mem_Ioc.mp b
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) pp.pos,Nat.div_le_div_right r⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => local_nn s _))
  rw [sum_image inj]
  exact sum_le_sum fun m hm => le_of_eq (by rw [←cancel s pp np (m/p),eq m hm])

theorem local_mean (s : oddSet P) (H : ℕ) :
    (∑m∈Ioc 0 H,localFactor P m) ≤ H*∏p∈P,correction p := by
  induction P using Finset.induction_on generalizing H with
  | empty => simp [localFactor]
  | @insert p P np ih =>
    obtain ⟨pp,hp⟩ := s p (mem_insert_self ..)
    have sub : oddSet P := fun i hi => s i (mem_insert_of_mem hi)
    have bp := bump_pos hp
    have idn (m : ℕ) : localFactor (insert p P) m =
        localFactor P m + bump p*(if p∣m then localFactor P m else 0) := by
      rw [localFactor,prod_insert np]
      unfold localFactor
      split <;> ring
    simp_rw [idn]
    rw [sum_add_distrib,←mul_sum,←sum_filter,prod_insert np]
    apply (add_le_add (ih sub H) (mul_le_mul_of_nonneg_left
      ((pack sub pp np H).trans (ih sub (H/p))) bp.le)).trans
    have l : (↑(H/p):ℝ) ≤ (H:ℝ)/p := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr pp.pos)]
      exact_mod_cast Nat.div_mul_le_self H p
    have cn : 0≤∏q∈P,correction q :=
      prod_nonneg fun q hq => add_nonneg zero_le_one
        (div_nonneg (bump_pos (sub _ hq).2).le (Nat.cast_nonneg q))
    apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right l cn) bp.le))
    rw [correction]
    exact le_of_eq (by ring)

#print axioms bump_pos
#print axioms local_nn
#print axioms cancel
#print axioms pack
#print axioms local_mean
end LocalLegendre.MatchMean
