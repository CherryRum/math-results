import RunIotoProduct
noncomputable section
namespace LocalLegendre.RunIoto
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}

open RunHahajima (inner outer roof valid family primes defect toad basic)

open RunHahajima (sums products)
open RunHahajima (sum_pair pair)
variable {E R Z : ℕ} {S W : Finset ℕ}

open RunImotojima (fits template band full capacity)

open RunYomejima (base)

variable {F G : Finset ℕ} {h w : ℕ}

theorem cop (o : Odd z) (E k : ℕ) : Nat.Coprime (2*base E^k) z := by
  rw [base,←pow_mul,←pow_succ']
  exact (Nat.coprime_two_left.mpr o).pow_left _

theorem peel (u : x∈template M E) (r : 2*base E^(k+1)∣x*y) :
    2*base E^k∣y := by
  obtain ⟨p,_,b⟩ := RunImotojima.inside u
  obtain ⟨i,z,o,w⟩ := Nat.exists_eq_two_pow_mul_odd (show x≠0 by omega)
  have g : 2^i∣base E := by
    cases i with
    | zero => simp
    | succ i =>
      have j : 2∣x := by rw [w,pow_succ'];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have e := Nat.dvd_iff_mod_eq_zero.mp j
      have t : 2^(i+1)≤E := (Nat.le_of_dvd p (show 2^(i+1)∣x from ⟨z,w⟩)).trans
        (by omega)
      exact pow_dvd_pow _ (Nat.le_log_of_pow_le (by norm_num) t)
  have h := Nat.mul_dvd_mul g (dvd_refl (2*base E^k))
  rw [mul_comm (base E),mul_assoc,←pow_succ] at h
  rw [w,mul_assoc] at r
  exact (cop o E k).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left
    (show 0<2^i by positivity) (h.trans r))

theorem cap (u : A⊆template M E) (t : repr A k s) : ¬2*base E^k∣s := by
  induction k generalizing s with
  | zero => rw [zero.mp t,pow_zero];norm_num
  | succ k ih =>
    obtain ⟨x,g,y,q,rfl⟩ := step.mp t
    exact fun e => ih q (peel (u g) e)

theorem high (u : A⊆template M E) (t : repr A (k+1) s)
    (d : 2*base E^k∣s) : repr (evens E) (k+1) s := by
  induction k generalizing s
  all_goals
    obtain ⟨x,g,y,q,rfl⟩ := step.mp t
    have e : x%2=0 := by
      by_contra b
      exact cap u q ((cop (Nat.odd_iff.mpr (show x%2=1 by omega)) _ _).dvd_of_dvd_mul_left d)
    have l := RunImotojima.inside (u g)
    refine step.mpr ⟨x,mem_filter.mpr ⟨mem_Icc.mpr (by omega),e⟩,y,?_,rfl⟩
    first | exact zero.mpr (zero.mp q) | solve_by_elim [peel (u g) d]

#print axioms cop
#print axioms peel
#print axioms cap
#print axioms high
end LocalLegendre.RunIoto
