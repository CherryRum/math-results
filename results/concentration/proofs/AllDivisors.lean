import Recovery

/-! Recovering every removed divisor at once. The weight on the remaining
factors is arbitrary and can account for clusters of nearby prime factors. -/
namespace ReciprocalLaw
open Finset

def options (Y n : ℕ) := n.divisors.filter (· ≤ Y)

noncomputable def score {F : Type*} [Field F] (B : ℕ → F) (Y n : ℕ) :=
  ∑ v ∈ options Y n, (v.totient : F) * B (n/v)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem all_divisors {P k Y : ℕ} {a b : F} (hp : Squarefree P) (hk : 0 < k)
    (hlen : b-a < 1/(Y:F)^(2*k)) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ∣ P ∧ (S k n:F) ∈ Set.Icc a b)
    (B : ℕ → F) (pos : ∀ i, 0 ≤ B i) :
    ∑ n ∈ s, (mass P n : F) * score B Y n ≤ ∑ C ∈ P.divisors, (mass P C:F) * B C := by
  classical
  let t := s.sigma (fun n => options Y n)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1/z.2
  have info (z : Σ _ : ℕ, ℕ) (hz : z ∈ t) :
      z.1 ∈ s ∧ f z * z.2 = z.1 ∧ z.2 ≤ Y := by
    obtain ⟨i,u⟩ := mem_sigma.mp hz
    obtain ⟨v,w⟩ := mem_filter.mp u
    exact ⟨i, Nat.div_mul_cancel (Nat.mem_divisors.mp v).1,w⟩
  have inj : Set.InjOn f ↑t := by
    rintro ⟨n,v⟩ hn ⟨m,w⟩ hm eq
    obtain ⟨hn',en,yn⟩ := info _ hn
    obtain ⟨hm',em,ym⟩ := info _ hm
    have un := hp.squarefree_of_dvd (h n hn').1
    have um := hp.squarefree_of_dvd (h m hm').1
    have vn := (h n hn').2
    have vm := (h m hm').2
    change f ⟨n,v⟩ * v = n at en
    change f ⟨m,w⟩ * w = m at em
    rw [eq] at en
    rw [← en] at un vn
    rw [← em] at um vm
    have u : v=w := unique_in_interval hk un um (Nat.cast_le.mpr yn) (Nat.cast_le.mpr ym)
      hlen vn vm
    have e : n=m := en.symm.trans ((congrArg (fun j => f ⟨m,w⟩ * j) u).trans em)
    rw [e,u]
  have sub : t.image f ⊆ P.divisors := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨l,e,_⟩ := info z hz
    have d : f z ∣ z.1 := ⟨z.2,e.symm⟩
    exact Nat.mem_divisors.mpr ⟨d.trans (h z.1 l).1,hp.ne_zero⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun i => (mass P i:F)*B i)
    sub (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (pos i)))
  rw [sum_image inj]
  dsimp only [t,f]
  rw [sum_sigma]
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  rw [score,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have d := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp hv).1).1
  have e := erase_weight (C:=n/v) (W:=v) hp (d.symm ▸ (h n hn).1 : n/v*v ∣ P)
  rw [d] at e
  rw [e,Nat.cast_mul,mul_assoc]

theorem score_bound {P k Y : ℕ} {a b : F} (hp : Squarefree P) (hk : 0 < k)
    (hlen : b-a < 1/(Y:F)^(2*k)) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ∣ P ∧ (S k n:F) ∈ Set.Icc a b)
    (B : ℕ → F) (pos : ∀ i, 0 ≤ B i)
    (D : F) (low : ∀ n ∈ s, D ≤ score B Y n) :
    D * (∑ n ∈ s, (mass P n:F)) ≤ ∑ C ∈ P.divisors, (mass P C:F) * B C := by
  rw [mul_sum]
  apply le_trans _ (all_divisors hp hk hlen s h B pos)
  refine sum_le_sum fun n hn => ?_
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (low n hn) (Nat.cast_nonneg _)

#print axioms all_divisors
#print axioms score_bound
end ReciprocalLaw
