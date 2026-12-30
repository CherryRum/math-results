import Interval

/-!
The intersection formula requires no capacity assumption.
-/
namespace ToadExtremal
open Finset LocalLegendre
open RunHahajima (defect sums products pair primes)
set_option maxHeartbeats 1300000
variable {M k n q : ℕ}

lemma avoid_factor (l : 2 ≤ k) (u : k ≤ M) {x y : ℕ}
    (a : x ∈ Icc 1 M) (b : y ∈ Icc 1 M) (e : q = x*y) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧ A.card = k ∧ q ∉ defect A := by
  have sub : ({x,y} : Finset ℕ) ⊆ Icc 1 M := by
    intro z h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have t : ({x,y} : Finset ℕ).card ≤ k := by
    have z := card_insert_le x ({y} : Finset ℕ)
    rw [card_singleton] at z
    omega
  obtain ⟨A,c,d,f⟩ := exists_subsuperset_card_eq sub t (by rw [Nat.card_Icc]; omega)
  exact ⟨A,d,f,fun h => (mem_sdiff.mp h).2 (pair (c (by simp)) (c (by simp)) e)⟩

/-- Intersection over sets with prescribed cardinality. -/
theorem unavoidable (l : 2 ≤ k) (u : k ≤ M) (q : ℕ) :
    (∀ A : Finset ℕ, A ⊆ Icc 1 M → A.card = k → q ∈ defect A) ↔
    q.Prime ∧ M < q ∧ q < 2*k := by
  constructor
  · intro h
    have sub : Icc 1 k ⊆ Icc 1 M := by
      intro x hx
      have := mem_Icc.mp hx
      exact mem_Icc.mpr (by omega)
    have m := h _ sub (by rw [Nat.card_Icc]; omega)
    obtain ⟨⟨a,b⟩,v,r⟩ := mem_image.mp (mem_sdiff.mp m).1
    change a+b=q at r
    have left : a ∈ Icc 1 k := (mem_product.mp v).1
    have right : b ∈ Icc 1 k := (mem_product.mp v).2
    have hl := mem_Icc.mp left
    have hr := mem_Icc.mp right
    have lo : M < q := by
      by_contra! w
      obtain ⟨A,c,d,z⟩ := avoid_factor (x:=1) (y:=q) l u
        (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) (one_mul q).symm
      exact z (h _ c d)
    have p : q.Prime := by
      by_contra w
      obtain ⟨x,y,j,t,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ q by omega)).mp w
      have x2 : 2 ≤ x := by
        by_contra! f
        rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> simp at eq <;> omega
      have y2 : 2 ≤ y := by
        by_contra! f
        rcases (show y=0 ∨ y=1 by omega) with rfl|rfl <;> simp at eq <;> omega
      have i := Nat.mul_le_mul_left x y2
      have j := Nat.mul_le_mul_right y x2
      obtain ⟨A,c,d,z⟩ := avoid_factor l u (x:=x) (y:=y)
        (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) eq.symm
      exact z (h _ c d)
    have o := Nat.odd_iff.mp (p.odd_of_ne_two (by omega))
    exact ⟨p,lo,by omega⟩
  rintro ⟨p,b,v⟩ A a s
  exact window_forced a s.ge (mem_filter.mpr ⟨mem_Ioo.mpr ⟨b,v⟩,p⟩)

/-- The threshold cannot be lowered by one for all n, as n = 6 shows. -/
theorem sharp_at_six :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (6^2) ∧ A.card = size 6 - 1 ∧
      47 ∈ primes 6 ∧ 47 ∉ defect A := by
  refine ⟨Icc 1 23,?_,?_,?_,?_⟩
  · intro x hx
    have := mem_Icc.mp hx
    apply mem_Icc.mpr
    norm_num
    omega
  · rw [Nat.card_Icc,size]; norm_num
  · exact mem_filter.mpr ⟨mem_Ioo.mpr (by norm_num),by decide⟩
  intro h
  obtain ⟨⟨a,b⟩,v,r⟩ := mem_image.mp (mem_sdiff.mp h).1
  change a+b=47 at r
  have left : a ∈ Icc 1 23 := (mem_product.mp v).1
  have right : b ∈ Icc 1 23 := (mem_product.mp v).2
  have hl := mem_Icc.mp left
  have hr := mem_Icc.mp right
  omega

#print axioms unavoidable
#print axioms sharp_at_six
end ToadExtremal
