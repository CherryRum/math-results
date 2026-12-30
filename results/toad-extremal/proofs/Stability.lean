import Interval

/-!
Exact slack in each prime inequality and information about all optimal sets.
-/
namespace ToadExtremal
open Finset LocalLegendre
open RunHahajima (defect)
open RunImotojima (fits)
set_option maxHeartbeats 1200000
variable {A : Finset ℕ} {M k q : ℕ}

/-- Points not covered by either A or its reflection about q/2. -/
def vacant (A : Finset ℕ) (q : ℕ) := Icc 1 (q-1) \ (A ∪ reflected A q)

/-- Missing elements of the initial segment whose reflections exceed M. -/
def omissions (A : Finset ℕ) (M q : ℕ) := Icc 1 (q-M-1) \ A

theorem slack (a : A ⊆ Icc 1 M) (b : M < q) (p : q.Prime) :
    2*A.card + 1 + (vacant A q).card = q + failures A q := by
  have sub : A ∪ reflected A q ⊆ Icc 1 (q-1) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · have := mem_Icc.mp (a h)
      exact mem_Icc.mpr (by omega)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (a hy)
    exact mem_Icc.mpr (by omega)
  have z := card_le_card sub
  rw [Nat.card_Icc] at z
  rw [failures, ite_eq_right (no_factor a b p), vacant, card_sdiff_of_subset sub, Nat.card_Icc]
  have := balance a b
  omega

theorem two_holes (a : A ⊆ Icc 1 M) (v : q ≤ 2*M+1) :
    2*(omissions A M q).card ≤ (vacant A q).card := by
  let B := omissions A M q
  have step (x : ℕ) (h : x ∈ B) : 1 ≤ x ∧ x ≤ q-M-1 ∧ x ∉ A := by
    obtain ⟨u,z⟩ := mem_sdiff.mp h
    exact ⟨(mem_Icc.mp u).1,(mem_Icc.mp u).2,z⟩
  have left (x : ℕ) (h : x ∈ B) : x ∈ vacant A q := by
    obtain ⟨i,t,r⟩ := step x h
    refine mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    intro u
    obtain ⟨y,hy,eq⟩ := mem_image.mp ((mem_union.mp u).resolve_left r)
    have := mem_Icc.mp (a hy)
    omega
  have right (x : ℕ) (h : x ∈ B) : q-x ∈ vacant A q := by
    obtain ⟨i,t,r⟩ := step x h
    refine mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    intro u
    rcases mem_union.mp u with g|g
    · have := mem_Icc.mp (a g)
      omega
    obtain ⟨y,hy,eq⟩ := mem_image.mp g
    have := mem_Icc.mp (a hy)
    exact r ((show y=x by omega) ▸ hy)
  have sub : B ∪ reflected B q ⊆ vacant A q := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact left x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact right y hy
  have d : Disjoint B (reflected B q) := by
    apply disjoint_left.mpr
    intro x h u
    obtain ⟨y,hy,rfl⟩ := mem_image.mp u
    have := step _ h
    have := step _ hy
    omega
  have e : (reflected B q).card = B.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := step _ hx
    have := step _ hy
    change q-x = q-y at eq
    omega
  have b := card_le_card sub
  rw [card_union_of_disjoint d,e,←two_mul] at b
  exact b

theorem penalty (w : enough M k) (a : A ⊆ Icc 1 M) (s : k ≤ A.card)
    (h : q ∈ window M k) :
    failures (model M k) q + 2*(A.card-k) + 2*(omissions A M q).card ≤ failures A q := by
  rw [model_profile w,ite_eq_left h]
  obtain ⟨i,p⟩ := mem_filter.mp h
  obtain ⟨b,v⟩ := mem_Ioo.mp i
  have r := slack a b p
  have u := card_le_card a
  rw [Nat.card_Icc] at u
  have z := two_holes (q := q) a (by omega)
  omega

theorem forced_prefix (w : enough M k) (a : A ⊆ Icc 1 M) (s : k ≤ A.card)
    (h : q ∈ window M k) (eq : failures A q = failures (model M k) q) :
    A.card = k ∧ Icc 1 (q-M-1) ⊆ A := by
  have z := penalty w a s h
  rw [←sdiff_eq_empty_iff_subset, ←card_eq_zero, ←omissions]
  omega

/-- Equality in the whole profile, assuming a nonempty prime window. -/
theorem optimal_iff (w : enough M k) (a : A ⊆ Icc 1 M) (s : k ≤ A.card)
    (h : (window M k).Nonempty) :
    (∀ q, failures A q = failures (model M k) q) ↔
    A.card = k ∧ defect A = window M k ∧
      ∀ q ∈ window M k, vacant A q = ∅ := by
  constructor
  · intro eq
    obtain ⟨q,m⟩ := h
    have y := (forced_prefix w a s m (eq q)).1
    refine ⟨y,?_,?_⟩
    · rw [←(model_props w).2.2]
      ext t
      rw [defect_iff,defect_iff,eq t]
    intro t v
    have r := eq t
    rw [model_profile w,ite_eq_left v] at r
    obtain ⟨i,p⟩ := mem_filter.mp v
    obtain ⟨b,u⟩ := mem_Ioo.mp i
    have z := slack a b p
    rw [←card_eq_zero]
    omega
  rintro ⟨y,d,g⟩ t
  rw [model_profile w]
  split_ifs with m
  · have e := g t m
    obtain ⟨i,p⟩ := mem_filter.mp m
    obtain ⟨b,u⟩ := mem_Ioo.mp i
    have z := slack a b p
    rw [e,card_empty] at z
    omega
  have r : t ∉ defect A := d.symm ▸ m
  rw [defect_iff] at r
  omega

#print axioms slack
#print axioms two_holes
#print axioms penalty
#print axioms forced_prefix
#print axioms optimal_iff
end ToadExtremal
