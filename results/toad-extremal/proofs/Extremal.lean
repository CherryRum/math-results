import RunImotojimaBase

/-!
The least additive defect of a large subset of a square interval.
Only the construction of the extremizer uses the earlier Toad modules.
-/
namespace ToadExtremal
open Finset LocalLegendre
open scoped Classical
open RunHahajima (outer family primes defect sums products toad)
open RunImotojima (template fits)
set_option maxHeartbeats 1200000
variable {A : Finset ℕ} {M E n q : ℕ}

/-- All possible ordered pairs with a prescribed sum. -/
def witnesses (A : Finset ℕ) (q : ℕ) :=
  (A ×ˢ A).filter fun xy => xy.1 + xy.2 = q

/-- Number of ordered pairs whose sum is q and cannot be factored in A. -/
def failures (A : Finset ℕ) (q : ℕ) : ℕ :=
  if q ∈ products A then 0 else (witnesses A q).card

def reflected (A : Finset ℕ) (q : ℕ) := A.image (fun a => q-a)

theorem defect_iff : q ∈ defect A ↔ 0 < failures A q := by
  unfold failures
  rw [defect,mem_sdiff]
  split_ifs with h
  · simp [h]
  rw [and_iff_left h, card_pos]
  constructor
  · intro e
    obtain ⟨xy,u,r⟩ := mem_image.mp e
    exact ⟨xy,mem_filter.mpr ⟨u,r⟩⟩
  rintro ⟨xy,v⟩
  exact mem_image.mpr ⟨xy,mem_filter.mp v⟩

theorem balance (a : A ⊆ Icc 1 M) (b : M < q) :
    (A ∪ reflected A q).card + (witnesses A q).card = 2*A.card := by
  have first : (reflected A q).card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    change q-x = q-y at h
    have := mem_Icc.mp (a hx)
    have := mem_Icc.mp (a hy)
    omega
  have second : (witnesses A q).card = (A ∩ reflected A q).card := by
    apply card_bij (fun xy _ => xy.1)
    · intro xy h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact mem_inter.mpr ⟨h₃,mem_image.mpr ⟨xy.2,h₄,by omega⟩⟩
    · intro x hx y hy h
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      exact Prod.ext h (by omega)
    intro x hx
    obtain ⟨hx,v⟩ := mem_inter.mp hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp v
    have := mem_Icc.mp (a hy)
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by dsimp; omega⟩,rfl⟩
  rw [second,card_union_add_card_inter,first,two_mul]

theorem no_factor (a : A ⊆ Icc 1 M) (b : M < q) (p : q.Prime) :
    q ∉ products A := by
  intro c
  obtain ⟨⟨x,y⟩,h,e⟩ := mem_image.mp c
  change x*y = q at e
  have hx := mem_Icc.mp (a (mem_product.mp h).1)
  have hy := mem_Icc.mp (a (mem_product.mp h).2)
  change 1 ≤ x ∧ x ≤ M at hx
  change 1 ≤ y ∧ y ≤ M at hy
  rcases Nat.prime_mul_iff.mp (e.symm ▸ p : (x*y).Prime) with ⟨_,rfl⟩|⟨_,rfl⟩
  · rw [mul_one] at e; omega
  rw [one_mul] at e; omega

theorem lower (a : A ⊆ Icc 1 M) (b : M < q) (p : q.Prime) :
    2*A.card + 1 ≤ q + failures A q := by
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
  rw [failures, ite_eq_right (no_factor a b p)]
  have := balance a b
  omega

def threshold (M E : ℕ) := (M+1)/2 + E/2

theorem card_template (f : fits M E) :
    (template M E).card = threshold M E := by
  have he := f.2.1
  have hp := f.2.2
  suffices (template M E).card = (Icc 1 ((M+1)/2 + E/2)).card by
    rw [Nat.card_Icc] at this
    unfold threshold
    omega
  apply card_bij (fun x _ => if x ≤ E then x else (x+E+1)/2)
  · intro x hx
    have h := RunImotojima.inside hx
    apply mem_Icc.mpr
    split <;> omega
  · intro x hx y hy h
    have a := RunImotojima.inside hx
    have b := RunImotojima.inside hy
    split_ifs at h <;> omega
  intro y hy
  have h := mem_Icc.mp hy
  by_cases l : y ≤ E
  · exact ⟨y,RunImotojima.small f h.1 l,ite_eq_left l⟩
  refine ⟨2*y-E-1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),Or.inr (by omega)⟩,?_⟩
  split <;> omega

theorem filled (f : fits M E) (b : M < q) (hi : q ≤ M+E) (o : q%2 = 1) :
    (template M E ∪ reflected (template M E) q) = Icc 1 (q-1) := by
  have he := f.2.1
  have hp := f.2.2
  ext x
  rw [mem_union,mem_Icc]
  constructor
  · rintro (h|h)
    · have := RunImotojima.inside h
      omega
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := RunImotojima.inside hy
    omega
  intro h
  by_cases l : x ≤ M ∧ (x ≤ E ∨ x%2 = 1)
  · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,l.1⟩,l.2⟩)
  refine Or.inr (mem_image.mpr ⟨q-x,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩,by omega⟩)
  omega

theorem exact_failures (f : fits M E) (b : M < q) (hi : q ≤ M+E) (p : q.Prime) :
    failures (template M E) q = 2*threshold M E + 1 - q := by
  have he := f.1
  have eM := f.2.1
  have o := Nat.odd_iff.mp (p.odd_of_ne_two (by omega))
  have a : template M E ⊆ Icc 1 M := filter_subset _ _
  have h := balance a b
  rw [filled f b hi o,Nat.card_Icc,card_template f] at h
  rw [failures, ite_eq_right (no_factor a b p)]
  omega

def size (n : ℕ) := (n^2+1)/2 + n

def eligible (n : ℕ) (A : Finset ℕ) := A ⊆ Icc 1 (n^2) ∧ size n ≤ A.card

theorem canonical (u : 4 ≤ n) :
    eligible n (outer n) ∧ (outer n).card = size n ∧ defect (outer n) = primes n := by
  have f : fits (n^2) (2*n) := ⟨by omega,by nlinarith,by omega⟩
  have eq : (outer n).card = size n := by
    change (template (n^2) (2*n)).card = _
    rw [card_template f, threshold, size]
    omega
  have fam : family n n (outer n) := ⟨filter_subset _ _, Subset.rfl⟩
  exact ⟨⟨filter_subset _ _,eq.ge⟩,eq,
    RunHahajima.identity (RunHahajima.default_valid u) fam⟩

/-- The lower bound applies to every sufficiently large subset, with no parity condition. -/
theorem force (a : eligible n A) : primes n ⊆ defect A := by
  intro q h
  obtain ⟨i,p⟩ := mem_filter.mp h
  obtain ⟨b,v⟩ := mem_Ioo.mp i
  have e : q ≤ n^2+2*n := by nlinarith
  have z := lower a.1 b p
  have k := a.2
  unfold size at k
  exact defect_iff.mpr (by omega)

/-- A simultaneous minimizer for every ordered-pair count. -/
theorem profile (u : 4 ≤ n) (q : ℕ) :
    failures (outer n) q = if q ∈ primes n then 2*size n+1-q else 0 := by
  split_ifs with h
  · obtain ⟨i,p⟩ := mem_filter.mp h
    obtain ⟨b,v⟩ := mem_Ioo.mp i
    have e : q ≤ n^2+2*n := by nlinarith
    have f : fits (n^2) (2*n) := ⟨by omega,by nlinarith,by omega⟩
    have eq : threshold (n^2) (2*n) = size n := by unfold threshold size;omega
    rw [←eq]
    exact exact_failures f b e p
  have z := (canonical u).2.2
  have c : q ∉ defect (outer n) := z.symm ▸ h
  rw [defect_iff] at c
  omega

theorem minimizes (u : 4 ≤ n) (a : eligible n A) (q : ℕ) :
    failures (outer n) q ≤ failures A q := by
  rw [profile u q]
  split_ifs with h
  · obtain ⟨i,p⟩ := mem_filter.mp h
    have z := lower a.1 (mem_Ioo.mp i).1 p
    have k := a.2
    omega
  omega

theorem minimum_defect (u : 4 ≤ n) :
    IsLeast {D : Finset ℕ | ∃ A : Finset ℕ, eligible n A ∧ defect A = D} (primes n) := by
  refine ⟨⟨outer n,(canonical u).1,(canonical u).2.2⟩,?_⟩
  rintro _ ⟨A,a,rfl⟩
  exact force a

theorem minimum_count (u : 4 ≤ n) :
    IsLeast {k : ℕ | ∃ A : Finset ℕ, eligible n A ∧ (defect A).card = k} (primes n).card := by
  refine ⟨⟨outer n,(canonical u).1,congrArg Finset.card (canonical u).2.2⟩,?_⟩
  rintro _ ⟨A,a,rfl⟩
  exact card_le_card (force a)

theorem legendre_iff (u : 4 ≤ n) :
    (∃ q : ℕ, q.Prime ∧ n^2 < q ∧ q < (n+1)^2) ↔
      ∀ A : Finset ℕ, A ⊆ Icc 1 (n^2) → toad A → A.card < size n := by
  constructor
  · rintro ⟨q,p,b,v⟩ A a g
    by_contra! h
    have m : q ∈ primes n := mem_filter.mpr ⟨mem_Ioo.mpr ⟨b,v⟩,p⟩
    have z := mem_sdiff.mp (force (A := A) ⟨a,h⟩ m)
    exact z.2 (g.2.2 z.1)
  intro h
  have v : (primes n).Nonempty := by
    by_contra b
    have fam : family n n (outer n) := ⟨filter_subset _ _, Subset.rfl⟩
    have w := (RunHahajima.equivalence (RunHahajima.default_valid u) fam).mpr
      (not_nonempty_iff_eq_empty.mp b)
    have a := (canonical u).1
    exact a.2.not_gt (h _ a.1 w)
  obtain ⟨q,b⟩ := v
  obtain ⟨i,p⟩ := mem_filter.mp b
  exact ⟨q,p,mem_Ioo.mp i⟩

#print axioms defect_iff
#print axioms balance
#print axioms lower
#print axioms exact_failures
#print axioms canonical
#print axioms force
#print axioms profile
#print axioms minimizes
#print axioms minimum_defect
#print axioms minimum_count
#print axioms legendre_iff
end ToadExtremal
