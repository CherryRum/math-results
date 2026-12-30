import OddWeights

/-! Splitting the fibre according to the occurrence of 2 gives a uniform
gap from unit weight away from the two exceptional levels. -/
namespace Peak.OddWeights
open Finset

private lemma nonempty_of_sum {a : ℕ → ℝ} {D : Finset ℕ} {t : ℝ}
    (ht : t ≠ 0) (he : ∑ p ∈ D, a p = t) : 1 ≤ D.card := by
  by_contra hn
  have e := card_eq_zero.mp (show D.card = 0 by omega)
  rw [e,sum_empty] at he
  exact ht he.symm

/-- All primes, including 2. The family is arbitrary and finite. -/
theorem full_weight_bound {a : ℕ → ℝ}
    (pos : ∀ i : ℕ, i.Prime → 0 < a i)
    (dec : ∀ i j : ℕ, i.Prime → j.Prime → i < j → a j < a i)
    (F : Finset (Finset ℕ)) (t : ℝ) (ht : t ≠ 0) (ht2 : t ≠ a 2)
    (h : ∀ D ∈ F, (∀ i ∈ D, i.Prime) ∧ ∑ p ∈ D, a p = t) :
    ∑ D ∈ F, weight D ≤ 79/80 := by
  let S := (F.biUnion id).erase 2
  let G := F.filter (fun D => 2 ∈ D)
  let H := F.filter (fun D => 2 ∉ D)
  let R := G.image (fun D => D.erase 2)
  have hs : valid S 3 := by
    intro i hi
    obtain ⟨ne,hm⟩ := mem_erase.mp hi
    obtain ⟨D,hD,hp⟩ := mem_biUnion.mp hm
    have pi := (h D hD).1 i hp
    exact ⟨pi,by have := pi.two_le; omega⟩
  have gm : ∀ D ∈ G, 2 ∈ D := fun _ hD => (mem_filter.mp hD).2
  have inj : Set.InjOn (fun D : Finset ℕ => D.erase 2) ↑G := by
    intro D hD E hE eq
    simpa only [insert_erase (gm D hD), insert_erase (gm E hE)] using
      congrArg (fun X : Finset ℕ => insert 2 X) eq
  have split : ∑ D ∈ F, weight D = ∑ D ∈ R, weight D + ∑ D ∈ H, weight D := by
    rw [← sum_filter_add_sum_filter_not F (fun D => 2 ∈ D)]
    change ∑ D ∈ G, weight D + ∑ D ∈ H, weight D =
      ∑ D ∈ G.image (fun D => D.erase 2), weight D + ∑ D ∈ H, weight D
    rw [sum_image inj]
    refine congrArg (fun x => x + ∑ D ∈ H, weight D) (sum_congr rfl ?_)
    intro D hD
    have e := prod_erase_mul D (fun i => 1 / ((i:ℝ)-1)) (gm D hD)
    norm_num [weight] at e ⊢
    exact e.symm
  have hh : ∀ D ∈ H, D ⊆ S ∧ 1 ≤ D.card ∧ ∑ i ∈ D, a i = t := by
    intro D hD
    obtain ⟨hf,ne⟩ := mem_filter.mp hD
    have e := (h D hf).2
    refine ⟨?_,nonempty_of_sum ht e,e⟩
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_biUnion.mpr ⟨D,hf,hi⟩⟩
  have hr : ∀ D ∈ R, D ⊆ S ∧ 1 ≤ D.card ∧ ∑ i ∈ D, a i = t - a 2 := by
    intro E hE
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hE
    have hf := (mem_filter.mp hD).1
    have e := eq_sub_of_add_eq ((sum_erase_add D a (gm D hD)).trans (h D hf).2)
    refine ⟨?_,nonempty_of_sum (sub_ne_zero.mpr ht2) e,e⟩
    intro i hi
    obtain ⟨ne,hp⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨D,hf,hp⟩⟩
  have bounds := fibre_estimates (a:=a) hs (fun i pi _ => pos i pi)
    (fun i j pi pj _ => dec i j pi pj)
  obtain ⟨h1,h2⟩ := bounds H t hh
  obtain ⟨r1,r2⟩ := bounds R (t-a 2) hr
  have p3 : Nat.Prime 3 := by decide
  have c := dec 2 3 Nat.prime_two p3 (by decide)
  rw [split]
  rcases lt_or_gt_of_ne ht2 with l|g
  · have empty : R = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro D hD
      obtain ⟨sub,_,e⟩ := hr D hD
      have z : 0 ≤ ∑ i ∈ D, a i := sum_nonneg fun i hi => (pos i (hs i (sub hi)).1).le
      linarith
    rw [empty,sum_empty]
    linarith
  by_cases e : t-a 2 = a 3
  · have ha : rigid a := by
      intro i j pi pj _ _ eq
      rcases lt_trichotomy i j with v|v|v
      · exact ((dec i j pi pj v).ne eq.symm).elim
      · exact v
      · exact ((dec j i pj pi v).ne eq).elim
    have v := (multiple_weight_bound ha hs).2 H t (by
      intro D hD
      obtain ⟨sub,_,he⟩ := hh D hD
      refine ⟨sub,?_,he⟩
      by_contra hn
      have l : (D.card:ℝ) ≤ 2 := by exact_mod_cast (show D.card ≤ 2 by omega)
      have u := D.sum_le_card_nsmul a (a 3) (by
        intro i hi
        obtain ⟨pi,li⟩ := hs i (sub hi)
        rcases eq_or_lt_of_le li with rfl|lt
        · exact le_rfl
        exact (dec 3 i p3 pi lt).le)
      rw [nsmul_eq_mul,he] at u
      linarith [mul_le_mul_of_nonneg_right l (pos 3 p3).le])
    linarith
  linarith [h2 (by linarith),r2 e]

#print axioms full_weight_bound
end Peak.OddWeights
