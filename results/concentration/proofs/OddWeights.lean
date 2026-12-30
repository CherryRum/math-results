import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform finite fibre bounds for products of Bernoulli odds.
Only injectivity of the individual increments on odd primes is needed. -/
namespace Peak.OddWeights
open Finset
noncomputable section

def weight (D : Finset ℕ) : ℝ := ∏ p ∈ D, 1 / ((p : ℝ) - 1)
def step (p : ℕ) : ℝ := (1 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) - 1))
def valid (S : Finset ℕ) (q : ℕ) : Prop := ∀ p ∈ S, p.Prime ∧ q ≤ p

def Bound (a : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) (b : ℝ) : Prop :=
  ∀ (F : Finset (Finset ℕ)) (t : ℝ),
    (∀ D ∈ F, D ⊆ S ∧ m ≤ D.card ∧ ∑ p ∈ D, a p = t) → ∑ D ∈ F, weight D ≤ b

private lemma next {p q : ℕ} {S : Finset ℕ} (hq : 3 ≤ q)
    (h : valid (insert p S) q) (hs : ∀ x ∈ S, p < x) : valid S (p+2) := by
  obtain ⟨u,v⟩ := h p (mem_insert_self _ _)
  intro x hx
  obtain ⟨w,r⟩ := h x (mem_insert_of_mem hx)
  exact ⟨w, by have := hs x hx; have := u.eq_two_or_odd; have := w.eq_two_or_odd; omega⟩

private lemma mono {p q : ℕ} (hq : 3 ≤ q) (hp : q ≤ p) :
    1 / ((p:ℝ)-1) ≤ 1 / ((q:ℝ)-1) := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  have v : (q:ℝ) ≤ p := by exact_mod_cast hp
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma telescope (S : Finset ℕ) {q : ℕ} (hq : 3 ≤ q)
    (h : ∀ p ∈ S, p % 2 = 1 ∧ q ≤ p) :
    2 * ∑ p ∈ S, step p ≤ 1 / ((q:ℝ)-1) := by
  induction S using Finset.induction_on_min generalizing q with
  | empty =>
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
    simp only [sum_empty, mul_zero]
    exact div_nonneg zero_le_one (by linarith)
  | insert p S hs ih =>
    obtain ⟨hp,hpq⟩ := h p (mem_insert_self _ _)
    have v := ih (q:=p+2) (by omega) (by
      intro i hi
      obtain ⟨u,_⟩ := h i (mem_insert_of_mem hi)
      exact ⟨u, by have := hs i hi; omega⟩)
    rw [sum_insert (show p ∉ S from fun he => (hs p he).false)]
    push_cast at v
    rw [show (p:ℝ)+2-1=p+1 by ring] at v
    have pp : (3:ℝ) ≤ p := by exact_mod_cast hq.trans hpq
    have diff : 2 * step p = 1 / ((p:ℝ)-1) - 1 / ((p:ℝ)+1) := by
      unfold step
      have hn : (0:ℝ) < p - 1 := by linarith
      field_simp
      ring
    exact le_trans (by linarith : 2 * (step p + ∑ i ∈ S, step i) ≤ 1 / ((p:ℝ)-1))
      (mono hq hpq)

variable {a : ℕ → ℝ} {S : Finset ℕ} {p m : ℕ} {b c : ℝ}

private lemma extend (hp : 3 ≤ p) (u : Bound a S (m+1) b) (v : Bound a S m c) :
    Bound a (insert p S) (m+1) (c * (1 / ((p:ℝ)-1)) + b) := by
  intro F t h
  let G := F.filter (fun D => p ∈ D)
  have gm : ∀ D ∈ G, p ∈ D := fun _ hD => (mem_filter.mp hD).2
  have inj : Set.InjOn (fun D : Finset ℕ => D.erase p) ↑G := by
    intro D hD E hE eq
    simpa only [insert_erase (gm D hD), insert_erase (gm E hE)] using
      congrArg (fun R : Finset ℕ => insert p R) eq
  have w := v (G.image (fun D => D.erase p)) (t - a p) (by
    intro E hE
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hE
    obtain ⟨hd,hc,he⟩ := h D (mem_filter.mp hD).1
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact (mem_insert.mp (hd mem)).resolve_left ne
    · rw [card_erase_of_mem (gm D hD)]
      omega
    · exact eq_sub_of_add_eq ((sum_erase_add D a (gm D hD)).trans he))
  rw [sum_image inj] at w
  rw [← sum_filter_add_sum_filter_not F (fun D => p ∈ D)]
  refine add_le_add ?_ (u _ t ?_)
  · have pp : (3:ℝ) ≤ p := by exact_mod_cast hp
    apply le_trans _ (mul_le_mul_of_nonneg_right w
      (one_div_nonneg.mpr (by linarith : (0:ℝ) ≤ p-1)))
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun D hD =>
      (prod_erase_mul D (fun i => 1 / ((i:ℝ)-1)) (gm D hD)).symm)
  · intro D hD
    obtain ⟨hF,hpD⟩ := mem_filter.mp hD
    obtain ⟨hd,he⟩ := h D hF
    refine ⟨?_,he⟩
    intro i hi
    exact (mem_insert.mp (hd hi)).resolve_left (by rintro rfl; contradiction)

private lemma weaken (h : Bound a S m b) (he : b ≤ c) : Bound a S m c :=
  fun F t hs => (h F t hs).trans he

def rigid (a : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i.Prime → j.Prime → 3 ≤ i → 3 ≤ j → a i = a j → i = j

private lemma one {q : ℕ} (ha : rigid a) (hq : 3 ≤ q) (hs : valid S q)
    (u : Bound a S 2 b) : Bound a S 1 (1 / ((q:ℝ)-1) + b) := by
  intro F t h
  rw [← sum_filter_add_sum_filter_not F (fun D => D.card = 1)]
  refine add_le_add ?_ (u _ t ?_)
  · let G := F.filter (fun D => D.card = 1)
    have props : ∀ D ∈ G, ∃ i, D = {i} ∧ i.Prime ∧ q ≤ i ∧ a i = t := by
      intro D hD
      obtain ⟨hf,hc⟩ := mem_filter.mp hD
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      obtain ⟨hd,_,he⟩ := h _ hf
      obtain ⟨hi,hle⟩ := hs i (hd (mem_singleton_self _))
      exact ⟨i,rfl,hi,hle,by simpa only [sum_singleton] using he⟩
    change ∑ D ∈ G, weight D ≤ _
    rcases G.eq_empty_or_nonempty with e|⟨D,hD⟩
    · rw [e,sum_empty]
      have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
      exact one_div_nonneg.mpr (by linarith)
    obtain ⟨i,rfl,hi,hle,he⟩ := props D hD
    rw [sum_eq_single_of_mem _ hD]
    · simpa only [weight,prod_singleton] using mono hq hle
    · intro E hE ne
      obtain ⟨j,rfl,hj,hjl,hje⟩ := props E hE
      exact (ne (congrArg singleton
        (ha j i hj hi (hq.trans hjl) (hq.trans hle) (hje.trans he.symm)))).elim
  · intro D hD
    obtain ⟨hf,hc⟩ := mem_filter.mp hD
    obtain ⟨hd,hl,he⟩ := h D hf
    exact ⟨hd,by omega,he⟩

private lemma estimates (ha : rigid a) {q : ℕ} (hq : 3 ≤ q) (hs : valid S q) :
    Bound a S 2 (2 * ∑ i ∈ S, step i) ∧ Bound a S 3 (∑ i ∈ S, step i) := by
  induction S using Finset.induction_on_min generalizing q with
  | empty =>
    constructor <;> intro F t h <;>
      have hf : F = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro D hD
        obtain ⟨hd,hc,_⟩ := h D hD
        have hv := card_le_card hd
        rw [card_empty] at hv
        omega) <;> simp [hf]
  | insert p S h ih =>
    obtain ⟨_,hp⟩ := hs p (mem_insert_self _ _)
    have hp3 := hq.trans hp
    have hn := next hq hs h
    obtain ⟨two,three⟩ := ih (q:=p+2) (by omega) hn
    have tel := telescope S (q:=p+2) (by omega) (by
      intro i hi
      obtain ⟨hi',hle⟩ := hn i hi
      exact ⟨hi'.eq_two_or_odd.resolve_left (by omega),hle⟩)
    have v := one ha (by omega : 3 ≤ p+2) hn two
    push_cast at tel v
    rw [show (p:ℝ)+2-1=p+1 by ring] at tel v
    rw [sum_insert (show p ∉ S from fun he => (h p he).false)]
    constructor
    · have l := weaken v (by linarith : _ ≤ 2 * (1 / ((p:ℝ)+1)))
      apply weaken (extend hp3 two l)
      unfold step
      exact le_of_eq (by ring)
    · exact extend hp3 three (weaken two tel)

theorem odd_weight_bound (ha : rigid a) {q : ℕ} (hq : 3 ≤ q)
    (F : Finset (Finset ℕ)) (t : ℝ)
    (h : ∀ D ∈ F, (∀ p ∈ D, p.Prime ∧ q ≤ p) ∧ 1 ≤ D.card ∧ ∑ p ∈ D, a p = t) :
    ∑ D ∈ F, weight D ≤ 2 / ((q:ℝ)-1) := by
  let S := F.biUnion id
  have hs : valid S q := by
    intro p hp
    obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hp
    exact (h D hD).1 p hd
  have tel := telescope S hq (by
    intro i hi
    obtain ⟨hi',hle⟩ := hs i hi
    exact ⟨hi'.eq_two_or_odd.resolve_left (by omega),hle⟩)
  have w := one ha hq hs (estimates ha hq hs).1 F t (by
    intro D hD
    exact ⟨fun p hp => mem_biUnion.mpr ⟨D,hD,hp⟩,(h D hD).2⟩)
  rw [show (2:ℝ)/((q:ℝ)-1) = 1/((q:ℝ)-1) + 1/((q:ℝ)-1) by ring]
  exact w.trans (add_le_add le_rfl tel)

theorem multiple_weight_bound (ha : rigid a) (hs : valid S 3) :
    Bound a S 2 (19/40) ∧ Bound a S 3 (19/80) := by
  have hn : 9 ∉ S := fun hm => (by decide : ¬ Nat.Prime 9) (hs 9 hm).1
  have tel := telescope (insert 9 S) (q:=3) (by decide) (by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · decide
    obtain ⟨hi',hle⟩ := hs i h
    exact ⟨hi'.eq_two_or_odd.resolve_left (by omega),hle⟩)
  rw [sum_insert hn] at tel
  norm_num [step] at tel
  obtain ⟨v,w⟩ := estimates ha (by decide : 3 ≤ 3) hs
  exact ⟨weaken v (by simp only [step,one_div]; linarith), weaken w (by simp only [step,one_div]; linarith)⟩

/-- With positive, strictly decreasing increments, any multiple representation
of a singleton must avoid every prime up to that singleton. -/
theorem fibre_estimates (hs : valid S 3)
    (pos : ∀ i : ℕ, i.Prime → 3 ≤ i → 0 < a i)
    (dec : ∀ i j : ℕ, i.Prime → j.Prime → 3 ≤ i → i < j → a j < a i)
    (F : Finset (Finset ℕ)) (t : ℝ)
    (h : ∀ D ∈ F, D ⊆ S ∧ 1 ≤ D.card ∧ ∑ p ∈ D, a p = t) :
    (∑ D ∈ F, weight D ≤ 3/4) ∧ (t ≠ a 3 → ∑ D ∈ F, weight D ≤ 19/40) := by
  have ha : rigid a := by
    intro i j hi hj li lj e
    rcases lt_trichotomy i j with v|v|v
    · exact ((dec i j hi hj li v).ne e.symm).elim
    · exact v
    · exact ((dec j i hj hi lj v).ne e).elim
  by_cases hx : ∃ r : ℕ, {r} ∈ F
  · obtain ⟨r,hr⟩ := hx
    obtain ⟨hd,_,he⟩ := h _ hr
    rw [sum_singleton] at he
    obtain ⟨pr,lr⟩ := hs r (hd (mem_singleton_self _))
    let T := S.filter (fun i => r+2 ≤ i)
    have ht : valid T (r+2) := fun i hi =>
      ⟨(hs i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
    have hb := (estimates ha (by omega : 3 ≤ r+2) ht).1 (F.erase {r}) t (by
      intro D hD
      obtain ⟨ne,hm⟩ := mem_erase.mp hD
      obtain ⟨sub,hc,eq⟩ := h _ hm
      have ge : 2 ≤ D.card := by
        by_contra hn
        obtain ⟨i,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
        obtain ⟨hi,li⟩ := hs i (sub (mem_singleton_self _))
        rw [sum_singleton] at eq
        exact ne (congrArg singleton (ha i r hi pr li lr (eq.trans he.symm)))
      refine ⟨?_,ge,eq⟩
      intro i hi
      obtain ⟨pi,li⟩ := hs i (sub hi)
      have hpos : 0 < ∑ j ∈ D.erase i, a j := by
        apply sum_pos
        · intro j hj
          obtain ⟨pj,lj⟩ := hs j (sub (mem_erase.mp hj).2)
          exact pos j pj lj
        · rw [← card_pos,card_erase_of_mem hi]
          omega
      have lt : a i < a r := by linarith [sum_erase_add D a hi]
      have ir : r < i := by
        rcases lt_trichotomy i r with v|v|v
        · exact (lt.asymm (dec i r pi pr li v)).elim
        · exact (lt.ne (congrArg a v)).elim
        · exact v
      exact mem_filter.mpr ⟨sub hi, by
        have := pr.eq_two_or_odd
        have := pi.eq_two_or_odd
        omega⟩)
    have tel := telescope T (q:=r+2) (by omega) (by
      intro i hi
      obtain ⟨pi,li⟩ := ht i hi
      exact ⟨pi.eq_two_or_odd.resolve_left (by omega),li⟩)
    rw [← sum_erase_add F weight hr, show weight {r} = 1 / ((r:ℝ)-1) by
      simp only [weight,prod_singleton]]
    constructor
    · have v := add_le_add ((hb.trans tel).trans (mono (q:=5) (by decide) (by omega)))
        (mono (q:=3) (by decide) lr)
      exact v.trans (by norm_num)
    · intro e
      have nr : r ≠ 3 := by rintro rfl; exact e he.symm
      have lr5 : 5 ≤ r := by have := pr.eq_two_or_odd; omega
      have v := add_le_add ((hb.trans tel).trans (mono (q:=7) (by decide) (by omega)))
        (mono (q:=5) (by decide) lr5)
      exact v.trans (by norm_num)
  · have hb := (multiple_weight_bound ha hs).1 F t (by
      intro D hD
      obtain ⟨sub,hc,eq⟩ := h _ hD
      refine ⟨sub,?_,eq⟩
      by_contra hn
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
      exact hx ⟨i,hD⟩)
    exact ⟨hb.trans (by norm_num),fun _ => hb⟩

#print axioms odd_weight_bound
#print axioms multiple_weight_bound
#print axioms fibre_estimates
end
end Peak.OddWeights
