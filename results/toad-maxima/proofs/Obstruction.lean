import RunKazanResult
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt

/-! A necessary prime-count condition for Toad sets with few missing odds.
The definition below uses the sum and product condition with repetitions. -/
namespace Toad
open LocalLegendre Finset
open RunHahajima (sums products sum_pair toad)
open RunImotojima (template fits band)
open RunYomejima (base)
open RunKazan (gapCount)
open RunIoto (complete)
open scoped Classical
set_option maxHeartbeats 1000000
variable {M t E k R : ℕ} {A : Finset ℕ}

/-- `admits M t` counts possible maxima, not the number of sets. -/
def admits (M t : ℕ) : Prop :=
  ∃ A : Finset ℕ, M ∈ A ∧ A ⊆ Icc 1 M ∧ toad A ∧ gapCount M A ≤ t

theorem admits_iff :
    admits M t ↔
      ∃ A : Finset ℕ, M ∈ A ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ M) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∃ x ∈ A, ∃ y ∈ A, a+b = x*y) ∧
        ((Icc 1 M).filter fun x => x%2=1 ∧ x ∉ A).card ≤ t := by
  constructor
  · rintro ⟨A, hm, sub, good, miss⟩
    refine ⟨A, hm, fun _ h => mem_Icc.mp (sub h), ?_, miss⟩
    intro a ha b hb
    obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp (good.2.2 (sum_pair ha hb rfl))
    exact ⟨x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, he.symm⟩
  · rintro ⟨A, hm, bnd, sums_ok, miss⟩
    refine ⟨A,hm,fun x h => mem_Icc.mpr (bnd x h),
      ⟨⟨M,hm⟩,fun x h => (bnd x h).1,?_⟩,miss⟩
    intro s hs
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx,y,hy,he⟩ := sums_ok a (mem_product.mp hab).1 b (mem_product.mp hab).2
    exact RunHahajima.pair hx hy he

/-- An even sum forces an even factor, also in the version with k+1 factors. -/
theorem even_top (hm : M ∈ A) (sub : A ⊆ Icc 1 M) (hc : complete A (k+1)) :
    ∃ E, fits M E ∧ A ⊆ template M E ∧ E ∈ A := by
  let F := A.filter fun x => x%2=0
  have ex : F.Nonempty := by
    by_contra h
    have odd : A ⊆ template M 1 := by
      intro x hx
      have he : x%2 ≠ 0 := fun e => h ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
      exact mem_filter.mpr ⟨sub hx, Or.inr (by omega)⟩
    have bad := RunIoto.cap odd (hc _ (sum_pair hm hm rfl))
    have b : base 1 = 1 := by decide
    rw [b,one_pow,mul_one] at bad
    exact bad ⟨M,by omega⟩
  let E := F.max' ex
  obtain ⟨he,hev⟩ := mem_filter.mp (show E ∈ F from max'_mem _ ex)
  have eb := mem_Icc.mp (sub he)
  refine ⟨E, ⟨by omega,eb.2,hev⟩, ?_, he⟩
  intro x hx
  refine mem_filter.mpr ⟨sub hx, ?_⟩
  by_cases he : x%2 = 0
  · exact Or.inl (le_max' F x (mem_filter.mpr ⟨hx,he⟩))
  exact Or.inr (by omega)

/-- Abstract width test. The even-maximum case is included. -/
theorem forced_width (hm : M ∈ A) (sub : A ⊆ Icc 1 M)
    (hc : complete A (k+1)) (hd : gapCount M A ≤ t)
    (small : 8*t ≤ M) (hr : R ≤ M) (limit : (R-1)^(k+1) + 2*t ≤ M) :
    (band M R).card ≤ t := by
  obtain ⟨E, he, u, ea⟩ := even_top hm sub hc
  have large : R ≤ E := by
    by_contra! h
    have o : M%2 = 1 := by
      have g := (RunImotojima.inside (u hm)).2.2
      omega
    have v := (RunKazan.joint he o u ea hd small hc).2.1
    have e : base E ≤ R-1 :=
      (RunYomejima.bounds (show 1 ≤ E from by have := he.1; omega)).1.trans (by omega)
    have g : base E^k * RunKitaioto.cut E k ≤ (R-1)^(k+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left e _) ((RunKitaioto.bounds E k).2.trans e)
    omega
  refine (card_le_card ?_).trans ((RunKazan.cost he u ea hc).trans hd)
  intro p hp
  obtain ⟨h,b⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,
    (mem_Ioc.mp h).2.trans (Nat.add_le_add_left large _)⟩,b⟩

theorem obstruction (hm : 16 ≤ M) (ht : 2*t ≤ M.sqrt) (h : admits M t) :
    (band M M.sqrt).card ≤ t := by
  obtain ⟨A, ha, sub, good, miss⟩ := h
  have hc : complete A (1+1) := fun _ hs => RunIoto.two.mpr (good.2.2 hs)
  have h4 : 4 ≤ M.sqrt := Nat.le_sqrt'.mpr hm
  have hsq := Nat.sqrt_le' M
  have small : 8*t ≤ M := by nlinarith
  have he : (M.sqrt - 1)^2 + 2*t ≤ M := by
    have hi : M.sqrt - 1 + 1 = M.sqrt := by omega
    nlinarith
  exact forced_width ha sub hc miss small (Nat.sqrt_le_self _) he

lemma band_count (M R : ℕ) :
    (band M R).card = (M+R).primeCounting - M.primeCounting := by
  have sub : M.primesLE ⊆ (M+R).primesLE := by
    intro x hx
    have h := Nat.mem_primesLE.mp hx
    exact Nat.mem_primesLE.mpr ⟨by omega,h.2⟩
  have eq : band M R = (M+R).primesLE \ M.primesLE := by
    ext p
    simp only [band, mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE, ←not_le]
    tauto
  rw [eq,card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem prime_count (hm : 16 ≤ M) (ht : 2*t ≤ M.sqrt) (h : admits M t) :
    (M+M.sqrt).primeCounting ≤ M.primeCounting + t := by
  have cap := obstruction hm ht h
  rw [band_count] at cap
  omega

#print axioms admits_iff
#print axioms forced_width
#print axioms prime_count
end Toad

