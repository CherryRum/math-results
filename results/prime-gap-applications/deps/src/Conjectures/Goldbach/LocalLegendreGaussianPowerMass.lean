module

public import Conjectures.Goldbach.LocalLegendreGaussianPowers
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section
namespace LocalLegendre.GaussianPowers
open Finset ArithmeticFunction

/-- A prime vertical leg of a right triangle cannot be its longer leg
(except for the degenerate triangle). -/
theorem not_square {x y : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime) (z : ℕ) :
    x^2+y^2≠z^2 := by
  intro sq
  have xz : x<z := by by_contra! h; nlinarith only [Nat.pow_le_pow_left h 2,sq,py.two_le,Nat.pow_le_pow_left py.two_le 2]
  have yz : y<z := by by_contra! h; nlinarith only [Nat.pow_le_pow_left h 2,sq,Nat.pow_le_pow_left xp 2]
  have small : z<2*y := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2,Nat.pow_le_pow_left xy.le 2,sq,Nat.pow_le_pow_left py.two_le 2]
  have sub := Nat.sub_add_cancel xz.le
  have fact : (z+x)*(z-x)=y^2 := by nlinarith only [sq,congrArg (fun v:ℕ => (z+x)*v) sub]
  obtain ⟨k,le,eq⟩ := (Nat.dvd_prime_pow py).mp (show z+x∣y^2 from ⟨z-x,fact.symm⟩)
  have yl : 3≤y := by
    by_contra! h
    have ey : y=2 := by have := py.two_le; omega
    have ex : x=1 := by omega
    rw [ey,ex] at sq
    have eqz : z=3 := by omega
    norm_num [eqz] at sq
  have hi := Nat.mul_le_mul_left y yl
  interval_cases k <;> norm_num at eq <;> nlinarith only [eq,hi,xy,small,yz,py.two_le]

theorem odd_power_norm {x y p k : ℕ} (yo : Odd y) (pp : p.Prime) (hk : 2≤k)
    (pow : x^2+y^2=p^k) : Odd (x^2+y^2) := by
  rw [pow]
  apply Odd.pow
  apply pp.odd_of_ne_two
  rintro rfl
  obtain ⟨d,rfl⟩ : ∃ d, k=2+d := ⟨k-2,by omega⟩
  rw [pow_add] at pow
  have ye : y^2%4=1 := by obtain ⟨j,rfl⟩ := yo; ring_nf; omega
  have xe : x^2%4=0 ∨ x^2%4=1 := by
    rw [Nat.pow_mod]
    have le := Nat.mod_lt x (by decide : 0<4)
    interval_cases x%4 <;> decide
  have diff : (x^2+y^2)%4=0 := by rw [pow]; omega
  rw [Nat.add_mod] at diff
  omega

def normValue (v : ℕ × ℕ) := v.1^2+v.2^2

/-- Both coordinates are absolute, so conjugating the Gaussian root or
changing its sign leaves this pair unchanged. -/
def rootPair (a k : ℕ) : ℕ × ℕ :=
  let z : GaussianInt := ⟨a,1⟩
  ((z^k).re.natAbs,(z^k).im.natAbs)

theorem rootPair_eq {w : GaussianInt} (im : w.im.natAbs=1) (k : ℕ) :
    rootPair w.re.natAbs k=((w^k).re.natAbs,(w^k).im.natAbs) := by
  let z : GaussianInt := ⟨w.re.natAbs,1⟩
  have ia : |w.im|=(1:ℤ) := by rw [←Int.natCast_natAbs,im]; rfl
  have ic := abs_eq (by decide : (0:ℤ)≤1) |>.mp ia
  have rc : w.re=(w.re.natAbs:ℤ) ∨ w.re= -(w.re.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]; rcases le_total 0 w.re with h|h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_nonpos h,neg_neg])
  have four : w=z ∨ w=star z ∨ w= -z ∨ w= -(star z) := by
    rcases rc with r|r <;> rcases ic with i|i
    · exact Or.inl (Zsqrtd.ext r i)
    · exact Or.inr (Or.inl (Zsqrtd.ext r i))
    · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext r (by simpa [z] using i))))
    · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext r i)))
  change ((z^k).re.natAbs,(z^k).im.natAbs)=_
  rcases four with e|e|e|e <;> conv_rhs => rw [e]
  · simp [←star_pow]
  · rcases Nat.even_or_odd k with h|h <;> simp [h.neg_pow]
  · rcases Nat.even_or_odd k with h|h <;> simp [h.neg_pow,←star_pow]

/-- A catalogue of possible coordinate pairs for all nonprime prime powers
up to X in the eligible half of the first quadrant. -/
def catalogue (L : ℕ) := ((range (2*L+1)) ×ˢ (range (L+1))).image (fun z => rootPair z.1 z.2)

theorem catalogue_card (L : ℕ) : (catalogue L).card≤(2*L+1)*(L+1) :=
  Finset.card_image_le.trans (by simp)

theorem classify {x y X : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime) (yo : Odd y)
    (size : x^2+y^2≤X) (weight : vonMangoldt (x^2+y^2)≠0) (bad : ¬(x^2+y^2).Prime) :
    ∃ a k p : ℕ, p.Prime ∧ 3≤k ∧ Odd k ∧ k≤Nat.log 2 X ∧
      p=a^2+1 ∧ p≤2*k^2 ∧ x^2+y^2=p^k ∧ rootPair a k=(x,y) := by
  obtain ⟨p,k,pp,kp,eq⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp weight)
  have kn : k≠1 := by rintro rfl; rw [pow_one] at eq; exact bad (eq ▸ pp)
  have ko : Odd k := by
    rcases Nat.even_or_odd k with ⟨j,rfl⟩|h
    · exact False.elim (not_square xp xy py (p^j) (by rw [←eq,pow_add,pow_two]))
    · exact h
  have hk : 3≤k := by obtain ⟨j,h⟩ := ko; omega
  have lg : k≤Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by
    have := Nat.pow_le_pow_left pp.two_le k; omega)
  obtain ⟨w,wh,im,form,cap⟩ := thin_base xp xy py (odd_power_norm yo pp (by omega) eq.symm) hk ko eq.symm
  exact ⟨_,_,_,pp,hk,ko,lg,form,cap,eq.symm,by simpa [wh,point] using rootPair_eq im k⟩

theorem catalogue_mem {x y X : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime) (yo : Odd y)
    (size : x^2+y^2≤X) (weight : vonMangoldt (x^2+y^2)≠0) (bad : ¬(x^2+y^2).Prime) :
    (x,y)∈catalogue (Nat.log 2 X) := by
  obtain ⟨a,k,p,_,_,_,lg,form,cap,_,eq⟩ := classify xp xy py yo size weight bad
  have al : a≤2*k := by by_contra! h; nlinarith only [Nat.pow_le_pow_left h.le 2,form,cap]
  exact mem_image.mpr ⟨(a,k),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,eq⟩

def exceptionalRows (X : ℕ) :=
  (catalogue (Nat.log 2 X)).image (fun v => (normValue v).sqrt)

theorem row_count (X : ℕ) : (exceptionalRows X).card≤
    (2*Nat.log 2 X+1)*(Nat.log 2 X+1) :=
  card_image_le.trans (catalogue_card _)

theorem outside_rows {x y X : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime) (yo : Odd y)
    (size : x^2+y^2≤X) (clean : (x^2+y^2).sqrt∉exceptionalRows X) :
    vonMangoldt (x^2+y^2)≠0 ↔ (x^2+y^2).Prime := by
  refine ⟨?_,fun p => vonMangoldt_ne_zero_iff.mpr p.isPrimePow⟩
  intro w
  by_contra b
  exact clean (mem_image_of_mem (fun v => (normValue v).sqrt) (catalogue_mem xp xy py yo size w b))

/-- A single deletion from the ordinate set removes all compound powers
through X, simultaneously in every row and at every angle with 0 < x < y. -/
def excludedOrdinates (X : ℕ) := (catalogue (Nat.log 2 X)).image Prod.snd
def clean (X : ℕ) (B : Finset ℕ) := B \ excludedOrdinates X

theorem deletion_cost (X : ℕ) (B : Finset ℕ) :
    B.card≤(clean X B).card+(2*Nat.log 2 X+1)*(Nat.log 2 X+1) := by
  have sub : B⊆clean X B ∪ excludedOrdinates X := by
    intro b hb
    by_cases h : b∈excludedOrdinates X
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,h⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans (catalogue_card _)) _))

theorem clean_weight {x y X : ℕ} {B : Finset ℕ} (xp : 0<x) (xy : x<y)
    (py : y.Prime) (yo : Odd y) (size : x^2+y^2≤X) (hy : y∈clean X B) :
    vonMangoldt (x^2+y^2)=if (x^2+y^2).Prime then Real.log (x^2+y^2 : ℕ) else 0 := by
  by_cases p : (x^2+y^2).Prime
  · simp [p,vonMangoldt_apply_prime p]
  · simp only [p, ite_false]
    by_contra w
    exact (mem_sdiff.mp hy).2 (mem_image_of_mem Prod.snd (catalogue_mem xp xy py yo size w p))

noncomputable def noiseBudget (X : ℕ) : ℝ :=
  let L := Nat.log 2 X
  ((2*L+1)*(L+1) : ℕ)*Real.log (max 2 (2*L^2) : ℕ)

theorem weighted_bound (S : Finset (ℕ × ℕ)) {X : ℕ}
    (eligible : ∀ v∈S, 0<v.1 ∧ v.1<v.2 ∧ v.2.Prime ∧ Odd v.2 ∧ normValue v≤X) :
    (∑ v∈S, vonMangoldt (normValue v)) ≤
      ((S.filter (fun v => (normValue v).Prime)).card:ℝ)*Real.log X + noiseBudget X := by
  classical
  let L := Nat.log 2 X
  let B := max 2 (2*L^2)
  let P := S.filter (fun v => (normValue v).Prime)
  let F := S.filter (fun v => ¬(normValue v).Prime ∧ vonMangoldt (normValue v)≠0)
  have bpos : (0:ℝ)≤Real.log (B:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1≤B by dsimp [B]; omega))
  have inc : F⊆catalogue L := by
    intro v hv
    obtain ⟨mem,bad,w⟩ := mem_filter.mp hv
    obtain ⟨xp,xy,py,yo,sz⟩ := eligible v mem
    exact catalogue_mem xp xy py yo sz w bad
  have fsum : (∑ v∈F, vonMangoldt (normValue v))≤noiseBudget X := by
    calc
      _ ≤ ∑ _v∈F, Real.log (B:ℕ) := by
        apply sum_le_sum
        intro v hv
        obtain ⟨mem,bad,weight⟩ := mem_filter.mp hv
        obtain ⟨xp,xy,py,yo,sz⟩ := eligible v mem
        obtain ⟨a,k,p,pp,hk,_,lg,_,cap,pow,_⟩ := classify xp xy py yo sz weight bad
        rw [normValue,pow,vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime pp]
        apply Real.log_le_log (by exact_mod_cast pp.pos)
        exact_mod_cast (show p≤B by
          have := Nat.pow_le_pow_left lg 2
          dsimp [B,L]; omega)
      _ = (F.card:ℝ)*Real.log (B:ℕ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card inc).trans (catalogue_card L)) bpos
  have psum : (∑ v∈P, vonMangoldt (normValue v))≤P.card*Real.log X := by
    calc
      _ ≤ ∑ _v∈P, Real.log X := by
        apply sum_le_sum
        intro v hv
        obtain ⟨mem,pp⟩ := mem_filter.mp hv
        rw [vonMangoldt_apply_prime pp]
        exact Real.log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast (eligible v mem).2.2.2.2)
      _ = _ := by simp
  have dis : Disjoint P F := disjoint_left.mpr fun v hp hf => (mem_filter.mp hf).2.1 (mem_filter.mp hp).2
  have sub : P∪F⊆S := union_subset (filter_subset ..) (filter_subset ..)
  have sum := sum_subset (f:=fun v => vonMangoldt (normValue v)) sub (by
    intro v mem outside
    by_contra weight
    by_cases pp : (normValue v).Prime
    · exact outside (mem_union_left _ (mem_filter.mpr ⟨mem,pp⟩))
    · exact outside (mem_union_right _ (mem_filter.mpr ⟨mem,pp,weight⟩)))
  rw [sum_union dis] at sum
  rw [←sum]
  exact add_le_add psum fsum

#print axioms clean_weight
#print axioms deletion_cost
#print axioms outside_rows
#print axioms weighted_bound
#print axioms classify
#print axioms catalogue_mem
end LocalLegendre.GaussianPowers
