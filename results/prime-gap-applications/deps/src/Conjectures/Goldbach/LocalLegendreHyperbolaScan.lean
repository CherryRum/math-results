module

public import Conjectures.Goldbach.LocalLegendreHyperbolaPrime

@[expose] public section
namespace LocalGoldbach.ConicBox

def firstY (n x : ℕ) := ((n^2+x^2)/2).sqrt+1

def value (n x : ℕ) := 2*(firstY n x)^2-x^2

private theorem first_strict (n x : ℕ) : n^2+x^2 < 2*(firstY n x)^2 := by
  have h := Nat.lt_succ_sqrt' ((n^2+x^2)/2)
  rw [Nat.succ_eq_add_one] at h
  change _ < 2*(((n^2+x^2)/2).sqrt+1)^2
  omega

/-- In an open square window each column intersects the hyperbolas at most once,
and an integer square root specifies the only possible ordinate. -/
theorem ordinate {n m x y : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (h : Hyperbola m x y) :
    y=firstY n x ∧ value n x=m := by
  unfold Hyperbola at h
  let t := firstY n x
  have ht : n^2+x^2 < 2*t^2 := first_strict n x
  have hl : t ≤ y := by
    change ((n^2+x^2)/2).sqrt+1 ≤ y
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    omega
  have hn : n < 2*t := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2]
  have he : y=t := by
    by_contra hne
    have hy : t+1 ≤ y := by omega
    nlinarith only [Nat.pow_le_pow_left hy 2,ht,hi,h,hn]
  exact ⟨he,by unfold value; change 2*t^2-x^2=m; rw [←he]; omega⟩

/-- The preimages are computed with integer arithmetic and contain no primality test. -/
def columns (n m : ℕ) : Finset ℕ := (Finset.range (n+1)).filter fun x =>
  firstY n x ≤ n ∧ value n x=m

theorem mem_columns {n m x : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) :
    x ∈ columns n m ↔ x ≤ n ∧ ∃ y ≤ n, Hyperbola m x y := by
  simp only [columns,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hx,hy,hm⟩
    refine ⟨hx,firstY n x,hy,?_⟩
    unfold value at hm
    unfold Hyperbola
    have := first_strict n x
    omega
  · rintro ⟨hx,y,hy,h⟩
    obtain ⟨he,hv⟩ := ordinate lo hi h
    exact ⟨hx,he ▸ hy,hv⟩

def columnTest (n m : ℕ) : Bool := (columns n m).card == 1 &&
  decide (∃ x ∈ columns n m, x.Coprime (firstY n x))

theorem columnTest_iff {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (hm : 2<m)
    (h8 : m%8=1 ∨ m%8=7) : columnTest n m = true ↔ m.Prime := by
  rw [prime_iff_unique_hyperbola lo hi hm h8]
  simp only [columnTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨hcard,a,ha,hcop⟩
    obtain ⟨hax,b,hby,hrep⟩ := (mem_columns lo hi).mp ha
    have hy := (ordinate lo hi hrep).1
    refine ⟨a,b,hax,hby,hrep,hy ▸ hcop,?_⟩
    intro x y hx hy' hxy
    have hxmem := (mem_columns lo hi).mpr ⟨hx,y,hy',hxy⟩
    have ha' := Finset.card_eq_one.mp hcard
    obtain ⟨z,hz⟩ := ha'
    rw [hz,Finset.mem_singleton] at hxmem ha
    exact ⟨by omega,by rw [(ordinate lo hi hxy).1,hxmem,←ha,←hy]⟩
  · rintro ⟨a,b,ha,hb,hrep,hcop,huniq⟩
    have hmem := (mem_columns lo hi).mpr ⟨ha,b,hb,hrep⟩
    refine ⟨Finset.card_eq_one.mpr ⟨a,?_⟩,a,hmem,(ordinate lo hi hrep).1 ▸ hcop⟩
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨hx,y,hy,hxy⟩ := (mem_columns lo hi).mp hx
      exact (huniq _ _ hx hy hxy).1
    · rintro rfl; exact hmem

/-- In (100,121) the residue class 7 mod 8 exhibits one, zero and two points.
In (49,64), 63 illustrates why the sole point must also be primitive. -/
theorem examples :
    (columns 10 103).card=1 ∧ (columns 10 111).card=0 ∧ (columns 10 119).card=2 ∧
    (columns 7 63).card=1 ∧ 3 ∈ columns 7 63 ∧ firstY 7 3 = 6 ∧ columnTest 7 63 = false ∧ columnTest 10 103 = true := by
  decide +kernel

#print axioms columnTest_iff
#print axioms examples
end LocalGoldbach.ConicBox
