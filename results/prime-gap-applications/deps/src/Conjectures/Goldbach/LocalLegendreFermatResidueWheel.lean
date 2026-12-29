import Conjectures.Goldbach.LocalLegendreFermatCriterion

namespace LocalLegendre.FermatResidueWheel
open Finset FermatWindow DivisorReadout

/-- A reduced class which can be a Fermat difference at center c modulo W. -/
def Possible (W c : ℕ) (x : ZMod W) := IsUnit x ∧ IsSquare ((c:ZMod W)^2-x)
noncomputable def count (W c : ℕ) := Nat.card {x : ZMod W // Possible W c x}

private theorem root_image {p : ℕ} (hp : p.Prime) (c : ℕ) :
    let f := fun t : ℕ => (c:ZMod p)^2-(t:ZMod p)^2
    ((range (p/2+1)).image f).card=p/2+1 ∧
    (∀ x : ZMod p, x∈(range (p/2+1)).image f ↔ IsSquare ((c:ZMod p)^2-x)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := fun t : ℕ => (c:ZMod p)^2-(t:ZMod p)^2
  have pos := hp.pos
  constructor
  · rw [card_image_of_injOn,card_range]
    intro a ha b hb eq
    have al := mem_range.mp ha
    have bl := mem_range.mp hb
    change (c:ZMod p)^2-(a:ZMod p)^2=(c:ZMod p)^2-(b:ZMod p)^2 at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_right_inj.mp eq) with h|h
    · have e := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (by omega : a<p),ZMod.val_natCast_of_lt (by omega : b<p)] using e
    · have hsum : ((a+b:ℕ):ZMod p)=0 := by push_cast; rw [h]; ring
      have dv := (ZMod.natCast_eq_zero_iff ..).mp hsum
      rcases (Nat.eq_zero_or_pos (a+b)) with z|z
      · omega
      · have l := Nat.le_of_dvd z dv; omega
  · intro x
    constructor
    · intro h
      obtain ⟨a,_,e⟩ := mem_image.mp (show x∈(range (p/2+1)).image f from h)
      exact ⟨(a:ZMod p),by dsimp [f] at e; rw [←e]; ring⟩
    · rintro ⟨y,e⟩
      by_cases h : y.val≤p/2
      · refine mem_image.mpr ⟨y.val,mem_range.mpr (by omega),?_⟩
        change (c:ZMod p)^2-(y.val:ZMod p)^2=x
        rw [ZMod.natCast_zmod_val]; linear_combination e
      · have yn : y≠0 := fun z => h (by simp [z])
        let _ : NeZero y := ⟨yn⟩
        have v := ZMod.val_lt y
        have vn := ZMod.val_neg_of_ne_zero y
        refine mem_image.mpr ⟨(-y).val,mem_range.mpr (by omega),?_⟩
        change (c:ZMod p)^2-((-y).val:ZMod p)^2=x
        rw [ZMod.natCast_zmod_val]; linear_combination e

private theorem prime_count {p : ℕ} (hp : p.Prime) (c : ℕ) : count p c=p/2 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let s := (range (p/2+1)).image (fun t : ℕ => (c:ZMod p)^2-(t:ZMod p)^2)
  obtain ⟨sz,mem⟩ := root_image hp c
  have zero : 0∈s := (mem 0).mpr ⟨(c:ZMod p),by ring⟩
  have same (x : ZMod p) : Possible p c x ↔ x∈s.erase 0 := by
    simp only [Possible,mem_erase,mem,isUnit_iff_ne_zero,s]
  have e := Equiv.subtypeEquivRight same
  apply (Nat.card_congr e).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_erase_of_mem zero]
  change s.card=p/2+1 at sz
  omega

private theorem crt_count {a b : ℕ} (co : a.Coprime b) (c : ℕ) :
    count (a*b) c=count a c*count b c := by
  let e := ZMod.chineseRemainder co
  have lifted (x : ZMod (a*b)) : Possible (a*b) c x ↔ Possible a c (e x).1 ∧ Possible b c (e x).2 := by
    have un : IsUnit x ↔ IsUnit (e x) := ⟨fun h => h.map e.toRingHom, fun h => by simpa using h.map e.symm.toRingHom⟩
    have sq : IsSquare ((c:ZMod (a*b))^2-x) ↔ IsSquare ((c:ZMod a)^2-(e x).1) ∧ IsSquare ((c:ZMod b)^2-(e x).2) := by
      constructor
      · rintro ⟨t,eq⟩
        have r := congrArg e eq
        rw [map_sub,map_pow,map_natCast,map_mul] at r
        exact ⟨⟨(e t).1,congrArg Prod.fst r⟩,⟨(e t).2,congrArg Prod.snd r⟩⟩
      · rintro ⟨⟨t,f⟩,⟨u,g⟩⟩
        refine ⟨e.symm (t,u),e.injective ?_⟩
        rw [map_sub,map_pow,map_natCast,map_mul,e.apply_symm_apply]; exact Prod.ext f g
    unfold Possible
    rw [un,Prod.isUnit_iff,sq]; tauto
  let f : {x // Possible (a*b) c x} ≃ {x // Possible a c x} × {x // Possible b c x} :=
    { toFun := fun x => (⟨(e x.1).1,((lifted _).mp x.2).1⟩,⟨(e x.1).2,((lifted _).mp x.2).2⟩)
      invFun := fun x => ⟨e.symm (x.1.1,x.2.1),(lifted _).mpr (by simp [x.1.2,x.2.2])⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  exact (Nat.card_congr f).trans (Nat.card_prod ..)

/-- Exactly one half of the reduced classes survive the square test at
each odd prime, independently of the center (including centers divisible by it). -/
theorem one_center {W : ℕ} (sf : Squarefree W) (odd : ¬2∣W) (c : ℕ) :
    2^W.primeFactors.card*count W c=W.totient := by
  induction W using Nat.recOnMul with
  | zero => exact (odd (dvd_zero _)).elim
  | one =>
    have full (x : ZMod 1) : Possible 1 c x :=
      ⟨by rw [Subsingleton.elim x 1]; exact isUnit_one,⟨0,Subsingleton.elim _ _⟩⟩
    have e : {x : ZMod 1 // Possible 1 c x} ≃ ZMod 1 := Equiv.subtypeUnivEquiv full
    simp [count,Nat.card_congr e,Nat.card_eq_fintype_card]
  | prime p hp =>
    rw [hp.primeFactors,card_singleton,pow_one,prime_count hp,Nat.totient_prime hp]
    omega
  | mul a b ia ib =>
    obtain ⟨co,sa,sb⟩ := Nat.squarefree_mul_iff.mp sf
    have oa : ¬2∣a := fun h => odd (dvd_mul_of_dvd_left h _)
    have ob : ¬2∣b := fun h => odd (dvd_mul_of_dvd_right h _)
    rw [Nat.primeFactors_mul (by rintro rfl; exact oa (dvd_zero _)) (by rintro rfl; exact ob (dvd_zero _)),
      card_union_of_disjoint co.disjoint_primeFactors,pow_add,crt_count co,Nat.totient_mul co,←ia sa oa,←ib sb ob]
    ring

noncomputable def classes (W : ℕ) [NeZero W] (c : ℕ) : Finset (ZMod W) := by
  classical exact univ.filter (Possible W c)

noncomputable def ambiguous (W : ℕ) [NeZero W] (C : Finset ℕ) :=
  C.biUnion (classes W)

private theorem card_classes (W c : ℕ) [NeZero W] : (classes W c).card=count W c := by
  classical
  let e := Equiv.subtypeEquivRight (fun x : ZMod W =>
    show x∈classes W c ↔ Possible W c x by simp [classes])
  exact (Fintype.card_coe _).symm.trans ((Nat.card_eq_fintype_card.symm).trans (Nat.card_congr e))

/-- Uniform in the choice and positions of the centers. -/
theorem union_bound {W : ℕ} [NeZero W] (sf : Squarefree W) (odd : ¬2∣W) (C : Finset ℕ) :
    2^W.primeFactors.card*(ambiguous W C).card ≤ C.card*W.totient := by
  classical
  have h := card_biUnion_le (s:=C) (t:=classes W)
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_sum]
  simp_rw [card_classes,one_center sf odd]
  simp

theorem trial_eq {m D : ℕ} (m1 : m≠1) :
    Rough D m ↔ m.Coprime D.factorial := by
  rw [Nat.coprime_factorial_iff m1]
  constructor
  · intro rough; by_contra! smaller
    exact rough _ (Nat.minFac_prime m1).two_le smaller (Nat.minFac_dvd m)
  · intro big d two small dvd
    exact (big.trans_le (Nat.minFac_le_of_dvd two dvd)).not_ge small

theorem prime_on_clear_class {W n H L m : ℕ} [NeZero W] (cut : 2≤n-H)
    (win : m∈window n) (budget : (H+L)^2≤2*L*(n+1)+L^2)
    (unit : IsUnit (m:ZMod W)) (clear : (m:ZMod W)∉ambiguous W (Ioc n (n+L))) :
    m.Prime ↔ Rough (n-H) m := by
  rw [prime_iff cut win budget]
  apply and_iff_left_of_imp
  intro _
  rintro ⟨j,t,lo,hi,_,eq⟩
  apply clear
  apply mem_biUnion.mpr
  refine ⟨n+j,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,unit,(t:ZMod W),?_⟩
  have f := congrArg (fun x : ℕ => (x:ZMod W)) eq
  push_cast at f ⊢
  linear_combination -f

/-- A given collection of residue classes can occur at most once per
class in each complete block of W consecutive positions, plus a last block. -/
theorem row_class_bound {W : ℕ} [NeZero W] (n : ℕ) (S : Finset (ZMod W)) :
    ((window n).filter (fun m : ℕ => (m:ZMod W)∈S)).card≤S.card*(2*n/W+1) := by
  let f (m : ℕ) := ((m:ZMod W),(m-n^2)/W)
  have bound (m : ℕ) (hm : m∈window n) : (m-n^2)/W < 2*n/W+1 := by
    have hu := (mem_Ioc.mp hm).2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (show m-n^2≤2*n by omega))
  rw [←card_range (2*n/W+1),←card_product]
  apply card_le_card_of_injOn f
  · intro m hm
    exact mem_product.mpr ⟨(mem_filter.mp hm).2,mem_range.mpr (bound _ (mem_filter.mp hm).1)⟩
  · intro a ha b hb eq
    have alo := (mem_Ioc.mp (mem_filter.mp ha).1).1
    have blo := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have e := congrArg Prod.fst eq
    have q := congrArg Prod.snd eq
    change (a:ZMod W)=(b:ZMod W) at e
    change (a-n^2)/W=(b-n^2)/W at q
    have er : ((a-n^2:ℕ):ZMod W)=((b-n^2:ℕ):ZMod W) := by
      rw [Nat.cast_sub alo.le,Nat.cast_sub blo.le,e]
    have rem := congrArg ZMod.val er
    simp only [ZMod.val_natCast] at rem
    have x := Nat.mod_add_div (a-n^2) W
    have y := Nat.mod_add_div (b-n^2) W
    rw [q,rem] at x; omega

#print axioms one_center
#print axioms union_bound
#print axioms prime_on_clear_class
#print axioms row_class_bound
end LocalLegendre.FermatResidueWheel
