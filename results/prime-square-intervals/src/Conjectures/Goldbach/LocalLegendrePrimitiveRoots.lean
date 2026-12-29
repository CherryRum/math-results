module

public import Conjectures.Goldbach.LocalLegendreCollisionBound

@[expose] public section
namespace LocalGoldbach.PrimitiveRoots
open Finset ConicBox LegendreConic CollisionBound

def hits {m : ℕ} (r : ZMod m) (x y : ℕ) : Prop :=
  (x:ZMod m)=r*y ∨ (x:ZMod m)= -(r*y)

private theorem coprime_on_line {m x y : ℕ} (hm : 0<m) (p : Hyperbola m x y)
    {r : ZMod m} (hr : r^2=2) (he : (x:ZMod m)=r*y) : x.Coprime y := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let R : ℤ := r.val
  have red : (R:ZMod m)=r := by simp [R]
  have dv : (m:ℤ) ∣ (x:ℤ)-R*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rw [red,he,sub_self]
  have ds : (m:ℤ) ∣ R^2-2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rw [red,hr,sub_self]
  obtain ⟨k,hk⟩ := dv
  obtain ⟨h,hh⟩ := ds
  have hn := p
  unfold Hyperbola at hn
  zify at hn
  have id : (h*(y:ℤ)^2+2*R*y*k+(m:ℤ)*k^2)= -1 := by
    apply Int.eq_of_mul_eq_mul_left (show (m:ℤ)≠0 by omega)
    linear_combination hn - ((x:ℤ)+R*y+m*k)*hk - (y:ℤ)^2*hh
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨(x:ℤ)*k^2,-h*y-2*R*k-2*y*k^2,?_⟩
  linear_combination -id+k^2*hn

private theorem root_point {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2)
    (r : ZMod m) (hr : r^2=2) : ∃ x∈columns n m, x.Coprime (firstY n x) ∧ hits r x (firstY n x) := by
  obtain ⟨a,b,ha,hb,hn,he⟩ := short_vector hi (by omega) r
  have hd : (m:ℤ) ∣ (a.natAbs:ℤ)^2-2*(b.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rw [he,mul_pow,hr,sub_self]
  have hp := hyperbola_level lo ha hb (by simpa using hn) hd
  have hmem := (mem_columns lo hi).mpr ⟨ha,_,hb,hp⟩
  have line : hits r a.natAbs b.natAbs := by
    have sign (z : ℤ) : (z:ZMod m)=(z.natAbs:ZMod m) ∨ (z:ZMod m)= -(z.natAbs:ZMod m) := by
      rcases (show z=(z.natAbs:ℤ) ∨ z= -(z.natAbs:ℤ) by omega) with h|h
      · left; simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ZMod m)) h
      · right; simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun i : ℤ => (i:ZMod m)) h
    rcases sign a with h|h <;> rcases sign b with j|j <;> rw [h,j] at he <;>
      unfold hits <;> first | exact Or.inl (by linear_combination he) | exact Or.inr (by linear_combination he) |
        exact Or.inl (by linear_combination -he) | exact Or.inr (by linear_combination -he)
  refine ⟨_,hmem,?_⟩
  rw [←(ordinate lo hi hp).1]
  refine ⟨?_,line⟩
  rcases line with h|h
  · exact coprime_on_line (by omega) hp hr h
  · apply coprime_on_line (r:= -r) (by omega) hp (by simpa using hr)
    simpa using h

private theorem same_column {n m a b x y : ℕ} (lo : n^2<m) (ha : a≤n) (hb : b≤n)
    (hx : x≤n) (hy : y≤n) (p : Hyperbola m a b) (q : Hyperbola m x y)
    (r : ZMod m) (h : hits r a b) (j : hits r x y) : x=a := by
  have eq : ((x:ZMod m)*b)=(a:ZMod m)*y ∨ ((x:ZMod m)*b)= -((a:ZMod m)*y) := by
    rcases h with h|h <;> rcases j with j|j <;> rw [h,j] <;>
      first | (left; ring1) | (right; ring1)
  have h1 : x*b<m := (Nat.mul_le_mul hx hb).trans_lt (by simpa [pow_two] using lo)
  have h2 : a*y<m := (Nat.mul_le_mul ha hy).trans_lt (by simpa [pow_two] using lo)
  apply (fun e => (det_zero_unique (by omega) p q e).1)
  rcases eq with he|he
  · have ht := (ZMod.natCast_eq_natCast_iff' (x*b) (a*y) m).mp (by push_cast; exact he)
    simpa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using ht
  · have hd : m ∣ x*b+a*y := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination he)
    obtain ⟨k,hk⟩ := hd
    have hk' : k<2 := by by_contra! hh; nlinarith [Nat.mul_le_mul_left m hh]
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp only [Nat.mul_zero] at hk; omega
    · simp at hk
      exfalso
      apply prime_times_not_square (a:=2*b*y+a*x) Nat.prime_three (by omega : m≠0)
      have hid : (2*b*y+a*x)^2=m^2+2*(x*b+a*y)^2 := by
        unfold Hyperbola at p q
        zify at p q ⊢
        linear_combination -(2*(y:ℤ)^2-x^2)*p-(m:ℤ)*q
      rw [hid,hk]; ring

def marked (n m : ℕ) := (columns n m).filter fun x => x.Coprime (firstY n x)

private theorem two_per_point {n m : ℕ} [NeZero m] (lo : n^2<m) (hi : m<(n+1)^2)
    (hm : 2<m) (ho : Odd m) {x : ℕ} (hx : x∈marked n m) :
    ∃ r : ZMod m, r≠ -r ∧ r^2=2 ∧ ∀ s : ZMod m,
      hits s x (firstY n x) ↔ s=r ∨ s= -r := by
  obtain ⟨hh,hcop⟩ := mem_filter.mp hx
  obtain ⟨_,y,_,hp⟩ := (mem_columns lo hi).mp hh
  have hy := (ordinate lo hi hp).1
  rw [←hy] at hcop ⊢
  have hunit : IsUnit (y:ZMod m) := by
    apply (ZMod.isUnit_iff_coprime ..).mpr
    apply Nat.coprime_of_dvd
    intro q hq hqy hqm
    have hd : q ∣ x^2+m := hp ▸ dvd_mul_of_dvd_right (dvd_pow hqy (by decide : 2≠0)) _
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt (hq.dvd_of_dvd_pow ((Nat.dvd_add_left hqm).mp hd)) hqy) hcop
  let r := (x:ZMod m)*(↑(hunit.unit⁻¹):ZMod m)
  have he : r*y=(x:ZMod m) := by
    have hh : (↑(hunit.unit⁻¹):ZMod m)*y=1 := by simpa only [hunit.unit_spec] using hunit.unit.inv_mul
    dsimp [r]; rw [mul_assoc,hh,mul_one]
  have hr : r^2=2 := by
    apply (hunit.pow 2).mul_right_cancel
    rw [←mul_pow,he]
    unfold Hyperbola at hp
    simpa using congrArg (fun i : ℕ => (i:ZMod m)) hp
  have u2 : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr ho)
  have ur : IsUnit r := isUnit_of_mul_isUnit_left (show IsUnit (r*r) by simpa only [←pow_two,hr] using u2)
  refine ⟨r,?_,hr,?_⟩
  · intro eq
    have hz : (2:ZMod m)*r=0 := by rw [two_mul]; linear_combination eq
    have h2 := ur.mul_right_cancel (show (2:ZMod m)*r=0*r by simpa using hz)
    have hd := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have := Nat.le_of_dvd (by decide) hd
    omega
  · intro s
    constructor
    · rintro (h|h)
      · left; exact hunit.mul_right_cancel (h.symm.trans he.symm)
      · right; apply hunit.mul_right_cancel; rw [neg_mul,he]; linear_combination h
    · rintro (rfl|rfl)
      · exact Or.inl he.symm
      · right; simp [he]

/-- Each primitive column accounts for exactly two modular square roots of
two. Multiplicities include all prime powers and all nonsquarefree centres. -/
theorem count_eq {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (hm : 2<m) (ho : Odd m) :
    rootCount m 2=2*(marked n m).card := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let roots := univ.filter fun r : ZMod m => r^2=2
  have card : rootCount m 2=roots.card := by
    unfold rootCount
    rw [Nat.card_eq_fintype_card]
    simp [roots,Fintype.card_subtype]
  let edge (r : ZMod m) (x : ℕ) : ℕ := if hits r x (firstY n x) then 1 else 0
  have byRoot (r : ZMod m) (hr : r∈roots) : ∑ x ∈ marked n m, edge r x=1 := by
    obtain ⟨u,hu,hc,hit⟩ := root_point lo hi r (mem_filter.mp hr).2
    have hu' : u∈marked n m := mem_filter.mpr ⟨hu,hc⟩
    rw [show (∑ x ∈ marked n m, edge r x)=edge r u from sum_eq_single_of_mem u hu' (by
      intro x hx hne
      apply ite_eq_right
      intro h
      obtain ⟨ha,b,hb,p⟩ := (mem_columns lo hi).mp hu
      obtain ⟨hx',y,hy,q⟩ := (mem_columns lo hi).mp (mem_filter.mp hx).1
      exact hne (same_column lo ha hb hx' hy p q r ((ordinate lo hi p).1 ▸ hit) ((ordinate lo hi q).1 ▸ h)))]
    simp [edge,hit]
  have byCol (x : ℕ) (hx : x∈marked n m) : ∑ r ∈ roots, edge r x=2 := by
    obtain ⟨r,hne,hr,hit⟩ := two_per_point lo hi hm ho hx
    have hs : roots.filter (fun s => hits s x (firstY n x))={r,-r} := by
      ext s
      simp only [roots,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,hit]
      constructor
      · exact And.right
      · rintro (rfl|rfl) <;> simp [hr]
    simp only [edge,sum_boole]
    rw [hs]; simp [hne]
  rw [card]
  calc
    _ = ∑ r ∈ roots, ∑ x ∈ marked n m, edge r x := by
      rw [sum_congr rfl byRoot]; simp
    _ = ∑ x ∈ marked n m, ∑ r ∈ roots, edge r x := sum_comm
    _ = _ := by rw [sum_congr rfl byCol]; simp [mul_comm]

private theorem even_roots (m : ℕ) (hm : 1<m) (ho : Odd m) {d : ℤ}
    (hd : d= -1 ∨ d= -2 ∨ d=2) : 2 ∣ rootCount m d := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let F := {r : ZMod m // r^2=(d:ZMod m)}
  let neg (r : F) : F := ⟨-r.val,by simpa using r.prop⟩
  have inv (r : F) : neg (neg r)=r := Subtype.ext (neg_neg _)
  have sep (r : F) : r.val.val ≠ (neg r).val.val := by
    intro he
    have same : r.val= -r.val := ZMod.val_injective m he
    have hz : (2:ZMod m)*r.val=0 := by rw [two_mul]; linear_combination same
    have u2 : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr ho)
    have r0 : r.val=0 := u2.mul_left_cancel (by simpa using hz : (2:ZMod m)*r.val=2*0)
    have h2 := r.prop
    rw [r0,zero_pow (by decide),eq_comm] at h2
    have nz : (2:ZMod m)≠0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 m).mp hz
      obtain ⟨k,hk⟩ := ho
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    have : Fact (1<m) := ⟨hm⟩
    rcases hd with rfl|rfl|rfl
    · exact one_ne_zero (α:=ZMod m) (by simpa only [Int.cast_neg,Int.cast_one,neg_eq_zero] using h2)
    · exact nz (by simpa only [Int.cast_neg,Int.cast_ofNat,neg_eq_zero] using h2)
    · exact nz (by simpa only [Int.cast_ofNat] using h2)
  let P (r : F) := r.val.val < (neg r).val.val
  let L := univ.filter P
  let U := univ.filter (fun r => ¬P r)
  have flip (r : F) : P (neg r) ↔ ¬P r := by
    dsimp only [P]; rw [inv]; have := sep r; omega
  have card : L.card=U.card := by
    apply card_bij' (fun r _ => neg r) (fun r _ => neg r)
    · intro r hr; exact mem_filter.mpr ⟨mem_univ _,fun h => (flip r).mp h (mem_filter.mp hr).2⟩
    · intro r hr; exact mem_filter.mpr ⟨mem_univ _,(flip r).mpr (mem_filter.mp hr).2⟩
    · intro r _; exact inv r
    · intro r _; exact inv r
  have ht := card_filter_add_card_filter_not (s:=univ) P
  change L.card+U.card=univ.card at ht
  have eq : rootCount m d=(univ : Finset F).card := by simp [rootCount,F,Nat.card_eq_fintype_card]
  rw [eq,←ht,card]; exact ⟨U.card,by omega⟩

theorem four_dvd_of_not_prime_power (m : ℕ) (hm : 1<m) (ho : Odd m) (hn : ¬IsPrimePow m)
    {d : ℤ} (hd : d= -1 ∨ d= -2 ∨ d=2) : 4 ∣ rootCount m d := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk => exact (hn ⟨p,k,Nat.prime_iff.mp hp,hk,rfl⟩).elim
  | coprime a b ha hb hc _ _ =>
    rw [rootCount_mul hc]
    exact Nat.mul_dvd_mul (even_roots a ha (ho.of_dvd_nat (dvd_mul_right _ _)) hd)
      (even_roots b hb (ho.of_dvd_nat (dvd_mul_left _ _)) hd)

/-- Off proper powers, one bit of the primitive count suffices even when
the centre contains repeated prime factors. -/
theorem parity_test {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (h7 : m%8=7)
    (noPow : ∀ a k : ℕ, 2≤k → m≠a^k) :
    Odd (marked n m).card ↔ m.Prime := by
  have hm : 2<m := by omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have count := count_eq lo hi hm ho
  constructor
  · intro odd
    by_contra notPrime
    have hnot : ¬IsPrimePow m := by
      rintro ⟨p,k,hp,hk,he⟩
      by_cases ek : k=1
      · subst k; simp at he; subst m; exact notPrime (Nat.prime_iff.mpr hp)
      · exact noPow p k (by omega) he.symm
    have := four_dvd_of_not_prime_power m (by omega) ho hnot (d:=2) (by simp)
    rw [count] at this
    obtain ⟨a,ha⟩ := odd
    omega
  · intro hp
    have roots := (slope_counts_of_prime hp ho)
    simp only [Prod.mk.injEq] at roots
    have he := roots.2.2
    rw [ite_eq_left (Or.inr h7),count] at he
    exact Nat.odd_iff.mpr (by omega)

#print axioms parity_test
#print axioms count_eq
end LocalGoldbach.PrimitiveRoots
