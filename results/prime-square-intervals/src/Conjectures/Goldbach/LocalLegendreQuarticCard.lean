module

public import Conjectures.Goldbach.LocalLegendreEllipticCertificate
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
namespace LocalLegendre.EllipticCertificate
open Finset WeierstrassCurve.Affine

theorem quartic_point_count {p A : ℕ} [Fact p.Prime] [(curve (R:=ZMod p) A 0).IsElliptic]
    (odd : p≠2) : (Nat.card (curve (R:=ZMod p) A 0).Point : ℤ) =
    1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x^3+(A : ZMod p)*x)+1) := by
  classical
  let W := curve (R:=ZMod p) A 0
  let f (x : ZMod p) := x^3+(A : ZMod p)*x
  let g (x : ZMod p) : ℤ := quadraticChar (ZMod p) (f x)+1
  have ch : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have eqn (x y : ZMod p) : W.Equation x y ↔ y^2=f x := by simp [W,curve,equation_iff,f]
  have sub : (fun z : ZMod p × ZMod p => W.Equation z.1 z.2) =
      (fun z => z.2^2=f z.1) := funext fun z => propext (eqn z.1 z.2)
  let eq := W.pointEquiv.trans (Equiv.optionCongr
    ((Equiv.subtypeEquivProp sub).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun (x y : ZMod p) => y^2=f x))))
  let : Fintype W.Point := Fintype.ofEquiv _ eq.symm
  have form := Nat.card_congr eq
  change Nat.card W.Point=Nat.card (Option (Σ x : ZMod p, {y : ZMod p // y^2=f x})) at form
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma] at form
  rw [Nat.card_eq_fintype_card,form,Nat.cast_add,Nat.cast_one,Nat.cast_sum,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simpa [g,Fintype.card_subtype] using quadraticChar_card_sqrts ch (f x)

/-- Modulo four point count on a quartic twist with a single rational
two-torsion point, when minus one is a square in the ground field. -/
theorem quartic_card {p A : ℕ} [Fact p.Prime] [(curve (R:=ZMod p) A 0).IsElliptic]
    (odd : p≠2) (minus : IsSquare (-1 : ZMod p)) (ns : ¬IsSquare (-(A : ZMod p))) :
    Nat.card (curve (R:=ZMod p) A 0).Point % 4=2 := by
  classical
  let W := curve (R:=ZMod p) A 0
  let f (x : ZMod p) := x^3+(A : ZMod p)*x
  let g (x : ZMod p) : ℤ := quadraticChar (ZMod p) (f x)+1
  have count : (Nat.card W.Point : ℤ)=1+∑ x,g x := quartic_point_count odd
  have fne {x : ZMod p} (hx : x≠0) : f x≠0 := by
    intro z
    have e : x*(x^2+A)=0 := by convert z using 1; dsimp [f]; ring
    have t := (mul_eq_zero.mp e).resolve_left hx
    apply ns
    exact ⟨x,by linear_combination -t⟩
  have gs (x : ZMod p) : g (-x)=g x := by
    have eq : f (-x)=(-1)*f x := by dsimp [f]; ring
    simp only [g,eq,map_mul,one_mul,(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr minus]
  have off : ∑ x∈(univ.erase (0:ZMod p)), (g x : ZMod 4)=0 := by
    apply Finset.sum_involution (fun x _ => -x)
    · intro x mem
      have hx := ne_of_mem_erase mem
      rw [gs]
      rcases quadraticChar_dichotomy (fne hx) with e|e <;> simp only [g,e] <;> decide
    · intro x mem _ eq
      have h2 : (2:ZMod p)≠0 := by
        have hp : p.Prime := Fact.out
        have pn := hp.two_le
        change ((2:ℕ):ZMod p)≠0
        rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
        intro div
        rcases (Nat.dvd_prime Nat.prime_two).mp div with h|h <;> omega
      exact ne_of_mem_erase mem ((mul_eq_zero.mp (show (2:ZMod p)*x=0 by linear_combination -eq)).resolve_left h2)
    · intros; exact neg_neg _
    · intro x mem
      exact mem_erase.mpr ⟨neg_ne_zero.mpr (ne_of_mem_erase mem),mem_univ _⟩
  have zero : g 0=1 := by simp [g,f]
  have res : (Nat.card W.Point : ZMod 4)=2 := by
    have c := congrArg (fun z : ℤ => (z : ZMod 4)) count
    push_cast at c
    rw [←sum_erase_add _ _ (mem_univ (0 : ZMod p)),off,zero] at c
    simpa only [Int.cast_one,zero_add,one_add_one_eq_two] using c
  exact congrArg ZMod.val res

/-- A single full-order point determines the entire group size when the
elementary bound leaves only two possible multiples and the residue excludes
twice the order. The last arithmetic check is Euler's criterion. -/
theorem quartic_full_card {p A R : ℕ} [Fact p.Prime] [(curve (R:=ZMod p) A 0).IsElliptic]
    (z : (curve (R:=ZMod p) A 0).Point) (ord : addOrderOf z=R)
    (large : 2*p+1<3*R) (res : R%4=2) (pmod : p%4=1) (apos : 0<A) (alt : A<p)
    (euler : Nat.powMod (p-A) (p/2) p ≠ 1%p) : Nat.card (curve (R:=ZMod p) A 0).Point=R := by
  have odd : p≠2 := by omega
  have minus : IsSquare (-1 : ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by simp [pmod])
  have ne : ((p-A : ℕ) : ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have negA : ((p-A : ℕ) : ZMod p)= -(A : ZMod p) := by simp [Nat.cast_sub alt.le]
  have ns : ¬IsSquare (-(A : ZMod p)) := by
    rw [←negA,FiniteField.isSquare_iff (by rwa [ZMod.ringChar_zmod_n]) ne,ZMod.card]
    intro eq
    apply euler
    have cast : ((Nat.powMod (p-A) (p/2) p : ℕ) : ZMod p)=(1 : ℕ) := by
      simpa only [Nat.powMod_def,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using eq
    exact (Nat.mod_eq_of_lt (by rw [Nat.powMod_def]; exact Nat.mod_lt _ (by omega))).symm.trans
      ((ZMod.natCast_eq_natCast_iff' ..).mp cast)
  have mod := quartic_card odd minus ns
  obtain ⟨fin,cap⟩ := card_bound A 0 p
  have div := addOrderOf_dvd_natCard z
  rw [ord] at div
  obtain ⟨k,hk⟩ := div
  have lim : k<3 := by
    by_contra! hi
    have := Nat.mul_le_mul_left R hi
    nlinarith only [this,large,hk,cap]
  interval_cases k <;> simp_all [Nat.mul_mod]

#print axioms quartic_full_card
end LocalLegendre.EllipticCertificate
