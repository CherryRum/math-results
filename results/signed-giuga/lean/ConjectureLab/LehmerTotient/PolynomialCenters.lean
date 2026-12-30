module

public import ConjectureLab.LehmerTotient.InverseGraph
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! A uniform reduction of polynomial divisibility to one of finitely
many ordinary linear divisibility conditions. No assumption of simple
roots is needed, even at primes dividing the discriminant. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.Graph
open Polynomial

private theorem transfer {a b u v : ℕ} (P : ℤ[X]) (he : a ≡ b [MOD v])
    (hu : u ∣ v) (h : (u:ℤ) ∣ P.eval (b:ℤ)) : (u:ℤ) ∣ P.eval (a:ℤ) := by
  have ht := Nat.modEq_iff_dvd.mp (he.of_dvd hu)
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := (a:ℤ))
  have h1 := congrArg (eval (b:ℤ)) hQ
  simp only [eval_sub,eval_mul,eval_X,eval_C] at h1
  have h2 : (u:ℤ) ∣ P.eval (b:ℤ) - P.eval (a:ℤ) := h1.symm ▸ dvd_mul_of_dvd_left ht _
  exact (dvd_sub_right h).mp h2

/-- There is a single argument capturing the highest attainable
divisibility at each prime power in M, simultaneously. -/
theorem universal_center (P : ℤ[X]) (M : ℕ) (hM : 0 < M) :
    ∃ a : ℕ, ∀ x u : ℕ, u ∣ M → (u:ℤ) ∣ P.eval x → (u:ℤ) ∣ P.eval (a:ℤ) := by
  classical
  induction M using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    let E (i : ℕ) := ∃ a : ℕ, ((p^i:ℕ):ℤ) ∣ P.eval (a:ℤ)
    have he : E 0 := ⟨0, by simp⟩
    let j := Nat.findGreatest E n
    obtain ⟨a,ha⟩ := Nat.findGreatest_spec (Nat.zero_le n) he
    refine ⟨a,?_⟩
    intro x u hu hx
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    have hij : i ≤ j := by
      by_contra! h
      exact Nat.findGreatest_is_greatest h hi ⟨x,hx⟩
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hij)) ha
  | coprime m n hm hn hcop ih1 ih2 =>
    obtain ⟨b,hb⟩ := ih1 (by omega)
    obtain ⟨c,hc⟩ := ih2 (by omega)
    obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder hcop b c
    refine ⟨a,?_⟩
    intro x u hu hx
    obtain ⟨l,r,hl,hr,rfl⟩ := Nat.dvd_mul.mp hu
    have hxl : (l:ℤ) ∣ P.eval x :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) hx
    have hxr : (r:ℤ) ∣ P.eval x :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) hx
    rw [Int.natCast_dvd]
    apply (hcop.of_dvd hl hr).mul_dvd_of_dvd_of_dvd
    · exact Int.natCast_dvd.mp (transfer P ha hl (hb x l hl hxl))
    · exact Int.natCast_dvd.mp (transfer P ha' hr (hc x r hr hxr))

/-- Relative primitivity suffices. It is inherited by the divided
difference upon restricting the modulus to the captured divisor. -/
def PrimitiveAt (P : ℤ[X]) (M : ℕ) : Prop :=
  ∀ u : ℕ, u ∣ M → C (u:ℤ) ∣ P → u = 1

/-- For every integer input x, every divisor common to M and P(x)
divides a product of at most d distances to fixed integer centers. -/
theorem polynomial_centers {d M : ℕ} {P : ℤ[X]} (hd : P.natDegree ≤ d)
    (hM : 0 < M) (hp : PrimitiveAt P M) :
    ∃ A : List ℕ, A.length ≤ d ∧ ∀ x u : ℕ, u ∣ M → (u:ℤ) ∣ P.eval x →
        (u:ℤ) ∣ (A.map fun a : ℕ => (x:ℤ)-a).prod := by
  induction d generalizing M P with
  | zero =>
    have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    refine ⟨[],by simp,?_⟩
    intro x u hu hx
    rw [hconst,eval_C] at hx
    have hud : C (u:ℤ) ∣ P := by rw [hconst]; exact map_dvd C hx
    rw [hp u hu hud]
    simp
  | succ d ih =>
    obtain ⟨a,ha⟩ := universal_center P M hM
    let g := Nat.gcd M (P.eval (a:ℤ)).natAbs
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := (a:ℤ))
    have hdeg : Q.natDegree ≤ d := by
      by_cases h : Q = 0
      · simp [h]
      have h1 := natDegree_sub_le P (C (P.eval (a:ℤ)))
      rw [hQ,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C,natDegree_C] at h1
      omega
    have hprim : PrimitiveAt Q g := by
      intro u hu huQ
      have hum := dvd_trans hu (Nat.gcd_dvd_left M (P.eval (a:ℤ)).natAbs)
      have hua := Int.natCast_dvd.mpr (dvd_trans hu (Nat.gcd_dvd_right M (P.eval (a:ℤ)).natAbs))
      apply hp u hum
      have hdiv : C (u:ℤ) ∣ P - C (P.eval (a:ℤ)) := by
        rw [hQ]
        exact dvd_mul_of_dvd_right huQ _
      exact (dvd_sub_left (map_dvd C hua)).mp hdiv
    obtain ⟨A,hA,hprop⟩ := ih hdeg hg hprim
    refine ⟨a :: A,by simp [hA],?_⟩
    intro x u hu hx
    have hua := ha x u hu hx
    have hug : u ∣ g := Nat.dvd_gcd hu (Int.natCast_dvd.mp hua)
    have h1 := congrArg (eval (x:ℤ)) hQ
    simp only [eval_sub,eval_mul,eval_X,eval_C] at h1
    have h2 := dvd_sub hx hua
    rw [h1,Int.natCast_dvd,Int.natAbs_mul] at h2
    obtain ⟨l,r,hl,hr,rfl⟩ := Nat.dvd_mul.mp h2
    have hr' := hprop x r (dvd_trans (dvd_mul_left _ _) hug) (Int.natCast_dvd.mpr hr)
    rw [Nat.cast_mul,List.map_cons,List.prod_cons]
    exact mul_dvd_mul (Int.natCast_dvd.mpr hl) hr'

private theorem large_coordinate (A : List ℕ) {x M u T : ℕ}
    (hu : u ∣ M) (hl : T^A.length < u)
    (hd : (u:ℤ) ∣ (A.map fun a : ℕ => (x:ℤ)-a).prod) :
    ∃ a ∈ A, ∃ v : ℕ, v ∣ M ∧ T < v ∧ a ≡ x [MOD v] := by
  induction A generalizing u with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Int.natCast_dvd,Int.natAbs_one,Nat.dvd_one] at hd
    simp [hd] at hl
  | cons a A ih =>
    rw [List.map_cons,List.prod_cons,Int.natCast_dvd,Int.natAbs_mul] at hd
    obtain ⟨l,r,hd1,hd2,rfl⟩ := Nat.dvd_mul.mp hd
    by_cases hlo : T < l
    · exact ⟨a,List.mem_cons_self, l, dvd_trans (dvd_mul_right _ _) hu, hlo,
        Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hd1)⟩
    rw [List.length_cons,pow_succ'] at hl
    have hr : T^A.length < r := by
      by_contra! hn
      exact hl.not_ge (Nat.mul_le_mul (le_of_not_gt hlo) hn)
    obtain ⟨b,hb,v,hv,hv',he⟩ := ih (dvd_trans (dvd_mul_left _ _) hu) hr
      (Int.natCast_dvd.mpr hd2)
    exact ⟨b,List.mem_cons_of_mem _ hb,v,hv,hv',he⟩

/-- A minimal divisor above T is prime or at most T squared. -/
theorem narrow_divisor {T v : ℕ} (hT : 0 < T) (hv : T < v) :
    ∃ w : ℕ, w ∣ v ∧ T < w ∧ (w ≤ T^2 ∨ w.Prime) := by
  have ex : ∃ w : ℕ, w ∣ v ∧ T < w := ⟨v,dvd_refl _,hv⟩
  let w := Nat.find ex
  obtain ⟨hw,hw'⟩ := Nat.find_spec ex
  refine ⟨w,hw,hw',?_⟩
  change T < w at hw'
  by_cases hp : w.Prime
  · exact .inr hp
  obtain ⟨a,had,ha,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ w)).mp hp
  obtain ⟨b,hb⟩ := had
  have ha' : a ≤ T := by
    by_contra! h
    exact hlt.not_ge (Nat.find_min' ex ⟨dvd_trans (by rw [hb]; exact dvd_mul_right _ _ : a ∣ w) hw,h⟩)
  have hb' : b ≤ T := by
    by_contra! h
    have hb2 : b < w := by
      rw [hb]
      have := Nat.mul_le_mul_right b ha
      omega
    exact hb2.not_ge (Nat.find_min' ex ⟨dvd_trans (by rw [hb]; exact dvd_mul_left _ _ : b ∣ w) hw,h⟩)
  left
  rw [hb,sq]
  exact Nat.mul_le_mul ha' hb'

open Finset
/-- The divisor moduli sufficient for covering the large polynomial values. -/
def coverModuli (M T : ℕ) :=
  M.divisors.filter fun w => T < w ∧ (w ≤ T^2 ∨ w.Prime)

/-- A finite, degree-uniform bound. Repeated roots and repeated prime
factors introduce no exponent on the number of residue classes. -/
theorem polynomial_divisor_count {d M T H : ℕ} {P : ℤ[X]}
    (hd : P.natDegree ≤ d) (hM : 0 < M) (hp : PrimitiveAt P M) (ht : 0 < T)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ H ∧
      ∃ u : ℕ, u ∣ M ∧ T^d < u ∧ (u:ℤ) ∣ P.eval x) :
    S.card ≤ d * ∑ w ∈ coverModuli M T, (H/w+1) := by
  obtain ⟨A,hA,hdiv⟩ := polynomial_centers hd hM hp
  let V := coverModuli M T
  let C (a w : ℕ) := (range (H+1)).filter fun x => a % w = x % w
  have hC (a w : ℕ) : (C a w).card ≤ H/w+1 := by
    rw [← card_range (H/w+1)]
    apply card_le_card_of_injOn (fun x => x / w)
    · intro x hx
      have := mem_range.mp (mem_filter.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx y hy he
      have h1 : x % w = y % w := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      change x / w = y / w at he
      rw [← Nat.mod_add_div x w,← Nat.mod_add_div y w,h1,he]
  have hsub : S ⊆ A.toFinset.biUnion (fun a => V.biUnion (C a)) := by
    intro x hx
    obtain ⟨hl,u,hu,hg,hu'⟩ := hs x hx
    obtain ⟨a,ha,v,hv,hvt,hav⟩ := large_coordinate A hu
      ((Nat.pow_le_pow_right ht hA).trans_lt hg) (hdiv x u hu hu')
    obtain ⟨w,hw,hw',hor⟩ := narrow_divisor ht hvt
    have hwv : w ∈ V := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hw hv,hM.ne'⟩,hw',hor⟩
    exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,mem_biUnion.mpr
      ⟨w,hwv,mem_filter.mpr ⟨mem_range.mpr (by omega),hav.of_dvd hw⟩⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ A.toFinset, ∑ w ∈ V, (H / w + 1) := by
      exact sum_le_sum (fun a _ => card_biUnion_le.trans (sum_le_sum (fun w _ => hC a w)))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le A).trans hA)

end ConjectureLab.LehmerTotient.Graph
