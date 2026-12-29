module

public import Conjectures.Goldbach.LocalLegendreGaussianPowerMass

@[expose] public section
namespace LocalLegendre.GaussianPowerResidues
open GaussianPowers ArithmeticFunction

/-- Reduced ordinate classes modulo 80 excluded by the Gaussian power orbit. -/
def safe : List ℕ := [3,7,9,17,23,37,43,57,63,71,73,77]

private abbrev Pair := ZMod 80 × ZMod 80
private def step (a : ZMod 80) (v : Pair) : Pair := (a*v.1-v.2,v.1+a*v.2)
private def orbit (a : ZMod 80) : ℕ → Pair
  | 0 => (1,0)
  | k+1 => step a (orbit a k)

private theorem reduction (a k : ℕ) :
    let z : GaussianInt := ⟨a,1⟩
    (((z^k).re : ZMod 80),((z^k).im : ZMod 80))=orbit a k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [pow_succ,orbit,←ih]
    ext <;> simp [step,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

private theorem eight (a : ZMod 80) (ae : a.val%2=0) (k : ℕ) :
    orbit a (k+9)=orbit a (k+1) := by
  induction k with
  | zero =>
    have all : ∀ r : Fin 80, r.val%2=0 → orbit (r.val:ZMod 80) 9=orbit r.val 1 := by decide +kernel
    simpa using all ⟨a.val,a.val_lt⟩ ae
  | succ k ih => exact congrArg (step a) ih

private theorem avoid (a k : ℕ) (ae : Even a) (ko : Odd k) :
    (rootPair a k).2%80∉safe := by
  let r : ZMod 80 := a
  have re : r.val%2=0 := by change a%80%2=0; obtain ⟨j,h⟩ := ae; omega
  have small (j : ℕ) (hj : Odd j) :
      (orbit r j).2.val∉safe ∧ (-(orbit r j).2).val∉safe := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases bound : j<9
      · have all : ∀ b : Fin 80, ∀ n : Fin 9, b.val%2=0 → n.val%2=1 →
            (orbit (b.val:ZMod 80) n).2.val∉safe ∧ (-(orbit (b.val:ZMod 80) n).2).val∉safe := by decide +kernel
        simpa using all ⟨r.val,r.val_lt⟩ ⟨j,bound⟩ re (Nat.odd_iff.mp hj)
      · have period := eight r re (j-9)
        rw [show j-9+9=j by omega,show j-9+1=j-8 by omega] at period
        rw [period]
        exact ih (j-8) (by omega) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hj; omega))
  let z : GaussianInt := ⟨a,1⟩
  have both := small k ko
  have e := congrArg Prod.snd (reduction a k)
  change ((z^k).im : ZMod 80)=(orbit r k).2 at e
  have sign : ((z^k).im.natAbs:ℤ)=(z^k).im ∨ ((z^k).im.natAbs:ℤ)= -(z^k).im := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 (z^k).im with l|l
    · exact Or.inl (abs_of_nonneg l)
    · exact Or.inr (abs_of_nonpos l)
  change (z^k).im.natAbs%80∉safe
  change (((z^k).im.natAbs:ℕ):ZMod 80).val∉safe
  rcases sign with s|s
  · have eq := congrArg (fun v : ℤ => (v:ZMod 80)) s
    simp only [Int.cast_natCast] at eq
    rw [eq,e]
    exact both.1
  · have eq := congrArg (fun v : ℤ => (v:ZMod 80)) s
    simp only [Int.cast_natCast,Int.cast_neg] at eq
    rw [eq,e]
    exact both.2

private theorem even_base {a p k m : ℕ} (form : p=a^2+1) (eq : m=p^k)
    (odd : Odd m) (kp : 0<k) : Even a := by
  rcases Nat.even_or_odd a with h|h
  · exact h
  · have pe : Even p := by rw [form]; exact (h.pow (n:=2)).add_one
    have e := pe.pow_of_ne_zero kp.ne'
    rw [eq] at odd
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := e
    omega

/-- For these fixed prime ordinates, the Mangoldt weight detects ordinary
primality pointwise at every scale throughout the vertical half-quadrant. -/
theorem exact_signal {x y : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime)
    (res : y%80∈safe) : vonMangoldt (x^2+y^2)≠0 ↔ (x^2+y^2).Prime := by
  refine ⟨?_,fun p => vonMangoldt_ne_zero_iff.mpr p.isPrimePow⟩
  intro weight
  by_contra bad
  have yo : Odd y := py.odd_of_ne_two (by rintro rfl; exact (by decide : 2%80∉safe) res)
  obtain ⟨a,k,p,pp,hk,ko,_,form,_,eq,pair⟩ := classify xp xy py yo le_rfl weight bad
  exact avoid a k (even_base form eq (odd_power_norm yo pp (by omega) eq) (by omega)) ko (by simpa [pair] using res)


theorem safe_mod_twenty {y : ℕ} (h : y%20=3 ∨ y%20=17) : y%80∈safe := by
  have all : ∀ v : Fin 80, v.val%20=3 ∨ v.val%20=17 → v.val∈safe := by decide +kernel
  apply all ⟨y%80,Nat.mod_lt _ (by decide)⟩
  change y%80%20=3 ∨ y%80%20=17
  rwa [Nat.mod_mod_of_dvd _ (by decide : 20∣80)]

private theorem annulus_not_square {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2)
    (z : ℕ) : m≠z^2 := by
  rintro rfl
  rcases le_or_gt z n with h|h
  · exact lo.not_ge (Nat.pow_le_pow_left h 2)
  · exact hi.not_ge (Nat.pow_le_pow_left h 2)

/-- In an open square annulus the ordinate only has to reach the cube
root of the outer radius. For inert primes primitivity is automatic at
any potential nonsquare prime power. -/
theorem annular_signal {n x y : ℕ} (lo : n^2<x^2+y^2) (hi : x^2+y^2<(n+1)^2)
    (large : n+1≤y^3) (py : y.Prime) (res : y%80∈safe)
    (primitive : x.Coprime y ∨ y%4=3) :
    vonMangoldt (x^2+y^2)≠0 ↔ (x^2+y^2).Prime := by
  refine ⟨?_,fun p => vonMangoldt_ne_zero_iff.mpr p.isPrimePow⟩
  intro weight
  by_contra bad
  have yo : Odd y := py.odd_of_ne_two (by rintro rfl; exact (by decide : 2%80∉safe) res)
  obtain ⟨p,k,pp,kp,eq⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp weight)
  have kn : k≠1 := by rintro rfl; rw [pow_one] at eq; exact bad (eq ▸ pp)
  have ko : Odd k := by
    rcases Nat.even_or_odd k with ⟨j,rfl⟩|h
    · exact False.elim (annulus_not_square lo hi (p^j) (by rw [←eq,pow_add,pow_two]))
    · exact h
  have hk : 3≤k := by obtain ⟨j,h⟩ := ko; omega
  have odd := odd_power_norm yo pp (by omega) eq.symm
  have cop : x.Coprime y := by
    rcases primitive with h|inert
    · exact h
    apply Nat.Coprime.symm
    apply py.coprime_iff_not_dvd.mpr
    intro dv
    have d : y∣p^k := by rw [eq]; exact dvd_add (dvd_pow dv (by decide : 2≠0)) (dvd_pow_self _ (by decide))
    have same := (Nat.dvd_prime pp).mp (py.dvd_of_dvd_pow d)
    have pe : p=y := by rcases same with h|h; exact (py.ne_one h).elim; exact h.symm
    have cast : (y:ZMod 4)= -1 := by
      apply ZMod.val_injective
      exact inert
    have cc : (p:ZMod 4)^k=(x:ZMod 4)^2+(y:ZMod 4)^2 := by
      simpa only [Nat.cast_pow,Nat.cast_add] using congrArg (fun v : ℕ => (v:ZMod 4)) eq
    rw [pe,cast,ko.neg_one_pow] at cc
    have all : ∀ v : ZMod 4, (-1:ZMod 4)≠v^2+(-1)^2 := by decide
    exact all x cc
  obtain ⟨w,hw⟩ := odd_power_lift cop odd ko eq.symm
  have sz : x^2+y^2<y^6 := by
    simpa only [←pow_mul] using hi.trans_le (Nat.pow_le_pow_left large 2)
  have im := small_root py sz hk hw eq.symm
  have pair : rootPair w.re.natAbs k=(x,y) := by simpa [hw,point] using rootPair_eq im k
  have ae : Even w.re.natAbs := by
    rw [←eq] at odd
    have base : p=w.re.natAbs^2+1 := by
      have rn := GaussianPowers.root_norm kp hw eq.symm
      rw [←rn,GaussianInt.natAbs_norm_eq,im,pow_two]
    exact even_base base rfl odd kp
  exact avoid _ _ ae ko (by simpa [pair] using res)

set_option maxRecDepth 20000 in
/-- The primitive condition really matters for split ordinates in the
wider region. The nonprime 17 cubed occurs strictly in row 70. -/
theorem nonprimitive_example : 70^2<68^2+17^2 ∧ 68^2+17^2<71^2 ∧ 71≤17^3 ∧
    17%80∈safe ∧ Nat.Prime 17 ∧ ¬Nat.Coprime 68 17 ∧
    vonMangoldt (68^2+17^2)≠0 ∧ ¬Nat.Prime (68^2+17^2) := by
  have pos := vonMangoldt_ne_zero_iff.mpr ((isPrimePow_nat_iff _).mpr
    ⟨17,3,by decide,by decide,show 17^3=68^2+17^2 by decide⟩)
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,pos,by decide⟩

#print axioms annular_signal
#print axioms nonprimitive_example
#print axioms exact_signal
end LocalLegendre.GaussianPowerResidues
