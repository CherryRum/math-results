module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic

@[expose] public section
namespace LocalLegendre.GaussianPowers
open GaussianInt

def point (x y : ℕ) : GaussianInt := ⟨x,y⟩

private theorem norm_point (x y : ℕ) : (point x y).norm=(x:ℤ)^2+(y:ℤ)^2 := by
  dsimp [point,Zsqrtd.norm]; ring

private theorem conjugate_coprime {x y : ℕ} (cop : x.Coprime y) (odd : Odd (x^2+y^2)) :
    IsCoprime (point x y) (star (point x y)) := by
  obtain ⟨a,b,bez⟩ := cop.isCoprime
  obtain ⟨j,hj⟩ := odd
  let z := point x y
  let l : GaussianInt := ⟨a,-b⟩
  let r : GaussianInt := ⟨a,b⟩
  have two : l*z+r*star z=2 := by
    ext <;> dsimp [l,r,z,point] <;> nlinarith only [bez]
  have prod : z*star z=2*(j:GaussianInt)+1 := by
    rw [←Zsqrtd.norm_eq_mul_conj,show z.norm=_ from norm_point x y]
    exact_mod_cast hj
  refine ⟨star z-j*l,-(j*r),?_⟩
  change (star z-j*l)*z+ -(j*r)*star z=1
  linear_combination prod - (j:GaussianInt)*two

private theorem unit_four (u : GaussianInt) (hu : IsUnit u) : u^4=1 := by
  obtain ⟨a,b⟩ := u
  have hn := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [GaussianInt.natAbs_norm_eq] at hn
  have ha : a.natAbs≤1 := by change a.natAbs*a.natAbs+b.natAbs*b.natAbs=1 at hn; nlinarith
  have hb : b.natAbs≤1 := by change a.natAbs*a.natAbs+b.natAbs*b.natAbs=1 at hn; nlinarith
  have aa : -1≤a ∧ a≤1 := abs_le.mp (by simpa only [←Int.natCast_natAbs] using (show (a.natAbs:ℤ)≤1 by exact_mod_cast ha))
  have bb : -1≤b ∧ b≤1 := abs_le.mp (by simpa only [←Int.natCast_natAbs] using (show (b.natAbs:ℤ)≤1 by exact_mod_cast hb))
  obtain ⟨_,_⟩ := aa
  obtain ⟨_,_⟩ := bb
  interval_cases a <;> interval_cases b <;> first | decide | contradiction

theorem odd_power_lift {x y m k : ℕ} (cop : x.Coprime y) (odd : Odd (x^2+y^2))
    (ko : Odd k) (power : x^2+y^2=m^k) : ∃ w : GaussianInt, w^k=point x y := by
  let z := point x y
  have prod : (m:GaussianInt)^k=z*star z := by
    rw [←Zsqrtd.norm_eq_mul_conj,show z.norm=_ from norm_point x y]
    exact_mod_cast power.symm
  have assoc : Associated ((m:GaussianInt)^k) (z*star z) := by rw [prod]
  obtain ⟨v,u,vu⟩ := exists_associated_pow_of_associated_pow_mul (conjugate_coprime cop odd)
    assoc
  obtain ⟨j,hj⟩ := ko
  have e : k*k=4*(j*j+j)+1 := by rw [hj]; ring
  have unit : ((u:GaussianInt)^k)^k=u := by
    rw [←pow_mul,e,pow_succ,pow_mul,unit_four _ u.isUnit,one_pow,one_mul]
  exact ⟨v*(u:GaussianInt)^k,by rw [mul_pow,unit]; exact vu⟩

private theorem im_div (w : GaussianInt) (k : ℕ) : w.im∣(w^k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem root_norm {x y m k : ℕ} (kp : 0<k) {w : GaussianInt}
    (hw : w^k=point x y) (power : x^2+y^2=m^k) : w.norm.natAbs=m := by
  apply Nat.pow_left_injective kp.ne'
  have h := congrArg (fun v : GaussianInt => (Zsqrtd.normMonoidHom v).natAbs) hw
  rw [map_pow,Int.natAbs_pow] at h
  change w.norm.natAbs^k=(point x y).norm.natAbs at h
  change w.norm.natAbs^k=m^k
  rw [h,←power]
  simp [GaussianInt.natAbs_norm_eq,point,pow_two]

theorem small_root {x y m k : ℕ} (py : y.Prime) (norm_lt : x^2+y^2<y^6) (hk : 3≤k)
    {w : GaussianInt} (hw : w^k=point x y) (power : x^2+y^2=m^k) :
    w.im.natAbs=1 := by
  have div := im_div w k
  rw [hw] at div
  have nd : w.im.natAbs∣y := Int.natAbs_dvd_natAbs.mpr div
  rcases (Nat.dvd_prime py).mp nd with one|large
  · exact one
  · have nm := root_norm (by omega) hw power
    rw [GaussianInt.natAbs_norm_eq,large] at nm
    have size : y^2≤m := by nlinarith only [nm,Nat.zero_le (w.re.natAbs*w.re.natAbs)]
    have mp : 0<m := by nlinarith only [size,py.two_le,Nat.pow_le_pow_left py.two_le 2]
    have cube := Nat.pow_le_pow_right mp hk
    have big := Nat.pow_le_pow_left size 3
    exfalso
    nlinarith only [cube,big,power,norm_lt]

private theorem imaginary_bound (z : ℂ) (j : ℕ) :
    |(z^(j+1)).im|≤((j:ℝ)+1)*‖z‖^j*|z.im| := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      |(z^(j+1+1)).im| ≤ |(z^(j+1)).re * z.im|+|(z^(j+1)).im * z.re| := by
        rw [pow_succ (n:=j+1),Complex.mul_im]; apply abs_add_le
      _ ≤ ‖z‖^(j+1)*|z.im|+(((j:ℝ)+1)*‖z‖^j*|z.im|)*‖z‖ := by
        simp only [abs_mul]
        gcongr
        · simpa only [norm_pow] using Complex.abs_re_le_norm (z^(j+1))
        · exact Complex.abs_re_le_norm z
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- A high power in the part of the Gaussian plane with a prime ordinate
and x ≤ y must come from a Gaussian root with imaginary coordinate ±1.
The modulus of the base is bounded polynomially in the exponent. -/
theorem thin_base {x y m k : ℕ} (xp : 0<x) (xy : x<y) (py : y.Prime)
    (odd : Odd (x^2+y^2)) (hk : 3≤k) (ko : Odd k) (power : x^2+y^2=m^k) :
    ∃ w : GaussianInt, w^k=point x y ∧ w.im.natAbs=1 ∧
      m=w.re.natAbs^2+1 ∧ m≤2*k^2 := by
  have cop := (py.coprime_iff_not_dvd.mpr (fun dv => xy.not_ge (Nat.le_of_dvd xp dv))).symm
  obtain ⟨w,hw⟩ := odd_power_lift cop odd ko power
  have y2 : 4≤y^2 := Nat.pow_le_pow_left py.two_le 2
  have more := Nat.mul_le_mul_left (y^2) (show 3≤(y^2)^2 by nlinarith only [Nat.pow_le_pow_left y2 2])
  have size : x^2+y^2<y^6 := by nlinarith only [Nat.pow_le_pow_left xy.le 2,more,y2]
  have b := small_root py size hk hw power
  have rn := root_norm (by omega) hw power
  have rm : m=w.re.natAbs^2+1 := by
    rw [←rn,GaussianInt.natAbs_norm_eq,b,pow_two]
  refine ⟨w,hw,b,rm,?_⟩
  let z : ℂ := w
  have norm : ‖z‖^2=(m:ℝ) := by
    rw [←rn,Complex.sq_norm]
    change Complex.normSq (w:ℂ)=(w.norm.natAbs:ℝ)
    rw [GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm]
  have zi : |z.im|=1 := by
    rw [show z.im=(w.im:ℝ) from (GaussianInt.intCast_im w).symm]
    exact_mod_cast (show |w.im|=(1:ℤ) by rw [←Int.natCast_natAbs,b]; rfl)
  obtain ⟨j,kj⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have atPower : z^(j+1)=((point x y : GaussianInt):ℂ) := by
    change GaussianInt.toComplex w ^ (j+1)=_
    rw [←map_pow,←kj,hw]
  have imag : (y:ℝ)≤((j:ℝ)+1)*‖z‖^j := by
    have H := imaginary_bound z j
    rw [atPower,zi,mul_one] at H
    simpa [point] using H
  have rad : (‖z‖^(j+1))^2=(x:ℝ)^2+(y:ℝ)^2 := by
    rw [←norm_pow,atPower,Complex.sq_norm,Complex.normSq_apply]
    simp [point,pow_two]
  have positive : 0<‖z‖ := by
    have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    nlinarith only [norm,mp,norm_nonneg z]
  have ys := sq_le_sq' (by linarith only [imag,show (0:ℝ)≤y from Nat.cast_nonneg _]) imag
  have xs : (x:ℝ)^2≤(y:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left xy.le 2
  have factor : ‖z‖^2*(‖z‖^j)^2≤(2*((j:ℝ)+1)^2)*(‖z‖^j)^2 := by
    rw [pow_succ ‖z‖ j] at rad
    nlinarith only [rad,xs,ys]
  rw [norm] at factor
  have bound := (mul_le_mul_iff_left₀ (sq_pos_of_pos (pow_pos positive j))).mp factor
  rw [kj]
  exact_mod_cast bound

#print axioms thin_base
#print axioms odd_power_lift
end LocalLegendre.GaussianPowers
