import Regulator
import Gaps
import ConjectureLab.LehmerTotient.PellResidue
import Mathlib.Tactic.Positivity

namespace TotientGap
open Finset Pell ConjectureLab.LehmerTotient.PellCut
set_option maxHeartbeats 1800000
variable {n M K D s y r t m : ℕ}

theorem toPell (hn : 1 < n) (hm : 0 < M) (div : n.totient^2 ∣ M*(n^2-1)) :
    ∃ D y : ℕ, 0 < D ∧ 0 < y ∧ n^2 = D*y^2+1 ∧ n.totient ≤ M*y := by
  let g := n.totient.gcd M
  let y := n.totient/g
  let b := M/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have a : n.totient = g*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have c : M = g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have yp : 0 < y := by
    have := Nat.totient_pos.mpr (show 0 < n by omega)
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at a;omega
  have cp : y.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  have dv : y^2 ∣ n^2-1 := by
    apply (cp.pow_left 2).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [←mul_assoc,←c]
    apply dvd_trans _ div
    rw [a,mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_refl _)
  obtain ⟨D,hd⟩ := dv
  have u : 1 < n^2 := by nlinarith
  have p : 0 < D := Nat.pos_of_ne_zero (by intro j; rw [j,mul_zero] at hd;omega)
  refine ⟨D,y,p,yp,by rw [mul_comm D];omega,?_⟩
  exact a.le.trans (Nat.mul_le_mul_right y (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)))

theorem control (hn : 1 < n) (hy : 0 < y) (sol : n^2 = D*y^2+1)
    (size : n.totient ≤ M*y) (lo : s^2 < D) :
    s^4 ≤ 210^4*M^4*(n.primeFactors.card+1) := by
  have e : s*y ≤ n := by
    have t := Nat.mul_le_mul_right (y^2) lo.le
    nlinarith [show (s*y)^2 ≤ n^2 by rw [mul_pow];omega]
  have c := (pf n).cpos
  have u : s*C n.primeFactors ≤ M*A n.primeFactors := by
    apply Nat.le_of_mul_le_mul_left _ hy
    have eq : n.totient*A n.primeFactors = n*C n.primeFactors := n.totient_mul_prod_primeFactors
    nlinarith only [Nat.mul_le_mul_right (C n.primeFactors) e,eq,
      Nat.mul_le_mul_right (A n.primeFactors) size]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos c 4)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left u 4).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (pf n).fourth).trans (by ring_nf;exact le_rfl)

lemma twoDvd (h : n.totient^2 ∣ M*(n^2-1)) (hn : 1 < n) :
    (2:ℤ)^n.primeFactors.card ∣ 2*M*((n:ℤ)^2-1) := by
  have u := (twoTot n).trans (Nat.mul_dvd_mul (dvd_refl 2)
    ((dvd_pow_self n.totient (by decide : 2 ≠ 0)).trans h))
  rw [mul_assoc]
  have c := Int.natCast_dvd_natCast.mpr u
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub (by nlinarith : 1 ≤ n^2),
    Nat.cast_one,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at c
  exact c

theorem strip {d : ℤ} (a : Solution₁ d) (ho : Odd m)
    (he : (a^(2^t*m)).x = n) (hd : (2:ℤ)^r ∣ 2*M*((n:ℤ)^2-1)) :
    (2:ℤ)^r ∣ 2*M*2^(2*t)*a.x^2*(a.x^2-1) := by
  rw [←he] at hd
  cases t with
  | zero =>
    rw [pow_zero,one_mul] at hd
    obtain ⟨⟨b,hb,hb'⟩,⟨c,hc,hc'⟩,_⟩ := odd_neighbors a ho
    have hh : (a^m).x^2-1 = (a.x^2-1)*(b*c) := by
      linear_combination ((a^m).x+1)*hb' + (a.x-1)*b*hc'
    rw [hh,←mul_assoc] at hd
    have u := Int.prime_two.pow_dvd_of_dvd_mul_right _
      (Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp (hb.mul hc))) hd
    rw [Nat.mul_zero,pow_zero,mul_one,mul_right_comm _ (a.x^2)]
    exact dvd_mul_of_dvd_left u _
  | succ t =>
    obtain ⟨w,hw,hh⟩ := even_trace a ho t
    rw [hh,←mul_assoc,←mul_assoc,←mul_assoc] at hd
    exact Int.prime_two.pow_dvd_of_dvd_mul_right _
      (Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hw)) hd

lemma count {d : ℤ} (a : Solution₁ d) (ha : 1 < a.x) (hm : 0 < M)
    (h : (2:ℤ)^r ∣ 2*M*2^(2*t)*a.x^2*(a.x^2-1)) (hu : a.x ≤ 2^(26*s^3)) :
    r ≤ 1+M+2*t+104*s^3 := by
  have hp : 0 < a.x^2-1 := by nlinarith
  have hc : (M:ℤ) ≤ 2^M := by exact_mod_cast (@Nat.lt_two_pow_self M).le
  have hr := Int.le_of_dvd (by positivity) h
  have ub : (2:ℤ)^r ≤ 2^(1+M+2*t+104*s^3) := by
    calc
      _ ≤ _ := hr
      _ ≤ 2*2^M*2^(2*t)*(2^(26*s^3))^2*((2:ℤ)^(26*s^3))^2 := by
        have j : a.x^2-1 ≤ ((2:ℤ)^(26*s^3))^2 :=
          le_trans (by omega : a.x^2-1 ≤ a.x^2) (pow_le_pow_left₀ (by omega) hu 2)
        gcongr
      _ = _ := by
        rw [←pow_mul,show 104*s^3 = 26*s^3*2+26*s^3*2 by omega]
        simp only [pow_add,pow_one]
        ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast ub)


lemma expo {d : ℤ} (a : Solution₁ d) (he : (a^(2^t*m)).x = n)
    (hn : 1 < n) (h : Close n.primeFactors M K) : 2^t ≤ 6*M*n.primeFactors.card+1 := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨q,j,hq⟩ := h.first ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩⟩
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp j
  have d' : (q:ℤ) ∣ (a^(2^t*m)).x := by rw [he]; exact_mod_cast dv
  cases t with
  | zero => simp
  | succ t =>
    have h₂ : 2 < q := by
      have := prime.two_le
      by_contra! h
      rw [show q = 2 by omega,trace_step,Nat.cast_ofNat] at d'
      omega
    have u : 2^(t+1+2) ≤ q+1 := by
      rcases residue a prime h₂ d' with g|g
      · exact (Nat.le_of_dvd (by omega) g).trans (by omega)
      exact Nat.le_of_dvd (by omega) g
    exact (Nat.pow_le_pow_right (by decide) (show t+1 ≤ t+1+2 by omega)).trans (by omega)

lemma expSq (t : ℕ) : t^2 ≤ 2*2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ 2 t]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl|rfl|rfl|h
    · decide
    · decide
    · decide
    nlinarith

lemma absorb (hm : 0 < M) (e : 2^t ≤ 6*M*r+1)
    (b : r ≤ 1+M+2*t+104*s^3) : r+1 ≤ 65*M+208*s^3 := by
  have u : t^2 ≤ 12*M*r+2 := by nlinarith only [expSq t,e]
  have v : 4*t ≤ r+60*M := by
    by_contra! h
    have g : (r+60*M)^2 < (4*t)^2 := Nat.pow_lt_pow_left h (by decide)
    nlinarith only [u,g,sq_nonneg ((r:ℤ)-36*M),show (1:ℤ) ≤ (M:ℤ)^2 by nlinarith]
  omega

theorem rank (hn : 1 < n) (hm : 0 < M) (div : n.totient^2 ∣ M*(n^2-1))
    (h : Close n.primeFactors M K) :
    ∃ s : ℕ, s^4 ≤ 210^4*M^4*(n.primeFactors.card+1) ∧
      n.primeFactors.card+1 ≤ 65*M+208*s^3 := by
  obtain ⟨D,y,hD,hy,eq,sy⟩ := toPell hn hm div
  let sol := Solution₁.mk (d := (D:ℤ)) n y (by zify at eq; linarith)
  have h₁ : 1 < sol.x := by change 1 < (n:ℤ); omega
  have ns := Solution₁.d_nonsquare_of_one_lt_x h₁
  let s := D.sqrt
  have lo : s^2 < D := by
    have u : s^2 ≤ D := by rw [sq]; exact Nat.sqrt_le D
    refine lt_of_le_of_ne u (fun z => ns ⟨s,?_⟩)
    rw [sq] at z
    exact_mod_cast z.symm
  have hi : D < (s+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt D
  refine ⟨s,control hn hy eq sy lo,?_⟩
  obtain ⟨x,v,hx,ex,ub⟩ := Forms.witness (Nat.sqrt_pos.mpr hD) lo hi
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare (by omega) ns
  let w := Solution₁.mk (d := (D:ℤ)) x v (by zify at ex; linarith)
  have au : a.x ≤ 2^(26*s^3) := by
    have u := ha.2.2 (show 1 < w.x by change 1 < (x:ℤ);omega)
    exact u.trans (show (x:ℤ) ≤ _ by exact_mod_cast ub)
  obtain ⟨k,hk⟩ := ha.eq_pow_of_nonneg (a := sol) (by omega) (show (0:ℤ) ≤ y by omega)
  have kn : k ≠ 0 := by
    rintro rfl
    rw [hk,pow_zero,Solution₁.x_one] at h₁
    omega
  obtain ⟨t,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd kn
  have he : (a^(2^t*m)).x = n := by rw [←hk]; rfl
  exact absorb hm (expo a he hn h) (count a ha.1 hm (strip a ho he (twoDvd div hn)) au)

end TotientGap
