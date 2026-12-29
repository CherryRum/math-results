import Conjectures.Goldbach.LocalLegendreDiagonalLoss

noncomputable section
open Finset Real Filter Classical AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.RotatedFactors
open FactorTracks IntervalSieve

/-- A union bound with multiplicity V. The factor 1/V in the gap
threshold allows a growing collection of scaled subintervals. -/
theorem weighted_diagonal {e t ε : ℝ} (he : 2/3+t<e) (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ V : ℝ, 1≤V → V^2≤((n:ℝ)+1)^t →
    ∀ a h : ℕ, n^2≤a → h≤2*n → ((n:ℝ)+1)^e≤h →
      V*((covered n a h (δ/V*sqrt h)).card:ℝ)*log ((n:ℝ)+1)≤ε*h := by
  obtain ⟨C,c1,H⟩ := scaled_loss
  have Cp : 0<C := by linarith
  let δ := min 1 (ε/(22*C))
  have dp : 0<δ := lt_min zero_lt_one (by positivity)
  have d1 : δ≤1 := min_le_left ..
  have dsmall : δ≤ε/(22*C) := min_le_right ..
  let B := 10*C+72/δ
  have Bp : 0<B := by dsimp [B]; positivity
  have top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr he)).bound
    (show 0<ε/(2*B) by positivity)
  refine ⟨δ,dp,?_⟩
  filter_upwards [H,top.eventually small,(tendsto_log_atTop.comp top).eventually_ge_atTop 1] with n main sm l1
  intro V v1 vmax a h lo hi len
  let x := (n:ℝ)+1
  let L := limit n
  let d := δ/V
  let D := d*sqrt h
  let U := d*h/L
  have vp : 0<V := by linarith
  have dpos : 0<d := div_pos dp vp
  have dle : d≤1 := (div_le_one vp).mpr (d1.trans v1)
  have xp : 0<x := by dsimp only [x]; positivity
  have hp : (0:ℝ)<h := (Real.rpow_pos_of_pos xp e).trans_le len
  have Lp : 0<L := Real.rpow_pos_of_pos xp _
  have Up : 0<U := by dsimp only [U]; positivity
  change 1≤log x at l1
  have lp := zero_lt_one.trans_le l1
  have bound := main a h D U lo hi (by dsimp only [D]; positivity) Up
  change ((covered n a h D).card:ℝ)*log x≤C*((U+10)*L+2*D^2+8*D^2*h/(L*U))+
    (36*h/U)*(1+log x)*log x at bound
  have sq : D^2=d^2*h := by dsimp only [D]; rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have UL : U*L=d*h := div_mul_cancel₀ _ Lp.ne'
  have r : 8*D^2*h/(L*U)=8*d*h := by rw [sq,mul_comm L U,UL]; field_simp [dpos.ne',hp.ne']
  have r' : 36*h/U=36*L*V/δ := by dsimp only [U,d]; field_simp [dp.ne',vp.ne',hp.ne',Lp.ne']
  rw [r,r',sq,add_mul,UL] at bound
  have vd : V*d=δ := by dsimp only [d]; field_simp
  have price : V*C*(d+2*d^2+8*d)≤ε/2 := by
    have d2 := mul_le_mul_of_nonneg_left dle dpos.le
    have few := (le_div_iff₀ (by positivity : 0<22*C)).mp dsmall
    have mult := mul_le_mul_of_nonneg_left d2 (mul_nonneg vp.le Cp.le)
    linarith only [few,mult,congrArg (fun y : ℝ => C*y) vd]
  have logb : 1≤(log x)^2 := one_le_pow₀ l1
  have cross : (1+log x)*log x≤2*(log x)^2 := by nlinarith only [mul_le_mul_of_nonneg_right l1 lp.le]
  have vb : V≤V^2 := by nlinarith only [mul_le_mul_of_nonneg_left v1 vp.le]
  have fee : V*(10*C*L+36*L*V/δ*(1+log x)*log x)≤B*L*V^2*(log x)^2 := by
    have a1 := mul_le_mul_of_nonneg_left logb (show 0≤10*C*L*V^2 by positivity)
    have a0 := mul_le_mul_of_nonneg_left vb (show 0≤10*C*L by positivity)
    have a2 := mul_le_mul_of_nonneg_left cross (show 0≤36*L*V^2/δ by positivity)
    dsimp only [B]; simp only [div_eq_mul_inv] at a2 ⊢
    linarith only [a0,a1,a2]
  change ‖(log x)^(2:ℝ)‖≤ε/(2*B)*‖x^(e-(2/3+t))‖ at sm
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at sm
  have grow : L*x^t*x^(e-(2/3+t))=x^e := by
    change x^(2/3:ℝ)*x^t*x^(e-(2/3+t))=x^e
    rw [←Real.rpow_add xp,←Real.rpow_add xp]; ring_nf
  have pay : B*L*V^2*(log x)^2≤ε/2*h := by
    calc _ ≤ B*L*x^t*(log x)^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vmax (by positivity)) (sq_nonneg _)
         _ ≤ B*L*x^t*(ε/(2*B)*x^(e-(2/3+t))) := mul_le_mul_of_nonneg_left sm (by positivity)
         _ = ε/2*(L*x^t*x^(e-(2/3+t))) := by field_simp
         _ ≤ _ := by rw [grow]; exact mul_le_mul_of_nonneg_left len (by positivity)
  change V*((covered n a h D).card:ℝ)*log x≤ε*h
  linarith only [mul_le_mul_of_nonneg_left bound vp.le,mul_le_mul_of_nonneg_right price hp.le,fee,pay]

theorem small_diagonal {e ε : ℝ} (he : 2/3<e) (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ, n^2≤a → h≤2*n →
      ((n:ℝ)+1)^e≤h → ((covered n a h (δ*sqrt h)).card:ℝ)*log ((n:ℝ)+1)≤ε*h := by
  obtain ⟨δ,dp,H⟩ := weighted_diagonal (t:=0) (by simpa using he) ep
  refine ⟨δ,dp,?_⟩
  filter_upwards [H] with n cap
  simpa only [div_one,one_mul] using cap 1 le_rfl (by norm_num)

def survivors (n a h : ℕ) (D : ℝ) :=
  squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ)) \ covered n a h D

theorem separated_supply : ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ,
    n^2≤a → a+h<(n+1)^2 → ((n:ℝ)+1)^(133/135:ℝ)≤h →
    c*h≤((survivors n a h (δ*sqrt h)).card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨b,bp,H⟩ := subrows_power
  obtain ⟨δ,dp,M⟩ := small_diagonal (e:=133/135) (ε:=b/2) (by norm_num) (by positivity)
  refine ⟨b/2,δ,by positivity,dp,?_⟩
  filter_upwards [H,M] with n main cap
  intro a h lo hi len
  let x := (n:ℝ)+1
  let G := squarefreeThree a h (x^(20/81:ℝ))
  let E := covered n a h (δ*sqrt h)
  have mass := main a h lo hi len
  have small := cap a h lo (by nlinarith only [lo,hi]) len
  have c : G.card≤(G\E).card+E.card := by
    calc _ ≤ ((G\E)∪E).card := card_le_card (by intro m hm; by_cases he : m∈E; exact mem_union_right _ he; exact mem_union_left _ (mem_sdiff.mpr ⟨hm,he⟩))
         _ ≤ _ := card_union_le ..
  have cr : (G.card:ℝ)≤((G\E).card:ℝ)+E.card := by exact_mod_cast c
  have lp := log_nonneg (show 1≤x by dsimp only [x]; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  change b*h≤(G.card:ℝ)*log x at mass
  change (E.card:ℝ)*log x≤b/2*h at small
  change b/2*h≤((G\E).card:ℝ)*log x
  linarith only [mass,small,mul_le_mul_of_nonneg_right cr lp]

/-- Every factorization by the two largest prime factors is checked,
including semiprimes via the unit cofactor. -/
theorem off_diagonal {n a h m k q r : ℕ} {D : ℝ} (hm : m∈survivors n a h D)
    (upper : a+h<(n+1)^2) (tag : k=1 ∨ k.Prime) (kq : k≤q) (qr : q≤r)
    (qp : q.Prime) (prod : m=k*q*r) : D<(r-q:ℕ) := by
  obtain ⟨good,miss⟩ := mem_sdiff.mp hm
  have mem := (mem_filter.mp (mem_filter.mp (mem_filter.mp good).1).1).1
  obtain ⟨_,mh⟩ := mem_Ioc.mp mem
  have kpos : 1≤k := tag.elim (by rintro rfl; decide) (fun pp => pp.pos)
  have rp := qp.pos.trans_le qr
  have kr : k∈cofactors n := by
    rcases tag with eqn|prime
    · exact mem_insert.mpr (Or.inl eqn)
    · exact mem_insert.mpr (Or.inr (Nat.mem_primesLE.mpr ⟨small_cofactor kq qr prod (mh.trans_lt upper),prime⟩))
  by_contra! close
  have qle := Nat.le_of_dvd (by omega : 0< m) (prod ▸ dvd_mul_of_dvd_left (dvd_mul_left q k) r)
  have rle := Nat.le_of_dvd (by omega : 0< m) (prod ▸ dvd_mul_left r (k*q))
  have pt : (q,r)∈points a h k D := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,qr,close,prod ▸ mem⟩
  exact miss (mem_biUnion.mpr ⟨k,kr,mem_image.mpr ⟨(q,r),pt,prod.symm⟩⟩)

#print axioms separated_supply
#print axioms off_diagonal
end LocalLegendre.RotatedFactors
