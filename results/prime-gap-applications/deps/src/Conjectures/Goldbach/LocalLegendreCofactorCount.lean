module
public import Conjectures.Goldbach.LocalSquareRichIntervals

@[expose] public section
namespace LocalGoldbach.LegendreCofactorCount
open Finset SquareRichIntervals

/-- Surviving integers in the open square interval after one gcd test each. -/
def survivors (n M : ℕ) := (Ioc (n^2) (n^2+2*n)).filter (fun m => m.Coprime M)

/-- Possible smaller factors and their cofactors. A second, possibly much
smaller modulus W is sufficient to obtain an upper bound on contamination. -/
def cover (n z M W : ℕ) : Finset ((_p : ℕ) × ℕ) :=
  ((Ioc z n).filter (fun p => p.Coprime M)).sigma (fun p =>
    (Ioc (n^2/p) ((n^2+2*n)/p)).filter (fun q => q.Coprime W))

theorem lower_bound {n z M W : ℕ} (hn : 1 ≤ n) (hw : W ∣ M)
    (hs : ∀ p, p.Prime → p ≤ z → p ∣ M) :
    (survivors n M).card ≤ (primes n).card + (cover n z M W).card := by
  classical
  let R := survivors n M
  let P := primes n
  let f (m : ℕ) : (_p : ℕ) × ℕ := ⟨m.minFac,m/m.minFac⟩
  have hmap (m : ℕ) (hm : m ∈ R \ P) : f m ∈ cover n z M W := by
    obtain ⟨hR,hP⟩ := mem_sdiff.mp hm
    obtain ⟨hi,hcop⟩ := mem_filter.mp hR
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have he : (n+1)^2=n^2+2*n+1 := by ring
    have hnp : ¬m.Prime := fun hp => hP (mem_primes.mpr ⟨hp,hl,by omega⟩)
    have h₀ : 1 ≤ n^2 := Nat.one_le_pow 2 n hn
    let p := m.minFac
    have hprime : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ m := Nat.minFac_dvd m
    have hpM : p.Coprime M := hcop.coprime_dvd_left hd
    have hpz : z < p := by
      by_contra! h
      exact hprime.coprime_iff_not_dvd.mp hpM (hs p hprime h)
    have hpn : p ≤ n := by
      by_contra! hh
      have hsq := (Nat.pow_le_pow_left hh 2).trans (Nat.minFac_sq_le_self (by omega) hnp)
      change (n+1)^2 ≤ m at hsq
      omega
    have hprod : m/p*p=m := Nat.div_mul_cancel hd
    have hq : m/p ∣ m := ⟨p,hprod.symm⟩
    change (⟨p,m/p⟩ : (_p : ℕ) × ℕ) ∈ cover n z M W
    apply mem_sigma.mpr
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpz,hpn⟩,hpM⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hprime.pos).mpr (by simpa only [hprod] using hl),
        (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa only [hprod] using hu)⟩,
        (hcop.coprime_dvd_left hq).coprime_dvd_right hw⟩⟩
  have hi : Set.InjOn f ↑(R \ P) := by
    intro x _ y _ h
    have h₁ : x.minFac = y.minFac := congrArg Sigma.fst h
    have h₂ : x/x.minFac=y/y.minFac := congrArg (fun a : (_p : ℕ) × ℕ => a.2) h
    calc x = x/x.minFac*x.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd _)).symm
         _ = y/y.minFac*y.minFac := by rw [h₂,h₁]
         _ = y := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hc := card_le_card_of_injOn f hmap hi
  have h := card_le_card_sdiff_add_card (s:=R) (t:=P)
  change R.card ≤ P.card + _
  omega

/-- Above the cube-root cutoff, each surviving composite has a unique prime
factorization with the smaller prime on the left of n and the larger on the right. -/
theorem split_at_cube {n z M m : ℕ} (hn : 1 ≤ n) (hm : m ∈ survivors n M)
    (hs : ∀ p, p.Prime → p ≤ z → p ∣ M) (hcut : n^2+2*n < (z+1)^3) :
    ¬m.Prime ↔ ∃! u : ℕ × ℕ, u.1.Prime ∧ u.2.Prime ∧
      z < u.1 ∧ u.1 ≤ n ∧ n < u.2 ∧ u.1*u.2=m := by
  obtain ⟨hI,hM⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
  have h1 : 1 ≤ n^2 := Nat.one_le_pow 2 n hn
  constructor
  · intro hnp
    let p := m.minFac
    let q := m/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ m := Nat.minFac_dvd m
    have he : p*q=m := Nat.mul_div_cancel' hd
    have hzp : z < p := by
      by_contra! h
      exact hp.coprime_iff_not_dvd.mp (hM.coprime_dvd_left hd) (hs p hp h)
    have hpn : p ≤ n := by
      by_contra! h
      have hh : (n+1)^2 ≤ m := (Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hnp)
      nlinarith
    have hnq : n < q := by
      by_contra! h
      have hh := Nat.mul_le_mul hpn h
      nlinarith
    have hq : q.Prime := by
      by_contra hc
      let r := q.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrm : r ∣ m := (Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p)
      have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrm
      have hsq : p^2 ≤ q := (Nat.pow_le_pow_left hpr 2).trans (Nat.minFac_sq_le_self (by omega) hc)
      have h3 := Nat.pow_le_pow_left hzp 3
      nlinarith [Nat.mul_le_mul_left p hsq]
    refine ⟨(p,q),⟨hp,hq,hzp,hpn,hnq,he⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,_,han,hnb,hab⟩
    change a*b=m at hab
    have hdiv : p ∣ a*b := hab ▸ hd
    rcases hp.dvd_mul.mp hdiv with h | h
    · have hpa : p=a := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
      subst a
      have hbq : b=q := Nat.eq_of_mul_eq_mul_left hp.pos (hab.trans he.symm)
      simp [hbq]
    · have := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
      change n < b at hnb
      omega
  · rintro ⟨⟨a,b⟩,⟨ha,hb,_,_,_,hab⟩,_⟩
    exact Nat.not_prime_of_mul_eq hab ha.ne_one hb.ne_one

/-- With the same modulus on both factors the correction is exact, provided
the initial sieve keeps every prime in the target interval. -/
theorem exact_count {n z M : ℕ} (hn : 1 ≤ n) (hz : 1 ≤ z)
    (hs : ∀ p, p.Prime → p ≤ z → p ∣ M) (hcut : n^2+2*n < (z+1)^3)
    (hkeep : ∀ p ∈ primes n, p.Coprime M) :
    (survivors n M).card = (primes n).card + (cover n z M M).card := by
  classical
  let R := survivors n M
  let P := primes n
  let C := cover n z M M
  let product (u : (_p : ℕ) × ℕ) := u.1*u.2
  have props (u) (hu : u ∈ C) : product u ∈ R \ P ∧
      u.1.Prime ∧ u.2.Prime ∧ z < u.1 ∧ u.1 ≤ n ∧ n < u.2 := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp hu
    obtain ⟨ha,haM⟩ := mem_filter.mp ha
    obtain ⟨hb,hbM⟩ := mem_filter.mp hb
    obtain ⟨hza,han⟩ := mem_Ioc.mp ha
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hb
    have hapos : 0 < u.1 := by omega
    have hl' := (Nat.div_lt_iff_lt_mul hapos).mp hl
    have hh' := (Nat.le_div_iff_mul_le hapos).mp hh
    have hnb : n < u.2 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h han]
    have hp_of_small (a : ℕ) (ha : 1 < a) (hc : a.Coprime M) (hbd : a < (z+1)^2) : a.Prime := by
      by_contra he
      let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpz : z < p := by
        by_contra! h
        exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd _)) (hs _ hp h)
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hpz 2).trans
        (Nat.minFac_sq_le_self (by omega) he))) hbd
    have hbBound : u.2 < (z+1)^2 := by
      by_contra! h
      have hh := Nat.mul_le_mul h hza
      nlinarith
    have hap := hp_of_small u.1 (by omega) haM (by omega)
    have hbp := hp_of_small u.2 (by omega) hbM hbBound
    have hR : product u ∈ R := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by dsimp [product]; nlinarith, by dsimp [product]; nlinarith⟩,
      Nat.Coprime.mul_left haM hbM⟩
    refine ⟨mem_sdiff.mpr ⟨hR,?_⟩,hap,hbp,hza,han,hnb⟩
    intro hp
    exact Nat.not_prime_mul hap.ne_one hbp.ne_one (mem_primes.mp hp).1
  have hi : Set.InjOn product ↑C := by
    intro a ha b hb he
    obtain ⟨ham,ha1,ha2,hza,han,hna⟩ := props a ha
    obtain ⟨_,hb1,hb2,hzb,hbn,hnb⟩ := props b hb
    have hnp := Nat.not_prime_mul ha1.ne_one ha2.ne_one
    obtain ⟨w,_,hw⟩ := (split_at_cube hn (mem_sdiff.mp ham).1 hs hcut).mp hnp
    have h₁ := hw (a.1,a.2) ⟨ha1,ha2,hza,han,hna,rfl⟩
    have h₂ := hw (b.1,b.2) ⟨hb1,hb2,hzb,hbn,hnb,he.symm⟩
    have hpair := h₁.trans h₂.symm
    exact Sigma.ext (congrArg Prod.fst hpair) (heq_of_eq (congrArg Prod.snd hpair))
  have hcover := card_le_card_of_injOn product (fun u hu => (props u hu).1) hi
  have hsub : P ⊆ R := by
    intro p hp
    obtain ⟨_,hl,hu⟩ := mem_primes.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by nlinarith⟩,hkeep _ hp⟩
  have hid := card_sdiff_add_card_eq_card hsub
  have hlow := lower_bound (W:=M) hn (dvd_refl M) hs
  change R.card ≤ P.card+C.card at hlow
  change R.card = P.card+C.card
  omega

/-- A positive difference suffices at the prescribed index. -/
theorem prime_of_margin {n z M W : ℕ} (hn : 1 ≤ n) (hw : W ∣ M)
    (hs : ∀ p, p.Prime → p ≤ z → p ∣ M)
    (h : (cover n z M W).card < (survivors n M).card) : SquareGapGeometry.hasPrime n := by
  have hb := lower_bound hn hw hs
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (primes n).card by omega)
  exact ⟨p,mem_primes.mp hp⟩

#print axioms exact_count
#print axioms split_at_cube
#print axioms lower_bound
#print axioms prime_of_margin
end LocalGoldbach.LegendreCofactorCount
