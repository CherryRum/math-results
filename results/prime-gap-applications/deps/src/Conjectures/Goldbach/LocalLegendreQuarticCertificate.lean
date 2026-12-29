module

public import Conjectures.Goldbach.LocalLegendreJacobiTrace
public import Conjectures.Goldbach.LocalLegendreEllipticProjective

@[expose] public section
namespace LocalLegendre.QuarticCertificate
open QuarticMoment QuarticOrders EllipticCertificate EllipticCertificate.Projective

private theorem inert {q : ℕ} [Fact q.Prime] (ms : ¬IsSquare (-1:ZMod q)) (a : ZMod q) :
    excess a=0 := by
  have h := quadraticChar_sum_comp_eq_zero_of_odd (f:=fun x : ZMod q => x*(x^2+a)) ms (by intro x; ring)
  simpa only [excess,map_mul] using h

/-- The Hasse bound for this family, from the second moment alone. When
-A has a square root, the group cardinal is also a multiple of four. -/
theorem card_constraints {q : ℕ} [Fact q.Prime] (odd : q≠2) {a : ZMod q} (an : a≠0) :
    let c := Nat.card (curve (R:=ZMod q) a.val 0).Point
    ((c:ℤ)-q-1)^2 ≤ 4*q ∧ (IsSquare (-a) → 4∣c) := by
  let c := Nat.card (curve (R:=ZMod q) a.val 0).Point
  change ((c:ℤ)-q-1)^2≤4*q ∧ (IsSquare (-a) → 4∣c)
  have pp : q.Prime := Fact.out
  have parity := pp.eq_two_or_odd.resolve_left odd
  have ch : ringChar (ZMod q)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have count : (c:ℤ)=q+1+excess a := twist_count odd an
  rw [show (c:ℤ)-q-1=excess a by linarith]
  by_cases ms : IsSquare (-1:ZMod q)
  · have one := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr ms
    have modq := FiniteField.isSquare_neg_one_iff.mp ms
    simp only [ZMod.card] at modq
    have qr : q%4=1 := by omega
    obtain ⟨g,ng⟩ := quadraticChar_exists_neg_one ch
    have sq := pair_squares ch one ng
    by_cases s : IsSquare a
    · obtain ⟨u,hu⟩ := s
      rw [←pow_two] at hu
      have un : u≠0 := by rintro rfl; simp [hu] at an
      have tr : excess a=quadraticChar (ZMod q) u * excess (1:ZMod q) := by simpa [hu] using change_scale 1 u un
      rw [tr,mul_pow,quadraticChar_sq_one un,one_mul]
      refine ⟨by nlinarith only [sq,sq_nonneg (excess g)],?_⟩
      intro _
      have res := ((JacobiTrace.prime_iff pp.one_lt qr).mp pp).1
      rw [JacobiTrace.prime_trace] at res
      rw [tr] at count
      rcases quadraticChar_dichotomy un with sign|sign <;> rw [sign] at count <;>
        rcases Int.natAbs_eq (excess (1:ZMod q)) with he|he <;> omega
    · have ng' := quadraticChar_neg_one_iff_not_isSquare.mpr s
      have h := pair_squares ch one ng'
      refine ⟨by nlinarith only [h,sq_nonneg (excess (1:ZMod q))],?_⟩
      intro neg
      have pos := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr an)).mpr neg
      rw [←neg_one_mul a,map_mul,one,one_mul,ng'] at pos
      contradiction
  · have modq : q%4=3 := by
      by_contra e
      exact ms (FiniteField.isSquare_neg_one_iff.mpr (by simpa using e))
    rw [inert ms] at count ⊢
    exact ⟨by positivity,fun _ => by omega⟩

/-- The small-factor test uses the four rational two-torsion points and
an odd-order witness on the same curve. It accepts r just above n/4. -/
theorem prime_from_reductions {m A t r : ℕ}
    (large : 1<m) (odd : Odd m) (unit : A.Coprime m) (root : m∣t^2+A) (ro : Odd r)
    (points : ∀ q : ℕ, (pq : Fact q.Prime) → q∣m →
      ∃ P : (curve (R:=ZMod q) A 0).Point, addOrderOf P=r)
    (size : m.sqrt+1+(4*m.sqrt).sqrt<4*r) : m.Prime := by
  by_contra bad
  let q := m.minFac
  have pq : q.Prime := Nat.minFac_prime (by omega)
  let _ : Fact q.Prime := ⟨pq⟩
  let _ : NeZero m := ⟨by omega⟩
  have dv : q∣m := Nat.minFac_dvd m
  have qo := odd.ne_two_of_dvd_nat dv
  let a : ZMod q := A
  have az : a≠0 := cast_unit dv unit
  have hs : IsSquare (-a) := by
    refine ⟨(t:ZMod q),?_⟩
    have h := (ZMod.natCast_eq_zero_iff ..).mpr (dv.trans root)
    push_cast at h
    change -(A:ZMod q)=(t:ZMod q)*t
    linear_combination -h
  obtain ⟨pt,ord⟩ := points q ⟨pq⟩ dv
  let c := Nat.card (curve (R:=ZMod q) A 0).Point
  have eqc : curve (R:=ZMod q) a.val 0=curve (R:=ZMod q) A 0 := by
    simp [curve,a]
  have hc := card_constraints qo az
  dsimp only at hc
  rw [eqc] at hc
  change ((c:ℤ)-q-1)^2≤4*q ∧ _ at hc
  have rc : r∣c := ord ▸ addOrderOf_dvd_natCard pt
  have tz : r.Coprime 4 := (Nat.Coprime.pow_right 2
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun d => ro.ne_two_of_dvd_nat d rfl)).symm)
  have div : 4*r∣c := tz.symm.mul_dvd_of_dvd_of_dvd (hc.2 hs) rc
  have : Finite (curve (R:=ZMod q) A 0).Point := (card_bound A 0 q).1
  have cp : 0<c := Nat.card_pos
  have bigger := Nat.le_of_dvd cp div
  have qs : q≤m.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) bad)
  have gap : (4*m.sqrt).sqrt+1≤c-(q+1) := by omega
  have plus : q+1≤c := by omega
  have low := Nat.lt_succ_sqrt' (4*m.sqrt)
  have sq := Nat.pow_le_pow_left gap 2
  have ident : ((c-(q+1):ℕ):ℤ)=(c:ℤ)-q-1 := by rw [Nat.cast_sub plus]; push_cast; ring
  have upper : (c-(q+1))^2≤4*q := by exact_mod_cast (ident ▸ hc.1)
  exact low.not_ge (sq.trans (upper.trans (Nat.mul_le_mul_left 4 qs)))

theorem prime_from_four {m A t r : ℕ} {Q : XY} {V : Coords (ZMod m)}
    (large : 1<m) (odd : Odd m) (unit : A.Coprime m) (root : m∣t^2+A)
    (rp : r.Prime) (ro : r≠2) (qg : good m A 0 Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : V.z.val.Coprime m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z))
    (size : m.sqrt+1+(4*m.sqrt).sqrt<4*r) : m.Prime := by
  let _ : NeZero m := ⟨by omega⟩
  exact prime_from_reductions large odd unit root (Nat.odd_iff.mpr (rp.eq_two_or_odd.resolve_left ro))
    (fun _ _ d => odd_order d rp qg chain counter nonzero endX endY) size

/-- Bounded, executable checks for a fully factored odd order. Only the
chosen part of the adjacent norm needs to be factored. -/
def check (m A t R : ℕ) (Q : XY) (fs : List ℕ) : Bool :=
  let v := run m A Q (bits R)
  good m A 0 Q && decide (1<m ∧ m%2=1 ∧ A.Coprime m ∧ m∣t^2+A ∧ R%2=1 ∧
    m.sqrt+1+(4*m.sqrt).sqrt<4*R ∧ fs.prod=R ∧ scalar 1 (bits R)+1=R ∧
    v.z.val.Coprime m ∧ v.x=Q.1*v.z ∧ v.y= -(Q.2*v.z)) &&
    fs.eraseDups.all (fun f => let ops := bits (R/f+1)
      decide (scalar 1 ops=R/f ∧ (run m A Q ops).z.val.Coprime m))

theorem certified {m A t R : ℕ} {Q : XY} {fs : List ℕ}
    (primes : ∀ f∈fs,f.Prime) (ok : check m A t R Q fs=true) :
    ∃ _ : Fact m.Prime, ∃ P : (curve (R:=ZMod m) A 0).Point, addOrderOf P=R := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨onC,large,odd,unit,root,ro,size,prod,c,uz,ex,ey⟩,all⟩ := ok
  let _ : NeZero m := ⟨by omega⟩
  have pts (q : ℕ) [Fact q.Prime] (d : q∣m) :=
    factored_order d onC rfl c uz ex ey fs prod primes (fun f mem =>
      of_decide_eq_true (List.all_eq_true.mp all f (by simpa using mem)))
  have pm := prime_from_reductions large (Nat.odd_iff.mpr odd) unit root (Nat.odd_iff.mpr ro) (fun q _ => pts q) size
  let _ : Fact m.Prime := ⟨pm⟩
  exact ⟨inferInstance,pts m (dvd_refl _)⟩

#print axioms certified
#print axioms card_constraints
#print axioms prime_from_four
end LocalLegendre.QuarticCertificate
