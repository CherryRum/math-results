module

public import Conjectures.Goldbach.LocalLegendreJacobiIntervals
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section
namespace LocalLegendre.SquarefreeRow
open Finset

private def res (a b d v : ℕ) := (Ioc a b).filter fun x => x ≡ v [MOD d]

private theorem discrepancy {a b d : ℕ} (ab : a≤b) (pos : 0<d) (v : ℕ) :
    ((b:ℚ)-a)/d-1 ≤ (res a b d v).card ∧ ((res a b d v).card:ℚ) ≤ ((b:ℚ)-a)/d+1 := by
  let A := ((a:ℚ)-v)/d
  let B := ((b:ℚ)-v)/d
  have le : A≤B := by dsimp [A,B]; gcongr
  have eq : ((res a b d v).card:ℤ)=⌊B⌋-⌊A⌋ := by
    rw [res,Nat.Ioc_filter_modEq_card _ _ pos,max_eq_left (sub_nonneg.mpr (Int.floor_mono le))]
  have eq' : ((res a b d v).card:ℚ)=(⌊B⌋:ℚ)-(⌊A⌋:ℚ) := by exact_mod_cast eq
  have step : B-A=((b:ℚ)-a)/d := by dsimp [A,B]; ring
  constructor <;> linarith only [eq',step,Int.floor_le A,Int.floor_le B,Int.lt_floor_add_one A,Int.lt_floor_add_one B]

/-- Counting multiples in an arbitrary half-open interval has rounding
error at most one. -/
theorem multiple_error {a b d : ℕ} (ab : a≤b) (dp : 0<d) :
    |(((Ioc a b).filter (d∣·)).card:ℚ)-((b:ℚ)-a)/d|≤1 := by
  have eq : res a b d 0=(Ioc a b).filter (d∣·) := by
    ext m; simp [res,Nat.modEq_zero_iff_dvd]
  have h := discrepancy ab dp 0
  rw [eq] at h
  exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem mod_six (x : ℕ) : x.Coprime 6 ↔ x ≡ 1 [MOD 6] ∨ x ≡ 5 [MOD 6] := by
  change x.gcd 6=1 ↔ x%6=1 ∨ x%6=5
  rw [Nat.gcd_comm x 6,Nat.gcd_rec 6 x]
  have h := Nat.mod_lt x (by decide : 0<6)
  interval_cases z : x%6 <;> decide

private theorem units {a b : ℕ} (ab : a≤b) :
    let S := (Ioc a b).filter (·.Coprime 6)
    ((b:ℚ)-a)/3-2≤S.card ∧ (S.card:ℚ)≤((b:ℚ)-a)/3+2 := by
  classical
  have eq : (Ioc a b).filter (·.Coprime 6)=res a b 6 1 ∪ res a b 6 5 := by
    ext x; simp [res,mod_six,and_or_left]
  have dis : Disjoint (res a b 6 1) (res a b 6 5) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (by decide : ¬1 ≡ 5 [MOD 6]) ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  dsimp only
  rw [eq,card_union_of_disjoint dis,Nat.cast_add]
  have one := discrepancy ab (by decide : 0<6) 1
  have five := discrepancy ab (by decide : 0<6) 5
  push_cast at *
  constructor <;> linarith

private def primes (n : ℕ) := (n.primesLE).filter (5≤·)

private theorem spec {n p : ℕ} (h : p∈primes n) : p.Prime ∧ 5≤p ∧ p≤n ∧ Odd p := by
  obtain ⟨h,lo⟩ := mem_filter.mp h
  obtain ⟨b,pp⟩ := Nat.mem_primesLE.mp h
  exact ⟨pp,lo,b,Nat.odd_iff.mpr (pp.eq_two_or_odd.resolve_left (by omega))⟩

private theorem inverse_sum (n : ℕ) : ∑ p∈primes n,1/(p:ℚ)^2≤1/8 := by
  let I (p : ℕ) := p/2-2
  let f (j : ℕ) : ℚ := 1/(4*((j:ℚ)+2))
  have rep (p : ℕ) (h : p∈primes n) : p=2*I p+5 := by
    obtain ⟨_,lo,_,odd⟩ := spec h
    dsimp [I]; rw [Nat.odd_iff] at odd; omega
  have sub : (primes n).image I ⊆ range n := by
    intro i hi
    obtain ⟨p,h,rfl⟩ := mem_image.mp hi
    have := (spec h).2.2.1
    have := rep p h
    exact mem_range.mpr (by omega)
  have bound (p : ℕ) (h : p∈primes n) : 1/(p:ℚ)^2≤f (I p)-f (I p+1) := by
    let j := I p
    have pp : (p:ℚ)=2*j+5 := by exact_mod_cast rep p h
    change 1/(p:ℚ)^2≤1/(4*((j:ℚ)+2))-1/(4*(((j+1:ℕ):ℚ)+2))
    rw [pp]; push_cast
    field_simp
    nlinarith only [sq_nonneg (j:ℚ)]
  have pos (i : ℕ) : 0≤f i-f (i+1) := by dsimp [f]; push_cast; apply sub_nonneg.mpr; gcongr; linarith
  calc
    _ ≤ ∑ p∈primes n, (f (I p)-f (I p+1)) := sum_le_sum bound
    _ = ∑ i∈(primes n).image I, (f i-f (i+1)) := by
      rw [sum_image]; intro p hp q hq eq; have := rep p hp; have := rep q hq; omega
    _ ≤ ∑ i∈range n,(f i-f (i+1)) := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
    _ = f 0 - f n := sum_range_sub' ..
    _ ≤ _ := by dsimp [f]; norm_num; positivity


def survivors (n : ℕ) := (JacobiIntervals.row n).filter Squarefree

theorem survivors_upper (n : ℕ) : ((survivors n).card:ℚ)≤2*n/3+2 := by
  have inc : survivors n ⊆ (Ioc (n^2) (n^2+2*n)).filter (·.Coprime 6) := by
    intro m hm
    obtain ⟨band,cop⟩ := mem_filter.mp (mem_filter.mp hm).1
    have b := mem_Ioo.mp band
    rw [show (n+1)^2=n^2+2*n+1 by ring] at b
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨b.1,by omega⟩,cop⟩
  have h := (units (Nat.le_add_right (n^2) (2*n))).2
  have c : ((survivors n).card:ℚ)≤_ := (Nat.cast_le (α:=ℚ)).mpr (card_le_card inc)
  push_cast at h
  linarith only [c,h]

private theorem prime_unit {p : ℕ} (pp : p.Prime) (big : 5≤p) : p.Coprime 6 := by
  apply pp.coprime_iff_not_dvd.mpr
  intro d
  rcases pp.dvd_mul.mp (show p∣2*3 from d) with dv|dv
  · have := Nat.le_of_dvd (by decide : 0<2) dv; omega
  · have := Nat.le_of_dvd (by decide : 0<3) dv; omega

/-- An elementary bound valid in every row. It counts only squarefree
integers coprime to six, and has no unspecified starting threshold. -/
theorem supply (n : ℕ) : n≤12*((survivors n).card+4) := by
  classical
  let A := n^2
  let B := n^2+2*n
  let S := (Ioc A B).filter (·.Coprime 6)
  let P := primes n
  let bad := S.filter (fun m => ¬Squarefree m)
  let F (p : ℕ) := res A B (p^2) 0
  have ab : A≤B := by dsimp [A,B]; omega
  have diff : (B:ℚ)-A=2*n := by dsimp [A,B]; push_cast; ring
  have rowEq : JacobiIntervals.row n=S := by
    ext m
    simp only [JacobiIntervals.row,S,mem_filter,mem_Ioo,mem_Ioc,A,B]
    rw [show (n+1)^2=n^2+2*n+1 by ring]; omega
  have incl : bad⊆P.biUnion F := by
    intro m hm
    obtain ⟨hs,ns⟩ := mem_filter.mp hm
    obtain ⟨band,cop⟩ := mem_filter.mp hs
    obtain ⟨lo,hi⟩ := mem_Ioc.mp band
    have ex := mt Nat.squarefree_iff_prime_squarefree.mpr ns
    push Not at ex
    obtain ⟨p,pp,dv⟩ := ex
    have pd := (dvd_mul_right p p).trans dv
    have pc := cop.coprime_dvd_left pd
    have zp : 5≤p := by
      by_contra! small
      have h := pp.two_le
      interval_cases p
      · exact (by decide : ¬Nat.Coprime 2 6) pc
      · exact (by decide : ¬Nat.Coprime 3 6) pc
      · exact (by decide : ¬Nat.Prime 4) pp
    have upper : p≤n := by
      have mm := Nat.le_of_dvd (by omega : 0<m) dv
      by_contra! large
      have zz := Nat.pow_le_pow_left (by omega : n+1≤p) 2
      dsimp [B] at hi
      nlinarith only [hi,zz,mm]
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨upper,pp⟩,zp⟩,
      mem_filter.mpr ⟨band,Nat.modEq_zero_iff_dvd.mpr (by simpa [pow_two] using dv)⟩⟩
  have unionBound := (card_le_card incl).trans card_biUnion_le
  have bound (p : ℕ) (h : p∈P) : ((F p).card:ℚ) ≤ (2*n:ℚ)*(1/(p:ℚ)^2)+1 := by
    have pp := (spec h).1
    have upper := (discrepancy ab (pow_pos pp.pos 2) 0).2
    rw [diff,Nat.cast_pow] at upper
    simpa only [F,div_eq_mul_inv,one_mul] using upper
  have psub : P⊆(Ioc 0 n).filter (·.Coprime 6) := by
    intro p h
    obtain ⟨pp,big,high,_⟩ := spec h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,high⟩,prime_unit pp big⟩
  have pc : (P.card:ℚ)≤n/3+2 := by
    have ub := (units (Nat.zero_le n)).2
    have ct : (P.card:ℚ)≤((Ioc 0 n).filter (·.Coprime 6)).card := by exact_mod_cast card_le_card psub
    simpa using ct.trans ub
  have loss : (bad.card:ℚ)≤(2*n:ℚ)*(1/8)+((n:ℚ)/3+2) := by
    calc
      _ ≤ ∑ p∈P,((F p).card:ℚ) := by exact_mod_cast unionBound
      _ ≤ ∑ p∈P,((2*n:ℚ)*(1/(p:ℚ)^2)+1) := sum_le_sum bound
      _ = (2*n:ℚ)*(∑ p∈P,1/(p:ℚ)^2)+P.card := by simp [sum_add_distrib,←mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (inverse_sum n) (by positivity)) pc
  have total := (units ab).1
  rw [diff] at total
  have rem : S \ bad=survivors n := by
    ext m; simp [survivors,rowEq,bad]; tauto
  have ct := card_sdiff_add_card_eq_card (show bad⊆S from filter_subset ..)
  rw [rem] at ct
  have split : ((survivors n).card:ℚ)+bad.card=S.card := by exact_mod_cast ct
  exact_mod_cast (show (n:ℚ)≤12*((survivors n).card+4) by linarith only [loss,total,split])

/-- On the surviving squarefree inputs the transform measures the exact
number of different prime factors, including the sign. -/
theorem squarefree_signal {m : ℕ} (large : 1<m) (cop : m.Coprime 6) (sf : Squarefree m) :
    TwoHoles.signal m=(-2:ℤ)^m.primeFactors.card := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e pp ep =>
    cases e with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        simp only [zero_add,pow_one] at *
        simp [(TwoHoles.prime_iff large cop).mp pp,pp.primeFactors]
      | succ k =>
        exact False.elim (Nat.squarefree_iff_prime_squarefree.mp sf q pp
          (by rw [←pow_two]; exact pow_dvd_pow q (by omega)))
  | coprime a b ha hb rel ia ib =>
    have left := ia ha (cop.coprime_dvd_left (dvd_mul_right a b)) (sf.squarefree_of_dvd (dvd_mul_right a b))
    have right := ib hb (cop.coprime_dvd_left (dvd_mul_left b a)) (sf.squarefree_of_dvd (dvd_mul_left b a))
    have prod := PolynomialTrace.mul_trace TwoHoles.holes (by omega : 0<a) (by omega : 0<b) rel
    simp only [TwoHoles.trace_holes] at prod
    rw [prod,left,right,rel.primeFactors_mul,card_union_of_disjoint rel.disjoint_primeFactors,pow_add]

#print axioms supply
#print axioms squarefree_signal
end LocalLegendre.SquarefreeRow
