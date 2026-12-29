import Conjectures.Goldbach.LocalLegendreFermatExtraColumns

namespace LocalLegendre.FermatExtraColumns
open Finset DivisorReadout LocalGoldbach.LegendreCofactorCount

section
-- Use bounded trial division so that the finite tables reduce in the kernel.
local instance (priority := 2000) (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff (2≤p ∧ p.Coprime p.sqrt.factorial) (by
    constructor
    · rintro ⟨lo,h⟩
      apply Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
      intro d d2 ds dv
      have := Nat.eq_one_of_dvd_coprimes h dv (Nat.dvd_factorial (by omega) ds)
      omega
    · intro hp
      have bound : p.sqrt<p := Nat.sqrt_lt'.mpr (by nlinarith only [hp.two_le])
      exact ⟨hp.two_le,hp.coprime_factorial_of_lt bound⟩)

/-- Test the first odd cofactor once for each potential smaller prime. -/
def firstPrimes (n D : ℕ) := (Ioc D n).filter (fun p => p.Prime ∧ (firstOdd n p).Prime)

def extraPair (n j : ℕ) : ℕ×ℕ :=
  let t := Nat.sqrt (j*(2*n+j))
  (n+j-t,n+j+t+2)

private def decode (n : ℕ) : ℕ ⊕ ℕ → ℕ×ℕ
  | .inl p => (p,firstOdd n p)
  | .inr j => extraPair n j

private def encode (n p q : ℕ) : ℕ ⊕ ℕ :=
  if q=firstOdd n p then .inl p else .inr (center n p q)

private def valid (n D p q : ℕ) := D<p ∧ p≤n ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p*q∈window n

/-- Each candidate j costs one square root and two primality tests near n.
Checking its label excludes the first cofactor already counted. -/
def extraCenters (n D : ℕ) : Finset ℕ :=
  (Icc 1 (limit n D)).filter (fun j =>
    let (p,q) := extraPair n j
    D<p ∧ p≤n ∧ n<q ∧ p.Prime ∧ q.Prime ∧ n^2<p*q ∧ p*q≤n^2+2*n ∧
      q≠firstOdd n p ∧ center n p q=j)

theorem mem_first {n D p : ℕ} :
    p∈firstPrimes n D ↔ p∈Ioc D n ∧ p.Prime ∧ (firstOdd n p).Prime := mem_filter

theorem mem_extra {n D j : ℕ} :
    j∈extraCenters n D ↔ j∈Icc 1 (limit n D) ∧
      (let (p,q) := extraPair n j
       D<p ∧ p≤n ∧ n<q ∧ p.Prime ∧ q.Prime ∧ n^2<p*q ∧ p*q≤n^2+2*n ∧
         q≠firstOdd n p ∧ center n p q=j) := mem_filter

theorem extra_count_le (n D : ℕ) : (extraCenters n D).card≤limit n D := by
  exact (card_filter_le ..).trans (by simp [Nat.card_Icc])
end

private theorem first_win {p n : ℕ} (pos : 0<p) (small : p≤n) :
    p*firstOdd n p∈window n ∧ n<firstOdd n p := by
  have low : n^2/p<firstOdd n p := by unfold firstOdd; omega
  have high : firstOdd n p≤n^2/p+2 := by unfold firstOdd; omega
  have l : n^2<p*firstOdd n p := by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp low
  have hi := Nat.mul_le_mul_right p high
  have rem := Nat.div_mul_le_self (n^2) p
  refine ⟨mem_Ioc.mpr ⟨l,by nlinarith only [hi,rem,small]⟩,?_⟩
  by_contra! bad
  nlinarith only [Nat.mul_le_mul small bad,l]

private theorem tag_data {n D : ℕ} {u : ℕ⊕ℕ}
    (h : u∈(firstPrimes n D).disjSum (extraCenters n D)) :
    let (p,q) := decode n u
    valid n D p q ∧ encode n p q=u := by
  cases u with
  | inl p =>
    obtain ⟨r,pp,qp⟩ := mem_first.mp (inl_mem_disjSum.mp h)
    obtain ⟨d,small⟩ := mem_Ioc.mp r
    obtain ⟨win,upper⟩ := first_win pp.pos small
    exact ⟨⟨d,small,upper,pp,qp,win⟩,by simp [encode]⟩
  | inr j =>
    obtain ⟨_,rest⟩ := mem_extra.mp (inr_mem_disjSum.mp h)
    obtain ⟨d,pn,nq,pp,qp,lo,hi,notfirst,c⟩ := rest
    exact ⟨⟨d,pn,nq,pp,qp,mem_Ioc.mpr ⟨lo,hi⟩⟩,by simp [encode,notfirst,c]⟩

/-- Exact arbitrary-row formula once the preliminary cutoff exceeds the
cube-root threshold. Large row entries need only a preliminary gcd. -/
theorem column_identity {n D : ℕ} (d2 : 2≤D) (dn : D≤n) (cube : n^2+2*n<(D+1)^3) :
    ((window n).filter (fun m => m.Coprime D.factorial)).card =
      ((window n).filter Nat.Prime).card + (firstPrimes n D).card + (extraCenters n D).card := by
  classical
  let R := (window n).filter (fun m => m.Coprime D.factorial)
  let B := R.filter (fun m => ¬m.Prime)
  let T := (firstPrimes n D).disjSum (extraCenters n D)
  let f (u : ℕ⊕ℕ) := (decode n u).1*(decode n u).2
  have small (p : ℕ) (pp : p.Prime) (l : p≤D) : p∣D.factorial := Nat.dvd_factorial pp.pos l
  have valid_mem {p q : ℕ} (g : valid n D p q) : p*q∈B := by
    obtain ⟨dp,_,qn,pp,qp,win⟩ := g
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨win,Nat.coprime_mul_iff_left.mpr
      ⟨pp.coprime_factorial_of_lt dp,qp.coprime_factorial_of_lt (dn.trans_lt qn)⟩⟩,
      Nat.not_prime_of_mul_eq rfl pp.ne_one qp.ne_one⟩
  have pair_inj {p q a b : ℕ} (v : valid n D p q) (w : valid n D a b) (eq : p*q=a*b) : (p,q)=(a,b) := by
    obtain ⟨_,ps,_,pp,_,_⟩ := v
    obtain ⟨_,_,bn,ap,bp,_⟩ := w
    have dv : p∣a*b := ⟨q,eq.symm⟩
    rcases pp.dvd_mul.mp dv with h|h
    · have id := (Nat.prime_dvd_prime_iff_eq pp ap).mp h
      subst a; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos eq)
    · have id := (Nat.prime_dvd_prime_iff_eq pp bp).mp h; omega
  have card : T.card=B.card := by
    apply card_bij (fun u _ => f u)
    · intro u hu; exact valid_mem (tag_data hu).1
    · intro u hu v hv eq
      obtain ⟨good,eu⟩ := tag_data hu
      obtain ⟨other,ev⟩ := tag_data hv
      have same : decode n u=decode n v := pair_inj good other eq
      exact eu.symm.trans ((congrArg (fun z : ℕ×ℕ => encode n z.1 z.2) same).trans ev)
    · intro m hm
      obtain ⟨rr,comp⟩ := mem_filter.mp hm
      obtain ⟨win,_⟩ := mem_filter.mp rr
      obtain ⟨⟨p,q⟩,properties,_⟩ := (split_at_cube (by omega : 1≤n) rr small cube).mp comp
      obtain ⟨pp,qp,dp,pn,qn,prod⟩ := properties
      change p*q=m at prod
      have win' : p*q∈window n := by rw [prod]; exact win
      by_cases first : q=firstOdd n p
      · exact ⟨Sum.inl p,inl_mem_disjSum.mpr (mem_first.mpr ⟨mem_Ioc.mpr ⟨dp,pn⟩,pp,first ▸ qp⟩),
          by change p*firstOdd n p=m; rwa [←first]⟩
      · let j := center n p q
        have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have qo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
        obtain ⟨jl,ju,root,eq⟩ := recover dp pn po qo win' first
        change Nat.sqrt (j*(2*n+j))=n-p+j at root
        change p+q=2*(n+j+1) at eq
        have pair : extraPair n j=(p,q) := by
          unfold extraPair
          rw [root]
          change (n+j-(n-p+j),n+j+(n-p+j)+2)=(p,q)
          congr 1 <;> omega
        refine ⟨Sum.inr j,inr_mem_disjSum.mpr (mem_extra.mpr ⟨mem_Icc.mpr ⟨jl,ju⟩,?_⟩),?_⟩
        · dsimp only; rw [pair]
          exact ⟨dp,pn,qn,pp,qp,(mem_Ioc.mp win').1,(mem_Ioc.mp win').2,first,rfl⟩
        · change (extraPair n j).1*(extraPair n j).2=m; rwa [pair]
  have prime_set : R.filter Nat.Prime=(window n).filter Nat.Prime := by
    ext m
    simp only [R,mem_filter]
    constructor
    · rintro ⟨⟨w,_⟩,pr⟩; exact ⟨w,pr⟩
    · rintro ⟨w,pr⟩
      have l := (mem_Ioc.mp w).1
      have ns := Nat.le_self_pow (by decide : 2≠0) n
      exact ⟨⟨w,pr.coprime_factorial_of_lt (by omega)⟩,pr⟩
  have h := card_filter_add_card_filter_not (s:=R) Nat.Prime
  rw [prime_set] at h
  change _+B.card=R.card at h
  change ((firstPrimes n D).disjSum (extraCenters n D)).card=B.card at card
  rw [card_disjSum] at card
  change R.card=_
  omega

/-- Geometric uncertainty after counting the first cofactor in each column. -/
theorem accuracy {n A : ℕ} (positive : 0<A) (room : 16*A^2≤n) :
    let D := n-A*n.sqrt
    let R := ((window n).filter (fun m => m.Coprime D.factorial)).card
    let P := ((window n).filter Nat.Prime).card
    let B := (firstPrimes n D).card
    P+B≤R ∧ R≤P+B+A^2 := by
  let H := A*n.sqrt
  let D := n-H
  have hsq : H^2≤A^2*n := by
    dsimp [H]; rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
  have half : 2*H≤n := by
    by_contra! higher
    have sq := Nat.pow_le_pow_left higher 2
    nlinarith only [sq,Nat.mul_le_mul_right n room,hsq]
  have posSq : 1≤A^2 := pow_pos positive _
  have size : 8≤D := by dsimp [D]; omega
  have nd : n≤2*D := by dsimp [D]; omega
  have dn : D≤n := Nat.sub_le ..
  have cube : n^2+2*n<(D+1)^3 := by
    have sq := Nat.pow_le_pow_left nd 2
    have cub := Nat.mul_le_mul_right (D^2) size
    nlinarith only [sq,nd,cub,Nat.zero_le (D^2)]
  have same : n-D=H := by dsimp [D]; omega
  have bound : limit n D≤A^2 := by
    unfold limit
    rw [same]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have mult := Nat.mul_le_mul_left (A^2) (show n≤2*(D+1) by omega)
    nlinarith only [hsq,mult,Nat.sub_le (H^2) 1,Nat.zero_le D]
  have count := column_identity (by omega : 2≤D) dn cube
  have corr := (extra_count_le n D).trans bound
  let P := ((window n).filter Nat.Prime).card
  let B := (firstPrimes n D).card
  let R := ((window n).filter (fun m => m.Coprime D.factorial)).card
  change R=P+B+(extraCenters n D).card at count
  change P+B≤R ∧ R≤P+B+A^2
  constructor <;> omega

set_option exponentiation.threshold 8192 in
/-- An explicit error bound valid at every index in this infinite range. -/
theorem accuracy_large {n : ℕ} (hn : 2^4096≤n) :
    let D := n-2^45*n.sqrt
    let P := ((window n).filter Nat.Prime).card
    let R := ((window n).filter (fun m => m.Coprime D.factorial)).card
    let B := (firstPrimes n D).card
    P+B≤R ∧ R≤P+B+2^90 := by
  have room : 16*(2^45)^2≤n := by
    apply le_trans _ hn
    calc 16*((2:ℕ)^45)^2 = 2^94 := by norm_num
         _ ≤ 2^4096 := Nat.pow_le_pow_right (by decide) (by decide)
  simpa only [←pow_mul] using accuracy (A:=2^45) (by decide) room

#print axioms accuracy
#print axioms accuracy_large
#print axioms column_identity
end LocalLegendre.FermatExtraColumns
