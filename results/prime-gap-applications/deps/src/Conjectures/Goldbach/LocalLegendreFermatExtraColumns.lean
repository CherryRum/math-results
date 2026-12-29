import Conjectures.Goldbach.LocalLegendreFermatExactFallback

namespace LocalLegendre.FermatExtraColumns
open Finset DivisorReadout FermatWindow FermatPairs

/-- Least odd cofactor strictly above the lower square, at fixed p. -/
def firstOdd (n p : ℕ) := 2*((n^2/p+1)/2)+1
def center (n p q : ℕ) := (p+q-2)/2-n
def limit (n D : ℕ) := ((n-D)^2-1)/(2*(D+1))

private theorem first_bounds {n p q : ℕ} (pp : 0<p) (lo : n^2<p*q) (odd : q%2=1) :
    firstOdd n p≤q ∧ n^2<p*firstOdd n p ∧ (firstOdd n p)%2=1 := by
  have f : n^2/p<q := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa [mul_comm] using lo)
  have gap : n^2/p<firstOdd n p := by unfold firstOdd; omega
  exact ⟨by unfold firstOdd; omega,by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul pp).mp gap,
    by unfold firstOdd; omega⟩

/-- Each non-first multiple determines a center j; at that j the smaller
factor is recovered from one integer square root. -/
theorem recover {n D p q : ℕ} (dp : D<p) (pn : p≤n) (po : p%2=1) (qo : q%2=1)
    (win : p*q∈window n) (late : q≠firstOdd n p) :
    let j := center n p q
    1≤j ∧ j≤limit n D ∧ Nat.sqrt (j*(2*n+j))=n-p+j ∧ p+q=2*(n+j+1) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp win
  have pp : 0<p := by omega
  obtain ⟨fq,base,fo⟩ := first_bounds pp lo qo
  have room : firstOdd n p+2≤q := by omega
  let v := q-2
  have vr : v+2=q := by dsimp [v]; omega
  have fv : firstOdd n p≤v := by omega
  have bottom : n^2<p*v := base.trans_le (Nat.mul_le_mul_left _ fv)
  let a := n-p
  let c := (p+v)/2
  have two : p+v=2*c := by dsimp [c,v]; omega
  have nc : n<c := by
    by_contra! bad
    have square := Nat.pow_le_pow_left bad 2
    nlinarith only [bottom,square,congrArg (·^2) two,sq_nonneg ((p:ℤ)-v)]
  let j := center n p q
  have ncj : n+j=c := by dsimp [j,center,c,v] at *; omega
  have pa : p+a=n := Nat.add_sub_of_le pn
  have eq : p+q=2*(n+j+1) := by omega
  have vform : v=p+2*(a+j) := by omega
  have x := congrArg (p*·) vform
  have y := congrArg (p*·) vr
  let R := j*(2*n+j)
  have form : p*v+(a+j)^2=n^2+R := by dsimp [R]; rw [←pa]; nlinarith only [x]
  have lower : (a+j)^2<R := by omega
  have upper : R<(a+j+1)^2 := by
    have le : p*v≤n^2+2*a := by nlinarith only [hi,y,pa]
    nlinarith only [le,form,Nat.zero_le j]
  have sqrt : R.sqrt=a+j := le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr upper)) (Nat.le_sqrt'.mpr lower.le)
  have product : 2*j*p≤a^2+2*a := by
    nlinarith only [hi,congrArg (·^2) pa,x,y,pa]
  have ah : a+1≤n-D := by omega
  have square := Nat.pow_le_pow_left ah 2
  have m := Nat.mul_le_mul_left (2*j) dp
  have den : j*(2*(D+1))≤(n-D)^2-1 := by
    have z : j*(2*(D+1))+1≤(n-D)^2 := by nlinarith only [m,product,square]
    omega
  exact ⟨by omega,(Nat.le_div_iff_mul_le (by positivity)).mpr den,sqrt,eq⟩

private theorem factors {n D m : ℕ} (d2 : 2≤D) (dn : D≤n) (win : m∈window n) (r : Rough D m)
    (comp : ¬m.Prime) :
    let p := m.minFac
    let q := m/p
    p.Prime ∧ D<p ∧ p≤n ∧ p%2=1 ∧ q%2=1 ∧ p*q=m := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp win
  have sn := Nat.le_self_pow (by decide : 2≠0) n
  have ml : 1 < m := by omega
  have pr := Nat.minFac_prime (by omega : m≠1)
  have pd := Nat.minFac_dvd m
  have prod := Nat.mul_div_cancel' pd
  have large : D < m.minFac := by by_contra! b; exact r _ pr.two_le b pd
  have psmall : m.minFac≤n := by
    by_contra! bad
    have s := Nat.pow_le_pow_left bad 2
    have fit := Nat.minFac_sq_le_self (by omega : 0 < m) comp
    nlinarith only [s,fit,hi]
  have no : ¬2∣m := r 2 le_rfl d2
  have od : m.minFac%2=1 := by
    have : ¬2∣m.minFac := fun h => no (h.trans pd); omega
  have oq : (m/m.minFac)%2=1 := by
    have hq : m/m.minFac∣m := ⟨m.minFac,by simpa [mul_comm] using prod.symm⟩
    have : ¬2∣m/m.minFac := fun h => no (h.trans hq); omega
  exact ⟨pr,large,psmall,od,oq,prod⟩

/-- Beyond the first odd cofactor for each smaller prime, at most one
surviving composite is charged to each center. Valid for every cutoff D≥2. -/
theorem row_bound {n D : ℕ} (d2 : 2≤D) (dn : D≤n) :
    (((window n).filter (fun m => m.Coprime D.factorial ∧ ¬m.Prime)).card)≤
      ((Ioc D n).filter Nat.Prime).card+limit n D := by
  let bad := (window n).filter (fun m => m.Coprime D.factorial ∧ ¬m.Prime)
  let label (m : ℕ) : ℕ ⊕ ℕ :=
    let p := m.minFac
    let q := m/p
    if q=firstOdd n p then Sum.inl p else Sum.inr (center n p q)
  let S := ((Ioc D n).filter Nat.Prime).disjSum (Icc 1 (limit n D))
  have data {m : ℕ} (hm : m∈bad) :
      label m∈S ∧
      (∀ p, label m=Sum.inl p → m=p*firstOdd n p) ∧
      (∀ j, label m=Sum.inr j → m.minFac+Nat.sqrt (j*(2*n+j))=n+j ∧
        m.minFac+m/m.minFac=2*(n+j+1)) := by
    obtain ⟨win,cop,comp⟩ := mem_filter.mp hm
    have lo := (mem_Ioc.mp win).1
    have sn := Nat.le_self_pow (by decide : 2≠0) n
    obtain ⟨pp,large,small,po,qo,prod⟩ := factors d2 dn win ((FermatResidueWheel.trial_eq (by omega : m≠1)).mpr cop) comp
    by_cases first : m/m.minFac=firstOdd n m.minFac
    · have lab : label m=Sum.inl m.minFac := by simp [label,first]
      rw [lab]
      refine ⟨mem_disjSum.mpr ?_,?_,by simp⟩
      · simp [mem_filter,mem_Ioc,large,small,pp]
      · rintro p e; injection e with e; subst p; rw [←first]; exact prod.symm
    · let j := center n m.minFac (m/m.minFac)
      have lab : label m=Sum.inr j := by simp [label,first,j]
      obtain ⟨jl,ju,sr,eq⟩ := recover large small po qo (show m.minFac*(m/m.minFac)∈window n by rw [prod]; exact win) first
      rw [lab]
      refine ⟨?_,by simp,?_⟩
      · simp [S,mem_Icc,jl,ju,j]
      · intro v eq'
        injection eq' with a
        subst v
        change Nat.sqrt (j*(2*n+j))=n-m.minFac+j at sr
        exact ⟨by omega,eq⟩
  have fit := card_le_card_of_injOn (s:=bad) (t:=S) label (fun _ h => (data h).1) (by
    intro a ha b hb eq
    cases h : label a with
    | inl p => exact ((data ha).2.1 p h).trans ((data hb).2.1 p (eq.symm.trans h)).symm
    | inr j =>
      obtain ⟨al,ar⟩ := (data ha).2.2 j h
      obtain ⟨bl,br⟩ := (data hb).2.2 j (eq.symm.trans h)
      have p : a.minFac=b.minFac := by omega
      have q : a/a.minFac=b/b.minFac := by omega
      have l := Nat.mul_div_cancel' (Nat.minFac_dvd a)
      have r := Nat.mul_div_cancel' (Nat.minFac_dvd b)
      rw [q,p] at l; exact l.symm.trans r)
  simpa [S,Nat.card_Icc] using fit

#print axioms recover
#print axioms row_bound
end LocalLegendre.FermatExtraColumns
