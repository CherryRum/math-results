import Conjectures.Goldbach.LocalLegendreDivisorReadout

namespace LocalLegendre.FermatWindow
open Finset DivisorReadout

/-- All divisors in the truncated trial range are excluded. -/
def Rough (D m : ℕ) := ∀ d, 2 ≤ d → d ≤ D → ¬d ∣ m

/-- A difference of squares with both factors nontrivial, at one of L centers. -/
def Hit (n L m : ℕ) := ∃ j t : ℕ, 1 ≤ j ∧ j ≤ L ∧ t+1 < n+j ∧ m+t^2 = (n+j)^2

private theorem factor_of_hit {n L m : ℕ} (h : Hit n L m) : ¬m.Prime := by
  obtain ⟨j,t,_,_,bound,eq⟩ := h
  let a := n+j-t
  have restore : a+t=n+j := Nat.sub_add_cancel (by omega)
  have f : m=a*(a+2*t) := by nlinarith only [eq,congrArg (·^2) restore]
  have al : 1<a := by omega
  rw [f,Nat.prime_mul_iff]
  omega

/-- Cutting trial division by H below n trades against L square tests per candidate.
The quantitative budget comes from the first excluded Fermat center. -/
theorem prime_iff {n H L m : ℕ} (cut : 2 ≤ n-H) (hm : m ∈ window n)
    (budget : (H+L)^2 ≤ 2*L*(n+1)+L^2) :
    m.Prime ↔ Rough (n-H) m ∧ ¬Hit n L m := by
  obtain ⟨low,high⟩ := mem_Ioc.mp hm
  have n2 : 2≤n := by omega
  have sqn : n≤n^2 := Nat.le_self_pow (by decide : 2≠0) n
  have m1 : 1 < m := by omega
  constructor
  · intro mp
    refine ⟨?_,fun hit => factor_of_hit hit mp⟩
    intro d d2 small dvd
    rcases (Nat.dvd_prime mp).mp dvd with e|e <;> omega
  rintro ⟨rough,miss⟩
  by_contra composite
  let p := m.minFac
  let v := m/p
  have pd : p∣m := Nat.minFac_dvd m
  have prod : p*v=m := Nat.mul_div_cancel' pd
  have pl : 2≤p := (Nat.minFac_prime (by omega : m≠1)).two_le
  have pv : p≤v := Nat.minFac_le_div (by omega) composite
  have large : n-H<p := by by_contra! u; exact rough p pl u pd
  have vd : v∣m := ⟨p,by rw [←prod,Nat.mul_comm]⟩
  have oddp : p%2=1 := by
    have h : ¬2∣p := fun h => rough 2 le_rfl cut (h.trans pd)
    omega
  have oddv : v%2=1 := by
    have h : ¬2∣v := fun h => rough 2 le_rfl cut (h.trans vd)
    omega
  let t := (v-p)/2
  have vt : v=p+2*t := by dsimp [t]; omega
  let c := p+t
  have sq : m+t^2=c^2 := by dsimp [c]; rw [←prod,vt]; ring
  have cn : n < c := by
    by_contra! le
    have z := Nat.pow_le_pow_left le 2
    omega
  have pn : p≤n := by
    by_contra! lt
    have z := Nat.mul_le_mul lt (lt.trans_le pv)
    nlinarith only [z,prod,high]
  have upper : c≤n+L := by
    by_contra! fail
    let a := n+L+1-p
    have recov : p+a=n+L+1 := by dsimp [a]; omega
    have aBound : a≤H+L := by omega
    have sqBound := (Nat.pow_le_pow_left aBound 2).trans budget
    have minv : p+2*a≤v := by dsimp [c] at fail; omega
    have prodb := Nat.mul_le_mul_left p minv
    nlinarith only [prodb,prod,high,sqBound,congrArg (·^2) recov]
  apply miss
  refine ⟨c-n,t,by omega,by omega,?_,?_⟩
  · dsimp [c] at *; omega
  · rwa [Nat.add_sub_of_le cn.le]

/-- In a single square interval and n≥3 a square difference at the upper
endpoint automatically gives two nontrivial factors. -/
theorem single_square {n H m : ℕ} (n3 : 3≤n) (cut : 2≤n-H) (hm : m∈window n)
    (budget : (H+1)^2≤2*n+3) :
    m.Prime ↔ Rough (n-H) m ∧ ¬∃ t : ℕ, m+t^2=(n+1)^2 := by
  rw [prime_iff (L:=1) cut hm (by nlinarith only [budget])]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨j,t,lo,hi,_,eq⟩
    have h : j=1 := by omega
    exact ⟨t,h ▸ eq⟩
  · rintro ⟨t,eq⟩
    refine ⟨1,t,le_rfl,le_rfl,?_,eq⟩
    obtain ⟨low,_⟩ := mem_Ioc.mp hm
    by_contra! bad
    have nt : n≤t := by omega
    have sq := Nat.pow_le_pow_left nt 2
    nlinarith only [sq,low,eq,Nat.mul_le_mul n3 (show 1≤n by omega),Nat.mul_le_mul_right n n3]

#print axioms prime_iff
#print axioms single_square
end LocalLegendre.FermatWindow
