import Conjectures.Goldbach.LocalLegendreFermatWindow

namespace LocalLegendre.FermatPairs
open Finset FermatWindow DivisorReadout

/-- Symmetric prime pairs whose product lies in the row. -/
def offsets (n H : ℕ) := (Icc 1 H).filter (fun t =>
  t^2≤2*n ∧ (n+1-t).Prime ∧ (n+1+t).Prime)

def entry (n t : ℕ) := (n+1-t)*(n+1+t)

noncomputable def roughRow (n H : ℕ) : Finset ℕ := by
  classical exact (window n).filter (Rough (n-H))

private theorem small_prime {D a m : ℕ} (r : Rough D m) (dv : a∣m)
    (two : 2≤a) (size : a<(D+1)^2) : a.Prime := by
  by_contra comp
  have l := (Nat.minFac_prime (by omega : a≠1)).two_le
  have h : D<a.minFac := by
    by_contra! bound
    exact r _ l bound ((Nat.minFac_dvd a).trans dv)
  have z := Nat.minFac_sq_le_self (by omega : 0<a) comp
  have big := Nat.pow_le_pow_left h 2
  exact (size.not_ge (big.trans z))

/-- Exact correction. The only composites left in the row by the short sieve
are products of paired primes symmetric about n+1. -/
theorem correction {n H : ℕ} (n3 : 3≤n) (cut : 2≤n-H)
    (budget : (H+1)^2≤2*n+3) (room : n+1+H<(n-H+1)^2) :
    (roughRow n H).filter (fun m => ¬m.Prime) = (offsets n H).image (entry n) := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨r,comp⟩ := mem_filter.mp hm
    obtain ⟨win,rough⟩ := mem_filter.mp (show m∈(window n).filter (Rough (n-H)) from r)
    have h := single_square n3 cut win budget
    have hit : ∃ t : ℕ, m+t^2=(n+1)^2 := by by_contra no; exact comp (h.mpr ⟨rough,no⟩)
    obtain ⟨t,sq⟩ := hit
    obtain ⟨lo,hi⟩ := mem_Ioc.mp win
    have t2 : t^2≤2*n := by nlinarith only [lo,sq]
    have tp : 1≤t := by
      by_contra! z
      have zt : t=0 := by omega
      rw [zt] at sq
      nlinarith only [hi,sq]
    have small : t<n := by
      by_contra! l
      have z := Nat.pow_le_pow_left l 2
      nlinarith only [z,t2,Nat.mul_le_mul_right n n3,n3]
    let a := n+1-t
    let b := n+1+t
    have center : a+t=n+1 := Nat.sub_add_cancel (by omega)
    have f : a*b=m := by dsimp [b]; nlinarith only [sq,congrArg (·^2) center,congrArg (a*·) center,congrArg (t*·) center]
    have two : 2≤a := by omega
    have ad : a∣m := ⟨b,f.symm⟩
    have bd : b∣m := ⟨a,by rw [mul_comm]; exact f.symm⟩
    have large : n-H<a := by by_contra! bound; exact rough a two bound ad
    have th : t≤H := by omega
    have pa := small_prime rough ad two (show a<(n-H+1)^2 by omega)
    have pb := small_prime rough bd (by dsimp [b]; omega) (by dsimp [b]; omega)
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨tp,th⟩,t2,pa,pb⟩,f⟩
  · intro hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨rng,t2,pa,pb⟩ := mem_filter.mp ht
    obtain ⟨tp,th⟩ := mem_Icc.mp rng
    have center : n+1-t+t=n+1 := Nat.sub_add_cancel (by omega)
    have sq : entry n t+t^2=(n+1)^2 := by
      dsimp [entry]
      nlinarith only [congrArg (·^2) center,congrArg ((n+1-t)*·) center,congrArg (t*·) center]
    have win : entry n t∈window n := mem_Ioc.mpr ⟨by nlinarith only [sq,t2],
      by nlinarith only [sq,Nat.mul_le_mul tp tp]⟩
    have rough : Rough (n-H) (entry n t) := by
      intro d dl du dvd
      have pr := Nat.minFac_prime (by omega : d≠1)
      have dd := (Nat.minFac_dvd d).trans dvd
      have le := Nat.minFac_le (by omega : 0<d)
      rcases pr.dvd_mul.mp dd with h|h
      · have e := (Nat.prime_dvd_prime_iff_eq pr pa).mp h; omega
      · have e := (Nat.prime_dvd_prime_iff_eq pr pb).mp h; omega
    exact mem_filter.mpr ⟨(show entry n t∈(window n).filter (Rough (n-H)) from
      mem_filter.mpr ⟨win,rough⟩),fun prime => ((single_square n3 cut win budget).mp prime).2 ⟨t,sq⟩⟩

/-- A sufficient condition for Legendre in terms of rough numbers near n²
and offset pairs at the much smaller scale n. -/
theorem count_identity {n H : ℕ} (n3 : 3≤n) (cut : 2≤n-H)
    (budget : (H+1)^2≤2*n+3) (room : n+1+H<(n-H+1)^2) :
    (roughRow n H).card=((window n).filter Nat.Prime).card+(offsets n H).card := by
  classical
  have primes : (roughRow n H).filter Nat.Prime=(window n).filter Nat.Prime := by
    ext m
    simp only [roughRow,mem_filter]
    constructor
    · rintro ⟨⟨w,_⟩,p⟩; exact ⟨w,p⟩
    · rintro ⟨w,p⟩; exact ⟨⟨w,((single_square n3 cut w budget).mp p).1⟩,p⟩
  have inj : Set.InjOn (entry n) (offsets n H:Set ℕ) := by
    intro a ha b hb same
    have eq (t : ℕ) (ht : t∈offsets n H) : entry n t+t^2=(n+1)^2 := by
      have bound := (mem_Icc.mp (mem_filter.mp ht).1).2
      have recov : n+1-t+t=n+1 := Nat.sub_add_cancel (by omega)
      unfold entry
      nlinarith only [congrArg (·^2) recov,congrArg ((n+1-t)*·) recov,congrArg (t*·) recov]
    have sq : a^2=b^2 := by linarith only [eq a ha,eq b hb,same]
    exact Nat.pow_left_injective (by decide : 2≠0) sq
  have h := card_filter_add_card_filter_not (s:=roughRow n H) Nat.Prime
  rw [primes,correction n3 cut budget room,card_image_of_injOn inj] at h
  exact h.symm

#print axioms correction
#print axioms count_identity
end LocalLegendre.FermatPairs
