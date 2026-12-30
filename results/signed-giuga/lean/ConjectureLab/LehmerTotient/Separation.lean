module

public import ConjectureLab.LehmerTotient.Structure
import Mathlib.Tactic.Ring

/-! Exact separation of a near-extremal reference product. The approximation
algorithm is external. Only the displayed integer inequalities are needed. -/

@[expose] public section

namespace ConjectureLab.LehmerTotient
open Finset

/-- A reduced approximation a/b to G/H, accurate enough to separate all
positive X up to U from the line GX = HY. -/
def Separator (G H U b : ℕ) : Prop :=
  ∃ a e : ℕ, b.Coprime a ∧ U < b ∧ a*H ≤ b*G+e ∧ b*G ≤ a*H+e ∧ 2*e*U < H

theorem separator_gap {G H U b X Y w : ℕ} (cert : Separator G H U b)
    (hx : 0 < X) (hu : X ≤ U) (eq : H*Y = G*X+w) :
    H < 2*b*w := by
  obtain ⟨a, e, hcop, hb, ha, hg, he⟩ := cert
  have herr : 2*(e*X) < H := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ hu).trans_lt he
  have hax : a*X < b*Y := by
    rcases lt_trichotomy (a*X) (b*Y) with h | h | h
    · exact h
    · have hd : b ∣ a*X := ⟨Y, h⟩
      have := Nat.le_of_dvd hx (hcop.dvd_of_dvd_mul_left hd)
      omega
    · have hh : H*(b*Y+1) ≤ b*(H*Y)+e*X := calc
        _ ≤ H*(a*X) := Nat.mul_le_mul_left _ h
        _ = a*H*X := by ring
        _ ≤ (b*G+e)*X := Nat.mul_le_mul_right X ha
        _ = b*(G*X)+e*X := by ring
        _ ≤ b*(H*Y)+e*X := by
          rw [eq, Nat.mul_add b (G*X)]
          omega
      rw [show H*(b*Y+1) = b*(H*Y)+H by ring] at hh
      omega
  have hh : b*(G*X)+H ≤ b*(H*Y)+e*X := calc
    _ = b*G*X+H := by ring
    _ ≤ (a*H+e)*X+H := Nat.add_le_add_right (Nat.mul_le_mul_right X hg) _
    _ = H*(a*X+1)+e*X := by ring
    _ ≤ H*(b*Y)+e*X := Nat.add_le_add_right (Nat.mul_le_mul_left H hax) _
    _ = _ := by ring
  rw [eq, Nat.mul_add b (G*X)] at hh
  rw [mul_assoc]
  omega

/-- Clearing denominators in the union bound 1-∏(1-1/p) ≤ |s|/q. -/
theorem tail_union_bound {q : ℕ} {s : Finset ℕ} (hq : 1 < q) (hs : ∀ p ∈ s, q ≤ p) :
    q*(∏ p ∈ s, p) ≤ q*(∏ p ∈ s, (p-1)) + s.card*(∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self p s)
    have hi := ih fun r hr => hs r (mem_insert_of_mem hr)
    let A := ∏ r ∈ s, r
    let B := ∏ r ∈ s, (r-1)
    have hba : B ≤ A := prod_le_prod fun r _ => Nat.sub_le r 1
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    calc
      q*(p*A) = p*(q*A) := by ring
      _ ≤ p*(q*B + s.card*A) := Nat.mul_le_mul_left p hi
      _ = q*((p-1)*B) + s.card*(p*A) + q*B := by
        rw [Nat.mul_add p, show p*(q*B) = (p-1+1)*(q*B) by rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]]
        ring
      _ ≤ q*((p-1)*B) + s.card*(p*A) + p*A :=
        Nat.add_le_add_left (Nat.mul_le_mul h hba) _
      _ = _ := by ring

/-- The least remaining factor is bounded even when the others are unbounded. -/
theorem least_tail_lt {G H X Y C q b U : ℕ} {s : Finset ℕ}
    (cert : Separator G H U b) (hx : 0 < X) (hu : X ≤ U) (hc : 0 < C) (hcx : C < G*X)
    (hmem : q ∈ s) (hq : 1 < q) (hs : ∀ p ∈ s, q ≤ p)
    (he : G*X*(∏ p ∈ s, p) = H*Y*(∏ p ∈ s, (p-1)) + C) :
    q < 2*b*s.card*Y := by
  let A := ∏ p ∈ s, p
  let B := ∏ p ∈ s, (p-1)
  have hba : B < A := prod_lt_prod_of_nonempty₀
    (fun p hp => by have := hs p hp; omega)
    (fun p hp => by have := hs p hp; omega) ⟨q, hmem⟩
  change G*X*A = H*Y*B+C at he
  have hxy : G*X < H*Y := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (G*X) (show B+1 ≤ A from hba)
    have h₂ := Nat.mul_le_mul_right B h
    rw [Nat.mul_add, mul_one] at h₁
    omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hxy.le
  have hgap := separator_gap cert hx hu hw
  have hcost : w*q < s.card*(H*Y) := by
    have ht : q*A ≤ q*B + s.card*A := tail_union_bound hq hs
    have h := Nat.mul_le_mul_left (H*Y) ht
    rw [show H*Y*(q*A) = q*(G*X*A)+w*q*A by rw [hw]; ring,
      show H*Y*(q*B+s.card*A) = q*(H*Y*B)+s.card*(H*Y)*A by ring,
      he, Nat.mul_add q (H*Y*B)] at h
    have := Nat.mul_pos (by omega : 0 < q) hc
    exact Nat.lt_of_mul_lt_mul_right (a := A) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := H)
  calc
    H*q < 2*b*w*q := Nat.mul_lt_mul_of_pos_right hgap (by omega)
    _ = 2*b*(w*q) := by ring
    _ ≤ 2*b*(s.card*(H*Y)) := Nat.mul_le_mul_left _ hcost.le
    _ = _ := by ring

/-- A short positive residue cannot be zero modulo H. -/
theorem final_residue {G H X Y C z a d : ℕ} (hz : 0 < z) (hx : 0 < X)
    (hr : z + a*G = d*H) (hs : z*X + a*C < H) (he : G*X = H*Y+C) : False := by
  have h : H ∣ z*X + a*C := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_right H Y) a)).mpr
    rw [show a*(H*Y)+(z*X+a*C) = z*X + a*(H*Y+C) by ring, ← he,
      show z*X+a*(G*X) = (z+a*G)*X by ring, hr]
    exact dvd_mul_of_dvd_left (dvd_mul_left H d) X
  exact hs.not_ge (Nat.le_of_dvd (by have := Nat.mul_pos hz hx; omega) h)

/-- A finite table of separating fractions excludes every completion,
regardless of how large the primes in the remaining set might be. -/
theorem no_separated_tail {G H C N z a d : ℕ} (U : ℕ → ℕ)
    (hc : 0 < C) (hz : 0 < z) (hr : z + a*G = d*H) (hs : z*U 0 + a*C < H)
    (steps : ∀ t, 0 < t → t ≤ N → ∃ b, Separator G H (U t) b ∧
      U t * (2*b*t*U t) ≤ U (t-1))
    {s : Finset ℕ} {X Y : ℕ} (hn : s.card ≤ N) (hp : ∀ p ∈ s, 1 < p)
    (hx : 0 < X) (hcx : C < G*X) (ux : X ≤ U s.card) (uy : Y ≤ U s.card)
    (he : G*X*(∏ p ∈ s, p) = H*Y*(∏ p ∈ s, (p-1)) + C) : False := by
  induction s using Finset.strongInductionOn generalizing X Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [prod_empty, mul_one] at he
      exact final_residue hz hx hr
        ((Nat.add_le_add_right (Nat.mul_le_mul_left z ux) _).trans_lt hs) he
    let q := s.min' hne
    have hq : q ∈ s := min'_mem s hne
    obtain ⟨b, cert, step⟩ := steps s.card (card_pos.mpr hne) hn
    have bound : q ≤ 2*b*s.card*U s.card :=
      (least_tail_lt cert hx ux hc hcx hq (hp q hq) (fun p h => min'_le s p h) he).le.trans
        (Nat.mul_le_mul_left _ uy)
    have hq' := hp q hq
    apply ih (s.erase q) (erase_ssubset hq) (X := X*q) (Y := Y*(q-1))
    · rw [card_erase_of_mem hq]; omega
    · exact fun p h => hp p (mem_erase.mp h).2
    · exact Nat.mul_pos hx (by omega)
    · rw [← mul_assoc]
      exact hcx.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    · rw [card_erase_of_mem hq]
      exact (Nat.mul_le_mul ux bound).trans step
    · rw [card_erase_of_mem hq]
      exact (Nat.mul_le_mul uy ((Nat.sub_le q 1).trans bound)).trans step
    · rw [← prod_erase_mul s (fun p => p) hq,
        ← prod_erase_mul s (fun p => p-1) hq] at he
      simpa only [mul_assoc, mul_left_comm, mul_comm] using he

end ConjectureLab.LehmerTotient
