module

public import ConjectureLab.LehmerTotient.PellOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact classification of positive solutions of x² = 1 + 2y²
with φ(x) dividing y. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.PellCut

private theorem exceptional_three {x y : ℕ} (h3 : 3 ∣ x) (ho : Odd x)
    (hy : ¬4 ∣ y) (he : x^2 = 2*y^2+1) (hd : x.totient ∣ y) : x = 3 := by
  obtain ⟨m,rfl⟩ := h3
  by_cases hm : 3 ∣ m
  · rw [Nat.totient_mul_of_dvd hm] at hd
    have hy' := (dvd_mul_right 3 m.totient).trans hd
    obtain ⟨u,hu⟩ := hy'
    have he' : 3*(3*m^2) = 3*(6*u^2)+1 := by rw [hu] at he; nlinarith
    omega
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hm] at hd
  have hh := Nat.odd_iff.mp ho
  by_contra ht
  obtain ⟨v,hv⟩ := Nat.totient_even (show 2 < m by omega)
  apply hy
  exact dvd_trans (show 4 ∣ (3:ℕ).totient*m.totient from
    ⟨v,by rw [hv,Nat.totient_prime Nat.prime_three]; omega⟩) hd

theorem classification {x y : ℕ} (hx : 1 < x) (he : x^2 = 2*y^2+1)
    (hd : x.totient ∣ y) : x = 3 ∧ y = 2 := by
  have hy : 0 < y := by by_contra! h; nlinarith
  obtain ⟨a,b,_,_,ha,hf,hg,hc⟩ := half hy he
  have ho : Odd x := by
    rw [hf,add_comm]
    exact Even.add_odd (even_two_mul _) (ha.pow)
  rcases hc with h|⟨_,hb,h3⟩
  · obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx.ne'
    have hp2 : 2 < p := by
      have := hp.two_le
      have := Nat.odd_iff.mp (ho.of_dvd_nat hpx)
      omega
    have hr : (2*(a:ZMod p))^2 = 2 := by
      have hd' : 2*a^2 = x+1 := by omega
      have ht : (2:ZMod p)*(a:ZMod p)^2 = (x:ZMod p)+1 := by
        simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
          congrArg (fun z : ℕ => (z:ZMod p)) hd'
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpx,zero_add] at ht
      rw [mul_pow,show (2:ZMod p)^2 = 2*2 by ring,mul_assoc,ht,mul_one]
    have hpφ := (Nat.totient_dvd_of_dvd hpx).trans hd
    rw [Nat.totient_prime hp] at hpφ
    exact (order_obstruction hp hp2 hpx hy he hr hpφ).elim
  have hy' : ¬4 ∣ y := by
    rw [hg,mul_assoc]
    have := Nat.odd_iff.mp (ha.mul hb)
    omega
  have h := exceptional_three h3 ho hy' he hd
  rw [h] at he
  exact ⟨h,by nlinarith⟩

theorem totient_pell_iff {x y : ℕ} (hx : 1 < x) :
    x^2 = 2*y^2+1 ∧ x.totient ∣ y ↔ x = 3 ∧ y = 2 := by
  constructor
  · exact fun ⟨he,hd⟩ => classification hx he hd
  rintro ⟨rfl,rfl⟩
  decide

/-- Applies to every divisor of a candidate of index two and every
multiple of the corresponding totient. -/
theorem divisor_gap {n d y : ℕ} (h : Counterexample n) (he : n = 2*n.totient+1)
    (hd : d ∣ n) (hd' : 1 < d) (hy : d.totient ∣ y) : d^2 ≠ 2*y^2+1 := by
  intro eq
  obtain ⟨rfl,_⟩ := classification hd' eq hy
  have := index_mod_three h hd he
  omega

end ConjectureLab.LehmerTotient.PellCut
