import Rank
import Mathlib.Order.Filter.AtTopBot.Basic

namespace TotientGap
open Filter
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- A single bound on the rank, with all parameters eliminated except the multiplier. -/
def R (M : ℕ) := 273*(273*210^4*M^4)^3

def minusCap (M : ℕ) := M*(6*M*R M+1)^(4^(R M))
def plusCap (M : ℕ) := M*(48*M^2+1)^(8*M)

variable {n M K s r : ℕ}

lemma combine (u : s^4 ≤ 210^4*M^4*(r+1))
    (v : r+1 ≤ 65*M+208*s^3) : r+1 ≤ R M := by
  let B := 273*210^4*M^4
  have mb : M ≤ B := (Nat.le_self_pow (by decide : 4 ≠ 0) M).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have b : M ≤ B^3 := mb.trans (Nat.le_self_pow (by decide : 3 ≠ 0) B)
  have h : s^3 ≤ B^3 := by
    by_cases j : s^3 ≤ M
    · exact j.trans b
    have vp : r+1 ≤ 273*s^3 := by omega
    have l : s^4 ≤ 210^4*M^4*(273*s^3) := u.trans (Nat.mul_le_mul_left _ vp)
    have z : s ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s^3)
      unfold B
      nlinarith only [l]
    exact Nat.pow_le_pow_left z 3
  change r+1 ≤ 273*B^3
  omega

theorem minusRank (hn : 1 < n) (hm : 0 < M) (h : n.totient^2 ∣ M*(n^2-1)) :
    n.primeFactors.card + 1 ≤ R M ∧
    n ≤ M*(6*M*n.primeFactors.card+1)^(4^n.primeFactors.card) := by
  have d := h
  obtain ⟨K,hk⟩ := d
  have a : Near n M K := Or.inl (by
    rw [mul_comm K,←hk,←Nat.mul_add_one, Nat.sub_add_cancel (by nlinarith : 1 ≤ n^2)])
  obtain ⟨c,b⟩ := reduceNear (by omega) hm a
  obtain ⟨s,u,v⟩ := rank hn hm h c
  exact ⟨combine u v,b.trans (Nat.mul_le_mul_left _ c.bound)⟩

theorem minus (hn : 1 < n) (hm : 0 < M) (h : n.totient^2 ∣ M*(n^2-1)) :
    n ≤ minusCap M := by
  obtain ⟨a,b⟩ := minusRank hn hm h
  have t : n.primeFactors.card ≤ R M := by omega
  apply b.trans
  unfold minusCap
  gcongr; omega

lemma plusRank (hm : 0 < M) (h : n.totient^2 ∣ M*(n^2+1)) :
    4^n.primeFactors.card ≤ 8*M := by
  let r := n.primeFactors.card
  have u : (2^r)^2 ∣ (2*n.totient)^2 := pow_dvd_pow_of_dvd (twoTot n) 2
  rw [mul_pow] at u
  have v : 4^r ∣ 4*M*(n^2+1) := by
    rw [show 4^r = (2^r)^2 by rw [←pow_mul,mul_comm r,pow_mul];rfl,mul_assoc]
    exact u.trans (Nat.mul_dvd_mul (dvd_refl 4) h)
  have w : ∃ z, Odd z ∧ 2*(n^2+1) = 4*z ∨ Odd z ∧ n^2+1 = z := by
    rcases Nat.even_or_odd n with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨_,Or.inr ⟨⟨2*a^2,by rw [ha];ring⟩,rfl⟩⟩
    exact ⟨2*(a^2+a)+1,Or.inl ⟨⟨_,rfl⟩,by rw [ha];ring⟩⟩
  have f : ∃ z, Odd z ∧ 4^r ∣ 8*M*z := by
    obtain ⟨z,⟨o,e⟩|⟨o,e⟩⟩ := w
    · refine ⟨z,o,?_⟩
      rw [show 8*M*z = 4*M*(n^2+1) by nlinarith only [congrArg (· * M) e]]
      exact v
    exact ⟨z,o,v.trans ⟨2,by rw [←e];ring⟩⟩
  obtain ⟨z,o,d⟩ := f
  have cp : Nat.Coprime 4 z := (Nat.coprime_two_left.mpr o).pow_left 2
  exact Nat.le_of_dvd (by positivity) ((cp.pow_left r).dvd_of_dvd_mul_right d)

theorem plus (hn : 1 < n) (hm : 0 < M) (h : n.totient^2 ∣ M*(n^2+1)) :
    n ≤ plusCap M := by
  have vr := plusRank hm h
  obtain ⟨K,hk⟩ := h
  have a : Near n M K := Or.inr (by rw [mul_comm K,←hk,mul_add,mul_one])
  obtain ⟨c,b⟩ := reduceNear (by omega) hm a
  have u : n.primeFactors.card ≤ 8*M := (le_trans (@Nat.lt_two_pow_self _).le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)).trans vr
  have v : 6*M*n.primeFactors.card+1 ≤ 48*M^2+1 := by
    nlinarith only [Nat.mul_le_mul_left M u]
  apply (b.trans (Nat.mul_le_mul_left _ c.bound)).trans
  unfold plusCap
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right (by omega) vr))

/-- Denominator of a/b after cancellation, for b positive. -/
def den (a b : ℕ) := b / Nat.gcd b a

lemma den_spec {a b : ℕ} (hb : 0 < b) : 0 < den a b ∧ b ∣ den a b * a := by
  let g := Nat.gcd b a
  have e : den a b * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have p : 0 < den a b := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e;omega)
  have u : den a b * g ∣ den a b * a := Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right _ _)
  rw [e] at u
  exact ⟨p,u⟩

def dm (n : ℕ) := den (n^2-1) (n.totient^2)
def dp (n : ℕ) := den (n^2+1) (n.totient^2)

lemma growth {f g : ℕ → ℕ} (mono : Monotone g) (b : ∀ n, 1 < n → n ≤ g (f n)) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro c
  refine ⟨g c + 2,fun n u => ?_⟩
  by_contra! e
  have := (b n (by omega)).trans (mono e.le)
  omega

theorem minusGrowth : Tendsto dm atTop atTop := by
  apply growth (g := minusCap)
  · intro x y e; unfold minusCap R;gcongr; omega
  intro n hn
  have p := den_spec (a := n^2-1)
    (pow_pos (Nat.totient_pos.mpr (by omega : 0 < n)) 2)
  exact minus hn p.1 p.2

theorem plusGrowth : Tendsto dp atTop atTop := by
  apply growth (g := plusCap)
  · intro x y e; unfold plusCap;gcongr; omega
  intro n hn
  have p := den_spec (a := n^2+1)
    (pow_pos (Nat.totient_pos.mpr (by omega : 0 < n)) 2)
  exact plus hn p.1 p.2

theorem uniformPell {D y m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (eq : n^2 = D*y^2+1) (dv : n.totient ∣ m*y) : n ≤ minusCap (m^2) := by
  apply minus hn (pow_pos hm 2)
  apply dvd_trans (pow_dvd_pow_of_dvd dv 2)
  rw [mul_pow,eq,Nat.add_sub_cancel,mul_left_comm]
  exact dvd_mul_left _ _


theorem uniformNegativePell {D y m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (eq : n^2+1 = D*y^2) (dv : n.totient ∣ m*y) : n ≤ plusCap (m^2) := by
  apply plus hn (pow_pos hm 2)
  apply dvd_trans (pow_dvd_pow_of_dvd dv 2)
  rw [mul_pow,eq,mul_left_comm]
  exact dvd_mul_left _ _

lemma expCost {L : ℕ} (h : 0 < L) : 48*L^2+1 ≤ 2^(8*L) := by
  have e : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have g : 6 ≤ 6*L := by omega
  calc
    _ ≤ 2^6*(L+1)^2 := by nlinarith
    _ ≤ 2^(6*L)*(2^L)^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) g) (Nat.pow_le_pow_left e 2)
    _ = _ := by rw [←pow_mul,←pow_add,show 6*L+L*2 = 8*L by omega]

lemma plusSize (h : 0 < M) : plusCap M ≤ 2^(65*M^2) := by
  unfold plusCap
  calc
    _ ≤ 2^M*(2^(8*M))^(8*M) := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (expCost h) _)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma minusSize (h : 0 < M) : minusCap M ≤ 2^(2^(8*R M)) := by
  have g : M ≤ R M := by
    have l := Nat.le_self_pow (by decide : 4 ≠ 0) M
    have m : M ≤ 273*210^4*M^4 := l.trans (Nat.le_mul_of_pos_left _ (by decide))
    exact (m.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have p := h.trans_le g
  have b : 6*M*R M+1 ≤ 2^(8*R M) := by
    apply le_trans _ (expCost p)
    nlinarith only [Nat.mul_le_mul_right (R M) g,Nat.zero_le ((R M)^2)]
  have a : M+8*R M*4^(R M) ≤ 2^(8*R M) := by
    let L := R M
    have z : L ≤ 2^L := Nat.lt_two_pow_self.le
    have j : L ≤ L*4^L := Nat.le_mul_of_pos_right _ (by positivity)
    change M ≤ L at g
    change 0 < L at p
    change M+8*L*4^L ≤ 2^(8*L)
    calc
      _ ≤ 2^4*L*4^L := by nlinarith only [j,g,Nat.zero_le L]
      _ ≤ 2^4*2^L*4^L := by gcongr
      _ = 2^(4+L+2*L) := by rw [pow_add,pow_add,pow_mul];rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold minusCap
  calc
    _ ≤ 2^M*(2^(8*R M))^(4^R M) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left b _)
    _ ≤ _ := by rw [←pow_mul,←pow_add];exact Nat.pow_le_pow_right (by decide) a

theorem rates (hn : 1 < n) :
    n ≤ 2^(2^(8*R (dm n))) ∧ n ≤ 2^(65*(dp n)^2) := by
  have h := pow_pos (Nat.totient_pos.mpr (by omega : 0 < n)) 2
  have a := den_spec (a := n^2-1) h
  have b := den_spec (a := n^2+1) h
  exact ⟨(minus hn a.1 a.2).trans (minusSize a.1),(plus hn b.1 b.2).trans (plusSize b.1)⟩

end TotientGap
#print axioms TotientGap.minus
#print axioms TotientGap.plus
#print axioms TotientGap.minusGrowth
#print axioms TotientGap.plusGrowth
#print axioms TotientGap.uniformPell

#print axioms TotientGap.uniformNegativePell
#print axioms TotientGap.rates
