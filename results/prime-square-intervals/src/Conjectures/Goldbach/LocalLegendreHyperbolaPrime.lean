module

public import Conjectures.Goldbach.LocalLegendreConicBoxTest

@[expose] public section
namespace LocalGoldbach.ConicBox

/-- One nonnegative ordered point on the specified hyperbola in the box, and its
two coordinates are relatively prime. Uniqueness is among *all* points. -/
def UniqueHyperbola (n m : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ Hyperbola m a b ∧ a.Coprime b ∧
    ∀ x y : ℕ, x ≤ n → y ≤ n → Hyperbola m x y → x=a ∧ y=b

theorem det_zero_unique {m a b x y : ℕ} (hm : 0 < m)
    (h₁ : Hyperbola m a b) (h₂ : Hyperbola m x y) (hd : x*b=a*y) :
    x=a ∧ y=b := by
  unfold Hyperbola at h₁ h₂
  have he : m*y^2=m*b^2 := by
    nlinarith only [congrArg (fun z : ℕ => z^2) hd,congrArg (fun z : ℕ => z*b^2) h₂,
      congrArg (fun z : ℕ => z*y^2) h₁]
  have hs := Nat.eq_of_mul_eq_mul_left hm he
  have hy : y=b := by nlinarith
  exact ⟨by subst y; nlinarith,hy⟩

private theorem unique_at_prime {n p : ℕ} (hp : p.Prime) (lo : n^2 < p)
    {a b x y : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hx : x ≤ n) (hy : y ≤ n)
    (h₁ : Hyperbola p a b) (h₂ : Hyperbola p x y) : x=a ∧ y=b := by
  let : Fact p.Prime := ⟨hp⟩
  apply det_zero_unique hp.pos h₁ h₂
  unfold Hyperbola at h₁ h₂
  have hxa : x*b < p := (Nat.mul_le_mul hx hb).trans_lt (by simpa [pow_two] using lo)
  have hay : a*y < p := (Nat.mul_le_mul ha hy).trans_lt (by simpa [pow_two] using lo)
  have mod_eq (u v : ℕ) (h : u^2+p=2*v^2) : (u:ZMod p)^2=2*(v:ZMod p)^2 := by
    have he := congrArg (fun k : ℕ => (k:ZMod p)) h
    simpa using he
  have hi : ((x*b:ℕ):ZMod p)^2=((a*y:ℕ):ZMod p)^2 := by
    push_cast; rw [mul_pow,mul_pow,mod_eq _ _ h₁,mod_eq _ _ h₂]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with he|he
  · have ht := (ZMod.natCast_eq_natCast_iff' ..).mp he
    simpa [Nat.mod_eq_of_lt hxa,Nat.mod_eq_of_lt hay] using ht
  · have hd : p ∣ x*b+a*y := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast at he ⊢; linear_combination he)
    obtain ⟨k,hk⟩ := hd
    have hk' : k < 2 := by
      by_contra! hh; nlinarith [Nat.mul_le_mul_left p hh]
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp only [Nat.mul_zero] at hk; omega
    · simp at hk
      exfalso
      apply prime_times_not_square (a:=2*b*y+a*x) Nat.prime_three hp.ne_zero
      have hid : (2*b*y+a*x)^2 = p^2 + 2*(x*b+a*y)^2 := by
        zify at h₁ h₂ ⊢
        linear_combination -(2*(y:ℤ)^2-x^2)*h₁-(p:ℤ)*h₂
      rw [hid,hk]; ring

private theorem coprime_coords_at_prime {n p a b : ℕ} (hp : p.Prime) (lo : n^2 < p)
    (hb : b ≤ n) (h : Hyperbola p a b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro q hq hqa hqb
  have hq2 : q ∣ a^2 := dvd_pow hqa (by decide)
  have hq3 : q ∣ 2*b^2 := dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 2 ≠ 0)) _
  rw [←h] at hq3
  have hqp := (Nat.dvd_add_right hq2).mp hq3
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  have hb0 : b ≠ 0 := by rintro rfl; unfold Hyperbola at h; simp at h; omega
  have := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hqb
  omega

private theorem signed_abs (x : ℤ) : x=(x.natAbs:ℤ) ∨ x=-(x.natAbs:ℤ) := by omega

private theorem unique_implies_direction {m n : ℕ} (lo : n^2 < m) (hm : Odd m)
    (h : UniqueHyperbola n m) : OneDirection 2 n m := by
  obtain ⟨a,b,ha,hb,hab,hcop,huniq⟩ := h
  have hz := hab
  unfold Hyperbola at hz
  have hsz : SmallZero 2 n m a b := by
    refine ⟨by simpa,by simpa,?_,?_⟩
    · by_contra! hn
      simp at hn; obtain ⟨rfl,rfl⟩ := hn; simp at hz; omega
    · have he := congrArg (fun k : ℕ => (k:ZMod m)) hz
      simpa using he
  have hbunit : b.Coprime m := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqm
    have hd : q ∣ a^2+m := hz ▸ dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 2 ≠ 0)) _
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt (hq.dvd_of_dvd_pow ((Nat.dvd_add_left hqm).mp hd)) hqb) hcop
  have haunit : a.Coprime m := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqm
    have hqsum := dvd_add (dvd_pow hqa (by decide : 2 ≠ 0)) hqm
    rw [hz] at hqsum
    rcases hq.dvd_mul.mp hqsum with h2|h2
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      rw [he] at hqm
      have ho := Nat.odd_iff.mp hm
      omega
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqa (hq.dvd_of_dvd_pow h2)) hcop
  refine ⟨a,b,hsz,?_⟩
  intro x y hxy
  have hd : (m:ℤ) ∣ (x.natAbs:ℤ)^2-2*(y.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; have he := hxy.2.2.2; push_cast at he; linear_combination he
  have hp := hyperbola_level lo hxy.1 hxy.2.1 (by simpa using hxy.2.2.1) hd
  obtain ⟨hxa,hyb⟩ := huniq _ _ hxy.1 hxy.2.1 hp
  have hau := (ZMod.isUnit_iff_coprime ..).mpr haunit
  have hbu := (ZMod.isUnit_iff_coprime ..).mpr hbunit
  rcases (hxa ▸ signed_abs x : x=(a:ℤ) ∨ x=-(a:ℤ)) with h|h <;>
    rcases (hyb ▸ signed_abs y : y=(b:ℤ) ∨ y=-(b:ℤ)) with h'|h' <;>
    rw [h,h'] <;> push_cast <;> simp [hau,hbu]

/-- For the two splitting residue classes the finite primitive uniqueness test is
equivalent to primality. No factorization or primality test occurs on its right. -/
theorem prime_iff_unique_hyperbola {n m : ℕ} (lo : n^2 < m) (hi : m < (n+1)^2)
    (hm : 2 < m) (h8 : m%8=1 ∨ m%8=7) : m.Prime ↔ UniqueHyperbola n m := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  constructor
  · intro hp
    let : Fact m.Prime := ⟨hp⟩
    obtain ⟨a,b,ha,hb,hab⟩ := hyperbola_box lo hi ((ZMod.exists_sq_eq_two_iff (by omega)).mpr h8)
    exact ⟨a,b,ha,hb,hab,coprime_coords_at_prime hp lo hb hab,fun _ _ hx hy h =>
      unique_at_prime hp lo ha hb hx hy hab h⟩
  · intro h
    exact (prime_iff_box_direction lo hi hm ho).mpr (Or.inr (Or.inr (unique_implies_direction lo ho h)))

#print axioms prime_iff_unique_hyperbola
end LocalGoldbach.ConicBox
