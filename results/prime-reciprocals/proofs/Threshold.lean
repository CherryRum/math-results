import Budget
import Mathlib.Data.Nat.Sqrt

/-! The parameter a is the square of the threshold A. -/
namespace NearInteger
open Finset SignedGiuga Weighted

def Pair (a : ℚ) (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
    ((p = q ∧ 1 ≤ a) ∨ (p < q ∧ ((p:ℚ)+q)^2 ≤ a*n))

def InRange (a : ℚ) (n : ℕ) : Prop :=
  ∃ k : ℕ, (S n - k)^2 * n ≤ a

theorem two_primes {a : ℚ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q) :
    S (p*q)^2 * (p*q:ℕ) ≤ a ↔
    (p=q ∧ 1 ≤ a) ∨ (p<q ∧ ((p:ℚ)+q)^2 ≤ a*(p*q:ℕ)) := by
  have u : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have v : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have sp : S p = 1/(p:ℚ) := by simp [S,hp.primeFactors]
  rcases hl.eq_or_lt with rfl|lt
  · have e : S (p*p) = 1/(p:ℚ) := by
      simp [S,Nat.primeFactors_mul hp.ne_zero hp.ne_zero,hp.primeFactors]
    rw [e,show (1/(p:ℚ))^2 * (p*p:ℕ) = 1 by push_cast; field_simp]
    simp
  · have nd : ¬q ∣ p := fun d => lt.not_ge (Nat.le_of_dvd hp.pos d)
    rw [prime_part hq hp.ne_zero nd,sp]
    simp only [lt.ne,lt,false_and,true_and,false_or,Nat.cast_mul]
    rw [← mul_le_mul_iff_left₀ (mul_pos u v)]
    field_simp
    ring_nf

/-- Large composite integers on the zero level have exactly two prime
factors counted with multiplicity. -/
theorem classify_zero {a : ℚ} {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (hg : a^3 < (n:ℚ)) : S n ^ 2 * n ≤ a ↔ Pair a n := by
  constructor
  · intro h
    let p := n.minFac
    let q := n/p
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hd : p ∣ n := Nat.minFac_dvd _
    have he : p*q=n := Nat.mul_div_cancel' hd
    have h₀ : 0 < n := by omega
    have hu : p ≤ q := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      simpa only [sq] using Nat.minFac_sq_le_self h₀ hc
    have hq : q.Prime := by
      by_contra hq
      have hp' : p ≤ q.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by have := hp.two_le; omega : q ≠ 1)).two_le
        ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left _ _))
      have sq' := (Nat.pow_le_pow_left hp' 2).trans
        (Nat.minFac_sq_le_self (hp.pos.trans_le hu) hq)
      have le : p^3 ≤ n := by
        rw [←he, pow_succ']
        exact Nat.mul_le_mul_left _ sq'
      have ls : 1/(p:ℚ) ≤ S n := single_le_sum (f:=fun t : ℕ => 1/(t:ℚ))
        (fun _ _ => by positivity) (Nat.mem_primeFactors.mpr ⟨hp,hd,h₀.ne'⟩)
      have rat : 0 < (p:ℚ) := by exact_mod_cast hp.pos
      have rs : (p:ℚ)^3 ≤ (n:ℚ) := by exact_mod_cast le
      have pa : (p:ℚ) ≤ a := by
        calc
          _ = (1/(p:ℚ))^2 * (p:ℚ)^3 := by field_simp
          _ ≤ (1/(p:ℚ))^2 * n := mul_le_mul_of_nonneg_left rs (sq_nonneg _)
          _ ≤ S n ^ 2 * n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by positivity) ls 2) (by positivity)
          _ ≤ _ := h
      have ne : (n:ℚ) ≤ a * (p:ℚ)^2 := by
        have g : (1/(p:ℚ))^2 * n ≤ a :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by positivity) ls 2) (Nat.cast_nonneg n)).trans h
        field_simp at g
        linarith
      exact hg.not_ge (ne.trans (by
        rw [show a^3 = a * a^2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rat.le pa 2) (rat.le.trans pa)))
    refine ⟨p,q,hp,hq,he.symm,?_⟩
    rw [←he] at h ⊢
    exact (two_primes hp hq hu).mp h
  · rintro ⟨p,q,hp,hq,rfl,g⟩
    exact (two_primes hp hq (g.elim (fun h => h.1.le) (fun h => h.1.le))).mpr g

theorem pair_small {a : ℚ} {n : ℕ} (ha : a ≤ 4) (h : Pair a n) :
    ∃ p : ℕ, p.Prime ∧ n=p^2 ∧ 1 ≤ a := by
  obtain ⟨p,q,hp,_,rfl,x⟩ := h
  rcases x with ⟨rfl,s⟩|⟨l,e⟩
  · exact ⟨p,hp,(sq p).symm,s⟩
  have lt : (p:ℚ) < q := by exact_mod_cast l
  push_cast at e
  nlinarith [mul_le_mul_of_nonneg_right ha (show (0:ℚ) ≤ (p:ℚ)*q by positivity),
    sq_pos_of_pos (sub_pos.mpr lt)]

theorem positive_level {Y n k : ℕ} {a : ℚ} (hk : 0 < k)
    (hn : 0 < n) (ht : 9*a*(Y:ℚ)^4 ≤ n) (h : (S n-k)^2*n ≤ a) : Close n Y := by
  have np : (0:ℚ) < n := by exact_mod_cast hn
  have b : (|S n-k| * (Y:ℚ)^2)^2 ≤ (1/3:ℚ)^2 := by
    apply le_of_mul_le_mul_right _ np
    rw [mul_pow,sq_abs]
    linarith [mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ (Y:ℚ)^4 by positivity)]
  exact ⟨k,hk,(pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp b⟩

open scoped Classical
noncomputable def census (X : ℕ) (a : ℚ) :=
  (Ioc X (2*X)).filter fun n => ¬n.Prime ∧ InRange a n

noncomputable def pairs (X : ℕ) (a : ℚ) :=
  (Ioc X (2*X)).filter (Pair a)

theorem sandwich {X Y : ℕ} {a : ℚ} (hx : 1 ≤ X) (hy : 0 < Y)
    (hg : a^3 ≤ X) (ht : 9*a*(Y:ℚ)^4 ≤ X) :
    pairs X a ⊆ census X a ∧
      (census X a).card ≤ (pairs X a).card + errorBound (2*X) Y := by
  have sub : pairs X a ⊆ census X a := by
    intro n hn
    obtain ⟨v,h⟩ := mem_filter.mp hn
    have l := (mem_Ioc.mp v).1
    have hc : ¬n.Prime := by
      obtain ⟨p,q,hp,hq,rfl,_⟩ := h
      intro e
      have h₁ := (e.dvd_iff_eq hq.ne_one).mp (dvd_mul_left q p)
      exact hp.ne_one (mul_right_cancel₀ hq.ne_zero (h₁.trans (one_mul q).symm))
    have big := hg.trans_lt (show (X:ℚ) < n by exact_mod_cast l)
    exact mem_filter.mpr ⟨v,hc,0,by simpa using
      (classify_zero (hx.trans_lt l) hc big).mpr h⟩
  refine ⟨sub,?_⟩
  have h : (census X a \ pairs X a).card ≤ errorBound (2*X) Y := by
    apply positive_count hy
    intro n hn
    obtain ⟨c,nv⟩ := mem_sdiff.mp hn
    obtain ⟨i,hc,k,good⟩ := mem_filter.mp c
    obtain ⟨l,u⟩ := mem_Ioc.mp i
    have lp : 0 < n := by omega
    have b : (X:ℚ) < n := by exact_mod_cast l
    refine ⟨lp,u,?_⟩
    by_cases h₀ : k = 0
    · rw [h₀,Nat.cast_zero,sub_zero] at good
      exact (nv (mem_filter.mpr ⟨i,(classify_zero (hx.trans_lt l) hc
        (hg.trans_lt b)).mp good⟩)).elim
    exact positive_level (Nat.pos_of_ne_zero h₀) lp (ht.trans b.le) good
  have eq := card_sdiff_add_card_eq_card sub
  omega

theorem below_two {X Y : ℕ} {a : ℚ} (hx : 64 ≤ X) (hy : 0 < Y)
    (ha : a ≤ 4) (ht : 9*a*(Y:ℚ)^4 ≤ X) :
    (census X a).card ≤ (2*X).sqrt + errorBound (2*X) Y := by
  have g : a^3 ≤ (X:ℚ) := by
    have h₁ : (64:ℚ) ≤ X := by exact_mod_cast hx
    by_cases h : 0 ≤ a
    · exact (pow_le_pow_left₀ h ha 3).trans (by norm_num; exact hx)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg a)]
  have u : pairs X a ⊆ (Icc 1 (2*X).sqrt).image (fun p => p^2) := by
    intro n e
    obtain ⟨i,pair⟩ := mem_filter.mp e
    obtain ⟨p,hp,hp',_⟩ := pair_small ha pair
    exact mem_image.mpr ⟨p,mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr
      (hp'.symm.trans_le (mem_Ioc.mp i).2)⟩,hp'.symm⟩
  have le := (card_le_card u).trans card_image_le
  rw [Nat.card_Icc] at le
  have upper := (sandwich (by omega : 1 ≤ X) hy g ht).2
  omega

#print axioms classify_zero
#print axioms positive_level
#print axioms sandwich
#print axioms below_two
end NearInteger
