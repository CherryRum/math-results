import RationalWindow
import Mathlib.Basic.Real.Basic

/-! Counting near a real target separated from reciprocal sums of small supports. -/
namespace RealWindow
open Finset SignedGiuga NearInteger

def Close (x : ℝ) (n Y : ℕ) : Prop :=
  |(S n : ℝ) - x| * (Y:ℝ)^2 ≤ 1/3

def Separated (x : ℝ) (X H Y : ℕ) : Prop :=
  ∀ D : ℕ, Squarefree D → D < H →
    2*((Nat.log 2 X : ℝ)+1) ≤ |(S D:ℝ)-x| * (Y:ℝ)

theorem threshold {Y H : ℕ} (hp0 : 0 < H) (hh : H^2 ≤ Y) (s : Finset ℕ)
    (hi : ∀ p ∈ s, p ≤ Y) (lo : H ≤ ∏ p ∈ s, p) :
    ∃ W, W ∣ ∏ p ∈ s, p ∧ H ≤ W ∧ W ≤ Y := by
  have hy : H ≤ Y := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hh
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at lo ⊢
    exact ⟨1,dvd_refl _,lo,le_trans hp0 hy⟩
  | @insert p s hps ih =>
    rw [prod_insert hps] at lo ⊢
    by_cases ht : H ≤ ∏ q ∈ s, q
    · obtain ⟨W,hw,hw',hw''⟩ := ih (fun q hq => hi q (mem_insert_of_mem hq)) ht
      exact ⟨W,dvd_mul_of_dvd_right hw _,hw',hw''⟩
    by_cases hp : H ≤ p
    · exact ⟨p,dvd_mul_right _ _,hp,hi p (mem_insert_self _ _)⟩
    refine ⟨_,dvd_refl _,lo,?_⟩
    exact (Nat.mul_le_mul (le_of_not_ge hp) (le_of_not_ge ht)).trans ((sq H).symm.trans_le hh)

def core (n Y : ℕ) := ∏ p ∈ n.primeFactors with p ≤ Y, p

theorem clean_core (n Y : ℕ) : Squarefree (core n Y) := by
  exact (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))

theorem core_close {n X Y : ℕ} {x : ℝ} (hn : 0 < n) (hx : n ≤ X) (c : Close x n Y) :
    |(S (core n Y):ℝ)-x| * Y ≤ (Nat.log 2 X:ℝ)+1 := by
  let s := n.primeFactors.filter (fun p => p ≤ Y)
  let t := n.primeFactors.filter (fun p => ¬p ≤ Y)
  let D := ∏ p ∈ s, p
  have df : D.primeFactors = s := Nat.primeFactors_prod
    (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  change |(S D:ℝ)-x| * Y ≤ (Nat.log 2 X:ℝ)+1
  have bound : t.card ≤ Nat.log 2 X := by
    apply (card_le_card (show t ⊆ n.primeFactors from filter_subset _ _)).trans
    refine Nat.le_log_of_pow_le (by decide) ?_
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ X := (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hx
  have eq : S n = S D + ∑ p ∈ t, (1:ℚ)/p := by
    unfold S
    rw [df]
    exact (sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ Y)
      (fun p => (1:ℚ) / p)).symm
  have upper : |S n-S D| * (Y:ℚ) ≤ Nat.log 2 X := by
    rw [eq,add_sub_cancel_left,abs_of_nonneg (sum_nonneg (fun _ _ => by positivity)),sum_mul]
    calc
      _ ≤ ∑ _p ∈ t, (1:ℚ) := by
        apply sum_le_sum
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast pp.pos : (0:ℚ)<p),mul_one]
        exact_mod_cast le_of_not_ge (mem_filter.mp hp).2
      _ = (t.card:ℚ) := by simp
      _ ≤ _ := by exact_mod_cast bound
  have up : |(S n:ℝ)-S D| * (Y:ℝ) ≤ Nat.log 2 X := by exact_mod_cast upper
  have yu : (Y:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) Y
  have nc := (mul_le_mul_of_nonneg_left yu (abs_nonneg ((S n:ℝ)-x))).trans c
  have gap' := mul_le_mul_of_nonneg_right (abs_sub ((S n:ℝ)-x) ((S n:ℝ)-S D))
    (Nat.cast_nonneg Y : 0 ≤ (Y:ℝ))
  rw [show (S n:ℝ) - x - ((S n:ℝ) - S D) = S D - x by ring] at gap'
  linarith [show (0:ℝ) ≤ Nat.log 2 X by positivity]

theorem window {n H Y : ℕ} (hh : 0 < H) (hb : H^2 ≤ Y) (low : H ≤ core n Y) :
    ∃ W, W ∣ ∏ p ∈ n.primeFactors, p ∧ H ≤ W ∧ W ≤ Y := by
  let s := n.primeFactors.filter (fun p => p ≤ Y)
  obtain ⟨W,hw,g,h⟩ := threshold hh hb s (fun p hp => (mem_filter.mp hp).2) low
  exact ⟨W,hw.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)),g,h⟩

theorem unique_factor {C Y u v : ℕ} {x : ℝ}
    (su : Squarefree (C*u)) (sv : Squarefree (C*v)) (au : u ≤ Y) (av : v ≤ Y)
    (hu : Close x (C*u) Y) (hv : Close x (C*v) Y) : u = v := by
  apply separation_mod (k:=0) (l:=0) (su.squarefree_of_dvd (dvd_mul_left _ _))
    (sv.squarefree_of_dvd (dvd_mul_left _ _))
  simp only [Nat.cast_zero,sub_zero]
  have hs : (u:ℝ)*v ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul au av
  have eq : (S u:ℝ) - S v = ((S (C*u):ℝ)-x) - ((S (C*v):ℝ)-x) := by
    rw [S_mul su,S_mul sv]
    push_cast
    ring
  have g : |(S u:ℝ) - S v| * ((u:ℝ)*v) < 1 := by
    rw [eq]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    have hx := mul_le_mul_of_nonneg_right (abs_sub ((S (C*u):ℝ)-x) ((S (C*v):ℝ)-x))
      (sq_nonneg (Y:ℝ))
    unfold Close at hu hv
    linarith
  exact_mod_cast g

structure Code (x : ℝ) (n X H Y d C w : ℕ) : Prop where
  pos : 0 < d
  other : 0 < C
  small : d*C ≤ X/H
  value : n = d*(C*w)
  range : w ≤ Y
  clean : Squarefree (C*w)
  near : Close x (C*w) Y

theorem encode {n X H Y : ℕ} {x : ℝ} (hn : 0 < n) (hx : n ≤ X)
    (hh : 0 < H) (hb : H^2 ≤ Y) (hs : H ≤ core n Y) (c : Close x n Y) :
    ∃ d C w, Code x n X H Y d C w := by
  let N := ∏ p ∈ n.primeFactors, p
  have sq : Squarefree N := Nat.squarefree_prod_primeFactors n
  obtain ⟨d,hd⟩ := (show N ∣ n from Nat.prod_primeFactors_dvd n)
  rw [mul_comm] at hd
  have dp : d ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ hn.ne' : d*N ≠ 0)).1
  have hf : N.primeFactors = n.primeFactors :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have he : S N = S n := by unfold S; rw [hf]
  have g : Close x N Y := by unfold Close; rw [he]; exact c
  obtain ⟨w,hw,hl,hu⟩ := window hh hb hs
  obtain ⟨C,hC⟩ := (show w ∣ N from hw)
  rw [mul_comm] at hC
  have n0 := sq.ne_zero
  have h₁ : C*w ≠ 0 := hC ▸ n0
  have cp := (mul_ne_zero_iff.mp h₁).1
  have hn' : n = d*(C*w) := hd.trans (by rw [hC])
  refine ⟨d,C,w, Nat.pos_of_ne_zero dp, Nat.pos_of_ne_zero cp,?_,hn',hu,hC ▸ sq,hC ▸ g⟩
  apply (Nat.le_div_iff_mul_le hh).mpr
  exact (Nat.mul_le_mul_left _ hl).trans (by rwa [mul_assoc,← hn'])

theorem concentration {X H Y : ℕ} {x : ℝ}
    (hh : 0 < H) (hb : H^2 ≤ Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close x n Y ∧ H ≤ core n Y) :
    s.card ≤ ∑ d ∈ Icc 1 (X/H), (X/H) / d := by
  classical
  have ex : ∀ n, ∃ d C w, n ∈ s → Code x n X H Y d C w := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨a,b,c,hs⟩ := h n hn
      obtain ⟨d,C,w,g⟩ := encode a b hh hb hs c
      exact ⟨d,C,w,fun _ => g⟩
    exact ⟨0,0,0,fun u => (hn u).elim⟩
  choose d C w G using ex
  let K := X/H
  let V : Finset (Σ _ : ℕ, ℕ) := (Icc 1 K).sigma (fun d => Icc 1 (K/d))
  have card : V.card = ∑ d ∈ Icc 1 K, K / d := by simp [V,card_sigma,Nat.card_Icc]
  rw [← card]
  refine card_le_card_of_injOn (fun n => (⟨d n,C n⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · intro n hn
    have t := G n hn
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨t.pos, (Nat.le_mul_of_pos_right _ t.other).trans t.small⟩,
      mem_Icc.mpr ⟨t.other,(Nat.le_div_iff_mul_le t.pos).mpr ((mul_comm _ _).trans_le t.small)⟩⟩
  · intro n hn m hm eq
    have hd : d n = d m := congrArg Sigma.fst eq
    have hc : C n = C m := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) eq
    have t := G n hn
    rw [hd,hc] at t
    have u := G m hm
    have hw := unique_factor t.clean u.clean t.range u.range t.near u.near
    exact t.value.trans ((congrArg (fun a => d m * (C m*a)) hw).trans u.value.symm)

/-- A real target separated from every small support has few approximants. -/
theorem real_count {X H Y : ℕ} {x : ℝ}
    (hh : 0 < H) (hb : H^2 ≤ Y) (hs : Separated x X H Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close x n Y) :
    s.card ≤ (X/H)*(Nat.log 2 (X/H)+1) := by
  have hg : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close x n Y ∧ H ≤ core n Y := by
    intro n hn
    obtain ⟨l,u,c⟩ := h n hn
    refine ⟨l,u,c,?_⟩
    by_contra! e
    have lo := hs _ (clean_core n Y) e
    linarith [core_close l u c, show (0:ℝ) ≤ Nat.log 2 X by positivity]
  apply (concentration hh hb s hg).trans
  apply le_trans _ (dyadic (X/H) (Nat.log 2 (X/H)+1))
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, lt_of_le_of_lt (mem_Icc.mp hi).2
    (Nat.lt_pow_succ_log_self (by decide) _)⟩


/-- All points without a middle divisor have one common small support. -/
theorem unique_core {n m X H Y : ℕ} {x : ℝ}
    (hx : 3*(Nat.log 2 X+1)*H^2 ≤ Y)
    (hn : 0 < n) (hn' : n ≤ X) (cn : Close x n Y) (ln : core n Y < H)
    (hm : 0 < m) (hm' : m ≤ X) (cm : Close x m Y) (lm : core m Y < H) :
    core n Y = core m Y := by
  have good : ∀ r, 0 < r → r ≤ X → Close x r Y → Close x (1*core r Y) H := by
    intro r l u c
    rw [one_mul]
    unfold Close
    have z := core_close l u c
    have sy : (3:ℝ)*((Nat.log 2 X:ℝ)+1)*(H:ℝ)^2 ≤ Y := by exact_mod_cast hx
    have f := (mul_le_mul_of_nonneg_left sy (abs_nonneg ((S (core r Y):ℝ)-x))).trans z
    apply le_of_mul_le_mul_left _ (show 0 < (Nat.log 2 X:ℝ)+1 by positivity)
    linarith
  apply unique_factor (C := 1) (by rw [one_mul]; exact clean_core n Y)
    (by rw [one_mul]; exact clean_core m Y) ln.le lm.le (good n hn hn' cn) (good m hm hm' cm)

/-- Finite exceptional set plus one support, without assuming separation. -/
theorem dichotomy {X H Y : ℕ} {x : ℝ} (hh : 0 < H)
    (hx : 3*(Nat.log 2 X+1)*H^2 ≤ Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close x n Y) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card ≤ (X/H)*(Nat.log 2 (X/H)+1) ∧
      (∀ n ∈ s \ t, core n Y < H) ∧
      (∀ n ∈ s \ t, ∀ m ∈ s \ t, core n Y = core m Y) := by
  let t := s.filter (fun n => H ≤ core n Y)
  have hb : H^2 ≤ Y := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hx
  have lo : ∀ n ∈ s \ t, core n Y < H := by
    intro n hn
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hn
    exact lt_of_not_ge (fun e => ht (mem_filter.mpr ⟨hs,e⟩))
  refine ⟨t, filter_subset _ _, ?_, lo, ?_⟩
  · have ht : ∀ n ∈ t, 0 < n ∧ n ≤ X ∧ Close x n Y ∧ H ≤ core n Y := by
      intro n hn
      obtain ⟨i,g⟩ := mem_filter.mp hn
      exact ⟨(h n i).1,(h n i).2.1,(h n i).2.2,g⟩
    apply (concentration hh hb t ht).trans
    apply le_trans _ (dyadic (X/H) (Nat.log 2 (X/H)+1))
    apply sum_le_sum_of_subset
    intro i hi
    exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, lt_of_le_of_lt (mem_Icc.mp hi).2
      (Nat.lt_pow_succ_log_self (by decide) _)⟩
  · intro n hn m hm
    obtain ⟨l,u,c⟩ := h n (mem_sdiff.mp hn).1
    obtain ⟨l',u',c'⟩ := h m (mem_sdiff.mp hm).1
    exact unique_core hx l u c (lo n hn) l' u' c' (lo m hm)

#print axioms dichotomy

#print axioms window
#print axioms unique_factor
#print axioms encode
#print axioms concentration
#print axioms real_count
end RealWindow
