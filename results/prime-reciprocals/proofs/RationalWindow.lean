import RationalTarget
/-! Counting integers near a rational value k/b. A squarefree divisor
at which the target is attained is excluded. The constants may depend on b.
This uses the cover and fraction separation proved for integer targets. -/
namespace RationalWindow
open Finset Giuga.Divisor SignedGiuga NearInteger

def Close (b k n Y : ℕ) : Prop :=
  (∀ D : ℕ, D ∣ n → Squarefree D → (b:ℚ) * S D ≠ k) ∧
  |(b:ℚ)*S n - k| * (Y:ℚ)^2 ≤ 1/3

theorem separated {D b k : ℕ} (hs : Squarefree D) (hk : (b:ℚ)*S D ≠ k) :
    1 ≤ |(b:ℚ)*S D - (k:ℚ)| * (D:ℚ) := by
  have hp : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
  let z : ℤ := (b:ℤ)*numerator D - (k:ℤ)*D
  have eq : ((b:ℚ)*S D - k) * D = (z:ℚ) := by
    unfold S z
    rw [← numerator_ratio hs.ne_zero]
    push_cast
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hp]
  have hn : z ≠ 0 := by
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr hk) hp
    rw [eq, h, Int.cast_zero]
  rw [← abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℚ)),← abs_mul,eq]
  exact_mod_cast Int.one_le_abs hn

theorem long_enough {b k n Y : ℕ} (hs : Squarefree n) (c : Close b k n Y) : Y < n := by
  obtain ⟨hk,h⟩ := c
  by_contra! ht
  have u : n ≤ Y^2 := ht.trans (Nat.le_self_pow (by decide) Y)
  have v : (n:ℚ) ≤ (Y:ℚ)^2 := by exact_mod_cast u
  have w := (separated hs (hk n (dvd_refl n) hs)).trans (mul_le_mul_of_nonneg_left v (abs_nonneg _))
  linarith

theorem next_bound {b k n Y m D p : ℕ}
    (sq : Squarefree n) (c : Close b k n Y) (hd : D ≤ Y) (he : m*D=n)
    (hp : p ∈ m.primeFactors) (lo : ∀ t ∈ m.primeFactors, p ≤ t) :
    p ≤ b*(2*m.primeFactors.card)*D := by
  obtain ⟨hk,h⟩ := c
  have sd := sq.squarefree_of_dvd (he ▸ dvd_mul_left D m)
  have u : D ≤ Y^2 := hd.trans (Nat.le_self_pow (by decide) Y)
  have v : (D:ℚ) ≤ (Y:ℚ)^2 := by exact_mod_cast u
  have small := (mul_le_mul_of_nonneg_left v (abs_nonneg ((b:ℚ)*S n-(k:ℚ)))).trans h
  have add : S n = S m + S D := by rw [←he, S_mul (he.symm ▸ sq)]
  have low : (2:ℚ)/3 ≤ (b:ℚ) * S m * D := by
    have hgap := separated sd (hk D (he ▸ dvd_mul_left D m) sd)
    have pos : 0 ≤ (b:ℚ)*S m := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => by positivity))
    have ht : |(b:ℚ)*S D - (k:ℚ)| ≤ |(b:ℚ)*S n - (k:ℚ)| + (b:ℚ)*S m := by
      rw [← abs_of_nonneg pos]
      convert abs_sub ((b:ℚ)*S n - (k:ℚ)) ((b:ℚ)*S m) using 2
      rw [add]
      ring
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg D : (0:ℚ) ≤ D)]
  have hpp : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have upper : S m * p ≤ (m.primeFactors.card:ℚ) := by
    unfold S
    rw [sum_mul]
    calc
      _ ≤ ∑ _t ∈ m.primeFactors, (1:ℚ) := by
        refine sum_le_sum fun t ht => ?_
        rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).pos :
          (0:ℚ) < t),mul_one]
        exact_mod_cast lo t ht
      _ = _ := by simp
  have hh : (p:ℚ) ≤ (b:ℚ)*(2*m.primeFactors.card)*(D:ℚ) := by
    linarith [mul_le_mul_of_nonneg_right low hpp.le,
      mul_le_mul_of_nonneg_right upper (show (0:ℚ) ≤ (b:ℚ)*D by positivity)]
  exact_mod_cast hh

/-- Adapted from the induction in Giuga.Divisor.prefix_interval. -/
theorem initial {b k n Y : ℕ} (hb : 0 < b) (sq : Squarefree n) (c : Close b k n Y)
    (s : Finset ℕ) (hsub : s ⊆ n.primeFactors)
    (hinit : ∀ p ∈ s, ∀ q ∈ n.primeFactors, q < p → q ∈ s) :
    Cover (b*(2*n.primeFactors.card+2)) Y (∏ p ∈ s, p) := by
  have hprod := Nat.prod_primeFactors_of_squarefree sq
  induction s using Finset.induction_on_max with
  | empty =>
    rw [prod_empty]
    intro y hy hy' _
    exact ⟨1, dvd_refl _, hy, by rw [mul_one]; exact lt_of_lt_of_le (by omega : y < 2*n.primeFactors.card+2) (Nat.le_mul_of_pos_left _ hb)⟩
  | insert p s hmax ih =>
    have hp := hsub (mem_insert_self p s)
    have hs : s ⊆ n.primeFactors := fun _ hq => hsub (mem_insert_of_mem hq)
    have hns : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have prev := ih hs (by
      intro a ha q hq hqa
      exact (mem_insert.mp (hinit a (mem_insert_of_mem ha) q hq hqa)).resolve_left
        (hqa.trans (hmax a ha)).ne)
    let t := n.primeFactors \ s
    have hpm : p ∈ t := mem_sdiff.mpr ⟨hp, hns⟩
    have hmin : ∀ q ∈ t, p ≤ q := by
      intro q hq
      obtain ⟨hq', hnq⟩ := mem_sdiff.mp hq
      by_contra! hlt
      exact hnq ((mem_insert.mp (hinit p (mem_insert_self p s) q hq' hlt)).resolve_left hlt.ne)
    have hfac : (∏ q ∈ t, q).primeFactors = t :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    have hmd : (∏ q ∈ t, q) * (∏ q ∈ s, q) = n := (prod_sdiff hs).trans hprod
    rw [prod_insert hns]
    refine extend_cover prev (Nat.prime_of_mem_primeFactors hp).pos ?_
    intro hD
    have hl := next_bound (p:=p) sq c hD hmd (by rwa [hfac]) (by rwa [hfac])
    rw [hfac] at hl
    have ht := card_le_card (show t ⊆ n.primeFactors from sdiff_subset)
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

theorem erase_factor {b k n Y : ℕ} (hb : 0 < b) (sq : Squarefree n) (c : Close b k n Y) (hy : 0 < Y) :
    ∃ w, w ∣ n ∧ w ≤ Y ∧ Y < (b*(2*n.primeFactors.card+2))*w := by
  have h := initial hb sq c n.primeFactors (Subset.refl _) (fun _ _ _ u _ => u)
  rw [Nat.prod_primeFactors_of_squarefree sq] at h
  exact h Y hy (long_enough sq c).le le_rfl


theorem unique_factor {C b k Y u v : ℕ} (hb : 0 < b)
    (su : Squarefree (C*u)) (sv : Squarefree (C*v)) (au : u ≤ Y) (av : v ≤ Y)
    (hu : Close b k (C*u) Y) (hv : Close b k (C*v) Y) : u = v := by
  apply separation_mod (k:=0) (l:=0) (su.squarefree_of_dvd (dvd_mul_left _ _))
    (sv.squarefree_of_dvd (dvd_mul_left _ _))
  simp only [Nat.cast_zero, sub_zero]
  have hs : (u:ℚ)*v ≤ (Y:ℚ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul au av
  have eq : (b:ℚ)*(S u-S v) = (b*S (C*u)-k) - (b*S (C*v)-k) := by
    rw [S_mul su,S_mul sv]
    ring
  have hx := mul_le_mul_of_nonneg_right (abs_sub ((b:ℚ)*S (C*u)-k) ((b:ℚ)*S (C*v)-k))
    (sq_nonneg (Y:ℚ))
  have h₁ : |S u-S v| ≤ |(b:ℚ)*(S u-S v)| := by
    rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ (b:ℚ) by positivity)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hb)
  rw [eq] at h₁
  apply lt_of_le_of_lt (mul_le_mul h₁ hs (by positivity) (abs_nonneg _))
  linarith [hu.2,hv.2]

def budget (b X Y : ℕ) := ((b*(2*Nat.log 2 X + 2))*X)/Y

structure Code (b k n X Y d C w : ℕ) : Prop where
  pos : 0 < d
  other : 0 < C
  small : d*C ≤ budget b X Y
  value : n = d*(C*w)
  range : w ≤ Y
  clean : Squarefree (C*w)
  near : Close b k (C*w) Y

theorem encode {b k n X Y : ℕ} (hb : 0 < b) (hn : 0 < n) (hx : n ≤ X) (hy : 0 < Y) (c : Close b k n Y) :
    ∃ d C w, Code b k n X Y d C w := by
  let N := ∏ p ∈ n.primeFactors, p
  have hs : Squarefree N := Nat.squarefree_prod_primeFactors n
  obtain ⟨d,hd⟩ := (show N ∣ n from Nat.prod_primeFactors_dvd n)
  rw [mul_comm] at hd
  have dp : d ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ hn.ne' : d*N ≠ 0)).1
  have hf : N.primeFactors = n.primeFactors :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have he : S N = S n := by unfold S; rw [hf]
  have g : Close b k N Y := by
    refine ⟨fun D hD hsq => c.1 D (hD.trans (Nat.prod_primeFactors_dvd n)) hsq, ?_⟩
    rw [he]
    exact c.2
  obtain ⟨w,hw,hu,hg⟩ := erase_factor hb hs g hy
  obtain ⟨C,hC⟩ := hw
  rw [mul_comm] at hC
  have n0 := hs.ne_zero
  have h₁ : C*w ≠ 0 := hC ▸ n0
  have cp := (mul_ne_zero_iff.mp h₁).1
  have hω : N.primeFactors.card ≤ Nat.log 2 X := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    calc
      _ = ∏ _p ∈ N.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = N := Nat.prod_primeFactors_of_squarefree hs
      _ ≤ X := (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hx
  have hn' : n = d*(C*w) := hd.trans (by rw [hC])
  refine ⟨d,C,w, Nat.pos_of_ne_zero dp, Nat.pos_of_ne_zero cp,?_,hn',hu,hC ▸ hs,hC ▸ g⟩
  apply (Nat.le_div_iff_mul_le hy).mpr
  calc
    d*C*Y ≤ d*C*((b*(2*Nat.log 2 X+2))*w) :=
      Nat.mul_le_mul_left _ (hg.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
    _ = (b*(2*Nat.log 2 X+2))*n := by rw [hn']; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hx

/-- Explicit finite bound for one rational target.
Neither a squarefreeness assumption nor an analytic input is needed. -/
theorem concentration {b k X Y : ℕ} (hb : 0 < b) (hy : 0 < Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close b k n Y) :
    s.card ≤ ∑ d ∈ Icc 1 (budget b X Y), budget b X Y / d := by
  classical
  have ex : ∀ n, ∃ d C w, n ∈ s → Code b k n X Y d C w := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨a,b,c⟩ := h n hn
      obtain ⟨d,C,w,g⟩ := encode hb a b hy c
      exact ⟨d,C,w,fun _ => g⟩
    exact ⟨0,0,0,fun u => (hn u).elim⟩
  choose d C w G using ex
  let K := budget b X Y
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
    have hw := unique_factor hb t.clean u.clean t.range u.range t.near u.near
    exact t.value.trans ((congrArg (fun a => d m * (C m*a)) hw).trans u.value.symm)

def errorBound (b X Y : ℕ) := budget b X Y * (Nat.log 2 (budget b X Y)+1)

theorem rational_count {b k X Y : ℕ} (hb : 0 < b) (hy : 0 < Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close b k n Y) : s.card ≤ errorBound b X Y := by
  apply (concentration hb hy s h).trans
  apply le_trans _ (dyadic (budget b X Y) (Nat.log 2 (budget b X Y)+1))
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, lt_of_le_of_lt (mem_Icc.mp hi).2
    (Nat.lt_pow_succ_log_self (by decide) _)⟩

/-- All points outside the main family, including all points if the
rational centre is not attained, satisfy the same finite bound. -/
theorem off_support {a b X Y : ℕ} (hb : 0 < b) (hc : a.Coprime b) (hy : 0 < Y)
    (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ ¬(Squarefree b ∧ a = numerator b ∧ b ∣ n) ∧
      |S n - (a:ℚ)/b| * b * (Y:ℚ)^2 ≤ 1/3) :
    s.card ≤ errorBound b X Y := by
  apply rational_count (k:=a) hb hy s
  intro n hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h n hn
  have hq : (0:ℚ) < b := by exact_mod_cast hb
  refine ⟨h₁,h₂,?_,?_⟩
  · intro D hd hs e
    exact h₃ ((RationalTarget.divisor_target_iff hb hc).mp
      ⟨D,hs,hd,(div_eq_iff hq.ne').mpr (e.symm.trans (mul_comm _ _))⟩)
  · have he : (b:ℚ)*S n-a = (S n-(a:ℚ)/b)*b := by
      rw [sub_mul,div_mul_cancel₀ _ hq.ne',mul_comm]
    rwa [he, abs_mul, abs_of_pos hq]

#print axioms rational_count
#print axioms off_support
end RationalWindow
