import Prefix
namespace NearInteger
open SignedGiuga Giuga.Divisor Finset

/-- Farey separation modulo 1. No need to encode the nearest integer. -/
theorem separation_mod {u v k l : ℕ} (su : Squarefree u) (sv : Squarefree v)
    (h : |(S u-k) - (S v-l)| * ((u:ℚ)*v) < 1) : u = v := by
  let a := numerator u*v+l*(u*v)
  let b := numerator v*u+k*(u*v)
  have he : ((S u-k) - (S v-l)) * ((u:ℚ)*v) = (a:ℚ)-b := by
    unfold a b S
    rw [← numerator_ratio su.ne_zero,← numerator_ratio sv.ne_zero]
    have hu := Nat.cast_ne_zero (R:=ℚ) |>.mpr su.ne_zero
    have hv := Nat.cast_ne_zero (R:=ℚ) |>.mpr sv.ne_zero
    push_cast
    field_simp
    ring
  have hpos : (0:ℚ) ≤ u*v := by positivity
  rw [←abs_of_nonneg hpos,←abs_mul,he,abs_lt] at h
  have h1 : a < b+1 := by exact_mod_cast (by linarith : (a:ℚ) < b+1)
  have h2 : b < a+1 := by exact_mod_cast (by linarith : (b:ℚ) < a+1)
  have eq : numerator u*v+l*(u*v) = numerator v*u+k*(u*v) := (show a=b by omega)
  have dv : v ∣ u*v := dvd_mul_left _ _
  have du : u ∣ u*v := dvd_mul_right _ _
  apply Nat.dvd_antisymm
  · apply (numerator_coprime su).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right du l)).mp
    rw [eq]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right du k)
  · apply (numerator_coprime sv).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right dv k)).mp
    rw [←eq]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right dv l)

theorem unique_factor {C Y u v : ℕ}
    (su : Squarefree (C*u)) (sv : Squarefree (C*v)) (au : u ≤ Y) (av : v ≤ Y)
    (hu : Close (C*u) Y) (hv : Close (C*v) Y) : u = v := by
  obtain ⟨k,_,g⟩ := hu
  obtain ⟨l,_,f⟩ := hv
  apply separation_mod (k:=k) (l:=l) (su.squarefree_of_dvd (dvd_mul_left _ _))
    (sv.squarefree_of_dvd (dvd_mul_left _ _))
  have hs : (u:ℚ)*v ≤ (Y:ℚ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul au av
  have eq : S u-k-(S v-l) = (S (C*u)-k) - (S (C*v)-l) := by
    rw [S_mul su,S_mul sv]
    ring
  rw [eq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hx := mul_le_mul_of_nonneg_right (abs_sub (S (C*u)-(k:ℚ)) (S (C*v)-(l:ℚ)))
    (sq_nonneg (Y:ℚ))
  linarith

def budget (X Y : ℕ) := ((2*Nat.log 2 X + 2)*X)/Y

structure Code (n X Y d C w : ℕ) : Prop where
  pos : 0 < d
  other : 0 < C
  small : d*C ≤ budget X Y
  value : n = d*(C*w)
  range : w ≤ Y
  clean : Squarefree (C*w)
  near : Close (C*w) Y

theorem encode {n X Y : ℕ} (hn : 0 < n) (hx : n ≤ X) (hy : 0 < Y) (c : Close n Y) :
    ∃ d C w, Code n X Y d C w := by
  let N := ∏ p ∈ n.primeFactors, p
  have hs : Squarefree N := Nat.squarefree_prod_primeFactors n
  obtain ⟨d,hd⟩ := (show N ∣ n from Nat.prod_primeFactors_dvd n)
  rw [mul_comm] at hd
  have dp : d ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ hn.ne' : d*N ≠ 0)).1
  have hf : N.primeFactors = n.primeFactors :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have he : S N = S n := by unfold S; rw [hf]
  have g : Close N Y := by unfold Close; rw [he]; exact c
  obtain ⟨w,hw,hu,hg⟩ := erase_factor hs g hy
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
    d*C*Y ≤ d*C*((2*Nat.log 2 X+2)*w) :=
      Nat.mul_le_mul_left _ (hg.le.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = (2*Nat.log 2 X+2)*n := by rw [hn']; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hx

/-- Explicit finite bound for all positive levels together.
Neither a squarefreeness assumption nor an analytic input is needed. -/
theorem concentration {X Y : ℕ} (hy : 0 < Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close n Y) :
    s.card ≤ ∑ d ∈ Icc 1 (budget X Y), budget X Y / d := by
  classical
  have ex : ∀ n, ∃ d C w, n ∈ s → Code n X Y d C w := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨a,b,c⟩ := h n hn
      obtain ⟨d,C,w,g⟩ := encode a b hy c
      exact ⟨d,C,w,fun _ => g⟩
    exact ⟨0,0,0,fun u => (hn u).elim⟩
  choose d C w G using ex
  let K := budget X Y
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

#print axioms separation_mod
#print axioms unique_factor
#print axioms encode
#print axioms concentration
end NearInteger
