import APBounds
open Nat Finset Filter
open scoped Topology
noncomputable section
namespace Mandal
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
variable {N X r m : ℕ}

def w (r : ℕ) : ℝ := 1/((r:ℝ)*(r-1))

lemma weight_pos (hr : 2 ≤ r) : 0 < w r := by
  have u : (2:ℝ) ≤ r := by exact_mod_cast hr
  unfold w
  exact one_div_pos.mpr (mul_pos (by linarith) (by linarith))

lemma tailSum (S : Finset ℕ) (hm : 1 ≤ m) (h : ∀ r ∈ S, m < r) :
    ∑ r ∈ S, w r ≤ 1/(m:ℝ) := by
  have aux (T : Finset ℕ) (ht : ∀ r ∈ T, m < r) (u : ℕ) (hu : m ≤ u)
      (t : ∀ r ∈ T, r ≤ u) : ∑ r ∈ T, w r ≤ 1/(m:ℝ)-1/(u:ℝ) := by
    induction T using Finset.induction_on_max generalizing u with
    | empty =>
      rw [sum_empty,sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
    | insert p T top ih =>
      have np : p ∉ T := fun j => (top p j).false
      have mp := ht p (mem_insert_self p T)
      have pu := t p (mem_insert_self p T)
      have pt := ih (fun r j => ht r (mem_insert_of_mem j)) (p-1) (by omega)
        (fun r j => Nat.le_sub_one_of_lt (top r j))
      have pp : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have ep : w p = 1/((p:ℝ)-1) - 1/(p:ℝ) := by
        unfold w
        have z : (0:ℝ) < p-1 := by linarith
        field_simp
        ring
      rw [sum_insert np,ep]
      rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at pt
      linarith [one_div_le_one_div_of_le (by linarith : (0:ℝ)<p) (by exact_mod_cast pu : (p:ℝ) ≤ u)]
  apply (aux S h (m+S.sup id) (by omega) (fun r j => by
    have u : r ≤ S.sup id := le_sup (f := id) j
    omega)).trans
  exact sub_le_self _ (by positivity)

def price (N r : ℕ) : ℝ :=
  (51/100)*w r + (if 1024 < r then 2*w r else 0) +
    (if N^2 < r then 48*N*w r else 0)

lemma sumPrices (hN : 20000 ≤ N) (S : Finset ℕ) (hp : ∀ r ∈ S, r.Prime ∧ 2 < r) :
    ∑ r ∈ S, price N r ≤ 22/100 := by
  have head : ∑ r ∈ S, w r ≤ 5/12 := by
    have n : 4 ∉ S := fun j => (by decide : ¬Nat.Prime 4) (hp _ j).1
    have t := tailSum (insert 4 S) (m := 2) (by decide) (by
      intro r j
      rcases mem_insert.mp j with rfl|i
      · decide
      exact (hp _ i).2)
    rw [sum_insert n,show w 4 = 1/12 by norm_num [w]] at t
    norm_num at t
    linarith
  have a := tailSum (S.filter fun r => 1024 < r) (m := 1024) (by decide)
    (fun _ j => (mem_filter.mp j).2)
  have b := tailSum (S.filter fun r => N^2 < r) (m := N^2) (by nlinarith)
    (fun _ j => (mem_filter.mp j).2)
  have g : (20000:ℝ) ≤ N := by exact_mod_cast hN
  have c : 48*(N:ℝ)*(1/↑(N^2)) ≤ 3/1000 := by
    rw [Nat.cast_pow,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith
  simp only [price,sum_add_distrib,←sum_filter,←mul_sum]
  norm_num at a
  linarith only [a,head,c,mul_le_mul_of_nonneg_left b (show 0 ≤ 48*(N:ℝ) by positivity)]

structure Window (X N : ℕ) : Prop where
  large : 20000 ≤ N
  lo : N^12 ≤ X
  hi : X ≤ (N+1)^12
  small : SmallAP X

theorem windows : ∀ᶠ X : ℕ in atTop, ∃ N, Window X N := by
  filter_upwards [smallAP_eventually,eventually_ge_atTop (20000^12)] with X h hx
  have e : ∃ n : ℕ, X < (n+1)^12 := ⟨X,(Nat.lt_succ_self X).trans_le
    (Nat.le_self_pow (by decide : 12 ≠ 0) _)⟩
  let n := Nat.find e
  have hi : X < (n+1)^12 := Nat.find_spec e
  have lo : n^12 ≤ X := by
    by_cases u : n = 0
    · simp [u]
    have j := Nat.find_min e (show n-1 < n by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),not_lt] at j
  have g : 20000 ≤ n := by
    by_contra! j
    have := Nat.pow_le_pow_left (show n+1 ≤ 20000 by omega) 12
    omega
  exact ⟨n,g,lo,hi.le,h⟩

lemma Window.huge (h : Window X N) : 4000^2 ≤ X :=
  le_trans (by decide : 4000^2 ≤ 20000^12) ((Nat.pow_le_pow_left h.large 12).trans h.lo)

lemma Window.pos (h : Window X N) : 1 < X := lt_of_lt_of_le (by decide) h.huge

lemma Window.log (h : Window X N) : Real.log X ≤ 24*(N:ℝ) := by
  have u := Real.log_le_log (by have := h.pos; positivity)
    (show (X:ℝ) ≤ ((N:ℝ)+1)^12 by exact_mod_cast h.hi)
  rw [Real.log_pow] at u
  push_cast at u
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < N+1 by positivity),Nat.cast_nonneg (α:=ℝ) N]
end Mandal
