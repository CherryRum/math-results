import Recover
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SignedGiuga
open Giuga.Divisor Finset

theorem spaced {D n m : ℕ} {e : ℤ} (hs : e = 1 ∨ e = -1)
    (h : Test n e) (g : Test m e) (hn : D ∣ n) (hm : D ∣ m)
    (hlt : m < n) : D^2 ≤ n-m := by
  have hx := common_square hs h g hn hm
  have hn' : (↑(D^2):ℤ) ∣ (↑(n-m):ℤ) := by
    rw [Nat.cast_pow, Nat.cast_sub hlt.le]
    exact hx
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Int.natCast_dvd_natCast.mp hn')

/-- Count within a prescribed interval. It is open at X. -/
theorem progression_count {D X Y : ℕ} {e : ℤ} {s : Finset ℕ}
    (hs : e = 1 ∨ e = -1) (hd : 0 < D)
    (h : ∀ n ∈ s, Test n e ∧ D ∣ n ∧ X < n ∧ n ≤ X+Y) :
    s.card ≤ Y / D^2 + 1 := by
  let code (n : ℕ) := (n-X)/D^2
  refine card_le_card_of_injOn code (s := s) (t := range (Y/D^2+1)) ?_ ?_ |>.trans ?_
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (by have := (h n hn).2.2.2; omega : n-X ≤ Y)))
  · have inc : ∀ {n m}, n ∈ s → m ∈ s → m < n → code m < code n := by
      intro n m hn hm hlt
      obtain ⟨g,d,_,_⟩ := h n hn
      obtain ⟨g',d',a,_⟩ := h m hm
      have ht := spaced hs g g' d d' hlt
      have hb : (m-X) + D^2 ≤ n-X := by omega
      have hh : (m-X + D^2) / D^2 ≤ (n-X) / D^2 := Nat.div_le_div_right hb
      rw [Nat.add_div_right _ (by positivity : 0 < D^2)] at hh
      exact hh
    intro n hn m hm he
    rcases lt_trichotomy n m with hlt|heq|hgt
    · exact ((inc hm hn hlt).ne he).elim
    · exact heq
    · exact ((inc hn hm hgt).ne he.symm).elim
  · rw [card_range]

theorem same_completion {D X Y n m : ℕ} {e : ℤ} (hs : e = 1 ∨ e = -1)
    (hn : Test n e) (hm : Test m e) (dn : D ∣ n) (dm : D ∣ m)
    (in_n : X < n ∧ n ≤ X+Y) (in_m : X < m ∧ m ≤ X+Y)
    (hy : Y ≤ D^2) : n = m := by
  rcases lt_trichotomy n m with hlt|heq|hgt
  · have := spaced hs hm hn dm dn hlt; omega
  · exact heq
  · have := spaced hs hn hm dn dm hgt; omega

/-- On the balanced branch, the small erased factor and the completion
are both determined. The surviving primes belong to a single graph. -/
theorem one_graph {ι : Type} [Nonempty ι] {X Y C V Q K : ℕ} {e k : ℤ}
    {w q m : ι → ℕ} (hs : e = 1 ∨ e = -1)
    (hc : ∀ i, Candidate e k C Q K (w i) (q i*m i))
    (hu : ∀ i, w i ≤ V) (hsize : 2*(K+1)*V*V < Q)
    (hp : ∀ i, (q i).Prime) (hd : ∀ i, 1 < C*w i*m i)
    (hcross : ∀ i, Y ≤ (C*w i*q i)^2)
    (hint : ∀ i, X < C*w i*q i*m i ∧ C*w i*q i*m i ≤ X+Y)
    (hinj : Function.Injective (fun i => C*w i*q i*m i)) :
    Function.Injective q ∧ ∃ (D : ℕ) (a : ℤ), ∀ i,
      C*w i = D ∧ 0 < zCoord e D (q i) (m i) ∧
      (D:ℤ)^2 ∣ (a+q i)*zCoord e D (q i) (m i)+e ∧
      (zCoord e D (q i) (m i)).natAbs * q i^2 < 2*(D*q i*m i) := by
  have heq (i j : ι) : w i = w j :=
    recover hs (hc i) (hc j) ((Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hu i)) (hu j)).trans_lt hsize)
  have valid (i : ι) : Test (C*w i*q i*m i) e := by
    rw [mul_assoc (C*w i)]; exact (hc i).valid
  constructor
  · intro i j hij
    apply hinj
    apply same_completion hs (valid i) (valid j)
      (dvd_mul_right _ _) _ (hint i) (hint j) (hcross i)
    rw [heq i j, hij]
    exact dvd_mul_right _ _
  · obtain ⟨j⟩ := ‹Nonempty ι›
    refine ⟨C*w j, e*(C*w j:ℕ)*(q j*m j:ℕ), ?_⟩
    intro i
    have hh := heq i j
    refine ⟨by rw [hh], ?_⟩
    have ht := valid i
    have hg := hd i
    rw [hh] at ht hg
    exact signed_window hs (hc j).valid _ _ (hp i) ht hg

#print axioms progression_count
#print axioms one_graph
end SignedGiuga

namespace SignedGiuga
open Erdos313 Giuga.Divisor Finset

/-- For an arbitrary finite collection of distinct solutions of problem 313,
the number lying in a prescribed residue family is bounded by the length
divided by the square of the common divisor, rounded down, plus one. -/
theorem erdos_interval {D X Y : ℕ} {s : Finset (ℕ × Finset ℕ)} (hd : 0 < D)
    (h : ∀ v ∈ s, v ∈ erdos313Solutions ∧ D ∣ v.1 ∧ X < v.1 ∧ v.1 ≤ X+Y) :
    s.card ≤ Y / D^2 + 1 := by
  have hi : Set.InjOn Prod.fst (s : Set (ℕ × Finset ℕ)) :=
    fun v hv w hw he => erdos_injective (h v hv).1 (h w hw).1 he
  rw [← card_image_of_injOn hi]
  apply progression_count (e := -1) (Or.inr rfl) hd
  intro n hn
  obtain ⟨⟨m,P⟩,h₁,rfl⟩ := mem_image.mp hn
  exact ⟨(erdos_test (h _ h₁).1).1,(h _ h₁).2⟩

#print axioms erdos_interval
end SignedGiuga
