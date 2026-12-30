import Isolated
import AbsoluteDifferences
import Mathlib.NumberTheory.PrimeCounting

/-!
OEIS A358691, conjectured example (1), in the comments.
The sequence S starts at 2. The Gilbreath transform starts at row 1.
-/
noncomputable section
namespace PrimeRows
open ConjectureLab
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def InClass (k p : ℕ) : Prop := p.Prime ∧ p ≡ 2 [MOD k]

/-- Enumerate the specified primes in increasing order, starting with index 0. -/
def S (k : ℕ) := Nat.nth (InClass k)

lemma term_iff (k p : ℕ) : InClass k p ↔ p.Prime ∧ ∃ j : ℕ, p = k*j+2 := by
  constructor
  · rintro ⟨hp,con⟩
    obtain ⟨j,h⟩ := (Nat.modEq_iff_dvd' hp.two_le).mp con.symm
    exact ⟨hp,j,by have := hp.two_le;omega⟩
  rintro ⟨hp,j,rfl⟩
  refine ⟨hp, Nat.ModEq.symm ((Nat.modEq_iff_dvd' hp.two_le).mpr ?_)⟩
  rw [Nat.add_sub_cancel]
  exact dvd_mul_right _ _

variable {k r M : ℕ}

lemma unbounded (h : Odd k) : (Set.ofPred (InClass k)).Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq h.pos.ne' (Nat.coprime_two_left.mpr h)

lemma increasing (h : Odd k) : StrictMono (S k) :=
  Nat.nth_strictMono (unbounded h)

lemma term (h : Odd k) (i : ℕ) : (S k i).Prime ∧ ∃ j : ℕ, S k i=k*j+2 :=
  (term_iff _ _).mp (Nat.nth_mem_of_infinite (unbounded h) i)

theorem start (h : Odd k) : S k 0 = 2 := by
  apply le_antisymm _ (term h 0).1.two_le
  rw [S,Nat.nth_zero]
  exact Nat.sInf_le (show InClass k 2 from ⟨Nat.prime_two,Nat.ModEq.refl 2⟩)

lemma next_le (h : Odd k) (i p : ℕ) (a : S k i < p) (e : InClass k p) :
    S k (i+1) ≤ p := by
  rw [S,Nat.nth_eq_sInf]
  apply Nat.sInf_le
  exact ⟨e,fun j hj => lt_of_le_of_lt ((increasing h).monotone (by omega : j≤ i)) a⟩

lemma first (h : Odd k) (rp : 0<r) (rM : r≤M)
    (spec : ∀ j : ℕ, 0<j → j≤M → ((k*j+2).Prime ↔ j=r)) :
    S k 1=k*r+2 := by
  have kp := h.pos
  have a := increasing h (by decide : 0<1)
  rw [start h] at a
  have b : S k 1 ≤ k*r+2 := by
    apply next_le h 0
    · rw [start h]; exact Nat.add_lt_add_right (mul_pos kp rp) 2
    exact (term_iff _ _).mpr ⟨(spec _ rp rM).mpr rfl,r,rfl⟩
  obtain ⟨pr,j,e⟩ := term h 1
  have le : j≤r := by
    by_contra! q
    have := Nat.mul_lt_mul_of_pos_left q kp
    omega
  have jp : 0<j := by
    by_contra! q
    rw [show j=0 by omega,mul_zero] at e
    omega
  rw [(spec _ jp (le.trans rM)).mp (e ▸ pr)] at e
  exact e

theorem prefix_isolated (r M B : ℕ) (odd : Odd r) (rM : r≤M) :
    ∃ k : ℕ, B < k ∧ Odd k ∧ S k 0=2 ∧ S k 1=k*r+2 ∧ k*M+2 < S k 2 := by
  obtain ⟨k,b,h,spec⟩ := isolated r M B odd rM
  have kp := h.pos
  have eq := first h odd.pos rM spec
  refine ⟨k,b,h,start h,eq,?_⟩
  obtain ⟨pr,j,e⟩ := term h 2
  have gt := increasing h (by decide : 1<2)
  have jr : r<j := by
    by_contra! q
    have := Nat.mul_le_mul_left k q
    omega
  have jm : M<j := by
    by_contra! q
    exact jr.ne' ((spec _ (by omega) q).mp (e ▸ pr))
  rw [e]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left jm kp) 2

/-- Prescribe the first normalized absolute difference while forcing an
arbitrarily large second normalized absolute difference. -/
theorem prescribe (r D B : ℕ) (odd : Odd r) :
    ∃ k : ℕ, B < k ∧ Odd k ∧ row (S k) 1 0=k*r ∧ k*D < row (S k) 2 0 := by
  obtain ⟨k,b,h,a,e,v⟩ := prefix_isolated r (D+r+r) B odd (by omega)
  rw [mul_add,mul_add] at v
  refine ⟨k,b,h,?_,?_⟩
  · change Nat.dist (S k 1) (S k 0) = k*r
    unfold Nat.dist
    omega
  change k*D < Nat.dist (Nat.dist (S k 2) (S k 1)) (Nat.dist (S k 1) (S k 0))
  unfold Nat.dist
  omega

theorem classify (r : ℕ) :
    Odd r ↔ ∀ D B : ℕ, ∃ k : ℕ, B<k ∧ Odd k ∧
      row (S k) 1 0=k*r ∧ k*D < row (S k) 2 0 := by
  refine ⟨fun i D B => prescribe r D B i,?_⟩
  intro u
  obtain ⟨k,_,h,e,_⟩ := u 0 0
  have a := start h
  have b := increasing h (by decide : 0<1)
  have r1 : S k 1=k*r+2 := by
    simp only [row,Nat.zero_add,Nat.dist,a] at e
    omega
  have t := Nat.odd_iff.mp ((term h 1).1.odd_of_ne_two (by omega))
  exact (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega) : Odd (k*r))).2

theorem first_correct (D B : ℕ) :
    ∃ k : ℕ, B < k ∧ Odd k ∧ row (S k) 1 0=k ∧ k*D < row (S k) 2 0 := by
  simpa using prescribe 1 D B (by decide)

def Claim : Prop :=
  ∀ k : ℕ, 0<k → Odd k → ∀ i : ℕ, 1≤ i → row (S k) i 0=k

theorem seven : S 7 0=2 ∧ S 7 1=23 ∧ row (S 7) 1 0=21 := by
  have h : Odd 7 := by decide
  have a := start h
  have u : ∀ j : Fin 4, 0<j.val → ((7*j.val+2).Prime ↔ j.val=3) := by decide +kernel
  have b : S 7 1=23 := first (r:=3) (M:=3) h (by decide) le_rfl
    (fun j l w => u ⟨j,by omega⟩ l)
  exact ⟨a,b,by simp [row,Nat.dist,a,b]⟩

theorem eleven : S 11 0=2 ∧ S 11 1=13 ∧ S 11 2=79 ∧
    row (S 11) 1 0=11 ∧ row (S 11) 2 0=55 := by
  have h : Odd 11 := by decide
  have a := start h
  have u : ∀ j : Fin 7, 0<j.val → ((11*j.val+2).Prime ↔ j.val=1) := by decide +kernel
  have b : S 11 1=13 := first (r:=1) (M:=6) h (by decide) (by decide)
    (fun j l w => u ⟨j,by omega⟩ l)
  have c : S 11 2=79 := by
    have lo := increasing h (by decide : 1<2)
    have hi : S 11 2 ≤ 79 :=
      next_le h 1 79 (by omega) ((term_iff _ _).mpr ⟨by decide,7,rfl⟩)
    obtain ⟨pr,j,e⟩ := term h 2
    by_contra! ne
    have eq := (u ⟨j,by omega⟩ (by simp;omega)).mp (e ▸ pr)
    change j=1 at eq
    omega
  exact ⟨a,b,c,by simp [row,Nat.dist,a,b],by simp [row,Nat.dist,a,b,c]⟩

theorem refute : ¬Claim := by
  intro f
  have a := f 7 (by decide) (by decide) 1 le_rfl
  have b := seven.2.2
  omega

#print axioms term_iff
#print axioms increasing
#print axioms start
#print axioms prefix_isolated
#print axioms prescribe
#print axioms classify
#print axioms first_correct
#print axioms seven
#print axioms eleven
#print axioms refute
end PrimeRows
