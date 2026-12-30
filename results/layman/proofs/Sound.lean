import Sieve
namespace Layman
open ConjectureLab
set_option maxHeartbeats 1500000

def read (s : List ℕ) (i : ℕ) := s.getD i 0

lemma read_eq {s : List ℕ} {i : ℕ} (h : i < s.length) : read s i = s[i] := by
  rw [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

theorem sorted (m : ℕ) : (primes m).Pairwise (· < ·) := by
  rw [primes,List.pairwise_cons,List.pairwise_cons]
  refine ⟨?_,?_,(List.pairwise_lt_range' 6).filter _⟩
  · intro x hx
    simp only [List.mem_cons,List.mem_filter,List.mem_range'] at hx
    rcases hx with rfl|⟨⟨i,_,rfl⟩,_⟩ <;> omega
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hx).1
  omega

lemma shape {m n : ℕ} (l : (primes m).length = n+3) :
    Prefix (read (primes m)) n := by
  have first : read (primes m) 0 = 2 := by rfl
  have second : read (primes m) 1 = 3 := by rfl
  have step : ∀ i ≤ n, 5 ≤ read (primes m) (i+2) ∧ Sophie (read (primes m) (i+2)) := by
    intro i hi
    have ok : i+2 < (primes m).length := by omega
    have ord := List.pairwise_iff_getElem.mp (sorted m)
    have lt := ord 1 (i+2) (by omega) ok (by omega)
    rw [← read_eq (by omega : 1 < (primes m).length),second] at lt
    rw [read_eq ok]
    have q := ((members m _).mp (List.getElem_mem ok)).2
    have := q.1.eq_two_or_odd
    exact ⟨by omega,q⟩
  refine ⟨first,second,?_,step⟩
  have pos : 1 ≤ m := by
    by_contra! z
    have d := (members m _).mp (List.getElem_mem (show 2 < (primes m).length by omega))
    have := (step 0 (by omega)).1
    change 5 ≤ read (primes m) 2 at this
    rw [read_eq (by omega : 2 < (primes m).length)] at this
    omega
  have good5 : Sophie 5 := by unfold Sophie;decide
  have mem := (members m 5).mpr ⟨by omega,good5⟩
  obtain ⟨i,v,u⟩ := List.mem_iff_getElem.mp mem
  have b : 2 ≤ i := by
    by_contra! low
    rcases (show i = 0 ∨ i=1 by omega) with rfl|rfl
    · change 2 = 5 at u; omega
    · change 3 = 5 at u; omega
  have d := (step 0 (by omega)).1
  have q : 2 < (primes m).length := by omega
  rw [read_eq q]
  rw [read_eq q] at d
  by_cases e : i = 2
  · subst i; exact u
  have := List.pairwise_iff_getElem.mp (sorted m) 2 i q v (by omega)
  omega

lemma small {a : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → a i ≤ 1)
    (j i : ℕ) (hi : i+j < n) : row a j i ≤ 1 := by
  induction j generalizing i with
  | zero => exact h i hi
  | succ j ih =>
    have u := ih i (by omega)
    have v := ih (i+1) (by omega)
    change Nat.dist (row a j (i+1)) (row a j i) ≤ 1
    rw [Nat.dist]
    omega

lemma translate (a : ℕ → ℕ) (j i : ℕ) : row (row a 1) j i = row a (j+1) i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    change Nat.dist (row (row a 1) j (i+1)) (row (row a 1) j i) = _
    rw [ih,ih]
    rfl

lemma sound (d : ℕ) (s : List ℕ) (e : verify d s = true)
    (a : ℕ → ℕ) (matchesList : ∀ i h, a i = s[i]'h) (j : ℕ) (l : j<s.length) :
    row a j 0 ≤ 1 := by
  induction d generalizing s a j with
  | zero =>
    rw [verify,List.all_eq_true] at e
    apply small (n:=s.length) _ j 0 (by omega)
    intro i hi
    rw [matchesList i hi]
    exact of_decide_eq_true (e _ (List.getElem_mem hi))
  | succ d ih =>
    rw [verify,Bool.and_eq_true] at e
    cases j with
    | zero =>
      have q : read s 0 ≤ 1 := of_decide_eq_true e.1
      rw [row,matchesList 0 l,← read_eq l]
      exact q
    | succ j =>
      rw [← translate a j 0]
      refine ih (delta s) e.2 (row a 1) ?_ j ?_
      · intro i hi
        have u : i < s.length-1 := by simp [delta] at hi; omega
        simp only [delta,List.getElem_zipWith,List.getElem_tail]
        change Nat.dist (a (i+1)) (a i) = _
        rw [matchesList (i+1) (by omega),matchesList i (by omega)]
      simp [delta]; omega

theorem conclude {m n d : ℕ} (l : (primes m).length = n+3) (e : verify d (digits m)) :
    good (read (primes m)) (n+2) := by
  apply (prefix_iff_binary (shape l)).mpr
  intro i _ b
  apply sound d (digits m) e _ _ i
  · simp [digits,l];omega
  intro j hj
  simp only [digits,List.getElem_map,List.getElem_drop]
  have c : j < n+1 := by simpa [digits,l] using hj
  rw [norm,Nat.add_comm j 2,read_eq (by omega : 2+j < (primes m).length)]
end Layman
