import Layman

namespace Layman
open ConjectureLab
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def trial (x : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,k => if x < k*k then true else if x%k = 0 then false else trial x n (k+1)

lemma trial_iff (x n k : ℕ) :
    trial x n k = true ↔ ∀ i, k ≤ i → i < k+n → i*i ≤ x → ¬i ∣ x := by
  induction n generalizing k with
  | zero => simp [trial]; omega
  | succ n ih =>
    rw [trial]
    by_cases h : x < k*k
    · simp only [h,ite_true,true_iff]
      intro i hi _ e
      exact (h.not_ge ((Nat.mul_le_mul hi hi).trans e)).elim
    simp only [h,ite_false]
    by_cases d : x%k=0
    · simp only [d,ite_true,Bool.false_eq_true,false_iff]
      intro f
      exact f k le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero d)
    simp only [d,ite_false,ih]
    constructor
    · intro f i a b e
      by_cases q : k = i
      · subst i; exact fun g => d (Nat.mod_eq_zero_of_dvd g)
      exact f i (by omega) (by omega) e
    intro f i a b e
    exact f i (by omega) (by omega) e

def test (x : ℕ) : Bool := decide (2 ≤ x) && trial x x 2

lemma test_iff (x : ℕ) : test x ↔ x.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,trial_iff,Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun i h l => b i h ?_ (Nat.le_sqrt.mp l)⟩
    have := l.trans (Nat.sqrt_le_self x)
    omega
  rintro ⟨a,b⟩
  exact ⟨a,fun i h _ l => b i h (Nat.le_sqrt.mpr l)⟩

def primes (m : ℕ) := 2 :: 3 :: ((List.range' 5 m 6).filter fun x => test x && test (2*x+1))

theorem members (m x : ℕ) : x ∈ primes m ↔ x < 5+6*m ∧ Sophie x := by
  simp only [primes,List.mem_cons,List.mem_filter,List.mem_range',Bool.and_eq_true,test_iff]
  constructor
  · rintro (rfl|rfl|⟨⟨i,b,rfl⟩,u,v⟩)
    · exact ⟨by omega,by unfold Sophie;decide⟩
    · exact ⟨by omega,by unfold Sophie;decide⟩
    · exact ⟨by omega,u,v⟩
  rintro ⟨h,s⟩
  by_cases a : x<5
  · have b := s.1.two_le
    have c := s.1.eq_two_or_odd
    omega
  have u := residue (by omega) s
  exact Or.inr <| Or.inr ⟨⟨x/6,by omega,by omega⟩,s⟩

def delta (s : List ℕ) := List.zipWith Nat.dist s.tail s
def verify : ℕ → List ℕ → Bool
  | 0,s => s.all fun x => x ≤ 1
  | n+1,s => decide (s.getD 0 0 ≤ 1) && verify n (delta s)

def digits (m : ℕ) := ((primes m).drop 2).map (fun x => (x-5)/6)
end Layman
