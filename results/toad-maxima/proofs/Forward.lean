import Obstruction

/-! Exact finite transfer. The cap concerns prime counts on a family of
disjoint closed intervals. The desired conclusion counts all possible
maxima and the prime maxima separately. -/
namespace Toad
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {X t B : ℕ}

def maxima (X t : ℕ) := (Icc X (2*X)).filter (fun M => admits M t)
def primeMaxima (X t : ℕ) := (maxima X t).filter Nat.Prime

/-- When a and b are integers, `a + a.sqrt < b` is equivalent to the
disjointness of the two closed real windows, assuming a < b. -/
def packCap (X t B : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Icc X (2*X) →
    (∀ M ∈ S, (M+M.sqrt).primeCounting ≤ M.primeCounting + t) →
    (∀ a ∈ S, ∀ b ∈ S, a < b → a + a.sqrt < b) → S.card ≤ B

lemma apart {k a b : ℕ} (h : a < b) (e : a%k = b%k) : a+k ≤ b := by
  have hd := (Nat.modEq_iff_dvd' h.le).mp (show a ≡ b [MOD k] from e)
  have g := Nat.le_of_dvd (by omega : 0 < b-a) hd
  omega

lemma rank_lt {a b : ℕ} (h : a < b) (p : b.Prime) :
    a.primeCounting < b.primeCounting := by
  have r : b.primeCounting = b.primeCounting' + 1 :=
    (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime)).mpr p
  rw [r]
  exact Nat.lt_succ_of_le (Nat.monotone_primeCounting' h)

lemma scarce (hx : 16 ≤ X) (ht : 2*t ≤ X.sqrt) {M : ℕ} (h : M ∈ maxima X t) :
    (M+M.sqrt).primeCounting ≤ M.primeCounting + t := by
  obtain ⟨i,a⟩ := mem_filter.mp h
  have l := (mem_Icc.mp i).1
  exact prime_count (hx.trans l) (ht.trans (Nat.sqrt_le_sqrt l)) a

theorem transfer (hx : 16 ≤ X) (ht : 2*t ≤ X.sqrt) (cap : packCap X t B) :
    (maxima X t).card ≤ ((2*X).sqrt+1) * B ∧
    (primeMaxima X t).card ≤ (t+1) * B := by
  constructor
  · let k := (2*X).sqrt+1
    let color (M : ℕ) := M%k
    have v : ∀ M ∈ maxima X t, color M ∈ range k :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    refine le_trans (card_le_mul_card_image_of_maps_to v B ?_) (by rw [card_range, Nat.mul_comm B])
    intro i _
    apply cap
    · intro M h
      exact (mem_filter.mp (mem_filter.mp h).1).1
    · intro M h
      exact scarce hx ht (mem_filter.mp h).1
    intro a ha b hb h
    have d := apart h (show a%k = b%k from
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have g := Nat.sqrt_le_sqrt (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    unfold k at d
    omega
  · let color (M : ℕ) := M.primeCounting % (t+1)
    have v : ∀ M ∈ primeMaxima X t, color M ∈ range (t+1) :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    refine le_trans (card_le_mul_card_image_of_maps_to v B ?_) (by rw [card_range, Nat.mul_comm B])
    intro i _
    apply cap
    · intro M h
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro M h
      exact scarce hx ht (mem_filter.mp (mem_filter.mp h).1).1
    intro a ha b hb h
    have p := (mem_filter.mp (mem_filter.mp hb).1).2
    have d := apart (rank_lt h p) (show a.primeCounting%(t+1) = b.primeCounting%(t+1) from
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have g := scarce hx ht (mem_filter.mp (mem_filter.mp ha).1).1
    by_contra! u
    have z := Nat.monotone_primeCounting u
    omega

#print axioms transfer
end
end Toad

