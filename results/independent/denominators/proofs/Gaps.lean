import Products
import Mathlib.Tactic.Positivity

namespace TotientGap
open Finset
set_option maxHeartbeats 1600000
variable {S T : Finset ℕ} {n M K : ℕ}

/-- This also works for rational approximations with a small, nonzero error. -/
structure Close (S : Finset ℕ) (M K : ℕ) : Prop where
  pos : 0 < M
  primes : Pr S
  lo : M*(A S)^2 ≤ K*(C S)^2 + M
  hi : K*(C S)^2 ≤ M*(A S)^2 + M

lemma integerGap {a b x y : ℕ} (m : 0 < M) (my : M ≤ y) (gap : 3 ≤ a-b)
    (lo : y*a ≤ x*b+M) (hi : x*b ≤ y*a+M) :
    a ≤ 3*y*(a-b) := by
  have xy : y+1 ≤ x := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right b (show x ≤ y by omega),
      Nat.mul_le_mul_left y (show b+3 ≤ a by omega), my,m,lo]
  have he : b ≤ y*(a-b)+M := by
    nlinarith only [Nat.mul_le_mul_right b xy,hi,
      congrArg (fun z => y*z) (show a-b+b = a by omega)]
  nlinarith only [he,my,Nat.mul_le_mul_right (a-b) (show 1 ≤ y by omega),
    Nat.mul_le_mul_left y (show 1 ≤ a-b by omega),show a-b+b = a by omega]

theorem Close.omitted (h : Close S M K) (sub : T ⊆ S) {p : ℕ}
    (j : p ∈ S \ T) (hp : ∀ q ∈ S \ T, p ≤ q) :
    p ≤ 6*M*S.card*(A T)^2 := by
  have u := h.primes.sub (show S \ T ⊆ S from sdiff_subset)
  have h₁ := h.lo
  have h₂ := h.hi
  have ea : M*(A S)^2 = M*(A T)^2*(A (S \ T))^2 := by rw [←splitA sub];ring
  have ec : K*(C S)^2 = K*(C T)^2*(C (S \ T))^2 := by rw [←splitC sub];ring
  rw [ea,ec] at h₁ h₂
  have v : M ≤ M*(A T)^2 := Nat.le_mul_of_pos_right _ (pow_pos (h.primes.sub sub).apos 2)
  have t := integerGap h.pos v (strict u ⟨p,j⟩) h₁ h₂
  have hc : (S \ T).card ≤ S.card := card_le_card sdiff_subset
  apply Nat.le_of_mul_le_mul_right _ (pow_pos u.apos 2)
  calc
    _ ≤ _ := Nat.mul_le_mul_left p t
    _ = 3*(M*(A T)^2)*(p*((A (S \ T))^2-(C (S \ T))^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (diffBound u hp)
    _ = 6*M*(S \ T).card*(A T)^2*(A (S \ T))^2 := by ring
    _ ≤ _ := by gcongr

lemma Close.first (h : Close S M K) (ne : S.Nonempty) :
    ∃ p ∈ S, p ≤ 6*M*S.card := by
  let p := min' S ne
  have j := min'_mem S ne
  refine ⟨p,j,?_⟩
  have t := h.omitted (empty_subset S) (p := p) (by simpa using j)
    (fun q i => min'_le S q (mem_sdiff.mp i).1)
  simpa [A] using t

theorem Close.bound (h : Close S M K) :
    A S ≤ (6*M*S.card+1)^(4^S.card) := by
  let B := 6*M*S.card+1
  have build (i : ℕ) (hi : i ≤ S.card) : ∃ T ⊆ S, T.card = i ∧ A T ≤ B^(4^i) := by
    induction i with
    | zero => exact ⟨∅,empty_subset S,rfl,by simp [A,B]⟩
    | succ i ih =>
      obtain ⟨T,sub,ht,ha⟩ := ih (by omega)
      have ne : (S \ T).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_eq_card sub; omega)
      let p := (S \ T).min' ne
      have j := min'_mem _ ne
      have d := mem_sdiff.mp j
      have u := h.omitted sub j (fun q w => min'_le _ q w)
      refine ⟨insert p T,insert_subset d.1 sub,by rw [card_insert_of_notMem d.2,ht],?_⟩
      have eq : A (insert p T) = p*A T := prod_insert d.2
      have hB : 0 < B := Nat.succ_pos _
      have hb : 6*M*S.card ≤ B^(4^i) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by positivity) B)
      calc
        _ = _ := eq
        _ ≤ _ := Nat.mul_le_mul_right _ u
        _ ≤ (B^(4^i)*(B^(4^i))^2)*B^(4^i) := Nat.mul_le_mul
          (Nat.mul_le_mul hb (Nat.pow_le_pow_left ha 2)) ha
        _ = _ := by rw [pow_succ 4 i,pow_mul];ring
  obtain ⟨T,sub,ht,ha⟩ := build S.card le_rfl
  rwa [eq_of_subset_of_card_le sub ht.ge] at ha

def Near (n M K : ℕ) : Prop :=
  M*n^2 = K*n.totient^2+M ∨ K*n.totient^2 = M*n^2+M

theorem reduceNear (hn : 0 < n) (hm : 0 < M) (h : Near n M K) :
    Close n.primeFactors M K ∧ n ≤ M*A n.primeFactors := by
  let S := n.primeFactors
  let b := n / A S
  have a : n = b*A S := (Nat.div_mul_cancel n.prod_primeFactors_dvd).symm
  have c : n.totient = b*C S := Nat.totient_eq_div_primeFactors_mul n
  have bp : 0 < b := Nat.pos_of_ne_zero (fun w => by rw [w,zero_mul] at a; omega)
  have e : b^2*(M*(A S)^2) = b^2*(K*(C S)^2)+M ∨
      b^2*(K*(C S)^2) = b^2*(M*(A S)^2)+M := by
    unfold Near at h
    rw [c,a] at h
    rcases h with h|h
    · left; nlinarith only [h]
    right; nlinarith only [h]
  have z : b^2 ∣ M := by
    rcases e with e|e
    · exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr (e ▸ dvd_mul_right _ _)
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr (e ▸ dvd_mul_right _ _)
  have bz : b ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans (Nat.le_of_dvd hm z)
  have t := Nat.le_mul_of_pos_left M (pow_pos bp 2)
  refine ⟨⟨hm,pf n,?_,?_⟩,a.le.trans (Nat.mul_le_mul_right _ bz)⟩ <;>
    apply Nat.le_of_mul_le_mul_left _ (pow_pos bp 2) <;>
    rw [mul_add] <;> simp only [S] at e <;> omega

end TotientGap
