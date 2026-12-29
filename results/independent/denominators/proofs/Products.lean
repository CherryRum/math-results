import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace TotientGap
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def A (S : Finset ℕ) := ∏ p ∈ S, p
def C (S : Finset ℕ) := ∏ p ∈ S, (p-1)
def Pr (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

variable {S T : Finset ℕ}

lemma Pr.sub (h : Pr S) (e : T ⊆ S) : Pr T := fun p j => h p (e j)
lemma Pr.cpos (h : Pr S) : 0 < C S := prod_pos fun p j => Nat.sub_pos_of_lt (h p j).one_lt
lemma ca (S : Finset ℕ) : C S ≤ A S := prod_le_prod (fun _ _ => Nat.sub_le _ 1)
lemma Pr.apos (h : Pr S) : 0 < A S := lt_of_lt_of_le h.cpos (ca S)

lemma splitA (h : T ⊆ S) : A (S \ T)*A T = A S := prod_sdiff h
lemma splitC (h : T ⊆ S) : C (S \ T)*C T = C S := prod_sdiff h

lemma Pr.ratio (h : Pr S) : A S ≤ (S.card+1)*C S := by
  induction S using Finset.induction_on_max with
  | empty => simp [A,C]
  | insert p S top ih =>
    have np : p ∉ S := fun j => (top p j).false
    have hp := (h p (mem_insert_self p S)).two_le
    have g := h.sub (subset_insert p S)
    have z := card_le_card (show S ⊆ Ico 2 p from
      fun x j => mem_Ico.mpr ⟨(g x j).two_le,top x j⟩)
    rw [Nat.card_Ico] at z
    have l : p*(S.card+1) ≤ (S.card+1+1)*(p-1) := by
      have i : p-1+1 = p := by omega
      nlinarith [show S.card + 1 ≤ p-1 by omega, congrArg (fun r => r*S.card) i]
    unfold A C
    rw [prod_insert np, prod_insert np, card_insert_of_notMem np]
    exact (Nat.mul_le_mul_left p (ih g)).trans
      (by unfold C; rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ l)

lemma space {p : ℕ} (h : Pr S) (big : ∀ x ∈ S, 210 < x) (hp : 210 < p)
    (top : ∀ x ∈ S, x < p) : 4*(S.card+2) ≤ p := by
  let R := (range 210).filter fun a => a.gcd 210 = 1
  have sz : R.card = 48 := by decide +kernel
  have bound : S.card ≤ ((range (p/210)) ×ˢ R).card := by
    apply card_le_card_of_injOn (fun x => (x/210-1,x%210))
    · intro x hx
      have hx' := big x hx
      have hx'' := top x hx
      have c : x.Coprime 210 := (h x hx).coprime_iff_not_dvd.mpr
        (fun d => hx'.not_ge (Nat.le_of_dvd (by decide) d))
      apply mem_product.mpr
      exact ⟨mem_range.mpr (show x/210-1 < p/210 by omega),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (by decide : 0<210)),
          (Nat.gcd_rec 210 x).symm.trans c.symm⟩⟩
    intro x hx y hy e
    have := big x hx
    have := big y hy
    obtain ⟨a,b⟩ := Prod.mk.inj e
    omega
  rw [card_product,sz,card_range] at bound
  omega

lemma fourth {j p : ℕ} (e : 4*(j+2) ≤ p) :
    (j+1)*p^4 ≤ (j+2)*(p-1)^4 := by
  have hb : p^4 ≤ (p-1)^4+4*p^3 := by
    generalize hx : p-1 = b
    have he : p = b+1 := by omega
    rw [he]; nlinarith [Nat.zero_le (b^2)]
  nlinarith only [Nat.mul_le_mul_right (p^3) e,Nat.mul_le_mul_left (j+2) hb]

lemma tailFourth (h : Pr S) (big : ∀ x ∈ S, 210 < x) :
    (A S)^4 ≤ (S.card+1)*(C S)^4 := by
  induction S using Finset.induction_on_max with
  | empty => simp [A,C]
  | insert p S top ih =>
    have np : p ∉ S := fun j => (top p j).false
    have g := h.sub (subset_insert p S)
    have b : ∀ x ∈ S, 210 < x := fun x j => big x (mem_insert_of_mem j)
    have l := fourth (space g b (big p (mem_insert_self p S)) top)
    unfold A C
    rw [prod_insert np,prod_insert np,card_insert_of_notMem np,mul_pow,mul_pow]
    calc
      _ ≤ p^4*((S.card+1)*(C S)^4) := Nat.mul_le_mul_left _ (ih g b)
      _ = ((S.card+1)*p^4)*(C S)^4 := by ring
      _ ≤ _ := by rw [← mul_assoc (S.card+1+1)];exact Nat.mul_le_mul_right _ l

theorem Pr.fourth (h : Pr S) : (A S)^4 ≤ 210^4*(S.card+1)*(C S)^4 := by
  let T := S.filter (· ≤ 210)
  have hs : T ⊆ S := filter_subset _ _
  have ht := h.sub hs
  have hc := card_le_card (show T ⊆ Icc 2 210 from
    fun x j => mem_Icc.mpr ⟨(ht x j).two_le,(mem_filter.mp j).2⟩)
  rw [Nat.card_Icc] at hc
  have h₁ := ht.ratio.trans (Nat.mul_le_mul_right _ (show T.card+1 ≤ 210 by omega))
  have h₂ := tailFourth (h.sub (show S \ T ⊆ S from sdiff_subset)) (by
    intro x j
    obtain ⟨a,b⟩ := mem_sdiff.mp j
    exact lt_of_not_ge fun u => b (mem_filter.mpr ⟨a,u⟩))
  have h₃ := card_le_card (show S \ T ⊆ S from sdiff_subset)
  rw [←splitA hs,←splitC hs,mul_pow,mul_pow]
  refine (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left h₁ 4)).trans ?_
  rw [mul_pow]
  calc
    _ = 210^4*((S \ T).card+1)*((C (S \ T))^4*(C T)^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))


lemma pf (n : ℕ) : Pr n.primeFactors := fun _ j => Nat.prime_of_mem_primeFactors j

lemma twoPart (h : Pr S) : 2^S.card ∣ 2*C S := by
  let T := S.erase 2
  have sub : T ⊆ S := erase_subset _ _
  have hd : 2^T.card ∣ C T := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p j
    have := Nat.odd_iff.mp ((h p (sub j)).odd_of_ne_two (mem_erase.mp j).1)
    omega
  have h' : S.card ≤ T.card+1 := by
    unfold T
    by_cases j : 2 ∈ S
    · rw [card_erase_of_mem j];omega
    rw [erase_eq_of_notMem j];omega
  apply dvd_trans (pow_dvd_pow 2 h')
  rw [pow_succ']
  exact Nat.mul_dvd_mul (dvd_refl _) (dvd_trans hd ⟨C (S \ T),by rw [mul_comm,splitC sub]⟩)

lemma twoTot (n : ℕ) : 2^n.primeFactors.card ∣ 2*n.totient := by
  apply (twoPart (pf n)).trans
  rw [Nat.totient_eq_div_primeFactors_mul,mul_left_comm]
  exact dvd_mul_left _ _

lemma diffBound {p : ℕ} (h : Pr S) (hp : ∀ q ∈ S, p ≤ q) :
    p*((A S)^2-(C S)^2) ≤ 2*S.card*(A S)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [A,C]
  | @insert q S nq ih =>
    have hq := (h q (mem_insert_self q S)).two_le
    have u := hp q (mem_insert_self q S)
    have v := ih (h.sub (subset_insert _ _)) (fun x j => hp x (mem_insert_of_mem j))
    have c := Nat.pow_le_pow_left (ca S) 2
    have e : q^2 ≤ (q-1)^2+2*q := by
      nlinarith [congrArg (fun x : ℕ => x^2) (show q-1+1 = q by omega)]
    have eq : A (insert q S) = q*A S := prod_insert nq
    have er : C (insert q S) = (q-1)*C S := prod_insert nq
    rw [eq,er,card_insert_of_notMem nq,mul_pow,mul_pow]
    have f : q^2*(A S)^2 - (q-1)^2*(C S)^2 ≤
        q^2*((A S)^2-(C S)^2)+2*q*(A S)^2 := by
      apply Nat.sub_le_iff_le_add.mpr
      nlinarith only [Nat.mul_le_mul_right ((C S)^2) e,Nat.mul_le_mul_left (2*q) c,
        congrArg (fun x => q^2*x) (Nat.sub_add_cancel c)]
    apply (Nat.mul_le_mul_left p f).trans
    nlinarith only [Nat.mul_le_mul_left (q^2) v,Nat.mul_le_mul_right (2*q*(A S)^2) u]

lemma strict (h : Pr S) (ne : S.Nonempty) : 3 ≤ (A S)^2-(C S)^2 := by
  obtain ⟨p,j⟩ := ne
  have g := h.sub (erase_subset p S)
  have e : A S = p*A (S.erase p) := (mul_prod_erase S (fun x => x) j).symm
  have f : C S = (p-1)*C (S.erase p) := (mul_prod_erase S (fun x => x-1) j).symm
  have u : C S < A S := by
    rw [e,f]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (h p j).pos (by decide)) g.cpos)
      (Nat.mul_le_mul_left p (ca _))
  have := h.cpos
  have : (C S)^2+3 ≤ (A S)^2 := by nlinarith
  omega

end TotientGap
