module

public import ConjectureLab.LehmerTotient.Recovery
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A modular inverse graph for a freely varying prime of a Lehmer
counterexample. The determinant argument is uniform in its degree and
places no smoothness or squarefreeness requirement on the modulus. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.Graph
open Matrix Finset

/-- Fix d and B = k*phi(d). Only q, m and its totient t vary.
One CRT center works for every completion. The last inequality bounds
the vertical coordinate after multiplication by d*q^2. -/
theorem inverse_window {d B : ℕ} (hc : d.Coprime B) (hb : 2 ≤ B) :
    ∃ a : ℕ, ∀ q m t : ℕ, 1 < q → d*q*m = B*(q-1)*t+1 →
      ∃ z : ℕ, 0 < z ∧ z+d*m = B*t ∧
        d*B ∣ (a+q)*z+1 ∧ z*q^2 < 2*(d*q*m) := by
  obtain ⟨a,ha,hb'⟩ := Nat.chineseRemainder hc (d-1) 0
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,Nat.coprime_zero_left] at hc
    omega
  have ha' : d ∣ a+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := ha.add_right 1
    rw [Nat.sub_add_cancel hd] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d))
  have hb'' := Nat.modEq_zero_iff_dvd.mp hb'
  refine ⟨a,?_⟩
  intro q m t hq he
  have hq' : q = q-1+1 := by omega
  have he' : d*m*(q-1)+d*m = B*t*(q-1)+1 := by
    calc
      _ = d*q*m := by
        conv_rhs => rw [hq']
        ring
      _ = _ := by rw [he]; ring
  have ht : 0 < t := by
    by_contra! ht'
    rw [show t = 0 by omega,mul_zero,zero_add] at he
    have hdm : d*m*q = 1 := by rw [mul_right_comm]; exact he
    have := Nat.eq_one_of_dvd_one (show q ∣ 1 from ⟨d*m,by rw [mul_comm]; exact hdm.symm⟩)
    omega
  have hbt : 2 ≤ B*t := hb.trans (Nat.le_mul_of_pos_right B ht)
  have hlt : d*m < B*t := by
    by_contra! h
    have := Nat.mul_le_mul_right (q-1) h
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hlt.le
  have hz' : z+d*m = B*t := by omega
  have hzq : (q-1)*z+1 = d*m := by
    rw [hz,add_mul] at he'
    rw [mul_comm]; omega
  have hzq' : q*z+1 = B*t := by
    calc
      _ = z+((q-1)*z+1) := by
        conv_lhs => rw [hq']
        ring
      _ = _ := by rw [hzq,hz']
  refine ⟨z,by omega,hz',hc.mul_dvd_of_dvd_of_dvd ?_ ?_,?_⟩
  · rw [show (a+q)*z+1 = (a+1)*z + ((q-1)*z+1) by
          conv_lhs => rw [hq']
          ring,hzq]
    exact dvd_add (dvd_mul_of_dvd_left ha' _) (dvd_mul_right _ _)
  · rw [show (a+q)*z+1 = a*z + (q*z+1) by ring,hzq']
    exact dvd_add (dvd_mul_of_dvd_left hb'' _) (dvd_mul_right _ _)
  · have h1 : q*z < 2*(d*m) := by
      have := Nat.mul_le_mul_right z (show q ≤ 2*(q-1) by omega)
      rw [mul_assoc] at this
      omega
    exact (show z*q^2 = q*z*q by ring).trans_lt
      ((Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < q)).trans_eq (by ring))

/-- Columns 1, h, ..., h^(d-1), followed by z, zh, ..., zh^d. -/
abbrev Index (d : ℕ) := Fin d ⊕ Fin (d+1)

def graphMatrix {d : ℕ} (h z : Index d → ℤ) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of fun i => Sum.elim (fun j => h i ^ j.val) (fun j => z i * h i ^ j.val)

private theorem reduce_column {d : ℕ} {h z : Index d → ℤ} {N a f : ℤ}
    (he : ∀ i, N ∣ (a+h i)*z i-f) (m : ℕ) (hm : m ≤ d)
    (A : Matrix (Index d) (Index d) ℤ)
    (hl : ∀ i (j : Fin d), A i (.inl j) = h i ^ j.val)
    (hr : ∀ i (j : Fin (d+1)), j.val ≤ m → A i (.inr j) = z i * h i ^ j.val) :
    N^m ∣ A.det := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    let j : Fin d := ⟨m,hm⟩
    let u : Index d := .inr j.succ
    let v : Index d := .inr j.castSucc
    let w : Index d := .inl j
    have huv : u ≠ v := by
      intro h'
      have h'' : m+1 = m := congrArg Fin.val (Sum.inr.inj h')
      omega
    have huw : u ≠ w := by simp [u,w]
    choose b hb using he
    let g (i : Index d) := b i * h i ^ m
    let B := A.updateCol u (fun i => A i u + a • A i v)
    have hd : A.det = (A.updateCol u (N • g)).det := by
      have hmat : B.updateCol u (fun i => B i u + (-f) • B i w) = A.updateCol u (N • g) := by
        ext i k
        by_cases hk : k = u
        · subst k
          rw [updateCol_self,updateCol_self]
          dsimp only [B]
          rw [updateCol_self,updateCol_ne huw.symm]
          dsimp only [u,v,w]
          rw [hr _ _ (by simp [j]),hr _ _ (by simp [j]),hl]
          simp only [j,Fin.val_succ,Fin.val_castSucc,Pi.smul_apply,smul_eq_mul,g,pow_succ]
          linear_combination h i ^ m * hb i
        · rw [updateCol_ne hk,updateCol_ne hk]
          exact updateCol_ne hk
      rw [← hmat,det_updateCol_add_smul_self B huw]
      exact (det_updateCol_add_smul_self A huv a).symm
    rw [hd,det_updateCol_smul,pow_succ']
    apply mul_dvd_mul_left
    apply ih (by omega)
    · intro i k
      rw [updateCol_ne (by simp [u]),hl]
    · intro i k hk
      have hku : Sum.inr k ≠ u := by
        intro h'
        have h'' : k.val = m+1 := congrArg Fin.val (Sum.inr.inj h')
        omega
      rw [updateCol_ne hku,hr i k (by omega)]

/-- Multiplying each point's congruence by h^j supplies d separate
integer column operations, even for composite N. -/
theorem graph_divisibility {d : ℕ} {h z : Index d → ℤ} {N a f : ℤ}
    (he : ∀ i, N ∣ (a+h i)*z i-f) :
    N^d ∣ (graphMatrix h z).det :=
  reduce_column he d le_rfl _ (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- A convenient uniform height bound. Using H^d for every column
saves no constants but suffices when d grows with the search range. -/
theorem graph_height {d H Z : ℕ} {h z : Index d → ℤ} (hH : 1 ≤ H)
    (hh : ∀ i, (h i).natAbs ≤ H) (hz : ∀ i, (z i).natAbs ≤ Z) :
    (graphMatrix h z).det.natAbs ≤
      (2*d+1).factorial * ((H^d)^d * (Z*H^d)^(d+1)) := by
  have hb (i : Index d) (j : ℕ) (hj : j ≤ d) : (h i ^ j).natAbs ≤ H^d := by
    rw [Int.natAbs_pow]
    exact (Nat.pow_le_pow_left (hh i) j).trans (pow_le_pow_right₀ hH hj)
  rw [det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  have hcard : (univ : Finset (Equiv.Perm (Index d))).card = (2*d+1).factorial := by
    simp only [card_univ,Fintype.card_perm,Index,Fintype.card_sum,Fintype.card_fin]
    congr 1
    omega
  rw [← hcard,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro σ _
  simp only [Int.cast_id,Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_prod,
    Fintype.prod_sum_type]
  apply Nat.mul_le_mul
  · have h1 (j : Fin d) (_ : j ∈ univ) :
        ((graphMatrix h z) (σ (.inl j)) (.inl j)).natAbs ≤ H^d :=
      hb _ _ j.isLt.le
    simpa only [card_univ,Fintype.card_fin] using prod_le_pow_card _ _ _ h1
  · have h2 (j : Fin (d+1)) (_ : j ∈ univ) :
        ((graphMatrix h z) (σ (.inr j)) (.inr j)).natAbs ≤ Z*H^d := by
      change (z _ * h _ ^ j.val).natAbs ≤ _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hz _) (hb _ _ (by omega))
    simpa only [card_univ,Fintype.card_fin] using prod_le_pow_card _ _ _ h2

/-- The determinant vanishes over the integers, not merely modulo N. -/
theorem graph_vanishes {d H Z : ℕ} {h z : Index d → ℤ} {N a f : ℤ}
    (he : ∀ i, N ∣ (a+h i)*z i-f) (hH : 1 ≤ H)
    (hh : ∀ i, (h i).natAbs ≤ H) (hz : ∀ i, (z i).natAbs ≤ Z)
    (hsize : (2*d+1).factorial * ((H^d)^d * (Z*H^d)^(d+1)) < N.natAbs^d) :
    (graphMatrix h z).det = 0 := by
  have hd := Int.natAbs_dvd_natAbs.mpr (graph_divisibility he)
  rw [Int.natAbs_pow] at hd
  exact Int.natAbs_eq_zero.mp
    (Nat.eq_zero_of_dvd_of_lt hd ((graph_height hH hh hz).trans_lt hsize))

/-- The ordinate is positive on actual counterexamples. Its natural
subtraction is exact there. -/
def ordinate (D k m : ℕ) : ℕ :=
  k * D.totient * m.totient - D*m

/-- All counterexamples with a common divisor and index lie on one
graph, regardless of the choice of the extra prime in each one. -/
theorem counterexample_window (D k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, ∀ q m : ℕ, q.Prime → Counterexample (D*q*m) →
      D*q*m = k*(D*q*m).totient + 1 →
      D < k*D.totient ∧ 0 < ordinate D k m ∧
      D*(k*D.totient) ∣ (a+q)*ordinate D k m + 1 ∧
      ordinate D k m * q^2 < 2*(D*q*m) := by
  have aux {q m : ℕ} (h : Counterexample (D*q*m))
      (e : D*q*m = k*(D*q*m).totient + 1) :
      D.Coprime (k*D.totient) ∧ 2 ≤ k*D.totient := by
    have hd : D ∣ D*q*m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hp := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt h.1)
    have hc : (k*(D*q*m).totient+1).Coprime (k*(D*q*m).totient) :=
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact ⟨hc.of_dvd (hd.trans (dvd_of_eq e))
      (Nat.mul_dvd_mul_left k (Nat.totient_dvd_of_dvd hd)),
      hk.trans (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hp))⟩
  by_cases hB : D.Coprime (k*D.totient) ∧ 2 ≤ k*D.totient
  · obtain ⟨a,ha⟩ := inverse_window hB.1 hB.2
    refine ⟨a,?_⟩
    intro q m hq h e
    have hs := squarefree h
    have hs' := hs.squarefree_of_dvd (dvd_mul_right (D*q) m)
    rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),
      Nat.totient_mul (Nat.coprime_of_squarefree_mul hs'),
      Nat.totient_prime hq,← mul_assoc,← mul_assoc] at e
    obtain ⟨z,hz,he,hd,hl⟩ := ha q m m.totient hq.one_lt e
    have eq : ordinate D k m = z := by unfold ordinate; omega
    rw [eq]
    refine ⟨?_,hz,hd,hl⟩
    by_contra! hb
    have := Nat.mul_le_mul hb (Nat.totient_le m)
    omega
  · exact ⟨0, fun _ _ _ h e => (hB (aux h e)).elim⟩

/-- A finite implication starting at the conjecture's original predicate.
For a translated interval, take any 2d+1 admissible completions with common
D and k. The input bounds use only their sizes and the box parameters. -/
theorem counterexample_determinant {D k d X H Z : ℕ} {q m : Index d → ℕ}
    (hk : 2 ≤ k) (hp : ∀ i, (q i).Prime)
    (hc : ∀ i, Counterexample (D*q i*m i))
    (he : ∀ i, D*q i*m i = k*(D*q i*m i).totient + 1)
    (hH : 1 ≤ H) (hi : ∀ i, X ≤ q i ∧ q i ≤ X + H)
    (hw : ∀ i, 2*(D*q i*m i) ≤ (Z+1)*q i^2)
    (hsize : (2*d+1).factorial * ((H^d)^d * (Z*H^d)^(d+1)) < (D*(k*D.totient))^d) :
    (graphMatrix (fun i => (q i:ℤ) - X) (fun i => (ordinate D k (m i):ℤ))).det = 0 := by
  obtain ⟨a,ha⟩ := counterexample_window D k hk
  have h (i : Index d) := ha _ _ (hp i) (hc i) (he i)
  apply graph_vanishes (a := (a:ℤ)+X) (f := -1) (N := (↑(D*(k*D.totient)):ℤ))
    (H := H) (Z := Z) _ hH
  · intro i
    obtain ⟨hl,hu⟩ := hi i
    omega
  · intro i
    have lt := Nat.lt_of_mul_lt_mul_right ((h i).2.2.2.trans_le (hw i))
    simpa only [Int.natAbs_natCast] using Nat.le_of_lt_succ lt
  · simpa only [Int.natAbs_natCast] using hsize
  · intro i
    rw [show (a:ℤ)+X+((q i:ℤ)-X) = (a:ℤ)+q i by ring,sub_neg_eq_add]
    exact_mod_cast (h i).2.2.1

end ConjectureLab.LehmerTotient.Graph
