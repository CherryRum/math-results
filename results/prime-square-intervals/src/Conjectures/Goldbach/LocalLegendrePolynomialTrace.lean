module

public import Conjectures.Goldbach.LocalLegendreQuarticOrders
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section
namespace LocalLegendre.PolynomialTrace
open Finset Polynomial

def term (F : ℤ[X]) (m x : ℕ) : ℤ := jacobiSym (F.eval x) m
def trace (F : ℤ[X]) (m : ℕ) : ℤ := ∑ x∈range m, term F m x

private theorem congr_term (F : ℤ[X]) {m x y : ℕ} (h : x ≡ y [MOD m]) :
    term F m x=term F m y := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  have e : (Int.castRingHom (ZMod m)) (x:ℤ)=(Int.castRingHom (ZMod m)) (y:ℤ) := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h
  have result := congrArg (F.eval₂ (Int.castRingHom (ZMod m))) e
  simp only [eval₂_at_apply] at result
  simpa only [Int.coe_castRingHom] using result

theorem field_sum {m : ℕ} [NeZero m] (f : ℕ → ℤ) :
    ∑ x∈range m,f x = ∑ x : ZMod m, f x.val := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv m).toEquiv
  intro x
  cases m with
  | zero => exact x.elim0
  | succ m => rfl

/-- Complete polynomial character sum factors without a primality assumption. -/
theorem mul_trace (F : ℤ[X]) {m n : ℕ} (mp : 0<m) (np : 0<n) (cop : m.Coprime n) :
    trace F (m*n)=trace F m*trace F n := by
  classical
  let _ : NeZero m := ⟨mp.ne'⟩
  let _ : NeZero n := ⟨np.ne'⟩
  let _ : NeZero (m*n) := ⟨(Nat.mul_pos mp np).ne'⟩
  let e := ZMod.chineseRemainder cop
  let f (v : ZMod m × ZMod n) := term F m v.1.val*term F n v.2.val
  have sample (x : ZMod (m*n)) : term F (m*n) x.val=f (e x) := by
    have r : e x=((x.val:ZMod m),(x.val:ZMod n)) := by
      calc
        e x = e (x.val:ℕ) := by rw [ZMod.natCast_zmod_val]
        _ = _ := map_natCast e x.val
    rw [r]
    change jacobiSym _ (m*n)=_*_
    rw [jacobiSym.mul_right]
    dsimp only [f]
    rw [ZMod.val_natCast,ZMod.val_natCast]
    exact congrArg₂ (·*·) (congr_term F (Nat.mod_modEq x.val m)).symm (congr_term F (Nat.mod_modEq x.val n)).symm
  calc
    _ = ∑ x : ZMod (m*n),term F (m*n) x.val := field_sum _
    _ = ∑ v : ZMod m × ZMod n,f v := Fintype.sum_equiv e.toEquiv _ _ sample
    _ = _ := by
      rw [Fintype.sum_prod_type,trace,trace,field_sum,field_sum]
      simp only [f,←mul_sum,←sum_mul]

private theorem repeat_block (q k : ℕ) (f : ℕ → ℤ)
    (period : ∀ x y, x ≡ y [MOD q] → f x=f y) :
    ∑ x∈range (k*q),f x=k*(∑ x∈range q,f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    exact period _ _ (by simp [Nat.ModEq,Nat.add_mod])

def localSum (F : ℤ[X]) (q e : ℕ) := ∑ x∈range q,(term F q x)^e

theorem prime_power_trace (F : ℤ[X]) (q k : ℕ) :
    trace F (q^(k+1))=(q:ℤ)^k*localSum F q (k+1) := by
  unfold trace term localSum
  simp_rw [jacobiSym.pow_right]
  rw [pow_succ]
  simpa only [Nat.cast_pow,term] using repeat_block q (q^k) (fun x => term F q x^(k+1))
    (fun _ _ same => congrArg (·^(k+1)) (congr_term F same))


end LocalLegendre.PolynomialTrace
