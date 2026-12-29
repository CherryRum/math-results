import RunKurobegoroEndpoints
noncomputable section
namespace LocalLegendre.RunShibetsu
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length)

open RunTakaozan (pad sumPairs)


open RunTakaozan (pool cross)
variable {m₁ : ℕ}

open RunNantaisan (composites central unit total amount)
open RunNishiazuma (Range)

open RunNishiazuma (control)

open RunTakamatsudake (accurate measure len)
variable {G : ℝ}

open RunNorikuraKogen (Big chunk rate Windows)


open RunKurobegoro (closed left right)
variable {c : ℝ}


def index (G : ℝ) := Nat.sqrt (left (G^2))
def size (G c : ℝ) := 4*c*rate G

theorem between (v : 1≤G) :
    index G^2≤ left (G^2) ∧ left (G^2)<(index G+1)^2 ∧
    (index G:ℝ)≤G ∧ G≤(index G:ℝ)+1 := by
  have p := one_le_pow₀ (n:=2) v
  have y := (RunKurobegoro.edges p (le_refl (0:ℝ))).1
  have x : 1≤⌈G^2⌉₊ := by exact_mod_cast (p.trans (Nat.le_ceil _))
  have t : (left (G^2):ℝ)≤G^2 := by
    rw [left,Nat.cast_sub x,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (sq_nonneg G)]
  have a : index G^2≤ left (G^2) := Nat.sqrt_le' _
  have b : left (G^2)<(index G+1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨a,b,?_,?_⟩
  · have k : (index G:ℝ)^2≤ left (G^2) := by exact_mod_cast a
    nlinarith only [t,k,v,Nat.cast_nonneg (α:=ℝ) (index G)]
  have k : (left (G^2):ℝ)+1≤((index G:ℝ)+1)^2 := by exact_mod_cast b
  nlinarith only [k,y,v,Nat.cast_nonneg (α:=ℝ) (index G)]

theorem grow : Tendsto index atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((n:ℝ)+1)] with G p q
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [q,(between p).2.2.2])

theorem compare (p : 1≤(n:ℝ)) (t : 1≤ log n) (l : (n:ℝ)≤G) (h : G≤(n:ℝ)+1) :
    1≤ rate n ∧ rate n≤ rate G ∧ rate G≤ rate n+7*(log n)^2 := by
  have q : 0<(n:ℝ) := zero_lt_one.trans_le p
  have y := log_le_log q l
  have a := log_le_sub_one_of_pos (show 0<G/(n:ℝ) from div_pos (q.trans_le l) q)
  rw [log_div (q.trans_le l).ne' q.ne'] at a
  have z : 0<1/(n:ℝ) := by positivity
  have b : 1/(n:ℝ)≤1 := (div_le_iff₀ q).mpr (by linarith)
  have e : G≤(1+1/(n:ℝ))*n := by rw [add_mul,one_mul,div_mul_cancel₀ _ q.ne'];exact h
  have m : log G≤(1+1/(n:ℝ))*log n := by
    have w := (div_le_iff₀ q).mpr e
    linarith only [a,w,mul_le_mul_of_nonneg_left t z.le]
  have i := RunNorikuraKogen.slope z b q (log_nonneg (p.trans l)) e m
  refine ⟨one_le_mul_of_one_le_of_one_le p (one_le_pow₀ t),?_,i.trans_eq ?_⟩
  · exact mul_le_mul l (pow_le_pow_left₀ (log_natCast_nonneg _) y 2) (sq_nonneg _) (q.le.trans l)
  unfold rate
  field_simp

#print axioms between
#print axioms grow
#print axioms compare
end LocalLegendre.RunShibetsu
