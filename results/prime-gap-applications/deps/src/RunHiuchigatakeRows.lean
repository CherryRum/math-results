import RunNikkoshiraneResult
import RunNakakoshikiResult
noncomputable section
namespace LocalLegendre.RunHiuchigatake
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

open RunNikkoshirane (high low)
open RunNakakoshiki (cut)


theorem unionBound (f : ℕ → Finset ℕ) (Q : Finset ℕ) :
    total (Q.biUnion f)≤∑i∈Q,total (f i) := by
  induction Q using Finset.induction_on with
  | empty => simp [total]
  | @insert a Q e ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert e]
    exact (RunNikkoshirane.subadd _ _).trans (add_le_add le_rfl ih)

theorem smallCover (g : Range n w a b) (v : 4≤ w) (F : ℕ) :
    low n F a b⊆(Finset.Icc n (n+w)).biUnion fun r => cut r (n/F) := by
  intro m k
  obtain ⟨t,l⟩ := mem_filter.mp k
  obtain ⟨r,i,_⟩ := mem_filter.mp t
  obtain ⟨p,q⟩ := mem_Ioc.mp r
  have j : n≤ m.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using (g.start.trans p.le))
  have x := q.trans (RunNikkoshirane.endBound g v).1
  have u : m.sqrt≤ n+w := by
    by_contra! h
    have y : (n+w+1)^2≤ m := by simpa only [sq] using Nat.le_sqrt.mp h
    nlinarith only [x,y,Nat.zero_le n,Nat.zero_le w,Nat.zero_le (w^2)]
  exact mem_biUnion.mpr ⟨m.sqrt,mem_Icc.mpr ⟨j,u⟩,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by rw [sq];exact Nat.sqrt_le _,Nat.lt_succ_sqrt' _⟩,i⟩,l⟩⟩

theorem row (p : 0<F) :
    ∀ᶠ n : ℕ in atTop,∀r : ℕ,n≤ r →
      (F:ℝ)*total (cut r (n/F))*(log n)^2≤15001 := by
  have f : 0<(F:ℝ) := by positivity
  filter_upwards [eventually_forall_ge_atTop.mpr (RunNakakoshiki.scaledCut (show 0<1/(F:ℝ) by positivity)),
    eventually_gt_atTop 0] with n h y r t
  have q := h r t (n/F) ((Nat.div_le_self _ _).trans t)
  have j := log_le_log (Nat.cast_pos.mpr y) ((Nat.cast_le (α:=ℝ)).mpr t)
  have k : 0≤ total (cut r (n/F)) := sum_nonneg fun _ _ => by unfold unit;positivity
  have e : (F:ℝ)*(n/F:ℕ)≤ r := by exact_mod_cast (Nat.mul_div_le n F).trans t
  have u : 0<(r:ℝ) := Nat.cast_pos.mpr (y.trans_le t)
  have w : 15000*((n/F:ℕ):ℝ)/r≤15000/(F:ℝ) := by
    rw [div_le_div_iff₀ u f]
    linarith only [e]
  have z : total (cut r (n/F))*(log n)^2≤15001/(F:ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg n) j 2) k)
    apply le_trans q
    linarith only [w,show 1/(F:ℝ)+15000/F=15001/F by ring]
  linarith only [(le_div_iff₀ f).mp z]

#print axioms unionBound
#print axioms smallCover
#print axioms row
end LocalLegendre.RunHiuchigatake
