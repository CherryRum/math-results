import Conjectures.Goldbach.LocalLegendreRunHarvestResult
import GuthMaynard.MeanValueProof
import GuthMaynard.Statements
import GuthMaynard.LargeValuesLocalization

/-! The matrix obstruction is unconditional. The last two results assume the
large-values inequality. The row and spike tests are separate sufficient conditions. The upstream Theorem 1.1 proof is not imported. -/

noncomputable section
open Filter Finset
open scoped Classical
open RiemannZeta.GuthMaynard
namespace LocalLegendre.RunHarvest
open RunFifth (Failure missing)
open RunLoop (Level)
set_option maxHeartbeats 700000

def Spread (P : ℕ) (J : Finset ℕ) : Prop :=
  ∀ (U : Finset ℕ) (r : ℕ) (D : ℝ), U ⊆ J → 1 ≤ D →
    (∀ j ∈ U, r ≤ j ∧ (j:ℝ) ≤ r + D) →
    (U.card:ℝ) * (P:ℝ)^(12/25:ℝ) ≤ 120 * (D+P)

theorem amplitude_sq (P : ℕ) (p : 0 < P) :
    amplitude P ^ 2 = (P:ℝ)^(12/25:ℝ) * P := by
  have x : 0 < (P:ℝ) := by positivity
  unfold amplitude
  rw [← Real.rpow_natCast, ← Real.rpow_mul x.le]
  conv_rhs => rhs; rw [← Real.rpow_one (P:ℝ)]
  rw [← Real.rpow_add x]
  norm_num

theorem local_count {P : ℕ} {J : Finset ℕ} {a : ℕ → ℂ} {D : ℝ} (p : 0 < P)
    (b : ∀ n, ‖a n‖ ≤ 1) (h : ∀ j ∈ J, amplitude P ≤ ‖sumAt P a j‖)
    (d : 1 ≤ D) (g : ∀ j ∈ J, (j:ℝ) ≤ D) :
    (J.card:ℝ) * (P:ℝ)^(12/25:ℝ) ≤ 120 * (D+P) := by
  have x : 0 < (P:ℝ) := by positivity
  have r : InBaseInterval D (times J) := by
    intro t u
    obtain ⟨j,m,rfl⟩ := mem_image.mp u
    exact ⟨Nat.cast_nonneg _,g j m⟩
  have energy := montgomery_mean_value_estimate P D (times J) a p d (spacing J) r
  have upper : ∑ n ∈ Ioc P (2*P), ‖a n‖^2 ≤ (P:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun n _ => ?_)).trans_eq ?_
    · exact (pow_le_pow_left₀ (norm_nonneg _) (b n) 2).trans_eq (one_pow _)
    · rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,show 2*P-P=P by omega]
  have lower : ∑ _t ∈ times J, amplitude P ^ 2 ≤ ∑ t ∈ times J, ‖sumAt P a t‖^2 := by
    refine sum_le_sum fun t m => ?_
    obtain ⟨j,s,rfl⟩ := mem_image.mp m
    exact pow_le_pow_left₀ (by unfold amplitude; positivity) (h j s) 2
  rw [sum_const,nsmul_eq_mul,length,amplitude_sq P p,← mul_assoc] at lower
  have k : 3 * (2 + 2 * (5 * Real.pi + 1)) ≤ 120 := by linarith [Real.pi_lt_d2]
  have y := zero_lt_one.trans_le d
  apply le_of_mul_le_mul_right _ x
  exact (lower.trans energy).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right k (by positivity)) upper (by positivity) (by positivity))

theorem spread {P : ℕ} {J : Finset ℕ} {a : ℕ → ℂ} (p : 0 < P)
    (b : ∀ n, ‖a n‖ ≤ 1) (h : ∀ j ∈ J, amplitude P ≤ ‖sumAt P a j‖) :
    Spread P J := by
  intro U r D s d g
  let k := fun j : ℕ => j-r
  have inj : Set.InjOn k U := by
    intro i u j v e
    have := (g i u).1
    have := (g j v).1
    unfold k at e
    omega
  have l : ∀ j ∈ U.image k, (j:ℝ) ≤ D := by
    intro j t
    obtain ⟨i,v,rfl⟩ := mem_image.mp t
    rw [show k i = i-r from rfl,Nat.cast_sub (g i v).1]
    linarith [(g i v).2]
  have m : ∀ j ∈ U.image k, amplitude P ≤ ‖sumAt P (twist a r) j‖ := by
    intro j t
    obtain ⟨i,v,rfl⟩ := mem_image.mp t
    rw [shift,show r + k i = i from Nat.add_sub_of_le (g i v).1]
    exact h i (s v)
  have q := local_count p (bounded b r) m d l
  rw [card_image_of_injOn inj] at q
  exact q

theorem unit_cell {P : ℕ} {J : Finset ℕ} (p : 0 < P) (s : Spread P J)
    (U : Finset ℕ) (r : ℕ) (u : U ⊆ J) (g : ∀ j ∈ U, r ≤ j ∧ j ≤ r+P) :
    (U.card:ℝ) ≤ 240 * (P:ℝ)^(13/25:ℝ) := by
  have x : 0 < (P:ℝ) := by positivity
  have b := s U r P u (by exact_mod_cast (show 1 ≤ P from p))
    (fun j m => ⟨(g j m).1, by exact_mod_cast (g j m).2⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P:ℝ)^(12/25:ℝ))
  apply b.trans_eq
  rw [mul_assoc 240,← Real.rpow_add x, show (13/25:ℝ)+12/25=1 by norm_num,Real.rpow_one]
  ring

theorem global_count {P : ℕ} {J : Finset ℕ} (p : 0 < P) (s : Spread P J)
    (d : ∀ j ∈ J, (j:ℝ) ≤ span P) : (J.card:ℝ) ≤ 240 * (P:ℝ)^(18/25:ℝ) := by
  have x : 0 < (P:ℝ) := by positivity
  have v : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P from p)
  have e : (P:ℝ) ≤ span P := by
    simpa only [span,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le v (show (1:ℝ) ≤ 6/5 by norm_num)
  have b := s J 0 (span P) Subset.rfl (v.trans e)
    (fun j m => ⟨Nat.zero_le _,by simpa using d j m⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P:ℝ)^(12/25:ℝ))
  rw [mul_assoc 240,← Real.rpow_add x, show (18/25:ℝ)+12/25=6/5 by norm_num]
  change _ ≤ 240 * span P
  linarith only [b,e]

theorem many_cells {P : ℕ} {J : Finset ℕ} (p : 0 < P) (s : Spread P J)
    (u : size P ≤ 3 * J.card) :
    (P:ℝ)^(4/25:ℝ) < 720 * ((J.image fun j => j/P).card:ℝ) := by
  let f : ℕ → ℕ := fun j => j/P
  let B := J.image f
  have row (r : ℕ) :
      ((J.filter fun j => f j = r).card:ℝ) ≤ 240 * (P:ℝ)^(13/25:ℝ) := by
    apply unit_cell p s _ (r*P) (filter_subset ..)
    intro j m
    have t : j/P = r := (mem_filter.mp m).2
    rw [← t]
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    have a := Nat.mod_add_div j P
    rw [mul_comm P] at a
    have b := Nat.mod_lt j p
    omega
  have cut := card_eq_sum_card_fiberwise (f:=f) (s:=J) (t:=B)
    (fun _ m => mem_image_of_mem f m)
  have total := sum_le_sum (s:=B) (fun i _ => row i)
  rw [← Nat.cast_sum,← cut,sum_const,nsmul_eq_mul] at total
  have z : limit P < 3 * (J.card:ℝ) := (size_gt P).trans_le (by exact_mod_cast u)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (P:ℝ)^(13/25:ℝ))
  rw [← Real.rpow_add (by positivity : 0 < (P:ℝ)),show (4/25:ℝ)+13/25=17/25 by norm_num]
  change limit P < 720 * (B.card:ℝ) * (P:ℝ)^(13/25:ℝ)
  linarith only [z,total]

theorem mean_bound {P : ℕ} (p : 0 < P) (h : Fixed P) :
    (P:ℝ)^(29/25:ℝ) < 120 * (span P + P) := by
  obtain ⟨a,J,b,d,m,v⟩ := h
  have x : 0 < (P:ℝ) := by positivity
  have e : 1 ≤ span P :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ P by omega)) (by norm_num)
  have u := local_count p b v e d
  rw [m] at u
  have t := (mul_lt_mul_of_pos_right (size_gt P) (show 0 < (P:ℝ)^(12/25:ℝ) by positivity)).trans_le u
  rw [limit,← Real.rpow_add x, show (17/25:ℝ)+12/25=29/25 by norm_num] at t
  exact t

def scales (P : ℕ) : Finset ℕ := {(5*P+5)/6, P, (10*P+8)/9}

def Persistent (P Q : ℕ) (w : GMSmoothCutoff) (X : Finset ℝ) : Prop :=
  ∀ Y ⊆ X, (Y.card:ℝ) * (P:ℝ)^(12/25:ℝ) ≤ 18 * gmMatrixOperatorNorm w Q Y ^ 2

theorem persistent {P Q : ℕ} {w : GMSmoothCutoff} {X : Finset ℝ} {c : ℕ → ℂ}
    (p : 30 ≤ P) (q : Q ∈ scales P)
    (b : ∀ n ∈ dyadicInterval Q, ‖c n‖ ≤ 1)
    (v : ∀ t ∈ X, amplitude P / 3 ≤ ‖gmSmoothDirichletPoly w Q c t‖) :
    Persistent P Q w X := by
  intro Y u
  have e : 0 < amplitude P / 3 := by unfold amplitude; positivity
  have z := gm_largeValues_card_le_operatorNorm w Q Y c (amplitude P / 3) e b
    (fun t r => v t (u r))
  have q' : (Q:ℝ) ≤ 2*P := by
    simp only [scales,mem_insert,mem_singleton] at q
    exact_mod_cast (show Q ≤ 2*P by omega)
  have t := ((le_div_iff₀ (sq_pos_of_pos e)).mp z).trans
    (mul_le_mul_of_nonneg_right q' (sq_nonneg _))
  rw [div_pow,amplitude_sq P (by omega)] at t
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P:ℝ))
  linarith only [t]

theorem threshold {P Q : ℕ} {X : Finset ℝ} {w : GMSmoothCutoff}
    (p : 30 ≤ P) (y : size P ≤ 3*X.card) (a : Persistent P Q w X) :
    (P:ℝ)^(29/25:ℝ) < 54 * gmMatrixOperatorNorm w Q X ^ 2 := by
  have x : 0 < (P:ℝ) := by positivity
  have s : limit P < 3*(X.card:ℝ) :=
    (size_gt P).trans_le (by exact_mod_cast y)
  have b := mul_lt_mul_of_pos_right s (by positivity : 0 < (P:ℝ)^(12/25:ℝ))
  rw [limit,← Real.rpow_add x,show (17/25:ℝ)+12/25=29/25 by norm_num] at b
  linarith only [b,a X Subset.rfl]

def boxes (P : ℕ) (X : Finset ℝ) :=
  X.image (fun t : ℝ => ⌊t⌋₊ / P)

theorem coverage {P : ℕ} {J : Finset ℕ} {X : Finset ℝ}
    (p : 30 ≤ P) (s : Spread P J) (u : X ⊆ times J) (g : size P ≤ 3 * X.card) :
    (P:ℝ)^(4/25:ℝ) < 720 * ((boxes P X).card:ℝ) := by
  let U := J.filter fun j : ℕ => (j:ℝ) ∈ X
  have f : X ⊆ times U := by
    intro t m
    obtain ⟨j,i,rfl⟩ := mem_image.mp (u m)
    exact mem_image_of_mem (fun n : ℕ => (n:ℝ)) (show j ∈ U from mem_filter.mpr ⟨i,m⟩)
  have h := card_le_card f
  rw [length] at h
  have v : Spread P U := fun V r D t => s V r D (t.trans (filter_subset ..))
  have r := many_cells (by omega : 0 < P) v (g.trans (Nat.mul_le_mul_left 3 h))
  apply r.trans_le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k m
  obtain ⟨j,i,rfl⟩ := mem_image.mp m
  exact mem_image.mpr ⟨(j:ℝ),(mem_filter.mp i).2,by rw [Nat.floor_natCast]⟩

theorem diameter {P : ℕ} {J : Finset ℕ} {X : Finset ℝ}
    (p : 30 ≤ P) (s : Spread P J) (u : X ⊆ times J) (g : size P ≤ 3*X.card)
    (r : ℕ) (D : ℝ) (d : 1 ≤ D) (cover : ∀ t ∈ X, r ≤ t ∧ t ≤ r+D) :
    (P:ℝ)^(29/25:ℝ) < 360 * (D+P) := by
  let U := J.filter fun j : ℕ => (j:ℝ) ∈ X
  have f : X ⊆ times U := by
    intro t m
    obtain ⟨j,i,rfl⟩ := mem_image.mp (u m)
    exact mem_image_of_mem (fun n : ℕ => (n:ℝ)) (show j ∈ U from mem_filter.mpr ⟨i,m⟩)
  have h := card_le_card f
  rw [length] at h
  have z := s U r D (filter_subset ..) d (by
    intro j i
    have b := cover j (mem_filter.mp i).2
    exact ⟨by exact_mod_cast b.1,b.2⟩)
  have t : limit P < 3*(U.card:ℝ) :=
    (size_gt P).trans_le (by exact_mod_cast g.trans (Nat.mul_le_mul_left 3 h))
  have x : 0 < (P:ℝ) := by positivity
  have b := mul_lt_mul_of_pos_right t (by positivity : 0 < (P:ℝ)^(12/25:ℝ))
  rw [limit,← Real.rpow_add x,show (17/25:ℝ)+12/25=29/25 by norm_num] at b
  linarith only [b,z]

def Spike (P : ℕ) (w : GMSmoothCutoff) :=
  ∃ (J : Finset ℕ) (X : Finset ℝ) (Q : ℕ),
    J.card = size P ∧ (∀ j ∈ J, (j:ℝ) ≤ span P) ∧ Spread P J ∧
    X ⊆ times J ∧ size P ≤ 3 * X.card ∧ Q ∈ scales P ∧ Persistent P Q w X ∧
    (P:ℝ)^(4/25:ℝ) < 720 * ((boxes P X).card:ℝ) ∧
    (∀ (r : ℕ) (D : ℝ), 1 ≤ D → (∀ t ∈ X, r ≤ t ∧ t ≤ r+D) →
      (P:ℝ)^(29/25:ℝ) < 360 * (D+P)) ∧
    (P:ℝ)^(29/25:ℝ) < 54 * gmMatrixOperatorNorm w Q X ^ 2

theorem matrix {P : ℕ} (p : 30 ≤ P) (h : Fixed P) (w : GMSmoothCutoff) : Spike P w := by
  obtain ⟨a,J,b,d,m,v⟩ := h
  have large : ∀ t ∈ times J, amplitude P ≤ ‖sourceDirichletPoly P (conjugateCoeffs a) t‖ := by
    intro t u
    obtain ⟨j,k,rfl⟩ := mem_image.mp u
    rw [norm_sourceDirichletPoly_conjugateCoeffs]
    exact v j k
  have e : 0 < amplitude P := by unfold amplitude; positivity
  obtain ⟨X,Q,c,u,g,bands,cap,fit,_⟩ := source_large_values_localize_to_matrix w p
    (conjugateCoeffs a) (times J) (amplitude P) e (fun n _ => by
      rw [norm_conjugateCoeffs]; exact b n) large
  rw [length,m] at g
  have q : Q ∈ scales P := by
    simp only [scales,mem_insert,mem_singleton]
    rcases bands with h|h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have t := persistent p q cap fit
  have f := spread (by omega : 0 < P) b v
  exact ⟨J,X,Q,m,d,f,u,g,q,t,coverage p f u g,diameter p f u g,threshold p g t⟩

theorem spectral :
    ∀ᶠ N : ℕ in atTop, Failure N →
      ∃ P : ℕ, Level N P ∧ ∀ w : GMSmoothCutoff, Spike P w := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [obstruction,t.eventually (uniform (eventually_ge_atTop (30:ℕ)))] with N f g r
  obtain ⟨P,s,b⟩ := f r
  exact ⟨P,s,matrix (g P s) b⟩

theorem witness :
    ∀ᶠ N : ℕ in atTop, Failure N →
      ∃ (P : ℕ) (w : GMSmoothCutoff), Level N P ∧ Spike P w := by
  obtain ⟨w⟩ := exists_gmSmoothCutoff
  filter_upwards [spectral] with N g r
  obtain ⟨P,s,h⟩ := g r
  exact ⟨P,w,s,h w⟩

theorem no_spikes (w : GMSmoothCutoff) (h : ∀ᶠ P : ℕ in atTop, ¬Spike P w) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) := by
  apply short_block
  filter_upwards [h,eventually_ge_atTop (30:ℕ)] with P r p a using r (matrix p a w)

def RowTest (P : ℕ) (w : GMSmoothCutoff) : Prop :=
  ∀ (J : Finset ℕ) (X : Finset ℝ) (Q : ℕ),
    J.card = size P → (∀ j ∈ J, (j:ℝ) ≤ span P) → Spread P J →
    X ⊆ times J → size P ≤ 3 * X.card → Q ∈ scales P →
    (P:ℝ)^(4/25:ℝ) < 720 * ((boxes P X).card:ℝ) →
    (∀ (r : ℕ) (D : ℝ), 1 ≤ D → (∀ t ∈ X, r ≤ t ∧ t ≤ r+D) →
      (P:ℝ)^(29/25:ℝ) < 360 * (D+P)) →
    (P:ℝ)^(29/25:ℝ) < 54 * gmMatrixOperatorNorm w Q X ^ 2 →
    ∃ Y ⊆ X, 18 * gmMatrixOperatorNorm w Q Y ^ 2 < (Y.card:ℝ) * (P:ℝ)^(12/25:ℝ)

theorem row_test (h : ∀ᶠ P : ℕ in atTop, ∃ w : GMSmoothCutoff, RowTest P w) :
    ∀ᶠ P : ℕ in atTop, ¬Fixed P := by
  filter_upwards [h,eventually_ge_atTop (30:ℕ)] with P g p f
  obtain ⟨w,v⟩ := g
  obtain ⟨J,X,Q,j,d,s,t,m,q,a,k,l,z⟩ := matrix p f w
  obtain ⟨Y,u,r⟩ := v J X Q j d s t m q k l z
  exact not_le.mpr r (a Y u)

theorem from_rows (h : ∀ᶠ P : ℕ in atTop, ∃ w : GMSmoothCutoff, RowTest P w) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) :=
  short_block (row_test h)

theorem interface (h : GuthMaynardLargeValues) : Estimate :=
  guthMaynardLargeValues_neg h (3/100:ℝ) (by norm_num)

theorem from_large_values (h : GuthMaynardLargeValues) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) :=
  from_estimate (interface h)

#print axioms amplitude_sq
#print axioms local_count
#print axioms spread
#print axioms unit_cell
#print axioms global_count
#print axioms many_cells
#print axioms mean_bound
#print axioms persistent
#print axioms coverage
#print axioms diameter
#print axioms threshold
#print axioms matrix
#print axioms spectral
#print axioms witness
#print axioms no_spikes
#print axioms row_test
#print axioms from_rows
#print axioms interface
#print axioms from_large_values
end LocalLegendre.RunHarvest
