import Conjectures.Goldbach.LocalLegendreDilationFactorCount

/-! Separate the remaining sine signal according to the exact number of
distinct prime factors. The class can vary with the square. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def fewTransform (N : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑m∈Ico (2*N) (terminal N),
    slope m*fewSine N (sampleWidth N m) (w (sampleWidth N m))

theorem factor_grid_error : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    |distinctTransform N w-fewTransform N w| ≤ 1/(128*log N) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [terminal_square,endpoint_profile,fixed_modulus_fits (by decide : 0<1),
    (tendsto_log_atTop.comp nt).eventually_ge_atTop 4,eventually_ge_atTop (2:ℕ)] with N sqr prof room lg hn w
  change 4≤log (N:ℝ) at lg
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  have bl := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ) ≤ bins N at bl
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤bins N by linarith only [bl,lg])
  let g (m : ℕ) :=
    let k := sampleWidth N m
    |distinctCompositeSine (N^2) k (w k)-fewSine N k (w k)|
  have cap (m : ℕ) (hm : m∈Ico (2*N) (terminal N)) : g m≤1/(1024*(log N)^2)*m := by
    obtain ⟨mn,mh⟩ := mem_Ico.mp hm
    let k := sampleWidth N m
    let Q := gridStep m (bins N) 1
    obtain ⟨_,fit,near,low,_⟩ := grid_spec (a:=N^2) b2 (by decide : 0<1) (room.trans mn)
    change k ≤ m at fit
    change m-k<Q at near
    change bins N*Q ≤ m at low
    have q2 := (Nat.mul_le_mul_right Q b2).trans low
    have b := few_error hn lg (by omega : N≤k) (fit.trans (mh.le.trans sqr)) (w k)
    exact b.trans ((div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr fit) (by positivity)).trans_eq (by ring))
  have total := weighted_cap g (by omega : 0 < 2*N) prof.1 (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left prof.2.2.1 (show 0≤2*Real.pi*(1/(1024*(log (N:ℝ))^2)) by positivity)
  have cutoff : 2*Real.pi*(1/(1024*(log (N:ℝ))^2))*log N≤1/(128*log N) := by field_simp; linarith only [pi_lt_four]
  apply le_trans _ (total.trans (wid.trans cutoff))
  rw [distinctTransform,fewTransform,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl; intro m _
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]

theorem few_density : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) →
    11/(128*log N) ≤ Real.pi/N*rowPrimes N+fewTransform N w := by
  filter_upwards [distinct_density,factor_grid_error] with N den diff w allowed
  have err := (abs_le.mp (diff w)).2
  linarith only [den w allowed,err,show 3/(32*log (N:ℝ))-1/(128*log N)=11/(128*log N) by ring]

theorem few_implies_many : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) →
    fewTransform N w ≤ 1/(16*log N) → 3*(N:ℝ)/(128*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [few_density,eventually_ge_atTop (2:ℕ)] with N den hn w allowed cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 3/(128*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den w allowed,cap,show 11/(128*log (N:ℝ))-1/(16*log N)=3/(128*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v; linarith only [v]

def classSine (N k W j : ℕ) : ℝ :=
  ∑i∈range k,if (N^2+i+1).Coprime W ∧ Squarefree (N^2+i+1) ∧ ¬(N^2+i+1).Prime ∧
      (N^2+i+1).primeFactors.card=j then sin (theta (i+1) k) else 0

def classTransform (N : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ∑m∈Ico (2*N) (terminal N),
    slope m*classSine N (sampleWidth N m) (w (sampleWidth N m)) j

private theorem composite_two {n : ℕ} (np : 1<n) (sf : Squarefree n) (comp : ¬n.Prime) :
    2≤n.primeFactors.card := by
  by_contra! h
  have small := card_le_one.mp (show n.primeFactors.card≤1 by omega)
  let p := n.minFac
  have pr := Nat.minFac_prime np.ne'
  have mem : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd n,by omega⟩
  have singleton : n.primeFactors={p} := by
    ext d; simp only [mem_singleton]; exact ⟨fun hd => small d hd p mem,fun eqn => eqn ▸ mem⟩
  have v := Nat.prod_primeFactors_of_squarefree sf
  rw [singleton,prod_singleton] at v
  exact comp (v ▸ pr)

theorem split_classes {N : ℕ} (np : 0<N) (w : ℕ → ℕ) :
    fewTransform N w=∑j∈Ico 2 (factorCut N),classTransform N w j := by
  have window (k W : ℕ) : fewSine N k W=∑j∈Ico 2 (factorCut N),classSine N k W j := by
    unfold fewSine classSine; rw [sum_comm]; apply sum_congr rfl; intro i _
    let n := N^2+i+1
    let f := n.primeFactors.card
    by_cases keep : n.Coprime W ∧ Squarefree n ∧ ¬n.Prime
    · obtain ⟨cop,sf,co⟩ := keep
      have pos : 1<n := by dsimp [n]; nlinarith only [np,Nat.le_self_pow (by decide : 2≠0) N]
      have low : 2≤f := composite_two pos sf co
      change (if n.Coprime W ∧ Squarefree n ∧ ¬n.Prime ∧ f<factorCut N then _ else _)=
        ∑j∈Ico 2 (factorCut N),if n.Coprime W ∧ Squarefree n ∧ ¬n.Prime ∧ f=j then _ else _
      have kill (b : Prop) : (n.Coprime W ∧ Squarefree n ∧ ¬n.Prime ∧ b) ↔ b := ⟨fun h => h.2.2.2,fun h => ⟨cop,sf,co,h⟩⟩
      simp only [kill]
      simp [sum_ite_eq,mem_Ico,low]
    · have a (b : Prop) : ¬(n.Coprime W ∧ Squarefree n ∧ ¬n.Prime ∧ b) := fun h => keep ⟨h.1,h.2.1,h.2.2.1⟩
      simp only [←show n=N^2+i+1 from rfl, a,ite_false,sum_const_zero]
  unfold fewTransform classTransform; rw [sum_comm]
  apply sum_congr rfl; intro m _; rw [window,mul_sum]

theorem empty_forces_factor_class : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) → rowPrimes N=0 →
    ∃j∈Ico 2 (factorCut N), 11/(128*log N) ≤ ((factorCut N-2:ℕ):ℝ)*classTransform N w j := by
  filter_upwards [few_density,eventually_ge_atTop (2:ℕ)] with N den hn w allowed empty
  have np : 0<N := by omega
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have lower := den w allowed
  rw [empty,Nat.cast_zero,mul_zero,zero_add,split_classes np w] at lower
  let S := Ico 2 (factorCut N)
  have ne : S.Nonempty := by
    by_contra! no
    have e : S=∅ := no
    change _≤∑j∈S,classTransform N w j at lower
    rw [e,sum_empty] at lower
    exact (not_le_of_gt (by positivity : (0:ℝ)<11/(128*log N))) lower
  obtain ⟨j,hj,top⟩ := S.exists_max_image (classTransform N w) ne
  have sum := sum_le_sum (fun r (hr : r∈S) => top r hr)
  rw [sum_const,nsmul_eq_mul] at sum
  exact ⟨j,hj,lower.trans (by simpa [S] using sum)⟩

#print axioms few_implies_many
#print axioms empty_forces_factor_class
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
