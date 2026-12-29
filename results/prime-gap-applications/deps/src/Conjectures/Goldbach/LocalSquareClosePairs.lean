module
public import Conjectures.Goldbach.LocalSquareRichIntervals

@[expose] public section
namespace LocalGoldbach.SquareClosePairs
open Finset Filter SquareRichIntervals

/-- Each pair is counted once with distinct, increasing summands. -/
def representations (n m H : ℕ) : Finset (ℕ × ℕ) :=
  ((primes n ×ˢ primes n).filter (fun pq =>
    pq.1 < pq.2 ∧ pq.1+pq.2 = 2*m ∧ pq.2-pq.1 < H))

noncomputable def densityDenom (N : ℕ) := ⌈logBound N⌉₊

def centers (n r H : ℕ) : Finset ℕ :=
  (Ioo (n^2) ((n+1)^2)).filter (fun m => r ≤ (representations n m H).card)

private theorem count_one_bin {A : Finset ℕ} {n l H r T : ℕ} (hn : 2 ≤ n)
    (hA : A ⊆ primes n) (hbox : A ⊆ Ico l (l+H))
    (hT : 4 ≤ T) (hsize : 8*(H*r) ≤ T*T) :
    A.card ≤ T+4*((Ico l (l+H)) ∩ centers n r H).card := by
  let pairs := (A ×ˢ A).filter (fun u => u.1 < u.2)
  let mid (u : ℕ × ℕ) := (u.1+u.2)/2
  let G := Ico l (l+H) ∩ centers n r H
  let fiber (m : ℕ) := pairs.filter (fun u => mid u = m)
  have props (u : ℕ × ℕ) (hu : u ∈ pairs) :
      u.1 ∈ A ∧ u.2 ∈ A ∧ u.1 < u.2 ∧ u.1+u.2 = 2*mid u := by
    obtain ⟨hu',ho⟩ := mem_filter.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hu'
    obtain ⟨hp,hp',_⟩ := mem_primes.mp (hA ha)
    obtain ⟨hq,hq',_⟩ := mem_primes.mp (hA hb)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    have := hp.eq_two_or_odd.resolve_left (by omega)
    have := hq.eq_two_or_odd.resolve_left (by omega)
    exact ⟨ha,hb,ho,by dsimp [mid]; omega⟩
  have hmap u (hu : u ∈ pairs) : mid u ∈ Ico l (l+H) := by
    obtain ⟨hp,hq,_,he⟩ := props u hu
    have := mem_Ico.mp (hbox hp)
    have := mem_Ico.mp (hbox hq)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hf (m : ℕ) : (fiber m).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro u hu
      exact (props u (mem_filter.mp hu).1).1
    · intro u hu v hv h
      obtain ⟨hu',hum⟩ := mem_filter.mp hu
      obtain ⟨hv',hvm⟩ := mem_filter.mp hv
      have := (props u hu').2.2.2
      have := (props v hv').2.2.2
      exact Prod.ext h (by omega)
  have hs (m : ℕ) (hm : r ≤ (fiber m).card) (hpos : 0 < (fiber m).card) : m ∈ G := by
    have hh (u : ℕ × ℕ) (hu : u ∈ fiber m) : u ∈ representations n m H := by
      obtain ⟨h',he⟩ := mem_filter.mp hu
      obtain ⟨ha,hb,ho,hadd⟩ := props u h'
      have := mem_Ico.mp (hbox ha)
      have := mem_Ico.mp (hbox hb)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hA ha,hA hb⟩,ho,by omega,by omega⟩
    obtain ⟨u,hu⟩ := card_pos.mp hpos
    obtain ⟨h',he⟩ := mem_filter.mp hu
    have hu' := hmap _ h'
    obtain ⟨ha,hb,_,hadd⟩ := props _ h'
    have := (mem_primes.mp (hA ha)).2
    have := (mem_primes.mp (hA hb)).2
    exact mem_inter.mpr ⟨he ▸ hu',mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      hm.trans (card_le_card fun u hu => hh u hu)⟩⟩
  have hcount : A.card.choose 2 ≤ H*r+G.card*A.card := by
    calc
      _ = pairs.card := (card_product_filter_lt (s := A)).symm
      _ = ∑ m ∈ Ico l (l+H), (fiber m).card := card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ m ∈ Ico l (l+H), (r + if m ∈ centers n r H then A.card else 0) := by
        apply sum_le_sum
        intro m hm
        split_ifs with hc
        · have := hf m; omega
        · by_contra! h
          exact hc (mem_inter.mp (hs m (by omega) (by omega))).2
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [G,filter_mem_eq_inter,Nat.card_Ico]
  by_cases hsmall : A.card ≤ T
  · omega
  have hk := Nat.mul_self_le_mul_self (le_of_lt (lt_of_not_ge hsmall))
  have heven := Nat.choose_two_right A.card
  have he : A.card*(A.card-1) + A.card = A.card*A.card := by
    conv_rhs => arg 2; rw [show A.card = (A.card-1)+1 by omega]
    ring
  by_contra! hc
  change T+4*G.card < A.card at hc
  have hx := Nat.mul_le_mul_right A.card (show 4*G.card+4 ≤ A.card by omega)
  have hround : A.card*(A.card-1) ≤ 2*(A.card.choose 2)+1 := by omega
  nlinarith

/-- Counting the successful midpoints, without choosing a single winning bin. -/
theorem many_centers {n N K r : ℕ} (hn : 2 ≤ n) (hN : n < 2*N)
    (hK : 0 < K) (hr : 0 < r) (hdense : N ≤ (primes n).card*K)
    (hfit : 2048*r*K^2 ≤ N) :
    (primes n).card ≤ 8*(centers n r (2048*r*K^2)).card := by
  let H := 2048*r*K^2
  let T := 128*r*K
  let B := 4*N/H+1
  let bin (p : ℕ) := (p-n^2)/H
  have hH : 0 < H := by dsimp [H]; positivity
  have hb (p : ℕ) (hp : n^2 < p ∧ p < (n+1)^2) : bin p ∈ range B := by
    rw [show (n+1)^2=n^2+2*n+1 by ring] at hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p-n^2 ≤ 4*N)))
  have hin (p b : ℕ) (hp : n^2 < p) :
      bin p = b ↔ p ∈ Ico (n^2+b*H) (n^2+b*H+H) := by
    have hlo := Nat.div_mul_le_self (p-n^2) H
    have h : p-n^2 < (p-n^2)/H*H+H := Nat.lt_div_mul_add hH
    unfold bin
    rw [mem_Ico]
    constructor
    · intro he; rw [he] at hlo h; omega
    · rintro ⟨hl,hu⟩
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,one_mul]; omega
  let A (b : ℕ) := (primes n).filter (fun p => bin p = b)
  let G := centers n r H
  have hT : 4 ≤ T := by dsimp [T]; nlinarith [Nat.mul_pos hr hK]
  have hsize : 8*(H*r) ≤ T*T := by dsimp [H,T]; nlinarith [sq_nonneg (r*K : ℤ)]
  have hone (b : ℕ) : (A b).card ≤ T + 4*(G.filter (fun m => bin m = b)).card := by
    let l := n^2+b*H
    have h := count_one_bin (A := A b) (r := r) hn (filter_subset _ _)
      (l := l) (H := H) (fun p hp => (hin _ _ (mem_primes.mp (mem_filter.mp hp).1).2.1).mp
        (mem_filter.mp hp).2) hT hsize
    apply h.trans
    gcongr
    intro m hm
    obtain ⟨hl,hg⟩ := mem_inter.mp hm
    exact mem_filter.mpr ⟨hg,(hin _ _ (mem_Ioo.mp (mem_filter.mp hg).1).1).mpr hl⟩
  have hsum := Finset.sum_le_sum (s := range B) (fun b _ => hone b)
  have heA : (primes n).card = ∑ b ∈ range B, (A b).card :=
    card_eq_sum_card_fiberwise fun p hp => hb p (mem_primes.mp hp).2
  have heG : G.card = ∑ b ∈ range B, (G.filter (fun m => bin m=b)).card :=
    card_eq_sum_card_fiberwise fun p hp => hb p (mem_Ioo.mp (mem_filter.mp hp).1)
  rw [← heA,sum_add_distrib,sum_const,card_range,nsmul_eq_mul, ← mul_sum, ← heG] at hsum
  have hBH : B*H ≤ 5*N := by
    have := Nat.div_mul_le_self (4*N) H
    dsimp [B]; rw [Nat.add_mul,one_mul]; change H ≤ N at hfit; omega
  have h16 : 16*(B*T*K) = B*H := by dsimp [T,H]; ring
  by_contra! hc
  change 8*G.card < (primes n).card at hc
  have h := Nat.mul_le_mul_right K hsum
  have hg := Nat.mul_lt_mul_of_pos_right hc hK
  rw [Nat.add_mul] at h
  nlinarith

/-- Any exception to the midpoint lower bound must already be a sparse left half-window.
This permits a count of exceptional square indices to pass through the finite argument. -/
theorem exceptions_le_sparse_half_windows {N K r : ℕ} (hN : 2 ≤ N) (hK : 0 < K) (hr : 0 < r)
    (hfit : 2048*r*K^2 ≤ N) :
    ((range N).filter (fun j => 8*K*(centers (N+j) r (2048*r*K^2)).card < N)).card ≤
      ((range N).filter (fun j =>
        (((Ioc ((N+j)^2) ((N+j)^2+(N+j))).filter Nat.Prime).card)*K < N)).card := by
  apply card_le_card
  intro j hj
  obtain ⟨hmem,hbad⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hmem,?_⟩
  have hj := mem_range.mp hmem
  let n := N+j
  have hsub : ((Ioc (n^2) (n^2+n)).filter Nat.Prime) ⊆ primes n := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    exact mem_primes.mpr ⟨hpr,hl,by nlinarith⟩
  by_contra! hd
  have hprime := hd.trans (Nat.mul_le_mul_right K (card_le_card hsub))
  have hc := many_centers (by dsimp [n]; omega : 2 ≤ n) (by dsimp [n]; omega : n < 2*N)
    hK hr hprime hfit
  have hbound : N ≤ 8*K*(centers n r (2048*r*K^2)).card :=
    (hprime.trans (Nat.mul_le_mul_right K hc)).trans_eq (by ring)
  exact (not_lt_of_ge hbound) hbad

theorem rich_prime_count {N j : ℕ} (hj : j ∈ rich N) :
    N ≤ (primes (N+j)).card * densityDenom N := by
  obtain ⟨hm,hweight⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hm
  have hc := hweight.trans (mass_le_count (by omega : N+j < 2*N))
  have hh : (N:ℝ) ≤ (primes (N+j)).card * (densityDenom N:ℝ) :=
    hc.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  exact_mod_cast hh

noncomputable def bandCenters (N r H : ℕ) :=
  (rich N).biUnion (fun j => centers (N+j) r H)

theorem bandCenters_card (N r H : ℕ) : (bandCenters N r H).card =
    ∑ j ∈ rich N, (centers (N+j) r H).card := by
  apply card_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro m hi hj
  have hi' := mem_Ioo.mp (mem_filter.mp hi).1
  have hj' := mem_Ioo.mp (mem_filter.mp hj).1
  rcases lt_or_gt_of_ne hij with h | h
  · have := Nat.pow_le_pow_left (by omega : N+i+1 ≤ N+j) 2; omega
  · have := Nat.pow_le_pow_left (by omega : N+j+1 ≤ N+i) 2; omega

theorem band_mass_le (N : ℕ) : ∑ j ∈ range N, mass (N+j) ≤
    (N:ℝ)^2 + ∑ j ∈ rich N, mass (N+j) := by
  classical
  calc
    _ ≤ ∑ j ∈ range N, ((N:ℝ) + if (N:ℝ) ≤ mass (N+j) then mass (N+j) else 0) := by
      apply sum_le_sum; intro j _
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) N]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [rich,pow_two]

theorem rich_mass_le_centers {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r)
    (hfit : 2048*r*(densityDenom N)^2 ≤ N) :
    ∑ j ∈ rich N, mass (N+j) ≤ (bandCenters N r (2048*r*(densityDenom N)^2)).card *
      (8*(densityDenom N:ℝ)) := by
  let K := densityDenom N
  let H := 2048*r*K^2
  have hh (j : ℕ) (hj : j ∈ rich N) :
      mass (N+j) ≤ (centers (N+j) r H).card * (8*(K:ℝ)) := by
    have hmem := mem_range.mp (mem_filter.mp hj).1
    have hd := rich_prime_count hj
    have hK : 0 < K := by
      by_contra! he
      change N ≤ (primes (N+j)).card*K at hd
      simp [Nat.eq_zero_of_le_zero he] at hd; omega
    have hcnt := many_centers (by omega : 2 ≤ N+j) (by omega : N+j < 2*N) hK hr hd hfit
    have hcnt' : ((primes (N+j)).card:ℝ) ≤ 8*((centers (N+j) r H).card:ℝ) := by exact_mod_cast hcnt
    have hm := (mass_le_count (by omega : N+j < 2*N)).trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil (logBound N)) (by positivity))
    change mass (N+j) ≤ (primes (N+j)).card * (K:ℝ) at hm
    calc
      _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_right hcnt' (by positivity))
      _ = _ := by ring
  have he := sum_le_sum hh
  rw [← sum_mul, ← Nat.cast_sum, ← bandCenters_card] at he
  exact he

/-- Distinct targets across disjoint squares. The bound holds simultaneously
for every multiplicity that fits the scale. -/
theorem eventual_band_bound : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r →
    2048*r*(densityDenom N)^2 ≤ N →
    N^2 ≤ 8*densityDenom N*(bandCenters N r (2048*r*(densityDenom N)^2)).card := by
  filter_upwards [eventual_mass_sum,eventually_ge_atTop 2] with N hmass hN
  intro r hr hfit
  have he := rich_mass_le_centers hN hr hfit
  have ht := band_mass_le N
  have ha : (N:ℝ)^2 ≤ (bandCenters N r (2048*r*(densityDenom N)^2)).card *
      (8*(densityDenom N:ℝ)) := by linarith
  rw [mul_comm] at ha
  exact_mod_cast ha

/-- A growing, unbounded choice of multiplicity is admissible at every large scale. -/
theorem eventually_logarithmic_multiplicity :
    ∀ᶠ N : ℕ in atTop, let K := densityDenom N
      0 < K ∧ 2048*K*K^2 ≤ N ∧ N^2 ≤ 8*K*(bandCenters N K (2048*K*K^2)).card := by
  have hsl := ((Real.isLittleO_pow_log_id_atTop (n:=3)).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show (0:ℝ) < 1/256000 by norm_num)
  filter_upwards [hsl,eventual_band_bound,eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hs hb hN hlog
  let K := densityDenom N
  change 1 ≤ Real.log (N:ℝ) at hlog
  change ‖Real.log (N:ℝ)^3‖ ≤ 1/256000 * ‖(N:ℝ)‖ at hs
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _),Real.norm_of_nonneg (by positivity)] at hs
  have hl : logBound N = 2*(Real.log 2+Real.log N) := by
    unfold logBound
    push_cast
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hk₀ : 0 < K := Nat.ceil_pos.mpr (by rw [hl]; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)])
  have hc : (K:ℝ) ≤ 5*Real.log N := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ logBound N by rw [hl]; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)])
    change (K:ℝ) < _ at hc
    rw [hl] at hc
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hN : (2:ℝ) ≤ N)]
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ K) hc 3
  have hfit : 2048*K*K^2 ≤ N := by
    exact_mod_cast (show 2048*(K:ℝ)*(K:ℝ)^2 ≤ N by nlinarith)
  exact ⟨hk₀,hfit,hb K hk₀ hfit⟩

#print axioms exceptions_le_sparse_half_windows
#print axioms many_centers
#print axioms eventual_band_bound
#print axioms eventually_logarithmic_multiplicity
end LocalGoldbach.SquareClosePairs
