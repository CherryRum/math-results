import Conjectures.Goldbach.LocalLegendreSquarefreeThree

/-! Count two- and three-prime products whose two largest factors
lie in a prescribed coordinatewise increasing relation. -/
noncomputable section
open Finset Real Filter Classical
namespace LocalLegendre.FactorTracks
open IntervalSieve AnalyticNumberTheory.PrimeDistribution

/-- Distinct points of a track are strictly ordered in both coordinates. -/
def Track (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {q r v w}, R q r → R v w →
    (q=v ∧ r=w) ∨ (q<v ∧ r<w) ∨ (v<q ∧ w<r)

def hit (R : ℕ → ℕ → Prop) (m : ℕ) : Prop :=
  ∃ k q r : ℕ, (k=1 ∨ k.Prime) ∧ k≤q ∧ q≤r ∧ q.Prime ∧ r.Prime ∧
    R q r ∧ m=k*q*r

private theorem separated {n k q r v w : ℕ} (kp : 1≤k)
    (low : n^2<k*q*r) (qv : q<v) (rw' : r<w) : k*q*r+2*n<k*v*w := by
  have am := four_mul_le_sq_add (k*q) (k*r)
  have more := Nat.mul_le_mul_left (4*k*q*r) kp
  have square : (2*n)^2<(k*q+k*r)^2 := by nlinarith only [low,am,more]
  have side : 2*n<k*q+k*r := by
    by_contra! small
    exact square.not_ge (Nat.pow_le_pow_left small 2)
  have step := Nat.mul_le_mul (Nat.mul_le_mul_left k qv) rw'
  nlinarith only [step,side,kp]

theorem one_in_interval {R : ℕ → ℕ → Prop} (chain : Track R)
    {n a h k q r v w : ℕ} (kp : 1≤k) (lo : n^2≤a) (len : h≤2*n)
    (first : R q r) (second : R v w) (row : k*q*r∈interval a h) (row' : k*v*w∈interval a h) :
    q=v ∧ r=w := by
  obtain ⟨l₁,r₁⟩ := mem_Ioc.mp row
  obtain ⟨l₂,r₂⟩ := mem_Ioc.mp row'
  rcases chain first second with same|up|down
  · exact same
  · have step := separated kp (lo.trans_lt l₁) up.1 up.2
    omega
  · have step := separated kp (lo.trans_lt l₂) down.1 down.2
    omega

theorem one_per_cofactor {R : ℕ → ℕ → Prop} (chain : Track R)
    {n k q r v w : ℕ} (kp : 1≤k) (first : R q r) (second : R v w)
    (row : k*q*r∈Ioo (n^2) ((n+1)^2)) (row' : k*v*w∈Ioo (n^2) ((n+1)^2)) :
    q=v ∧ r=w := by
  have transfer {m : ℕ} (hm : m∈Ioo (n^2) ((n+1)^2)) : m∈interval (n^2) (2*n) := by
    obtain ⟨low,high⟩ := mem_Ioo.mp hm
    exact mem_Ioc.mpr ⟨low,by nlinarith only [high]⟩
  exact one_in_interval chain kp le_rfl le_rfl first second (transfer row) (transfer row')

def limit (n : ℕ) := ((n:ℝ)+1)^(2/3:ℝ)

theorem small_cofactor {n k q r m : ℕ} (qm : k≤q) (rm : q≤r)
    (val : m=k*q*r) (row : m<(n+1)^2) : k≤⌊limit n⌋₊ := by
  have cube : k^3≤m := val ▸ (show k^3≤k*q*r by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul_left k qm) (qm.trans rm))
  have x : 0≤(n:ℝ)+1 := by positivity
  have root : (limit n)^3=((n:ℝ)+1)^2 := by
    unfold limit; rw [←Real.rpow_mul_natCast x]; norm_num
  apply Nat.le_floor
  by_contra! lt
  have pos : 0≤limit n := Real.rpow_nonneg x _
  have bound := pow_lt_pow_left₀ lt pos (by decide : 3≠0)
  rw [root] at bound
  exact (not_lt_of_ge (Nat.cast_le.mpr (cube.trans row.le) : ((k^3:ℕ):ℝ)≤((n+1)^2:ℕ))) (by exact_mod_cast bound)

theorem track_cap {R : ℕ → ℕ → Prop} (chain : Track R) {n : ℕ} (S : Finset ℕ)
    (sub : S⊆Ioo (n^2) ((n+1)^2)) :
    (S.filter (hit R)).card≤1+⌊limit n⌋₊.primeCounting := by
  classical
  let K := insert 1 (Nat.primesLE ⌊limit n⌋₊)
  let points (k : ℕ) := S.filter (fun m => ∃ q r : ℕ, R q r ∧ m=k*q*r)
  have cover : S.filter (hit R)⊆K.biUnion points := by
    intro m hm
    obtain ⟨mem,k,q,r,tag,kq,qr,_,_,rel,val⟩ := mem_filter.mp hm
    have small := small_cofactor kq qr val (mem_Ioo.mp (sub mem)).2
    have km : k∈K := by
      rcases tag with eqn|prime
      · exact mem_insert.mpr (Or.inl eqn)
      · exact mem_insert.mpr (Or.inr (Nat.mem_primesLE.mpr ⟨small,prime⟩))
    exact mem_biUnion.mpr ⟨k,km,mem_filter.mpr ⟨mem,q,r,rel,val⟩⟩
  have one (k : ℕ) (hk : k∈K) : (points k).card≤1 := by
    have kp : 1≤k := by
      rcases mem_insert.mp hk with eqn|pm
      · omega
      · exact (Nat.mem_primesLE.mp pm).2.pos
    apply card_le_one.mpr
    intro m hm v hv
    obtain ⟨mS,q,r,rel,eqn⟩ := mem_filter.mp hm
    obtain ⟨vS,s,t,rel',eqn'⟩ := mem_filter.mp hv
    obtain ⟨eq₁,eq₂⟩ := one_per_cofactor chain kp rel rel' (eqn ▸ sub mS) (eqn' ▸ sub vS)
    rw [eqn,eqn',eq₁,eq₂]
  calc _ ≤ (K.biUnion points).card := card_le_card cover
       _ ≤ ∑k∈K,(points k).card := card_biUnion_le
       _ ≤ ∑_k∈K,1 := sum_le_sum one
       _ = 1+⌊limit n⌋₊.primeCounting := by
         have notmem : 1∉⌊limit n⌋₊.primesLE := fun hm => Nat.not_prime_one (Nat.mem_primesLE.mp hm).2
         rw [sum_const,nsmul_eq_mul,mul_one,show K.card=_ from card_insert_of_notMem notmem,
           Nat.primesLE_card_eq_primeCounting,add_comm]; simp

def bad {ι : Type*} (F : Finset ι) (R : ι → ℕ → ℕ → Prop) (m : ℕ) := ∃i∈F,hit (R i) m

theorem family_cap {ι : Type*} {F : Finset ι} {R : ι → ℕ → ℕ → Prop}
    (chains : ∀i∈F,Track (R i)) {n : ℕ} (S : Finset ℕ) (sub : S⊆Ioo (n^2) ((n+1)^2)) :
    (S.filter (bad F R)).card≤F.card*(1+⌊limit n⌋₊.primeCounting) := by
  classical
  have covered : S.filter (bad F R)⊆F.biUnion (fun i => S.filter (hit (R i))) := by
    intro m hm
    obtain ⟨row,i,mem,rel⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨i,mem,mem_filter.mpr ⟨row,rel⟩⟩
  calc _ ≤ _ := card_le_card covered
       _ ≤ ∑i∈F,(S.filter (hit (R i))).card := card_biUnion_le
       _ ≤ ∑_i∈F,(1+⌊limit n⌋₊.primeCounting) := sum_le_sum fun i hi => track_cap (chains i hi) S sub
       _ = _ := by simp

/-- A fixed affine determinant with positive coefficients gives a track,
including denominators larger than one and negative intercepts. -/
theorem affine {a b : ℕ} (ap : 0<a) (bp : 0<b) (t : ℤ) :
    Track (fun q r => (b:ℤ)*r-(a:ℤ)*q=t) := by
  intro q r v w first second
  have same : (b:ℤ)*(r-w)=(a:ℤ)*(q-v) := by linarith only [first,second]
  rcases lt_trichotomy q v with lt|eqn|gt
  · right; left; refine ⟨lt,?_⟩
    by_contra! opposite
    have less : (q:ℤ)<v := by exact_mod_cast lt
    have ge : (w:ℤ)≤r := by exact_mod_cast opposite
    linarith only [mul_neg_of_pos_of_neg (show (0:ℤ)<a by exact_mod_cast ap) (sub_neg.mpr less),
      mul_nonneg (Int.natCast_nonneg b) (sub_nonneg.mpr ge),same]
  · left; refine ⟨eqn,?_⟩
    rw [eqn,sub_self,mul_zero,mul_eq_zero] at same
    have := same.resolve_left (by exact_mod_cast bp.ne')
    exact_mod_cast sub_eq_zero.mp this
  · right; right; refine ⟨gt,?_⟩
    by_contra! opposite
    have less : (v:ℤ)<q := by exact_mod_cast gt
    have ge : (r:ℤ)≤w := by exact_mod_cast opposite
    linarith only [mul_pos (show (0:ℤ)<a by exact_mod_cast ap) (sub_pos.mpr less),
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) (sub_nonpos.mpr ge),same]

end LocalLegendre.FactorTracks
