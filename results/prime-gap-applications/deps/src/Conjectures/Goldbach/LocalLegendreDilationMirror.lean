import Conjectures.Goldbach.LocalLegendreDilationWidth

/-! Align the midpoint with a modulus. Every weight depending on the gcd
then cancels exactly against its reflection in the first sine mode. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

private theorem gcd_mirror {a k W r : ℕ} (hr : r≤k) (align : W ∣ 2*a+k) :
    (a+r).gcd W=(a+(k-r)).gcd W := by
  have eqn : (a+r)+(a+(k-r))=2*a+k := by omega
  have both {x y : ℕ} (h : x+y=2*a+k) : x.gcd W ∣ y.gcd W := by
    have total : x.gcd W ∣ x+y := h ▸ (Nat.gcd_dvd_right x W).trans align
    exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left x W)).mpr total) (Nat.gcd_dvd_right x W)
  exact Nat.dvd_antisymm (both eqn) (both (by omega))

theorem gcd_weight_zero {a k W : ℕ} (kp : 0 < k) (align : W ∣ 2*a+k) (f : ℕ → ℝ) :
    ∑i∈range k, f ((a+(i+1)).gcd W)*sin (theta (i+1) k)=0 := by
  let F (i : ℕ) := f ((a+(i+1)).gcd W)*sin (theta (i+1) k)
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have last : theta k k=2*Real.pi := by unfold theta; field_simp
  have tail : F (k-1)=0 := by dsimp [F]; rw [show k-1+1=k by omega,last,sin_two_pi,mul_zero]
  have opposite (i : ℕ) (hi : i∈range (k-1)) : F (k-1-1-i)= -F i := by
    have ri := mem_range.mp hi
    have rpos : i+1≤k := by omega
    have idx : k-1-1-i+1=k-(i+1) := by omega
    have eqn : theta (k-(i+1)) k=2*Real.pi-theta (i+1) k := by
      unfold theta; rw [Nat.cast_sub rpos]; field_simp
    dsimp only [F]; rw [idx,←gcd_mirror rpos align,eqn,sin_sub,sin_two_pi,cos_two_pi]
    ring
  have reflect := sum_range_reflect F (k-1)
  rw [sum_congr rfl opposite,sum_neg_distrib] at reflect
  change (∑i∈range k,F i)=0
  calc _ = (∑i∈range (k-1),F i)+F (k-1) := by
           conv_lhs => rw [show k=(k-1)+1 by omega]
           exact sum_range_succ ..
       _ = 0 := by linarith only [reflect,tail]

def compositeSine (a k W : ℕ) : ℝ :=
  ∑i∈range k, if (a+(i+1)).Coprime W ∧ ¬(a+(i+1)).Prime then sin (theta (i+1) k) else 0

theorem prime_eq_composite {a k W : ℕ} (wp : 0 < W) (wa : W≤a) (kp : 0 < k)
    (align : W ∣ 2*a+k) : sine a k=compositeSine a k W := by
  have bal := gcd_weight_zero kp align (fun g => if g=1 then 1 else 0)
  have eqn : compositeSine a k W-sine a k =
      ∑i∈range k,(if (a+(i+1)).gcd W=1 then (1:ℝ) else 0)*sin (theta (i+1) k) := by
    rw [compositeSine,sine,←sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases pr : (a+(i+1)).Prime
    · have cop := pr.coprime_iff_not_dvd.mpr (show ¬a+(i+1) ∣ W from fun dv => by have := Nat.le_of_dvd wp dv; omega)
      simp [pr,show (a+(i+1)).gcd W=1 from cop]
    · by_cases cop : (a+(i+1)).Coprime W
      · simp [pr,cop]
      · simp [pr,cop]
  linarith only [eqn,bal]

#print axioms gcd_weight_zero
#print axioms prime_eq_composite
def bins (N : ℕ) := ⌈4096*log (N:ℝ)⌉₊

def gridExponent (m B W : ℕ) := Nat.log 2 (m/(B*W))
def gridStep (m B W : ℕ) := W*2^(gridExponent m B W)
def gridWidth (a m B W : ℕ) := m-((2*a+m)%gridStep m B W)

/-- Round a width down while requiring a prescribed reflection modulus.
At a fixed exponent all possible widths occupy one residue class modulo Q. -/
theorem grid_spec {a m B W : ℕ} (bp : 2≤B) (wp : 0 < W) (room : B*W ≤ m) :
    let Q := gridStep m B W
    let k := gridWidth a m B W
    Q ∣ 2*a+k ∧ k ≤ m ∧ m-k<Q ∧ B*Q ≤ m ∧ m<2*B*Q := by
  let e := Nat.log 2 (m/(B*W))
  let Q := W*2^e
  have bw : 0<B*W := by positivity
  have pos : 0< m/(B*W) := (Nat.le_div_iff_mul_le bw).mpr (by simpa using room)
  have lo := (Nat.le_div_iff_mul_le bw).mp (Nat.pow_log_le_self 2 pos.ne')
  have high := (Nat.div_lt_iff_lt_mul bw).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (m/(B*W)))
  have qpos : 0<Q := by unfold Q; positivity
  have low : B*Q ≤ m := by simpa [Q,e,mul_comm,mul_left_comm,mul_assoc] using lo
  have up : m<2*B*Q := by simpa [Q,e,pow_succ,mul_comm,mul_left_comm,mul_assoc] using high
  have qm : Q ≤ m := (Nat.le_mul_of_pos_left Q (by omega : 0<B)).trans low
  let r := (2*a+m)%Q
  have rem : r<Q := Nat.mod_lt _ qpos
  have div := Nat.mod_add_div (2*a+m) Q
  change r+Q*((2*a+m)/Q)=2*a+m at div
  change Q ∣ 2*a+(m-r) ∧ m-r≤ m ∧ m-(m-r)<Q ∧ _ ∧ _
  refine ⟨?_,by omega,by omega,low,up⟩
  exact ⟨(2*a+m)/Q,by change 2*a+(m-r)=Q*((2*a+m)/Q); omega⟩

theorem aligned_grid {a m B W : ℕ} (bp : 2≤B) (wp : 0 < W) (room : B*W ≤ m) :
    ∃ e k : ℕ, let Q := W*2^e
               Q ∣ 2*a+k ∧ k ≤ m ∧ m-k<Q ∧ B*Q ≤ m ∧ m<2*B*Q :=
  ⟨gridExponent m B W,gridWidth a m B W,grid_spec bp wp room⟩

theorem empty_forces_composite_grid : ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
    ∀ W : ℕ, 0 < W → bins N*W≤2*N →
      ∃ e k : ℕ, let Q := W*2^e
                 N≤k ∧ k<terminal N ∧ Q ∣ 2*N^2+k ∧ Q ≤ terminal N ∧ k<2*bins N*Q ∧
                 (k:ℝ)/(128*(log N)^2)<compositeSine (N^2) k W := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [empty_forces_first_sine,(tendsto_log_atTop.comp nt).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N forced lg hn empty W wp room
  obtain ⟨m,hm,sig⟩ := forced empty
  obtain ⟨mn,mh⟩ := mem_Ico.mp hm
  have cap := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ)≤bins N at cap
  change 1≤log (N:ℝ) at lg
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤(bins N:ℝ) by linarith only [cap,lg])
  obtain ⟨e,k,dv,fit,near,low,up⟩ := aligned_grid (a:=N^2) b2 wp (room.trans mn)
  let Q := W*2^e
  change Q ∣ _ at dv
  change m-k<Q at near
  change bins N*Q ≤ m at low
  have qpos : 0<Q := by unfold Q; positivity
  have twice := (Nat.mul_le_mul_right Q b2).trans low
  have nk : N≤k := by omega
  have wr := Nat.mul_le_mul_right W b2
  have wa : W ≤ N^2 := by nlinarith only [room,wr,Nat.le_self_pow (by decide : 2≠0) N]
  have close : (m:ℝ)-k ≤ m/(4096*log N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have near' := Nat.cast_le (α:=ℝ) |>.mpr near.le
    rw [Nat.cast_sub fit] at near'
    have low' : (bins N:ℝ)*Q ≤ m := by exact_mod_cast low
    have v := mul_le_mul near' cap (by positivity) (by positivity)
    linarith only [v,low']
  have s := nearby_survives hn (by omega) (by omega) fit close sig
  rw [prime_eq_composite wp wa (by omega) ((dvd_mul_right W (2^e)).trans dv)] at s
  exact ⟨e,k,nk,by omega,dv,by omega,lt_of_le_of_lt fit up,s⟩

#print axioms aligned_grid
#print axioms empty_forces_composite_grid

end LocalLegendre.BlockTrace.HalfHaar.Dilation
