import Conjectures.Goldbach.LocalLegendreTentRoute

/-! Uniformly many primes in each small tile of the outer tent. Choosing
many tiles permits a unit constant in the full-width jump test. -/
noncomputable section
open Real Filter Finset Asymptotics
namespace LocalLegendre.BlockTrace.HalfHaar
open AnalyticNumberTheory.PrimeDistribution

private theorem tile_sum (a q l : ℕ) :
    (shortCount a (l*q):ℝ) = ∑s∈range l,(shortCount (a+s*q) q:ℝ) := by
  induction l with
  | zero => simp [shortCount,IntervalSieve.interval]
  | succ l ih => rw [Nat.succ_mul,←join,Nat.cast_add,ih,sum_range_succ]

private theorem pi_count (a h : ℕ) :
    primePi ((a:ℝ)+h)-primePi a=(shortCount a h:ℝ) := by
  have v : shortCount a h=(a+h).primeCounting-a.primeCounting := FactorCensus.strip_card ..
  rw [←Nat.cast_add,primePi_natCast,primePi_natCast,v,Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right ..))]

private theorem outer_density {N H : ℕ} {L : ℝ} (hn : 2 ≤ N) (lbig : 1000 ≤ log (N:ℝ))
    (lp : 1 ≤ L) (wp : ((N:ℝ)^2)^(3/5:ℝ)=N*L) (large : 32*(N:ℝ)*L ≤ H)
    (small : 16*H ≤ N^2)
    (pnt : ∀y : ℝ, (N:ℝ)^2 ≤ y →
      (9/10)*(y^(3/5:ℝ)/log y) ≤ primePi (y+y^(3/5:ℝ))-primePi y) :
    (5/16)/(log N) ≤ density (N^2) H ∧
      (5/16)*(H:ℝ)/log N ≤ shortCount (N^2+H) H := by
  let P := (N:ℝ)*L
  let q := ⌈(9/8)*P⌉₊
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lg := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have n8 : 8 ≤ (N:ℝ) := by linarith only [lbig,log_le_sub_one_of_pos np]
  have p8 : 8 ≤ P := by dsimp [P]; nlinarith only [n8,mul_le_mul_of_nonneg_left lp np.le]
  have qlo : (9/8)*P ≤ q := Nat.le_ceil _
  have qhi : (q:ℝ) ≤ (5/4)*P := by
    have rem := Nat.ceil_lt_add_one (show 0 ≤ (9/8)*P by linarith only [p8])
    change (q:ℝ)<_ at rem; linarith only [rem,p8]
  have qpos : 0<q := by exact_mod_cast (show (0:ℝ)<q by linarith only [qlo,p8])
  have Hpos : 0<(H:ℝ) := by change 32*(N:ℝ)*L ≤ H at large; dsimp [P] at p8; nlinarith only [large,p8]
  have ycap := Nat.cast_le (α:=ℝ) |>.mpr small
  push_cast at ycap
  have lower (a : ℕ) (lo : N^2 ≤ a) (hi : a ≤ N^2+2*H) :
      (q:ℝ)/(3*log N) ≤ shortCount a q := by
    have yl : (N:ℝ)^2 ≤ a := by exact_mod_cast lo
    have yh : (a:ℝ) ≤ (9/8)*(N:ℝ)^2 := by
      have v : (a:ℝ) ≤ (N:ℝ)^2+2*H := by exact_mod_cast hi
      linarith only [v,ycap]
    have yp : 0<(a:ℝ) := (sq_pos_of_pos np).trans_le yl
    have ylgt : 1<(a:ℝ) := by nlinarith only [yl,n8]
    have grow := log_le_log yp (show (a:ℝ) ≤ 2*(N:ℝ)^2 by linarith only [yh,sq_nonneg (N:ℝ)])
    rw [log_mul (by norm_num) (by positivity : (N:ℝ)^2≠0),log_pow] at grow
    norm_num only [Nat.cast_ofNat] at grow
    have logcap : log a ≤ (21/10)*log N := by linarith only [grow,lbig,log_two_lt_d9]
    have powlo := rpow_le_rpow (sq_nonneg _) yl (by norm_num : (0:ℝ) ≤ 3/5)
    rw [wp] at powlo
    have powhi := rpow_le_rpow yp.le yh (by norm_num : (0:ℝ) ≤ 3/5)
    rw [mul_rpow (by norm_num) (sq_nonneg _),wp] at powhi
    have fac : (9/8:ℝ)^(3/5:ℝ) ≤ 9/8 := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 9/8) (by norm_num : (3/5:ℝ) ≤ 1)
    have enough : (a:ℝ)^(3/5:ℝ) ≤ q := powhi.trans ((mul_le_mul_of_nonneg_right fac (by dsimp [P] at p8; linarith : 0 ≤ (N:ℝ)*L)).trans qlo)
    have prime := (pnt a yl).trans (sub_le_sub_right (primePi_mono (add_le_add_right enough _)) _)
    rw [pi_count] at prime
    apply (div_le_iff₀ (by positivity)).mpr
    have mul := (div_le_iff₀ (log_pos ylgt)).mp (show (9/10)*(a:ℝ)^(3/5:ℝ)/log a ≤ shortCount a q by
      rwa [mul_div_assoc])
    change P ≤ _ at powlo
    nlinarith only [mul,qhi,powlo,mul_le_mul_of_nonneg_left logcap (Nat.cast_nonneg (α:=ℝ) (shortCount a q)),p8]
  let m := H/q
  have fit : m*q ≤ H := Nat.div_mul_le_self ..
  have loss := Nat.mod_add_div H q
  have remain := Nat.mod_lt H qpos
  have many : (15/16)*(H:ℝ) ≤ (m:ℝ)*q := by
    have v : H ≤ m*q+q := by dsimp [m]; rw [Nat.mul_comm] at loss; omega
    have vr : (H:ℝ) ≤ (m:ℝ)*q+q := by exact_mod_cast v
    change 32*(N:ℝ)*L ≤ H at large
    dsimp [P] at qhi p8
    nlinarith only [vr,qhi,large,p8]
  have row (i : ℕ) (hi : i≤H) : (5/16)*(H:ℝ)/log N ≤ shortCount (N^2+i) H := by
    have each (s : ℕ) (hs : s∈range m) : (q:ℝ)/(3*log N) ≤ shortCount ((N^2+i)+s*q) q := by
      have sq := Nat.mul_le_mul_right q (Nat.le_of_lt (mem_range.mp hs))
      apply lower _ (by omega) (by omega)
    have sum := sum_le_sum each
    rw [←tile_sum] at sum
    simp only [sum_const,card_range,nsmul_eq_mul] at sum
    have sub := Nat.cast_le (α:=ℝ) |>.mpr (count_contained (a:=N^2+i) le_rfl (Nat.add_le_add_left fit _))
    apply le_trans _ (sum.trans sub)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ lg (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right many lg.le]
  refine ⟨?_, row H le_rfl⟩
  have total := sum_le_sum (s:=range H) (fun i hi => row i (mem_range.mp hi).le)
  simp only [sum_const,card_range,nsmul_eq_mul] at total
  unfold density
  apply (le_div_iff₀ (by positivity)).mpr
  exact (by ring : (5/16:ℝ)/log N*H^2=(H:ℝ)*((5/16)*H/log N)).trans_le total

def outerDepth (N : ℕ) := Nat.clog 2 (32*⌈(N:ℝ)^(1/5:ℝ)⌉₊)

/-- Geometry and prime density at the same explicit final dyadic width. -/
theorem outer_profile_with_interval : ∀ᶠ N : ℕ in atTop,
    let d := outerDepth N
    (d:ℝ)<(3/10)*log N ∧ (span N d:ℝ)≤128*(N:ℝ)^(1/5:ℝ)*N ∧
      (5/16)/(log N) ≤ density (N^2) (span N d) ∧
      (5/16)*(span N d:ℝ)/log N ≤ shortCount (N^2+span N d) (span N d) := by
  have pnt := huxley_primePi_shortInterval (by norm_num : (7/12:ℝ)<3/5) (by norm_num : (3/5:ℝ)<1)
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (rpow_pos_of_pos (by linarith) _).ne' (log_pos hx).ne')).mp pnt
  have uniform : ∀ᶠ x : ℝ in atTop, (9/10)*(x^(3/5:ℝ)/log x) ≤ primePi (x+x^(3/5:ℝ))-primePi x := by
    filter_upwards [ratio.eventually_const_lt (by norm_num : (9/10:ℝ)<1),eventually_gt_atTop (1:ℝ)] with x v hx
    exact ((lt_div_iff₀ (div_pos (rpow_pos_of_pos (by linarith) _) (log_pos hx))).mp v).le
  obtain ⟨B,lim⟩ := eventually_atTop.mp uniform
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have square := (tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp natTop
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/5)).comp natTop
  filter_upwards [square.eventually_ge_atTop B,(tendsto_log_atTop.comp natTop).eventually_ge_atTop 1024,
    grows.eventually_ge_atTop 2048,eventually_ge_atTop (2:ℕ)] with N big lbig large hn
  let L := (N:ℝ)^(1/5:ℝ)
  let m := 32*⌈L⌉₊
  let d := Nat.clog 2 m
  let H := span N d
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast hn)
  have l1 : 1 ≤ L := one_le_rpow n1 (by norm_num)
  have cm := Nat.le_ceil L
  have rm := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
  have mp : 1 < m := by
    have : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.mpr (by linarith)
    dsimp [m]; omega
  have lo : m ≤ 2^d := Nat.le_pow_clog (by decide) _
  have pred : 2^(d-1) < m := Nat.pow_pred_clog_lt_self 2 mp
  have dn : 0 < d := by
    by_contra! z
    have v : d=0 := by omega
    rw [v,pow_zero] at lo
    omega
  have up : 2^d ≤ 2*m := by rw [show d=(d-1)+1 by omega,pow_succ]; omega
  have dl : 32*L ≤ (2:ℝ)^d := by
    have v : 32*(⌈L⌉₊:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast lo
    linarith only [cm,v]
  have du : (2:ℝ)^d ≤ 128*L := by
    have v : (2:ℝ)^d ≤ 2*(32*(⌈L⌉₊:ℝ)) := by exact_mod_cast up
    linarith only [rm,v,l1]
  have size : (H:ℝ)=(2:ℝ)^d*N := by simp [H,span]
  have hl : 32*(N:ℝ)*L ≤ H := by rw [size]; nlinarith only [mul_le_mul_of_nonneg_right dl np.le]
  have hu : (H:ℝ) ≤ 128*L*N := by rw [size]; exact mul_le_mul_of_nonneg_right du np.le
  have idn : L*(N:ℝ)^(4/5:ℝ)=N := by
    dsimp [L]; rw [←rpow_add np]; norm_num
  have hs : 16*H ≤ N^2 := by
    change 2048 ≤ (N:ℝ)^(4/5:ℝ) at large
    have bound : 2048*L ≤ (N:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ L),idn]
    exact_mod_cast (show 16*(H:ℝ) ≤ (N:ℝ)^2 by nlinarith only [hu,mul_le_mul_of_nonneg_right bound np.le])
  have power : ((N:ℝ)^2)^(3/5:ℝ)=N*L := by
    rw [←rpow_natCast_mul np.le]
    rw [show ((2:ℕ):ℝ)*(3/5)=1+1/5 by norm_num,rpow_add np,rpow_one]
  have source := outer_density hn (by change 1024 ≤ log (N:ℝ) at lbig; linarith only [lbig]) l1 power hl hs
    (fun y hy => lim y (by change B ≤ (N:ℝ)^2 at big; linarith only [big,hy]))
  have lg := log_le_log (by positivity : 0<(2:ℝ)^d) du
  rw [log_pow,log_mul (by norm_num) (by linarith : L≠0),show (128:ℝ)=2^7 by norm_num,log_pow] at lg
  change 1024 ≤ log (N:ℝ) at lbig
  rw [show log L=(1/5)*log N from log_rpow np _] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have short : (d:ℝ)<(3/10)*log N := by
    nlinarith only [lg,log_two_lt_d9,log_two_gt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) d),lbig]
  exact ⟨short,hu,source⟩

theorem outer_profile : ∀ᶠ N : ℕ in atTop,
    let d := outerDepth N
    (d:ℝ)<(3/10)*log N ∧ (span N d:ℝ)≤128*(N:ℝ)^(1/5:ℝ)*N ∧
      (5/16)/(log N) ≤ density (N^2) (span N d) := by
  filter_upwards [outer_profile_with_interval] with N h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- Uniform signed averages on one full dyadic width. The constant in
front of h^2/log^2 N is one and the largest width is 128 N^(6/5). -/
theorem empty_forces_unit_root :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃j : ℕ, (span N j:ℝ) ≤ 128*(N:ℝ)^(1/5:ℝ)*N ∧
        (span N j:ℝ)^2/(log N)^2 < rootScore (N^2) (span N j) := by
  filter_upwards [outer_profile,eventually_ge_atTop (2:ℕ)] with N profile hn
  obtain ⟨short,hu,source⟩ := profile
  intro empty
  let d := outerDepth N
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have room : (d:ℝ)*(1/(log N)^2)<(5/16)/log N := by
    rw [mul_one_div]; apply (div_lt_div_iff₀ (by positivity) lp).mpr
    nlinarith only [mul_lt_mul_of_pos_right short lp,sq_pos_of_pos lp]
  obtain ⟨j,hj,gap⟩ := forced_root (by omega : 0<N) empty (room.trans_le source)
  have reach : span N j ≤ span N d := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide) hj.le)
  refine ⟨j,(Nat.cast_le.mpr reach).trans hu,?_⟩
  convert gap using 1 <;> ring

#print axioms empty_forces_unit_root
end LocalLegendre.BlockTrace.HalfHaar
