import Conjectures.Goldbach.LocalLegendreFactorTracks

noncomputable section
open Finset Real Classical
namespace LocalLegendre.RotatedFactors
open FactorTracks IntervalSieve

abbrev Pair := ℕ × ℕ
def gap (v : Pair) := v.2-v.1
def total (v : Pair) := v.1+v.2

def points (a h k : ℕ) (D : ℝ) :=
  (((range (a+h+1)) ×ˢ (range (a+h+1))).filter fun v : Pair =>
    v.1≤v.2 ∧ (gap v:ℝ)≤D ∧ k*v.1*v.2∈interval a h)

private theorem spec {a h k : ℕ} {D : ℝ} {v : Pair} (H : v∈points a h k D) :
    v.1≤v.2 ∧ (gap v:ℝ)≤D ∧ a<k*v.1*v.2 ∧ k*v.1*v.2≤a+h := by
  obtain ⟨ord,bd,mem⟩ := (mem_filter.mp H).2
  exact ⟨ord,bd,mem_Ioc.mp mem⟩

private theorem rotation {v : Pair} (ord : v.1≤v.2) :
    (total v:ℝ)^2=4*(v.1:ℝ)*v.2+(gap v:ℝ)^2 := by
  simp only [total,gap,Nat.cast_add,Nat.cast_sub ord]
  ring

private theorem spread_card {S : Finset ℕ} {L : ℝ} (lp : 0≤L)
    (span : ∀i∈S,∀j∈S,(i:ℝ)-j≤L) : (S.card:ℝ)≤1+L := by
  by_cases non : S.Nonempty
  · let m := S.min' non
    have sub : S⊆Icc m (m+⌊L⌋₊) := by
      intro i hi
      have lo : m ≤ i := min'_le _ _ hi
      have bd := span i hi m (min'_mem _ _)
      have cut := Nat.le_floor (show ((i-m:ℕ):ℝ)≤L by simpa [Nat.cast_sub lo] using bd)
      exact mem_Icc.mpr ⟨lo,by omega⟩
    have c : S.card≤⌊L⌋₊+1 := (card_le_card sub).trans_eq (by simp [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr c).trans (by push_cast; linarith only [Nat.floor_le lp])
  · rw [not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero]; linarith

private theorem gap_injective {n a h k : ℕ} {D : ℝ} (kp : 1≤k)
    (lo : n^2≤a) (len : h≤2*n) : Set.InjOn gap (points a h k D) := by
  intro v hv w hw eqn
  obtain ⟨vo,_,vl,vu⟩ := spec hv
  obtain ⟨wo,_,wl,wu⟩ := spec hw
  have relation (u : Pair) (ord : u.1≤u.2) : (u.2:ℤ)-u.1=(gap u:ℕ) := by
    simp only [gap,Int.natCast_sub ord]
  have track : Track (fun q r => (1:ℤ)*r-1*q=(gap v:ℕ)) := @affine 1 1 (by decide) (by decide) (gap v:ℕ)
  have first : (1:ℤ)*v.2-1*v.1=(gap v:ℕ) := by simpa using relation v vo
  have second : (1:ℤ)*w.2-1*w.1=(gap v:ℕ) := by simpa [eqn] using relation w wo
  have rr := one_in_interval (a:=a) track kp lo len first second (mem_Ioc.mpr ⟨vl,vu⟩) (mem_Ioc.mpr ⟨wl,wu⟩)
  exact Prod.ext rr.1 rr.2

private theorem sum_span {n a h k : ℕ} {D : ℝ} (np : 0<n) (kp : 1≤k)
    (lo : n^2≤a) (len : h≤2*n) {v w : Pair}
    (hv : v∈points a h k D) (hw : w∈points a h k D) :
    (total v:ℝ)-total w ≤ 8+D^2*sqrt k/n := by
  obtain ⟨vo,vd,vl,vu⟩ := spec hv
  obtain ⟨wo,wd,wl,wu⟩ := spec hw
  have kpos : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have kl : (1:ℝ)≤k := by exact_mod_cast kp
  have sk := Real.sqrt_pos.mpr kpos
  have sk1 : 1≤sqrt k := by simpa using Real.sqrt_le_sqrt kl
  have wlow : (n:ℝ)^2<(k:ℝ)*w.1*w.2 := by exact_mod_cast lo.trans_lt wl
  have root : (n:ℝ)≤sqrt k*total w := by
    have am : (w.1:ℝ)*w.2≤(total w:ℝ)^2 := by simp only [total,Nat.cast_add]; nlinarith [sq_nonneg (w.1:ℝ),sq_nonneg (w.2:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.1) (Nat.cast_nonneg (α:=ℝ) w.2)]
    have bs : (n:ℝ)^2≤(sqrt k*total w)^2 := by
      rw [mul_pow,Real.sq_sqrt kpos.le]
      linarith only [wlow,mul_le_mul_of_nonneg_left am kpos.le]
    exact (sq_le_sq₀ nr.le (by positivity)).mp bs
  have diff : (k:ℝ)*v.1*v.2-(k:ℝ)*w.1*w.2≤h := by
    have V : (k:ℝ)*v.1*v.2≤(a:ℝ)+h := by exact_mod_cast vu
    have W : (a:ℝ)≤(k:ℝ)*w.1*w.2 := by exact_mod_cast wl.le
    linarith
  have lenR : (h:ℝ)≤2*n := by exact_mod_cast len
  have vd2 := pow_le_pow_left₀ (Nat.cast_nonneg (gap v)) vd 2
  have rot : (k:ℝ)*((total v:ℝ)^2-(total w:ℝ)^2)≤8*n+k*D^2 := by
    rw [rotation vo,rotation wo]
    nlinarith only [diff,lenR,mul_le_mul_of_nonneg_left vd2 kpos.le,mul_nonneg kpos.le (sq_nonneg (gap w:ℝ))]
  by_cases cmp : (total w:ℝ)≤total v
  · let e := (total v:ℝ)-total w
    have ep : 0≤e := sub_nonneg.mpr cmp
    have first : e*(n:ℝ)*sqrt k≤e*k*total w := by
      have B := mul_le_mul_of_nonneg_left root (mul_nonneg ep sk.le)
      rw [show e*sqrt k*(sqrt k*total w)=e*(sqrt k)^2*total w by ring,Real.sq_sqrt kpos.le] at B
      linarith only [B]
    have second : e*k*total w≤8*n+k*D^2 := by
      have extra := mul_nonneg (mul_nonneg ep kpos.le) (Nat.cast_nonneg (α:=ℝ) (total v))
      dsimp only [e] at extra ⊢
      linarith only [rot,extra]
    have cap : e*n*sqrt k≤(8*n+D^2*sqrt k)*sqrt k := by
      have enlarge := mul_le_mul_of_nonneg_left sk1 (show 0≤8*(n:ℝ) by positivity)
      rw [add_mul,show D^2*sqrt k*sqrt k=D^2*(sqrt k)^2 by ring,Real.sq_sqrt kpos.le]
      linarith only [first,second,enlarge]
    have end_ := le_of_mul_le_mul_right cap sk
    change e≤8+D^2*sqrt k/n
    field_simp [nr.ne']
    linarith only [end_]
  · have non : 0≤8+D^2*sqrt k/n := by positivity
    linarith only [not_le.mp cmp,non]

private theorem gap_span {a h k : ℕ} {D U : ℝ} (kp : 0<k) (up : 0<U) {v w : Pair}
    (hv : v∈points a h k D) (hw : w∈points a h k D)
    (same : total v=total w) (wide : U≤gap w) :
    (gap v:ℝ)-gap w≤4*h/(k*U) := by
  obtain ⟨vo,_,vl,vu⟩ := spec hv
  obtain ⟨wo,_,wl,wu⟩ := spec hw
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have V : (a:ℝ)≤(k:ℝ)*v.1*v.2 := by exact_mod_cast vl.le
  have W : (k:ℝ)*w.1*w.2≤(a:ℝ)+h := by exact_mod_cast wu
  have rot := rotation vo
  rw [same,rotation wo] at rot
  have eqn := congrArg (fun t : ℝ => (k:ℝ)*t) rot
  by_cases cmp : (gap w:ℝ)≤gap v
  · have b := mul_le_mul_of_nonneg_left wide (mul_nonneg kr.le (sub_nonneg.mpr cmp))
    have extra := mul_nonneg (mul_nonneg kr.le (sub_nonneg.mpr cmp)) (Nat.cast_nonneg (α:=ℝ) (gap v))
    apply (le_div_iff₀ (mul_pos kr up)).mpr
    linarith only [b,extra,eqn,V,W]
  · have non : 0≤4*(h:ℝ)/(k*U) := by positivity
    linarith only [not_le.mp cmp,non]

/-- For a fixed first factor k, the ordered pairs whose distance is at most
D can be counted either by their gap or by their sum, in the same subrow. -/
theorem local_cap {n a h k : ℕ} {D U : ℝ} (np : 0<n) (kp : 1≤k) (_dp : 0≤D)
    (up : 0<U) (lo : n^2≤a) (len : h≤2*n) :
    ((points a h k D).card:ℝ) ≤ U+1+
      (9+D^2*sqrt k/n)*(1+4*h/(k*U)) := by
  let P := points a h k D
  let low := P.filter (fun v => (gap v:ℝ)≤U)
  let high := P\low
  have inj := gap_injective (D:=D) kp lo len
  have lowcap : (low.card:ℝ)≤U+1 := by
    have sub : low.image gap⊆Icc 0 ⌊U⌋₊ := by
      intro t ht; obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (mem_filter.mp hv).2⟩
    have eqn := card_image_of_injOn (inj.mono (show (low:Set Pair)⊆P from filter_subset ..))
    have cap := card_le_card sub
    rw [eqn,Nat.card_Icc,Nat.sub_zero] at cap
    exact (Nat.cast_le.mpr cap).trans (by push_cast; linarith only [Nat.floor_le up.le])
  let labels := high.image total
  have count : (labels.card:ℝ)≤1+(8+D^2*sqrt k/n) := by
    apply spread_card (by positivity)
    intro i hi' j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact sum_span np kp lo len (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1
  let fiber := fun s => high.filter (fun v => total v=s)
  have upper (s : ℕ) : ((fiber s).card:ℝ)≤1+4*h/(k*U) := by
    have sub : (fiber s:Set Pair)⊆P := fun v hv => (mem_sdiff.mp (mem_filter.mp hv).1).1
    rw [←card_image_of_injOn (inj.mono sub)]
    apply spread_card (by positivity)
    intro i hi' j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    have hh := mem_sdiff.mp (mem_filter.mp hw).1
    have wbig : U≤gap w := le_of_not_ge fun small => hh.2 (mem_filter.mpr ⟨hh.1,small⟩)
    exact gap_span kp up (sub hv) (sub hw) ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) wbig
  have decomp : (high.card:ℝ)=∑s∈labels,((fiber s).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f:=total) (s:=high) (t:=labels) (fun v hv => mem_image_of_mem _ hv))
  have totalcap := sum_le_sum (s:=labels) (fun s _ => upper s)
  rw [sum_const,nsmul_eq_mul] at totalcap
  have eqn : (high.card:ℝ)+low.card=P.card := by exact_mod_cast card_sdiff_add_card_eq_card (show low⊆P from filter_subset ..)
  have bd := mul_le_mul_of_nonneg_right count (show 0≤1+4*(h:ℝ)/(k*U) by positivity)
  linarith only [eqn,lowcap,decomp,totalcap,bd]

end LocalLegendre.RotatedFactors
