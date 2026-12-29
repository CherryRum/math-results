import Conjectures.Goldbach.LocalLegendreDilation

/-! A single full sine cycle restricted to the multiples of any positive
divisor has magnitude at most one, independently of its period and origin. -/
noncomputable section
open Real Finset
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

private theorem enumerate_multiples {d : ℕ} (a k : ℕ) (f : ℕ → ℝ) :
    (∑i∈range k,if d∣a+i+1 then f (a+i+1) else 0) =
      ∑j∈range ((a+k)/d-a/d),f ((a/d+1+j)*d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,show a+(k+1)=a+k+1 by omega]
    by_cases div : d∣a+k+1
    · have le : a/d≤(a+k)/d := Nat.div_le_div_right (by omega)
      have inc := Nat.succ_div_of_dvd div
      rw [ite_eq_left div,inc,show (a+k)/d+1-a/d=((a+k)/d-a/d)+1 by omega,sum_range_succ]
      have eqn : a/d+1+((a+k)/d-a/d)=(a+k+1)/d := by omega
      rw [eqn,Nat.div_mul_cancel div]
    · rw [ite_eq_right div,add_zero,Nat.succ_div_of_not_dvd div]

private theorem trig_progression (x u : ℝ) (t : ℕ) :
    2*sin u*(∑j∈range t,sin (x+2*j*u))=cos (x-u)-cos (x-u+2*t*u) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add,ih]
    have term := two_mul_sin_mul_sin (x+2*t*u) u
    rw [show 2*sin (x+2*t*u)*sin u=2*sin u*sin (x+2*t*u) by ring] at term
    rw [term]; push_cast; ring_nf

private theorem progression_small {x u : ℝ} {t : ℕ} (up : 0<u) (us : u≤Real.pi/2)
    (near : |(t:ℝ)*u-Real.pi|≤u) : |∑j∈range t,sin (x+2*j*u)| ≤ 1 := by
  have sp := sin_pos_of_pos_of_lt_pi up (by linarith only [us,pi_pos])
  have absphase := abs_sin_eq_sin_abs_of_abs_le_pi (near.trans (by linarith only [us,pi_pos]))
  have mono := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos,abs_nonneg ((t:ℝ)*u-Real.pi)]) us near
  rw [sin_sub_pi,abs_neg] at absphase
  have st : |sin ((t:ℝ)*u)|≤ sin u := absphase.trans_le mono
  have eqn := trig_progression x u t
  rw [cos_sub_cos,show (x-u-(x-u+2*(t:ℝ)*u))/2= -((t:ℝ)*u) by ring,sin_neg] at eqn
  have norms := congrArg abs eqn
  simp only [abs_mul,abs_neg,abs_of_pos sp,abs_of_pos (by norm_num : (0:ℝ)<2)] at norms
  have bound := mul_le_mul (abs_sin_le_one ((x-u+(x-u+2*(t:ℝ)*u))/2)) st (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  apply (mul_le_mul_iff_right₀ (show 0<2*sin u by positivity)).mp
  nlinarith only [norms,bound]

def divisorSine (a k d : ℕ) : ℝ := ∑i∈range k,if d∣a+i+1 then sin (theta (i+1) k) else 0

theorem divisorSine_bound (a k : ℕ) {d : ℕ} (dp : 0 < d) : |divisorSine a k d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · simp [divisorSine]
  let t := (a+k)/d-a/d
  let s := (a/d+1)*d-a
  have level : a/d ≤ (a+k)/d := Nat.div_le_div_right (by omega)
  have origin := Nat.lt_mul_div_succ a dp
  rw [mul_comm d] at origin
  have endpt := Nat.div_mul_le_self (a+k) d
  have oa := Nat.mod_add_div a d
  have ok := Nat.mod_add_div (a+k) d
  have mod1 := Nat.mod_lt a dp
  have mod2 := Nat.mod_lt (a+k) dp
  have l : (a/d+t)*d=(a+k)/d*d := by congr 1; dsimp [t]; omega
  rw [Nat.add_mul] at l
  have loc : s+a=(a/d+1)*d := Nat.sub_add_cancel origin.le
  have drift : t*d+(a+k)%d=k+a%d := by
    rw [mul_comm d] at oa ok; omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  let x := theta s k
  let u := Real.pi*d/k
  have up : 0<u := by dsimp [u]; positivity
  have form : divisorSine a k d=∑j∈range t,sin (x+2*j*u) := by
    let f (n : ℕ) := sin (theta (n-a) k)
    have val := enumerate_multiples (d:=d) a k f
    unfold divisorSine; unfold f at val
    simp only [show ∀i:ℕ,a+i+1-a=i+1 by omega] at val
    rw [val]; apply sum_congr rfl; intro j _
    have num : (a/d+1+j)*d-a=s+j*d := by rw [Nat.add_mul]; omega
    rw [num]; congr 1; unfold x theta u; push_cast; ring
  rw [form]
  by_cases small : 2*d≤k
  · have sm : 2*(d:ℝ)≤k := by exact_mod_cast small
    have us : u≤Real.pi/2 := by
      dsimp [u]; apply (div_le_iff₀ kr).mpr
      linarith only [mul_le_mul_of_nonneg_left sm pi_pos.le,show Real.pi/2*(k:ℝ)=Real.pi*k/2 by ring]
    apply progression_small up us
    have near : |(t:ℝ)*d-k|≤d := by
      apply abs_le.mpr; constructor
      · have h : k≤t*d+d := by omega
        have v : (k:ℝ)≤t*d+d := by exact_mod_cast h
        linarith only [v]
      · have h : t*d≤k+d := by omega
        have v : (t:ℝ)*d≤k+d := by exact_mod_cast h
        linarith only [v]
    rw [show (t:ℝ)*u-Real.pi=Real.pi/k*((t:ℝ)*d-k) by dsimp [u]; field_simp,
      abs_mul,abs_of_pos (by positivity : 0<Real.pi/k)]
    exact (mul_le_mul_of_nonneg_left near (by positivity)).trans_eq (by dsimp [u]; ring)
  · have few : t≤2 := by
      by_contra! big
      have many := Nat.mul_le_mul_right d (show 3≤t by omega)
      omega
    interval_cases t
    · simp
    · simpa using abs_sin_le_one x
    · have fit : s+d≤k := by
        have orig : (a/d+1)*d=a/d*d+d := by ring
        omega
      have s1 : 2*s≤k := by omega
      have last : k≤2*(s+d) := by omega
      have sp : 0≤x := by dsimp [x,theta]; positivity
      have first : x≤Real.pi := by
        dsimp [x,theta]; apply (div_le_iff₀ kr).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (show 2*(s:ℝ)≤k by exact_mod_cast s1) pi_pos.le]
      have sec : Real.pi≤x+2*u := by
        rw [show x+2*u=2*Real.pi*((s:ℝ)+d)/k by dsimp [x,u,theta]; ring,le_div_iff₀ kr]
        nlinarith only [mul_le_mul_of_nonneg_left (show (k:ℝ)≤2*(s+d) by exact_mod_cast last) pi_pos.le]
      have endang : x+2*u≤2*Real.pi := by
        rw [show x+2*u=2*Real.pi*((s:ℝ)+d)/k by dsimp [x,u,theta]; ring,div_le_iff₀ kr]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast fit) (by positivity)
      have neg := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤x+2*u-Real.pi) (by linarith : x+2*u-Real.pi≤Real.pi)
      rw [sin_sub_pi,neg_nonneg] at neg
      simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,add_zero,mul_one]
      exact abs_le.mpr ⟨by linarith only [sin_nonneg_of_nonneg_of_le_pi sp first,neg_one_le_sin (x+2*u)],
        by linarith only [sin_le_one x,neg]⟩

#print axioms divisorSine_bound
/-- Any finite divisor sum inherits an explicit bound from the sum of the
absolute values of its coefficients. This also applies to signed coefficients. -/
theorem divisor_model_bound (a k : ℕ) (D : Finset ℕ) (pos : ∀d∈D,0 < d) (c : ℕ → ℝ) :
    |∑i∈range k, (∑d∈D,if d∣a+i+1 then c d else 0)*sin (theta (i+1) k)| ≤ ∑d∈D, |c d| := by
  have formula : (∑i∈range k, (∑d∈D,if d∣a+i+1 then c d else 0)*sin (theta (i+1) k))=
      ∑d∈D,c d*divisorSine a k d := by
    simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro d _
    rw [divisorSine,mul_sum]; apply sum_congr rfl; intro i _
    by_cases dv : d∣a+i+1 <;> simp [dv]
  rw [formula]; apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro d hd
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (divisorSine_bound a k (pos d hd)) (abs_nonneg (c d))

theorem divisor_bound_attained : divisorSine 3 4 4=1 := by
  simp [divisorSine,sum_range_succ,theta,show 2*Real.pi/4=Real.pi/2 by ring]

#print axioms divisor_model_bound
#print axioms divisor_bound_attained

end LocalLegendre.BlockTrace.HalfHaar.Dilation
