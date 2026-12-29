import Conjectures.Goldbach.LocalLegendreTent
import Conjectures.Goldbach.FourierInversion

/-! Exact finite Fourier transform of the signed triangular kernel. The
prime block has length 4h, so no term in the original sum wraps around. -/
noncomputable section
open Finset Complex
namespace LocalLegendre.BlockTrace.HalfHaar.Spectrum

def wave (M k : ℕ) : ℂ := exp (((2*Real.pi*((k:ℝ)/M):ℝ):ℂ)*I)
def bit (m : ℕ) : ℂ := if m.Prime then 1 else 0
def coefficient (a M k : ℕ) : ℂ := ∑ r ∈ range M, bit (a+1+r)*(wave M k)^r
def kernel (z : ℂ) (h : ℕ) := (z^h-1)*(∑r∈range h,z^r)^2

private theorem angle_mul (M k r : ℕ) :
    exp (((2*Real.pi*((k:ℝ)*r/M):ℝ):ℂ)*I)=(wave M k)^r := by
  rw [wave,←Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem invert {M r : ℕ} (a : ℕ) (hr : r < M) :
    (M:ℂ)*bit (a+1+r)=∑k∈range M,coefficient a M k*(star (wave M k))^r := by
  have v := Conjectures.Goldbach.FourierInversion M (fun n => bit (a+1+n)) r hr
  dsimp only at v
  simp_rw [angle_mul,star_pow] at v
  exact v.symm

theorem window (a h : ℕ) :
    (shortCount a h:ℂ) = ∑r∈range h,bit (a+1+r) := by
  induction h with
  | zero => simp [shortCount,IntervalSieve.interval]
  | succ h ih =>
    rw [←join,Nat.cast_add,ih,sum_range_succ]
    congr 1
    have eqn : IntervalSieve.interval (a+h) 1={a+h+1} := by
      ext m; simp [IntervalSieve.interval]
    by_cases p : (a+1+h).Prime <;> simp [shortCount,eqn,bit,show a+h+1=a+1+h by omega,p,Finset.filter_singleton]

theorem kernel_cubic (z : ℂ) (h : ℕ) : kernel z h*(z-1)^2=(z^h-1)^3 := by
  rw [kernel,show ∀u v w:ℂ,u*v^2*w^2=u*(v*w)^2 by intros; ring,geom_sum_mul]
  ring

private theorem kernel_sum (z : ℂ) (h : ℕ) :
    (∑ i∈range h,∑ j∈range h,(z^(i+j+h)-z^(i+j))) = kernel z h := by
  have val (i j : ℕ) : z^(i+j+h)-z^(i+j)=z^i*(z^h-1)*z^j := by rw [pow_add,pow_add]; ring
  simp_rw [val,←mul_sum]
  simp only [←sum_mul,kernel]; ring

theorem inversion_on (a h s M : ℕ) (fit : s+3*h≤M) :
    (M:ℂ)*(fullJump (a+s) h:ℂ)=
      ∑k∈range M,(coefficient a M k*(star (wave M k))^s)*kernel (star (wave M k)) h := by
  have entry (i : ℕ) (hi : i∈range h) :
      (M:ℂ)*(raw (a+s+i) h:ℂ) =
        ∑j∈range h,∑k∈range M,(coefficient a M k*(star (wave M k))^s)*
          ((star (wave M k))^(i+j+h)-(star (wave M k))^(i+j)) := by
    have ix := mem_range.mp hi
    simp only [raw,detail,Int.cast_sub,Int.cast_natCast,ofReal_sub,ofReal_natCast,window,mul_sub,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have jx := mem_range.mp hj
    rw [show a+s+i+h+1+j=a+1+(s+(i+j+h)) by omega,show a+s+i+1+j=a+1+(s+(i+j)) by omega,
      invert a (show s+(i+j+h) < M by omega),invert a (show s+(i+j) < M by omega),
      ←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_add _ s (i+j+h),pow_add _ s (i+j)]; ring
  change (M:ℂ)*(fullJump (a+s) h:ℂ)=_
  simp only [fullJump,ofReal_sum,mul_sum]
  rw [sum_congr rfl entry]
  calc _ = ∑i∈range h,∑k∈range M,∑j∈range h,(coefficient a M k*(star (wave M k))^s)*
             ((star (wave M k))^(i+j+h)-(star (wave M k))^(i+j)) :=
             sum_congr rfl (fun _ _ => sum_comm)
       _ = _ := by rw [sum_comm]; simp_rw [←mul_sum,kernel_sum]

theorem inversion_shift (a h s : ℕ) (sh : s≤h) :
    (4*h:ℕ)*(fullJump (a+s) h:ℂ)=
      ∑k∈range (4*h),(coefficient a (4*h) k*(star (wave (4*h) k))^s)*kernel (star (wave (4*h) k)) h := by
  exact inversion_on a h s (4*h) (by omega)

theorem inversion (a h : ℕ) :
    (4*h:ℕ)*(fullJump a h:ℂ)=
      ∑k∈range (4*h),coefficient a (4*h) k*kernel (star (wave (4*h) k)) h := by
  simpa only [Nat.add_zero,pow_zero,mul_one] using inversion_shift a h 0 (Nat.zero_le _)

def rootKernel (z : ℂ) (h : ℕ) := ((3+z^h)/4)*kernel z h

theorem norm_rootKernel_le {z : ℂ} (unit : ‖z‖=1) (h : ℕ) :
    ‖rootKernel z h‖ ≤ ‖kernel z h‖ := by
  have amp : ‖((3:ℂ)+z^h)/4‖≤1 := by
    rw [norm_div]; norm_num
    have v := norm_add_le (3:ℂ) (z^h)
    rw [norm_pow,unit,one_pow] at v; norm_num at v; linarith only [v]
  rw [rootKernel,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) amp

theorem fourth_mode_zero {h k : ℕ} (hp : 0<h) (multiple : 4∣k) :
    rootKernel (star (wave (4*h) k)) h=0 := by
  obtain ⟨l,rfl⟩ := multiple
  have pos : (h:ℝ)≠0 := by exact_mod_cast hp.ne'
  have turn : 2*Real.pi*((((4*l:ℕ):ℝ)*h)/(4*h:ℕ))=(l:ℝ)*(2*Real.pi) := by
    push_cast; field_simp
  have cycle := (angle_mul (4*h) (4*l) h).symm
  rw [turn] at cycle
  have one : (wave (4*h) (4*l))^h=1 := by
    apply cycle.trans
    push_cast; rw [mul_assoc,Complex.exp_nat_mul_two_pi_mul_I]
  simp only [rootKernel,kernel,←star_pow,one,star_one,sub_self,zero_mul,mul_zero]

theorem root_inversion (a h : ℕ) :
    (4*h:ℕ)*(rootScore a h:ℂ)=
      ∑k∈range (4*h),coefficient a (4*h) k*rootKernel (star (wave (4*h) k)) h := by
  simp only [rootScore,ofReal_div,ofReal_add,ofReal_mul,ofReal_ofNat]
  rw [show ∀M u v : ℂ, M*((3*u+v)/4)=(3*(M*u)+M*v)/4 by intros; ring,inversion,inversion_shift a h h le_rfl,
    mul_sum,←sum_add_distrib,sum_div]
  apply sum_congr rfl; intros; unfold rootKernel; ring

theorem root_on (a h s M : ℕ) (fit : s+4*h≤M) :
    (M:ℂ)*(rootScore (a+s) h:ℂ)=
      ∑k∈range M,(coefficient a M k*rootKernel (star (wave M k)) h)*(star (wave M k))^s := by
  simp only [rootScore,ofReal_div,ofReal_add,ofReal_mul,ofReal_ofNat]
  rw [show ∀u v w:ℂ,u*((3*v+w)/4)=(3*(u*v)+u*w)/4 by intros; ring,
    inversion_on a h s M (by omega),show a+s+h=a+(s+h) by omega,inversion_on a h (s+h) M (by omega),
    mul_sum,←sum_add_distrib,sum_div]
  apply sum_congr rfl; intro k _; rw [pow_add,rootKernel]; ring

#print axioms inversion
end LocalLegendre.BlockTrace.HalfHaar.Spectrum
