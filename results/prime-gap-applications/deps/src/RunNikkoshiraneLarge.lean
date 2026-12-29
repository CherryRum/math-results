import RunNikkoshiranePrime
noncomputable section
namespace LocalLegendre.RunNikkoshirane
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


theorem factors (g : Range n w a b) (v : 4≤ w) (k : m∈high n a b) :
    m.minFac∈Ioc n (n+2*w) ∧ m/m.minFac∈Ioc n (n+2*w) := by
  obtain ⟨j,h⟩ := mem_filter.mp k
  obtain ⟨_,_,t,l⟩ := factor j
  have u := (mem_Ioc.mp (mem_filter.mp j).1).2.trans (endBound g v).1
  have p := (RunNishiazuma.ample g v).1
  have r : m/m.minFac≤ n+2*w := by
    apply le_of_mul_le_mul_left _ p
    linarith only [t,u,Nat.mul_le_mul_right (m/m.minFac) h.le]
  exact ⟨mem_Ioc.mpr ⟨h,l.trans r⟩,mem_Ioc.mpr ⟨h.trans_le l,r⟩⟩

theorem size (g : Range n w a b) (v : 4≤ w) :
    (high n a b).card≤4*w^2 := by
  let S := Ioc n (n+2*w)
  have i : high n a b⊆(S ×ˢ S).image (fun x => x.1*x.2) := by
    intro m j
    exact mem_image.mpr ⟨(m.minFac,m/m.minFac),mem_product.mpr (factors g v j),
      Nat.mul_div_cancel' (Nat.minFac_dvd m)⟩
  apply le_trans ((card_le_card i).trans card_image_le)
  rw [card_product,show S.card=2*w by rw [show S=Ioc n (n+2*w) by rfl,Nat.card_Ioc,Nat.add_sub_cancel_left]]
  exact le_of_eq (by ring)

theorem budget (g : Range n w a b) (v : 4≤ w) :
    (n:ℝ)*total (high n a b)≤4*(w:ℝ)^2 := by
  rw [total,mul_sum]
  have t (m) (k : m∈high n a b) : (n:ℝ)*unit m≤1 := by
    obtain ⟨s,_,r,l⟩ := factor (mem_filter.mp k).1
    have p := (mem_filter.mp k).2
    have i : n*m.minFac≤ m := by linarith only [r,Nat.mul_le_mul_left m.minFac (p.le.trans l)]
    rw [unit,←mul_div_assoc,div_le_iff₀ (by have := zero_lt_one.trans s;positivity),one_mul]
    exact_mod_cast i
  apply le_trans (sum_le_sum t)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast size g v

theorem upper (g : Range n w a b) (v : 4≤ w) (i : 4*F≤ w) (t : (log n)^2≤ w) :
    (F:ℝ)*total (high n a b)*(log n)^2≤ w := by
  have p := (RunNishiazuma.ample g v).1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr p)
  have h : 4*(F:ℝ)*w*(log n)^2≤ n := by
    apply le_trans (b:=((w:ℝ)*w)*(w:ℝ))
    · gcongr
      exact_mod_cast i
    exact_mod_cast (by linarith only [g.short] : w*w*w≤ n)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) w),
    mul_le_mul_of_nonneg_left (budget g v) (show 0≤(F:ℝ)*(log n)^2 by positivity)]

#print axioms factors
#print axioms size
#print axioms budget
#print axioms upper
end LocalLegendre.RunNikkoshirane
