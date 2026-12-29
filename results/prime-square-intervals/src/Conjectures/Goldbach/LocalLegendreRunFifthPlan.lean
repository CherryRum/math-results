import Conjectures.Goldbach.LocalLegendreLocalityBasics
import Conjectures.Goldbach.LocalLegendreRunQuarterProduct

/-! Arithmetic for the two ordinary routes below the critical strip. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000


open RunQuarter (tariff)

def splitRange (p q : ℝ) :=
  1605/1000 ≤ p+q ∧ p+q ≤ 19956/10000 ∧ 1/100 ≤ q-p ∧ q-p ≤ 3982/10000

def equalRange (p q : ℝ) :=
  p=q ∧ 7964/10000 ≤ p ∧ p ≤ 1983/2000

def route (a : ℝ) :=
  (∃ k l : ℕ, k ≤ 20000 ∧ l ≤ 20000 ∧ splitRange (k*a) (l*a)) ∨
  (∃ k : ℕ, k ≤ 4 ∧ 7964/10000 ≤ k*a ∧ (k:ℝ)*a ≤ 1983/2000 ∧ (k=2 ∨ 81/100 ≤ k*a))

theorem group {a : ℝ} (l : 1/20000 ≤ a) (h : a ≤ 20/100) :
    ∃ j : ℕ, j ≤ 2000 ∧ 10/100 ≤ j*a ∧ (j:ℝ)*a ≤ 20/100 := by
  by_cases s : 10/100 ≤ a
  · exact ⟨1,by decide,by simpa using s,by simpa using h⟩
  have u : ∃ j : ℕ, 10/100 ≤ j*a :=
    ⟨2000,by push_cast; linarith⟩
  let j := Nat.find u
  have z := Nat.find_spec u
  change 10/100 ≤ j*a at z
  refine ⟨j,Nat.find_min' u (by push_cast; linarith),z,?_⟩
  have y : 0 < j := Nat.pos_of_ne_zero fun i => by rw [i] at z;norm_num at z
  have w : ¬10/100 ≤ ((j-1:ℕ):ℝ)*a := Nat.find_min u (show j-1 < j by omega)
  rw [Nat.cast_sub y,Nat.cast_one] at w
  linarith

theorem adjacent {x : ℝ} (h : 10/100 ≤ x) (v : x ≤ 20/100) :
    ∃ k : ℕ, k ≤ 8 ∧ splitRange (k*x) ((k+1:ℕ)*x) := by
  by_cases a : x ≤ 11/100
  · refine ⟨8,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases b : x ≤ 13/100
  · refine ⟨7,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases c : x ≤ 15/100
  · refine ⟨6,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases d : x ≤ 18/100
  · refine ⟨5,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  refine ⟨4,by decide,?_⟩
  unfold splitRange
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem route_exists {a : ℝ} (l : 1/20000 ≤ a) (h : a ≤ 1983/4000) : route a := by
  by_cases x : a ≤ 20/100
  · obtain ⟨j,b,s,t⟩ := group l x
    obtain ⟨k,m,r⟩ := adjacent s t
    left
    refine ⟨k*j,(k+1)*j,(Nat.mul_le_mul m b).trans (by decide),
      (Nat.mul_le_mul (Nat.succ_le_succ m) b).trans (by decide),?_⟩
    simpa only [Nat.cast_mul,mul_assoc] using r
  by_cases i : a ≤ 21/100
  · left
    refine ⟨4,5,by decide,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases b : a ≤ 24/100
  · right
    refine ⟨4,by decide,?_,?_,Or.inr ?_⟩ <;> push_cast <;> linarith
  by_cases c : a ≤ 28/100
  · left
    refine ⟨3,4,by decide,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases y : a ≤ 321/1000
  · right
    refine ⟨3,by decide,?_,?_,Or.inr ?_⟩ <;> push_cast <;> linarith
  by_cases z : a ≤ 3982/10000
  · left
    refine ⟨2,3,by decide,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  right
  refine ⟨2,by decide,?_,?_,Or.inl rfl⟩ <;> push_cast <;> linarith

def fits (p q d : ℝ) :=
  splitRange p q ∨ (equalRange p q ∧ (d ≤ 249/1000 ∨ (p ≤ 8042/10000 ∧ 2565/10000 ≤ d)))

def centralPair (p q d : ℝ) :=
  p=q ∧ 7964/10000 ≤ p ∧ p ≤ 8042/10000 ∧ 249/1000 ≤ d ∧ d ≤ 2565/10000

theorem ledger {p q d : ℝ} (s : fits p q d) (a : 16/100 ≤ d) (b : d ≤ 425/1000) :
    tariff (80025/100000) p d + tariff (100001/100000) q d ≤ 39975/10000*d := by
  unfold tariff RunTwoScale.rateAt
  have l : ∀ A B C D E : ℝ,
      A+C ≤ E → A+D ≤ E → B+C ≤ E → B+D ≤ E → max A B + max C D ≤ E := by
    intro A B C D E i j k m
    rcases max_choice A B with e|e <;> rcases max_choice C D with t|t <;> rw [e,t] <;> assumption
  have plane (x y z w : ℝ) (hx : x ≤ d) (hy : d ≤ y)
      (u : x*z+w ≤ 0) (v : y*z+w ≤ 0) : d*z+w ≤ 0 := by
    rcases le_total z 0 with e|e
    · linarith only [u,mul_le_mul_of_nonpos_right hx e]
    linarith only [v,mul_le_mul_of_nonneg_right hy e]
  rcases s with ⟨u,v,w,x⟩|⟨⟨r,u,v⟩,w⟩
  · by_cases t : 1-d ≤ 3/4
    · rw [ite_eq_left t]
      apply l
      · linarith only [plane (25/100) (425/1000) (2*p+2*q-39975/10000) 0 (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (425/1000) (2*p+2*q-39975/10000) (100001/100000-q) (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (425/1000) (2*p+2*q-39975/10000) (80025/100000-p) (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (425/1000) (2*p+2*q-39975/10000) (80025/100000+100001/100000-p-q) (by linarith) b (by linarith) (by linarith)]
    rw [ite_eq_right t]
    apply l
    · linarith only [plane (16/100) (25/100) (2*p+2*q-39975/10000) 0 a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (2*p+6*q-39975/10000) (100001/100000-2*q) a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (6*p+2*q-39975/10000) (80025/100000-2*p) a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (6*p+6*q-39975/10000) (80025/100000+100001/100000-2*p-2*q) a (by linarith) (by linarith) (by linarith)]
  rcases w with w|⟨i,j⟩
  · rw [ite_eq_right (by linarith : ¬1-d ≤ 3/4)]
    apply l
    · linarith only [plane (16/100) (249/1000) (2*p+2*q-39975/10000) 0 a w (by linarith) (by linarith)]
    · linarith only [plane (16/100) (249/1000) (2*p+6*q-39975/10000) (100001/100000-2*q) a w (by linarith) (by linarith)]
    · linarith only [plane (16/100) (249/1000) (6*p+2*q-39975/10000) (80025/100000-2*p) a w (by linarith) (by linarith)]
    · linarith only [plane (16/100) (249/1000) (6*p+6*q-39975/10000) (80025/100000+100001/100000-2*p-2*q) a w (by linarith) (by linarith)]
  rw [ite_eq_left (by linarith : 1-d ≤ 3/4)]
  apply l
  · linarith only [plane (2565/10000) (425/1000) (2*p+2*q-39975/10000) 0 (by linarith) b (by linarith) (by linarith)]
  · linarith only [plane (2565/10000) (425/1000) (2*p+2*q-39975/10000) (100001/100000-q) (by linarith) b (by linarith) (by linarith)]
  · linarith only [plane (2565/10000) (425/1000) (2*p+2*q-39975/10000) (80025/100000-p) (by linarith) b (by linarith) (by linarith)]
  · linarith only [plane (2565/10000) (425/1000) (2*p+2*q-39975/10000) (80025/100000+100001/100000-p-q) (by linarith) b (by linarith) (by linarith)]

theorem ceiling_rate {p q d : ℝ} (f : centralPair p q d) :
    Locality.e + tariff (80025/100000) p d ≤ 413/1000 := by
  obtain ⟨_,l,h,i,j⟩ := f
  have v : 0 ≤ d := by linarith
  have a := mul_le_mul_of_nonneg_left h v
  have b := mul_le_mul_of_nonpos_left l (show 2*d-1 ≤ 0 by linarith)
  have c := RunTwoScale.rate_mean (1-d)
  have e := mul_le_mul_of_nonneg_right c (show 0 ≤ p by linarith)
  unfold tariff Locality.e
  rw [add_max]
  apply max_le <;> linarith

theorem central_rate {p q d : ℝ} (f : centralPair p q d) :
    tariff (80025/100000) p d + 5925/10000 ≤ 39975/10000*d ∧
    381/1000 + tariff (100001/100000) q d ≤ 39975/10000*d := by
  obtain ⟨eq,l,h,i,j⟩ := f
  subst q
  have v : 0 ≤ d := by linarith
  have a := mul_le_mul_of_nonneg_left h v
  have b := mul_le_mul_of_nonpos_left l (show 2*d-1 ≤ 0 by linarith)
  have c := RunTwoScale.rate_mean (1-d)
  have e := mul_le_mul_of_nonneg_right c (show 0 ≤ p by linarith)
  unfold tariff
  rw [add_max,max_add]
  constructor <;> apply max_le <;> linarith

#print axioms ceiling_rate
#print axioms central_rate
#print axioms group
#print axioms adjacent
#print axioms route_exists
#print axioms ledger
end LocalLegendre.RunFifth
