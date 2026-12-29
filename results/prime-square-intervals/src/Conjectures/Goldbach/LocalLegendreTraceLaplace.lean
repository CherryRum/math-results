module

public import Conjectures.Goldbach.LocalLegendreSquarefreeRow

@[expose] public section
namespace LocalLegendre.TraceLaplace
open Finset TwoHoles SquarefreeRow

/-- Laplace weights of the measured squarefree factor count ω(m)-1,
with inverse temperature s log 2. The expression uses character sums. -/
def weight (s m : ℕ) : ℚ := (2/((signal m).natAbs:ℚ))^s
def mass (n s : ℕ) : ℚ := ∑ m∈survivors n,weight s m

theorem domain {n m : ℕ} (n2 : 2≤n) (h : m∈survivors n) :
    1<m ∧ m.Coprime 6 ∧ Squarefree m := by
  obtain ⟨hr,sf⟩ := mem_filter.mp h
  obtain ⟨bd,cop⟩ := mem_filter.mp hr
  have bounds := mem_Ioo.mp bd
  exact ⟨by nlinarith only [bounds.1,n2,sq_nonneg (n-2:ℤ)],cop,sf⟩

private theorem gap {n s m : ℕ} (n2 : 2≤n) (h : m∈survivors n) (bad : ¬m.Prime) :
    weight s m≤(1/2:ℚ)^s := by
  obtain ⟨large,cop,sf⟩ := domain n2 h
  have tr := squarefree_signal large cop sf
  have parity := (classify large cop).1
  have k : 2≤m.primeFactors.card := by
    by_contra! small
    interval_cases e : m.primeFactors.card
    · rw [pow_zero] at tr
      rw [tr] at parity; norm_num at parity
    · rw [pow_one] at tr
      exact bad ((prime_iff large cop).mpr tr)
  have high : 4≤(signal m).natAbs := by
    rw [tr,Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide : 0<2) k
  apply pow_le_pow_left₀ (by positivity : 0≤(2/((signal m).natAbs:ℚ))) _ s
  apply (div_le_iff₀ (by exact_mod_cast (show 0<(signal m).natAbs by omega))).mpr
  linarith only [show (4:ℚ)≤(signal m).natAbs by exact_mod_cast high]

theorem prime_survivors {n : ℕ} (n2 : 2≤n) :
    (survivors n).filter Nat.Prime=(Ioo (n^2) ((n+1)^2)).filter Nat.Prime := by
  ext m
  constructor
  · intro hm
    obtain ⟨hs,p⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,p⟩
  · intro hm
    obtain ⟨hi,p⟩ := mem_filter.mp hm
    have big : 3<m := by have := (mem_Ioo.mp hi).1; nlinarith only [this,n2,sq_nonneg (n-2:ℤ)]
    have cop : m.Coprime 6 := p.coprime_iff_not_dvd.mpr (fun dv => by
      rcases p.dvd_mul.mp (show m∣2*3 from dv) with d|d
      · have := Nat.le_of_dvd (by decide : 0<2) d; omega
      · have := Nat.le_of_dvd (by decide : 0<3) d; omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,cop⟩,p.squarefree⟩,p⟩

/-- The mass lies between the number of primes and that number plus a
uniform thermal error 2n / 2^s. -/
theorem bounds {n : ℕ} (n2 : 2≤n) (s : ℕ) :
    let C := ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card
    (C:ℚ)≤mass n s ∧ mass n s≤C+(2*n:ℚ)/2^s := by
  classical
  let S := survivors n
  let F := S.filter Nat.Prime
  have same := prime_survivors n2
  change F=_ at same
  have sub : F⊆S := filter_subset ..
  have primeWeight : ∑ m∈F,weight s m=F.card := by
    calc
      _ = ∑ _m∈F,(1:ℚ) := sum_congr rfl (fun m hm => by
        obtain ⟨inS,pp⟩ := mem_filter.mp hm
        obtain ⟨large,cop,_⟩ := domain n2 inS
        simp [weight,(prime_iff large cop).mp pp])
      _ = _ := by simp
  have total : (∑ m∈S \ F,weight s m)+F.card=mass n s := by
    rw [←primeWeight]; exact sum_sdiff sub
  have pos : 0≤∑ m∈S \ F,weight s m := sum_nonneg (fun m _ => by unfold weight; positivity)
  have size : (S \ F).card≤2*n := by
    have sub : S \ F⊆Ioo (n^2) ((n+1)^2) := fun m h => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have ct := card_le_card sub
    rw [Nat.card_Ioo,show (n+1)^2=n^2+2*n+1 by ring] at ct
    omega
  have loss : ∑ m∈S \ F,weight s m ≤ (2*n:ℚ)/2^s := by
    calc _ ≤ ∑ _m∈S \ F,(1/2:ℚ)^s := sum_le_sum (fun m h =>
           gap n2 (mem_sdiff.mp h).1 (fun p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,p⟩)))
         _ = ((S \ F).card:ℚ)*(1/2:ℚ)^s := by simp
         _ ≤ (2*(n:ℚ))*(1/2:ℚ)^s := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
         _ = _ := by rw [div_pow,one_pow,div_eq_mul_inv]; ring
  dsimp only
  rw [←same]
  constructor <;> linarith only [total,pos,loss]

/-- With logarithmically many powers of the weight, taking one floor
returns the exact number of primes in the row. -/
theorem exact_floor {n s : ℕ} (n2 : 2≤n) (temp : 2*n<2^s) :
    ⌊mass n s⌋₊=((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card := by
  obtain ⟨low,high⟩ := bounds n2 s
  have pos : 0≤mass n s := (Nat.cast_nonneg _).trans low
  apply (Nat.floor_eq_iff pos).mpr
  have loss : (2*n:ℚ)/2^s<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast temp)
  exact ⟨low,by linarith⟩

/-- Three prime weights and one composite weight in the seventh row. -/
theorem seventh : mass 7 4=49/16 := by
  have prime (p : ℕ) (hp : p.Prime) (cop : p.Coprime 6) : signal p= -2 :=
    (prime_iff hp.one_lt cop).mp hp
  have t := PolynomialTrace.mul_trace holes (by decide : 0<5) (by decide : 0<11)
    (by decide : Nat.Coprime 5 11)
  simp only [trace_holes] at t
  have c : signal 55=4 := by rw [show 55=5*11 by decide,t,prime 5 (by decide) (by decide),prime 11 (by decide) (by decide)]; decide
  rw [mass,show survivors 7={53,55,59,61} by decide +kernel]
  norm_num [weight,c,prime 53 (by decide) (by decide),prime 59 (by decide) (by decide),
    prime 61 (by decide) (by decide)]

#print axioms seventh
#print axioms bounds
#print axioms exact_floor
end LocalLegendre.TraceLaplace
