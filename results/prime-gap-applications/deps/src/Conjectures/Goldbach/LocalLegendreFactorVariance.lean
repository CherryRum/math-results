module

public import Conjectures.Goldbach.LocalLegendreTraceLaplace

@[expose] public section
namespace LocalLegendre.FactorVariance
open Finset SquarefreeRow

def window (n : ℕ) := Ioc (n^2) (n^2+2*n)
def smallPrimes (n : ℕ) := n.sqrt.primesLE
def hits (n m : ℕ) := ((smallPrimes n).filter (·∣m)).card
def mean (n : ℕ) : ℚ := ∑ p∈smallPrimes n,1/(p:ℚ)

theorem window_eq (n : ℕ) : window n=Ioo (n^2) ((n+1)^2) := by
  ext m; simp only [window,mem_Ioo,mem_Ioc]
  rw [show (n+1)^2=n^2+2*n+1 by ring]; omega

private theorem size (n : ℕ) : (window n).card=2*n := by simp [window,Nat.card_Ioc]

private def marker (p m : ℕ) : ℚ := if p∣m then 1 else 0

private theorem count {n d : ℕ} (dp : 0<d) :
    |(∑ m∈window n,marker d m)-(2*n:ℚ)/d|≤1 := by
  have eq : (∑ m∈window n,marker d m)=((window n).filter (d∣·)).card := by
    simp only [marker,←sum_filter]; simp
  rw [eq]
  have e := multiple_error (a:=n^2) (b:=n^2+2*n) (by omega) dp
  rw [show ((n^2+2*n:ℕ):ℚ)-(n^2:ℕ)=2*n by push_cast; ring] at e
  exact e

private theorem hits_eq (n m : ℕ) : (hits n m:ℚ)=∑ p∈smallPrimes n,marker p m := by
  simp only [hits,marker,←sum_filter]; simp

private theorem card_primes (n : ℕ) : (smallPrimes n).card≤n.sqrt := by
  have sub : smallPrimes n⊆Ioc 0 n.sqrt := fun p h =>
    mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,(Nat.mem_primesLE.mp h).1⟩
  simpa [Nat.card_Ioc] using card_le_card sub

private theorem diag {p : ℕ} (n : ℕ) (hp : p.Prime) :
    (∑ m∈window n,marker p m*marker p m)≤(2*n:ℚ)/p+1 := by
  have same (m : ℕ) : marker p m*marker p m=marker p m := by
    by_cases h : p∣m <;> simp [marker,h]
  simp_rw [same]
  linarith only [(abs_le.mp (count (n:=n) hp.pos)).2]

private theorem pair {p q : ℕ} (n : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    (∑ m∈window n,marker p m*marker q m)≤(2*n:ℚ)/(p*q)+1 := by
  have both := (Nat.coprime_primes hp hq).mpr ne
  have same (m : ℕ) : marker p m*marker q m=marker (p*q) m := by
    have eq : p*q∣m ↔ p∣m ∧ q∣m := ⟨fun d => ⟨(dvd_mul_right p q).trans d,(dvd_mul_left q p).trans d⟩,fun h => both.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [marker,eq]
    by_cases h : p∣m <;> simp [h]
  simp_rw [same]
  have bound := (abs_le.mp (count (n:=n) (Nat.mul_pos hp.pos hq.pos))).2
  push_cast at bound; linarith only [bound]

/-- A variance estimate on a single, specified square row. Only counts
of multiples of p and pq and their unit rounding errors are used. -/
theorem variance (n : ℕ) :
    ∑ m∈window n, ((hits n m:ℚ)-mean n)^2 ≤ 2*n*mean n+3*n := by
  let P := smallPrimes n
  let W := window n
  let h := hits n
  let M := mean n
  let L : ℚ := 2*n
  have pp {p : ℕ} (hp : p∈P) := (Nat.mem_primesLE.mp hp).2
  have mn : 0≤M := sum_nonneg (fun _ _ => by positivity)
  have lpos : 0≤L := by dsimp [L]; positivity
  have lc : (W.card:ℚ)=L := by dsimp [W,L]; exact_mod_cast size n
  have av : M ≤ P.card := by
    change (∑ p∈P,1/(p:ℚ))≤_
    calc _ ≤ ∑ _p∈P,(1:ℚ) := sum_le_sum (fun p hp =>
           (div_le_one (by exact_mod_cast (pp hp).pos)).mpr (by exact_mod_cast (pp hp).one_le))
         _ = _ := by simp
  have first : L*M-P.card≤ ∑ m∈W,(h m:ℚ) := by
    simp_rw [show ∀ m, (h m:ℚ)=∑ p∈P,marker p m from hits_eq n]
    rw [sum_comm]
    calc _ = ∑ p∈P,(L*(1/(p:ℚ))-1) := by simp [M,mean,P,mul_sum,sum_sub_distrib]
         _ ≤ _ := sum_le_sum (fun p hp => by
           have z := (abs_le.mp (count (n:=n) (pp hp).pos)).1; dsimp [L]; rw [mul_one_div]; linarith)
  have corr (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) :
      (∑ m∈W,marker p m*marker q m) ≤
        L*(1/(p:ℚ))*(1/(q:ℚ))+1+(if q=p then L*(1/(p:ℚ)) else 0) := by
    by_cases eq : q=p
    · subst q
      have ub := diag n (pp hp)
      have z : 0≤L*(1/(p:ℚ))*(1/(p:ℚ)) := by positivity
      simp only [ite_true]; dsimp [L,W] at *; simp only [mul_one_div] at *; linarith
    · have ub := pair n (pp hp) (pp hq) (Ne.symm eq)
      simp only [ite_eq_right eq,add_zero]; dsimp [L,W]
      convert ub using 1; ring
  have square (m : ℕ) : (h m:ℚ)^2=∑ p∈P,∑ q∈P, marker p m*marker q m := by
    rw [show (h m:ℚ)=_ from hits_eq n m,pow_two,sum_mul]; simp only [mul_sum]; rfl
  have second : (∑ m∈W,(h m:ℚ)^2) ≤ L*M^2+(P.card:ℚ)^2+L*M := by
    simp_rw [square]
    rw [sum_comm]
    calc _ = ∑ p∈P,∑ q∈P,∑ m∈W,marker p m*marker q m := by apply sum_congr rfl; intros; rw [sum_comm]
         _ ≤ ∑ p∈P,∑ q∈P,(L*(1/(p:ℚ))*(1/(q:ℚ))+1+(if q=p then L*(1/(p:ℚ)) else 0)) :=
           sum_le_sum (fun p hp => sum_le_sum (corr p hp))
         _ = _ := by
           simp only [sum_add_distrib,sum_ite_eq',←mul_sum,sum_const,nsmul_eq_mul, mul_one]
           simp_rw [sum_congr rfl (fun p (hp : p∈P) => ite_eq_left hp : ∀ p∈P, (if p∈P then L*(1/(p:ℚ)) else 0)=L*(1/(p:ℚ)))]
           change _=L*(∑ p∈P,1/(p:ℚ))^2+_+L*(∑ p∈P,1/(p:ℚ))
           rw [←sum_mul,←mul_sum]; ring
  have expand : (∑ m∈W,((h m:ℚ)-M)^2) =
      (∑ m∈W,(h m:ℚ)^2)-2*M*(∑ m∈W,(h m:ℚ))+L*M^2 := by
    simp_rw [show ∀ x:ℚ,(x-M)^2=x^2-2*M*x+M^2 by intro x; ring,sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp [lc]
  have cs : (P.card:ℚ)^2≤n := by
    exact_mod_cast (Nat.pow_le_pow_left (card_primes n) 2).trans (Nat.sqrt_le' n)
  have cost := mul_le_mul_of_nonneg_right av (Nat.cast_nonneg P.card : (0:ℚ)≤_)
  have lo := mul_le_mul_of_nonneg_left first mn
  change (∑ m∈W,((h m:ℚ)-M)^2)≤L*M+3*n
  rw [expand]; nlinarith only [second,lo,cost,cs]

/-- At most three distinct prime divisors can lie above sqrt(n). -/
theorem factor_cap {n m : ℕ} (hm : m∈window n) : m.primeFactors.card≤hits n m+3 := by
  let F := m.primeFactors
  let A := F.filter (·≤n.sqrt)
  have eql : A=(smallPrimes n).filter (·∣m) := by
    ext p
    have pos : m≠0 := by have := (mem_Ioc.mp hm).1; omega
    simp [A,F,smallPrimes,Nat.mem_primesLE,Nat.mem_primeFactors,pos,and_assoc,and_comm]
  have cap : (F \ A).card≤3 := by
    by_contra! bad
    obtain ⟨U,sub,card⟩ := exists_subset_card_eq (show 4≤(F \ A).card by omega)
    have sq := pow_card_le_prod U id (n.sqrt+1) (fun p h => by
      obtain ⟨hF,no⟩ := mem_sdiff.mp (sub h)
      change n.sqrt+1≤p
      by_contra! lo; exact no (mem_filter.mpr ⟨hF,by omega⟩))
    rw [card] at sq
    have into : U⊆m.primeFactors := fun p h => (mem_sdiff.mp (sub h)).1
    have dvd := (prod_dvd_prod_of_subset _ _ _ into).trans (Nat.prod_primeFactors_dvd m)
    have bounds := mem_Ioo.mp (window_eq n ▸ hm)
    have mp : 0<m := by omega
    have low : (n+1)^2≤(n.sqrt+1)^4 := by
      have c := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n : n<(n.sqrt+1)^2) 2
      simpa [←pow_mul] using c
    have high := Nat.le_of_dvd mp dvd
    exact bounds.2.not_ge ((low.trans sq).trans high)
  have sum := card_sdiff_add_card_eq_card (show A⊆F from filter_subset ..)
  change F.card≤_+3
  have e : A.card=hits n m := congrArg Finset.card eql
  omega

#print axioms variance
#print axioms factor_cap
end LocalLegendre.FactorVariance
