import Conjectures.Goldbach.LocalLegendreFermatColumnScale

namespace LocalLegendre.FactorCensus
open Finset DivisorReadout LocalGoldbach.LegendreCofactorCount

def cutoff (k n : ℕ) := n-n/k
def contaminants (k n : ℕ) :=
  (window n).filter (fun m => m.Coprime (cutoff k n).factorial ∧ ¬m.Prime)

def cap (k p : ℕ) := k*(p-1)/(k-1)
def lower (N p : ℕ) := max p ((N^2-1)/p)
def upper (U k p : ℕ) := ((min U (cap k p+1))^2-1)/p
def partners (N U k p : ℕ) := (Ioc (lower N p) (upper U k p)).filter Nat.Prime
def census (N U k : ℕ) := (U.primesLE).sigma (partners N U k)

theorem cutoff_iff {k n p : ℕ} (hk : 2≤k) (pp : 0<p) (pn : p≤n) :
    cutoff k n<p ↔ n≤cap k p := by
  have nk := Nat.div_le_self n k
  have restore := Nat.sub_add_cancel pn
  have pos : 0<k-1 := by omega
  have a : cutoff k n<p ↔ n-(p-1)≤n/k := by unfold cutoff; omega
  rw [a,Nat.le_div_iff_mul_le (by omega : 0<k),cap,Nat.le_div_iff_mul_le pos]
  have A := Nat.sub_add_cancel (show p-1≤n by omega)
  have B := Nat.sub_add_cancel (show 1≤k by omega)
  constructor <;> intro h <;> nlinarith only [h,congrArg (·*k) A,congrArg (n*·) B]

theorem geometry {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    let n := (p*q).sqrt
    p≤n ∧ n<q ∧ p*q∈window n := by
  let n := (p*q).sqrt
  have pn : p≤n := Nat.le_sqrt'.mpr (by simpa [pow_two] using Nat.mul_le_mul_left p lt.le)
  have nq : n<q := Nat.sqrt_lt'.mpr (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right lt hq.pos)
  have strict : n^2<p*q := by
    have b := Nat.sqrt_le' (p*q)
    change n^2≤p*q at b
    apply lt_of_le_of_ne b
    intro same
    have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr lt.ne)).mpr ⟨hp.squarefree,hq.squarefree⟩
    rw [←same] at sf
    have bad := ((Nat.squarefree_pow_iff (by have := hp.two_le; omega : n≠1) (by decide : 2≠0)).mp sf).2
    contradiction
  have top := Nat.lt_succ_sqrt' (p*q)
  change p*q<(n+1)^2 at top
  exact ⟨pn,nq,mem_Ioc.mpr ⟨strict,by nlinarith only [top]⟩⟩

theorem partner_spec {N U k p q : ℕ} (hk : 2≤k) (n1 : 1≤N) (nu : N≤U) (hp : p.Prime) :
    q∈partners N U k p ↔ q.Prime ∧ p<q ∧ N≤(p*q).sqrt ∧ (p*q).sqrt<U ∧ cutoff k (p*q).sqrt<p := by
  have pos := hp.pos
  have ns : 0<N^2 := pow_pos (by omega) _
  have us : 0<(min U (cap k p+1))^2 := pow_pos (lt_min (by omega) (by omega)) _
  have l : (N^2-1)/p<q ↔ N^2≤p*q := by
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm q p]; omega
  have u : q≤upper U k p ↔ p*q<(min U (cap k p+1))^2 := by
    rw [upper,Nat.le_div_iff_mul_le pos,mul_comm q p]; omega
  unfold partners
  rw [mem_filter,mem_Ioc,lower,max_lt_iff,l,u,←Nat.le_sqrt',←Nat.sqrt_lt',lt_min_iff]
  constructor
  · rintro ⟨⟨⟨pq,b⟩,c,d⟩,qp⟩
    exact ⟨qp,pq,b,c,(cutoff_iff hk pos (geometry hp qp pq).1).mpr (by omega)⟩
  · rintro ⟨qp,pq,b,c,d⟩
    have t := (cutoff_iff hk pos (geometry hp qp pq).1).mp d
    exact ⟨⟨⟨pq,b⟩,c,by omega⟩,qp⟩

private theorem cubic {k n : ℕ} (hk : 2≤k) (hn : 16≤n) : n^2+2*n<(cutoff k n+1)^3 := by
  have fit := Nat.div_mul_le_self n k
  have h := Nat.mul_le_mul_left (n/k) hk
  let D := cutoff k n
  have half : n≤2*D := by dsimp [D,cutoff]; omega
  have big : 8≤D := by omega
  change _<(D+1)^3
  nlinarith only [Nat.pow_le_pow_left half 2,Nat.mul_le_mul_right (D^2) big,half,Nat.zero_le (D^2)]

/-- Multiplication gives a bijection from the smaller-scale prime pairs to
all surviving composites in a block of consecutive square intervals. -/
theorem switch_factors {N U k : ℕ} (hn : 16≤N) (nu : N≤U) (hk : 2≤k) :
    (census N U k).card=∑ n∈Ico N U,(contaminants k n).card := by
  rw [←card_sigma]
  let f (x : (_p : ℕ) × ℕ) : (_n : ℕ) × ℕ := ⟨(x.1*x.2).sqrt,x.1*x.2⟩
  have data {x : (_p : ℕ) × ℕ} (hx : x∈census N U k) :=
    (mem_sigma.mp hx)
  apply card_bij (fun x _ => f x)
  · intro x hx
    obtain ⟨a,b⟩ := data hx
    obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp a
    obtain ⟨hq,lt,lo,hi,dp⟩ := (partner_spec hk (by omega) nu hp).mp b
    obtain ⟨_,_,w⟩ := geometry hp hq lt
    exact mem_sigma.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,mem_filter.mpr ⟨w,Nat.coprime_mul_iff_left.mpr
      ⟨hp.coprime_factorial_of_lt dp,hq.coprime_factorial_of_lt (dp.trans lt)⟩,
      Nat.not_prime_of_mul_eq rfl hp.ne_one hq.ne_one⟩⟩
  · rintro ⟨p,q⟩ h ⟨a,b⟩ h' eq
    obtain ⟨l,r⟩ := data h
    obtain ⟨l',r'⟩ := data h'
    obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp l
    obtain ⟨_,ha⟩ := Nat.mem_primesLE.mp l'
    obtain ⟨hq,pq,_⟩ := (partner_spec hk (by omega) nu hp).mp r
    obtain ⟨hb,ab,_⟩ := (partner_spec hk (by omega) nu ha).mp r'
    have same : p*q=a*b := congrArg (fun x : (_n : ℕ) × ℕ => x.2) eq
    have pd : p∣a*b := ⟨q,same.symm⟩
    have aq : a∣p*q := ⟨b,same⟩
    have id : p=a := by
      rcases hp.dvd_mul.mp pd with u|u
      · exact (Nat.prime_dvd_prime_iff_eq hp ha).mp u
      · have pb := (Nat.prime_dvd_prime_iff_eq hp hb).mp u
        rcases ha.dvd_mul.mp aq with v|v
        · exact ((Nat.prime_dvd_prime_iff_eq ha hp).mp v).symm
        · have v' := (Nat.prime_dvd_prime_iff_eq ha hq).mp v
          change p<q at pq; change a<b at ab
          change p=b at pb; change a=q at v'
          omega
    subst a
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos same
    rfl
  · rintro ⟨n,m⟩ h
    obtain ⟨nw,mm⟩ := mem_sigma.mp h
    change n∈Ico N U at nw
    change m∈contaminants k n at mm
    obtain ⟨nl,nh⟩ := mem_Ico.mp nw
    obtain ⟨win,cop,comp⟩ := mem_filter.mp mm
    have s := split_at_cube (by omega : 1≤n) (mem_filter.mpr ⟨win,cop⟩ : m∈survivors n (cutoff k n).factorial)
      (fun p hp h => Nat.dvd_factorial hp.pos h) (cubic hk (by omega))
    obtain ⟨⟨p,q⟩,⟨hp,hq,dp,pn,nq,prod⟩,_⟩ := s.mp comp
    change p*q=m at prod
    obtain ⟨lo,hi⟩ := mem_Ioc.mp win
    have rt : (p*q).sqrt=n := le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith only [prod,hi])))
      (Nat.le_sqrt'.mpr (by rw [prod]; exact lo.le))
    have pq : p<q := pn.trans_lt nq
    refine ⟨⟨p,q⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨pn.trans (by omega),hp⟩,?hm⟩,?_⟩
    · apply (partner_spec hk (by omega) nu hp).mpr
      rw [rt]; exact ⟨hq,pq,nl,nh,dp⟩
    · change (⟨(p*q).sqrt,p*q⟩ : (_n : ℕ) × ℕ)=⟨n,m⟩
      rw [rt,prod]

theorem count_error (k n : ℕ) :
    ((window n).filter (fun m => m.Coprime (cutoff k n).factorial)).card =
      ((window n).filter Nat.Prime).card+(contaminants k n).card := by
  let R := (window n).filter (fun m => m.Coprime (cutoff k n).factorial)
  have h := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have eq : R.filter Nat.Prime=(window n).filter Nat.Prime := by
    ext p
    simp only [R,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨w,pr⟩
      have lo := (mem_Ioc.mp w).1
      have le := Nat.le_self_pow (by decide : 2≠0) n
      exact ⟨⟨w,pr.coprime_factorial_of_lt ((Nat.sub_le n (n/k)).trans_lt (by omega))⟩,pr⟩
  have bad : R.filter (fun p => ¬p.Prime)=contaminants k n := by ext p; simp [R,contaminants,and_assoc]
  rw [eq,bad] at h; exact h.symm

theorem strip_card (l u : ℕ) :
    ((Ioc l u).filter Nat.Prime).card=u.primeCounting-l.primeCounting := by
  have eq : (Ioc l u).filter Nat.Prime=u.primesLE \ l.primesLE := by
    ext p
    simp only [mem_filter,mem_Ioc,mem_sdiff,Nat.mem_primesLE]
    by_cases pp : p.Prime <;> simp [pp]; omega
  rw [eq,←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting]
  rcases le_total l u with h|h
  · exact card_sdiff_of_subset (Nat.primesLE_mono h)
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h),card_empty,
      Nat.sub_eq_zero_of_le (card_le_card (Nat.primesLE_mono h))]

theorem prime_count_formula {N U k : ℕ} (hn : 16≤N) (nu : N≤U) (hk : 2≤k) :
    (∑ n∈Ico N U,(contaminants k n).card) =
      ∑ p∈U.primesLE,((upper U k p).primeCounting-(lower N p).primeCounting) := by
  rw [←switch_factors hn nu hk,census,card_sigma]
  exact sum_congr rfl (fun p _ => strip_card ..)

#print axioms prime_count_formula
#print axioms count_error
#print axioms switch_factors
end LocalLegendre.FactorCensus
