import PrimeSlices
open Nat Finset Filter
open scoped Topology
noncomputable section
namespace Mandal
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
variable {N X r m : ℕ}

variable {q p : ℕ}

lemma shift (X : ℕ) : FormOK X (fun p => p+1) where
  size p j := by have := (mem_slice j).1.pos;omega
  inj := by intro p _ a _ h;exact Nat.add_right_cancel h
  two p j := by
    have e := (mem_slice j).2.2.1
    unfold Nat.ModEq at e
    omega
  residue r _ _ p _ a _ d e :=
    Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr d).trans
      (Nat.modEq_zero_iff_dvd.mpr e).symm)

lemma linear (o : q % 4 ≠ 2) (u : q ≤ X/1000) : FormOK X (fun p => 2*p-q) where
  size p j := by have := (mem_slice j).2.2.2;omega
  inj := by
    intro p j a i e
    change 2*p-q = 2*a-q at e
    have := (mem_slice j).2.2.2
    have := (mem_slice i).2.2.2
    omega
  two p j := by
    obtain ⟨_,_,e,u⟩ := mem_slice j
    unfold Nat.ModEq at e
    omega
  residue r pr hr p j a i d e := by
    have := (mem_slice j).2.2.2
    have := (mem_slice i).2.2.2
    have v := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
    have w := v.add_right q
    rw [Nat.sub_add_cancel (by omega : q ≤ 2*p),Nat.sub_add_cancel (by omega : q ≤ 2*a)] at w
    have cp : (r^2).Coprime 2 := (Nat.coprime_two_right.mpr (pr.odd_of_ne_two hr.ne')).pow_left 2
    exact Nat.ModEq.cancel_left_of_coprime cp w

open scoped Classical in
def good (X q : ℕ) := (slice X).filter fun p => Squarefree (p+1) ∧ Squarefree (2*p-q)

lemma obtain_good (j : p ∈ good X q) : p.Prime ∧ X/1000 < p ∧ p ≤ X ∧ p ≡ 1 [MOD 4] ∧
    Squarefree (p+1) ∧ Squarefree (2*p-q) := by
  obtain ⟨a,b⟩ := mem_filter.mp j
  obtain ⟨c,d,e,f⟩ := mem_slice a
  exact ⟨c,f,d,e,b⟩

/-- The threshold is independent of the parameter q. -/
theorem uniform : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q % 4 ≠ 2 → q ≤ X/1000 →
    48/1000*scale X ≤ ((good X q).card:ℝ) := by
  classical
  filter_upwards [windows,lower] with X j h q o u
  obtain ⟨N,win⟩ := j
  have b := badCost win (shift X)
  have c := badCost win (linear o u)
  have a := slice_lower win.huge h
  have sub : slice X ⊆ good X q ∪ bad X (fun p => p+1) ∪ bad X (fun p => 2*p-q) := by
    intro p hp
    by_cases i : Squarefree (2*p-q)
    · by_cases k : Squarefree (p+1)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,k,i⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,k⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hp,i⟩)
  have v : ((slice X).card:ℝ) ≤ (good X q).card + ((bad X (fun p => p+1)).card:ℝ)
      + ((bad X (fun p => 2*p-q)).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [a,b,c,v]

/-- The function in Mandal (2025), using the exact exponent of each prime. -/
def phiPlus (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, ((p^(n.factorization p)).totient + 1)

lemma fixed {n : ℕ} (h : Squarefree n) : phiPlus n = n := by
  unfold phiPlus
  refine Eq.trans (prod_congr rfl ?_) (Nat.prod_primeFactors_of_squarefree h)
  intro p j
  obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp j
  have l := pr.factorization_pos_of_dvd ne d
  have u := (Nat.squarefree_iff_factorization_le_one ne).mp h p
  rw [show n.factorization p = 1 by omega,pow_one,Nat.totient_prime pr,
    Nat.sub_add_cancel pr.one_le]

theorem joint (o : q % 4 ≠ 2) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ q < p ∧ p ≡ 1 [MOD 4] ∧
    phiPlus p < phiPlus (p+1) ∧ phiPlus (2*p-q) = 2*p-q := by
  obtain ⟨X,h,x⟩ := (uniform.and (eventually_ge_atTop (1000*(B+q+2)))).exists
  have g : B+q+2 ≤ X/1000 := by omega
  have v := h q o (by omega)
  have sp := scale_pos (show 1 < X by omega)
  have w : (0:ℝ) < (good X q).card := lt_of_lt_of_le (by positivity) v
  obtain ⟨p,j⟩ := card_pos.mp (show 0 < (good X q).card by exact_mod_cast w)
  obtain ⟨pp,u,_,e,a,b⟩ := obtain_good j
  exact ⟨p,pp,by omega,by omega,e,by rw [fixed pp.prime.squarefree,fixed a];omega,fixed b⟩

/-- Open Question 6, journal version p. 906. -/
theorem question6 : {p : ℕ | p.Prime ∧ phiPlus p < phiPlus (p+1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,i,l,_,_,h,_⟩ := joint (q:=3) (by decide) B
  exact ⟨p,⟨i,h⟩,l⟩

/-- A stronger form of Conjecture 2.2. In particular all q in the paper are covered.
    The equality is written without natural subtraction. -/
theorem admissible (o : q % 4 ≠ 2) :
    {z : ℕ × ℕ | z.1.Prime ∧ 0 < z.2 ∧ phiPlus z.2 + q = 2*z.1 ∧
      phiPlus z.1 < phiPlus (z.1+1)}.Infinite := by
  intro h
  obtain ⟨B,b⟩ := (h.image Prod.fst).bddAbove
  obtain ⟨p,i,l,u,_,a,d⟩ := joint o B
  exact l.not_ge (b (show p ∈ Prod.fst '' _ from
    ⟨(p,2*p-q),⟨i,by dsimp;omega,by dsimp;omega,a⟩,rfl⟩))

theorem conjecture22 (pr : q.Prime) (g : 3 ≤ q) :
    {z : ℕ × ℕ | z.1.Prime ∧ 0 < z.2 ∧ phiPlus z.2 + q = 2*z.1}.Infinite :=
  by
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    apply Set.Infinite.mono _ (admissible (q := q) (by omega))
    rintro z ⟨h₁,h₂,h₃,_⟩
    exact ⟨h₁,h₂,h₃⟩


lemma noFour (n : ℕ) : ¬4 ∣ phiPlus n := by
  let f (p : ℕ) := (p^(n.factorization p)).totient + 1
  have oddPart (S : Finset ℕ) (u : S ⊆ n.primeFactors) (t : 2 ∉ S) :
      Odd (∏ p ∈ S, f p) := by
    induction S using Finset.induction_on with
    | empty => rw [prod_empty];exact odd_one
    | @insert p S j ih =>
      obtain ⟨a,b⟩ := not_or.mp (mt mem_insert.mpr t)
      obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp (u (mem_insert_self _ _))
      have e := pr.factorization_pos_of_dvd ne d
      have l := pr.two_le
      have k : 2 < p^(n.factorization p) :=
        lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow e.ne' p)
      obtain ⟨z,hz⟩ := Nat.totient_even k
      rw [prod_insert j]
      exact Odd.mul (show Odd (f p) from ⟨z,by unfold f;omega⟩)
        (ih (fun i hi => u (mem_insert_of_mem hi)) b)
  change ¬4 ∣ ∏ p ∈ n.primeFactors, f p
  by_cases j : 2 ∈ n.primeFactors
  · have u := oddPart _ (erase_subset 2 n.primeFactors) (notMem_erase _ _)
    rw [←mul_prod_erase _ f j]
    intro h
    have v : 4 ∣ f 2 := ((Nat.coprime_two_left.mpr u).pow_left 2).dvd_of_dvd_mul_right h
    have ht : 2 ≤ 2^(n.factorization 2) := Nat.le_self_pow
      (Nat.prime_two.factorization_pos_of_dvd (Nat.mem_primeFactors.mp j).2.2
        (Nat.mem_primeFactors.mp j).2.1).ne' 2
    unfold f at v
    rcases ht.eq_or_lt with i|i
    · rw [←i,Nat.totient_two] at v
      omega
    obtain ⟨z,hz⟩ := Nat.totient_even i
    omega
  have := Nat.odd_iff.mp (oddPart _ (by exact Finset.Subset.refl _) j)
  omega

lemma sizePhi {n : ℕ} (hn : 0 < n) : n ≤ (phiPlus n)^2 := by
  have e := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod,Nat.support_factorization] at e
  unfold phiPlus
  rw [←prod_pow]
  apply e.ge.trans
  apply Finset.prod_le_prod
  intro p j
  obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp j
  have h := pr.factorization_pos_of_dvd ne d
  generalize n.factorization p = k at h ⊢
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ pr,pow_succ]
    have a : p ≤ 2*(p-1) := by have := pr.two_le;omega
    nlinarith only [Nat.mul_le_mul_left (p^k) a,Nat.zero_le ((p^k*(p-1))^2)]

theorem obstruction (bad : q % 4 = 2) {n : ℕ} (pr : p.Prime) (hn : 0 < n)
    (eq : phiPlus n + q = 2*p) : q = 2 ∧ p = 2 ∧ n = 2 := by
  have h := noFour n
  have u := pr.eq_two_or_odd
  have v := sizePhi hn
  have e : p = 2 ∧ q = 2 ∧ phiPlus n = 2 := by omega
  have l : n ≤ 4 := v.trans (by rw [e.2.2];decide)
  refine ⟨e.2.1,e.1,?_⟩
  have t := e.2.2
  interval_cases n <;> first | rfl | (revert t;decide +kernel)

theorem excluded_iff (bad : q % 4 = 2) (p n : ℕ) :
    (p.Prime ∧ 0 < n ∧ phiPlus n + q = 2*p) ↔ (q = 2 ∧ p = 2 ∧ n = 2) := by
  constructor
  · rintro ⟨pr,hn,eq⟩
    exact obstruction bad pr hn eq
  rintro ⟨rfl,rfl,rfl⟩
  rw [fixed Nat.prime_two.prime.squarefree]
  exact ⟨Nat.prime_two,by decide,by decide⟩

/-- Exact classification over all nonnegative integer parameters. -/
theorem classification (q : ℕ) :
    {z : ℕ × ℕ | z.1.Prime ∧ 0 < z.2 ∧ phiPlus z.2 + q = 2*z.1}.Infinite ↔ q % 4 ≠ 2 := by
  constructor
  · intro h e
    apply h
    apply (Set.finite_singleton ((2,2) : ℕ × ℕ)).subset
    rintro ⟨p,n⟩ ⟨pr,hn,eq⟩
    obtain ⟨_,rfl,rfl⟩ := obstruction e pr hn eq
    exact Set.mem_singleton _
  intro h
  apply Set.Infinite.mono _ (admissible h)
  rintro z ⟨i,j,k,_⟩
  exact ⟨i,j,k⟩

#print axioms uniform
#print axioms question6
#print axioms conjecture22
#print axioms admissible
#print axioms obstruction
#print axioms classification
#print axioms excluded_iff
end Mandal
