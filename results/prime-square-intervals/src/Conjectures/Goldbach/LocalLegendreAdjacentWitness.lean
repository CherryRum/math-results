module

public import Conjectures.Goldbach.LocalLegendreQuarticCertificate

@[expose] public section
namespace LocalLegendre.AdjacentWitness
open QuarticMoment QuarticOrders EllipticCertificate Finset

private theorem combined {G : Type*} [AddCommGroup G] (S : Finset ℕ)
    (prime : ∀ f∈S,f.Prime) (pts : ∀ f∈S,∃ v : G,addOrderOf v=f) :
    ∃ v : G, addOrderOf v=∏ f∈S,f := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0,by simp⟩
  | @insert r S notMem ih =>
    obtain ⟨x,ox⟩ := pts r (mem_insert_self ..)
    obtain ⟨y,oy⟩ := ih (fun f h => prime f (mem_insert_of_mem h)) (fun f h => pts f (mem_insert_of_mem h))
    have rp := prime r (mem_insert_self ..)
    have cop : r.Coprime (∏ f∈S,f) := Nat.coprime_prod_right_iff.mpr (fun f h =>
      rp.coprime_iff_not_dvd.mpr (fun dv => notMem
        ((((Nat.dvd_prime (prime f (mem_insert_of_mem h))).mp dv).resolve_left rp.ne_one) ▸ h)))
    refine ⟨x+y,?_⟩
    rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rwa [ox,oy]),ox,oy,prod_insert notMem]

/-- With an odd leg, two square coefficients suffice. On the same model
every product of distinct prime factors of the adjacent norm is realized
as a single point order. -/
theorem two_models {p n h : ℕ} [Fact p.Prime] (odd : p≠2) (form : n^2+h^2=p) (ho : Odd h)
    {g : ZMod p} (ng : quadraticChar (ZMod p) g= -1) :
    ∃ a∈({1,g^2} : Finset (ZMod p)), a≠0 ∧ IsSquare (-a) ∧
      (curve (R:=ZMod p) a.val 0).IsElliptic ∧
      Nat.card (curve (R:=ZMod p) a.val 0).Point=n^2+(h+1)^2 ∧
      ∀ S⊆(n^2+(h+1)^2).primeFactors,
        ∃ P : (curve (R:=ZMod p) a.val 0).Point, addOrderOf P=∏ f∈S,f := by
  classical
  have pp : p.Prime := Fact.out
  have f : (n:ℤ)^2+(h:ℤ)^2=p := by exact_mod_cast form
  have po := pp.eq_two_or_odd.resolve_left odd
  have pm : p%4=1 := by have := Int.sq_emod_four (n:ℤ); have := Int.sq_emod_four (h:ℤ); omega
  have ms : IsSquare (-1:ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by simp [pm])
  have first := fixed_trace odd form ho
  have gn : g≠0 := by rintro rfl; simp at ng
  have other : excess (g^2)= -excess (1:ZMod p) := by simpa [ng] using change_scale 1 g gn
  have pick : ∃ a∈({1,g^2} : Finset (ZMod p)), a≠0 ∧ IsSquare (-a) ∧ excess a=2*(h:ℤ) := by
    rcases Int.natAbs_eq (excess (1:ZMod p)) with plus|minus
    · exact ⟨1,by simp,one_ne_zero,ms,by omega⟩
    · exact ⟨g^2,by simp,pow_ne_zero _ gn,by simpa using ms.mul (IsSquare.sq g),by rw [other]; omega⟩
  obtain ⟨a,mem,an,root,tr⟩ := pick
  have ct := twist_count odd an
  rw [tr] at ct
  have sz : Nat.card (curve (R:=ZMod p) a.val 0).Point=n^2+(h+1)^2 := by
    exact_mod_cast (show (Nat.card (curve (R:=ZMod p) a.val 0).Point:ℤ)=(n:ℤ)^2+((h:ℤ)+1)^2 by nlinarith only [ct,f])
  refine ⟨a,mem,an,root,smooth_twist odd an,sz,?_⟩
  intro S incl
  apply combined S (fun r h => (Nat.mem_primeFactors.mp (incl h)).1)
  intro r hr
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (incl hr)
  let _ : Fact r.Prime := ⟨pr⟩
  have : Finite (curve (R:=ZMod p) a.val 0).Point := (card_bound a.val 0 p).1
  exact exists_prime_addOrderOf_dvd_card' r (sz ▸ dv)

/-- If the adjacent norm is four times an odd squarefree number, the
entire odd part occurs as a point order and clears the certificate threshold. -/
theorem squarefree_order {p n h U : ℕ} [Fact p.Prime] (large : 4≤p)
    (form : n^2+h^2=p) (ho : Odd h) (adj : n^2+(h+1)^2=4*U)
    (oddU : Odd U) (sf : Squarefree U) {g : ZMod p} (ng : quadraticChar (ZMod p) g= -1) :
    Odd U ∧ p.sqrt+1+(4*p.sqrt).sqrt < 4*U ∧
      ∃ a∈({1,g^2} : Finset (ZMod p)), IsSquare (-a) ∧
        (curve (R:=ZMod p) a.val 0).IsElliptic ∧
        Nat.card (curve (R:=ZMod p) a.val 0).Point=4*U ∧
        ∃ P : (curve (R:=ZMod p) a.val 0).Point, addOrderOf P=U := by
  obtain ⟨a,ha,_,minus,smooth,card,sub⟩ := two_models (by omega) form ho ng
  have up := oddU.pos
  have dv : U∣n^2+(h+1)^2 := adj ▸ dvd_mul_left U 4
  obtain ⟨P,ord⟩ := sub U.primeFactors (Nat.primeFactors_mono dv (by omega))
  rw [Nat.prod_primeFactors_of_squarefree sf] at ord
  have s : 2≤p.sqrt := Nat.le_sqrt'.mpr large
  have sq := Nat.sqrt_le' p
  have step : (4*p.sqrt).sqrt < p.sqrt+1 := Nat.sqrt_lt'.mpr (by nlinarith only [s,sq_nonneg (p.sqrt-2:ℤ)])
  refine ⟨oddU,?_,a,ha,minus,smooth,card.trans adj,P,ord⟩
  have plus := ho.pos
  nlinarith only [form,adj,step,s,sq,plus,sq_nonneg (p.sqrt-2:ℤ)]

/-- Once the field and an order are certified, a divisor separating the
two possible signs determines the full order of a square-coefficient twist. -/
theorem identify {p n h g R : ℕ} [Fact p.Prime] (odd : p≠2) (form : n^2+h^2=p) (ho : Odd h)
    (gn : (g:ZMod p)≠0) (div : R∣n^2+(h+1)^2) (sep : ¬R∣4*h)
    (pt : (curve (R:=ZMod p) (g^2) 0).Point) (ord : addOrderOf pt=R) :
    Nat.card (curve (R:=ZMod p) (g^2) 0).Point=n^2+(h+1)^2 := by
  let a : ZMod p := (g:ZMod p)^2
  have eqc : curve (R:=ZMod p) a.val 0=curve (R:=ZMod p) (g^2) 0 := by simp [curve,a]
  have c := twist_count odd (pow_ne_zero 2 gn)
  rw [eqc] at c
  change (Nat.card (curve (R:=ZMod p) (g^2) 0).Point:ℤ)=p+1+excess a at c
  have tr : excess a=quadraticChar (ZMod p) g*excess (1:ZMod p) := by simpa [a] using change_scale 1 (g:ZMod p) gn
  have abs : (excess a).natAbs=2*h := by
    rw [tr,Int.natAbs_mul,fixed_trace odd form ho]
    rcases quadraticChar_dichotomy gn with e|e <;> simp [e]
  have f : (n:ℤ)^2+(h:ℤ)^2=p := by exact_mod_cast form
  have eq : (n:ℤ)^2+((h:ℤ)+1)^2=(p:ℤ)+1+2*h := by nlinarith only [f]
  have plusMinus := Int.natAbs_eq (excess a)
  rw [abs] at plusMinus
  push_cast at plusMinus
  rcases plusMinus with pos|neg
  · exact_mod_cast (show (Nat.card (curve (R:=ZMod p) (g^2) 0).Point:ℤ)=(n:ℤ)^2+((h:ℤ)+1)^2 by linarith only [eq,c,pos])
  · have both := dvd_sub (Int.natCast_dvd_natCast.mpr div)
        (Int.natCast_dvd_natCast.mpr (ord ▸ addOrderOf_dvd_natCard pt))
    exfalso; apply sep
    apply Int.natCast_dvd_natCast.mp
    convert both using 1
    push_cast; linarith only [eq,c,neg]

#print axioms two_models
#print axioms identify
#print axioms squarefree_order
end LocalLegendre.AdjacentWitness
