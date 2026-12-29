import SquareWeights
open Nat Finset Filter
open scoped Topology
noncomputable section
namespace Mandal
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
variable {N X r m : ℕ}

def slice (X : ℕ) := (primesAP X 4 1).filter fun p => X/1000 < p

lemma mem_slice {p : ℕ} (hp : p ∈ slice X) :
    p.Prime ∧ p ≤ X ∧ p ≡ 1 [MOD 4] ∧ X/1000 < p := by
  simp only [slice,primesAP,mem_filter,mem_Icc] at hp
  tauto

lemma slice_lower (hx : 4000^2 ≤ X)
    (h : 49/100*scale X ≤ ((primesAP X 4 1).card:ℝ)) :
    488/1000*scale X ≤ ((slice X).card:ℝ) := by
  have u : primesAP X 4 1 ⊆ slice X ∪ primesAP (X/1000) 4 1 := by
    intro p j
    rcases lt_or_ge (X/1000) p with d|d
    · exact mem_union_left _ (mem_filter.mpr ⟨j,d⟩)
    obtain ⟨a,b⟩ := mem_filter.mp j
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,d⟩,b⟩)
  have c : ((primesAP X 4 1).card:ℝ) ≤ (slice X).card + ((primesAP (X/1000) 4 1).card:ℝ) :=
    by exact_mod_cast (card_le_card u).trans (card_union_le _ _)
  linarith only [h,c,discard hx]

structure FormOK (X : ℕ) (f : ℕ → ℕ) : Prop where
  size : ∀ p ∈ slice X, 0 < f p ∧ f p ≤ 2*p
  inj : Set.InjOn f ↑(slice X)
  two : ∀ p ∈ slice X, ¬4 ∣ f p
  residue : ∀ r, r.Prime → 2 < r → ∀ p ∈ slice X, ∀ a ∈ slice X,
    r^2 ∣ f p → r^2 ∣ f a → p ≡ a [MOD r^2]

def hits (X r : ℕ) (f : ℕ → ℕ) := (slice X).filter fun p => r^2 ∣ f p
variable {f : ℕ → ℕ}

lemma tiny (h : FormOK X f) (g : 2 < r) :
    ((hits X r f).card:ℝ) ≤ 2*(X:ℝ)/(r:ℝ)^2 := by
  have u : (hits X r f).card ≤ (Icc 1 (2*X/r^2)).card := by
    apply card_le_card_of_injOn (fun p => f p / r^2)
    · intro p j
      obtain ⟨a,b⟩ := mem_filter.mp j
      obtain ⟨lo,hi⟩ := h.size p a
      have d := (mem_slice a).2.1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo b) (by positivity),
        Nat.div_le_div_right (by omega)⟩
    intro p j a k e
    obtain ⟨i,b⟩ := mem_filter.mp j
    obtain ⟨l,d⟩ := mem_filter.mp k
    apply h.inj i l
    change f p / r^2 = f a / r^2 at e
    exact (Nat.div_mul_cancel b).symm.trans ((congrArg (· * r^2) e).trans (Nat.div_mul_cancel d))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at u
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < r^2)).mp u

lemma classes (h : FormOK X f) (pr : r.Prime) (g : 2 < r)
    (ne : (hits X r f).Nonempty) :
    ∃ a : ℕ, a.Coprime (4*r^2) ∧ hits X r f ⊆ primesAP X (4*r^2) a := by
  obtain ⟨a,j⟩ := ne
  obtain ⟨i,d⟩ := mem_filter.mp j
  obtain ⟨ap,_,eq,_⟩ := mem_slice i
  have odd := pr.odd_of_ne_two g.ne'
  have cp : Nat.Coprime 4 (r^2) := ((Nat.coprime_two_left.mpr odd).pow_left 2).pow_right 2
  have cr : ¬r ∣ a := by
    intro t
    have e := ((Nat.dvd_prime ap).mp t).resolve_left (by omega)
    obtain ⟨u,v⟩ := h.size a i
    have := Nat.le_of_dvd u d
    nlinarith
  refine ⟨a,Nat.coprime_mul_iff_right.mpr ⟨eq.gcd_eq.trans (by decide),pr.coprime_pow_of_not_dvd cr⟩,?_⟩
  intro p t
  obtain ⟨k,b⟩ := mem_filter.mp t
  obtain ⟨pp,px,pe,_⟩ := mem_slice k
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,px⟩,pp,?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨pe.trans eq.symm,h.residue r pr g p k a i b d⟩

lemma phi (pr : r.Prime) (g : 2 < r) :
    (↑((4*r^2).totient):ℝ) = 2*((r:ℝ)*(r-1)) := by
  have odd := pr.odd_of_ne_two g.ne'
  have cp : Nat.Coprime 4 (r^2) := ((Nat.coprime_two_left.mpr odd).pow_left 2).pow_right 2
  rw [Nat.totient_mul cp,Nat.totient_prime_pow pr (by decide : 0 < 2),
    show Nat.totient 4 = 2 by decide,show 2-1=1 by decide,pow_one]
  push_cast [Nat.cast_sub pr.one_le]
  rfl

lemma perSquare (win : Window X N) (h : FormOK X f) (pr : r.Prime) (g : 2 < r) :
    ((hits X r f).card:ℝ) ≤ price N r * scale X := by
  have sp := scale_pos win.pos
  have wp := weight_pos (show 2 ≤ r by omega)
  have v : 0 ≤ (if 1024 < r then 2*w r else 0) := by split <;> positivity
  have z : 0 ≤ (if N^2 < r then 48*(N:ℝ)*w r else 0) := by split <;> positivity
  by_cases b : N^2 < r
  · apply (tiny h g).trans
    have l : 2*(X:ℝ)/(r:ℝ)^2 ≤ (48*(N:ℝ)*w r)*scale X := by
      have pp : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
      have xp : (1:ℝ) < X := by exact_mod_cast win.pos
      have lp := Real.log_pos xp
      have rp : (0:ℝ) < r-1 := by linarith
      have l' : (X:ℝ) ≤ 24*N*scale X := by
        unfold scale
        rw [←mul_div_assoc,le_div_iff₀ lp]
        nlinarith only [mul_le_mul_of_nonneg_left win.log (Nat.cast_nonneg (α:=ℝ) X)]
      calc
        _ ≤ 2*(X:ℝ)/(r*(r-1:ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        _ ≤ 2*(24*N*scale X)/(r*(r-1:ℝ)) := by gcongr
        _ = _ := by unfold w;ring
    apply l.trans
    apply mul_le_mul_of_nonneg_right _ sp.le
    unfold price
    rw [ite_eq_left b]
    linarith
  by_cases ne : (hits X r f).Nonempty
  · obtain ⟨a,cp,sub⟩ := classes h pr g ne
    have c : ((hits X r f).card:ℝ) ≤ ((primesAP X (4*r^2) a).card:ℝ) :=
      by exact_mod_cast card_le_card sub
    apply c.trans
    by_cases d : r ≤ 1024
    · have j := win.small (4*r^2) (by positivity) (by gcongr) a cp
      rw [phi pr g] at j
      apply j.trans
      rw [show 102/100*scale X/(2*(r*(r-1:ℝ))) = 51/100*w r*scale X by unfold w;rw [←div_div];ring]
      exact mul_le_mul_of_nonneg_right (by unfold price; linarith) sp.le
    have l : (4*r^2)^2 ≤ X := by
      have y := win.large
      calc
        _ ≤ (4*(N^2)^2)^2 := by gcongr;omega
        _ = 16*N^8 := by ring
        _ ≤ N^4*N^8 := Nat.mul_le_mul_right _ (by
          exact (by decide : 16 ≤ 20000^4).trans (Nat.pow_le_pow_left y 4))
        _ = N^12 := by ring
        _ ≤ X := win.lo
    have j := bt win.pos (by positivity) l a
    rw [phi pr g] at j
    apply j.trans
    rw [show 4*scale X/(2*(r*(r-1:ℝ))) = 2*w r*scale X by unfold w;rw [←div_div];ring]
    apply mul_le_mul_of_nonneg_right _ sp.le
    unfold price
    rw [ite_eq_left (by omega : 1024 < r)]
    linarith
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  exact mul_nonneg (by unfold price;linarith) sp.le


open scoped Classical in
def bad (X : ℕ) (f : ℕ → ℕ) := (slice X).filter fun p => ¬Squarefree (f p)

lemma badCost (win : Window X N) (h : FormOK X f) :
    ((bad X f).card:ℝ) ≤ 22/100*scale X := by
  classical
  let S := (Icc 3 (2*X)).filter Nat.Prime
  have pr : ∀ r ∈ S, r.Prime ∧ 2 < r := fun _ j =>
    ⟨(mem_filter.mp j).2,(mem_Icc.mp (mem_filter.mp j).1).1⟩
  have sub : bad X f ⊆ S.biUnion (fun r => hits X r f) := by
    intro p j
    obtain ⟨a,b⟩ := mem_filter.mp j
    rw [Nat.squarefree_iff_prime_squarefree] at b
    push Not at b
    obtain ⟨r,hr,hd⟩ := b
    have g : 2 < r := by
      have := hr.two_le
      by_contra! e
      rw [show r = 2 by omega] at hd
      exact h.two p a hd
    obtain ⟨l,u⟩ := h.size p a
    have v := (mem_slice a).2.1
    have y := Nat.le_of_dvd l (dvd_trans (dvd_mul_right r r) hd)
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨g,by omega⟩,hr⟩,
      mem_filter.mpr ⟨a,by rw [sq];exact hd⟩⟩
  calc
    _ ≤ ∑ r ∈ S, ((hits X r f).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ r ∈ S, price N r * scale X := sum_le_sum fun r j =>
      perSquare win h (pr r j).1 (pr r j).2
    _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (sumPrices win.large S pr) (scale_pos win.pos).le

end Mandal
