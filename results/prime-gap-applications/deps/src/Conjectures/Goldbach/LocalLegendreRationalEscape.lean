import Conjectures.Goldbach.LocalLegendreDiagonalEscape
import Mathlib.Data.Nat.Dist

noncomputable section
open Finset Real Filter Classical
namespace LocalLegendre.RotatedFactors
open FactorTracks IntervalSieve

def slopes (Q : ℕ) := Icc 1 Q ×ˢ Icc 1 Q

/-- q and r do not have to be prime for the upper bound. -/
def close (n u v : ℕ) (D : ℝ) (m : ℕ) : Prop :=
  ∃ k∈cofactors n, ∃ q r : ℕ, 0<q ∧ 0<r ∧ m=k*q*r ∧ (Nat.dist (u*q) (v*r):ℝ)≤D

def losses (n a h Q : ℕ) (D : ℝ) :=
  (interval a h).filter (fun m => ∃s∈slopes Q,close n s.1 s.2 D m)

private theorem chunk (a h b m : ℕ) (hm : m∈interval a (b*h)) :
    ∃j<b, m∈interval (a+j*h) h := by
  induction b with
  | zero => obtain ⟨lo,hi⟩ := mem_Ioc.mp hm; simp at hi; omega
  | succ b ih =>
    by_cases small : m≤a+b*h
    · obtain ⟨j,jb,mem⟩ := ih (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,small⟩)
      exact ⟨j,by omega,mem⟩
    · refine ⟨b,by omega,mem_Ioc.mpr ⟨by omega,?_⟩⟩
      have hi := (mem_Ioc.mp hm).2
      simpa only [Nat.succ_mul,Nat.add_assoc] using hi

private theorem scaled_cover {n a h u v : ℕ} {D : ℝ} (up : 0<u) (vp : 0<v) :
    (((interval a h).filter (close n u v D)).image (fun m => (u*v)*m))⊆
      (range (u*v)).biUnion (fun j => covered n (u*v*a+j*h) h D) := by
  intro y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
  obtain ⟨row,k,km,q,r,qp,rp,val,near⟩ := mem_filter.mp hm
  let b := u*v
  have bp : 0<b := Nat.mul_pos up vp
  have kp := cofactor_pos km
  obtain ⟨l,t⟩ := mem_Ioc.mp row
  have inside : b*m∈interval (b*a) (b*h) := by
    apply mem_Ioc.mpr
    rw [←Nat.mul_add]
    exact ⟨Nat.mul_lt_mul_of_pos_left l bp,Nat.mul_le_mul_left b t⟩
  obtain ⟨j,jb,mem⟩ := chunk _ _ _ _ inside
  let f := min (u*q) (v*r)
  let g := max (u*q) (v*r)
  have sorted : f≤g := min_le_max
  have fg : f*g=(u*q)*(v*r) := min_mul_max _ _
  have product : k*f*g=b*m := by rw [Nat.mul_assoc,fg,val]; dsimp only [b]; ring
  have bm : 0<b*m := Nat.mul_pos bp (by omega)
  have fm : f≤b*m := Nat.le_of_dvd bm (product ▸ dvd_mul_of_dvd_left (dvd_mul_left f k) g)
  have gm : g≤b*m := Nat.le_of_dvd bm (product ▸ dvd_mul_left g (k*f))
  have mhi := (mem_Ioc.mp mem).2
  have geo : (f,g)∈points (b*a+j*h) h k D := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,sorted,?_,product ▸ mem⟩
    simpa only [gap,f,g,←Nat.dist_eq_max_sub_min] using near
  exact mem_biUnion.mpr ⟨j,mem_range.mpr jb,mem_biUnion.mpr ⟨k,km,mem_image.mpr ⟨(f,g),geo,product⟩⟩⟩

/-- Transfer a position-uniform diagonal bound to all rational slopes of
height at most Q. Dilation costs exactly uv blocks for the slope u/v. -/
theorem rational_transfer {n a h Q : ℕ} {D W Z : ℝ} (lo : n^2≤a) (Wp : 0≤W) (Zn : 0≤Z)
    (cap : ∀ b : ℕ, n^2≤b → W*((covered n b h D).card:ℝ)≤Z) :
    W*((losses n a h Q D).card:ℝ)≤(Q:ℝ)^4*Z := by
  let M := slopes Q
  let part := fun s : Pair => (interval a h).filter (close n s.1 s.2 D)
  have one (s : Pair) (hs : s∈M) : W*((part s).card:ℝ)≤(s.1*s.2:ℕ)*Z := by
    obtain ⟨u,v⟩ := mem_product.mp hs
    let b := s.1*s.2
    have bp : 1≤b := Nat.mul_pos (mem_Icc.mp u).1 (mem_Icc.mp v).1
    have sub := scaled_cover (a:=a) (h:=h) (n:=n) (D:=D) (mem_Icc.mp u).1 (mem_Icc.mp v).1
    have card := (card_le_card sub).trans card_biUnion_le
    rw [card_image_of_injective _ (fun _ _ eqn => Nat.eq_of_mul_eq_mul_left bp eqn)] at card
    have rcard : ((part s).card:ℝ)≤∑j∈range b,((covered n (b*a+j*h) h D).card:ℝ) := by exact_mod_cast card
    have upper (j : ℕ) (_ : j∈range b) := cap (b*a+j*h)
      (by nlinarith only [lo,Nat.mul_le_mul_right a bp] : n^2≤b*a+j*h)
    have sum := sum_le_sum upper
    rw [←mul_sum,sum_const,card_range,nsmul_eq_mul] at sum
    exact (mul_le_mul_of_nonneg_left rcard Wp).trans sum
  have cover : losses n a h Q D⊆M.biUnion part := by
    intro m hm; obtain ⟨row,s,hs,hit⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨row,hit⟩⟩
  have c : ((losses n a h Q D).card:ℝ)≤∑s∈M,((part s).card:ℝ) := by exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have per (s : Pair) (hs : s∈M) : W*((part s).card:ℝ)≤(Q:ℝ)^2*Z := by
    obtain ⟨p,q⟩ := mem_product.mp hs
    have bound := Nat.mul_le_mul (mem_Icc.mp p).2 (mem_Icc.mp q).2
    exact (one s hs).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.1*s.2≤Q^2 by simpa [pow_two] using bound)) Zn)
  have sum := sum_le_sum per
  have mc : M.card=Q^2 := by simp [M,slopes,pow_two]
  rw [←mul_sum,sum_const,mc,nsmul_eq_mul,Nat.cast_pow] at sum
  exact (mul_le_mul_of_nonneg_left c Wp).trans (sum.trans_eq (by ring))

def away (n a h Q : ℕ) (D : ℝ) :=
  squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ)) \ losses n a h Q D

/-- Simultaneous avoidance for Q allowed to grow with n. The absolute
constants in the count and distance are independent of Q. -/
theorem rational_supply : ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a h Q : ℕ, n^2≤a → a+h<(n+1)^2 → ((n:ℝ)+1)^(133/135:ℝ)≤h →
    1≤Q → (Q:ℝ)^8≤((n:ℝ)+1)^(1/4:ℝ) →
    let D := δ/(Q:ℝ)^4*sqrt h
    c*h≤((away n a h Q D).card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨b,bp,H⟩ := subrows_power
  obtain ⟨δ,dp,M⟩ := weighted_diagonal (e:=133/135) (t:=1/4) (ε:=b/2) (by norm_num) (by positivity)
  refine ⟨b/2,δ,by positivity,dp,?_⟩
  filter_upwards [H,M] with n main cap
  intro a h Q lo hi len q1 big D
  let x := (n:ℝ)+1
  let V := (Q:ℝ)^4
  have V1 : 1≤V := one_le_pow₀ (by exact_mod_cast q1)
  have Vp := zero_lt_one.trans_le V1
  have mv : V^2≤x^(1/4:ℝ) := by simpa only [V,←pow_mul] using big
  have lp := log_nonneg (show 1≤x by dsimp only [x]; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have width : h≤2*n := by nlinarith only [lo,hi]
  have local_bound (a' : ℕ) (ha : n^2≤a') := cap V V1 mv a' h ha width len
  have transfer := rational_transfer (h:=h) (Q:=Q) (D:=D) lo (mul_nonneg Vp.le lp)
    (show 0≤b/2*(h:ℝ) by positivity) (fun a' ha => by
      have bound := local_bound a' ha
      change V*((covered n a' h D).card:ℝ)*log x≤b/2*h at bound
      linarith only [bound])
  let G := squarefreeThree a h (x^(20/81:ℝ))
  let E := losses n a h Q D
  have bad : (E.card:ℝ)*log x≤b/2*h := by
    apply le_of_mul_le_mul_left (a:=V) _ Vp
    change V*log x*(E.card:ℝ)≤V*(b/2*h) at transfer
    linarith only [transfer]
  have count : G.card≤(G\E).card+E.card := by
    exact (card_le_card (show G⊆(G\E)∪E by
      intro m hm; by_cases he : m∈E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hm,he⟩))).trans (card_union_le ..)
  have c : (G.card:ℝ)≤((G\E).card:ℝ)+E.card := by exact_mod_cast count
  have mass := main a h lo hi len
  change b*h≤(G.card:ℝ)*log x at mass
  change b/2*h≤((G\E).card:ℝ)*log x
  linarith only [mass,bad,mul_le_mul_of_nonneg_right c lp]

def lastTwo (l : List ℕ) : Option Pair :=
  match l.reverse with
  | r::q::_ => some (q,r)
  | _ => none

private theorem list_factors {l : List ℕ} {q r : ℕ} (len : l.length≤3)
    (pr : ∀p∈l,p.Prime) (ord : l.Pairwise (·≤·)) (pair : lastTwo l=some (q,r)) :
    ∃k : ℕ, (k=1 ∨ k.Prime) ∧ k≤q ∧ q≤r ∧ q.Prime ∧ r.Prime ∧ l.prod=k*q*r := by
  rcases l with _|⟨a,l⟩
  · simp [lastTwo] at pair
  rcases l with _|⟨b,l⟩
  · simp [lastTwo] at pair
  rcases l with _|⟨c,l⟩
  · simp [lastTwo] at pair
    obtain ⟨rfl,rfl⟩ := pair
    have pp := pr a (by simp)
    exact ⟨1,Or.inl rfl,pp.pos,(List.pairwise_cons.mp ord).1 b (by simp),
      pp,pr b (by simp),by simp⟩
  rcases l with _|⟨d,l⟩
  · simp [lastTwo] at pair
    obtain ⟨rfl,rfl⟩ := pair
    exact ⟨a,Or.inr (pr a (by simp)),(List.pairwise_cons.mp ord).1 b (by simp),
      (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 c (by simp),
      pr b (by simp),pr c (by simp),by simp [Nat.mul_assoc]⟩
  · simp at len
    omega

theorem away_spec {n a h Q m : ℕ} {D : ℝ} (hi : a+h<(n+1)^2) (hm : m∈away n a h Q D) :
    m∈squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ)) ∧
    ∀ q r : ℕ, lastTwo m.primeFactorsList=some (q,r) → ∀s∈slopes Q,
      D<(Nat.dist (s.1*q) (s.2*r):ℕ) := by
  obtain ⟨good,miss⟩ := mem_sdiff.mp hm
  refine ⟨good,?_⟩
  intro q r paired s hs
  have len := (mem_filter.mp (mem_filter.mp good).1).2
  have mem := (mem_filter.mp (mem_filter.mp (mem_filter.mp good).1).1).1
  obtain ⟨low,high⟩ := mem_Ioc.mp mem
  obtain ⟨k,tag,kq,qr,qp,rp,val⟩ := list_factors len (fun _ pp => Nat.prime_of_mem_primeFactorsList pp)
    (Nat.primeFactorsList_sorted m).pairwise paired
  rw [Nat.prod_primeFactorsList (by omega : m≠0)] at val
  have km : k∈cofactors n := by
    rcases tag with eqn|pp
    · exact mem_insert.mpr (Or.inl eqn)
    · exact mem_insert.mpr (Or.inr (Nat.mem_primesLE.mpr
        ⟨small_cofactor kq qr val (high.trans_lt hi),pp⟩))
  exact lt_of_not_ge fun near => miss (mem_filter.mpr ⟨mem,s,hs,k,km,q,r,qp.pos,rp.pos,val,near⟩)

/-- The statement in terms of the actual largest two prime factors,
without the auxiliary lattice-point cover in the conclusion. -/
theorem prime_factor_separation : ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a h Q : ℕ, n^2≤a → a+h<(n+1)^2 → ((n:ℝ)+1)^(133/135:ℝ)≤h →
    1≤Q → (Q:ℝ)^8≤((n:ℝ)+1)^(1/4:ℝ) →
    let G := squarefreeThree a h (((n:ℝ)+1)^(20/81:ℝ))
    let T := G.filter (fun m => ∀ q r : ℕ, lastTwo m.primeFactorsList=some (q,r) →
      ∀s∈slopes Q, δ/(Q:ℝ)^4*sqrt h<(Nat.dist (s.1*q) (s.2*r):ℕ))
    c*h≤(T.card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨c,δ,cp,dp,H⟩ := rational_supply
  refine ⟨c,δ,cp,dp,?_⟩
  filter_upwards [H] with n main
  intro a h Q lo hi len q1 qmax G T
  have sub : away n a h Q (δ/(Q:ℝ)^4*sqrt h)⊆T := fun m hm => mem_filter.mpr (away_spec hi hm)
  exact (main a h Q lo hi len q1 qmax).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])))

#print axioms prime_factor_separation
end LocalLegendre.RotatedFactors
