import RunNishijimaTable
noncomputable section
namespace LocalLegendre.RunNishijima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}

open RunHahajima (inner outer roof valid family primes defect toad basic)

open RunHahajima (sums products)
open RunHahajima (sum_pair pair)
variable {E R Z : ℕ} {S W : Finset ℕ}

open RunImotojima (fits template band full capacity)

open RunYomejima (base)

variable {F G : Finset ℕ} {h w : ℕ}

open RunIoto (repr complete evens step one pad)

theorem build (a : fits M E) (l : 1≤ k) (g : band M E=∅) (w : table M E k) :
    complete (template M E) (k+1) := by
  intro s e
  obtain ⟨⟨x,y⟩,u,v⟩ := mem_image.mp e
  change x+y=s at v
  have t : x∈template M E := (mem_product.mp u).1
  have b : y∈template M E := (mem_product.mp u).2
  have i := RunImotojima.inside t
  have j := RunImotojima.inside b
  by_cases h : s%2=0
  · exact even a w (by omega) (by omega) h
  have p := RunImotojima.odd_product a (s:=s) (by omega) (by omega) (by omega)
    (by rw [g];simp)
  exact pad (RunImotojima.small a le_rfl (le_trans (by norm_num) a.1))
    (RunIoto.two.mpr p) (by omega)

theorem criterion (a : fits M E) (o : M%2=1) (l : 1≤ k) :
    (∃A, full M E A ∧ complete A (k+1)) ↔ band M E=∅ ∧ table M E k := by
  constructor
  · rintro ⟨A,f,t⟩
    exact ⟨RunIoto.clean a f t,force f o t⟩
  rintro ⟨g,w⟩
  exact ⟨_,RunImotojima.standard a,build a l g w⟩

theorem two_factors (a : fits M E) (o : M%2=1) :
    (∃A, full M E A ∧ toad A) ↔ band M E=∅ ∧ table M E 1 := by
  rw [←criterion a o le_rfl]
  apply exists_congr
  intro A
  apply and_congr_right
  intro f
  constructor
  · exact fun h _ t => RunIoto.two.mpr (h.2.2 t)
  intro c
  exact ⟨⟨_,f.2.1⟩,fun _ v => (RunImotojima.inside (f.1 v)).1,
    fun {_} t => RunIoto.two.mp (c _ t)⟩

theorem sufficient (a : fits M E) (l : 1≤ k) (g : band M E=∅)
    (b : 2*M< base E^k*(E+2)) : complete (template M E) (k+1) := by
  apply build a l g
  intro r y z
  have p := a.2.2
  have t := Nat.mul_le_mul_left (base E^k) (show E+2≤2*r by omega)
  exfalso
  nlinarith only [b,t,z]

#print axioms build
#print axioms criterion
#print axioms two_factors
#print axioms sufficient
end LocalLegendre.RunNishijima
