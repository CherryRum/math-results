import Conjectures.Goldbach.LocalLegendreDilationPrimePanelSaving
noncomputable section
namespace LocalLegendre.RunSatsumaiwojima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z w : ℕ}
open BlockTrace.HalfHaar.Dilation.SquareTail.Panel (allPrimePairs mem_physical Lattice all_prime_panel_saving)

def row (n : ℕ) := Finset.Ico (n^2) ((n+1)^2)
def rest (n : ℕ) := (row n).filter (fun x => ¬x.Prime)
def heavy (n t : ℕ) := (rest n).filter
  (fun x => n^2< x ∧ 64*n^2< x.minFac^3 ∧ x.minFac≤ t)
def layer (n t w : ℕ) := (heavy n t).filter (fun x => w< x.minFac)
def pair (x : ℕ) : Lattice := ⟨x.minFac,x/x.minFac⟩

theorem back (x : ℕ) : (pair x).1*(pair x).2=x :=
  Nat.mul_div_cancel' (Nat.minFac_dvd x)

theorem locate (h : x∈rest n) (s : 2≤ n) :
    n^2≤ x ∧ x≤ n^2+2*n ∧ 2≤ x.minFac ∧ x.minFac≤ n ∧ x.minFac.Prime := by
  obtain ⟨e,d⟩ := Finset.mem_filter.mp h
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp e
  have u : 1< x := by nlinarith only [s,a]
  have c := Nat.minFac_prime u.ne'
  refine ⟨a,by nlinarith only [b],c.two_le,?_,c⟩
  have t := (Nat.minFac_sq_le_self (by omega) d).trans_lt b
  by_contra! j
  exact t.not_ge (Nat.pow_le_pow_left j 2)

theorem companion (s : 2≤ n) (h : x∈heavy n t) : Nat.Prime (x/x.minFac) := by
  obtain ⟨e,_,a,_⟩ := Finset.mem_filter.mp h
  obtain ⟨l,u,q,_,_⟩ := locate e s
  have f : 0< x := by nlinarith only [l,s]
  have b := Nat.minFac_le_div f (Finset.mem_filter.mp e).2
  have k : 2≤ x/x.minFac := q.trans b
  have r := Nat.minFac_prime (show x/x.minFac≠1 by omega)
  have v : x.minFac*(x/x.minFac)=x := back x
  have w : x.minFac≤(x/x.minFac).minFac := Nat.minFac_le_of_dvd r.two_le
    (dvd_trans (Nat.minFac_dvd _) (show x/x.minFac∣x from ⟨x.minFac,by rw [mul_comm,v]⟩))
  by_contra d
  have j := (Nat.pow_le_pow_left w 2).trans (Nat.minFac_sq_le_self (by omega) d)
  have m := Nat.mul_le_mul_left x.minFac j
  rw [v] at m
  nlinarith only [m,s,a,u]

theorem layerCard (s : 2≤ n) (l : t≤2*w) :
    (layer n t w).card ≤ (allPrimePairs n w).card := by
  apply Finset.card_le_card_of_injOn pair
  · intro x g
    obtain ⟨h,b⟩ := Finset.mem_filter.mp g
    obtain ⟨e,a,_,c⟩ := Finset.mem_filter.mp h
    obtain ⟨_,u,_,_,i⟩ := locate e s
    apply Finset.mem_filter.mpr
    refine ⟨mem_physical.mpr ⟨b,c.trans l,?_,?_⟩,i,companion s h⟩
    · exact a.trans_eq (back x).symm
    exact (back x).le.trans u
  intro x _ y _ e
  exact (back x).symm.trans ((congrArg (fun a : Lattice => a.1*a.2) e).trans (back y))

#print axioms back
#print axioms locate
#print axioms companion
#print axioms layerCard
end LocalLegendre.RunSatsumaiwojima
