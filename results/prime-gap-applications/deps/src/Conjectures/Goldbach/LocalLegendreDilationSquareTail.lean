import Conjectures.Goldbach.LocalLegendreDilationDivisor
import Mathlib.Data.Nat.Factorization.Root

/-! Count incidences, with multiplicity, of large square divisors in a
window starting at a square. Each cofactor occurs at most once per bin. -/
noncomputable section
open Finset
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def roots (n : ℕ) := (Nat.floorRoot 2 n).divisors
def largeRoots (n B : ℕ) := (roots n).filter (B < ·)

theorem mem_roots {n d : ℕ} (np : 0 < n) : d∈roots n ↔ d^2∣n := by
  simp [roots,Nat.mem_divisors,Nat.pow_dvd_iff_dvd_floorRoot,np.ne']

private theorem separated {N c d e : ℕ} (left : N^2<c*d^2) (lt : d<e) :
    c*d^2+N<c*e^2 := by
  have cp : 1≤c := by
    by_cases z : c=0
    · simp [z] at left
    · omega
  have cd : N<c*d := by
    by_contra! short
    have one : c≤c^2 := Nat.le_self_pow (by decide) _
    have sq := Nat.pow_le_pow_left short 2
    rw [mul_pow] at sq
    nlinarith only [Nat.mul_le_mul_right (d^2) one,sq,left]
  have step := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_of_lt lt) 2)
  nlinarith only [step,cd,cp]

theorem incidence_bound {N k B : ℕ} (np : 0 < N) (cut : N^2+k≤B^3) :
    (∑i∈range k, (largeRoots (N^2+i+1) B).card) ≤ B*(k/N+1) := by
  let S := (range k).sigma fun i => largeRoots (N^2+i+1) B
  let T := Icc 1 B ×ˢ range (k/N+1)
  let tag (z : Σ _ : ℕ, ℕ) := ((N^2+z.1+1)/z.2^2,z.1/N)
  have props (z : Σ _ : ℕ, ℕ) (hz : z∈S) :
      z.1<k ∧ B<z.2 ∧ 0<(tag z).1 ∧ (tag z).1*z.2^2=N^2+z.1+1 ∧ (tag z).1≤B := by
    obtain ⟨idx,rt⟩ := mem_sigma.mp hz
    have ik := mem_range.mp idx
    obtain ⟨root,large⟩ := mem_filter.mp rt
    have pos : 0<N^2+z.1+1 := by omega
    have dv := (mem_roots pos).mp root
    have eqn := Nat.div_mul_cancel dv
    change (tag z).1*z.2^2=N^2+z.1+1 at eqn
    have cp : 0<(tag z).1 := by by_contra! h; rw [show (tag z).1=0 by omega,zero_mul] at eqn; omega
    refine ⟨ik,large,cp,eqn,?_⟩
    by_contra! big
    have v := Nat.mul_le_mul big (Nat.pow_le_pow_left (show B+1≤z.2 by omega) 2)
    nlinarith only [v,cut,eqn,ik,sq_nonneg (B:ℤ)]
  have inject : S.card≤T.card := by
    apply card_le_card_of_injOn tag
    · intro z hz
      obtain ⟨ik,_,cp,_,bound⟩ := props z hz
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨cp,bound⟩,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ik.le))⟩
    · rintro ⟨i,d⟩ h₁ ⟨j,e⟩ h₂ eqn
      obtain ⟨_,_,_,a,_⟩ := props _ h₁
      obtain ⟨_,_,_,b,_⟩ := props _ h₂
      have eqc := congrArg Prod.fst eqn
      have eqb := congrArg Prod.snd eqn
      change i/N=j/N at eqb
      rw [←eqc] at b
      let c := (tag ⟨i,d⟩).1
      change c*d^2=N^2+i+1 at a
      change c*e^2=N^2+j+1 at b
      have il := Nat.div_mul_le_self i N
      have jl := Nat.div_mul_le_self j N
      have iu := Nat.lt_mul_div_succ i np
      have ju := Nat.lt_mul_div_succ j np
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm N] at iu ju
      rw [←eqb] at jl ju
      have same : d=e := by
        rcases lt_trichotomy d e with lt|eq|gt
        · have sep := separated (show N^2<c*d^2 by omega) lt; omega
        · exact eq
        · have sep := separated (show N^2<c*e^2 by omega) gt; omega
      subst e; have : i=j := by omega
      subst j; rfl
  simpa [S,T,card_sigma] using inject

#print axioms incidence_bound
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
