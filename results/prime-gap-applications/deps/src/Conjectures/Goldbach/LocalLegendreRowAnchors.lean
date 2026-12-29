module

public import Conjectures.Goldbach.LocalLegendreRowLCM

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset

/-- A set of labels is merged exactly. Each remaining block is charged
only for its factor beyond the gcd with that merged value. -/
def envelope (D : Finset ℕ) (b : ℕ → ℕ) (C : ℕ) :=
  C * ∏ d ∈ D, b d / Nat.gcd C (b d)

theorem lcm_dvd_envelope (D : Finset ℕ) (b : ℕ → ℕ) (C : ℕ) :
    D.lcm b ∣ envelope D b C := by
  apply Finset.lcm_dvd
  intro d hd
  have eq : Nat.lcm C (b d)=C*(b d/Nat.gcd C (b d)) := by
    rw [Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]
  apply (Nat.dvd_lcm_right C (b d)).trans
  rw [eq]
  exact Nat.mul_dvd_mul_left C (dvd_prod_of_mem _ hd)

theorem prime_count_of_envelope {n k : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hs : S⊆row n)
    {H : ℕ} (hH : content n S ∣ H) (hpos : H≠0)
    (test : ((n+1)^2)^k*H < mass S) : k < (S.filter Nat.Prime).card := by
  by_contra! hc
  have bd : mass (S.filter Nat.Prime) ≤ ((n+1)^2)^k := by
    calc
      _ ≤ ∏ _m ∈ S.filter Nat.Prime,(n+1)^2 := prod_le_prod fun m hm =>
        (mem_Ioo.mp (mem_filter.mp (hs (mem_filter.mp hm).1)).1).2.le
      _ ≤ _ := by simpa using Nat.pow_le_pow_right (by positivity : 0 < (n+1)^2) hc
  rw [factor_row hn hs] at test
  exact (not_lt_of_ge (Nat.mul_le_mul bd (Nat.le_of_dvd (by omega) hH))) test

/-- The products used by the certificate are also products over short
quotient intervals; no primality predicate on the square gap is needed. -/
def multiples (n d : ℕ) := ((Ioc (n^2/d) ((n^2+2*n)/d)).filter
  fun k => k%2=1).prod fun k => d*k

theorem multiples_eq {n d : ℕ} (hd : 0 < d) (od : Odd d) :
    multiples n d = mass (block (row n) d) := by
  unfold multiples mass
  apply prod_bij (fun k _ => d*k)
  · intro k hk
    obtain ⟨bounds,par⟩ := mem_filter.mp hk
    obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
    have l := (Nat.div_lt_iff_lt_mul hd).mp lo
    have u := (Nat.le_div_iff_mul_le hd).mp hi
    rw [mul_comm k d] at l u
    have sq : (n+1)^2=n^2+2*n+1 := by ring
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,by omega⟩,
      Nat.odd_iff.mp (od.mul (Nat.odd_iff.mpr par))⟩,dvd_mul_right _ _⟩
  · intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left hd e
  · intro m hm
    obtain ⟨h,⟨k,rfl⟩⟩ := mem_filter.mp hm
    obtain ⟨bounds,par⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ioo.mp bounds
    have sq : (n+1)^2=n^2+2*n+1 := by ring
    refine ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using lo),
      (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)⟩,?_⟩,rfl⟩
    exact Nat.odd_iff.mp ((Nat.odd_iff.mpr par).of_dvd_nat (dvd_mul_left _ _))
  · intro _ _; rfl

def estimate (n : ℕ) (anchors : Finset ℕ) :=
  envelope (labels n) (multiples n) (anchors.lcm (multiples n))

theorem content_dvd_estimate (n : ℕ) (anchors : Finset ℕ) :
    content n (row n) ∣ estimate n anchors := by
  have eq : content n (row n)=(labels n).lcm (multiples n) := by
    apply Finset.lcm_congr rfl
    intro d hd
    obtain ⟨h,p⟩ := mem_filter.mp hd
    have h3 := (mem_Icc.mp h).1
    exact (multiples_eq (by omega) (p.odd_of_ne_two (by omega))).symm
  rw [eq]; exact lcm_dvd_envelope ..

theorem certified_count {n k : ℕ} (hn : 2 ≤ n) (anchors : Finset ℕ)
    (nz : estimate n anchors≠0) (test : ((n+1)^2)^k*estimate n anchors < mass (row n)) :
    k < ((row n).filter Nat.Prime).card :=
  prime_count_of_envelope hn (fun _ h => h) (content_dvd_estimate n anchors) nz test

#print axioms certified_count
end LocalGoldbach.RowLCM
