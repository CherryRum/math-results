import RunToyakoFinal
noncomputable section
namespace LocalLegendre.RunToyako
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)

open RunWarusawa (variance dev)

open RunHiziridake (Family moment rangeRow)

open RunHokendake (dyad diff)
open RunSaroma (discrepancy)
variable {F E h t : ℕ}

open RunMashu (full windows)

open RunAkan (apart)
variable {c z : ℕ}

open RunYakushidake (first second mass band Fits)
open RunSaroma (inner jump fluct raw meanLine)
open RunKuttara (Strip)
open RunKussharo (high low finalCost)
variable {G : ℕ → ℝ}

open RunShikotsu (part Prepared budget rating rightBand geometric)
open RunAbashiri (Frame)


def price (j : ℕ) := budget+(budget+2.5)*(j:ℝ)

theorem logarithmic (g : Prepared n (2^k) K (d*2^j)) (h : (2^k)^2≤ d)
    (q : n^2≤ a) (u : b≤2*n^2) (f : Frame n (2^k) M a b)
    (m : 0<M) (v : M≤ d*2^j) (s : (M:ℝ)^2≤(↑(d*2^j:ℕ):ℝ)*(log n)^2)
    (t : (↑(d*2^j:ℕ):ℝ)*M*log n≤ n) :
    |mass n (2^k) d a b-(d:ℝ)*meanLine n (2^k) a b|≤
      price j*RunAbashiri.unitCost n d := by
  have p : 0< n := (by have := g.pos;positivity : 0<8*2^k*(d*2^j)).trans_le g.room
  have l : 0< d := (by positivity : 0<(2^k)^2).trans_le h
  exact RunKussharo.transfer p f t
    (fun _ r y => RunShikotsu.lower g (l.trans_le r) y)
    (fun _ r y => RunShikotsu.upper g y.le (h.trans r) q (f.order.trans u))
    (fun _ r y => RunShikotsu.upper g y.le (h.trans r) (q.trans f.order) u)
    (terminal g q u f m v s)

#print axioms logarithmic
end LocalLegendre.RunToyako
