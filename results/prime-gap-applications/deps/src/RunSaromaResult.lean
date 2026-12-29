import RunSaromaParts
noncomputable section
namespace LocalLegendre.RunSaroma
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}


def discrepancy (n a b : ℕ) := count a b*log n-((b:ℝ)-a)
def jump (n x d i : ℕ) := discrepancy n (x/(i+d)) (x/i)
def floorLoss (a b i : ℕ) := (i:ℝ)*length a b i-((b:ℝ)-a)

theorem interval (y : a≤ b) (p : 0< i) :
    second n a b i-second n a b (i+d)=
      jump n b d i-jump n a d i+(length a b i-length a b (i+d)) := by
  have u (m : ℕ) : m/(i+d)≤ m/i := Nat.div_le_div_left (by omega) p
  have l := addCount (u a) (show a/i≤ b/i from Nat.div_le_div_right y)
  have r := addCount (show a/(i+d)≤ b/(i+d) from Nat.div_le_div_right y) (u b)
  unfold jump discrepancy RunYakushidake.second RunYakushidake.length
  linarith only [congrArg (fun x => x*log n) (l.symm.trans r)]

theorem transform (y : a≤ b) (p : 0< i) :
    raw n a b i-raw n a b (i+d)=
      (i:ℝ)*(jump n b d i-jump n a d i)+
      (floorLoss a b i-floorLoss a b (i+d))-
      d*(second n a b (i+d)-length a b (i+d)) := by
  unfold raw floorLoss
  rw [Nat.cast_add]
  linarith only [congrArg (fun x => (i:ℝ)*x) (interval (n:=n) (d:=d) y p)]

theorem layer (n F d a b : ℕ) (y : a≤ b) :
    2*centered n F d a b-centered n F (2*d) a b=
    (∑i∈inner n F d,fluct n d i*((i:ℝ)*(jump n b d i-jump n a d i)+
      (floorLoss a b i-floorLoss a b (i+d))-
      d*(second n a b (i+d)-length a b (i+d))))+
      (∑i∈rightEnd n F d,fluct n d i*raw n a b i)-
      (∑i∈leftEnd n F d,fluct n d (i-d)*raw n a b i) := by
  rw [diff,parts]
  congr 2
  refine sum_congr rfl fun i l => ?_
  have p : 0< i := (Nat.zero_le _).trans_lt (mem_Ioc.mp (interior l).1).1
  rw [transform y p]

#print axioms interval
#print axioms transform
#print axioms layer
end LocalLegendre.RunSaroma
