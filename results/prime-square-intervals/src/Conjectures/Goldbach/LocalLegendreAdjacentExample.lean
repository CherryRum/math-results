module

public import Conjectures.Goldbach.LocalLegendreAdjacentWitness
public import Conjectures.Goldbach.LocalGoldbachTranslateCover

@[expose] public section
namespace LocalLegendre.AdjacentExample
open LocalGoldbach.TranslateCover EllipticCertificate
set_option maxRecDepth 100000

def n : ℕ := 10^20+160
def h : ℕ := 21
def m : ℕ := n^2+h^2
def M : ℕ := n^2+(h+1)^2
def R : ℕ := 31606053911822489713
private def root : ℕ := 1904761904761904767947619047619047623924
private def Q : XY := (4375630267573063624976239868683143737301,242438557438617881936229805007193401796)
private def parts : List ℕ := [1657, 1721, 2273, 4876042273]
private def allParts : List ℕ := [2, 2, 281, 1657, 1721, 2273, 16993, 694541, 23850389, 4876042273]
private def nodes : Array Row := #[
  ⟨2, 0, []⟩,
  ⟨3, 2, [0]⟩,
  ⟨5, 2, [0, 0]⟩,
  ⟨7, 3, [0, 1]⟩,
  ⟨11, 2, [0, 2]⟩,
  ⟨13, 2, [0, 0, 1]⟩,
  ⟨17, 3, [0, 0, 0, 0]⟩,
  ⟨19, 2, [0, 1, 1]⟩,
  ⟨23, 5, [0, 4]⟩,
  ⟨29, 2, [0, 0, 3]⟩,
  ⟨41, 6, [0, 0, 0, 2]⟩,
  ⟨43, 3, [0, 1, 3]⟩,
  ⟨59, 2, [0, 9]⟩,
  ⟨71, 7, [0, 2, 3]⟩,
  ⟨211, 2, [0, 1, 2, 3]⟩,
  ⟨281, 3, [0, 0, 0, 2, 3]⟩,
  ⟨1657, 11, [0, 0, 0, 1, 1, 8]⟩,
  ⟨1721, 3, [0, 0, 0, 2, 11]⟩,
  ⟨2273, 3, [0, 0, 0, 0, 0, 13]⟩,
  ⟨16993, 10, [0, 0, 0, 0, 0, 1, 1, 12]⟩,
  ⟨298777, 5, [0, 0, 0, 1, 12, 14]⟩,
  ⟨350741, 3, [0, 0, 2, 5, 7, 13]⟩,
  ⟨694541, 2, [0, 0, 2, 3, 4, 4, 10]⟩,
  ⟨2987771, 2, [0, 2, 20]⟩,
  ⟨23850389, 2, [0, 0, 6, 21]⟩,
  ⟨4876042273, 5, [0, 0, 0, 0, 0, 1, 6, 23]⟩]

private theorem checked : (List.range nodes.size).all (passes nodes)=true := by decide +kernel
private def indices : List ℕ := [0, 0, 15, 16, 17, 18, 19, 22, 24, 25]
private theorem all_prime (q : ℕ) (mem : q∈allParts) : q.Prime := by
  rw [show allParts=indices.map (fun i => (row nodes i).p) by decide] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact certified_rows checked (List.all_eq_true.mp
    (by decide : indices.all (fun i => decide (i<nodes.size))=true) i hi |> of_decide_eq_true)

/-- The largest prime divisor of the complete proposed order is under
five billion. Four certified prime factors together provide the witness. -/
theorem maximum_factor : Nat.Prime 4876042273 ∧ 4876042273∣M ∧
    ∀ q : ℕ, q.Prime → q∣M → q≤4876042273 := by
  refine ⟨all_prime _ (by decide),by decide,?_⟩
  intro q pq dv
  rw [show M=allParts.prod by decide] at dv
  obtain ⟨f,hf,d⟩ := pq.prime.dvd_prod_iff.mp dv
  have eq := (Nat.prime_dvd_prime_iff_eq pq (all_prime f hf)).mp d
  subst f
  exact of_decide_eq_true (List.all_eq_true.mp
    (by decide : allParts.all (fun f => decide (f≤4876042273))=true) q hf)

/-- The finite computation proves primality using a curve, then recovers its
exact group cardinal and the modulus of the complete Jacobi trace. -/
theorem witness : m.Prime ∧ n^2 < m ∧ m < (n+1)^2 ∧
    (JacobiTrace.trace m).natAbs=42 ∧
    ∃ _ : Fact m.Prime, (curve (R:=ZMod m) 121 0).IsElliptic ∧
      Nat.card (curve (R:=ZMod m) 121 0).Point=M ∧
      ∃ P : (curve (R:=ZMod m) 121 0).Point, addOrderOf P=R := by
  have prime (f : ℕ) (hf : f∈parts) := all_prime f (List.all_eq_true.mp
    (by decide : parts.all (fun q => decide (q∈allParts))=true) f hf |> of_decide_eq_true)
  obtain ⟨field,P,order⟩ := QuarticCertificate.certified prime
    (by decide +kernel : QuarticCertificate.check m 121 root R Q parts=true)
  let _ : Fact m.Prime := field
  have tr := (JacobiTrace.exact_leg (n:=n) (h:=h) (by decide) (by decide) (by decide)).mp field.out
  have sz := AdjacentWitness.identify (n:=n) (h:=h) (g:=11) (p:=m) (R:=R) (by decide : m≠2) rfl (by decide)
    ((ZMod.natCast_eq_zero_iff 11 m).not.mpr (by decide)) (by decide : R∣M) (by decide) P order
  exact ⟨field.out,by decide,by decide,tr,field,elliptic_model (by decide),sz,P,order⟩

#print axioms witness
#print axioms maximum_factor
end LocalLegendre.AdjacentExample
