module

public import Conjectures.Goldbach.LocalLegendreEllipticBinary

@[expose] public section
namespace LocalLegendre.EllipticCertificate.Projective
open WeierstrassCurve.Affine

structure Coords (R : Type*) where
  x : R
  y : R
  z : R
  deriving DecidableEq

def affine {R : Type*} [NatCast R] [One R] (P : XY) : Coords R := ⟨P.1,P.2,1⟩

def next {R : Type*} [CommRing R] (U : Coords R) (num den sumX : R) : Coords R :=
  let nx := U.z*num^2-sumX*den^2
  ⟨den*nx,num*(U.x*den^2-nx)-U.y*den^3,U.z*den^3⟩

/-- Homogeneous coordinates x=X/Z, y=Y/Z, with a fixed affine addend. -/
def move {R : Type*} [CommRing R] (A : ℕ) (P : XY) (dbl : Bool) (U : Coords R) : Coords R :=
  if dbl then next U (3*U.x^2+A*U.z^2) (2*U.y*U.z) (2*U.x)
  else next U (U.y-P.2*U.z) (U.x-P.1*U.z) (U.x+P.1*U.z)

def trace {R : Type*} [CommRing R] (A : ℕ) (P : XY) (U : Coords R) : List Bool → Coords R
  | [] => U
  | op::ops => trace A P (move A P op U) ops

def scalar (k : ℕ) : List Bool → ℕ
  | [] => k
  | op::ops => scalar (if op then 2*k else k+1) ops

private theorem formulas {F : Type*} [Field F] (U : Coords F) (a b c : F)
    (out : (next U a b c).z ≠ 0) :
    U.z≠0 ∧ b≠0 ∧
    (next U a b c).x/(next U a b c).z=(a/b)^2-c/U.z ∧
    (next U a b c).y/(next U a b c).z=
      (a/b)*(U.x/U.z-(next U a b c).x/(next U a b c).z)-U.y/U.z := by
  change U.z*b^3≠0 at out
  have uz := left_ne_zero_of_mul out
  have den : b≠0 := fun h => out (by rw [h]; simp)
  refine ⟨uz,den,?_,?_⟩ <;> dsimp [next] <;> field_simp

private def Represents {q : ℕ} [Fact q.Prime] (A B : ℕ) (U : Coords (ZMod q))
    (pt : (curve (R:=ZMod q) A B).Point) : Prop :=
  ∃ h : (curve (R:=ZMod q) A B).Nonsingular (U.x/U.z) (U.y/U.z),
    pt=Point.some _ _ h

private theorem step_sound {q A B : ℕ} [Fact q.Prime] {U : Coords (ZMod q)} {P : XY}
    (ph : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2)
    {pt : (curve (R:=ZMod q) A B).Point} (rep : Represents A B U pt)
    (dbl : Bool) (out : (move A P dbl U).z≠0) :
    Represents A B (move A P dbl U) (if dbl then 2 • pt else pt+Point.some _ _ ph) := by
  let W := curve (R:=ZMod q) A B
  obtain ⟨uh,rfl⟩ := rep
  have finish (x y : ZMod q) (vh : W.Nonsingular x y) (V : Coords (ZMod q))
      (s : ZMod q) (ok : ¬(U.x/U.z=x ∧ U.y/U.z=W.negY x y))
      (sl : W.slope (U.x/U.z) x (U.y/U.z) y=s)
      (hx : V.x/V.z=s^2-U.x/U.z-x)
      (hy : V.y/V.z=s*(U.x/U.z-V.x/V.z)-U.y/U.z) :
      Represents A B V (Point.some _ _ uh + Point.some _ _ vh) := by
    have X : W.addX (U.x/U.z) x (W.slope (U.x/U.z) x (U.y/U.z) y)=V.x/V.z := by
      rw [sl]; simpa [addX,W,curve] using hx.symm
    have Y : W.addY (U.x/U.z) x (U.y/U.z) (W.slope (U.x/U.z) x (U.y/U.z) y)=V.y/V.z := by
      rw [addY,negY,negAddY,X,sl,hy]
      dsimp [W,curve]; ring
    unfold Represents
    rw [←X,←Y]
    exact ⟨_,Point.add_some ok⟩
  cases dbl with
  | false =>
    change (next U (U.y-P.2*U.z) (U.x-P.1*U.z) (U.x+P.1*U.z)).z≠0 at out
    obtain ⟨uz,den,hx,hy⟩ := formulas _ _ _ _ out
    have neq : U.x/U.z≠P.1 := fun h => den (sub_eq_zero.mpr ((div_eq_iff uz).mp h))
    apply finish _ _ ph _ _ (fun h => neq h.1) _ _ hy
    · rw [slope_of_X_ne neq]
      field_simp
    · rw [hx]; field_simp; ring
  | true =>
    change (next U (3*U.x^2+A*U.z^2) (2*U.y*U.z) (2*U.x)).z≠0 at out
    obtain ⟨uz,den,hx,hy⟩ := formulas _ _ _ _ out
    have vert : U.y/U.z≠W.negY (U.x/U.z) (U.y/U.z) := by
      simp only [W,curve,negY,zero_mul,sub_zero]; intro e
      apply den
      have eq := (div_eq_zero_iff.mp (by linear_combination sub_eq_zero.mpr e :
        (2*U.y)/U.z=0)).resolve_right uz
      rw [eq,zero_mul]
    simp only [ite_true,two_nsmul]
    apply finish _ _ uh _ _ (fun h => vert h.2) _ _ hy
    · rw [slope_of_Y_ne rfl vert]
      simp only [W,curve,negY,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
      field_simp; ring
    · rw [hx]; ring

private theorem move_unit {q A : ℕ} [Fact q.Prime] (P : XY) (op : Bool)
    (U : Coords (ZMod q)) (out : (move A P op U).z≠0) : U.z≠0 := by
  cases op <;> exact left_ne_zero_of_mul out

private theorem trace_unit {q A : ℕ} [Fact q.Prime] (P : XY) (ops : List Bool)
    (U : Coords (ZMod q)) (out : (trace A P U ops).z≠0) : U.z≠0 := by
  induction ops generalizing U with
  | nil => exact out
  | cons op ops ih => exact move_unit P op U (ih _ out)

private theorem trace_sound {q A B : ℕ} [Fact q.Prime] {P : XY}
    (ph : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2)
    (ops : List Bool) (k : ℕ) (U : Coords (ZMod q))
    (rep : Represents A B U (k • Point.some _ _ ph)) (out : (trace A P U ops).z≠0) :
    Represents A B (trace A P U ops) (scalar k ops • Point.some _ _ ph) := by
  induction ops generalizing U k with
  | nil => exact rep
  | cons op ops ih =>
    apply ih _ _ _ out
    have mid := trace_unit P ops _ out
    have step := step_sound ph rep op mid
    cases op <;> simpa [mul_smul,succ_nsmul] using step

def mapCoords {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (U : Coords R) :
    Coords S := ⟨f U.x,f U.y,f U.z⟩

private theorem map_move {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : ℕ) (P : XY) (U : Coords R) (op : Bool) :
    mapCoords f (move A P op U)=move A P op (mapCoords f U) := by
  cases op <;> simp [mapCoords,move,next,map_ofNat]

theorem trace_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : ℕ) (P : XY) (U : Coords R) (ops : List Bool) :
    mapCoords f (trace A P U ops)=trace A P (mapCoords f U) ops := by
  induction ops generalizing U with
  | nil => rfl
  | cons op rest ih => rw [trace,ih,map_move,trace]

theorem trace_append {R : Type*} [CommRing R] (A : ℕ) (P : XY) (U : Coords R)
    (a b : List Bool) : trace A P U (a++b)=trace A P (trace A P U a) b := by
  induction a generalizing U with
  | nil => rfl
  | cons h a ih => simpa only [List.cons_append,trace] using ih (move A P h U)

def bits (r : ℕ) : List Bool := (List.range (Nat.log 2 (r-1))).reverse.flatMap
  (fun j => if (r-1).testBit j then [true,false] else [true])

def run (m A : ℕ) (P : XY) (ops : List Bool) := trace A P (affine P : Coords (ZMod m)) ops

private theorem run_sound {m A B q : ℕ} [NeZero m] [Fact q.Prime] (d : q∣m) {P : XY}
    (pg : good m A B P=true) {ops : List Bool} {T : Coords (ZMod m)}
    (result : run m A P ops=T) (unit : Nat.Coprime T.z.val m) :
    let f := ZMod.castHom d (ZMod q)
    f T.z≠0 ∧ Represents A B (mapCoords f T) (scalar 1 ops • Point.some _ _ (smooth d pg)) := by
  intro f
  have nz : f T.z≠0 := by
    rw [←ZMod.natCast_zmod_val T.z,map_natCast]; exact cast_unit d unit
  have initial : mapCoords f (affine P : Coords (ZMod m))=affine P := by simp [mapCoords,affine]
  have endpos : mapCoords f T=trace A P (affine P) ops := by rw [←result,run,trace_map,initial]
  have rep : Represents A B (affine P) (1 • Point.some _ _ (smooth d pg)) := by
    simpa [Represents,affine] using (smooth d pg)
  refine ⟨nz,?_⟩
  rw [endpos]
  exact trace_sound _ ops 1 _ rep (by rw [←endpos]; exact nz)

private theorem scalar_twice (e k : ℕ) : scalar k (List.replicate e true)=2^e*k := by
  induction e generalizing k with
  | zero => simp [scalar]
  | succ e ih => rw [List.replicate_succ,scalar,ih,pow_succ]; simp [mul_assoc]

private theorem annihilates {m A B q r : ℕ} [NeZero m] [Fact q.Prime] (d : q∣m)
    {Q : XY} {V : Coords (ZMod m)} (qg : good m A B Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z)) :
    r • Point.some _ _ (smooth d qg)=0 := by
  let f := ZMod.castHom d (ZMod q)
  obtain ⟨vz,nsV,atV⟩ := run_sound d qg chain nonzero
  have vx := congrArg f endX
  have vy := congrArg f endY
  simp only [map_mul,map_natCast,map_neg] at vx vy
  rw [←counter,succ_nsmul]
  change scalar 1 (bits r) • Point.some _ _ (smooth d qg)+_=_
  rw [atV]
  apply Point.add_of_Y_eq
  · exact (div_eq_iff vz).mpr vx
  · simp only [curve,negY,zero_mul,sub_zero]
    exact (div_eq_iff vz).mpr (by rw [neg_mul]; exact vy)

theorem odd_order {m A B q r : ℕ} [NeZero m] [Fact q.Prime] (d : q∣m)
    {Q : XY} {V : Coords (ZMod m)} (rp : r.Prime) (qg : good m A B Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z)) :
    ∃ v : (curve (R:=ZMod q) A B).Point, addOrderOf v=r := by
  have : Fact r.Prime := ⟨rp⟩
  exact ⟨_,addOrderOf_eq_prime (annihilates d qg chain counter nonzero endX endY) (by simp)⟩

/-- A full composite point order, checked after reduction modulo every
prime divisor of the candidate. Only the listed factors need be prime. -/
theorem factored_order {m A B q r : ℕ} [NeZero m] [Fact q.Prime] (d : q∣m)
    {Q : XY} {V : Coords (ZMod m)} (qg : good m A B Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z))
    (fs : List ℕ) (product : fs.prod=r) (primes : ∀ f∈fs, f.Prime)
    (checks : ∀ f∈fs, let ops := bits (r/f+1)
      scalar 1 ops=r/f ∧ (run m A Q ops).z.val.Coprime m) :
    ∃ v : (curve (R:=ZMod q) A B).Point, addOrderOf v=r := by
  refine ⟨Point.some _ _ (smooth d qg),addOrderOf_eq_of_nsmul_and_div_prime_nsmul
    (annihilates d qg chain counter nonzero endX endY) ?_⟩
  intro p pp pd
  rw [←product] at pd
  obtain ⟨f,mem,div⟩ := pp.prime.dvd_prod_iff.mp pd
  have eq := (Nat.prime_dvd_prime_iff_eq pp (primes f mem)).mp div
  subst f
  obtain ⟨count,unit⟩ := checks p mem
  obtain ⟨_,ns,rep⟩ := run_sound d qg rfl unit
  rw [←count,rep]
  simp

theorem prime_from_single_order {m A B r : ℕ} {Q : XY} {V : Coords (ZMod m)}
    (two : 2≤m) (rp : r.Prime) (qg : good m A B Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z))
    (size : 2*m.sqrt+1 < r) : m.Prime := by
  have : NeZero m := ⟨by omega⟩
  apply prime_of_orders (A:=A) (B:=B) (r:=1) (t:=r) two (by simp) (by simpa using size)
  intro q _ d
  obtain ⟨v,hv⟩ := odd_order d rp qg chain counter nonzero endX endY
  exact ⟨0,v,by simp,hv⟩

/-- Certify the field first, then realize the claimed order on a smooth
elliptic curve over that very field. -/
theorem certify_and_realize {m A B r : ℕ} {Q : XY} {V : Coords (ZMod m)}
    (two : 2≤m) (rp : r.Prime) (qg : good m A B Q=true)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z))
    (size : 2*m.sqrt+1 < r) (smoothModel : (16*(4*A^3+27*B^2)).Coprime m) :
    ∃ _ : Fact m.Prime, (curve (R:=ZMod m) A B).IsElliptic ∧
      ∃ x : (curve (R:=ZMod m) A B).Point, addOrderOf x=r := by
  have hp : Fact m.Prime := ⟨prime_from_single_order two rp qg chain counter nonzero endX endY size⟩
  exact ⟨hp,elliptic_model smoothModel,odd_order (dvd_refl m) rp qg chain counter nonzero endX endY⟩

theorem prime_from_endpoints {m A B e r : ℕ} {P Q : XY} {T V : Coords (ZMod m)}
    (two : 2≤m) (rp : r.Prime) (pg : good m A B P=true) (qg : good m A B Q=true)
    (doubles : run m A P (List.replicate e true)=T)
    (live : Nat.Coprime T.z.val m) (vertical : T.y=0)
    (chain : run m A Q (bits r)=V) (counter : scalar 1 (bits r)+1=r)
    (nonzero : Nat.Coprime V.z.val m) (endX : V.x=Q.1*V.z) (endY : V.y= -(Q.2*V.z))
    (cop : (2^(e+1)).Coprime r) (size : 2*m.sqrt+1 < 2^(e+1)*r) : m.Prime := by
  have : NeZero m := ⟨by omega⟩
  apply prime_of_orders (A:=A) (B:=B) two cop size
  intro q _ d
  let p := Point.some _ _ (smooth d pg)
  obtain ⟨_,ns,atT⟩ := run_sound d pg doubles live
  rw [scalar_twice,mul_one] at atT
  change 2^e • p = Point.some _ _ ns at atT
  have alive : 2^e • p≠0 := by rw [atT]; simp
  have dead : 2^(e+1) • p=0 := by
    rw [pow_succ',mul_smul,atT,two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [mapCoords,curve,vertical]
  obtain ⟨v,vo⟩ := odd_order d rp qg chain counter nonzero endX endY
  exact ⟨p,v,addOrderOf_eq_prime_pow alive dead,vo⟩

#print axioms prime_from_single_order
#print axioms prime_from_endpoints
end LocalLegendre.EllipticCertificate.Projective
