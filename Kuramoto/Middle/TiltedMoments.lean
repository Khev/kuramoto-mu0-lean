import Kuramoto.Middle.TiltedAssembly
/-! Exact vertex/width/concave-deficit matches for the seven integer moments. -/
namespace Kuramoto.Middle.TiltedMoments
open Kuramoto.Near Mu0 Finset

def massQ (p : Poly.Point) : Fin 4 → ℚ :=
  ![1-(p.x:ℚ)/p.d-(p.y:ℚ)/p.d-(p.z:ℚ)/p.d,(p.x:ℚ)/p.d,(p.y:ℚ)/p.d,(p.z:ℚ)/p.d]
def debitQ (p : Poly.Point) (j : Fin 4) : ℚ :=
  let A := (p.x:ℚ)/p.d
  let B := (p.y:ℚ)/p.d
  let M := if j=1 then A else B
  M*((6929077063695863/10^16:ℚ)-M)-(1-A-B)^2/2
def widthQ (b : Poly.Box) (e : Bool) : ℚ := ((if e then b.hi else b.lo:ℚ)/10000)^2

def check (b : Poly.Box) (j : Fin 4) (ms : Bool → Fin b.vs.length → TiltedScalar.Moment) : Bool :=
  decide (∀ e i, 0<(ms e i).affine.one ∧
    (∀ k,((ms e i).affine.x k:ℚ)=(ms e i).affine.one*massQ (b.vs.get i) k) ∧
    ((ms e i).affine.z:ℚ)=(ms e i).affine.one*widthQ b e ∧
    ((ms e i).tilt:ℚ)=(ms e i).affine.one*debitQ (b.vs.get i) j)

noncomputable section
lemma mass_cast (p : Poly.Point) (j : Fin 4) :
    (massQ p j:ℝ)=TiltedAssembly.masses p.atVec j := by
  fin_cases j <;> norm_num [massQ,TiltedAssembly.masses,Poly.Point.atVec]
lemma debit_cast (p : Poly.Point) (j : Fin 4) :
    (debitQ p j:ℝ)=Near.Middle.debit j p.atVec := by
  by_cases hj : j=1 <;>
    norm_num [debitQ,Near.Middle.debit,Near.Middle.maxcoord,Near.Middle.totalWC,Poly.Point.atVec,hj,m]
lemma width_cast (b : Poly.Box) (e : Bool) :
    (widthQ b e:ℝ)=(if e then Near.Middle.hi b else Near.Middle.lo b) := by
  cases e <;> norm_num [widthQ,Near.Middle.hi,Near.Middle.lo]

theorem sound (b : Poly.Box) (j : Fin 4) (ms : Bool → Fin b.vs.length → TiltedScalar.Moment)
    (h : check b j ms=true) (e : Bool) (i : Fin b.vs.length) :
    TiltedScalar.Matches (ms e i) (TiltedAssembly.masses (Near.Middle.vertex b i))
      (if e then Near.Middle.hi b else Near.Middle.lo b) (Near.Middle.debit j (Near.Middle.vertex b i)) := by
  obtain ⟨ho,hx,hz,hf⟩ := (of_decide_eq_true h) e i
  refine ⟨ho,?_,?_,?_⟩
  · intro k
    have he := congrArg (fun q : ℚ => (q:ℝ)) (hx k)
    simpa only [Rat.cast_mul,Rat.cast_intCast,mass_cast,Near.Middle.vertex] using he
  · have he := congrArg (fun q : ℚ => (q:ℝ)) hz
    simpa only [Rat.cast_mul,Rat.cast_intCast,width_cast] using he
  · have he := congrArg (fun q : ℚ => (q:ℝ)) hf
    simpa only [Rat.cast_mul,Rat.cast_intCast,debit_cast,Near.Middle.vertex] using he
end
end Kuramoto.Middle.TiltedMoments
