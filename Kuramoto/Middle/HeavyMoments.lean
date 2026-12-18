import Kuramoto.Middle.ControlTable
import Kuramoto.Near.PackH106
/-! PROVED. Exact moment/geometry matching for the H106 scalar tables. -/
namespace Kuramoto.Middle.HeavyMoments
open Controls Kuramoto.Near.Poly
structure Data where
  vertices : List (List ℚ)
  j : Fin 4
  lo : ℚ
  hi : ℚ
  theta : ℚ
  scale : ℤ

def point (p : Point) : List ℚ :=
  [1-(p.x+p.y+p.z:ℚ)/p.d,(p.x:ℚ)/p.d,(p.y:ℚ)/p.d,(p.z:ℚ)/p.d]

def moment (a : Data) (i : ℕ) (e : Bool) (d : ℕ) : ℚ :=
  let X := fun k => (a.vertices.getD i []).getD k 0
  if d<4 then X d else
  if d=4 then (if e then a.hi else a.lo)^2 else
  if d=5 then 1 else
  if d=6 then X a.j.val*((6929077063695863/10^16:ℚ)-X a.j.val)-
    (X 0+X 3)^2/2+a.theta*(X 0-X 3)-a.theta^2/2 else 0

def check {w} (t : Table w 200) (a : Data) : Bool :=
  decide (0<a.scale ∧ a.vertices.length=t.rows.length) &&
  (List.range t.rows.length).all fun i => [false,true].all fun e =>
    (List.range 7).all fun d => decide ((t.mom i e d:ℚ)=a.scale*moment a i e d)

def geometry (a : Data) (b : Box) : Bool :=
  decide ((b.lo:ℚ)/10000=a.lo ∧ (b.hi:ℚ)/10000=a.hi ∧ b.vs.map point=a.vertices)

lemma sound {w} (t : Table w 200) (a : Data) (h : check t a = true)
    {i d : ℕ} (hi : i<t.rows.length) (hd : d<7) (e : Bool) :
    (t.mom i e d:ℚ)=a.scale*moment a i e d := by
  simp only [check,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)) e (by cases e <;> simp)) d
    (List.mem_range.mpr hd))

lemma geometry_sound (a : Data) (b : Box) (h : geometry a b = true) :
    (b.lo:ℚ)/10000=a.lo ∧ (b.hi:ℚ)/10000=a.hi ∧ b.vs.map point=a.vertices :=
  of_decide_eq_true h

def boxes : List Box :=
  (Kuramoto.Near.Middle.H106R0.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R0.vs⟩) ++
  (Kuramoto.Near.Middle.H106R1.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R1.vs⟩) ++
  (Kuramoto.Near.Middle.H106R2.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R2.vs⟩) ++
  (Kuramoto.Near.Middle.H106R3.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R3.vs⟩) ++
  (Kuramoto.Near.Middle.H106R4.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R4.vs⟩) ++
  (Kuramoto.Near.Middle.H106R5.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R5.vs⟩) ++
  (Kuramoto.Near.Middle.H106R6.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R6.vs⟩) ++
  (Kuramoto.Near.Middle.H106R7.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R7.vs⟩)


def orientations : List (Fin 4) :=
  (List.replicate (Kuramoto.Near.Middle.H106R0.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R0.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R1.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R1.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R2.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R2.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R3.T.leaves ⟨101,1060,Kuramoto.Near.Middle.H106R3.vs⟩).length 2) ++
  (List.replicate (Kuramoto.Near.Middle.H106R4.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R4.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R5.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R5.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R6.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R6.vs⟩).length 1) ++
  (List.replicate (Kuramoto.Near.Middle.H106R7.T.leaves ⟨252,1060,Kuramoto.Near.Middle.H106R7.vs⟩).length 1)
end Kuramoto.Middle.HeavyMoments
