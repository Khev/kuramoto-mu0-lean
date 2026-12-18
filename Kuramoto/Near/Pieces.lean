import Kuramoto.Near.Quick
namespace Kuramoto.Near.Poly
variable {ps : List Plane} {vs v w : List Point} {l r : Split} {p : Plane} {h : ℕ}
lemma fastPlane (a : scan ps p vs v = true) (b : scan ps (rev p) vs w = true)
    (s : l.fast (p::ps) v = true) (t : r.fast (rev p::ps) w = true) :
    Split.fast ps vs (.plane p v w l r) = true := by simp only [Split.fast,a,b,s,t,Bool.and_self]
lemma fastHeight (s : l.fast ps vs = true) (t : r.fast ps vs = true) :
    Split.fast ps vs (.height h l r) = true := by simp only [Split.fast,s,t,Bool.and_self]
lemma fastRoot (a : enumerate ps vs ps = true) (b : l.fast ps vs = true) :
    Root.fast ⟨ps,vs,l⟩ = true := by simp only [Root.fast,a,b,Bool.and_self]
end Kuramoto.Near.Poly
