import Kuramoto.Envelope.Rapid
/-! PROVED. A table of axis evaluations for the unsplit rectangle tests.
The fallback also makes the implementation correct outside the cache range. -/
namespace Kuramoto.Envelope.Cache
open Kuramoto.Near Near.Central.Certificate Bilinear
def tab {α : Type} (k : ℕ) (f : ℕ → α) (i : ℕ) :=
  (List.ofFn (fun j : Fin k => f j.val)).getD i (f i)

lemma tab_eq {α : Type} (k : ℕ) (f : ℕ → α) : tab k f = f := by
  funext i
  unfold tab
  by_cases hi : i < k
  · rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
  · exact List.getD_eq_default _ _ (by simpa using not_lt.mp hi)

def side (k n w stride : ℕ) (l : Bank) : ℕ → ℕ → Pack :=
  tab k fun i => tab n fun j =>
    Rapid.eval (coord w stride unitBox) (common w stride unitBox) 16 (l i j)

def run (w n : ℕ) (l r : Factors) (a b : ℕ → Pack) : Plan → Bool
  | .box z (.leaf x y c) => if z = w then Cone.Hom.accept w 609 (dot n a b)
      else Rapid.run n l r (.box z (.leaf x y c))
  | .box z (.splitX x y) => Rapid.run n l r (.box z (.splitX x y))
  | .box z (.splitY x y) => Rapid.run n l r (.box z (.splitY x y))
  | .radial z x y => Rapid.run n l r (.radial z x y)

lemma run_eq (k N w n i j : ℕ) (l r : Bank) (t : Plan) :
    run w n (l i) (r j) (side k N w 1 l i) (side k N w 37 r j) t = t.check n (l i) (r j) := by
  cases t with
  | box z tree =>
    cases tree with
    | leaf a b c =>
      rw [run]
      split
      · subst z
        simp only [side,tab_eq,Rapid.eval_eq]
        rfl
      · exact Rapid.run_eq .. 
    | splitX e f => rw [run,Rapid.run_eq]
    | splitY e f => rw [run,Rapid.run_eq]
  | radial z e f => rw [run,Rapid.run_eq]

def test (k w m n : ℕ) (l r : Bank) (t : Job) :=
  let a := side k n w 1 l t.i
  let b := side k n w 37 r t.j
  run w m (l t.i) (r t.j) a b t.f && run w n (l t.i) (r t.j) a b t.g

theorem accept {m n : ℕ} {l r : Bank} {ts : List Job} (k w : ℕ)
    (h : ts.all (test k w m n l r) = true) : Accepted m n l r ts := by
  have he : test k w m n l r = Job.check m n l r := by
    funext t
    simp only [test,run_eq,Job.check]
  rwa [he] at h
end Kuramoto.Envelope.Cache
