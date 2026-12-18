import Kuramoto.Envelope.Jobs
/-! PROVED. Evaluate only the supplied terms, giving exactly the same Pack
as the full degree-16 evaluation used by the certified sign tests. -/
namespace Kuramoto.Envelope.Rapid
open Kuramoto.Near Near.Central.Certificate Bilinear Near.Cone

def eval (u a : Pack) : ℕ → List ℤ → Pack
  | _, [] => K 0
  | 0, c::_ => K c
  | k+1, c::cs => powP a (k+1) * K c + u * eval u a k cs

lemma packEq {p q : Pack} (hz : p.z = q.z) (hm : p.mag = q.mag) : p = q := by
  cases p; cases q; congr
lemma mul_z (p q : Pack) : (p*q).z = p.z*q.z := rfl
lemma add_z (p q : Pack) : (p+q).z = p.z+q.z := rfl
lemma mul_mag (p q : Pack) : (p*q).mag = p.mag*q.mag := rfl
lemma add_mag (p q : Pack) : (p+q).mag = p.mag+q.mag := rfl

lemma empty (u a : Pack) (k : ℕ) : evalP u a [] k = K 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evalP,ih]
    apply packEq <;> simp [mul_z,add_z,mul_mag,add_mag,K]

lemma cons (u a : Pack) (c : ℤ) (cs : List ℤ) (k : ℕ) :
    evalP u a (c::cs) (k+1) = powP a (k+1)*K c + u*evalP u a cs k := by
  induction k with
  | zero =>
    simp only [evalP,powP,List.getD_cons_zero,List.getD_cons_succ]
    apply packEq <;> simp [mul_z,add_z,mul_mag,add_mag,K] <;> ring
  | succ k ih =>
    rw [evalP,ih,evalP.eq_2 u a cs k,
        List.getD_cons_succ,powP.eq_2 a (k+1),powP.eq_2 u (k+1)]
    apply packEq <;> simp only [mul_z,add_z,mul_mag,add_mag] <;> ring

lemma eval_eq (u a : Pack) (k : ℕ) (f : List ℤ) : eval u a k f = evalP u a f k := by
  induction k generalizing f with
  | zero => cases f <;> rfl
  | succ k ih =>
    cases f with
    | nil => exact (empty u a _).symm
    | cons c cs => rw [eval,ih,cons]

def rect (w n : ℕ) (a b : Sub) (l r : Factors) : Pack :=
  dot n (fun i => eval (coord w 1 a) (common w 1 a) 16 (l i))
    (fun i => eval (coord w 37 b) (common w 37 b) 16 (r i))

def tri (w n : ℕ) (a b : Sub) (l r : Factors) : Pack :=
  let u := coord w 1 a
  let A := common w 1 a
  let v := coord w 37 b
  let B := common w 37 b
  dot n (fun i => eval u A 16 (l i)) (fun i => eval (u*v) (A*B) 16 (r i)) *
    (fourth (common w 1 unitBox)*sq (common w 37 unitBox))

def box (w n : ℕ) (l r : Factors) (t : SignTree) :=
  t.check (fun a b _ _ _ => Cone.Hom.accept w 609 (rect w n a b l r)) unitBox unitBox
def rad (w n : ℕ) (l r : Factors) (t : SignTree) :=
  t.check (fun a b aa bb cc => WeakPack.accept w (tri w n a b l r) aa bb cc) unitBox unitBox

def run (n : ℕ) (l r : Factors) : Plan → Bool
  | .box w t => box w n l r t
  | .radial w t s => rad w n l r t && rad w n r l s

lemma run_eq (n : ℕ) (l r : Factors) (t : Plan) :
    run n l r t = t.check n l r := by
  cases t <;> simp only [run,Plan.check,box,rect,rad,tri,eval_eq]
  all_goals rfl

def test (m n : ℕ) (l r : Bank) (t : Job) :=
  run m (l t.i) (r t.j) t.f && run n (l t.i) (r t.j) t.g

lemma accept {m n : ℕ} {l r : Bank} {ts : List Job} (h : ts.all (test m n l r) = true) :
    Accepted m n l r ts := by
  have he : test m n l r = Job.check m n l r := by
    funext t
    rw [test,run_eq,run_eq,Job.check]
  rwa [he] at h
end Kuramoto.Envelope.Rapid
