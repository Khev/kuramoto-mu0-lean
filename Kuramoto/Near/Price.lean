import Kuramoto.Near.Domain
namespace Kuramoto.Near.Exterior
open Kuramoto.Near.Poly Mu0 Finset
structure Lin where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Inhabited
abbrev Price := Fin 4 → ℕ → Lin
def pureRow (xs : Fin 4 → List Lin) : Price := fun j k => (xs j).getD k default
def add (p q : Price) : Price := fun j n =>
  ⟨(p j n).a+(q j n).a,(p j n).b+(q j n).b,(p j n).c+(q j n).c,(p j n).d+(q j n).d⟩
def scale (k : ℕ) (p : Price) : Price := fun j n =>
  ⟨k*(p j n).a,k*(p j n).b,k*(p j n).c,k*(p j n).d⟩
def num (f : Lin) (v : Point) := f.a*v.x+f.b*v.y+f.c*v.z+f.d*v.d
def coefs (p q : Price) (v u : Point) (j : Fin 4) (n : ℕ) : ℤ :=
  num (p j n) u*v.d+num (q j n) v*u.d

def ppow (p : Pack) : ℕ → Pack
  | 0 => K 1
  | n+1 => ppow p n*p

def expand (f : ℕ → ℤ) (u a : Pack) : ℕ → Pack
  | 0 => K (f 0)
  | n+1 => expand f u a n*a + ppow u (n+1)*K (f (n+1))

def positive (f : ℕ → ℤ) (x : Sub) : Bool :=
  let a := common 600 1 x
  let u := (coord 600 1 x*K 2-a)*K 829
  Hom.accept 600 9 (expand f u (a*K 1000) 8-ppow a 8)
def polarTest (p q : Price) (v u : Point) (t : Fin 4 → Tree) : Bool :=
  decide (0 < v.d) && decide (0 < u.d) &&
  [0,1,2,3].all fun j => test (fun x _ => positive (coefs p q v u j) x) (t j)

structure Item where
  v : Point
  p : Price
def across (a : Item) : List Item → List (Fin 4 → Tree) → Bool
  | [],[] => true
  | b::bs,t::ts => polarTest a.p b.p a.v b.v t && across a bs ts
  | _,_ => false
def goodTable : List Item → List (List (Fin 4 → Tree)) → Bool
  | [],[] => true
  | a::rest,t::ts => across a (a::rest) t && goodTable rest ts
  | _,_ => false

noncomputable section
def Lin.ev (f : Lin) (v : Vec) := f.a*v.1+f.b*v.2.1+f.c*v.2.2+f.d
def val (p : Price) (v : Vec) (j : Fin 4) (x : ℝ) :=
  ∑ i ∈ range 9, (p j i).ev v*x^i
def Strict (a b : Item) : Prop :=
  ∀ j, ∀ x : ℝ, |x| < 829/1000 →
    0 < val a.p b.v.atVec j x + val b.p a.v.atVec j x

lemma ppow_rep {p : Pack} {x y a : ℝ} (e : Hom 600 x y 1 0 p a) (d : ℕ) :
    Hom 600 x y d 0 (ppow p d) (a^d) := by
  induction d with
  | zero => simpa only [ppow,pow_zero,Int.cast_one] using (Hom.const (w:=600) (x:=x) (y:=y) 1)
  | succ n ih => rw [ppow,pow_succ]; exact ih.mul e

lemma expand_rep {u a : Pack} {x y r z : ℝ}
    (eu : Hom 600 x y 1 0 u (r*z)) (ea : Hom 600 x y 1 0 a r) (f : ℕ → ℤ) (d : ℕ) :
    Hom 600 x y d 0 (expand f u a d) (r^d * ∑ i ∈ range (d+1), (f i:ℝ)*z^i) := by
  induction d with
  | zero => simpa [expand] using (Hom.const (w:=600) (x:=x) (y:=y) (f 0))
  | succ n ih =>
    rw [expand]
    apply ((ih.mul ea).add ((ppow_rep eu (n+1)).scale _)).changeVal
    rw [sum_range_succ _ (n+1), mul_pow]; ring

def loc (x : ℝ) := 829/1000*(2*x-1)
lemma positive_sound {f : ℕ → ℤ} {t : Tree} (ok : test (fun x _ => positive f x) t = true)
    (z : ℝ) (hz : |z| < 829/1000) :
    0 < ∑ i ∈ range 9, (f i : ℝ)*z^i := by
  let F (x : ℝ) := ∑ i ∈ range 9, (f i : ℝ)*x^i
  have h := test_sound (P:=fun u _ => 0 < F (loc u)) ok (by
    intro a b ha hb he x hx y hy
    have hq := xAxis 600 x y ha
    have hd : (0:ℝ)<a.d := by exact_mod_cast ha
    have h1 := (((hq.u.scale 2).sub hq.a).scale 829).changeVal
      (b:=((a.d:ℝ)*1000)*loc (a.atPt x)) (by unfold loc; push_cast; ring)
    have h2 := (hq.a.scale 1000).changeVal (b:=(a.d:ℝ)*1000) (by push_cast; rfl)
    have h3 := ((expand_rep h1 h2 f 8).sub (ppow_rep hq.a 8)).sound (by decide)
      (by decide : slot 8 0 < 9) hx hy he
    exact pos_of_mul_pos_right ((pow_pos hd 8).trans_le (sub_nonneg.mp h3)) (by positivity))
  obtain ⟨hl,hr⟩ := abs_lt.mp hz
  let u := (z*1000/829+1)/2
  have hu : u ∈ UnitI := by unfold u; constructor <;> linarith
  have he := h u hu 0 ⟨le_rfl,zero_le_one⟩
  rw [show loc u=z by unfold loc u; ring] at he; exact he

lemma num_eq (l : Lin) (u : Point) (hu : 0 < u.d) :
    (num l u:ℝ) = (u.d:ℝ)*l.ev u.atVec := by
  have : (0:ℝ) < u.d := by exact_mod_cast hu
  unfold num Lin.ev Point.atVec
  dsimp; push_cast; field_simp

lemma strict_sound {a b : Item} {ts : Fin 4 → Tree}
    (ok : polarTest a.p b.p a.v b.v ts = true) : Strict a b := by
  intro j x hx
  simp only [polarTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have hj : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
  have h := positive_sound (ok.2 j hj) x hx
  have ha : (0:ℝ) < a.v.d := by exact_mod_cast ok.1.1
  have hb : (0:ℝ) < b.v.d := by exact_mod_cast ok.1.2
  apply pos_of_mul_pos_right _ (mul_pos ha hb).le
  unfold val; rw [← sum_add_distrib,mul_sum]
  apply h.trans_eq
  apply sum_congr rfl; intro i _
  unfold coefs; push_cast; rw [num_eq _ _ ok.1.1,num_eq _ _ ok.1.2]; ring

lemma across_sound {a : Item} {bs : List Item} {ts : List (Fin 4 → Tree)}
    (ok : across a bs ts = true) : ∀ b ∈ bs, Strict a b := by
  induction bs generalizing ts with
  | nil => simp
  | cons b bs ih =>
    cases ts with
    | nil => simp [across] at ok
    | cons t ts =>
      simp only [across,Bool.and_eq_true] at ok
      exact List.forall_mem_cons.mpr ⟨strict_sound ok.1,ih ok.2⟩

theorem good_sound {as : List Item} {ts : List (List (Fin 4 → Tree))}
    (ok : goodTable as ts = true) : ∀ a ∈ as, ∀ b ∈ as, Strict a b := by
  induction as generalizing ts with
  | nil => simp
  | cons a as ih =>
    cases ts with
    | nil => simp [goodTable] at ok
    | cons t ts =>
      simp only [goodTable,Bool.and_eq_true] at ok
      refine List.forall_mem_cons.mpr ⟨across_sound ok.1,?_⟩
      intro b hb
      refine List.forall_mem_cons.mpr ⟨?_,ih ok.2 _ hb⟩
      intro j x hx; rw [add_comm]
      exact across_sound ok.1 b (List.mem_cons_of_mem _ hb) j x hx
end
end Kuramoto.Near.Exterior
