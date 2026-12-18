import Kuramoto.Middle.HomogeneousTransport
import Kuramoto.Middle.HeavyPriceMatch
import Kuramoto.Near.Polar
/-! H25 recipes retain their actual source coefficients and auxiliary budget. -/
namespace Kuramoto.Middle.H25Recipe
open Mu0 Kuramoto.Near Homogeneous HeavyChart Finset Kernel.Bernstein
noncomputable section
abbrev Source := HeavyPrice.Source

def quadControl (q : Quad) (i : ℕ) : ℚ := q.a+q.b*i/4+q.c*(i.choose 2)/6
lemma quad_eval (q : Quad) (u : ℝ) :
    eval 4 (fun i => (quadControl q i:ℝ)) u = q.val u := by
  norm_num [eval,basis,quadControl,Quad.val,sum_range_succ,Nat.choose]
  ring

def y (k : Fin 5) : List ℚ :=
  ![Heavy.first0.y,Heavy.first1.y,Heavy.first2.y,Heavy.first3.y,Heavy.first4.y] k
def yControl (k : Fin 5) (i : ℕ) : ℚ :=
  ∑ d ∈ range 5, (y k).getD d 0*(i.choose d)/(Nat.choose 4 d)
lemma y_eval (k : Fin 5) (u : ℝ) :
    eval 4 (fun i => (yControl k i:ℝ)) u = (1-3*(location k u)^2/4)^2 := by
  fin_cases k <;> norm_num [eval,basis,yControl,y,location,left,right,
    Heavy.first0,Heavy.first1,Heavy.first2,Heavy.first3,Heavy.first4,sum_range_succ,Nat.choose] <;> ring

inductive Ingredient where
  | base (src : Source) (turn : Fin 4) (reflect : Bool)
  | aux (theta : ℚ)
structure Term where
  ingredient : Ingredient
  weight : ℤ

def selected (src : Source) (t : Fin 4) (r : Bool) (j : Fin 4)
    (b : Bool) (k : Fin 5) := piece src.pieces (axes t r j) (b ^^ r) k

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
def coordinate (O : OrderedSheets s.θ) (v : V) :=
  HeavyChart.choose (chart_bound (O.offset_abs v))

def sourceCost (src : Source) (O : OrderedSheets s.θ) (t : Fin 4) (r : Bool) (v : V) :=
  let c := coordinate O v
  let q := selected src t r (O.label v) c.neg c.k
  chart (O.offset v)^2*(m*q.b.val c.u-
    (∑ j, (q.a (axes t r j)).val c.u*O.X j)+q.d.val c.u*((src.H:ℝ)^2-O.sheets.z))

def SourceSafe (src : Source) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ) (t : Fin 4) (r : Bool),
      avg (sourceCost src O t r)+(src.omega:ℝ)/2*OrderedBudget.opposite O ≤ 0

theorem source_safe {n r} (p : Packet n r) (hc : checked p = true)
    (hl : layoutCheck p.pieces = true)
    (he : EnvelopeChecks p (fun l a => (p.omega:ℝ)*Bounds.opp l.j a.j)) :
    SourceSafe (HeavyPrice.source p) := by
  intro V _ _ s hd O t b
  let c := coordinate O
  let q (v : V) := selected (HeavyPrice.source p) t b (O.label v) (c v).neg (c v).k
  have lay (v) := layout p.pieces hl (axes t b (O.label v)) ((c v).neg ^^ b) (c v).k (c v).u
  have hx (v) : (q v).x (c v).u = (Cone.sign b:ℝ)*chart (O.offset v) := by
    change (piece p.pieces (axes t b (O.label v)) ((c v).neg ^^ b) (c v).k).x (c v).u = _
    rw [(lay v).2.2]
    have h := (c v).eq
    rw [Bool.xor_comm,signed_signed,← h]
    cases b <;> simp [signed,Cone.sign]
  have h := HomogeneousTransport.sampled_safe p hc he hd O t b q (fun v => (c v).u)
    (fun v => (lay v).1) (fun v => (c v).unit) (fun v => (lay v).2.1) hx
  have hx2 (v) : ((q v).x (c v).u)^2=chart (O.offset v)^2 := by
    rw [hx]; cases b <;> simp [Cone.sign]
  change avg (fun v => chart (O.offset v)^2*(m*(q v).b.val (c v).u-
    (∑ j, ((q v).a (axes t b j)).val (c v).u*O.X j)+
    (q v).d.val (c v).u*((p.H:ℝ)^2-O.sheets.z)))+
      (p.omega:ℝ)/2*OrderedBudget.opposite O ≤ 0
  simpa only [hx2] using h

def coefficient (a : Ingredient) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (i d : ℕ) : ℚ :=
  match a with
  | .base src t r =>
    let q := selected src t r l b k
    if hd : d<4 then -quadControl (q.a (axes t r ⟨d,hd⟩)) i else
    if d=4 then -quadControl q.d i else
    if d=5 then (6929077063695863/10^16:ℚ)*quadControl q.b i+
      quadControl q.d i*src.H^2 else 0
  | .aux theta =>
    let R := yControl k i/H^2
    let A := if l=j+2 then 0 else (1/2:ℚ)
    if d=0 then (if j+2=0 then A else 0)+theta*R else
    if d=1 then (if j+2=1 then A else 0) else
    if d=2 then (if j+2=2 then A else 0) else
    if d=3 then (if j+2=3 then A else 0)-theta*R else
    if d=4 then 0 else if d=5 then -A-theta^2*R/2 else
    if d=6 then R else 0

def evaluated (a : Ingredient) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :=
  eval 4 (fun i => (coefficient a j H l b k i d:ℝ)) u

def baseVector (src : Source) (t : Fin 4) (r : Bool) (l : Fin 4)
    (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) : ℝ :=
  let q := selected src t r l b k
  if hd : d<4 then -(q.a (axes t r ⟨d,hd⟩)).val u else
  if d=4 then -q.d.val u else
  if d=5 then m*q.b.val u+q.d.val u*(src.H:ℝ)^2 else 0

lemma eval_add (a b : ℕ → ℝ) (u : ℝ) :
    eval 4 (fun i => a i+b i) u = eval 4 a u+eval 4 b u := by
  simp [eval,add_mul,sum_add_distrib]
lemma eval_mul (a : ℕ → ℝ) (c u : ℝ) :
    eval 4 (fun i => c*a i) u = c*eval 4 a u := by
  simp [eval,mul_sum,mul_assoc]
lemma eval_neg (a : ℕ → ℝ) (u : ℝ) :
    eval 4 (fun i => -a i) u = -eval 4 a u := by simp [eval]

lemma base_eval (src : Source) (t : Fin 4) (r : Bool) (j l : Fin 4)
    (H : ℚ) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :
    evaluated (.base src t r) j H l b k u d = baseVector src t r l b k u d := by
  unfold evaluated coefficient baseVector
  by_cases h : d<4
  · simp only [h,dite_true,Rat.cast_neg,eval_neg,quad_eval]
  simp only [h,dite_false]
  by_cases h4 : d=4
  · simp only [h4,ite_true,Rat.cast_neg,eval_neg,quad_eval]
  simp only [h4,ite_false]
  by_cases h5 : d=5
  · simp only [h5,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_pow]
    rw [eval_add,eval_mul]
    have hm : ((6929077063695863/10^16:ℚ):ℝ)=m := by norm_num [m]
    rw [hm,quad_eval]
    have he := eval_mul (fun i => (quadControl (selected src t r l b k).d i:ℝ))
      ((src.H:ℝ)^2) u
    simp_rw [mul_comm ((src.H:ℝ)^2)] at he
    rw [he,quad_eval]
  · simp [h5,eval]

def surface (c : ℕ → ℝ) (z x : ℝ) : Middle.Surface :=
  ⟨⟨x^2*(c 0+c 4*z+c 5),x^2*(c 1-c 0),x^2*(c 2-c 0),x^2*(c 3-c 0)⟩,
    x^2*c 6⟩

lemma surface_value (c : ℕ → ℝ) (z x : ℝ) (X : Fin 4 → ℝ)
    (hs : ∑ i, X i=1) (j : Fin 4) :
    (surface c z x).val j (X 1,X 2,X 3) =
      x^2*((∑ i : Fin 4, c i.val*X i)+c 4*z+c 5+c 6*Middle.debit j (X 1,X 2,X 3)) := by
  have h := hs
  rw [Fin.sum_univ_four] at h ⊢
  change (surface c z x).val j (X 1,X 2,X 3) =
    x^2*(c 0*X 0+c 1*X 1+c 2*X 2+c 3*X 3+c 4*z+c 5+c 6*Middle.debit j (X 1,X 2,X 3))
  unfold surface Middle.Surface.val Central.Bill.eval
  dsimp only
  rw [show X 0=1-X 1-X 2-X 3 by linarith only [h]]
  ring

def budget : Ingredient → ℚ
  | .base src _ _ => src.omega/2
  | .aux _ => -1
def mixture (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (i d : ℕ) : ℚ :=
  (ts.map fun t => t.weight*coefficient t.ingredient j H l b k i d).sum
def reduced (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :=
  eval 4 (fun i => (mixture ts j H l b k i d:ℝ)) u
def checkSafe (ts : List Term) : Bool := decide (
  (∀ t ∈ ts, 0 ≤ t.weight) ∧ 0 ≤ (ts.map fun t => t.weight*budget t.ingredient).sum)
def checkMatch {w} (tab : Controls.Table w 200) (row : ℕ) (D : ℤ)
    (ts : List Term) (j : Fin 4) (H : ℚ) : Bool :=
  (List.finRange 4).all fun l => [false,true].all fun b =>
  (List.finRange 5).all fun k => (List.finRange 5).all fun i =>
  (List.finRange 7).all fun d => decide (
    ((tab.col row d.val).coeff (l.val*50+(if b then 25 else 0)+k.val*5+i.val):ℚ) =
      D*mixture ts j H l b k i.val d.val)

lemma reduced_sum (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :
    reduced ts j H l b k u d =
      (ts.map fun t => (t.weight:ℝ)*evaluated t.ingredient j H l b k u d).sum := by
  induction ts with
  | nil => simp [reduced,mixture,eval]
  | cons t ts ih =>
    simp only [reduced,mixture,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul]
    rw [eval_add,eval_mul]
    exact congrArg (fun x => (t.weight:ℝ)*evaluated t.ingredient j H l b k u d+x) ih

def rowSurface (ts : List Term) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :=
  let c := coordinate O v
  surface (reduced ts j H (O.label v) c.neg c.k c.u) z (chart (O.offset v))

def dotMoment (c : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :=
  (∑ i, c i.val*X i)+c 4*z+c 5+c 6*F

lemma eval_moment (c : ℕ → ℕ → ℝ) (X : Fin 4 → ℝ) (z F u : ℝ) :
    dotMoment (fun d => eval 4 (fun i => c i d) u) X z F =
      eval 4 (fun i => dotMoment (c i) X z F) u := by
  simp only [dotMoment,Fin.sum_univ_four,eval,sum_mul,add_mul,sum_add_distrib]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro i _; ring

lemma aux_control (theta : ℚ) (j l : Fin 4) (H : ℚ) (b : Bool)
    (k : Fin 5) (i : ℕ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (fun d => (coefficient (.aux theta) j H l b k i d:ℝ)) X z F =
      ((yControl k i:ℝ)/(H:ℝ)^2)*(F+(theta:ℝ)*(X 0-X 3)-(theta:ℝ)^2/2)-
      (1/2)*(1-X (j+2))*(1-(if l=j+2 then 1 else 0)) := by
  fin_cases j <;> fin_cases l <;>
    norm_num [dotMoment,coefficient,Fin.sum_univ_four,Fin.add_def] <;> ring

lemma aux_evaluated (theta : ℚ) (j l : Fin 4) (H : ℚ) (b : Bool)
    (k : Fin 5) (u : ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (evaluated (.aux theta) j H l b k u) X z F =
      ((1-3*(location k u)^2/4)^2/(H:ℝ)^2)*
        (F+(theta:ℝ)*(X 0-X 3)-(theta:ℝ)^2/2)-
      (1/2)*(1-X (j+2))*(1-(if l=j+2 then 1 else 0)) := by
  unfold evaluated
  rw [eval_moment]
  simp_rw [aux_control]
  have e : ∀ i, (yControl k i:ℝ)/(H:ℝ)^2*
      (F+(theta:ℝ)*(X 0-X 3)-(theta:ℝ)^2/2)-
      1/2*(1-X (j+2))*(1-(if l=j+2 then 1 else 0)) =
      ((F+(theta:ℝ)*(X 0-X 3)-(theta:ℝ)^2/2)/(H:ℝ)^2)*
      (yControl k i:ℝ)+ -(1/2*(1-X (j+2))*(1-(if l=j+2 then 1 else 0))) := by
    intro i; ring
  simp_rw [e]
  rw [eval_add,eval_mul,y_eval]
  have con (a : ℝ) : eval 4 (fun _ => a) u=a := by
    simp only [eval,← mul_sum,partition,mul_one]
  rw [con]; ring

def ingredientSurface (a : Ingredient) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :=
  let c := coordinate O v
  surface (evaluated a j H (O.label v) c.neg c.k c.u) z (chart (O.offset v))

lemma base_surface_value (src : Source) (t : Fin 4) (r : Bool) (j l : Fin 4)
    (H : ℚ) (b : Bool) (k : Fin 5) (u x z : ℝ) (X : Fin 4 → ℝ)
    (hs : ∑ i, X i=1) :
    (surface (evaluated (.base src t r) j H l b k u) z x).val j (X 1,X 2,X 3) =
      let q := selected src t r l b k
      x^2*(m*q.b.val u-(∑ i, (q.a (axes t r i)).val u*X i)+
        q.d.val u*((src.H:ℝ)^2-z)) := by
  rw [surface_value _ _ _ _ hs]
  simp_rw [base_eval]
  norm_num [baseVector,Fin.sum_univ_four]
  ring_nf
  simp

lemma aux_surface_value (theta : ℚ) (j l : Fin 4) (H : ℚ) (b : Bool)
    (k : Fin 5) (u x z : ℝ) (X : Fin 4 → ℝ) (hs : ∑ i, X i=1) :
    (surface (evaluated (.aux theta) j H l b k u) z x).val j (X 1,X 2,X 3) =
      x^2*(((1-3*(location k u)^2/4)^2/(H:ℝ)^2)*
        (Middle.debit j (X 1,X 2,X 3)+(theta:ℝ)*(X 0-X 3)-(theta:ℝ)^2/2)-
      (1/2)*(1-X (j+2))*(1-(if l=j+2 then 1 else 0))) := by
  rw [surface_value _ _ _ _ hs]
  change x^2*dotMoment (evaluated (.aux theta) j H l b k u) X z _ = _
  rw [aux_evaluated]

lemma debit_eq (j : Fin 4) (X : Fin 4 → ℝ) (hs : ∑ i, X i=1)
    (hj : j=1 ∨ j=2) :
    Middle.debit j (X 1,X 2,X 3) = X j*(m-X j)-(X 0+X 3)^2/2 := by
  rw [Fin.sum_univ_four] at hs
  rcases hj with rfl|rfl <;>
    norm_num [Middle.debit,Middle.maxcoord,Middle.totalWC]
  all_goals rw [show X 0=1-X 1-X 2-X 3 by linarith only [hs]]; ring

theorem ingredient_safe (a : Ingredient) (j : Fin 4) (H : ℚ)
    (hj : j=1 ∨ j=2) (hH : (0:ℝ)<H) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (hz : O.sheets.z≤(H:ℝ)^2)
    (hb : ∀ src t r, a=.base src t r → SourceSafe src) :
    avg (fun v => (ingredientSurface a j H O O.sheets.z v).val j ((O.X 1,O.X 2,O.X 3)))+
      (budget a:ℝ)*OrderedBudget.opposite O ≤ 0 := by
  cases a with
  | base src t r =>
    have h := hb src t r rfl V s hd O t r
    have he (v : V) :
        (ingredientSurface (.base src t r) j H O O.sheets.z v).val j ((O.X 1,O.X 2,O.X 3)) =
        sourceCost src O t r v := by
      exact base_surface_value src t r j (O.label v) H (coordinate O v).neg
        (coordinate O v).k (coordinate O v).u (chart (O.offset v)) O.sheets.z O.X O.mass_one
    simpa only [he,budget,Rat.cast_div,Rat.cast_ofNat] using h
  | aux theta =>
    have h := OrderedBudget.auxiliary hd O j (-(theta:ℝ)) H hH hz
    have he (v : V) :
        (ingredientSurface (.aux theta) j H O O.sheets.z v).val j ((O.X 1,O.X 2,O.X 3)) =
        OrderedBudget.multiplier (chart (O.offset v)) H*massTilt j (-(theta:ℝ)) O.X-
          (1/2)*(1-O.X (j+2))*(1-(if O.label v=j+2 then 1 else 0))*chart (O.offset v)^2 := by
      dsimp only [ingredientSurface]
      rw [aux_surface_value _ _ _ _ _ _ _ _ _ _ O.mass_one,debit_eq _ _ O.mass_one hj]
      have hx := congrArg (fun x : ℝ => x^2) (coordinate O v).eq
      rw [signed_sq] at hx
      rw [← hx]
      unfold massTilt OrderedBudget.multiplier
      ring
    simp_rw [he]
    norm_num [budget]
    linarith only [h]

lemma dotMoment_add (a b : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (fun d => a d+b d) X z F = dotMoment a X z F+dotMoment b X z F := by
  simp only [dotMoment,Fin.sum_univ_four]; ring
lemma dotMoment_scale (a : ℝ) (b : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (fun d => a*b d) X z F = a*dotMoment b X z F := by
  simp only [dotMoment,Fin.sum_univ_four]; ring

lemma row_value_sum (ts : List Term) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :
    (rowSurface ts j H O z v).val j ((O.X 1,O.X 2,O.X 3)) =
      (ts.map fun t => (t.weight:ℝ)*
        (ingredientSurface t.ingredient j H O z v).val j ((O.X 1,O.X 2,O.X 3))).sum := by
  have helper (xs : List Term) :
      dotMoment (fun d => (xs.map fun t => (t.weight:ℝ)*
        evaluated t.ingredient j H (O.label v) (coordinate O v).neg
          (coordinate O v).k (coordinate O v).u d).sum) O.X z
          (Middle.debit j ((O.X 1,O.X 2,O.X 3))) =
      (xs.map fun t => (t.weight:ℝ)*dotMoment
        (evaluated t.ingredient j H (O.label v) (coordinate O v).neg
          (coordinate O v).k (coordinate O v).u) O.X z
            (Middle.debit j ((O.X 1,O.X 2,O.X 3)))).sum := by
    induction xs with
    | nil => simp [dotMoment]
    | cons t xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [dotMoment_add,dotMoment_scale,ih]
  dsimp only [rowSurface]
  rw [surface_value _ _ _ _ O.mass_one]
  change (chart (O.offset v))^2*dotMoment
    (reduced ts j H (O.label v) (coordinate O v).neg (coordinate O v).k (coordinate O v).u)
    O.X z (Middle.debit j (O.X 1,O.X 2,O.X 3)) = _
  rw [show reduced ts j H (O.label v) (coordinate O v).neg (coordinate O v).k (coordinate O v).u =
      (fun d => (ts.map fun t => (t.weight:ℝ)*evaluated t.ingredient j H (O.label v)
        (coordinate O v).neg (coordinate O v).k (coordinate O v).u d).sum)
    from funext (fun d => reduced_sum ts j H (O.label v) (coordinate O v).neg
      (coordinate O v).k (coordinate O v).u d)]
  rw [helper,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [ingredientSurface]
  rw [surface_value _ _ _ _ O.mass_one]
  unfold dotMoment
  change _^2*((t.weight:ℝ)*_) = (t.weight:ℝ)*(_^2*_)
  ring

lemma avg_list_sum {A : Type} (xs : List A) (f : A → V → ℝ) :
    avg (fun v => (xs.map fun a => f a v).sum)=(xs.map fun a => avg (f a)).sum := by
  induction xs with
  | nil => simp [avg_const]
  | cons a xs ih => simpa only [List.map_cons,List.sum_cons,avg_add,ih]

theorem row_safe (ts : List Term) (hs : checkSafe ts = true) (j : Fin 4)
    (H : ℚ) (hj : j=1 ∨ j=2) (hH : (0:ℝ)<H) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (hz : O.sheets.z≤(H:ℝ)^2)
    (hb : ∀ t ∈ ts, ∀ src t0 r, t.ingredient=.base src t0 r → SourceSafe src) :
    avg (fun v => (rowSurface ts j H O O.sheets.z v).val j ((O.X 1,O.X 2,O.X 3))) ≤ 0 := by
  obtain ⟨hw,hbudget⟩ := of_decide_eq_true hs
  have helper (xs : List Term) (hxs : ∀ t ∈ xs, t ∈ ts) :
      (xs.map fun t => (t.weight:ℝ)*avg (fun v =>
        (ingredientSurface t.ingredient j H O O.sheets.z v).val j ((O.X 1,O.X 2,O.X 3)))).sum+
      ((xs.map fun t => t.weight*budget t.ingredient).sum:ℚ)*OrderedBudget.opposite O ≤ 0 := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      have h0 : (0:ℝ)≤t.weight := by exact_mod_cast hw t (hxs t (by simp))
      have h1 := mul_le_mul_of_nonneg_left
        (ingredient_safe t.ingredient j H hj hH hd O hz (hb t (hxs t (by simp)))) h0
      have h2 := ih (fun a ha => hxs a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
      linarith only [h1,h2]
  have h0 := helper ts (fun _ h => h)
  have h1 : (0:ℝ)≤((ts.map fun t => t.weight*budget t.ingredient).sum:ℚ) := by
    exact_mod_cast hbudget
  have h2 := mul_nonneg h1 (OrderedBudget.opposite_nonneg O)
  simp_rw [row_value_sum]
  rw [avg_list_sum]
  simp_rw [avg_mul]
  linarith only [h0,h2]

lemma evaluated_fee (a : Ingredient) (j l : Fin 4) (H : ℚ) (b : Bool)
    (k : Fin 5) (u : ℝ) : 0 ≤ evaluated a j H l b k u 6 := by
  cases a with
  | base src t r => rw [base_eval]; norm_num [baseVector]
  | aux theta =>
    change 0 ≤ eval 4 (fun i => ((yControl k i/H^2:ℚ):ℝ)) u
    simp only [Rat.cast_div,Rat.cast_pow]
    have he := eval_mul (fun i => (yControl k i:ℝ)) ((H:ℝ)^2)⁻¹ u
    simp only [div_eq_mul_inv,mul_comm _ (((H:ℝ)^2)⁻¹)]
    rw [he,y_eval]
    positivity

lemma row_fee (ts : List Term) (hs : checkSafe ts = true) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :
    0 ≤ (rowSurface ts j H O z v).fee := by
  obtain ⟨hw,_⟩ := of_decide_eq_true hs
  dsimp only [rowSurface,surface]
  apply mul_nonneg (sq_nonneg _)
  rw [reduced_sum]
  have pos : ∀ xs : List Term, (∀ t ∈ xs, 0≤t.weight) →
      0≤(xs.map fun t => (t.weight:ℝ)*evaluated t.ingredient j H (O.label v)
        (coordinate O v).neg (coordinate O v).k (coordinate O v).u 6).sum := by
    intro xs hx
    induction xs with
    | nil => simp
    | cons t xs ih =>
      rw [List.map_cons,List.sum_cons]
      apply add_nonneg
      · exact mul_nonneg (by exact_mod_cast hx t (by simp)) (evaluated_fee _ _ _ _ _ _ _)
      · exact ih (fun a ha => hx a (by simp [ha]))
  exact pos ts hw

lemma value_interpolate (ts : List Term) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (zl zh t : ℝ) (v : V) (X : Poly.Vec) :
    Middle.value (fun e => rowSurface ts j H O (if e then zh else zl)) t j X v =
      (rowSurface ts j H O (Middle.mix t zl zh) v).val j X := by
  simp only [Middle.value,Middle.mix,rowSurface,surface,Middle.Surface.val,Central.Bill.eval,Bool.false_eq_true,ite_true,ite_false]
  ring
end
end Kuramoto.Middle.H25Recipe
