import Kuramoto.Middle.HeavyRows
import Kuramoto.Middle.ControlPolynomial
/-! Exact scalar-to-price bridge for charged heavy finite-law recipes. -/
namespace Kuramoto.Middle.HeavySemantic
open Mu0 Kuramoto.Near Kuramoto.Near.Poly HeavyRecipe HeavyEval HeavyRows Finset Kernel.Bernstein
noncomputable section
variable (theta : ℚ)

def massQ (p : Point) (d : ℕ) : ℚ :=
  if d=0 then 1-(p.x:ℚ)/p.d-(p.y:ℚ)/p.d-(p.z:ℚ)/p.d else
  if d=1 then (p.x:ℚ)/p.d else if d=2 then (p.y:ℚ)/p.d else (p.z:ℚ)/p.d

def momentQ (j : Fin 4) (b : Box) (i : Fin b.vs.length) (e : Bool) (d : ℕ) : ℚ :=
  let p := b.vs.get i
  let A := (p.x:ℚ)/p.d
  let B := (p.y:ℚ)/p.d
  let M := if j=1 then A else B
  if d<4 then massQ p d else
  if d=4 then ((if e then b.hi else b.lo:ℚ)/10000)^2 else
  if d=5 then 1 else if d=6 then
    M*((6929077063695863/10^16:ℚ)-M)-(1-A-B)^2/2+theta*(1-A-B-2*(p.z:ℚ)/p.d)-theta^2/2 else 0

def momentR (j : Fin 4) (b : Box) (i : Fin b.vs.length) (e : Bool) (d : ℕ) : ℝ :=
  let x := Middle.vertex b i
  if d=0 then 1-x.1-x.2.1-x.2.2 else
  if d=1 then x.1 else if d=2 then x.2.1 else if d=3 then x.2.2 else
  if d=4 then (if e then Middle.hi b else Middle.lo b) else
  if d=5 then 1 else if d=6 then Middle.debit j x+(theta:ℝ)*(1-x.1-x.2.1-2*x.2.2)-(theta:ℝ)^2/2 else 0

lemma moment_cast (j : Fin 4) (b : Box) (i : Fin b.vs.length) (e : Bool) (d : Fin 7) :
    (momentQ theta j b i e d.val:ℝ)=momentR theta j b i e d.val := by
  fin_cases d <;> cases e <;> by_cases hj : j=1 <;>
    norm_num [momentQ,massQ,momentR,Middle.vertex,Point.atVec,
      Middle.hi,Middle.lo,Middle.debit,Middle.maxcoord,Middle.totalWC,hj,m] <;> ring <;> simp

def checkMoments {w} (tab : Controls.Table w 200) (S : ℤ) (j : Fin 4) (b : Box) : Bool :=
  decide (0<S ∧ tab.rows.length=b.vs.length ∧
    ∀ (i : Fin b.vs.length) (e : Bool) (d : Fin 7),
      (tab.mom i.val e d.val:ℚ)=S*momentQ theta j b i e d.val)

lemma surface_dot (c : ℕ → ℝ) (z x : ℝ) (j : Fin 4) (b : Box)
    (i : Fin b.vs.length) (e : Bool) (hz : z=if e then Middle.hi b else Middle.lo b) :
    (surface theta c z x).val j (Middle.vertex b i) =
      x^2*(∑ d ∈ range 7, c d*momentR theta j b i e d) := by
  subst z
  norm_num [surface,Middle.Surface.val,Central.Bill.eval,momentR,sum_range_succ]
  ring_nf <;> simp

lemma match_sound {w} (tab : Controls.Table w 200) (row : ℕ) (D : ℤ)
    (ts : List Term) (j : Fin 4) (H : ℚ) (h : HeavyPrice.checkMatch tab row D H ts = true)
    (l : Fin 4) (b : Bool) (k : Fin 5) (i : Fin 5) (d : Fin 7) :
    ((tab.col row d.val).coeff (l.val*50+(if b then 25 else 0)+k.val*5+i.val):ℝ) =
      (D:ℝ)*(mixture ts j H l b k i.val d.val:ℝ) := by
  have hq := HeavyPrice.matches_sound tab row D H ts h (index_bounds l b k i.isLt).1 d.isLt
  have hr := congrArg (fun q : ℚ => (q:ℝ)) hq
  simpa only [Rat.cast_mul,Rat.cast_intCast,mixture,coefficient,index] using hr

lemma moment_sound {w} (tab : Controls.Table w 200) (S : ℤ) (j : Fin 4) (b : Box)
    (h : checkMoments theta tab S j b = true) (i : Fin b.vs.length) (e : Bool) (d : Fin 7) :
    (tab.mom i.val e d.val:ℝ)=(S:ℝ)*momentR theta j b i e d.val := by
  obtain ⟨_,_,he⟩ := of_decide_eq_true h
  have hh : (tab.mom i.val e d.val:ℝ)=(S:ℝ)*(momentQ theta j b i e d.val:ℝ) := by
    exact_mod_cast he i e d
  rwa [moment_cast] at hh

lemma eval_dot (f : ℕ → ℕ → ℝ) (m : ℕ → ℝ) (u : ℝ) :
    eval 4 (fun i => ∑ d ∈ range 7, f i d*m d) u =
      ∑ d ∈ range 7, eval 4 (fun i => f i d) u*m d := by
  unfold eval
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro i _
  ring

lemma table_polynomial_eq {w} (tab : Controls.Table w 200) (D S : ℤ)
    (j : Fin 4) (b : Box) (H : ℚ) (rows : Fin b.vs.length → List Term)
    (hc : ∀ i, HeavyPrice.checkMatch tab i.val D H (rows i) = true)
    (hm : checkMoments theta tab S j b = true)
    (i k : Fin b.vs.length) (e : Bool) (l : Fin 4) (neg : Bool) (a : Fin 5) (u : ℝ) :
    tab.polynomial i.val k.val e (l.val*10+(if neg then 5 else 0)+a.val) u =
      (D:ℝ)*(S:ℝ)*((∑ d ∈ range 7, reduced (rows i) j H l neg a u d*momentR theta j b k e d)+
        (∑ d ∈ range 7, reduced (rows k) j H l neg a u d*momentR theta j b i e d)) := by
  have he (c : ℕ) (hcc : c<5) :
      (tab.value i.val k.val e (5*(l.val*10+(if neg then 5 else 0)+a.val)+c):ℝ) =
      (D:ℝ)*(S:ℝ)*((∑ d ∈ range 7, (mixture (rows i) j H l neg a c d:ℝ)*momentR theta j b k e d)+
        (∑ d ∈ range 7, (mixture (rows k) j H l neg a c d:ℝ)*momentR theta j b i e d)) := by
    have idx : 5*(l.val*10+(if neg then 5 else 0)+a.val)+c =
        l.val*50+(if neg then 25 else 0)+a.val*5+c := by cases neg <;> simp <;> omega
    rw [idx]
    unfold Controls.Table.value
    push_cast
    have left : (∑ d ∈ range 7, ((tab.col i.val d).coeff
        (l.val*50+(if neg then 25 else 0)+a.val*5+c):ℝ)*tab.mom k.val e d) =
        (D:ℝ)*(S:ℝ)*(∑ d ∈ range 7, (mixture (rows i) j H l neg a c d:ℝ)*momentR theta j b k e d) := by
      rw [mul_sum]
      apply sum_congr rfl; intro d hd
      rw [match_sound tab i.val D (rows i) j H (hc i) l neg a ⟨c,hcc⟩ ⟨d,mem_range.mp hd⟩,
        moment_sound theta tab S j b hm k e ⟨d,mem_range.mp hd⟩]
      ring
    have right : (∑ d ∈ range 7, ((tab.col k.val d).coeff
        (l.val*50+(if neg then 25 else 0)+a.val*5+c):ℝ)*tab.mom i.val e d) =
        (D:ℝ)*(S:ℝ)*(∑ d ∈ range 7, (mixture (rows k) j H l neg a c d:ℝ)*momentR theta j b i e d) := by
      rw [mul_sum]
      apply sum_congr rfl; intro d hd
      rw [match_sound tab k.val D (rows k) j H (hc k) l neg a ⟨c,hcc⟩ ⟨d,mem_range.mp hd⟩,
        moment_sound theta tab S j b hm i e ⟨d,mem_range.mp hd⟩]
      ring
    rw [left,right]; ring
  unfold Controls.Table.polynomial
  have ee : eval 4 (fun c => (tab.value i.val k.val e
      (5*(l.val*10+(if neg then 5 else 0)+a.val)+c):ℝ)) u =
      eval 4 (fun c => (D:ℝ)*(S:ℝ)*
        ((∑ d ∈ range 7, (mixture (rows i) j H l neg a c d:ℝ)*momentR theta j b k e d)+
         (∑ d ∈ range 7, (mixture (rows k) j H l neg a c d:ℝ)*momentR theta j b i e d))) u := by
    apply sum_congr rfl; intro c hc'
    exact congrArg (fun v : ℝ => v*basis 4 c u) (he c (mem_range.mp hc'))
  rw [ee,HeavyRecipe.eval_mul,HeavyRecipe.eval_add,eval_dot,eval_dot]
  rfl

theorem paired_positive {w} (tab : Controls.Table w 200) (ht : tab.check = true)
    (D S : ℤ) (hD : 0<D) (j : Fin 4) (b : Box) (H : ℚ)
    (rows : Fin b.vs.length → List Term)
    (hc : ∀ i, HeavyPrice.checkMatch tab i.val D H (rows i) = true)
    (hm : checkMoments theta tab S j b = true)
    (i k : Fin b.vs.length) (e : Bool) (l : Fin 4) (neg : Bool) (a : Fin 5)
    {u : ℝ} (hu : u ∈ UnitI) :
    0 < (∑ d ∈ range 7, reduced (rows i) j H l neg a u d*momentR theta j b k e d)+
        (∑ d ∈ range 7, reduced (rows k) j H l neg a u d*momentR theta j b i e d) := by
  obtain ⟨hS,hlen,_⟩ := of_decide_eq_true hm
  have hp := tab.polynomial_pos ht (i:=i.val) (j:=k.val)
    (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact k.isLt)
    (a:=l.val*10+(if neg then 5 else 0)+a.val) (by have hl := l.isLt; have ha := a.isLt; cases neg <;> simp <;> omega)
    e hu
  rw [table_polynomial_eq theta tab D S j b H rows hc hm] at hp
  have hDS : (0:ℝ)<(D:ℝ)*(S:ℝ) := mul_pos (by exact_mod_cast hD) (by exact_mod_cast hS)
  exact pos_of_mul_pos_right hp hDS.le

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

theorem valid {w} (tab : Controls.Table w 200) (ht : tab.check = true)
    (D S : ℤ) (hD : 0<D) (j : Fin 4) (hj : j=1 ∨ j=2) (b : Box) (H : ℚ)
    (hH : (0:ℝ)<H) (rows : Fin b.vs.length → List Term)
    (hc : ∀ i, HeavyPrice.checkMatch tab i.val D H (rows i) = true)
    (hm : checkMoments theta tab S j b = true) (hs : ∀ i, HeavyPrice.termsSafe j (rows i) = true)
    (hsource : ∀ i, ∀ a ∈ rows i, HeavySource.SourceSafe a.src)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (hz : O.sheets.z ≤ (H:ℝ)^2)
    (t : ℝ) (hez : O.sheets.z=Middle.mix t (Middle.lo b) (Middle.hi b)) :
    Middle.Valid O j b t
      (fun i e => rowSurface (rows i) theta j H O (if e then Middle.hi b else Middle.lo b)) := by
  have polar (i k : Fin b.vs.length) (e : Bool) (v : V) :
      0 < (∑ d ∈ range 7, reduced (rows i) j H (O.label v) (coordinate O v).neg
        (coordinate O v).k (coordinate O v).u d*momentR theta j b k e d)+
        (∑ d ∈ range 7, reduced (rows k) j H (O.label v) (coordinate O v).neg
        (coordinate O v).k (coordinate O v).u d*momentR theta j b i e d) :=
    paired_positive theta tab ht D S hD j b H rows hc hm i k e (O.label v)
      (coordinate O v).neg (coordinate O v).k (coordinate O v).unit
  have eq (i k : Fin b.vs.length) (e : Bool) (v : V) :
      Middle.polar j b
        (fun a e => rowSurface (rows a) theta j H O (if e then Middle.hi b else Middle.lo b)) i k e v =
      chart (O.offset v)^2*((∑ d ∈ range 7, reduced (rows i) j H (O.label v) (coordinate O v).neg
        (coordinate O v).k (coordinate O v).u d*momentR theta j b k e d)+
        (∑ d ∈ range 7, reduced (rows k) j H (O.label v) (coordinate O v).neg
        (coordinate O v).k (coordinate O v).u d*momentR theta j b i e d)) := by
    unfold Middle.polar rowSurface
    rw [surface_dot theta _ _ _ _ _ _ _ rfl,surface_dot theta _ _ _ _ _ _ _ rfl]
    ring
  constructor
  · intro i e v; exact row_fee (rows i) theta j (hs i) H O _ v
  · intro i
    change avg (fun v => Middle.value
      (fun e => rowSurface (rows i) theta j H O (if e then Middle.hi b else Middle.lo b))
      t j (Exterior.abc O) v)  ≤  0
    have hv : (fun v => Middle.value
        (fun e => rowSurface (rows i) theta j H O (if e then Middle.hi b else Middle.lo b))
        t j (Exterior.abc O) v) =
        (fun v => (rowSurface (rows i) theta j H O O.sheets.z v).val j (Exterior.abc O)) := by
      funext v
      have he := value_interpolate (rows i) theta j H O (Middle.lo b) (Middle.hi b) t v (Exterior.abc O)
      rw [← hez] at he
      exact he
    rw [hv]
    exact row_safe (rows i) theta j (hs i) H hj hH hd O hz (hsource i)
  · intro i k e v
    rw [eq]
    exact mul_nonneg (sq_nonneg _) (polar i k e v).le
  · intro i k e v hx
    rw [eq]
    exact mul_pos hx (polar i k e v)

theorem valid_false (O : OrderedSheets s.θ) (hp : 0<O.sheets.width)
    (j : Fin 4) (b : Box) (hhull : Exterior.abc O ∈ hull b.vs)
    (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1)
    (f : Fin b.vs.length → Bool → V → Middle.Surface) (hf : Middle.Valid O j b t f) : False := by
  have he : Point.atVec '' {v | v ∈ b.vs} = Set.range (Middle.vertex b) := by
    ext x; simp only [Set.mem_image,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨a,h1,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h1
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
  unfold hull at hhull
  rw [he] at hhull
  obtain ⟨w,h0,h1,hw⟩ := Exterior.coordinates (Middle.vertex b) hhull
  apply Exterior.no_mixture w
    (fun i k => avg (Middle.value (f i) t j (Middle.vertex b k))) h0 h1
      (Middle.positive_pair O hp hl hu hf)
  intro i
  apply (Middle.Jensen (f i) j t hl hu (hf.fee i) w (Middle.vertex b) h0 h1).trans
  rw [← hw]
  exact hf.safe i

theorem cell_exclude {w} (tab : Controls.Table w 200) (ht : tab.check = true)
    (D S : ℤ) (hD : 0<D) (j : Fin 4) (hj : j=1 ∨ j=2) (b : Box) (H : ℚ)
    (hH : (0:ℝ)<H) (heH : (b.hi:ℝ)/10000=H)
    (rows : Fin b.vs.length → List Term)
    (hc : ∀ i, HeavyPrice.checkMatch tab i.val D H (rows i) = true)
    (hm : checkMoments theta tab S j b = true) (hs : ∀ i, HeavyPrice.termsSafe j (rows i) = true)
    (hsource : ∀ i, ∀ a ∈ rows i, HeavySource.SourceSafe a.src)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (hp : 0<O.sheets.width)
    (hb : b.Contains (Exterior.abc O) O.sheets.width) : False := by
  have hz : O.sheets.z ≤ (H:ℝ)^2 := by
    rw [← O.sheets.width_sq]
    apply pow_le_pow_left₀ O.sheets.width_nonneg
    have := hb.2.1
    linarith only [this,heH]
  obtain ⟨t,hl,hu,hez⟩ := Middle.interpolate hb
  rw [O.sheets.width_sq] at hez
  have hf := valid theta tab ht D S hD j hj b H hH rows hc hm hs hsource hd O hz t hez
  exact valid_false O hp j b hb.2.2 t hl hu _ hf
end
end Kuramoto.Middle.HeavySemantic
