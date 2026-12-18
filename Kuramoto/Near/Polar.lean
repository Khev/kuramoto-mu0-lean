import Kuramoto.Near.Surface
namespace Kuramoto.Near.Middle
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] [Nonempty V] {s : Far.St V}

def mix (t a b : ℝ) := (1-t)*a+t*b
lemma mixpos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 < mix t a b := by
  rcases hu.eq_or_lt with e|e
  · simpa [mix,e]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) ha) (mul_nonneg hl hb.le)

def vertex (b : Box) (i : Fin b.vs.length) := (b.vs.get i).atVec
def value (f : Bool → V → Surface) (t : ℝ) (j : Fin 4) (x : Vec) (a : V) :=
  mix t ((f false a).val j x) ((f true a).val j x)

def polar (j : Fin 4) (b : Box) (f : Fin b.vs.length → Bool → V → Surface)
    (i k : Fin b.vs.length) (e : Bool) (a : V) :=
  (f i e a).val j (vertex b k) + (f k e a).val j (vertex b i)

structure Valid (O : OrderedSheets s.θ) (j : Fin 4) (b : Box) (t : ℝ)
    (f : Fin b.vs.length → Bool → V → Surface) : Prop where
  fee : ∀ i e a, 0 ≤ (f i e a).fee
  safe : ∀ i, avg (value (f i) t j (Exterior.abc O)) ≤ 0
  sign : ∀ i k e a, 0 ≤ polar j b f i k e a
  strict : ∀ i k e a, 0 < chart (O.offset a)^2 → 0 < polar j b f i k e a

omit [Nonempty V] in
lemma Jensen (f : Bool → V → Surface) (j : Fin 4) (t : ℝ)
    (hl : 0 ≤ t) (hu : t ≤ 1) (hf : ∀ e a, 0 ≤ (f e a).fee)
    (w : I → ℝ) (x : I → Vec) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ i, w i*avg (value f t j (x i)) ≤ avg (value f t j (∑ i, w i • x i)) := by
  simp_rw [← avg_mul]
  rw [← avg_sum]
  apply avg_mono;intro a
  simp only [value,mix,mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (w _) (1-t),mul_left_comm (w _) t,← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Surface.mix w x j _ (hf false a) hw hs) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (Surface.mix w x j _ (hf true a) hw hs) hl)

lemma positive_pair (O : OrderedSheets s.θ) (hp : 0 < O.sheets.width)
    {j : Fin 4} {b : Box} {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1)
    {f : Fin b.vs.length → Bool → V → Surface} (ok : Valid O j b t f)
    (i k : Fin b.vs.length) :
    0 < avg (value (f i) t j (vertex b k)) + avg (value (f k) t j (vertex b i)) := by
  have e (a) : value (f i) t j (vertex b k) a + value (f k) t j (vertex b i) a =
      mix t (polar j b f i k false a) (polar j b f i k true a) := by
    unfold value mix polar; ring
  rw [← avg_add]
  unfold avg; apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  obtain ⟨u,h⟩ := Exterior.chart_pos O hp
  simp_rw [e]
  exact sum_pos' (fun a _ => add_nonneg
    (mul_nonneg (sub_nonneg.mpr hu) (ok.sign i k false a))
    (mul_nonneg hl (ok.sign i k true a)))
    ⟨u,mem_univ _,mixpos (ok.strict i k false u h) (ok.strict i k true u h) hl hu⟩

def Prices (j : Fin 4) (cells : List Box) :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, (∀ i, O.X i ≤ O.X j) →
      ∀ b ∈ cells, b.Contains (Exterior.abc O) O.sheets.width →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → O.sheets.z = mix t (lo b) (hi b) →
          ∃ f, Valid O j b t f

theorem priced {j : Fin 4} {cells : List Box} (hb : cells.all (fun b => decide (0 < b.lo)) = true)
    (h : Prices j cells) : Eliminated j cells := by
  intro V _ _ s hd O hm b hmem hc
  have ha : 0 < (b.lo:ℝ) := by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hb b hmem)
  have hp : 0 < O.sheets.width := by linarith only [hc.1,ha]
  obtain ⟨t,hl,hu,ht⟩ := interpolate hc
  rw [O.sheets.width_sq] at ht
  obtain ⟨f,hf⟩ := h V s hd O hm b hmem hc t hl hu ht
  have he := hc.2.2
  have eq : Point.atVec '' {v | v ∈ b.vs} = Set.range (vertex b) := by
    ext x; simp only [Set.mem_image,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨a,h1,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h1
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
  unfold hull at he; rw [eq] at he
  obtain ⟨w,h0,h1,hw⟩ := Exterior.coordinates (vertex b) he
  apply Exterior.no_mixture w (fun i k => avg (value (f i) t j (vertex b k))) h0 h1
    (positive_pair O hp hl hu hf)
  intro i
  apply (Jensen (f i) j t hl hu (hf.fee i) w (vertex b) h0 h1).trans
  rw [← hw]
  exact hf.safe i
end
end Kuramoto.Near.Middle
