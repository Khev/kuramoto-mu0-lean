import Kuramoto.Near.Price
namespace Kuramoto.Near.Exterior
open Kuramoto.Near.Poly Mu0 Finset
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [Nonempty V] {s : Far.St V}
variable {θ : V → ℝ}
def cost (O : OrderedSheets θ) (p : Price) (v : Vec) :=
  avg fun u => (chart (O.offset u))^2*val p v (O.label u) (chart (O.offset u))

def Safe (p : Price) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      cost O p (abc O) ≤ 0

variable {p q : Price}
lemma val_add (v : Vec) (j : Fin 4) (x : ℝ) :
    val (add p q) v j x = val p v j x + val q v j x := by
  unfold val; rw [← sum_add_distrib]; apply sum_congr rfl
  intro i _; simp only [Lin.ev,add,Int.cast_add]; ring

lemma val_scale (v : Vec) (j : Fin 4) (x : ℝ) (k : ℕ) :
    val (scale k p) v j x = k*val p v j x := by
  unfold val; rw [mul_sum]; apply sum_congr rfl
  intro i _; simp only [Lin.ev,scale,Int.cast_mul,Int.cast_natCast]; ring

lemma Safe.add (a : Safe p) (b : Safe q) : Safe (add p q) := by
  intro V _ _ s hd O hp hh
  unfold cost; simp_rw [val_add,mul_add,avg_add]
  exact add_nonpos (a V s hd O hp hh) (b V s hd O hp hh)
lemma Safe.scale (k : ℕ) (a : Safe p) : Safe (scale k p) := by
  intro V _ _ s hd O hp hh
  unfold cost; simp_rw [val_scale,mul_left_comm _ (k:ℝ),avg_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (a V s hd O hp hh)

lemma chart_pos (O : OrderedSheets θ) (hp : 0 < O.sheets.width) :
    ∃ u, 0 < (chart (O.offset u))^2 := by
  by_contra! h
  have eq : O.sheets.q = fun _ => 0 := by
    funext u
    have h0 := sq_eq_zero_iff.mp ((h u).antisymm (sq_nonneg _))
    have hs := chart_sin (O.offset u)
    rw [h0,zero_div] at hs
    rw [O.sheets.q_eq]
    cases h : O.reflect <;> simp [OrderedSheets.offset,h] at hs <;> simp [hs]
  have he := O.sheets.mean_q
  rw [eq,avg_const,← O.sheets.width_sq] at he
  exact (pow_pos hp 2).ne he

lemma strict_avg (O : OrderedSheets θ) (hp : 0 < O.sheets.width) {a b : Item}
    (h : Strict a b) : 0 < cost O a.p b.v.atVec + cost O b.p a.v.atVec := by
  unfold cost; rw [← avg_add]; unfold avg
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  simp only [← mul_add]
  have hs (u : V) := h (O.label u) _ (chart_bound (O.offset_abs u))
  obtain ⟨u,hu⟩ := chart_pos O hp
  exact sum_pos' (fun v _ => mul_nonneg (sq_nonneg _) (hs v).le)
    ⟨u,mem_univ _,mul_pos hu (hs u)⟩

lemma Lin.ev_mix (f : Lin) (w : I → ℝ) (v : I → Vec) (hw : ∑ i, w i = 1) :
    f.ev (∑ i, w i • v i) = ∑ i, w i * f.ev (v i) := by
  simp only [Lin.ev,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_add,sum_add_distrib,mul_sum]
  rw [← sum_mul,hw,one_mul]
  simp_rw [mul_left_comm (f.a:ℝ) (w _),mul_left_comm (f.b:ℝ) (w _),mul_left_comm (f.c:ℝ) (w _)]

omit [Nonempty V] in
lemma cost_mix (O : OrderedSheets θ) (w : I → ℝ) (v : I → Vec) (hw : ∑ i, w i = 1) :
    cost O p (∑ i, w i • v i) = ∑ i, w i * cost O p (v i) := by
  unfold cost; simp_rw [← avg_mul]; rw [← avg_sum]
  congr 1; funext u
  unfold val; simp_rw [Lin.ev_mix _ w v hw,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

lemma coordinates (v : I → Vec) {A : Vec} (h : A ∈ convexHull ℝ (Set.range v)) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ A = ∑ i, w i • v i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, hw, hw1, hrep⟩ := h
  refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with hi
    · exact hw i hi
    · exact le_refl _
  · simpa using hw1
  · rw [affineCombination_eq_linear_combination s v w hw1] at hrep
    rw [← hrep]
    simp
lemma no_mixture (t : I → ℝ) (G : I → I → ℝ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1)
    (hp : ∀ i j, 0 < G i j + G j i) (hg : ∀ i, ∑ j, t j * G i j ≤ 0) : False := by
  have hz : ∃ i, 0 < t i := by
    by_contra! hn
    have : ∑ i, t i ≤ 0 := sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨u,hu⟩ := hz
  have hn : ∑ i, ∑ j, t i*t j*G i j ≤ 0 := by
    simp only [mul_assoc,← mul_sum]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i) (hg i)
  have hm : 0 < ∑ i, ∑ j, t i*t j*(G i j+G j i) := by
    have ha (i j) := mul_nonneg (mul_nonneg (h0 i) (h0 j)) (hp i j).le
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => ha i j)
    exact ⟨u,mem_univ _,sum_pos' (fun j _ => ha u j)
      ⟨u,mem_univ _,mul_pos (mul_pos hu hu) (hp u u)⟩⟩
  rw [Kernel.polarization_identity] at hn; linarith

def Covers (t : Cell) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      ∀ vs ∈ t.leaves, abc O ∈ hull vs → False

lemma Covers.fork {r : Plane} {l t : Cell} (a : Covers l) (b : Covers t) :
    Covers (.fork r l t) := by
  intro V _ _ s hd O hp hh vs hv
  simp only [Cell.leaves,List.mem_append] at hv
  rcases hv with h|h
  · exact a V s hd O hp hh vs h
  · exact b V s hd O hp hh vs h

def Valid : List Item → Prop
  | [] => True
  | a::as => Safe a.p ∧ Valid as
lemma Valid.mem {as : List Item} (h : Valid as) : ∀ a ∈ as, Safe a.p := by
  induction as with
  | nil => simp
  | cons a as ih => exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

theorem Covers.ofTable {as : List Item} {ts : List (List (Fin 4 → Tree))}
    (ok : goodTable as ts = true) (h : Valid as) : Covers (.leaf (as.map Item.v)) := by
  intro V _ _ s hd O hp hh vs hv he
  simp only [Cell.leaves,List.mem_singleton] at hv
  subst vs
  let v := fun i : Fin as.length => (as.get i).v.atVec
  have eq : Point.atVec '' {v | v ∈ as.map Item.v} = Set.range v := by
    ext x
    simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_map,Set.mem_range]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i,he⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨_,List.get_mem as i,rfl⟩,rfl⟩
  unfold hull at he
  rw [eq] at he
  obtain ⟨w,h0,h1,hw⟩ := coordinates v he
  apply no_mixture w (fun i j => cost O (as.get i).p (v j)) h0 h1
  · intro i j
    exact strict_avg O hp (good_sound ok _ (List.get_mem _ _) _ (List.get_mem _ _))
  · intro i
    rw [← cost_mix O w v h1,← hw]
    exact h.mem _ (List.get_mem as i) V s hd O hp hh

theorem Covers.empty : Covers (.leaf []) :=
  ofTable (as:=[]) (ts:=[]) rfl True.intro
end
end Kuramoto.Near.Exterior
