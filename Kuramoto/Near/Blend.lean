import Kuramoto.Near.Tiles
namespace Kuramoto.Near.Central
open Kuramoto.Near.Poly Mu0 Finset
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [Nonempty V] {s : Far.St V} {θ : V → ℝ}

/-- The integrated affine price in the three projected coordinates. -/
structure Bill where
  base : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
def Bill.eval (f : Bill) (x : Vec) := f.base+f.a*x.1+f.b*x.2.1+f.d*x.2.2
def Bill.J (f : Bill) := f.a-f.b
def Bill.score (f : Bill) (P : FullSheets θ) (x : Vec) :=
  f.eval x - (23/100*P.z*f.J+4/1000*V4 P+2*(1/10^12)*S P)
def Card.total (c : Card) (p : Fin 15 → Bill) (P : FullSheets θ) (i : Fin c.vs.length)
    (x : Vec) := ∑ d, (c.weight i d:ℝ)*(p d).score P x
def Card.pt (c : Card) (i : Fin c.vs.length) := (c.vs.get i).atVec
def Card.polar (c : Card) (p : Fin 15 → Bill) (P : FullSheets θ) :=
  ∀ i j, 0 ≤ c.total p P i (c.pt j) + c.total p P j (c.pt i)

lemma weak (t : I → ℝ) (G : I → I → ℝ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1)
    (hp : ∀ i j, 0 ≤ G i j + G j i) (hg : ∀ i, ∑ j, t j * G i j < 0) : False := by
  have hz : ∃ i, 0 < t i := by
    by_contra! hn
    have : ∑ i, t i ≤ 0 := sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨u,hu⟩ := hz
  have hn : ∑ i, ∑ j, t i*t j*G i j < 0 := by
    simp only [mul_assoc,← mul_sum]
    exact sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i) (hg i).le)
      ⟨u,mem_univ _,mul_neg_of_pos_of_neg hu (hg u)⟩
  have hm : 0 ≤ ∑ i, ∑ j, t i*t j*(G i j+G j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h0 i) (h0 j)) (hp i j)
  rw [Kernel.polarization_identity] at hn; linarith

omit [Nonempty V] in
lemma Bill.mix (p : Bill) (P : FullSheets θ) (w : I → ℝ) (v : I → Vec) (hw : ∑ i, w i = 1) :
    p.score P (∑ i, w i • v i) = ∑ i, w i * p.score P (v i) := by
  simp only [score,eval,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mul_sum]
  simp_rw [mul_left_comm p.a (w _),mul_left_comm p.b (w _),mul_left_comm p.d (w _)]
  simp only [← sum_mul,hw,one_mul]

omit [Nonempty V] in
lemma select {c : Card} (hc : c ∈ cards) {p : Fin 15 → Bill} (P : FullSheets θ)
    {x : Vec} (he : x ∈ hull c.vs) (hp : c.polar p P) : ∃ d, 0 ≤ (p d).score P x := by
  have eq : Point.atVec '' {v | v ∈ c.vs} = Set.range c.pt := by
    ext x; simp only [Set.mem_image,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
  unfold hull at he; rw [eq] at he
  obtain ⟨w,h0,h1,hw⟩ := Exterior.coordinates c.pt he
  by_contra! hn
  apply weak w (fun i j => c.total p P i (c.pt j)) h0 h1 hp
  intro i
  unfold Card.total
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (w _) (c.weight i _:ℝ),← mul_sum,← Bill.mix _ P w c.pt h1,← hw]
  obtain ⟨d,hd⟩ := positive c hc i
  exact sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn k).le)
    ⟨d,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hd) (hn d)⟩

theorem finish (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.width) (hh : O.sheets.width ≤ 101/10000)
    (hs : deviation O ≤ 61/10000) (p : Fin 15 → Bill)
    (upper : ∀ d, (p d).J ≤ 8*S O.sheets ∧
      (p d).eval (r O,v O,e O)-1/10^12*S O.sheets+14/10000*opp s O+reserve O.sheets ≤ 0)
    (lower : ∀ c ∈ cards, c.band O.sheets.width → c.polar p O.sheets) : False := by
  have hc := cuts hd O hs
  obtain ⟨c,hm,hb,hx⟩ := covered (project hd O hp hh hs hc) hp hh
  obtain ⟨d,hy⟩ := select hm O.sheets hx (lower c hm hb)
  have h := moments O.sheets
  have hz : 0 < O.sheets.z := by rw [← O.sheets.width_sq]; positivity
  have hw : O.sheets.z ≤ (101/10000)^2 := by
    rw [← O.sheets.width_sq]; exact pow_le_pow_left₀ hp.le hh 2
  obtain ⟨ho,ho'⟩ := opposite hd O hp hh hs
  apply cancel (hz.trans_le h.low) (boundS O hh) h.low hw h.vpos h.gap ho ho' hc.nonneg
    le_rfl (upper d).1 (upper d).2
  simp only [Bill.score,Bill.eval,Bill.J] at *
  linarith only [hy]
end
end Kuramoto.Near.Central
