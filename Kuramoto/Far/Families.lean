import Kuramoto.Far.Moments

/-!
# The positivity families of the far relaxation

Each family is a kernel `H f g` in the moments which is a positive kernel for every stable state:
phase Grams, degree Grams, Hessian Grams, edge and complement Grams; plus the torque identity.
-/

open Finset ComplexConjugate

namespace Kuramoto.Far.St

variable {V : Type} [Fintype V] (s : St V)

/-- `N` with an arbitrary weight matrix. -/
noncomputable def NB (B : V → V → ℝ) (a b : ℤ) : ℂ :=
  (∑ u, ∑ v, (B u v : ℂ) * (s.e a u * s.e b v)) / s.nn ^ 2

lemma N_eq_NB (a b : ℤ) : s.N a b = s.NB s.A a b := rfl

lemma e_mul (a b : ℤ) (u : V) : s.e a u * s.e b u = s.e (a + b) u := (s.e_add a b u).symm

lemma conj_mul_e (k l : ℤ) (u : V) : conj (s.e k u) * s.e l u = s.e (l - k) u := by
  rw [conj_e, e_mul]; congr 1; ring

lemma NB_one (a b : ℤ) : s.NB (fun _ _ => 1) a b = s.rho a * s.rho b := by
  unfold NB rho
  simp only [Complex.ofReal_one, one_mul]
  rw [← Finset.sum_mul_sum, sq, div_mul_div_comm]

lemma NB_sub (B C : V → V → ℝ) (a b : ℤ) :
    s.NB (fun u v => B u v - C u v) a b = s.NB B a b - s.NB C a b := by
  unfold NB
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  push_cast; ring

lemma NB_symm (B : V → V → ℝ) (hB : ∀ u v, B u v = B v u) (a b : ℤ) :
    s.NB B a b = s.NB B b a := by
  have h : ∑ u, ∑ v, (B u v : ℂ) * (s.e a u * s.e b v)
      = ∑ u, ∑ v, (B u v : ℂ) * (s.e b u * s.e a v) := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hB v u, mul_comm (s.e a v)]
  unfold NB
  rw [h]

/-- pulling a real part out of a weighted sum -/
lemma re_sum_real {P : Type} [Fintype P] (w : P → ℝ) (g : P → ℂ) :
    ∑ p, w p * (g p).re = (∑ p, (w p : ℂ) * g p).re := by
  rw [Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Complex.re_ofReal_mul]

/-! ### Phase Grams -/

/-- phase kernel: features are products of two marks -/
noncomputable def Hpg (f g : ℤ × ℤ) : ℝ :=
  (s.rho (-f.1) * s.rho (-f.2) * (s.rho g.1 * s.rho g.2)).re

lemma psd_pg : PSDk s.Hpg := by
  refine psdk_of_nonneg (P := Unit) (fun _ => 1) (fun f _ => s.rho f.1 * s.rho f.2)
    (fun _ => zero_le_one) fun f g => ?_
  simp only [Hpg, univ_unique, sum_singleton, one_mul, map_mul, conj_rho]

/-! ### Degree Grams -/

noncomputable def Hdeg (mu : ℝ) (f g : ℤ × ℤ) : ℝ :=
  (s.N (g.1 - f.1) 0 * (s.rho (-f.2) * s.rho g.2)).re
    - mu * (s.rho (g.1 - f.1) * (s.rho (-f.2) * s.rho g.2)).re

lemma psd_deg (mu : ℝ) (hd : ∀ u, mu * Fintype.card V ≤ ∑ v, s.A u v) : PSDk (s.Hdeg mu) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · -- empty vertex set: everything vanishes
    refine psdk_of_nonneg (P := V) (fun _ => 0) (fun _ _ => 0) (fun _ => le_rfl) fun f g => ?_
    simp [Hdeg, N, rho]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine psdk_of_nonneg (P := V)
    (fun u => ((∑ v, s.A u v) - mu * Fintype.card V) / (Fintype.card V : ℝ) ^ 2)
    (fun f u => s.e f.1 u * s.rho f.2) (fun u => ?_) fun f g => ?_
  · exact div_nonneg (by linarith [hd u]) (by positivity)
  · rw [re_sum_real]
    have key : ∀ u, conj (s.e f.1 u * s.rho f.2) * (s.e g.1 u * s.rho g.2)
        = s.e (g.1 - f.1) u * (s.rho (-f.2) * s.rho g.2) := by
      intro u
      rw [map_mul, conj_rho, ← conj_mul_e]; ring
    simp only [key]
    unfold Hdeg
    rw [← Complex.re_ofReal_mul, ← Complex.sub_re]
    congr 1
    set M := s.rho (-f.2) * s.rho g.2
    set d := g.1 - f.1
    have hnn : s.nn ≠ 0 := s.nn_ne
    have e1 : s.N d 0 = ∑ u, ((∑ v, s.A u v : ℝ) : ℂ) * s.e d u / s.nn ^ 2 := by
      unfold N
      rw [sum_div]
      refine sum_congr rfl fun u _ => ?_
      rw [Complex.ofReal_sum, sum_mul]
      simp only [e_zero, mul_one]
    have e2 : s.rho d = ∑ u, s.nn * s.e d u / s.nn ^ 2 := by
      unfold rho
      rw [sum_div]
      refine sum_congr rfl fun u _ => ?_
      field_simp
    rw [e1, e2, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have : ((Fintype.card V : ℝ) : ℂ) = s.nn := by simp [nn]
    push_cast
    rw [show ((Fintype.card V : ℕ) : ℂ) = s.nn from rfl]
    ring

/-! ### Edge and complement Grams -/

/-- edge kernel with weight matrix `B` (a feature is `(a, b, r)`) -/
noncomputable def HB (B : V → V → ℝ) (par : ℝ) (f g : ℤ × ℤ × ℤ) : ℝ :=
  (s.NB B (g.1 - f.1) (g.2.1 - f.2.1) * (s.rho (-f.2.2) * s.rho g.2.2)).re
    + par * (s.NB B (g.2.1 - f.1) (g.1 - f.2.1) * (s.rho (-f.2.2) * s.rho g.2.2)).re

lemma psd_HB (B : V → V → ℝ) (hB : ∀ u v, B u v = B v u) (h0 : ∀ u v, 0 ≤ B u v)
    (par : ℝ) (hp : par * par = 1) : PSDk (s.HB B par) := by
  refine psdk_of_nonneg (P := V × V)
    (fun p => B p.1 p.2 / (2 * (Fintype.card V : ℝ) ^ 2))
    (fun f p => (s.e f.1 p.1 * s.e f.2.1 p.2 + par * (s.e f.2.1 p.1 * s.e f.1 p.2)) * s.rho f.2.2)
    (fun p => div_nonneg (h0 _ _) (by positivity)) fun f g => ?_
  obtain ⟨a, b, r⟩ := f
  obtain ⟨c, d, t⟩ := g
  rw [re_sum_real]
  simp only [HB]
  rw [← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  have hpC : (par : ℂ) * par = 1 := by exact_mod_cast hp
  have key : ∀ p : V × V, conj ((s.e a p.1 * s.e b p.2 + par * (s.e b p.1 * s.e a p.2)) * s.rho r)
      * ((s.e c p.1 * s.e d p.2 + par * (s.e d p.1 * s.e c p.2)) * s.rho t)
      = (s.e (c - a) p.1 * s.e (d - b) p.2 + s.e (d - b) p.1 * s.e (c - a) p.2
        + par * (s.e (d - a) p.1 * s.e (c - b) p.2 + s.e (c - b) p.1 * s.e (d - a) p.2))
        * (s.rho (-r) * s.rho t) := by
    intro p
    simp only [← conj_mul_e, map_mul, map_add, conj_rho, Complex.conj_ofReal]
    linear_combination (conj (s.e b p.1) * conj (s.e a p.2) * s.e d p.1 * s.e c p.2
      * s.rho (-r) * s.rho t) * hpC
  simp only [key]
  have sumNB : ∀ x y : ℤ, ∑ p : V × V, (B p.1 p.2 : ℂ) / (2 * s.nn ^ 2) * (s.e x p.1 * s.e y p.2)
      = s.NB B x y / 2 := by
    intro x y
    rw [Fintype.sum_prod_type]
    unfold NB
    simp only [sum_div]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    ring
  set M := s.rho (-r) * s.rho t
  have : ∀ p : V × V, (((B p.1 p.2 / (2 * (Fintype.card V : ℝ) ^ 2) : ℝ)) : ℂ)
      * ((s.e (c - a) p.1 * s.e (d - b) p.2 + s.e (d - b) p.1 * s.e (c - a) p.2
        + par * (s.e (d - a) p.1 * s.e (c - b) p.2 + s.e (c - b) p.1 * s.e (d - a) p.2)) * M)
      = (B p.1 p.2 : ℂ) / (2 * s.nn ^ 2) * (s.e (c - a) p.1 * s.e (d - b) p.2) * M
        + (B p.1 p.2 : ℂ) / (2 * s.nn ^ 2) * (s.e (d - b) p.1 * s.e (c - a) p.2) * M
        + (B p.1 p.2 : ℂ) / (2 * s.nn ^ 2) * (s.e (d - a) p.1 * s.e (c - b) p.2) * (par * M)
        + (B p.1 p.2 : ℂ) / (2 * s.nn ^ 2) * (s.e (c - b) p.1 * s.e (d - a) p.2) * (par * M) := by
    intro p
    push_cast
    rw [show ((Fintype.card V : ℕ) : ℂ) = s.nn from rfl]
    ring
  simp only [this, sum_add_distrib, ← sum_mul, sumNB]
  rw [s.NB_symm B hB (d - b) (c - a), s.NB_symm B hB (c - b) (d - a)]
  ring

/-! ### Hessian Grams -/

noncomputable def Hhess (f g : ℤ × ℤ) : ℝ :=
  ((s.N (g.1 - f.1 + 1) (-1) + s.N (g.1 - f.1 - 1) 1 - s.N (-f.1 + 1) (g.1 - 1)
    - s.N (-f.1 - 1) (g.1 + 1)) * (s.rho (-f.2) * s.rho g.2)).re

lemma psd_hess : PSDk s.Hhess := by
  intro l
  rw [qf_eq (P := V × V)
    (fun p => s.A p.1 p.2 * Real.cos (s.θ p.1 - s.θ p.2) / (Fintype.card V : ℝ) ^ 2)
    (fun f p => (s.e f.1 p.1 - s.e f.1 p.2) * s.rho f.2) s.Hhess ?_ l]
  · -- nonnegativity
    set y : V → ℂ := fun u => lc (fun (f : ℤ × ℤ) (u : V) => s.e f.1 u * s.rho f.2) l u with hy
    have hlc : ∀ p : V × V, lc (fun (f : ℤ × ℤ) (p : V × V) => (s.e f.1 p.1 - s.e f.1 p.2) * s.rho f.2) l p
        = y p.1 - y p.2 := by
      intro p
      simp only [hy]
      clear hy y
      induction l with
      | nil => simp [lc]
      | cons x r ih =>
        simp only [lc, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring
    have e1 := s.hess fun u => (y u).re
    have e2 := s.hess fun u => (y u).im
    have hs : ∑ p : V × V, s.A p.1 p.2 * Real.cos (s.θ p.1 - s.θ p.2) / (Fintype.card V : ℝ) ^ 2
        * Complex.normSq (lc (fun (f : ℤ × ℤ) (p : V × V) => (s.e f.1 p.1 - s.e f.1 p.2) * s.rho f.2) l p)
        = ((∑ u, ∑ v, s.A u v * Real.cos (s.θ u - s.θ v) * ((y u).re - (y v).re) ^ 2)
          + ∑ u, ∑ v, s.A u v * Real.cos (s.θ u - s.θ v) * ((y u).im - (y v).im) ^ 2)
          / (Fintype.card V : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [hlc, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [hs]
    exact div_nonneg (add_nonneg e1 e2) (by positivity)
  · -- the kernel
    rintro ⟨k, r⟩ ⟨l', t⟩
    rw [re_sum_real]
    simp only [Hhess]
    congr 1
    set M := s.rho (-r) * s.rho t with hM
    have sumN : ∀ x y : ℤ, ∑ p : V × V, (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e x p.1 * s.e y p.2)
        = s.N x y := by
      intro x y
      rw [Fintype.sum_prod_type]
      unfold N
      simp only [sum_div]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      ring
    have cosC : ∀ p : V × V, ((Real.cos (s.θ p.1 - s.θ p.2) : ℝ) : ℂ)
        = (s.e 1 p.1 * s.e (-1) p.2 + s.e (-1) p.1 * s.e 1 p.2) / 2 := fun p => s.cos_eq _ _
    have key : ∀ p : V × V,
        ((s.A p.1 p.2 * Real.cos (s.θ p.1 - s.θ p.2) / (Fintype.card V : ℝ) ^ 2 : ℝ) : ℂ)
          * (conj ((s.e k p.1 - s.e k p.2) * s.rho r) * ((s.e l' p.1 - s.e l' p.2) * s.rho t))
        = (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (l' - k + 1) p.1 * s.e (-1) p.2) * (M / 2)
        + (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (l' - k - 1) p.1 * s.e 1 p.2) * (M / 2)
        + (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e 1 p.1 * s.e (l' - k - 1) p.2) * (M / 2)
        + (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (-1) p.1 * s.e (l' - k + 1) p.2) * (M / 2)
        - (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (-k + 1) p.1 * s.e (l' - 1) p.2) * (M / 2)
        - (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (-k - 1) p.1 * s.e (l' + 1) p.2) * (M / 2)
        - (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (l' + 1) p.1 * s.e (-k - 1) p.2) * (M / 2)
        - (s.A p.1 p.2 : ℂ) / s.nn ^ 2 * (s.e (l' - 1) p.1 * s.e (-k + 1) p.2) * (M / 2) := by
      intro p
      push_cast [cosC p]
      rw [show ((Fintype.card V : ℕ) : ℂ) = s.nn from rfl, map_mul, map_sub, conj_rho]
      simp only [conj_e, sub_eq_add_neg, e_add, hM]
      ring
    simp only [key, sum_sub_distrib, sum_add_distrib, ← sum_mul, sumN]
    rw [s.N_symm 1 (l' - k - 1), s.N_symm (-1) (l' - k + 1), s.N_symm (l' + 1) (-k - 1),
      s.N_symm (l' - 1) (-k + 1)]
    ring

/-! ### Torque -/

lemma torque_sum (u : V) :
    ∑ v, (s.A u v : ℂ) * (s.e 1 u * s.e (-1) v - s.e (-1) u * s.e 1 v) = 0 := by
  have h := s.torque u
  have h2 : (∑ v, (s.A u v : ℂ) * ((s.e 1 u * s.e (-1) v - s.e (-1) u * s.e 1 v)
      * Complex.I / 2)) = 0 := by
    simp only [← sin_eq]
    have := congrArg (fun x : ℝ => (x : ℂ)) h
    simpa using this
  have : (∑ v, (s.A u v : ℂ) * (s.e 1 u * s.e (-1) v - s.e (-1) u * s.e 1 v))
      * (Complex.I / 2) = 0 := by
    rw [sum_mul, ← h2]
    refine sum_congr rfl fun v _ => ?_
    ring
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · simp at h

lemma torque_row (k : ℤ) (u : V) : ∑ v, (s.A u v : ℂ) * (s.e (k + 1) u * s.e (-1) v)
    = ∑ v, (s.A u v : ℂ) * (s.e (k - 1) u * s.e 1 v) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have : ∀ v, (s.A u v : ℂ) * (s.e (k + 1) u * s.e (-1) v)
        - (s.A u v : ℂ) * (s.e (k - 1) u * s.e 1 v)
      = s.e k u * ((s.A u v : ℂ) * (s.e 1 u * s.e (-1) v - s.e (-1) u * s.e 1 v)) := by
    intro v
    rw [sub_eq_add_neg k 1, e_add, e_add]; ring
  rw [sum_congr rfl fun v _ => this v, ← mul_sum, torque_sum, mul_zero]

lemma torque_eq (k : ℤ) : s.N (k + 1) (-1) = s.N (k - 1) 1 := by
  unfold N
  rw [sum_congr rfl fun u _ => s.torque_row k u]

end Kuramoto.Far.St
