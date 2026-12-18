import Kuramoto.Equitable

/-!
# Realization: rational cluster templates become graphs

Vertices: `((c, i), z)` with `c` a cluster, `i < x c`, `z ∈ ZMod D`. Two distinct vertices are joined
when `z + z' mod D < Q c d`, where `Q c d = D * P c d`. This graph is exactly equitable.
-/

open Finset

namespace Kuramoto

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Vertex type of the blow-up. -/
abbrev BV (x : C → ℕ) (D : ℕ) : Type := (Σ c, Fin (x c)) × ZMod D

/-- The blow-up graph. -/
def blowup (x : C → ℕ) (D : ℕ) (Q : C → C → ℕ) (hQ : ∀ c d, Q c d = Q d c) :
    SimpleGraph (BV x D) where
  Adj u v := u ≠ v ∧ (u.2 + v.2).val < Q u.1.1 v.1.1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [add_comm, hQ]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_zmod_lt (D : ℕ) [NeZero D] (z : ZMod D) (q : ℕ) (hq : q ≤ D) :
    #{z' : ZMod D | (z + z').val < q} = q := by
  have h1 : #{z' : ZMod D | (z + z').val < q} = #{z' : ZMod D | z'.val < q} := by
    refine card_bij (fun a _ => z + a) (fun a ha => by simpa using ha)
      (fun a _ b _ h => add_left_cancel h) (fun b hb => ⟨b - z, by simpa using hb, by ring⟩)
  rw [h1]
  have h2 : #{z' : ZMod D | z'.val < q} = #(range q) := by
    refine card_bij (fun a _ => a.val) (fun a ha => by simpa using ha)
      (fun a _ b _ h => ZMod.val_injective D h) (fun b hb => ?_)
    have hb' : b < q := by simpa using hb
    have hv : ((b : ZMod D)).val = b := ZMod.val_cast_of_lt (by omega)
    exact ⟨(b : ZMod D), by simp [hv, hb'], hv⟩
  rw [h2, card_range]

lemma card_cluster_lt (x : C → ℕ) (D : ℕ) [NeZero D] (q : C → ℕ) (hq : ∀ c, q c ≤ D)
    (z : ZMod D) (d : C) :
    #{v : BV x D | v.1.1 = d ∧ (z + v.2).val < q v.1.1} = x d * q d := by
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single d]
  · have : ∀ i : Fin (x d), (∑ z' : ZMod D, if (d = d ∧ (z + z').val < q d) then 1 else 0) = q d := by
      intro i
      simp only [true_and]
      rw [← card_filter, card_zmod_lt D z _ (hq d)]
    simp only [this]
    simp [card_zmod_lt D z _ (hq d)]
  · intro c _ hc
    simp [hc]
  · simp

lemma card_total_lt (x : C → ℕ) (D : ℕ) [NeZero D] (q : C → ℕ) (hq : ∀ c, q c ≤ D)
    (z : ZMod D) :
    #{v : BV x D | (z + v.2).val < q v.1.1} = ∑ d, x d * q d := by
  rw [card_eq_sum_card_fiberwise (f := fun v : BV x D => v.1.1) (t := univ) (by simp)]
  refine sum_congr rfl fun d _ => ?_
  rw [← card_cluster_lt x D q hq z d, filter_filter]
  congr 1; ext v; simp [and_comm]

lemma exists_denominator (P : C → C → ℚ) (h0 : ∀ c d, 0 ≤ P c d) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ k : ℕ, ∃ Q : C → C → ℕ, ∀ c d, (Q c d : ℚ) = P c d * ((D₀ * k : ℕ) : ℚ) := by
  refine ⟨∏ c, ∏ d, (P c d).den, prod_pos fun c _ => prod_pos fun d _ => (P c d).den_pos,
    fun k => ?_⟩
  have : ∀ c d, ∃ m : ℕ, (m : ℚ) = P c d * (((∏ c, ∏ d, (P c d).den) * k : ℕ) : ℚ) := by
    intro c d
    obtain ⟨e, he⟩ : (P c d).den ∣ (∏ c, ∏ d, (P c d).den) * k :=
      Dvd.dvd.mul_right ((dvd_prod_of_mem (fun d => (P c d).den) (mem_univ d)).trans
        (dvd_prod_of_mem (fun c => ∏ d, (P c d).den) (mem_univ c))) k
    refine ⟨(P c d).num.toNat * e, ?_⟩
    rw [he]
    have hnum : (((P c d).num.toNat : ℕ) : ℚ) = (P c d).num := by
      have : (((P c d).num.toNat : ℕ) : ℤ) = (P c d).num :=
        Int.toNat_of_nonneg (Rat.num_nonneg.2 (h0 c d))
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) this
    push_cast
    rw [hnum, ← mul_assoc, Rat.mul_den_eq_num]
  choose Q hQ using this
  exact ⟨Q, hQ⟩

theorem realize (x : C → ℕ) (P : C → C → ℚ) (φ : C → ℝ) (ε μ : ℝ)
    (hsymm : ∀ c d, P c d = P d c) (h0 : ∀ c d, 0 ≤ P c d) (h1 : ∀ c d, P c d ≤ 1)
    (hdiag : ∀ c, P c c = 1)
    (heq : ∀ c, ∑ d, (x d : ℝ) * (P c d : ℝ) * Real.sin (φ d - φ c) = 0)
    (hL : ∀ y : C → ℝ, (∃ c d, y c ≠ y d) →
      0 < ∑ c, (x c : ℝ) * ∑ d, (x d : ℝ) * (P c d : ℝ) * (Real.cos (φ c - φ d) * (y c - y d) ^ 2))
    (hε : 0 ≤ ε) (hcos : ∀ c d, P c d ≠ 0 → -ε ≤ Real.cos (φ c - φ d))
    (hεx : ∀ c, ε * ∑ d, (x d : ℝ) < x c)
    (hdeg : ∀ c, μ * ∑ d, (x d : ℝ) < ∑ d, (x d : ℝ) * (P c d : ℝ))
    (hns : ∃ c d, Real.cos (φ c - φ d) ≠ 1) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (θ : V → ℝ),
      M ≤ Fintype.card V ∧ ConnectivityGE G μ ∧ IsStrictlyStable G θ ∧ ¬ IsSync θ := by
  classical
  obtain ⟨c₀, d₀, hcd⟩ := hns
  have hxpos : ∀ c, 0 < x c := fun c => by
    have := hεx c
    have h2 : (0 : ℝ) ≤ ε * ∑ d, (x d : ℝ) := by positivity
    exact_mod_cast lt_of_le_of_lt h2 this
  obtain ⟨D₀, hD₀, hQex⟩ := exists_denominator P h0
  -- choose k large
  obtain ⟨k, hkM, hk1, hkdeg⟩ : ∃ k : ℕ, M ≤ k ∧ 1 ≤ k ∧
      ∀ c, 1 - μ ≤ k * (∑ d, (x d : ℝ) * (P c d : ℝ) - μ * ∑ d, (x d : ℝ)) := by
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ∀ c,
        1 - μ ≤ k * (∑ d, (x d : ℝ) * (P c d : ℝ) - μ * ∑ d, (x d : ℝ)) := by
      refine Filter.eventually_all.2 fun c => ?_
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hdeg c))).eventually_ge_atTop _
    obtain ⟨k, h⟩ := ((Filter.eventually_ge_atTop M).and
      ((Filter.eventually_ge_atTop 1).and hev)).exists
    exact ⟨k, h⟩
  set D : ℕ := D₀ * k with hD
  have hDpos : 0 < D := Nat.mul_pos hD₀ hk1
  have hkD : k ≤ D := Nat.le_mul_of_pos_left k hD₀
  have : NeZero D := ⟨hDpos.ne'⟩
  obtain ⟨Q, hQ⟩ := hQex k
  have hQR : ∀ c d, (Q c d : ℝ) = (P c d : ℝ) * D := fun c d => by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (hQ c d)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hQsymm : ∀ c d, Q c d = Q d c := fun c d => by
    have : (Q c d : ℝ) = Q d c := by rw [hQR, hQR, hsymm]
    exact_mod_cast this
  have hQle : ∀ c d, Q c d ≤ D := fun c d => by
    have h1' : (P c d : ℝ) ≤ 1 := by exact_mod_cast h1 c d
    have : (Q c d : ℝ) ≤ D := by rw [hQR]; nlinarith
    exact_mod_cast this
  have hQdiag : ∀ c, Q c c = D := fun c => by
    have : (Q c c : ℝ) = D := by rw [hQR, hdiag]; simp
    exact_mod_cast this
  let G := blowup x D Q hQsymm
  let cl : BV x D → C := fun v => v.1.1
  have : DecidableRel G.Adj := Classical.decRel _
  have hcard : Fintype.card (BV x D) = (∑ c, x c) * D := by
    simp [BV, ZMod.card]
  have hcardR : (Fintype.card (BV x D) : ℝ) = (∑ c, (x c : ℝ)) * D := by
    rw [hcard]; push_cast; ring
  have hadj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u.2 + v.2).val < Q u.1.1 v.1.1 := fun _ _ => Iff.rfl
  refine ⟨BV x D, inferInstance, G, inferInstance, fun v => φ (cl v), ?_, ?_, ?_, ?_⟩
  · -- size
    rw [hcard]
    have : 1 ≤ ∑ c, x c := le_trans (hxpos c₀) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c₀))
    nlinarith
  · -- connectivity
    have : Nonempty (BV x D) := ⟨(⟨c₀, ⟨0, hxpos c₀⟩⟩, 0)⟩
    obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    unfold ConnectivityGE
    rw [hu]
    have hcount : ∑ d, x d * Q (cl u) d ≤ G.degree u + 1 := by
      rw [← card_total_lt x D (Q (cl u)) (hQle _) u.2, ← G.card_neighborFinset_eq_degree]
      refine le_trans (card_le_card ?_) (card_insert_le u _)
      intro v hv
      rw [mem_insert, SimpleGraph.mem_neighborFinset, hadj]
      by_cases huv : u = v
      · exact Or.inl huv.symm
      · exact Or.inr ⟨huv, (mem_filter.1 hv).2⟩
    have hcountR : D * ∑ d, (x d : ℝ) * (P (cl u) d : ℝ) ≤ G.degree u + 1 := by
      have : (∑ d, (x d : ℝ) * Q (cl u) d) ≤ G.degree u + 1 := by exact_mod_cast hcount
      refine le_trans (le_of_eq ?_) this
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [hQR]; ring
    have hk := hkdeg (cl u)
    have hpos := sub_pos.2 (hdeg (cl u))
    have : (k : ℝ) * (∑ d, (x d : ℝ) * (P (cl u) d : ℝ) - μ * ∑ d, (x d : ℝ)) ≤
        D * (∑ d, (x d : ℝ) * (P (cl u) d : ℝ) - μ * ∑ d, (x d : ℝ)) := by
      gcongr
    rw [hcardR]
    nlinarith
  · -- strict stability
    refine equitable_isStrictlyStable G cl φ (fun c => x c * D) (fun c d => x d * Q c d) ε
      ?_ ?_ ?_ ?_ ?_ hε ?_ ?_
    · intro c
      have := card_cluster_lt x D (fun _ => D) (fun _ => le_rfl) 0 c
      rw [← this]
      congr 1; ext v; simp [cl, ZMod.val_lt]
    · intro u d hd
      rw [← card_cluster_lt x D (Q (cl u)) (hQle _) u.2 d]
      congr 1; ext v
      simp only [mem_filter, mem_univ, true_and, hadj, cl]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, h2⟩
        rintro rfl
        exact hd h1.symm
    · intro u v huv hne
      rw [hadj]
      refine ⟨hne, ?_⟩
      have : u.1.1 = v.1.1 := huv
      rw [this, hQdiag]
      exact ZMod.val_lt _
    · intro c
      calc _ = D * ∑ d, (x d : ℝ) * (P c d : ℝ) * Real.sin (φ d - φ c) := by
            rw [mul_sum]
            refine sum_congr rfl fun d _ => ?_
            push_cast; rw [hQR]; ring
        _ = 0 := by rw [heq c, mul_zero]
    · intro y hy
      have := hL y hy
      calc (0 : ℝ) < D ^ 2 * ∑ c, (x c : ℝ) * ∑ d, (x d : ℝ) * (P c d : ℝ) *
              (Real.cos (φ c - φ d) * (y c - y d) ^ 2) := by positivity
        _ = _ := by
            simp only [mul_sum]
            refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
            push_cast; rw [hQR]; ring
    · intro u v huv
      refine hcos _ _ fun hP => ?_
      have h2 := ((hadj u v).1 huv).2
      have : (Q (cl u) (cl v) : ℝ) = 0 := by rw [hQR, hP]; simp
      have : Q (cl u) (cl v) = 0 := by exact_mod_cast this
      simp only [cl] at this
      omega
    · intro c
      rw [hcardR]
      push_cast
      have := hεx c
      nlinarith
  · -- not sync
    intro hs
    obtain ⟨m, hm⟩ := hs (⟨c₀, ⟨0, hxpos c₀⟩⟩, 0) (⟨d₀, ⟨0, hxpos d₀⟩⟩, 0)
    apply hcd
    have : φ c₀ - φ d₀ = m * (2 * Real.pi) := hm
    rw [this, Real.cos_int_mul_two_pi]

end Kuramoto
