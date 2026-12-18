import Mathlib
import LeanBench.Checker

namespace LeanBench.Sound
open LeanBench.Trie
variable (v : Nat → ℝ)
noncomputable def ev (L : Lin) : ℝ := (L.map fun x => (x.1 : ℝ) * v x.2).sum
@[simp] lemma ev_nil : ev v [] = 0 := rfl
@[simp] lemma ev_cons (x : Int × Nat) (L : Lin) : ev v (x :: L) = x.1 * v x.2 + ev v L := rfl
noncomputable def tv : T → ℝ
  | .nil => 0
  | .bk k c t => c * v k + tv t
  | .nd l r => tv l + tv r

lemma forceN_eq (n : ℕ) (K) : forceN n K = K n := by cases n <;> rfl
lemma forceI_eq (n : ℤ) (K) : forceI n K = K n := by
  cases n <;> simp [forceI, forceN_eq]

lemma insB_spec (k : ℕ) (c : ℤ) (t : T) (K) :
    ∃ t', insB k c t K = K t' ∧ tv v t' = tv v t + c * v k := by
  induction t generalizing K with
  | nil => exact ⟨.bk k c .nil, by simp [insB, forceI_eq], by simp [tv]⟩
  | nd l r _ _ => exact ⟨.bk k c (.nd l r), by simp [insB, forceI_eq], by simp [tv]; ring⟩
  | bk k' c' t ih =>
    by_cases h : Nat.beq k k' = true
    · have hk : k = k' := Nat.eq_of_beq_eq_true h
      refine ⟨.bk k' (c' + c) t, by simp [insB, h, forceI_eq], ?_⟩
      subst hk
      simp only [tv]; push_cast; ring
    · obtain ⟨t', h1, h2⟩ := ih (fun t' => K (.bk k' c' t'))
      refine ⟨.bk k' c' t', ?_, ?_⟩
      · rw [← h1]
        have : Nat.beq k k' = false := Bool.eq_false_iff.mpr h
        simp [insB, this]
      · simp only [tv, h2]; ring

lemma ins_spec (k : ℕ) (c : ℤ) (n h : ℕ) (t : T) (K) :
    ∃ t', ins k c n h t K = K t' ∧ tv v t' = tv v t + c * v k := by
  induction n generalizing h t K with
  | zero => simpa [ins] using insB_spec v k c t K
  | succ n ih =>
    cases t with
    | bk k' c' t => simpa [ins] using insB_spec v k c (.bk k' c' t) K
    | nil =>
      cases hb : Nat.beq (h % 2) 0 with
      | true =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) .nil (fun l => K (.nd l .nil))
        exact ⟨_, by simp only [ins, hb, Bool.cond_true]; exact h1, by simp only [tv, h2]; ring⟩
      | false =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) .nil (fun l => K (.nd .nil l))
        exact ⟨_, by simp only [ins, hb, Bool.cond_false]; exact h1, by simp only [tv, h2]; ring⟩
    | nd l r =>
      cases hb : Nat.beq (h % 2) 0 with
      | true =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) l (fun l => K (.nd l r))
        exact ⟨_, by simp only [ins, hb, Bool.cond_true]; exact h1, by simp only [tv, h2]; ring⟩
      | false =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) r (fun r => K (.nd l r))
        exact ⟨_, by simp only [ins, hb, Bool.cond_false]; exact h1, by simp only [tv, h2]; ring⟩

lemma addLin_spec (z : ℤ) (L : List (Int × Nat)) (t : T) (K) :
    ∃ t', addLin z L t K = K t' ∧ tv v t' = tv v t + z * ev v L := by
  induction L generalizing t K with
  | nil => exact ⟨t, rfl, by simp⟩
  | cons x L ih =>
    obtain ⟨c, k⟩ := x
    obtain ⟨t1, h1, h2⟩ := ins_spec v k (z * c) 10 (k % 1021) t (fun t => addLin z L t K)
    obtain ⟨t2, h3, h4⟩ := ih t1 K
    refine ⟨t2, ?_, ?_⟩
    · simp only [addLin, forceN_eq]; rw [h1, h3]
    · rw [h4, h2, ev_cons]; push_cast; ring


lemma zero_sound (t : T) (h : zeroT t = true) : tv v t = 0 := by
  induction t with
  | nil => rfl
  | bk k c t ih =>
    simp only [zeroT, Bool.and_eq_true, beq_iff_eq] at h
    simp [tv, h.1, ih h.2]
  | nd l r il ir =>
    simp only [zeroT, Bool.and_eq_true] at h
    simp [tv, il h.1, ir h.2]

noncomputable def formsValue : List (Int × Lin) → ℝ
  | [] => 0
  | (c,L) :: rs => c * ev v L + formsValue rs

lemma addForms_spec (rs : List (Int × Lin)) (t : T) (K : T → Bool) :
    ∃ t', addForms rs t K = K t' ∧ tv v t' = tv v t + formsValue v rs := by
  induction rs generalizing t with
  | nil => exact ⟨t, rfl, by simp [formsValue]⟩
  | cons r rs ih =>
    obtain ⟨c,L⟩ := r
    obtain ⟨t1,h1,h2⟩ := addLin_spec v c L t (fun t => addForms rs t K)
    obtain ⟨t2,h3,h4⟩ := ih t1
    refine ⟨t2, by rw [addForms,h1,h3], ?_⟩
    rw [h4,h2,formsValue]; ring

/-- PROVED: the reused trie check certifies an exact identity of real affine forms. -/
theorem checkForms_sound (L : Lin) (rs : List (Int × Lin))
    (h : checkForms L rs = true) : ev v L = formsValue v rs := by
  obtain ⟨t1,h1,h2⟩ := addLin_spec v (-1) L .nil (fun t => addForms rs t zeroT)
  obtain ⟨t2,h3,h4⟩ := addForms_spec v rs t1 zeroT
  unfold checkForms at h
  rw [h1,h3] at h
  have hz := zero_sound v t2 h
  simp only [tv] at h2
  rw [h4,h2] at hz
  norm_num at hz
  linarith

noncomputable def pairsValue (s : Int) (u : List Int) : List (List Int) → List Lin → ℝ
  | v' :: vs, h :: hs => (s * dot u v' : Int) * ev v h + pairsValue 2 u vs hs
  | _, _ => 0

lemma addPairs_sound (s : Int) (u : List Int) (vs : List (List Int)) (hs : List Lin)
    (t : T) (K : T → Bool) (h : addPairs s u vs hs t K = true) :
    ∃ t', K t' = true ∧ tv v t' = tv v t + pairsValue v s u vs hs := by
  induction vs generalizing s hs t with
  | nil =>
    cases hs with
    | nil => exact ⟨t,h,by simp [pairsValue]⟩
    | cons a hs => simp [addPairs] at h
  | cons a vs ih =>
    cases hs with
    | nil => simp [addPairs] at h
    | cons H hs =>
      obtain ⟨t1,h1,h2⟩ := addLin_spec v (s * dot u a) H t (fun t => addPairs 2 u vs hs t K)
      simp only [addPairs, forceI_eq] at h
      rw [h1] at h
      obtain ⟨t2,h3,h4⟩ := ih 2 hs t1 h
      refine ⟨t2,h3,?_⟩
      rw [h4,h2,pairsValue]; ring

noncomputable def rowsValue : List Row → ℝ
  | [] => 0
  | (u,vs,hs) :: rs => pairsValue v 1 u vs hs + rowsValue rs

lemma addRows_sound (rs : List Row) (t : T) (K : T → Bool)
    (h : addRows rs t K = true) :
    ∃ t', K t' = true ∧ tv v t' = tv v t + rowsValue v rs := by
  induction rs generalizing t with
  | nil => exact ⟨t,h,by simp [rowsValue]⟩
  | cons a rs ih =>
    obtain ⟨u,vs,hs⟩ := a
    obtain ⟨t1,h1,h2⟩ := addPairs_sound v 1 u vs hs t (fun t => addRows rs t K) h
    obtain ⟨t2,h3,h4⟩ := ih t1 h1
    refine ⟨t2,h3,?_⟩
    rw [h4,h2,rowsValue]; ring

/-- PROVED: an accepted Gram-contraction chunk is exactly the advertised real affine form. -/
theorem checkRows_sound (L : Lin) (rs : List Row)
    (h : checkRows L rs = true) : ev v L = rowsValue v rs := by
  obtain ⟨t1,h1,h2⟩ := addLin_spec v (-1) L .nil (fun t => addRows rs t zeroT)
  unfold checkRows at h
  rw [h1] at h
  obtain ⟨t2,h3,h4⟩ := addRows_sound v rs t1 zeroT h
  have hz := zero_sound v t2 h3
  simp only [tv] at h2
  rw [h4,h2] at hz
  norm_num at hz
  linarith

noncomputable def weightsValue : List Int → List Lin → ℝ
  | w :: ws, h :: hs => w * ev v h + weightsValue ws hs
  | _, _ => 0

lemma addWeights_sound (ws : List Int) (hs : List Lin) (t : T) (K : T → Bool)
    (h : addWeights ws hs t K = true) :
    ∃ t', K t' = true ∧ tv v t' = tv v t + weightsValue v ws hs := by
  induction ws generalizing hs t with
  | nil =>
    cases hs with
    | nil => exact ⟨t,h,by simp [weightsValue]⟩
    | cons a hs => simp [addWeights] at h
  | cons w ws ih =>
    cases hs with
    | nil => simp [addWeights] at h
    | cons H hs =>
      obtain ⟨t1,h1,h2⟩ := addLin_spec v w H t (fun t => addWeights ws hs t K)
      change addLin w H t (fun t => addWeights ws hs t K) = true at h
      rw [h1] at h
      obtain ⟨t2,h3,h4⟩ := ih hs t1 h
      refine ⟨t2,h3,?_⟩
      rw [h4,h2,weightsValue]; ring

noncomputable def explicitValue : List (List Int × List Lin) → ℝ
  | [] => 0
  | (ws,hs) :: rs => weightsValue v ws hs + explicitValue rs

lemma addExplicit_sound (rs : List (List Int × List Lin)) (t : T) (K : T → Bool)
    (h : addExplicit rs t K = true) :
    ∃ t', K t' = true ∧ tv v t' = tv v t + explicitValue v rs := by
  induction rs generalizing t with
  | nil => exact ⟨t,h,by simp [explicitValue]⟩
  | cons a rs ih =>
    obtain ⟨ws,hs⟩ := a
    obtain ⟨t1,h1,h2⟩ := addWeights_sound v ws hs t (fun t => addExplicit rs t K) h
    obtain ⟨t2,h3,h4⟩ := ih t1 h1
    refine ⟨t2,h3,?_⟩
    rw [h4,h2,explicitValue]; ring

/-- PROVED: explicit Gram contraction has exactly the advertised real affine coefficients. -/
theorem checkExplicit_sound (L : Lin) (rs : List (List Int × List Lin))
    (h : checkExplicit L rs = true) : ev v L = explicitValue v rs := by
  obtain ⟨t1,h1,h2⟩ := addLin_spec v (-1) L .nil (fun t => addExplicit rs t zeroT)
  unfold checkExplicit at h
  rw [h1] at h
  obtain ⟨t2,h3,h4⟩ := addExplicit_sound v rs t1 zeroT h
  have hz := zero_sound v t2 h3
  simp only [tv] at h2
  rw [h4,h2] at hz
  norm_num at hz
  linarith

theorem checkGram_sound (u : List Int) (vs : List (List Int)) (w : List Int)
    (h : checkGram u vs w = true) : dots 1 u vs = w := by
  simpa only [checkGram, beq_iff_eq] using h

/-- PROVED: every real factor matrix, including the cast of an integer factor, is a PSD witness. -/
theorem factor_psd {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℝ) : (Matrix.conjTranspose V * V).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

end LeanBench.Sound
