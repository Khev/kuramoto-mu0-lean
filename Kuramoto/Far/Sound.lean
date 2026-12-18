import Kuramoto.Far.Families
import Kuramoto.Far.Checker

/-!
# Soundness of the far-band certificate checker

`check_sound`: if `check p q hyps items = true` then no stable state with all degrees `≥ (p/q) n`
satisfies all the inequalities `0 ≤ α + β |ρ_k|²` listed in `hyps`.
-/

open Finset ComplexConjugate

namespace Kuramoto.Far

/-! ### The prime code of the marks -/

lemma P_prime : ∀ i < 65, i ≠ 32 → (P i).Prime := by
  intro i hi h
  interval_cases i <;> first | exact absurd rfl h | (norm_num [P, primeTable])

/-- the integer coded by a prime -/
def decP (p : ℕ) : ℤ := (((List.range 65).find? fun i => P i == p).getD 32 : ℕ) - 32

lemma decP_P : ∀ i < 65, i ≠ 32 → decP (P i) = (i : ℤ) - 32 := by decide +kernel

lemma P32 : P 32 = 1 := by decide +kernel

lemma P_ne {i : ℕ} (hi : i ≤ 64) : P i ≠ 0 := by
  rcases eq_or_ne i 32 with rfl | h
  · rw [P32]; exact one_ne_zero
  · exact (P_prime i (by omega) h).ne_zero

variable {V : Type} [Fintype V] (s : St V)

/-- value of a product of marks -/
noncomputable def ph (m : ℕ) : ℂ := (m.primeFactorsList.map fun p => s.rho (decP p)).prod

lemma ph_one : ph s 1 = 1 := by simp [ph]

lemma ph_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : ph s (m * n) = ph s m * ph s n := by
  unfold ph
  rw [((Nat.perm_primeFactorsList_mul hm hn).map _).prod_eq, List.map_append, List.prod_append]

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

lemma norm_ph_le [Nonempty V] (m : ℕ) : ‖ph s m‖ ≤ 1 := by
  unfold ph
  generalize m.primeFactorsList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_one_aux (s.norm_rho_le _) (norm_nonneg _) ih

lemma ph_P [Nonempty V] {i : ℕ} (hi : i ≤ 64) : ph s (P i) = s.rho ((i : ℤ) - 32) := by
  rcases eq_or_ne i 32 with rfl | h
  · rw [P32, ph_one]; simp [s.rho_zero]
  · unfold ph
    rw [Nat.primeFactorsList_prime (P_prime i (by omega) h)]
    simp [decP_P i (by omega) h]

/-- `mb` codes the conjugate of `m` -/
structure Cj (m mb : ℕ) : Prop where
  ne : m ≠ 0
  neb : mb ≠ 0
  eq : ph s mb = conj (ph s m)

lemma Cj.mul {m mb n nb : ℕ} (h : Cj s m mb) (h' : Cj s n nb) : Cj s (m * n) (mb * nb) :=
  ⟨mul_ne_zero h.ne h'.ne, mul_ne_zero h.neb h'.neb, by
    rw [ph_mul s h.neb h'.neb, ph_mul s h.ne h'.ne, map_mul, h.eq, h'.eq]⟩

lemma Cj.symm {m mb : ℕ} (h : Cj s m mb) : Cj s mb m :=
  ⟨h.neb, h.ne, by rw [h.eq, Complex.conj_conj]⟩

lemma Cj.one : Cj s 1 1 := ⟨one_ne_zero, one_ne_zero, by simp [ph_one]⟩

lemma Cj.P [Nonempty V] {i : ℕ} (hi : i ≤ 64) : Cj s (P i) (Far.P (64 - i)) :=
  ⟨P_ne hi, P_ne (by omega), by
    rw [ph_P s hi, ph_P s (by omega), s.conj_rho]
    congr 1; push_cast [hi]; ring⟩

/-! ### Values of keys -/

noncomputable def val (K : ℕ) : ℝ :=
  if K % 2 = 1 then
    (s.N (((K / 2 / 128 % 128 : ℕ) : ℤ) - 32) (((K / 2 % 128 : ℕ) : ℤ) - 32) * ph s (K / 2 / 16384)).re
  else (ph s (K / 2)).re

lemma abs_val_le [Nonempty V] (K : ℕ) : |val s K| ≤ 1 := by
  unfold val
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_one_aux (s.norm_N_le _ _) (norm_nonneg _) (norm_ph_le s _)
  · exact (Complex.abs_re_le_norm _).trans (norm_ph_le s _)

lemma val_two : val s 2 = 1 := by simp [val, ph_one]

lemma val_bmin {a b : ℕ} {x : ℝ} (ha : val s a = x) (hb : val s b = x) : val s (bmin a b) = x := by
  unfold bmin; cases Nat.ble a b <;> simpa

lemma val_even (m : ℕ) : val s (m * 2) = (ph s m).re := by
  have h1 : m * 2 % 2 = 0 := by omega
  have h2 : m * 2 / 2 = m := by omega
  simp [val, h1, h2]

lemma val_keyX {m mb : ℕ} (h : Cj s m mb) : val s (keyX m mb) = (ph s m).re := by
  refine val_bmin s (val_even s m) ?_
  rw [val_even, h.eq, Complex.conj_re]

lemma val_raw {a b : ℕ} (m : ℕ) (ha : a ≤ 64) (hb : b ≤ 64) :
    val s (raw a b m) = (s.N ((a : ℤ) - 32) ((b : ℤ) - 32) * ph s m).re := by
  have h1 : raw a b m % 2 = 1 := by unfold raw; omega
  have h2 : raw a b m / 2 / 128 % 128 = a := by unfold raw; omega
  have h3 : raw a b m / 2 % 128 = b := by unfold raw; omega
  have h4 : raw a b m / 2 / 16384 = m := by unfold raw; omega
  simp only [val, h1, h2, h3, h4, ite_true]

lemma val_keyN {a b m mb : ℕ} (ha : a ≤ 64) (hb : b ≤ 64) (h : Cj s m mb) :
    val s (keyN a b m mb) = (s.N ((a : ℤ) - 32) ((b : ℤ) - 32) * ph s m).re := by
  have hc : (s.N (((64 - a : ℕ) : ℤ) - 32) (((64 - b : ℕ) : ℤ) - 32) * ph s mb).re
      = (s.N ((a : ℤ) - 32) ((b : ℤ) - 32) * ph s m).re := by
    rw [h.eq, ← Complex.conj_re (s.N _ _ * ph s m), map_mul, s.conj_N]
    congr 3 <;> (push_cast [ha, hb]; ring)
  refine val_bmin s (val_bmin s (val_raw s m ha hb) ?_) (val_bmin s ?_ ?_)
  · rw [val_raw s m hb ha, s.N_symm]
  · rw [val_raw s mb (by omega) (by omega), hc]
  · rw [val_raw s mb (by omega) (by omega), s.N_symm, hc]

/-! ### Linear forms -/

noncomputable def ev (L : List (Int × Nat)) : ℝ := (L.map fun x => (x.1 : ℝ) * val s x.2).sum

@[simp] lemma ev_nil : ev s [] = 0 := rfl
@[simp] lemma ev_cons (x : Int × Nat) (L) : ev s (x :: L) = x.1 * val s x.2 + ev s L := rfl

noncomputable def T.val : T → ℝ
  | .nil => 0
  | .bk k c t => c * Far.val s k + t.val
  | .nd l r => l.val + r.val

lemma forceN_eq (n : ℕ) (K) : forceN n K = K n := by cases n <;> rfl
lemma forceI_eq (n : ℤ) (K) : forceI n K = K n := by
  cases n <;> simp [forceI, forceN_eq]

lemma insB_spec (k : ℕ) (c : ℤ) (t : T) (K) :
    ∃ t', insB k c t K = K t' ∧ T.val s t' = T.val s t + c * val s k := by
  induction t generalizing K with
  | nil => exact ⟨.bk k c .nil, by simp [insB, forceI_eq], by simp [T.val]⟩
  | nd l r _ _ => exact ⟨.bk k c (.nd l r), by simp [insB, forceI_eq], by simp [T.val]; ring⟩
  | bk k' c' t ih =>
    by_cases h : Nat.beq k k' = true
    · have hk : k = k' := Nat.eq_of_beq_eq_true h
      refine ⟨.bk k' (c' + c) t, by simp [insB, h, forceI_eq], ?_⟩
      subst hk
      simp only [T.val]; push_cast; ring
    · obtain ⟨t', h1, h2⟩ := ih (fun t' => K (.bk k' c' t'))
      refine ⟨.bk k' c' t', ?_, ?_⟩
      · rw [← h1]
        have : Nat.beq k k' = false := Bool.eq_false_iff.mpr h
        simp [insB, this]
      · simp only [T.val, h2]; ring

lemma ins_spec (k : ℕ) (c : ℤ) (n h : ℕ) (t : T) (K) :
    ∃ t', ins k c n h t K = K t' ∧ T.val s t' = T.val s t + c * val s k := by
  induction n generalizing h t K with
  | zero => simpa [ins] using insB_spec s k c t K
  | succ n ih =>
    cases t with
    | bk k' c' t => simpa [ins] using insB_spec s k c (.bk k' c' t) K
    | nil =>
      cases hb : Nat.beq (h % 2) 0 with
      | true =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) .nil (fun l => K (.nd l .nil))
        exact ⟨_, by simp only [ins, hb, Bool.cond_true]; exact h1, by simp only [T.val, h2]; ring⟩
      | false =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) .nil (fun l => K (.nd .nil l))
        exact ⟨_, by simp only [ins, hb, Bool.cond_false]; exact h1, by simp only [T.val, h2]; ring⟩
    | nd l r =>
      cases hb : Nat.beq (h % 2) 0 with
      | true =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) l (fun l => K (.nd l r))
        exact ⟨_, by simp only [ins, hb, Bool.cond_true]; exact h1, by simp only [T.val, h2]; ring⟩
      | false =>
        obtain ⟨t', h1, h2⟩ := ih (h / 2) r (fun r => K (.nd l r))
        exact ⟨_, by simp only [ins, hb, Bool.cond_false]; exact h1, by simp only [T.val, h2]; ring⟩

lemma addLin_spec (z : ℤ) (L : List (Int × Nat)) (t : T) (K) :
    ∃ t', addLin z L t K = K t' ∧ T.val s t' = T.val s t + z * ev s L := by
  induction L generalizing t K with
  | nil => exact ⟨t, rfl, by simp⟩
  | cons x L ih =>
    obtain ⟨c, k⟩ := x
    obtain ⟨t1, h1, h2⟩ := ins_spec s k (z * c) 10 (k % 1021) t (fun t => addLin z L t K)
    obtain ⟨t2, h3, h4⟩ := ih t1 K
    refine ⟨t2, ?_, ?_⟩
    · simp only [addLin, forceN_eq]; rw [h1, h3]
    · rw [h4, h2, ev_cons]; push_cast; ring

lemma bound_spec [Nonempty V] (t : T) : T.val s t ≤ (t.bound : ℝ) := by
  induction t with
  | nil => simp [T.val, T.bound]
  | nd l r h1 h2 => simp only [T.val, T.bound]; push_cast; linarith
  | bk k c t ih =>
    simp only [T.val, T.bound]
    have : (c : ℝ) * val s k ≤ ((bif Nat.beq k 2 then c else (Int.natAbs c : Int) : Int) : ℝ) := by
      cases h : Nat.beq k 2 with
      | true =>
        have : k = 2 := Nat.eq_of_beq_eq_true h
        subst this; simp [val_two]
      | false =>
        simp only [Bool.cond_false]
        calc (c : ℝ) * val s k ≤ |(c : ℝ) * val s k| := le_abs_self _
          _ = |(c : ℝ)| * |val s k| := abs_mul _ _
          _ ≤ |(c : ℝ)| * 1 := by gcongr; exact abs_val_le s k
          _ = _ := by rw [mul_one, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
    push_cast at this ⊢
    linarith

/-! ### Gram entries -/

lemma ph_real {e : ℕ} (h : Cj s e e) (z : ℂ) : (ph s e * z).re = (ph s e).re * z.re := by
  have : (ph s e).im = 0 := by
    have := congrArg Complex.im h.eq
    rw [Complex.conj_im] at this
    linarith
  rw [Complex.mul_re, this]; ring

/-- the (signed) key of a feature -/
def Ft.key (f : Ft) : ℤ × ℤ × ℤ := ((f.a : ℤ) - 32, (f.b : ℤ) - 32, (f.r : ℤ) - 32)

structure FtOK (pg : Bool) (f : Ft) : Prop where
  a1 : 17 ≤ f.a
  a2 : f.a ≤ 47
  b1 : 17 ≤ f.b
  b2 : f.b ≤ 47
  cj : Cj s f.m f.mb
  ph : ph s f.m = if pg then s.rho f.key.1 * s.rho f.key.2.1 else s.rho f.key.2.2

/-- the kernel computed by a block -/
noncomputable def Hblk : Blk → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ
  | .pg => fun x y => s.Hpg (x.1, x.2.1) (y.1, y.2.1)
  | .deg p q => fun x y => q * s.Hdeg (p / q) (x.1, x.2.2) (y.1, y.2.2)
  | .hess => fun x y => s.Hhess (x.1, x.2.2) (y.1, y.2.2)
  | .edge sg => s.HB s.A sg
  | .compl sg => s.HB (fun u v => 1 - s.A u v) sg

lemma ent_sound [Nonempty V] (b : Blk) (hb : ∀ p q, b = .deg p q → q ≠ 0) {e : ℕ} (he : Cj s e e)
    {f g : Ft} (hf : FtOK s b.isPg f) (hg : FtOK s b.isPg g) :
    ev s (ent e f g b) = (ph s e).re * Hblk s b f.key g.key := by
  have hM : Cj s (f.mb * g.m) (f.m * g.mb) := hf.cj.symm.mul s hg.cj
  have heM := he.mul s hM
  have hphM : ph s (e * (f.mb * g.m)) = ph s e * (conj (ph s f.m) * ph s g.m) := by
    rw [ph_mul s he.ne hM.ne, ph_mul s hf.cj.neb hg.cj.ne, hf.cj.eq]
  obtain ⟨a1, a2, b1, b2, -, hfp⟩ := hf
  obtain ⟨a1', a2', b1', b2', -, hgp⟩ := hg
  have mulP : ∀ {i m mb : ℕ}, i ≤ 64 → Cj s m mb → Cj s (P i * m) (P (64 - i) * mb) :=
    fun hi h => (Cj.P s hi).mul s h
  have phP : ∀ {i m mb : ℕ}, i ≤ 64 → Cj s m mb → ph s (P i * m) = s.rho ((i : ℤ) - 32) * ph s m :=
    fun hi h => by rw [ph_mul s (P_ne hi) h.ne, ph_P s hi]
  cases b with
  | pg =>
    simp only [Blk.isPg, ite_true] at hfp hgp
    simp only [ent, ev_cons, ev_nil, val_keyX s heM, hphM, hfp, hgp, map_mul, s.conj_rho, Hblk, St.Hpg]
    rw [ph_real s he]; push_cast; ring
  | deg p q =>
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hb p q rfl
    simp only [Blk.isPg, Bool.false_eq_true, ite_false] at hfp hgp
    have hi : g.a + 32 - f.a ≤ 64 := by omega
    have hc : ((g.a + 32 - f.a : ℕ) : ℤ) - 32 = g.key.1 - f.key.1 := by
      simp only [Ft.key]; omega
    have hc0 : ((32 : ℕ) : ℤ) - 32 = 0 := by norm_num
    simp only [ent, ev_cons, ev_nil]
    rw [val_keyN s hi (by norm_num) heM, val_keyX s (mulP hi heM), phP hi heM, hc, hc0, hphM, hfp,
      hgp, s.conj_rho]
    simp only [Hblk, St.Hdeg]
    rw [mul_left_comm (s.N _ _), mul_left_comm (s.rho (g.key.1 - f.key.1)), ph_real s he, ph_real s he]
    push_cast
    field_simp
    ring
  | hess =>
    simp only [Blk.isPg, Bool.false_eq_true, ite_false] at hfp hgp
    have hc1 : ((g.a + 32 - f.a + 1 : ℕ) : ℤ) - 32 = g.key.1 - f.key.1 + 1 := by
      simp only [Ft.key]; omega
    have hc2 : ((g.a + 32 - f.a - 1 : ℕ) : ℤ) - 32 = g.key.1 - f.key.1 - 1 := by
      simp only [Ft.key]; omega
    have hc3 : ((65 - f.a : ℕ) : ℤ) - 32 = -f.key.1 + 1 := by simp only [Ft.key]; omega
    have hc4 : ((63 - f.a : ℕ) : ℤ) - 32 = -f.key.1 - 1 := by simp only [Ft.key]; omega
    have hc5 : ((g.a - 1 : ℕ) : ℤ) - 32 = g.key.1 - 1 := by simp only [Ft.key]; omega
    have hc6 : ((g.a + 1 : ℕ) : ℤ) - 32 = g.key.1 + 1 := by simp only [Ft.key]; push_cast; ring
    simp only [ent, ev_cons, ev_nil]
    rw [val_keyN s (by omega) (by norm_num) heM, val_keyN s (by omega) (by norm_num) heM,
      val_keyN s (by omega) (by omega) heM, val_keyN s (by omega) (by omega) heM,
      hc1, hc2, hc3, hc4, hc5, hc6, hphM, hfp, hgp, s.conj_rho]
    simp only [Hblk, St.Hhess]
    rw [mul_left_comm (s.N (g.key.1 - f.key.1 + 1) _), mul_left_comm (s.N (g.key.1 - f.key.1 - 1) _),
      mul_left_comm (s.N (-f.key.1 + 1) _), mul_left_comm (s.N (-f.key.1 - 1) _),
      ph_real s he, ph_real s he, ph_real s he, ph_real s he]
    simp only [sub_mul, add_mul, Complex.sub_re, Complex.add_re]
    push_cast
    norm_num
    ring
  | edge sg =>
    simp only [Blk.isPg, Bool.false_eq_true, ite_false] at hfp hgp
    have hc1 : ((g.a + 32 - f.a : ℕ) : ℤ) - 32 = g.key.1 - f.key.1 := by simp only [Ft.key]; omega
    have hc2 : ((g.b + 32 - f.b : ℕ) : ℤ) - 32 = g.key.2.1 - f.key.2.1 := by simp only [Ft.key]; omega
    have hc3 : ((g.b + 32 - f.a : ℕ) : ℤ) - 32 = g.key.2.1 - f.key.1 := by simp only [Ft.key]; omega
    have hc4 : ((g.a + 32 - f.b : ℕ) : ℤ) - 32 = g.key.1 - f.key.2.1 := by simp only [Ft.key]; omega
    simp only [ent, ev_cons, ev_nil]
    rw [val_keyN s (by omega) (by omega) heM, val_keyN s (by omega) (by omega) heM,
      hc1, hc2, hc3, hc4, hphM, hfp, hgp, s.conj_rho]
    simp only [Hblk, St.HB, ← St.N_eq_NB]
    rw [mul_left_comm (s.N (g.key.1 - f.key.1) _), mul_left_comm (s.N (g.key.2.1 - f.key.1) _),
      ph_real s he, ph_real s he]
    push_cast
    ring
  | compl sg =>
    simp only [Blk.isPg, Bool.false_eq_true, ite_false] at hfp hgp
    have hi1 : g.a + 32 - f.a ≤ 64 := by omega
    have hi2 : g.b + 32 - f.b ≤ 64 := by omega
    have hi3 : g.b + 32 - f.a ≤ 64 := by omega
    have hi4 : g.a + 32 - f.b ≤ 64 := by omega
    have hc1 : ((g.a + 32 - f.a : ℕ) : ℤ) - 32 = g.key.1 - f.key.1 := by simp only [Ft.key]; omega
    have hc2 : ((g.b + 32 - f.b : ℕ) : ℤ) - 32 = g.key.2.1 - f.key.2.1 := by simp only [Ft.key]; omega
    have hc3 : ((g.b + 32 - f.a : ℕ) : ℤ) - 32 = g.key.2.1 - f.key.1 := by simp only [Ft.key]; omega
    have hc4 : ((g.a + 32 - f.b : ℕ) : ℤ) - 32 = g.key.1 - f.key.2.1 := by simp only [Ft.key]; omega
    simp only [ent, ev_cons, ev_nil]
    rw [val_keyN s hi1 hi2 heM, val_keyN s hi3 hi4 heM, val_keyX s (mulP hi1 (mulP hi2 heM)),
      val_keyX s (mulP hi3 (mulP hi4 heM)), phP hi1 (mulP hi2 heM), phP hi2 heM,
      phP hi3 (mulP hi4 heM), phP hi4 heM, hc1, hc2, hc3, hc4, hphM, hfp, hgp, s.conj_rho]
    simp only [Hblk, St.HB, s.NB_sub (fun _ _ => 1) s.A, s.NB_one, ← St.N_eq_NB]
    rw [mul_left_comm (s.N (g.key.1 - f.key.1) _), mul_left_comm (s.N (g.key.2.1 - f.key.1) _),
      mul_left_comm (s.rho (g.key.2.1 - f.key.2.1)), mul_left_comm (s.rho (g.key.1 - f.key.1)),
      mul_left_comm (s.rho (g.key.1 - f.key.2.1)), mul_left_comm (s.rho (g.key.2.1 - f.key.1)),
      ph_real s he, ph_real s he, ph_real s he, ph_real s he]
    simp only [sub_mul, Complex.sub_re, mul_assoc]
    push_cast
    ring

/-! ### Positivity of the block kernels -/

lemma PSDk.comap {F G : Type} {H : F → F → ℝ} (h : PSDk H) (k : G → F) :
    PSDk fun x y => H (k x) (k y) := by
  intro l
  have : qf (fun x y => H (k x) (k y)) l = qf H (l.map fun x => (k x.1, x.2)) := by
    induction l with
    | nil => rfl
    | cons x r ih => simp [qf, ih, Function.comp_def]
  rw [this]; exact h _

lemma qf_smul {F : Type} (H : F → F → ℝ) (c : ℝ) (l) : qf (fun x y => c * H x y) l = c * qf H l := by
  induction l with
  | nil => simp [qf]
  | cons x r ih =>
    simp only [qf, ih]
    have : ∀ r : List (F × ℝ), (r.map fun y => x.2 * y.2 * (c * H x.1 y.1)).sum
        = c * (r.map fun y => x.2 * y.2 * H x.1 y.1).sum := by
      intro r
      induction r with
      | nil => simp
      | cons y r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this]; ring

lemma PSDk.smul {F : Type} {H : F → F → ℝ} (h : PSDk H) {c : ℝ} (hc : 0 ≤ c) :
    PSDk fun x y => c * H x y := fun l => by
  rw [qf_smul]; exact mul_nonneg hc (h l)

lemma psd_Hblk {p q : ℕ}
    (hd : ∀ u, (p / q : ℝ) * Fintype.card V ≤ ∑ v, s.A u v) (b : Blk) (hb : b.ok p q = true) :
    PSDk (Hblk s b) := by
  have sg1 : ∀ sg : ℤ, ((sg == 1) || (sg == -1)) = true → (sg : ℝ) * sg = 1 := by
    intro sg h
    rcases (Bool.or_eq_true _ _).mp h with h | h <;>
      · rw [eq_of_beq h]; norm_num
  cases b with
  | pg => exact s.psd_pg.comap fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)
  | hess => exact s.psd_hess.comap fun x : ℤ × ℤ × ℤ => (x.1, x.2.2)
  | deg p' q' =>
    simp only [Blk.ok, Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := hb
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.eq_of_beq_eq_true h2
    subst h1 h2
    exact ((s.psd_deg _ hd).comap fun x : ℤ × ℤ × ℤ => (x.1, x.2.2)).smul (Nat.cast_nonneg _)
  | edge sg => exact s.psd_HB s.A s.symm s.nonneg _ (sg1 sg hb)
  | compl sg =>
    exact s.psd_HB (fun u v => 1 - s.A u v) (fun u v => by rw [s.symm]) (fun u v => by
      linarith [s.le_one u v]) _ (sg1 sg hb)

/-! ### Dual matrices in factored form -/

lemma dot_eq (u w : List ℤ) (n : ℕ) (hu : u.length ≤ n) :
    ((dot u w : ℤ) : ℝ) = ∑ t ∈ range n, (u.getD t 0 : ℝ) * (w.getD t 0 : ℝ) := by
  induction u generalizing w n with
  | nil => simp [dot]
  | cons a u ih =>
    cases w with
    | nil => simp [dot]
    | cons b w =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hu; omega⟩
      rw [Finset.sum_range_succ']
      simp only [dot, List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih w m (by simpa using hu)]
      push_cast; ring

noncomputable def qD (H : Ft → Ft → ℝ) : List Ft → ℝ
  | [] => 0
  | f :: gs => ((dot f.u f.u : ℤ) : ℝ) * H f f
      + (gs.map fun g => ((2 * dot f.u g.u : ℤ) : ℝ) * H f g).sum + qD H gs

lemma qD_eq (H : Ft → Ft → ℝ) (fs : List Ft) (n : ℕ) (h : ∀ f ∈ fs, f.u.length ≤ n) :
    qD H fs = ∑ t ∈ range n, qf H (fs.map fun f => (f, (f.u.getD t 0 : ℝ))) := by
  induction fs with
  | nil => simp [qD, qf]
  | cons f gs ih =>
    have hf := h f (by simp)
    have row : ∀ gs : List Ft, (gs.map fun g => ((2 * dot f.u g.u : ℤ) : ℝ) * H f g).sum
        = ∑ t ∈ range n, 2 * ((gs.map fun f => (f, (f.u.getD t 0 : ℝ))).map
            fun x => (f.u.getD t 0 : ℝ) * x.2 * H f x.1).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib]
        congr 1
        push_cast
        rw [dot_eq _ _ n hf, mul_sum, sum_mul]
        refine sum_congr rfl fun t _ => ?_
        ring
    simp only [qD, List.map_cons, qf]
    rw [ih fun f hf => h f (by simp [hf]), row, dot_eq _ _ n hf, sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]

lemma qD_nonneg {H : Ft → Ft → ℝ} (hH : PSDk H) (fs : List Ft) : 0 ≤ qD H fs := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ f ∈ fs, f.u.length ≤ n := by
    induction fs with
    | nil => exact ⟨0, by simp⟩
    | cons f gs ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n f.u.length, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact le_max_right _ _
      · exact (hn g hg).trans (le_max_left _ _)
  rw [qD_eq H fs n hn]
  exact sum_nonneg fun t _ => hH _

/-! ### Localizing factors -/

/-- `R_i = |ρ_{i-32}|²` -/
noncomputable def R (i : ℕ) : ℝ := (s.rho ((i : ℤ) - 32) * s.rho (-((i : ℤ) - 32))).re

noncomputable def exv (ex : List (Int × Nat)) : ℝ := (ex.map fun x => (x.1 : ℝ) * (ph s x.2).re).sum

noncomputable def facv : List (Int × Int × Nat) → ℝ
  | [] => 1
  | (al, be, k) :: fs => (al + be * R s k) * facv fs

lemma cj_R [Nonempty V] {k : ℕ} (hk : k ≤ 64) : Cj s (P k * P (64 - k)) (P k * P (64 - k)) := by
  have h := (Cj.P s hk).mul s (Cj.P s (i := 64 - k) (by omega))
  rw [show 64 - (64 - k) = k by omega, mul_comm (P (64 - k)) (P k)] at h
  exact h

lemma ph_R [Nonempty V] {k : ℕ} (hk : k ≤ 64) : (ph s (P k * P (64 - k))).re = R s k := by
  rw [ph_mul s (P_ne hk) (P_ne (by omega)), ph_P s hk, ph_P s (by omega), R]
  congr 3; push_cast [hk]; ring

lemma expand_spec [Nonempty V] (fs : List (Int × Int × Nat)) (h : ∀ f ∈ fs, f.2.2 ≤ 64) :
    (∀ x ∈ expand fs, Cj s x.2 x.2) ∧ exv s (expand fs) = facv s fs := by
  induction fs with
  | nil => exact ⟨by simp [expand, Cj.one], by simp [expand, exv, facv, ph_one]⟩
  | cons f fs ih =>
    obtain ⟨al, be, k⟩ := f
    obtain ⟨h1, h2⟩ := ih fun f hf => h f (by simp [hf])
    have hk : k ≤ 64 := h (al, be, k) (by simp)
    constructor
    · intro x hx
      simp only [expand, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact h1 y hy
      · exact (cj_R s hk).mul s (h1 y hy)
    · simp only [facv, ← h2, expand]
      have : ∀ L : List (Int × Nat), (∀ x ∈ L, Cj s x.2 x.2) →
          exv s (L.map (fun x => (al * x.1, x.2)) ++ L.map (fun x => (be * x.1, P k * P (64 - k) * x.2)))
          = (al + be * R s k) * exv s L := by
        intro L hL
        have e1 : exv s (L.map fun x => (al * x.1, x.2)) = al * exv s L := by
          clear hL
          induction L with
          | nil => simp [exv]
          | cons x L ih =>
            simp only [exv, List.map_cons, List.sum_cons] at ih ⊢
            rw [ih]; push_cast; ring
        have e2 : exv s (L.map fun x => (be * x.1, P k * P (64 - k) * x.2)) = be * R s k * exv s L := by
          clear e1
          induction L with
          | nil => simp [exv]
          | cons x L ih =>
            have ih := ih fun y hy => hL y (by simp [hy])
            have hx := hL x (by simp)
            simp only [exv, List.map_cons, List.sum_cons] at ih ⊢
            rw [ih, ph_mul s (cj_R s hk).ne hx.ne, ph_real s (cj_R s hk), ph_R s hk]; push_cast; ring
        unfold exv at e1 e2 ⊢
        rw [List.map_append, List.sum_append, e1, e2]; ring
      exact this _ h1

/-! ### Running the checker -/

lemma addEnt_spec [Nonempty V] (b : Blk) (hb : ∀ p q, b = .deg p q → q ≠ 0) (z : ℤ) {f g : Ft}
    (hf : FtOK s b.isPg f) (hg : FtOK s b.isPg g) (ex : List (Int × Nat))
    (hex : ∀ x ∈ ex, Cj s x.2 x.2) (t : T) (K) :
    ∃ t', addEnt b z f g ex t K = K t' ∧
      T.val s t' = T.val s t + exv s ex * (z * Hblk s b f.key g.key) := by
  induction ex generalizing t with
  | nil => exact ⟨t, rfl, by simp [exv]⟩
  | cons x ex ih =>
    obtain ⟨c, e⟩ := x
    obtain ⟨t1, h1, h2⟩ := addLin_spec s (z * c) (ent e f g b) t fun t => addEnt b z f g ex t K
    obtain ⟨t2, h3, h4⟩ := ih (fun x hx => hex x (by simp [hx])) t1
    refine ⟨t2, by rw [addEnt, h1, h3], ?_⟩
    rw [h4, h2, ent_sound s b hb (hex (c, e) (by simp)) hf hg]
    simp only [exv, List.map_cons, List.sum_cons]
    push_cast; ring

lemma addRow_spec [Nonempty V] (b : Blk) (hb : ∀ p q, b = .deg p q → q ≠ 0) (ex : List (Int × Nat))
    (hex : ∀ x ∈ ex, Cj s x.2 x.2) {f : Ft} (hf : FtOK s b.isPg f) (gs : List Ft)
    (hg : ∀ g ∈ gs, FtOK s b.isPg g) (t : T) (K) :
    ∃ t', addRow b ex f gs t K = K t' ∧ T.val s t' = T.val s t + exv s ex *
      (gs.map fun g => ((2 * dot f.u g.u : ℤ) : ℝ) * Hblk s b f.key g.key).sum := by
  induction gs generalizing t with
  | nil => exact ⟨t, rfl, by simp⟩
  | cons g gs ih =>
    obtain ⟨t1, h1, h2⟩ := addEnt_spec s b hb (2 * dot f.u g.u) hf (hg g (by simp)) ex hex t
      fun t => addRow b ex f gs t K
    obtain ⟨t2, h3, h4⟩ := ih (fun x hx => hg x (by simp [hx])) t1
    refine ⟨t2, by rw [addRow, forceI_eq, h1, h3], ?_⟩
    rw [h4, h2, List.map_cons, List.sum_cons]; ring

lemma addBlk_spec [Nonempty V] (b : Blk) (hb : ∀ p q, b = .deg p q → q ≠ 0) (ex : List (Int × Nat))
    (hex : ∀ x ∈ ex, Cj s x.2 x.2) (fs : List Ft) (hf : ∀ f ∈ fs, FtOK s b.isPg f) (t : T) (K) :
    ∃ t', addBlk b ex fs t K = K t' ∧ T.val s t' = T.val s t + exv s ex *
      qD (fun x y => Hblk s b x.key y.key) fs := by
  induction fs generalizing t with
  | nil => exact ⟨t, rfl, by simp [qD]⟩
  | cons f gs ih =>
    have hf0 := hf f (by simp)
    obtain ⟨t1, h1, h2⟩ := addEnt_spec s b hb (dot f.u f.u) hf0 hf0 ex hex t
      fun t => addRow b ex f gs t fun t => addBlk b ex gs t K
    obtain ⟨t2, h3, h4⟩ := addRow_spec s b hb ex hex hf0 gs (fun g hg => hf g (by simp [hg])) t1
      fun t => addBlk b ex gs t K
    obtain ⟨t3, h5, h6⟩ := ih (fun g hg => hf g (by simp [hg])) t2
    refine ⟨t3, by rw [addBlk, forceI_eq, h1, h3, h5], ?_⟩
    rw [h6, h4, h2, qD]; ring

lemma mkFts_spec [Nonempty V] (pg : Bool) (L : List (Nat × Nat × Nat × Nat × Nat)) (K)
    (h : mkFts pg L K = true) : ∃ fs, (∀ f ∈ fs, FtOK s pg f) ∧ K fs = true := by
  induction L generalizing K with
  | nil => exact ⟨[], by simp, h⟩
  | cons x L ih =>
    obtain ⟨a, b, r, n, N⟩ := x
    simp only [mkFts, forceN_eq, Bool.and_eq_true, inRange] at h
    obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hr1, hr2⟩, h⟩ := h
    have ha1 := Nat.le_of_ble_eq_true ha1
    have ha2 := Nat.le_of_ble_eq_true ha2
    have hb1 := Nat.le_of_ble_eq_true hb1
    have hb2 := Nat.le_of_ble_eq_true hb2
    have hr2 := Nat.le_of_ble_eq_true hr2
    obtain ⟨fs, h1, h2⟩ := ih _ h
    refine ⟨_, ?_, h2⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine ⟨ha1, ha2, hb1, hb2, ?_, ?_⟩
      · cases pg
        · exact Cj.P s (by omega)
        · exact (Cj.P s (by omega)).mul s (Cj.P s (by omega))
      · cases pg
        · simp [Ft.key, ph_P s (show r ≤ 64 by omega)]
        · simp [Ft.key, ph_mul s (P_ne (show a ≤ 64 by omega)) (P_ne (show b ≤ 64 by omega)),
            ph_P s (show a ≤ 64 by omega), ph_P s (show b ≤ 64 by omega)]
    · exact h1 f hf

lemma cj_prodP [Nonempty V] (rs : List ℕ) (h : ∀ r ∈ rs, r ≤ 64) : Cj s (prodP rs) (prodPb rs) := by
  induction rs with
  | nil => exact Cj.one s
  | cons r rs ih => exact (Cj.P s (h r (by simp))).mul s (ih fun r hr => h r (by simp [hr]))

lemma run_spec [Nonempty V] {p q : ℕ} (hq : q ≠ 0)
    (hd : ∀ u, (p / q : ℝ) * Fintype.card V ≤ ∑ v, s.A u v) (hyps : List (Int × Int × Nat))
    (hk : ∀ h ∈ hyps, h.2.2 ≤ 64) (hh : ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * R s h.2.2)
    (is : List Item) (t : T) (K) (hr : run p q hyps is t K = true) :
    ∃ t', K t' = true ∧ T.val s t ≤ T.val s t' := by
  induction is generalizing t with
  | nil => exact ⟨t, hr, le_rfl⟩
  | cons i is ih =>
    cases i with
    | gram facs b rows =>
      simp only [run, Bool.and_eq_true] at hr
      obtain ⟨hbok, hr⟩ := hr
      obtain ⟨fs, hfs, hr⟩ := mkFts_spec s _ _ _ hr
      have hb : ∀ p' q', b = .deg p' q' → q' ≠ 0 := by
        rintro p' q' rfl
        simp only [Blk.ok, Bool.and_eq_true] at hbok
        rw [← Nat.eq_of_beq_eq_true hbok.2]; exact hq
      have hget : ∀ i, hyps.getD i (0, 0, 32) ∈ hyps ∨ hyps.getD i (0, 0, 32) = (0, 0, 32) := by
        intro i
        rcases lt_or_ge i hyps.length with h | h
        · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
        · right; exact List.getD_eq_default _ _ h
      have hfac : ∀ f ∈ facs.map (fun i => hyps.getD i (0, 0, 32)),
          f.2.2 ≤ 64 ∧ (0 : ℝ) ≤ f.1 + f.2.1 * R s f.2.2 := by
        intro f hf
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
        rcases hget i with h | h
        · exact ⟨hk _ h, hh _ h⟩
        · rw [h]; simp
      obtain ⟨hex, hexv⟩ := expand_spec s _ fun f hf => (hfac f hf).1
      obtain ⟨t1, h1, h2⟩ := addBlk_spec s b hb _ hex fs hfs t fun t => run p q hyps is t K
      rw [h1] at hr
      obtain ⟨t2, h3, h4⟩ := ih t1 hr
      refine ⟨t2, h3, le_trans ?_ h4⟩
      rw [h2, hexv]
      have hpos : 0 ≤ facv s (facs.map fun i => hyps.getD i (0, 0, 32)) := by
        generalize facs.map (fun i => hyps.getD i (0, 0, 32)) = L at hfac
        induction L with
        | nil => exact zero_le_one
        | cons f L ihL =>
          exact mul_nonneg (hfac f (by simp)).2 (ihL fun f hf => hfac f (by simp [hf]))
      have hD := qD_nonneg ((psd_Hblk s hd b hbok).comap Ft.key) fs
      linarith [mul_nonneg hpos hD]
    | torque k rs c =>
      simp only [run, Bool.and_eq_true, List.all_eq_true] at hr
      obtain ⟨⟨hk1, hk2, hrs⟩, hr⟩ := hr
      have hk1 := Nat.le_of_ble_eq_true hk1
      have hk2 := Nat.le_of_ble_eq_true hk2
      have hcj := cj_prodP s rs fun r hr => Nat.le_of_ble_eq_true (hrs r hr)
      obtain ⟨t1, h1, h2⟩ := addLin_spec s c
        [(1, keyN (k + 1) 31 (prodP rs) (prodPb rs)), (-1, keyN (k - 1) 33 (prodP rs) (prodPb rs))]
        t fun t => run p q hyps is t K
      rw [h1] at hr
      obtain ⟨t2, h3, h4⟩ := ih t1 hr
      refine ⟨t2, h3, le_trans (le_of_eq ?_) h4⟩
      rw [h2]
      simp only [ev_cons, ev_nil]
      rw [val_keyN s (by omega) (by norm_num) hcj, val_keyN s (by omega) (by norm_num) hcj]
      have e1 : ((k + 1 : ℕ) : ℤ) - 32 = ((k : ℤ) - 32) + 1 := by push_cast; ring
      have e2 : ((k - 1 : ℕ) : ℤ) - 32 = ((k : ℤ) - 32) - 1 := by push_cast [hk1]; ring
      have e3 : ((31 : ℕ) : ℤ) - 32 = -1 := by norm_num
      have e4 : ((33 : ℕ) : ℤ) - 32 = 1 := by norm_num
      rw [e1, e2, e3, e4, s.torque_eq]
      push_cast; ring

/-- **Soundness.**  A certificate accepted by the checker excludes every stable state with all
degrees at least `(p/q) n` satisfying the listed inequalities. -/
theorem check_sound [Nonempty V] {p q : ℕ} (hq : q ≠ 0) (hyps : List (Int × Int × Nat))
    (items : List Item) (hc : check p q hyps items = true)
    (hd : ∀ u, (p / q : ℝ) * Fintype.card V ≤ ∑ v, s.A u v)
    (hh : ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * R s h.2.2) : False := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hk, hr⟩ := hc
  obtain ⟨t, h1, h2⟩ := run_spec s hq hd hyps (fun h hm => Nat.le_of_ble_eq_true (hk h hm)) hh
    items .nil _ hr
  have h3 := bound_spec s t
  have h4 : (t.bound : ℝ) < 0 := by
    have : t.bound < 0 := by
      cases hb : t.bound with
      | ofNat n => rw [hb] at h1; simp [isNeg] at h1
      | negSucc n => exact Int.negSucc_lt_zero n
    exact_mod_cast this
  simp only [T.val] at h2
  linarith

end Kuramoto.Far
