import Kuramoto.Middle.Scalar
namespace Kuramoto.Middle
open Kuramoto.Near Mu0
variable {V : Type} [Fintype V] {θ : V → ℝ}
variable {ps : List Patch} {xs : List ℤ}
structure TestsAt (P : FullSheets θ) (k : ℤ) (F : Fin 4 → V → Atom) : Prop where
  rep : ∀ i, Represents P i (F i)
  b : ∀ i v, 0 ≤ (F i v).r.b
  pair : ∀ i v u, PairGood (F i v) (F i u)
  polar : ∀ i j v, 0 < charge k (F i v) (F j v) P.z

theorem testsAt {k l h : ℤ} (ok : Verified k l h ps) (hp : spans ps 1 0 xs = true)
    (hn : spans ps (-1) 0 xs = true) (P : FullSheets θ)
    (hz : P.z ∈ Set.Icc (sqZ l) (sqZ h)) : ∃ F, TestsAt P k F := by
  have hs (v : V) := chart_hits hp hn (chart_bound (P.abs_u v))
  unfold Hits at hs
  choose u f hu hf hg using hs
  let p (i : Fin 4) (v : V) := f v (P.corner v-i)
  have hm (i : Fin 4) (v : V) : p i v ∈ ps := (hf v _).1
  obtain ⟨hb,hr⟩ := ok.sound
  refine ⟨fun i v => (p i v).pt (u v),fun i => ⟨fun v => (hf v _).2.1, fun v => (hf v _).2.2⟩,
    fun i v => hb _ (hm i v) _ (hu v),
    fun i v w => (hr _ (hm i v) _ (hm i w)).1 _ (hu v) _ (hu w),?_⟩
  intro i j v
  have he := hg v (P.corner v-i) (P.corner v-j)
  exact (hr _ (hm i v) _ (hm j v)).2 he.1 he.2 _ (hu v) _ hz
end Kuramoto.Middle
