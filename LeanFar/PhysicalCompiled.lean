import LeanFar.PhysicalPackets

/-! PROVED: finite compiled entries assemble the unchanged PhysicalLift interface. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar LeanBench LeanBench.Sound

structure CompiledEquation (table : List RawCoord) (transport : Nat → QLin) (scale : ℚ) where
  raw : FrozenEquation table
  target : Lin
  checked : Cleared scale (substitute transport raw.data.row) target

inductive ScalarKind (table : List RawCoord) (box : MomentBox) where
  | source (raw : FrozenScalar table box)
  | lower (key : Nat)
  | upper (key : Nat)

def zeroScalar (table : List RawCoord) (box : MomentBox) : FrozenScalar table box where
  recipe := .base (.constant 0)
  valid := by change (0:ℚ) ≤ 0; exact le_refl 0
  data := ⟨[],[(.vertex [],2)]⟩
  checked := by
    change (checkRawRead table 2 (.vertex []) && checkQEq [] [(0,2)]) = true
    simp only [checkRawRead,ite_true]
    decide +kernel

def ScalarKind.raw {table : List RawCoord} {box : MomentBox} : ScalarKind table box → FrozenScalar table box
  | .source p => p
  | _ => zeroScalar table box

def ScalarKind.origin {table : List RawCoord} {box : MomentBox} (i : Nat) : ScalarKind table box → InequalityOrigin
  | .source _ => .source i
  | .lower k => .lower k
  | .upper k => .upper k

def ScalarKind.selected {table : List RawCoord} {box : MomentBox} (transport : Nat → QLin) : ScalarKind table box → QLin
  | .source p => substitute transport p.data.row
  | .lower k => [(1,2),(1,k)]
  | .upper k => [(1,2),(-1,k)]

structure CompiledScalar (table : List RawCoord) (box : MomentBox) (transport : Nat → QLin) (scale : ℚ) where
  kind : ScalarKind table box
  target : Lin
  checked : Cleared scale (kind.selected transport) target

structure CompiledGram (table : List RawCoord) (box : MomentBox) (transport : Nat → QLin) (scale : ℚ) where
  raw : FrozenGram table box
  target : Kernel
  checked : ∀ i j, Cleared scale (substitute transport (raw.row i j)) (target i j)

structure FrozenCompiled (box : MomentBox) where
  coordinates : PhysicalCoordinates box
  scale : ℚ
  positive : 0 < scale
  equations : List (CompiledEquation (coordinates.bindings.map Prod.fst) (forwardTable coordinates.bindings) scale)
  scalars : List (CompiledScalar (coordinates.bindings.map Prod.fst) box (forwardTable coordinates.bindings) scale)
  grams : List (CompiledGram (coordinates.bindings.map Prod.fst) box (forwardTable coordinates.bindings) scale)

def FrozenCompiled.raw {box : MomentBox} (p : FrozenCompiled box) : FrozenRaw (p.coordinates.bindings.map Prod.fst) box where
  equations := p.equations.map CompiledEquation.raw
  scalars := p.scalars.map (fun a => a.kind.raw)
  grams := p.grams.map CompiledGram.raw

noncomputable def FrozenCompiled.target {box : MomentBox} (p : FrozenCompiled box) : FiniteModel where
  equations := p.equations.map CompiledEquation.target
  inequalities := p.scalars.map CompiledScalar.target
  grams := p.grams.map CompiledGram.target

lemma empty_cleared (scale : ℚ) : Cleared scale [] [] := by rfl

noncomputable def FrozenCompiled.lift {box : MomentBox} (p : FrozenCompiled box) : PhysicalLift box p.target.toModel where
  coordinates := p.coordinates
  source := p.raw.source
  necessity := p.raw.certificate
  compilation := {
    scale := p.scale
    positive := p.positive
    equationIndex := id
    inequalityOrigin := fun i => match p.scalars[i]? with | none => .zero | some a => a.kind.origin i
    gramIndex := id
    featureIndex := fun _ => id
    equations := by
      intro i
      simp only [FrozenCompiled.raw,FrozenRaw.source,FrozenCompiled.target,FiniteModel.toModel,
        List.getD_eq_getElem?_getD,List.getElem?_map,id_eq]
      cases he : p.equations[i]? with
      | none => simp only [he,Option.map_none,Option.getD_none]; exact empty_cleared p.scale
      | some a => simp only [he,Option.map_some,Option.getD_some]; exact a.checked
    inequalities := by
      intro i
      cases he : p.scalars[i]? with
      | none =>
        simp only [he,selectedInequality,FrozenCompiled.target,FiniteModel.toModel,
          List.getD_eq_getElem?_getD,List.getElem?_map,Option.map_none,Option.getD_none]
        exact empty_cleared p.scale
      | some a =>
        simp only [he,FrozenCompiled.target,FiniteModel.toModel,List.getD_eq_getElem?_getD,
          List.getElem?_map,Option.map_some,Option.getD_some]
        have hs : p.raw.source.inequalities i = a.kind.raw.data.row := by
          simp only [FrozenCompiled.raw,FrozenRaw.source,List.getElem?_map,he,Option.map_some]
        cases hk : a.kind with
        | source r => simpa only [hk,ScalarKind.origin,selectedInequality,hs,ScalarKind.raw,ScalarKind.selected] using a.checked
        | lower k => simpa only [hk,ScalarKind.origin,selectedInequality,ScalarKind.selected] using a.checked
        | upper k => simpa only [hk,ScalarKind.origin,selectedInequality,ScalarKind.selected] using a.checked
    grams := by
      intro g i j
      simp only [FrozenCompiled.raw,FrozenRaw.source,FrozenCompiled.target,FiniteModel.toModel,
        List.getD_eq_getElem?_getD,List.getElem?_map,id_eq]
      cases he : p.grams[g]? with
      | none => simp only [he,Option.map_none,Option.getD_none]; exact empty_cleared p.scale
      | some a => simp only [he,Option.map_some,Option.getD_some]; exact a.checked i j }

#print axioms FrozenCompiled.lift
end Kuramoto.Mu0.LeanFar
