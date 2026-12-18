import Lean
/-! Compact literal syntax for an untrusted integer factor table.
Only a closed List (List Int) term goes to the kernel. -/
open Lean Elab Term
elab "integerColumns% " s:str : term => do
  let mut rows : List (List Int) := []
  for v in s.getString.splitOn "|" do
    let mut row : List Int := []
    unless v.isEmpty do
      for tok in v.splitOn "," do
        let some k := tok.toInt? | throwError "invalid integer {tok}"
        row := k :: row
    rows := row.reverse :: rows
  return toExpr rows.reverse
