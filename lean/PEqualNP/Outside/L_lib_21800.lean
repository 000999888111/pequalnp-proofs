import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_21800 : (let domains : List (List (Fin 3)) := [[0,1],[1,2],[0,2],[0,2],[1,2],[0,2],[0,1],[0,2],[1,2],[0,1],[0,2],[0,2]]; let pin : Fin 3 := 0; let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length) = ([0,0,0,2,4,1,0,0,0,0,0,0,0] : List Nat)) := by
  decide
