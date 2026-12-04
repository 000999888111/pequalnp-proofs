import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_19602_aux

set_option maxRecDepth 100000 in
theorem main :
    let domains : List (List (Fin 3)) := [[0,1],[1,2],[1,2],[1,2],[0,2],[0,1],[0,2],[1,2],[0,1],[1,2],[0,1],[1,2]]; let pin : Fin 3 := 1; let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length) = ([0,0,0,1,4,6,0,0,0,0,0,0,0] : List Nat) := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_19602_aux

theorem PEqualNP.Outside.L_lib_19602 :
    let domains : List (List (Fin 3)) := [[0,1],[1,2],[1,2],[1,2],[0,2],[0,1],[0,2],[1,2],[0,1],[1,2],[0,1],[1,2]]; let pin : Fin 3 := 1; let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length) = ([0,0,0,1,4,6,0,0,0,0,0,0,0] : List Nat) :=
  PEqualNP.Outside.L_lib_19602_aux.main
