import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_23771 : (let domains : List (List (Fin 3)) := [[0,1],[0,2],[1,2],[0,2],[0,1],[0,2],[1,2],[0,2],[1,2],[0,1],[1,2],[1,2]]; let pin : Fin 3 := 1; let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length) = ([0,1,7,17,16,5,0,0,0,0,0,0,0] : List Nat)) := by
  decide +kernel
