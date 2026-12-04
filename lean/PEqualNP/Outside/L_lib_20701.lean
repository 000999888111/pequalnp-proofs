import PEqualNP.Defs

-- Every list, colouring and Kempe component in the statement is a concrete finite computation, checked by the kernel.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_20701 :
    let domains : List (List (Fin 3)) := [[0,1],[0,1],[0,2],[0,2],[0,2],[1,2],[0,2],[0,1],[0,2],[1,2],[1,2],[0,2]]; let pin : Fin 3 := 0; let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length) = ([0,0,0,1,3,1,0,0,0,0,0,0,0] : List Nat) := by
  decide +kernel
