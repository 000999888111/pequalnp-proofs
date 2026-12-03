import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8647 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]; let dom : List (List Nat) := [[0,1,2],[0,1,2],[0,1,2],[1,2],[0,1,2],[0,1,2]]; let ok := fun (k z : Nat) => let c := fun (i : Nat) => if i == 0 then 0 else if i == 1 then k / 3 else if i == 2 then k % 3 else z / 3^(i-3) % 3; (List.range 6).all (fun i => (dom.getD i []).contains (c i)) && edges.all (fun e => c e.1 != c e.2); (List.range 9).filter (fun k => (List.range 27).any (ok k)) = [1,2,4,8] := by
  decide +kernel
