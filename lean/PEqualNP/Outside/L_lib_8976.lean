import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8976 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(2,3),(2,5),(2,6),(3,4),(4,6),(4,7)]; let x : List Nat := [0,1,2,1,2,1,1,1]; let verts := List.range 8; let allowed := verts.filter (fun v => x.getD v 0 == 0 || x.getD v 0 == 1); let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (v : Nat) => (List.range 8).foldl (fun (s : List Nat) _ => allowed.filter (fun w => s.contains w || s.any (adjacent w))) [v]; let roots := allowed.filter (fun v => (reach v).all (fun w => v <= w)); let c := reach 0; let y := verts.map (fun v => if c.contains v then (if x.getD v 0 == 0 then 1 else 0) else x.getD v 0); let valid := fun (z : List Nat) => edges.all (fun e => z.getD e.1 0 != z.getD e.2 0); valid x = true ∧ roots.length = 2 ∧ c = [0,1,3,5,6] ∧ y = [1,0,2,0,2,0,0,1] ∧ valid y = true := by
  decide +kernel
