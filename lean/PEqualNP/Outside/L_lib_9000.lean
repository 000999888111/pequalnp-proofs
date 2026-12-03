import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9000 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,2),(1,3),(1,4),(1,6),(2,5),(3,4),(3,5),(3,6),(4,5),(5,6)]; let x : List Nat := [0,1,0,2,0,1,0]; let verts := List.range 7; let allowed := verts.filter (fun v => x.getD v 0 == 0 || x.getD v 0 == 2); let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (v : Nat) => (List.range 7).foldl (fun (s : List Nat) _ => allowed.filter (fun w => s.contains w || s.any (adjacent w))) [v]; let roots := allowed.filter (fun v => (reach v).all (fun w => v <= w)); let c := reach 4; let y := verts.map (fun v => if c.contains v then (if x.getD v 0 == 0 then 2 else 0) else x.getD v 0); let valid := fun (z : List Nat) => edges.all (fun e => z.getD e.1 0 != z.getD e.2 0); valid x = true ∧ roots.length = 3 ∧ c = [3,4,6] ∧ y = [0,1,0,0,2,1,2] ∧ valid y = true := by
  decide +kernel
