import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8982 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,5),(1,7),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(6,7)]; let x : List Nat := [0,1,2,2,2,0,1,2]; let verts := List.range 8; let allowed := verts.filter (fun v => x.getD v 0 == 0 || x.getD v 0 == 1); let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (v : Nat) => (List.range 8).foldl (fun (s : List Nat) _ => allowed.filter (fun w => s.contains w || s.any (adjacent w))) [v]; let roots := allowed.filter (fun v => (reach v).all (fun w => v <= w)); let c := reach 5; let y := verts.map (fun v => if c.contains v then (if x.getD v 0 == 0 then 1 else 0) else x.getD v 0); let valid := fun (z : List Nat) => edges.all (fun e => z.getD e.1 0 != z.getD e.2 0); valid x = true ∧ roots.length = 2 ∧ c = [1,5] ∧ y = [0,0,2,2,2,1,1,2] ∧ valid y = true := by
  decide +kernel
