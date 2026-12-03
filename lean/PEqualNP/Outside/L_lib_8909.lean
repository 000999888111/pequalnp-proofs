import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8909 :
    let edges : List (Nat × Nat) := [(0,3),(1,2),(1,4),(1,5),(1,6),(2,7),(3,4),(4,7),(5,6),(5,7)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 2); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 1 <= cut x && cut x <= 7) = true ∧ (sets.filter (fun x => cut x == 1)) = [9] ∧ sets.any (fun x => cut x == 7) = true ∧ (sets.map dens).foldl max 0 = 1 := by
  decide +kernel
