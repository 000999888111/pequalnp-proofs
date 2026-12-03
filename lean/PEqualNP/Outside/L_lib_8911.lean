import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8911 :
    let edges : List (Nat × Nat) := [(0,7),(1,2),(1,3),(1,7),(2,3),(2,4),(2,6),(3,6),(3,7),(4,5),(4,7),(5,6)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 2); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 3 <= cut x && cut x <= 8) = true ∧ (sets.filter (fun x => cut x == 3)) = [33,48,96,129] ∧ sets.any (fun x => cut x == 8) = true ∧ (sets.map dens).foldl max 0 = 1 := by
  decide +kernel
