import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8927 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(1,4),(2,7),(3,4),(4,7),(5,6),(5,7),(6,7)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 3); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 3 <= cut x && cut x <= 8) = true ∧ (sets.filter (fun x => cut x == 3)) = [25,26,164,224] ∧ sets.any (fun x => cut x == 8) = true ∧ (sets.map dens).foldl max 0 = 3 := by
  decide +kernel
