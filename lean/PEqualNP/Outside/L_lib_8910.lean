import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8910 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(2,3),(2,4),(4,5)]; let verts := List.range 6; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 64).filter (fun x => (verts.filter (inside x)).length == 3); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 3 <= cut x && cut x <= 7) = true ∧ (sets.filter (fun x => cut x == 3)) = [14,49] ∧ sets.any (fun x => cut x == 7) = true ∧ (sets.map dens).foldl max 0 = 3 := by
  decide +kernel
