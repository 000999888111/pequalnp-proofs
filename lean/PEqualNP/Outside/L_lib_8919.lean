import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8919 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(1,2),(1,6),(2,7),(3,6),(4,6),(4,7),(5,7)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 2); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 2 <= cut x && cut x <= 7) = true ∧ (sets.filter (fun x => cut x == 2)) = [6] ∧ sets.any (fun x => cut x == 7) = true ∧ (sets.map dens).foldl max 0 = 1 := by
  decide +kernel
