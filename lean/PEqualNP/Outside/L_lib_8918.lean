import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8918 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6)]; let verts := List.range 7; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 128).filter (fun x => (verts.filter (inside x)).length == 2); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 5 <= cut x && cut x <= 9) = true ∧ (sets.filter (fun x => cut x == 5)) = [9,17,33,80] ∧ sets.any (fun x => cut x == 9) = true ∧ (sets.map dens).foldl max 0 = 1 := by
  decide +kernel
