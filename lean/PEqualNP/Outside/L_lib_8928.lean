import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8928 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,3),(1,4),(1,7),(2,3),(2,6),(3,4),(3,5),(3,6),(4,6),(5,6)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 3); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 6 <= cut x && cut x <= 11) = true ∧ (sets.filter (fun x => cut x == 6)) = [100,131,146,162] ∧ sets.any (fun x => cut x == 11) = true ∧ (sets.map dens).foldl max 0 = 3 := by
  decide +kernel
