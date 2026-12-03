import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8914 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,6)]; let verts := List.range 8; let inside := fun (x v : Nat) => x / 2 ^ v % 2 == 1; let sets := (List.range 256).filter (fun x => (verts.filter (inside x)).length == 4); let cut := fun (x : Nat) => (edges.filter (fun e => inside x e.1 != inside x e.2)).length; let dens := fun (x : Nat) => (edges.filter (fun e => inside x e.1 && inside x e.2)).length; sets.all (fun x => 6 <= cut x && cut x <= 13) = true ∧ (sets.filter (fun x => cut x == 6)) = [83,85,170,172] ∧ sets.any (fun x => cut x == 13) = true ∧ (sets.map dens).foldl max 0 = 5 := by
  decide +kernel
