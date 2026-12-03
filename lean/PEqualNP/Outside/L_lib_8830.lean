import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8830 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(5,6),(4,7),(11,9),(11,8),(11,7),(10,0),(10,8)]; let proj : List (Nat × Nat) := [(5,6),(4,7),(9,0),(8,0),(8,8),(7,0),(7,8)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 4 := by
  decide +kernel
