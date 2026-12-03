import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8833 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(0,8),(8,0),(11,2),(11,8),(11,7),(10,8),(10,7)]; let proj : List (Nat × Nat) := [(0,8),(8,0),(2,8),(2,7),(8,8),(8,7),(7,8),(7,7)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 8 := by
  decide +kernel
