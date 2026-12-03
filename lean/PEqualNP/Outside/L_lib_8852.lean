import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8852 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(0,1),(4,2),(11,2),(11,8),(11,9),(10,7),(10,2)]; let proj : List (Nat × Nat) := [(0,1),(4,2),(2,7),(2,2),(8,7),(8,2),(9,7),(9,2)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 8 := by
  decide +kernel
