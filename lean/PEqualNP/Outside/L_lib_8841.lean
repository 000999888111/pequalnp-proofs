import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8841 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(7,0),(3,9),(11,2),(11,4),(10,7),(10,8),(10,4)]; let proj : List (Nat × Nat) := [(7,0),(3,9),(2,7),(2,8),(2,4),(4,7),(4,8),(4,4)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 5 := by
  decide +kernel
