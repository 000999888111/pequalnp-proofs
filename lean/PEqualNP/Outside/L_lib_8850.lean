import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8850 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(7,0),(5,0),(11,6),(11,7),(10,5),(10,1)]; let proj : List (Nat × Nat) := [(7,0),(5,0),(6,5),(6,1),(7,5),(7,1)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 4 := by
  decide +kernel
