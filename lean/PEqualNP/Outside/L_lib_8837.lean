import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8837 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(5,4),(0,1),(11,6),(11,2),(10,3),(10,9),(10,4)]; let proj : List (Nat × Nat) := [(5,4),(0,1),(6,3),(6,9),(6,4),(2,9),(2,4)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 12 := by
  decide +kernel
