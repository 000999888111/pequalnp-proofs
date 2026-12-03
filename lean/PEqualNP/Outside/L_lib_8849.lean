import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8849 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(3,5),(4,9),(11,7),(11,3),(11,0),(10,6),(10,2)]; let proj : List (Nat × Nat) := [(3,5),(4,9),(7,2),(3,6),(0,6),(0,2)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 5 := by
  decide +kernel
