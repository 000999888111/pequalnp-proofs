import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8828 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(8,3),(1,6),(11,3),(11,9),(10,3),(10,6)]; let proj : List (Nat × Nat) := [(8,3),(1,6),(3,3),(3,6),(9,3),(9,6)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 10 := by
  decide +kernel
