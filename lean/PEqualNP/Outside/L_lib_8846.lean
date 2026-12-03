import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8846 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(3,7),(5,1),(11,7),(11,1),(10,7),(10,0),(10,3)]; let proj : List (Nat × Nat) := [(3,7),(5,1),(7,7),(7,0),(7,3),(1,7),(1,3)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 10 := by
  decide +kernel
