import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8855 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(2,9),(0,5),(11,8),(11,7),(10,9),(10,6),(10,0)]; let proj : List (Nat × Nat) := [(2,9),(0,5),(8,6),(8,0),(7,9),(7,0)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 7 := by
  decide +kernel
