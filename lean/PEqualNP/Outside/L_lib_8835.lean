import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8835 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(1,8),(0,8),(11,6),(11,2),(11,8),(10,6),(10,0),(10,2)]; let proj : List (Nat × Nat) := [(1,8),(0,8),(6,6),(6,0),(6,2),(2,6),(2,0),(2,2),(8,6),(8,0),(8,2)]; let xs := List.range 32; xs.all (fun x => (sat orig x || sat orig (x+32)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 4 := by
  decide +kernel
