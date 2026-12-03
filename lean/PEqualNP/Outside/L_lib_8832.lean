import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8832 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(1,2),(5,0),(9,1),(9,5),(9,2),(8,5),(8,1)]; let proj : List (Nat × Nat) := [(1,2),(5,0),(1,5),(1,1),(5,5),(5,1),(2,5),(2,1)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 4 := by
  decide +kernel
