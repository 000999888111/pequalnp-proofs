import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8840 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(4,6),(3,6),(9,5),(9,0),(8,2),(8,0)]; let proj : List (Nat × Nat) := [(4,6),(3,6),(5,2),(5,0),(0,2),(0,0)]; let xs := List.range 16; xs.all (fun x => (sat orig x || sat orig (x+16)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 3 := by
  decide +kernel
