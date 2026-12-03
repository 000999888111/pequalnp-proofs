import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8844 :
    let hold := fun (x j : Nat) => x / 2^(j/2) % 2 == j % 2; let sat := fun (cs : List (Nat × Nat)) (x : Nat) => cs.all (fun e => hold x e.1 || hold x e.2); let orig : List (Nat × Nat) := [(3,0),(1,5),(7,2),(7,0),(6,5),(6,0)]; let proj : List (Nat × Nat) := [(3,0),(1,5),(2,5),(2,0),(0,5),(0,0)]; let xs := List.range 8; xs.all (fun x => (sat orig x || sat orig (x+8)) == sat proj x) = true ∧ (xs.filter (sat proj)).length = 2 := by
  decide +kernel
