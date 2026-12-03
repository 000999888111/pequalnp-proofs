import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8552 :
    let vs := List.range 8; let blank := List.replicate 8 3; let palette := [0,1,2]; let adj := fun (v : Nat) => ([[1,4,6],[0,2,3,5,7],[1,6],[1,4,6,7],[0,3,5,7],[1,4,6],[0,2,3,5],[1,3,4]] : List (List Nat)).getD v []; let col := fun (cs : List Nat) (v : Nat) => cs.getD v 3; let free := fun (cs : List Nat) (v : Nat) => palette.filter (fun c => (adj v).all (fun u => col cs u != c)); let step := fun (cs : List Nat) (v : Nat) => if cs.contains 4 then cs else cs.set v ((free cs v).headD 4); let valid := fun (cs : List Nat) => vs.all (fun v => col cs v < 3 && (adj v).all (fun w => col cs v != col cs w)); let answer0 := vs.foldl step blank; answer0 = [0,1,0,0,1,0,1,2] ∧ valid answer0 = true := by
  decide +kernel
