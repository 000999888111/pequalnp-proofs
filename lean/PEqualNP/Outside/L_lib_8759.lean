import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8759 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,4),(2,3),(3,4)]; let col := fun (x i : Nat) => if i == 0 then 0 else x / 3^(i-1) % 3; let valid := (List.range 81).filter (fun x => edges.all (fun e => col x e.1 != col x e.2)); let total := fun (x : Nat) (w : List (Nat × Nat)) => w.foldl (fun (z : Int) e => if (col x e.1 + 1)%3 == col x e.2 then z+1 else z-1) 0; let a : List (Nat × Nat) := [(2,3),(3,4),(4,1),(1,0),(0,2)]; let bins : List Int := [-5,-3,-1,1,3,5]; bins.map (fun s => (valid.filter (fun x => total x a == s)).length) = [0,3,0,0,3,0] ∧ valid.length = 6 := by
  decide +kernel
