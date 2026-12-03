import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8764 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(3,4),(4,5)]; let col := fun (x i : Nat) => if i == 0 then 0 else x / 3^(i-1) % 3; let valid := (List.range 243).filter (fun x => edges.all (fun e => col x e.1 != col x e.2)); let total := fun (x : Nat) (w : List (Nat × Nat)) => w.foldl (fun (z : Int) e => if (col x e.1 + 1)%3 == col x e.2 then z+1 else z-1) 0; let a : List (Nat × Nat) := [(3,2),(2,0),(0,5),(5,1),(1,3)]; let bins : List Int := [-5,-3,-1,1,3,5]; bins.map (fun s => (valid.filter (fun x => total x a == s)).length) = [0,1,0,0,1,0] ∧ valid.length = 2 := by
  decide +kernel
