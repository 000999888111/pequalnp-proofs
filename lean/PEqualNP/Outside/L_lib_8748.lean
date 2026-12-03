import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8748 :
  let edges : List (Nat × Nat) := [(0,5),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]; let col := fun (x i : Nat) => if i == 0 then 0 else x / 3^(i-1) % 3; let valid := (List.range 243).filter (fun x => edges.all (fun e => col x e.1 != col x e.2)); let total := fun (x : Nat) (w : List (Nat × Nat)) => w.foldl (fun (z : Int) e => if (col x e.1 + 1)%3 == col x e.2 then z+1 else z-1) 0; let a : List (Nat × Nat) := [(3,4),(4,5),(5,1),(1,3)]; let bins : List Int := [-4,-2,0,2,4]; bins.map (fun s => (valid.filter (fun x => total x a == s)).length) = [0,0,4,0,0] ∧ valid.length = 4 := by
  decide +kernel
