import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8790 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]; let col := fun (x i : Nat) => if i == 0 then 0 else x / 3^(i-1) % 3; let valid := (List.range 243).filter (fun x => edges.all (fun e => col x e.1 != col x e.2)); let total := fun (x : Nat) (w : List (Nat × Nat)) => w.foldl (fun (z : Int) e => if (col x e.1 + 1)%3 == col x e.2 then z+1 else z-1) 0; let a : List (Nat × Nat) := [(5,2),(2,3),(3,5)]; let b : List (Nat × Nat) := [(4,2),(2,3),(3,5),(5,1),(1,4)]; let scores := valid.map (fun x => (total x a, total x b)); let sq := fun (z : Int) => z.natAbs^2; let upper := fun (f : Int × Int → Nat) => (scores.map f).foldl max 0; upper (fun e => sq (e.1+e.2)) = 36 ∧ upper (fun e => sq (e.1-e.2)) = 0 ∧ (upper (fun e => e.1.natAbs) + upper (fun e => e.2.natAbs))^2 = 36 ∧ scores.length = 2 := by
  decide +kernel
