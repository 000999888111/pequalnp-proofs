import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17609 :
  let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,6),(0,7),(0,10),(0,11),(1,2),(1,3),(1,4),(1,5),(1,9),(1,12),(2,3),(2,4),(2,5),(2,6),(2,7),(2,11),(2,12),(3,4),(3,8),(3,10),(3,11),(3,12),(4,7),(4,8),(4,10),(4,11),(4,12),(5,8),(5,10),(5,11),(5,12),(6,7),(6,11),(7,10),(8,9),(8,10),(8,12),(9,12),(10,11),(10,12)]; let x : List Int := [1,3,1,0,-1,-1,0,-2,0,3,1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,9,10,11,12]; let right : List Nat := [1,3,6,7,8,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (308 : Int) ∧ bh 3 = (482 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  first
  | (decide +kernel; done)
  | (intros; norm_num; done)
  | (simp; done)
