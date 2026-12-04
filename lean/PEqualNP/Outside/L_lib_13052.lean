import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13052 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,7),(1,7),(2,5),(3,6),(3,8),(4,6),(7,8)]; let x : List Int := [-1,-2,3,0,3,3,-1,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (57 : Int) ∧ bh 4 = (555 : Int) := by
  decide +kernel
