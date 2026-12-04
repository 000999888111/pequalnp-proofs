import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17416 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(1,4),(1,5),(1,7),(1,8),(2,7),(2,8),(3,6),(4,8),(7,8)]; let x : List Int := [-3,3,-1,1,0,-2,2,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (107 : Int) ∧ bh 3 = (395 : Int) := by
  decide +kernel
