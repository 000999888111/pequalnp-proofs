import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13857 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(1,3),(1,5),(1,6),(1,7),(1,8),(1,9),(2,7),(2,8),(3,4),(3,6),(4,7),(4,8),(4,9),(5,6),(5,9),(6,7),(6,8),(7,8),(7,9),(8,9)]; let x : List Int := [-1,3,-2,-2,-2,-1,0,2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (209 : Int) ∧ bh 3 = (541 : Int) := by
  decide +kernel
