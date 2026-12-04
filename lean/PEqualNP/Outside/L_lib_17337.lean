import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17337 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(1,3),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,6),(4,7),(4,9),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(8,9)]; let x : List Int := [-1,-2,-3,2,0,2,2,-3,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (279 : Int) ∧ bh 3 = (719 : Int) := by
  decide +kernel
