import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13712 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,8),(0,9),(1,2),(1,4),(1,5),(1,6),(1,8),(2,3),(2,6),(3,4),(3,5),(3,6),(4,5),(5,6),(5,8),(5,9),(6,7),(6,9),(7,9),(8,9)]; let x : List Int := [2,3,-2,-1,2,3,-1,0,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (191 : Int) ∧ bh 2 = (308 : Int) := by
  decide +kernel
