import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17336 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,6),(1,5),(1,7),(2,5),(2,8),(3,6),(3,7),(4,5),(6,8)]; let x : List Int := [-1,0,2,1,-1,3,0,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (64 : Int) ∧ bh 3 = (236 : Int) := by
  decide +kernel
