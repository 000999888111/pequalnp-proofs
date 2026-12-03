import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7771 : let ways := fun (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit a.val && (6 : Nat).testBit ((code / 3) % 3) && (a.val != b.val) && (a.val != ((code / 3) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 27) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 5, 5, 3, 0, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
