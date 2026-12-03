import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7808

end PEqualNP.Outside.L_lib_7808

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7808 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 3) % 3) && (6 : Nat).testBit ((code / 27) % 3) && (!keep || (a.val != b.val)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 1, 0, 0, 0, 0, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 1, 0, 1, 0, 0, 3, 1] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
