import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7394

/-- Sixteen proper three-colourings of the fifteen-cycle, read off from a
Sylvester Hadamard matrix of order sixteen with permuted and negated columns. -/
def tbl : Fin 16 → Fin 15 → Fin 3 :=
  ![![0, 1, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 2, 1],
    ![0, 1, 0, 2, 0, 2, 1, 2, 0, 1, 2, 0, 1, 2, 1],
    ![0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2, 0, 2],
    ![0, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2, 1, 0, 2],
    ![0, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1],
    ![0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1],
    ![0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 2, 0, 1, 2],
    ![0, 1, 2, 1, 2, 0, 2, 0, 2, 0, 1, 0, 2, 1, 2],
    ![0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 2],
    ![0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 2],
    ![0, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1],
    ![0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1],
    ![0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 1, 2],
    ![0, 1, 0, 2, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2],
    ![0, 1, 0, 1, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1],
    ![0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1]]

end PEqualNP.Outside.L_lib_7394

open PEqualNP.Outside.L_lib_7394 in
theorem PEqualNP.Outside.L_lib_7394 :
    ∃ (n : ℕ) (cs : Fin n → ZMod 15 → Fin 3),
      0 < n ∧
      (∀ k : Fin n, ∀ i : ZMod 15, cs k i ≠ cs k (i + 1)) ∧
      (∀ i : ZMod 15,
        (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
      (∀ i j : ZMod 15, i ≠ j →
        (Finset.univ : Finset (Fin n)).sum (fun k =>
          (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
          (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0) := by
  refine ⟨16, fun k i => tbl k i, by norm_num, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
