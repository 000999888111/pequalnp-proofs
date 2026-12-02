import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7379
def B9 : List (List (Fin 3)) := [[0, 1, 0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 0, 1, 2, 1, 2, 0, 2], [0, 1, 0, 2, 1, 0, 2, 1, 2], [0, 1, 0, 2, 1, 0, 2, 1, 2], [0, 1, 0, 2, 1, 0, 2, 1, 2]]
def cs9 : Fin 144 → ZMod 9 → Fin 3 := fun k i => (B9.getD (k.val / 9) []).getD ((i.val + k.val % 9) % 9) 0
theorem p9 : ∀ k : Fin 144, ∀ i : ZMod 9, cs9 k i ≠ cs9 k (i + 1) := by decide +kernel
theorem s9 : ∀ i : ZMod 9, (Finset.univ : Finset (Fin 144)).sum (fun k => if cs9 k (i - 1) = cs9 k (i + 1) then (1 : ℤ) else -1) = 0 := by decide +kernel
theorem c9 : ∀ i j : ZMod 9, i ≠ j → (Finset.univ : Finset (Fin 144)).sum (fun k => (if cs9 k (i - 1) = cs9 k (i + 1) then (1 : ℤ) else -1) * (if cs9 k (j - 1) = cs9 k (j + 1) then (1 : ℤ) else -1)) = 0 := by decide +kernel
def B10 : List (List (Fin 3)) := [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 2, 1, 2], [0, 1, 0, 1, 0, 1, 2, 0, 1, 2], [0, 1, 0, 1, 0, 1, 2, 1, 0, 2], [0, 1, 0, 1, 0, 1, 2, 1, 0, 2], [0, 1, 0, 1, 0, 2, 0, 1, 0, 2], [0, 1, 0, 1, 0, 2, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 1, 0, 1, 2], [0, 1, 0, 1, 2, 0, 1, 0, 1, 2], [0, 1, 0, 1, 2, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 0, 2, 1, 0, 2], [0, 1, 0, 1, 2, 0, 2, 1, 0, 2], [0, 1, 0, 1, 2, 0, 2, 1, 0, 2], [0, 1, 0, 1, 2, 1, 0, 1, 0, 2], [0, 1, 0, 2, 0, 1, 0, 2, 1, 2]]
def cs10 : Fin 160 → ZMod 10 → Fin 3 := fun k i => (B10.getD (k.val / 10) []).getD ((i.val + k.val % 10) % 10) 0
theorem p10 : ∀ k : Fin 160, ∀ i : ZMod 10, cs10 k i ≠ cs10 k (i + 1) := by decide +kernel
theorem s10 : ∀ i : ZMod 10, (Finset.univ : Finset (Fin 160)).sum (fun k => if cs10 k (i - 1) = cs10 k (i + 1) then (1 : ℤ) else -1) = 0 := by decide +kernel
theorem c10 : ∀ i j : ZMod 10, i ≠ j → (Finset.univ : Finset (Fin 160)).sum (fun k => (if cs10 k (i - 1) = cs10 k (i + 1) then (1 : ℤ) else -1) * (if cs10 k (j - 1) = cs10 k (j + 1) then (1 : ℤ) else -1)) = 0 := by decide +kernel
def B11 : List (List (Fin 3)) := [[0, 1, 0, 1, 0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 1, 0, 1, 2, 0, 2, 1, 2], [0, 1, 0, 1, 0, 1, 2, 0, 2, 1, 2], [0, 1, 0, 1, 0, 2, 0, 1, 2, 0, 2], [0, 1, 0, 1, 0, 2, 0, 1, 2, 1, 2], [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2], [0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 2]]
def cs11 : Fin 88 → ZMod 11 → Fin 3 := fun k i => (B11.getD (k.val / 11) []).getD ((i.val + k.val % 11) % 11) 0
theorem p11 : ∀ k : Fin 88, ∀ i : ZMod 11, cs11 k i ≠ cs11 k (i + 1) := by decide +kernel
theorem s11 : ∀ i : ZMod 11, (Finset.univ : Finset (Fin 88)).sum (fun k => if cs11 k (i - 1) = cs11 k (i + 1) then (1 : ℤ) else -1) = 0 := by decide +kernel
theorem c11 : ∀ i j : ZMod 11, i ≠ j → (Finset.univ : Finset (Fin 88)).sum (fun k => (if cs11 k (i - 1) = cs11 k (i + 1) then (1 : ℤ) else -1) * (if cs11 k (j - 1) = cs11 k (j + 1) then (1 : ℤ) else -1)) = 0 := by decide +kernel
end PEqualNP.Outside.L_lib_7379

theorem PEqualNP.Outside.L_lib_7379 : (let balanced := fun (m : ℕ) =>
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
balanced 9 ∧ balanced 10 ∧ balanced 11) := by
  intro balanced
  exact ⟨⟨144, PEqualNP.Outside.L_lib_7379.cs9, by norm_num, PEqualNP.Outside.L_lib_7379.p9, PEqualNP.Outside.L_lib_7379.s9, PEqualNP.Outside.L_lib_7379.c9⟩, ⟨160, PEqualNP.Outside.L_lib_7379.cs10, by norm_num, PEqualNP.Outside.L_lib_7379.p10, PEqualNP.Outside.L_lib_7379.s10, PEqualNP.Outside.L_lib_7379.c10⟩, ⟨88, PEqualNP.Outside.L_lib_7379.cs11, by norm_num, PEqualNP.Outside.L_lib_7379.p11, PEqualNP.Outside.L_lib_7379.s11, PEqualNP.Outside.L_lib_7379.c11⟩⟩
