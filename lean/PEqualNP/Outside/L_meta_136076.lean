import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_136076_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def ext (C : Circuit) : Circuit := relabel 6 8 (Fin.castAdd 2) C

theorem ext_fan (C : Circuit) (h : FanInTwo C) : FanInTwo (ext C) := by
  intro g hg
  simp only [ext, relabel, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := h g0 hg0
  exact ⟨h1, by simpa [relGate] using h2⟩

theorem ext_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (ext C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  simp only [ext, relabel, List.filter_map, List.length_map]
  rfl

theorem ext_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((ext C).wires (List.ofFn x ++ [false, true])).getD (ext C).output false =
      C.eval (List.ofFn x) := by
  let y : Fin 8 → Bool := Fin.append x ![false, true]
  have hy : List.ofFn y = List.ofFn x ++ [false, true] := by
    simp only [y, List.ofFn_fin_append]; rfl
  have hyx : y ∘ Fin.castAdd 2 = x := by
    funext i; simp [y]
  have hR := rel_fold 6 8 (Fin.castAdd 2) C.gates _ _ (rel_init 6 8 (Fin.castAdd 2) y)
  rw [hyx, hy] at hR
  exact hR.2.2 C.output

def pt (p : Nat) : Fin 6 → Bool := fun i => p.testBit i

end PEqualNP.Outside.L_meta_136076_aux

open PEqualNP.Outside.L_meta_136076_aux
theorem PEqualNP.Outside.L_meta_136076 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18100867625669058399 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hfan hev
  obtain ⟨h, hmono, hbound, hstrict⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (ext C) (ext_fan C hfan)
  have val : ∀ p, ((ext C).wires (List.ofFn (pt p) ++ [false, true])).getD (ext C).output false =
      (18100867625669058399 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (pt p)) := by
    intro p; rw [ext_eval, hev]
  have i0 : PEqualNP.MetaComplexity.tableIndex (pt 1) = 1 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i1 : PEqualNP.MetaComplexity.tableIndex (pt 5) = 5 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i2 : PEqualNP.MetaComplexity.tableIndex (pt 45) = 45 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i3 : PEqualNP.MetaComplexity.tableIndex (pt 47) = 47 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have v0 := val 1
  have v1 := val 5
  have v2 := val 45
  have v3 := val 47
  rw [i0] at v0; rw [i1] at v1; rw [i2] at v2; rw [i3] at v3
  have b0 : (18100867625669058399 : Nat).testBit 1 = true := by decide
  have b1 : (18100867625669058399 : Nat).testBit 5 = false := by decide
  have b2 : (18100867625669058399 : Nat).testBit 45 = true := by decide
  have b3 : (18100867625669058399 : Nat).testBit 47 = false := by decide
  have l1 : pt 1 ≤ pt 5 := fun i => by fin_cases i <;> decide
  have l2 : pt 5 ≤ pt 45 := fun i => by fin_cases i <;> decide
  have l3 : pt 45 ≤ pt 47 := fun i => by fin_cases i <;> decide
  have s1 : h (pt 1) < h (pt 5) := by
    rcases lt_or_eq_of_le (hmono l1) with hl | he
    · exact hl
    · have := hstrict _ _ l1 he (ext C).output (by rw [v0, b0])
      rw [v1, b1] at this; exact absurd this (by decide)
  have s2 : h (pt 5) ≤ h (pt 45) := hmono l2
  have s3 : h (pt 45) < h (pt 47) := by
    rcases lt_or_eq_of_le (hmono l3) with hl | he
    · exact hl
    · have := hstrict _ _ l3 he (ext C).output (by rw [v2, b2])
      rw [v3, b3] at this; exact absurd this (by decide)
  have hb := hbound (pt 47)
  rw [ext_notCount] at hb
  by_contra hlt
  push Not at hlt
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
