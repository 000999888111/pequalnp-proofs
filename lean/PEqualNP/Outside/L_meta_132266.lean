import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132266_aux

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

end PEqualNP.Outside.L_meta_132266_aux

open PEqualNP.Outside.L_meta_132266_aux
theorem PEqualNP.Outside.L_meta_132266 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18437170617368244400 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hfan hev
  obtain ⟨h, hmono, hbound, hstrict⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (ext C) (ext_fan C hfan)
  have val : ∀ p, ((ext C).wires (List.ofFn (pt p) ++ [false, true])).getD (ext C).output false =
      (18437170617368244400 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (pt p)) := by
    intro p; rw [ext_eval, hev]
  have i0 : PEqualNP.MetaComplexity.tableIndex (pt 4) = 4 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i1 : PEqualNP.MetaComplexity.tableIndex (pt 20) = 20 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i2 : PEqualNP.MetaComplexity.tableIndex (pt 52) = 52 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have i3 : PEqualNP.MetaComplexity.tableIndex (pt 53) = 53 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six] <;> decide
  have v0 := val 4
  have v1 := val 20
  have v2 := val 52
  have v3 := val 53
  rw [i0] at v0; rw [i1] at v1; rw [i2] at v2; rw [i3] at v3
  have b0 : (18437170617368244400 : Nat).testBit 4 = true := by decide
  have b1 : (18437170617368244400 : Nat).testBit 20 = false := by decide
  have b2 : (18437170617368244400 : Nat).testBit 52 = true := by decide
  have b3 : (18437170617368244400 : Nat).testBit 53 = false := by decide
  have l1 : pt 4 ≤ pt 20 := fun i => by fin_cases i <;> decide
  have l2 : pt 20 ≤ pt 52 := fun i => by fin_cases i <;> decide
  have l3 : pt 52 ≤ pt 53 := fun i => by fin_cases i <;> decide
  have s1 : h (pt 4) < h (pt 20) := by
    rcases lt_or_eq_of_le (hmono l1) with hl | he
    · exact hl
    · have := hstrict _ _ l1 he (ext C).output (by rw [v0, b0])
      rw [v1, b1] at this; exact absurd this (by decide)
  have s2 : h (pt 20) ≤ h (pt 52) := hmono l2
  have s3 : h (pt 52) < h (pt 53) := by
    rcases lt_or_eq_of_le (hmono l3) with hl | he
    · exact hl
    · have := hstrict _ _ l3 he (ext C).output (by rw [v2, b2])
      rw [v3, b3] at this; exact absurd this (by decide)
  have hb := hbound (pt 53)
  rw [ext_notCount] at hb
  by_contra hlt
  push Not at hlt
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
