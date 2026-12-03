import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_135720_aux

open PEqualNP.CircuitLowerBounds

private def sh (i : Nat) : Nat := if i < 6 then i else i + 2

private def shiftGate (g : Gate) : Gate := ⟨g.op, g.inputs.map sh⟩

private def shiftCirc (C : Circuit) : Circuit := ⟨C.gates.map shiftGate, sh C.output⟩

private theorem shift_fan (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (shiftCirc C) := by
  intro g hg
  simp only [shiftCirc, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have ⟨ho, hl⟩ := h g0 hg0
  exact ⟨ho, by simpa [shiftGate] using hl⟩

private theorem shift_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (shiftCirc C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount shiftCirc
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, shiftGate]
    cases g.op <;> simp [ih]

private theorem shift_wires (gs : List Gate) :
    ∀ (w w' : List Bool), w.length ≥ 6 → w'.length = w.length + 2 →
      (∀ i, w'.getD (sh i) false = w.getD i false) →
      ∀ i, ((gs.map shiftGate).foldl
        (fun a g => a ++ [g.op.eval (g.inputs.map fun j => a.getD j false)]) w').getD (sh i) false =
        (gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun j => a.getD j false)]) w).getD i false := by
  induction gs with
  | nil => intro w w' _ _ h i; exact h i
  | cons g gs ih =>
    intro w w' hw hlen h
    simp only [List.map_cons, List.foldl_cons]
    have hev : (shiftGate g).op.eval ((shiftGate g).inputs.map fun j => w'.getD j false) =
        g.op.eval (g.inputs.map fun j => w.getD j false) := by
      simp only [shiftGate, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact h j
    rw [hev]
    apply ih
    · simp; omega
    · simp; omega
    · intro i
      by_cases hi : i < 6
      · have hsh : sh i = i := if_pos hi
        rw [hsh, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        simpa [hsh] using h i
      · have hsh : sh i = i + 2 := if_neg hi
        rw [hsh]
        by_cases hlt : i < w.length
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hlt]
          simpa [hsh] using h i
        · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
          have : i + 2 - w'.length = i - w.length := by omega
          rw [this]

private theorem shift_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((shiftCirc C).wires (List.ofFn x ++ [false, true])).getD (sh C.output) false =
      C.eval (List.ofFn x) := by
  unfold Circuit.eval Circuit.wires shiftCirc
  apply shift_wires C.gates (List.ofFn x) (List.ofFn x ++ [false, true]) (by simp) (by simp)
  intro i
  by_cases hi : i < 6
  · simp only [sh, hi, ite_true]
    exact List.getD_append _ _ _ _ (by simp; omega)
  · simp only [sh, hi, ite_false]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private def vec (m : Nat) : Fin 6 → Bool := fun i => Nat.testBit m i.val

private theorem le_of_sub {a b : Nat} (h : (∀ i : Fin 6, Nat.testBit a i.val = true → Nat.testBit b i.val = true)) :
    vec a ≤ vec b := by
  intro i
  simp only [vec]
  cases ha : Nat.testBit a i.val
  · simp
  · simp [h i ha]

end PEqualNP.Outside.L_meta_135720_aux

theorem PEqualNP.Outside.L_meta_135720 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18373654025079637967 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hfan hev
  obtain ⟨h, hmono, hlt, hstep⟩ := PEqualNP.MarkedInversionRank.circuit_rank
    (PEqualNP.Outside.L_meta_135720_aux.shiftCirc C) (PEqualNP.Outside.L_meta_135720_aux.shift_fan C hfan)
  have h01 : PEqualNP.Outside.L_meta_135720_aux.vec 0 ≤ PEqualNP.Outside.L_meta_135720_aux.vec 4 := PEqualNP.Outside.L_meta_135720_aux.le_of_sub (by decide)
  have h12 : PEqualNP.Outside.L_meta_135720_aux.vec 4 ≤ PEqualNP.Outside.L_meta_135720_aux.vec 6 := PEqualNP.Outside.L_meta_135720_aux.le_of_sub (by decide)
  have h23 : PEqualNP.Outside.L_meta_135720_aux.vec 6 ≤ PEqualNP.Outside.L_meta_135720_aux.vec 15 := PEqualNP.Outside.L_meta_135720_aux.le_of_sub (by decide)
  have hf0 : C.eval (List.ofFn (PEqualNP.Outside.L_meta_135720_aux.vec 0)) = true := by rw [hev]; decide
  have hf1 : C.eval (List.ofFn (PEqualNP.Outside.L_meta_135720_aux.vec 4)) = false := by rw [hev]; decide
  have hf2 : C.eval (List.ofFn (PEqualNP.Outside.L_meta_135720_aux.vec 6)) = true := by rw [hev]; decide
  have hf3 : C.eval (List.ofFn (PEqualNP.Outside.L_meta_135720_aux.vec 15)) = false := by rw [hev]; decide
  have hne01 : h (PEqualNP.Outside.L_meta_135720_aux.vec 0) ≠ h (PEqualNP.Outside.L_meta_135720_aux.vec 4) := by
    intro heq
    have hs := hstep (PEqualNP.Outside.L_meta_135720_aux.vec 0) (PEqualNP.Outside.L_meta_135720_aux.vec 4) h01 heq (PEqualNP.Outside.L_meta_135720_aux.sh C.output)
      (by rw [PEqualNP.Outside.L_meta_135720_aux.shift_eval]; exact hf0)
    rw [PEqualNP.Outside.L_meta_135720_aux.shift_eval, hf1] at hs
    exact Bool.false_ne_true hs
  have hne23 : h (PEqualNP.Outside.L_meta_135720_aux.vec 6) ≠ h (PEqualNP.Outside.L_meta_135720_aux.vec 15) := by
    intro heq
    have hs := hstep (PEqualNP.Outside.L_meta_135720_aux.vec 6) (PEqualNP.Outside.L_meta_135720_aux.vec 15) h23 heq (PEqualNP.Outside.L_meta_135720_aux.sh C.output)
      (by rw [PEqualNP.Outside.L_meta_135720_aux.shift_eval]; exact hf2)
    rw [PEqualNP.Outside.L_meta_135720_aux.shift_eval, hf3] at hs
    exact Bool.false_ne_true hs
  have hm01 := hmono h01
  have hm12 := hmono h12
  have hm23 := hmono h23
  have hlt3 := hlt (PEqualNP.Outside.L_meta_135720_aux.vec 15)
  rw [PEqualNP.Outside.L_meta_135720_aux.shift_notCount] at hlt3
  by_contra hlt2
  have hle1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hpow : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    interval_cases PEqualNP.NotBracket.notCount C <;> decide
  omega
