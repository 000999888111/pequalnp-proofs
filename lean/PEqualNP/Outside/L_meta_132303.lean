import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132303_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.1, by omega⟩

lemma rel_pad (x : Fin 6 → Bool) :
    Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, fun w => ?_⟩
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simp [emb]; omega)]
    simp [emb]
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

lemma relabel_fan (C : Circuit) (hf : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hf g0 hg0).1, by simpa [relGate] using (hf g0 hg0).2⟩

lemma relabel_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only [List.filter_map]
  rw [List.length_map]
  rfl

lemma eval_relabel_pad (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false =
      C.eval (List.ofFn x) :=
  (rel_fold 6 8 emb C.gates _ _ (rel_pad x)).2.2 C.output

def mkPt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.1

end PEqualNP.Outside.L_meta_132303_aux

theorem PEqualNP.Outside.L_meta_132303 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hf hev
  let C' := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 PEqualNP.Outside.L_meta_132303_aux.emb C
  obtain ⟨h, hmono, hlt, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' (PEqualNP.Outside.L_meta_132303_aux.relabel_fan C hf)
  have hnc : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C :=
    PEqualNP.Outside.L_meta_132303_aux.relabel_notCount C
  have hval : ∀ x : Fin 6 → Bool,
      (C'.wires (List.ofFn x ++ [false, true])).getD
        (PEqualNP.MetaComplexity.Helpers.PermInputs.wmap 6 8 PEqualNP.Outside.L_meta_132303_aux.emb C.output) false =
      (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
    intro x
    rw [PEqualNP.Outside.L_meta_132303_aux.eval_relabel_pad, hev]
  let x0 := PEqualNP.Outside.L_meta_132303_aux.mkPt 16
  let x1 := PEqualNP.Outside.L_meta_132303_aux.mkPt 48
  let x2 := PEqualNP.Outside.L_meta_132303_aux.mkPt 52
  let x3 := PEqualNP.Outside.L_meta_132303_aux.mkPt 53
  have h01 : x0 ≤ x1 := by decide
  have h12 : x1 ≤ x2 := by decide
  have h23 : x2 ≤ x3 := by decide
  have hf0 : (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x0) = true := by decide
  have hf1 : (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x1) = false := by decide
  have hf2 : (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x2) = true := by decide
  have hf3 : (15987234548045779230 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x3) = false := by decide
  have hne01 : h x0 ≠ h x1 := by
    intro heq
    have := hstep x0 x1 h01 heq _ (by rw [hval x0]; exact hf0)
    rw [hval x1, hf1] at this
    exact Bool.false_ne_true this
  have hne23 : h x2 ≠ h x3 := by
    intro heq
    have := hstep x2 x3 h23 heq _ (by rw [hval x2]; exact hf2)
    rw [hval x3, hf3] at this
    exact Bool.false_ne_true this
  have hl01 : h x0 < h x1 := Nat.lt_of_le_of_ne (hmono h01) hne01
  have hl12 : h x1 ≤ h x2 := hmono h12
  have hl23 : h x2 < h x3 := Nat.lt_of_le_of_ne (hmono h23) hne23
  have hbd : h x3 < 2 ^ PEqualNP.NotBracket.notCount C := by
    rw [← hnc]
    exact hlt x3
  by_contra hlt2
  have hle1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hpow : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
    simpa using this
  omega
