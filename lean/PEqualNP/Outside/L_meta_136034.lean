import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_136034 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18197020578970359125 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hFan hEval
  let π : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩
  let C' := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 π C
  have hFan' : PEqualNP.MetaComplexity.FanInTwo C' := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(hFan g0 hg0).1, by simpa [PEqualNP.MetaComplexity.Helpers.PermInputs.relGate] using (hFan g0 hg0).2⟩
  have hNot : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
    dsimp only [PEqualNP.NotBracket.notCount, C', PEqualNP.MetaComplexity.Helpers.PermInputs.relabel]
    generalize C.gates = gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.filter_cons, PEqualNP.MetaComplexity.Helpers.PermInputs.relGate]
      cases g.op <;> simp [ih]
  have hRel : ∀ x : Fin 6 → Bool,
      (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false = C.eval (List.ofFn x) := by
    intro x
    have h0 : PEqualNP.MetaComplexity.Helpers.PermInputs.Rel 6 8 π
        (List.ofFn x) (List.ofFn x ++ [false, true]) := by
      refine ⟨by simp, by simp, ?_⟩
      intro w
      unfold PEqualNP.MetaComplexity.Helpers.PermInputs.wmap
      split
      · rename_i hw
        exact List.getD_append _ _ _ _ (by simpa [π] using hw)
      · rename_i hw
        have h1 : (List.ofFn x ++ [false, true]).getD (w - 6 + 8) false = false :=
          List.getD_eq_default _ _ (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]; omega)
        have h2 : (List.ofFn x).getD w false = false :=
          List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)
        exact h1.trans h2.symm
    have hFold := PEqualNP.MetaComplexity.Helpers.PermInputs.rel_fold 6 8 π C.gates _ _ h0
    exact hFold.2.2 C.output
  obtain ⟨h, hMono, hBound, hWire⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' hFan'
  let v (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val
  have hStep : ∀ a b : Nat, (∀ i : Fin 6, v a i ≤ v b i) →
      (18197020578970359125 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (v a)) = true →
      (18197020578970359125 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (v b)) = false →
      h (v a) < h (v b) := by
    intro a b hab ha hb
    have hle : v a ≤ v b := hab
    refine Nat.lt_of_le_of_ne (hMono hle) ?_
    intro heq
    have hw := hWire (v a) (v b) hle heq C'.output
    have hwa : C.eval (List.ofFn (v a)) = true := by rw [hEval (v a)]; exact ha
    rw [← hRel (v a)] at hwa
    have hwb := hw hwa
    rw [hRel (v b), hEval (v b), hb] at hwb
    exact Bool.false_ne_true hwb
  have hs01 : h (v 0) < h (v 36) :=
    hStep 0 36 (fun i => by revert i; decide) (by decide) (by decide)
  have hm12 : h (v 36) ≤ h (v 38) := hMono (fun i => by revert i; decide)
  have hs23 : h (v 38) < h (v 54) :=
    hStep 38 54 (fun i => by revert i; decide) (by decide) (by decide)
  have hpow : 3 ≤ 2 ^ PEqualNP.NotBracket.notCount C := by
    have hb := hBound (v 54)
    rw [hNot] at hb
    omega
  by_contra hlt
  have hk : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hle2 : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    cases hc : PEqualNP.NotBracket.notCount C with
    | zero => simp
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; decide
  omega
