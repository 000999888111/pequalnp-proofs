import Mathlib
import PEqualNP.Defs

-- Cut: (hParts) part 1 of the linear parts of an AND/OR fan-in-two circuit obeys the derivative
-- recursion whose part 0 is the circuit on the input with its line wires cleared; (hOut) the
-- output wire is a gate; (hFar, hNear) the claim on that recursion, split on whether the merged
-- pair touches wire 0 (the merged wire is then true at the point-0 input).
theorem PEqualNP.Outside.R_meta_17233_655
    (hParts : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (n : ℕ) (isLine : ℕ → Bool) (x : List Bool),
      PEqualNP.TopForm.IsAO2 n C → x.length = n →
      (∀ i < n, ((PEqualNP.ReadK.linearParts C isLine x).getD i (Bool.false, Bool.false)).2 =
        (isLine i && x.getD i Bool.false)) ∧
      (∀ k < C.size,
        ((PEqualNP.MetaComplexity.NestedCover.gateAt C k).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ((PEqualNP.ReadK.linearParts C isLine x).getD (n + k) (Bool.false, Bool.false)).2 =
            ((C.wires ((List.range n).map fun (i : ℕ) => x.getD i Bool.false && !isLine i)).getD
                (PEqualNP.TopForm.opnd C k (0 : Fin (2 : ℕ))) Bool.false &&
              ((PEqualNP.ReadK.linearParts C isLine x).getD (PEqualNP.TopForm.opnd C k (1 : Fin (2 : ℕ)))
                (Bool.false, Bool.false)).2 ||
             ((PEqualNP.ReadK.linearParts C isLine x).getD (PEqualNP.TopForm.opnd C k (0 : Fin (2 : ℕ)))
                (Bool.false, Bool.false)).2 &&
              (C.wires ((List.range n).map fun (i : ℕ) => x.getD i Bool.false && !isLine i)).getD
                (PEqualNP.TopForm.opnd C k (1 : Fin (2 : ℕ))) Bool.false)) ∧
        ((PEqualNP.MetaComplexity.NestedCover.gateAt C k).op = PEqualNP.CircuitLowerBounds.GateOp.or →
          ((PEqualNP.ReadK.linearParts C isLine x).getD (n + k) (Bool.false, Bool.false)).2 =
            (((PEqualNP.ReadK.linearParts C isLine x).getD (PEqualNP.TopForm.opnd C k (0 : Fin (2 : ℕ)))
                (Bool.false, Bool.false)).2 ||
             ((PEqualNP.ReadK.linearParts C isLine x).getD (PEqualNP.TopForm.opnd C k (1 : Fin (2 : ℕ)))
                (Bool.false, Bool.false)).2))))
    (hOut : ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),
      x1 ≠ x2 →
      Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true →
      ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) →
      x3.size ≤ (26 : ℕ) →
      PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 →
      (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) →
      (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔
        ∃ (x11 x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧
          x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) →
      (15 : ℕ) ≤ x3.output ∧ x3.output < (15 : ℕ) + x3.size)
    (hFar : ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),
      x1 ≠ x2 →
      Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true →
      ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) →
      ↑x1 ≠ (0 : ℕ) → ↑x2 ≠ (0 : ℕ) →
      x3.size ≤ (26 : ℕ) →
      PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 →
      (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) →
      (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔
        ∃ (x11 x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧
          x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) →
      (15 : ℕ) ≤ x3.output → x3.output < (15 : ℕ) + x3.size →
      ∃ (t : Bool), ∀ (V : List Bool),
        V = x3.wires (List.map (fun (i : ℕ) => i == if t = Bool.true then (0 : ℕ) else (7 : ℕ)) (List.range (15 : ℕ))) →
        ∀ (L : ℕ → Bool),
        (∀ i < (15 : ℕ), L i = (i == if t = Bool.true then (7 : ℕ) else (0 : ℕ))) →
        (∀ (k a b : ℕ), x3.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
          L ((15 : ℕ) + k) = (V.getD a Bool.false && L b || L a && V.getD b Bool.false)) →
        (∀ (k a b : ℕ), x3.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
          L ((15 : ℕ) + k) = (L a || L b)) →
        L x3.output = Bool.true)
    (hNear : ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),
      x1 ≠ x2 →
      Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true →
      ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) →
      (↑x1 = (0 : ℕ) ∨ ↑x2 = (0 : ℕ)) →
      x3.size ≤ (26 : ℕ) →
      PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 →
      (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) →
      (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔
        ∃ (x11 x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧
          x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) →
      (15 : ℕ) ≤ x3.output → x3.output < (15 : ℕ) + x3.size →
      ∃ (t : Bool), ∀ (V : List Bool),
        V = x3.wires (List.map (fun (i : ℕ) => if t = Bool.true then i == (0 : ℕ) || i == (14 : ℕ) else i == (7 : ℕ)) (List.range (15 : ℕ))) →
        ∀ (L : ℕ → Bool),
        (∀ i < (15 : ℕ), L i = if t = Bool.true then i == (7 : ℕ) else i == (0 : ℕ) || i == (14 : ℕ)) →
        (∀ (k a b : ℕ), x3.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
          L ((15 : ℕ) + k) = (V.getD a Bool.false && L b || L a && V.getD b Bool.false)) →
        (∀ (k a b : ℕ), x3.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
          L ((15 : ℕ) + k) = (L a || L b)) →
        L x3.output = Bool.true) :
    ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit), x1 ≠ x2 → Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true → ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) → x3.size ≤ (26 : ℕ) → PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 → (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) → (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔ ∃ (x11 : Fin (7 : ℕ)) (x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧ x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) → ∃ (x11 : Bool), ((PEqualNP.ReadK.linearParts x3 (fun (x12 : ℕ) => (x12 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || x12 == (14 : ℕ) && ((↑x1 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || ↑x2 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ))) (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++ [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))])).getD x3.output (Bool.false, Bool.false)).2 = Bool.true := by
  intro x1 x2 x3 hne hbit hnot hsz hAO hdist hEval
  have hob := hOut x1 x2 x3 hne hbit hnot hsz hAO hdist hEval
  have h7 : ∀ (a b : Fin (14 : ℕ)), a ≠ b →
      Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑a ↑b + Max.max ↑a ↑b) = Bool.true →
      ¬(Min.min ↑a ↑b = (0 : ℕ) ∧ Max.max ↑a ↑b = (7 : ℕ)) → (↑a : ℕ) ≠ 7 ∧ (↑b : ℕ) ≠ 7 := by
    decide +kernel
  obtain ⟨h71, h72⟩ := h7 x1 x2 hne hbit hnot
  have gk : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), x3.gates[k]? = some g →
      k < x3.size ∧ PEqualNP.MetaComplexity.NestedCover.gateAt x3 k = g := by
    intro k g h
    have hk : k < x3.gates.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    refine ⟨hk, ?_⟩
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  have hlen : (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
      [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))]).length = 15 := by
    simp
  by_cases hz : (↑x1 : ℕ) = 0 ∨ (↑x2 : ℕ) = 0
  · obtain ⟨t, ht⟩ := hNear x1 x2 x3 hne hbit hnot hz hsz hAO hdist hEval hob.1 hob.2
    refine ⟨t, ?_⟩
    obtain ⟨hb, hs⟩ := hParts x3 15
      (fun (x12 : ℕ) => (x12 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
        x12 == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
          ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))
      (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
        [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))]) hAO hlen
    have cv : ∀ (t : Bool) (a b : Fin (14 : ℕ)), (↑a : ℕ) ≠ 7 → (↑b : ℕ) ≠ 7 →
        ((↑a : ℕ) = 0 ∨ (↑b : ℕ) = 0) → ∀ i : Fin (15 : ℕ),
        ((List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
          [↑a == (0 : ℕ) || ↑a == (7 : ℕ) || (↑b == (0 : ℕ) || ↑b == (7 : ℕ))]).getD i Bool.false &&
          !((↑i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            ↑i == (14 : ℕ) && ((↑a == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑b == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))) =
          (if t = Bool.true then ↑i == (0 : ℕ) || ↑i == (14 : ℕ) else ↑i == (7 : ℕ)) ∧
        (((↑i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            ↑i == (14 : ℕ) && ((↑a == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑b == if t = Bool.true then (7 : ℕ) else (0 : ℕ))) &&
          (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
            [↑a == (0 : ℕ) || ↑a == (7 : ℕ) || (↑b == (0 : ℕ) || ↑b == (7 : ℕ))]).getD i Bool.false) =
          (if t = Bool.true then ↑i == (7 : ℕ) else ↑i == (0 : ℕ) || ↑i == (14 : ℕ)) := by
      decide +kernel
    have hV : x3.wires (List.map (fun (i : ℕ) => if t = Bool.true then i == (0 : ℕ) || i == (14 : ℕ)
        else i == (7 : ℕ)) (List.range (15 : ℕ))) =
        x3.wires ((List.range 15).map fun (i : ℕ) =>
          (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
            [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))]).getD i Bool.false &&
          !((i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            i == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))) := by
      congr 1
      refine List.map_congr_left fun i hi => ?_
      exact ((cv t x1 x2 h71 h72 hz ⟨i, List.mem_range.1 hi⟩).1).symm
    refine ht _ hV.symm (fun (i : ℕ) => ((PEqualNP.ReadK.linearParts x3
      (fun (x12 : ℕ) => (x12 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
        x12 == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
          ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))
      (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
        [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))])).getD i
      (Bool.false, Bool.false)).2) ?_ ?_ ?_
    · intro i hi
      rw [hb i hi]
      exact (cv t x1 x2 h71 h72 hz ⟨i, hi⟩).2
    · intro k a b hg
      obtain ⟨hk, hgk⟩ := gk k _ hg
      have e := (hs k hk).1 (by rw [hgk])
      have o0 : PEqualNP.TopForm.opnd x3 k (0 : Fin (2 : ℕ)) = a := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      have o1 : PEqualNP.TopForm.opnd x3 k (1 : Fin (2 : ℕ)) = b := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      rw [o0, o1] at e
      exact e
    · intro k a b hg
      obtain ⟨hk, hgk⟩ := gk k _ hg
      have e := (hs k hk).2 (by rw [hgk])
      have o0 : PEqualNP.TopForm.opnd x3 k (0 : Fin (2 : ℕ)) = a := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      have o1 : PEqualNP.TopForm.opnd x3 k (1 : Fin (2 : ℕ)) = b := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      rw [o0, o1] at e
      exact e
  · have hz1 : (↑x1 : ℕ) ≠ 0 := fun h => hz (Or.inl h)
    have hz2 : (↑x2 : ℕ) ≠ 0 := fun h => hz (Or.inr h)
    obtain ⟨t, ht⟩ := hFar x1 x2 x3 hne hbit hnot hz1 hz2 hsz hAO hdist hEval hob.1 hob.2
    refine ⟨t, ?_⟩
    obtain ⟨hb, hs⟩ := hParts x3 15
      (fun (x12 : ℕ) => (x12 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
        x12 == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
          ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))
      (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
        [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))]) hAO hlen
    have cv : ∀ (t : Bool) (a b : Fin (14 : ℕ)), (↑a : ℕ) ≠ 7 → (↑b : ℕ) ≠ 7 →
        (↑a : ℕ) ≠ 0 → (↑b : ℕ) ≠ 0 → ∀ i : Fin (15 : ℕ),
        ((List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
          [↑a == (0 : ℕ) || ↑a == (7 : ℕ) || (↑b == (0 : ℕ) || ↑b == (7 : ℕ))]).getD i Bool.false &&
          !((↑i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            ↑i == (14 : ℕ) && ((↑a == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑b == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))) =
          (↑i == if t = Bool.true then (0 : ℕ) else (7 : ℕ)) ∧
        (((↑i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            ↑i == (14 : ℕ) && ((↑a == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑b == if t = Bool.true then (7 : ℕ) else (0 : ℕ))) &&
          (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
            [↑a == (0 : ℕ) || ↑a == (7 : ℕ) || (↑b == (0 : ℕ) || ↑b == (7 : ℕ))]).getD i Bool.false) =
          (↑i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) := by
      decide +kernel
    have hV : x3.wires (List.map (fun (i : ℕ) => i == if t = Bool.true then (0 : ℕ) else (7 : ℕ))
        (List.range (15 : ℕ))) =
        x3.wires ((List.range 15).map fun (i : ℕ) =>
          (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
            [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))]).getD i Bool.false &&
          !((i == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
            i == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
              ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))) := by
      congr 1
      refine List.map_congr_left fun i hi => ?_
      exact ((cv t x1 x2 h71 h72 hz1 hz2 ⟨i, List.mem_range.1 hi⟩).1).symm
    refine ht _ hV.symm (fun (i : ℕ) => ((PEqualNP.ReadK.linearParts x3
      (fun (x12 : ℕ) => (x12 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
        x12 == (14 : ℕ) && ((↑x1 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
          ↑x2 == if t = Bool.true then (7 : ℕ) else (0 : ℕ)))
      (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++
        [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))])).getD i
      (Bool.false, Bool.false)).2) ?_ ?_ ?_
    · intro i hi
      rw [hb i hi]
      exact (cv t x1 x2 h71 h72 hz1 hz2 ⟨i, hi⟩).2
    · intro k a b hg
      obtain ⟨hk, hgk⟩ := gk k _ hg
      have e := (hs k hk).1 (by rw [hgk])
      have o0 : PEqualNP.TopForm.opnd x3 k (0 : Fin (2 : ℕ)) = a := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      have o1 : PEqualNP.TopForm.opnd x3 k (1 : Fin (2 : ℕ)) = b := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      rw [o0, o1] at e
      exact e
    · intro k a b hg
      obtain ⟨hk, hgk⟩ := gk k _ hg
      have e := (hs k hk).2 (by rw [hgk])
      have o0 : PEqualNP.TopForm.opnd x3 k (0 : Fin (2 : ℕ)) = a := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      have o1 : PEqualNP.TopForm.opnd x3 k (1 : Fin (2 : ℕ)) = b := by
        unfold PEqualNP.TopForm.opnd; rw [hgk]; rfl
      rw [o0, o1] at e
      exact e
