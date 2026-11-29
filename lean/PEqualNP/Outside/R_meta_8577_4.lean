import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8577_4
    (hLift : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      (∀ p : Fin n, (p, π p) ∈ E) → PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true)) →
      (∃ s : Bool, ∀ g ∈ C.gates, ∀ a b : ℕ, g.inputs = [a, b] →
        let v := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
        let R := fun i : Fin (n + n) => decide (n ≤ i.val) == s
        (g.op.eval [false, true] || v R a || v R b) = true ∧
        (g.op.eval [false, true] = true → v R a ≠ v R b → ∀ q : Fin n,
          v (Fin.addCases (fun p => decide (if s then p = q else (p, q) ∉ E))
            (fun l => decide (if s then (q, l) ∉ E else l = q))) (if v R a then b else a) = false)) → E.card + n ≤ C.size + 1)
    (hRest : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      (∀ p : Fin n, (p, π p) ∈ E) → PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true)) →
      ¬(∃ s : Bool, ∀ g ∈ C.gates, ∀ a b : ℕ, g.inputs = [a, b] →
        let v := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
        let R := fun i : Fin (n + n) => decide (n ≤ i.val) == s
        (g.op.eval [false, true] || v R a || v R b) = true ∧
        (g.op.eval [false, true] = true → v R a ≠ v R b → ∀ q : Fin n,
          v (Fin.addCases (fun p => decide (if s then p = q else (p, q) ∉ E))
            (fun l => decide (if s then (q, l) ∉ E else l = q))) (if v R a then b else a) = false)) → E.card + n ≤ C.size + 1) :
    (∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin x1)) (x3 : Equiv.Perm (Fin x1)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x1 + (1 : ℕ) < x2.card → x1 + x1 ≤ x4.size → (∀ (x7 x8 x9 x10 : Fin x1), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x2 ∧ (x7, x10) ∈ x2 ∧ (x8, x9) ∈ x2 ∧ (x8, x10) ∈ x2)) → (∀ (x8 : Fin x1), (x8, x3 x8) ∈ x2) → PEqualNP.TopForm.IsAO2 (x1 + x1) x4 → (∀ (x10 : Fin (x1 + x1) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x1) x4 x10 = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x1), (x11, x12) ∈ x2 ∧ x10 (Fin.castAdd x1 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true)) → ((∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x11, x12) ∈ x2 → x12 = x3 x11) ∨ ∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x12, x11) ∈ x2 → x3 x12 = x11) → x2.card + x1 ≤ x4.size + (1 : ℕ)) := by
  intro x1 x2 x3 x4 _ _ h3 h4 h5 h6 _
  exact (Classical.em _).elim (hLift x1 x2 x3 x4 h3 h4 h5 h6) (hRest x1 x2 x3 x4 h3 h4 h5 h6)
