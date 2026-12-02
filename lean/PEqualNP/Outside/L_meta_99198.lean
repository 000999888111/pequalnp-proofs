import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99198

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

-- The first block handles line 0, with a separate branch for its point 0.
-- Each later block adds one line's contribution to the running disjunction.
private def layout : List (GateOp × ℕ × ℕ) :=
  [(.or, 1, 3), (.or, 26, 9), (.and, 27, 13),
   (.and, 0, 13), (.and, 29, 0), (.and, 30, 13), (.or, 28, 31),
   (.or, 1, 2), (.or, 33, 4), (.or, 34, 10), (.and, 35, 14), (.or, 32, 36),
   (.or, 2, 3), (.or, 38, 5), (.or, 39, 11), (.and, 40, 15), (.or, 37, 41),
   (.or, 3, 4), (.or, 43, 6), (.or, 44, 12), (.and, 45, 16), (.or, 42, 46),
   (.or, 4, 5), (.or, 48, 7), (.or, 49, 0), (.and, 50, 17), (.or, 47, 51),
   (.or, 5, 6), (.or, 53, 8), (.or, 54, 1), (.and, 55, 18), (.or, 52, 56),
   (.or, 6, 7), (.or, 58, 9), (.or, 59, 2), (.and, 60, 19), (.or, 57, 61),
   (.or, 7, 8), (.or, 63, 10), (.or, 64, 3), (.and, 65, 20), (.or, 62, 66),
   (.or, 8, 9), (.or, 68, 11), (.or, 69, 4), (.and, 70, 21), (.or, 67, 71),
   (.or, 9, 10), (.or, 73, 12), (.or, 74, 5), (.and, 75, 22), (.or, 72, 76),
   (.or, 10, 11), (.or, 78, 0), (.or, 79, 6), (.and, 80, 23), (.or, 77, 81),
   (.or, 11, 12), (.or, 83, 1), (.or, 84, 7), (.and, 85, 24), (.or, 82, 86),
   (.or, 12, 0), (.or, 88, 2), (.or, 89, 8), (.and, 90, 25), (.or, 87, 91)]

private def makeGate (t : GateOp × ℕ × ℕ) : Gate :=
  ⟨t.1, [t.2.1, t.2.2]⟩

private def circuit : Circuit := ⟨layout.map makeGate, 92⟩

private def incident (p l : Fin 13) : Prop :=
  p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9

private def hit (p : Fin 13 → Bool) (l : Fin 13) : Bool :=
  p l || p (l + 1) || p (l + 3) || p (l + 9)

private def extend (w : List Bool) (t : GateOp × ℕ × ℕ) : List Bool :=
  let a := w.getD t.2.1 false
  let b := w.getD t.2.2 false
  w ++ [match t.1 with
    | .and => a && b
    | .or => a || b
    | op => op.eval [a, b]]

private lemma fold_gates (ts : List (GateOp × ℕ × ℕ)) (x : List Bool) :
    (ts.map makeGate).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x =
      ts.foldl extend x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.foldl_cons, ih]
    obtain ⟨op, a, b⟩ := t
    cases op <;> simp [makeGate, extend, GateOp.eval, List.all, List.any]

private lemma split_line (a b c d e : Bool) :
    (((b || c || d) && e) || (((a && e) && a) && e)) = ((a || b || c || d) && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma eval_eq (p l : Fin 13 → Bool) :
    circuit.eval (List.ofFn (Fin.addCases p l)) =
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13)).foldl
        (fun a i => a || (hit p i && l i)) (hit p 0 && l 0) := by
  unfold Circuit.eval Circuit.wires
  change ((layout.map makeGate).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn (Fin.addCases p l))).getD 92 false = _
  have hzero : (hit p 0 && l 0) = (((p 1 || p 3 || p 9) && l 0) ||
      (((p 0 && l 0) && p 0) && l 0)) :=
    (split_line (p 0) (p 1) (p 3) (p 9) (l 0)).symm
  have hin : List.ofFn (Fin.addCases p l) =
      [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11, p 12,
       l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, l 8, l 9, l 10, l 11, l 12] := by rfl
  rw [fold_gates, hzero, hin]
  simp only [layout, List.foldl_cons, List.foldl_nil, extend,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, hit]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma accepts :
    ∀ p l : Fin 13, incident p l →
      circuit.eval (List.ofFn (Fin.addCases (fun i => decide (i = p))
        (fun i => decide (i = l)))) = true := by
  unfold incident
  decide

private lemma rejects (p : Fin 13 → Bool) :
    circuit.eval (List.ofFn (Fin.addCases p (fun i => !(hit p i)))) = false := by
  rw [eval_eq]
  simp

private def derivative (side : Bool) (i : ℕ) : Bool :=
  decide (i ∈ if side then [0, 29, 50, 79, 80, 88, 89, 90] else [13, 29, 30])

private def baseWires (side : Bool) : List Bool :=
  circuit.wires (List.ofFn fun i : Fin 26 => decide (i.val = if side then 13 else 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma derivative_check :
    (∀ (side : Bool) (i : Fin 26),
      derivative side i.val = decide (i.val = if side then 0 else 13)) ∧
    (∀ (side : Bool) (j : Fin 67),
      let g := gateAt circuit j.val
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      let w := baseWires side
      (g.op = .and → derivative side (26 + j.val) =
        ((w.getD a false && derivative side b) || (derivative side a && w.getD b false))) ∧
      (g.op = .or → derivative side (26 + j.val) = (derivative side a || derivative side b))) ∧
    (∀ side : Bool, derivative side circuit.output = false) := by
  let _ := gateOpDecEq
  decide

private lemma derivative_gate (side : Bool) (j : ℕ) (g : Gate) (a b : ℕ)
    (hj : circuit.gates[j]? = some g) (hab : g.inputs = [a, b]) :
    (g.op = .and → derivative side (26 + j) =
      ((baseWires side).getD a false && derivative side b ||
        derivative side a && (baseWires side).getD b false)) ∧
    (g.op = .or → derivative side (26 + j) = (derivative side a || derivative side b)) := by
  have hlt : j < circuit.gates.length := by
    by_contra h
    simp [List.getElem?_eq_none (Nat.not_lt.mp h)] at hj
  have hg : gateAt circuit j = g := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have h := derivative_check.2.1 side ⟨j, hlt⟩
  dsimp only at h
  rw [hg, hab] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma valid :
    circuit.size ≤ 67 ∧ PEqualNP.TopForm.IsAO2 26 circuit ∧
      ∀ g ∈ circuit.gates, g.inputs.Nodup := by
  decide

end PEqualNP.Outside.L_meta_99198

open PEqualNP.Outside.L_meta_99198

theorem PEqualNP.Outside.L_meta_99198 :
have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); have x2 : (Fin (13 : ℕ) → Bool) → Fin (13 : ℕ) → Bool := fun (x2 : Fin (13 : ℕ) → Bool) (x3 : Fin (13 : ℕ)) => !(x2 x3 || x2 (x3 + (1 : Fin (13 : ℕ))) || x2 (x3 + (3 : Fin (13 : ℕ))) || x2 (x3 + (9 : Fin (13 : ℕ)))); ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit),   x3.size ≤ (67 : ℕ) ∧     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧       (∀ x4 ∈ x3.gates, x4.inputs.Nodup) ∧         (∀ (x4 x5 : Fin (13 : ℕ)), x1 x4 x5 → x3.eval (List.ofFn fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x4)) (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x5)) x7) = Bool.true) ∧           (∀ (x4 : Fin (13 : ℕ) → Bool), (∀ (x5 : Fin (13 : ℕ)), x4 x5 = Bool.false → ∃ (x7 : Fin (13 : ℕ)), x1 x5 x7 ∧ x2 x4 x7 = Bool.true) → x3.eval (List.ofFn fun (x6 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases x4 (x2 x4) x6) = Bool.false) ∧             ∀ (x4 : Bool),               ∃ (x5 : ℕ → Bool),                 (∀ x6 < (26 : ℕ), x5 x6 = Decidable.decide (x6 = if x4 = Bool.true then (0 : ℕ) else (13 : ℕ))) ∧                   (∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ),                       x3.gates[x6]? = Option.some x7 →                         x7.inputs = [x8, x9] →                           have x12 : List Bool := x3.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if x4 = Bool.true then (13 : ℕ) else (0 : ℕ)));                           (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((26 : ℕ) + x6) = (x12.getD x8 Bool.false && x5 x9 || x5 x8 && x12.getD x9 Bool.false)) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((26 : ℕ) + x6) = (x5 x8 || x5 x9))) ∧                     x5 x3.output = Bool.false := by
  refine ⟨circuit, valid.1, valid.2.1, valid.2.2, accepts, ?_, ?_⟩
  · intro p _
    exact rejects p
  · intro side
    refine ⟨derivative side, ?_, derivative_gate side, derivative_check.2.2 side⟩
    intro i hi
    exact derivative_check.1 side ⟨i, hi⟩
