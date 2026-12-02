import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_699

open PEqualNP.CircuitLowerBounds

private def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]

private def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl step x

private theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
      change (run gs (step x g)).length = _
      rw [ih]
      simp [step, Nat.add_comm, Nat.add_left_comm]

private theorem run_getD (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (run gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      change (run gs (step x g)).getD w false = _
      have hlt : w < (step x g).length := by simp [step]; omega
      rw [ih _ hlt]
      exact List.getD_append _ _ _ _ hw

private theorem at_gate (gs : List Gate) (x : List Bool) (j : ℕ) (g : Gate)
    (hg : gs[j]? = some g) :
    (run gs x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun w =>
        if w < x.length + j then (run gs x).getD w false else false) := by
  induction j generalizing gs x with
  | zero =>
      cases gs with
      | nil => simp at hg
      | cons g' gs =>
          have he : g' = g := by simpa using hg
          subst g'
          simp only [Nat.add_zero]
          change (run gs (step x g)).getD x.length false =
            g.op.eval (g.inputs.map fun w =>
              if w < x.length then (run (g :: gs) x).getD w false else false)
          rw [run_getD _ _ _ (by simp [step])]
          unfold step
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
          change g.op.eval (g.inputs.map fun w => x.getD w false) = _
          congr 1
          apply List.map_congr_left
          intro w _
          by_cases h : w < x.length
          · rw [ite_eq_left h, run_getD _ _ _ h]
          · rw [ite_eq_right h, List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
  | succ j ih =>
      cases gs with
      | nil => simp at hg
      | cons g' gs =>
          have hnext : gs[j]? = some g := by simpa using hg
          have hlen : (step x g').length + j = x.length + (j + 1) := by
            simp [step, Nat.add_comm, Nat.add_left_comm]
          have hh := ih gs (step x g') hnext
          rw [hlen] at hh
          exact hh

private def oneHot {n : ℕ} (p : Fin n) : List Bool :=
  List.ofFn fun q : Fin n => decide (q = p)

private def support {n : ℕ} (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => (C.wires (oneHot p)).getD w false = true

private theorem mem_support {n : ℕ} (C : Circuit) (w : ℕ) (p : Fin n) :
    p ∈ support C w ↔ (C.wires (oneHot p)).getD w false = true := by
  simp [support]

private theorem mem_read {n : ℕ} (C : Circuit) (w j : ℕ) (p : Fin n) :
    p ∈ (if w < n + j then support C w else ∅) ↔
      (if w < n + j then (C.wires (oneHot p)).getD w false else false) = true := by
  by_cases h : w < n + j <;> simp [h, mem_support]

end PEqualNP.Outside.L_meta_699

theorem PEqualNP.Outside.L_meta_699 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), (∀ r : Fin n, (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (r.val) false = true)) = {r}) ∧ (∀ w : ℕ, n + C.size ≤ w → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (w) false = true)) = ∅) ∧ (∀ (j a b : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.inputs = [a, b] → (g.op = PEqualNP.CircuitLowerBounds.GateOp.or → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j) false = true)) = (if a < n + j then (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (a) false = true)) else ∅) ∪ (if b < n + j then (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (b) false = true)) else ∅)) ∧ (g.op = PEqualNP.CircuitLowerBounds.GateOp.and → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j) false = true)) = (if a < n + j then (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (a) false = true)) else ∅) ∩ (if b < n + j then (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (b) false = true)) else ∅))) := by
  open L_meta_699 PEqualNP.CircuitLowerBounds in
  intro n C
  change (∀ r : Fin n, support C r.val = {r}) ∧
    (∀ w : ℕ, n + C.size ≤ w → support (n := n) C w = ∅) ∧
    (∀ j a b (g : Gate), C.gates[j]? = some g → g.inputs = [a, b] →
      (g.op = GateOp.or → support (n := n) C (n + j) =
        (if a < n + j then support C a else ∅) ∪ (if b < n + j then support C b else ∅)) ∧
      (g.op = GateOp.and → support (n := n) C (n + j) =
        (if a < n + j then support C a else ∅) ∩ (if b < n + j then support C b else ∅)))
  have hlen (p : Fin n) : (oneHot p).length = n := by simp [oneHot]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    ext p
    rw [mem_support, Finset.mem_singleton]
    have hr : r.val < (oneHot p).length := by rw [hlen]; exact r.isLt
    change (run C.gates (oneHot p)).getD r.val false = true ↔ _
    rw [run_getD _ _ _ hr, List.getD_eq_getElem _ _ hr]
    simpa [oneHot] using (eq_comm (a := r) (b := p))
  · intro w hw
    ext p
    rw [mem_support]
    change (run C.gates (oneHot p)).getD w false = true ↔ p ∈ (∅ : Finset (Fin n))
    have h : (run C.gates (oneHot p)).length ≤ w := by
      rw [run_length, hlen]
      exact hw
    rw [List.getD_eq_default _ _ h]
    simp
  · intro j a b g hg hab
    have hgval (p : Fin n) : (C.wires (oneHot p)).getD (n + j) false =
        g.op.eval (g.inputs.map fun w =>
          if w < n + j then (C.wires (oneHot p)).getD w false else false) := by
      have h := at_gate C.gates (oneHot p) j g hg
      rw [hlen] at h
      exact h
    constructor <;> intro hop <;> ext p
    · rw [mem_support, Finset.mem_union, mem_read, mem_read, hgval, hab, hop]
      simp [GateOp.eval, Bool.or_eq_true]
    · rw [mem_support, Finset.mem_inter, mem_read, mem_read, hgval, hab, hop]
      simp [GateOp.eval, Bool.and_eq_true]
