import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.MetaComplexity.Helpers.Support

/-!
# Single-output size of the alternating AND/OR chain

Start at input zero and append one AND and then one OR at each stage.
The upper bound verifies this circuit in the same input order as L-meta-98338.
For the lower bound, fix the other inputs to make the chain copy any chosen
coordinate. The support bound from L-meta-011 then applies to AND/OR/NOT
circuits of fan-in at most two.
-/

namespace PEqualNP.ChainBaseline

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def outputWire (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => n + 2 * j + 1

private def chainGates (n : Nat) : Nat → List Gate
  | 0 => []
  | j + 1 => chainGates n j ++
    [⟨.and, [2 * j + 2, outputWire n j]⟩, ⟨.or, [2 * j + 1, n + 2 * j]⟩]

private def chainCircuit (n j : Nat) : Circuit := ⟨chainGates n j, outputWire n j⟩

private def chainValue (l : List Bool) (j : Nat) : Bool :=
  (List.range j).foldl (fun acc i => l.getD (2 * i + 1) false || (l.getD (2 * i + 2) false && acc))
    (l.getD 0 false)

private theorem gateCount (n j : Nat) : (chainGates n j).length = 2 * j := by
  induction j with
  | zero => simp [chainGates]
  | succ j ih => simp [chainGates, ih, Nat.mul_succ]

private theorem monotone (n j : Nat) : Monotone2 (chainCircuit n j) := by
  induction j with
  | zero => intro g hg; simp [chainCircuit, chainGates] at hg
  | succ j ih =>
    intro g hg
    change g ∈ chainGates n j ++ [_, _] at hg
    rcases List.mem_append.mp hg with old | last
    · exact ih g old
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
      rcases last with rfl | rfl <;> simp

private theorem evaluatesChain (n : Nat) (l : List Bool) (hn : l.length = n) (j : Nat)
    (hj : 2 * j < n) :
    ∃ tail : List Bool, (chainCircuit n j).wires l = l ++ tail ∧ tail.length = 2 * j ∧
      (chainCircuit n j).eval l = chainValue l j := by
  induction j with
  | zero => exact ⟨[], by simp [chainCircuit, chainGates, Circuit.wires], rfl, rfl⟩
  | succ j ih =>
    obtain ⟨tail, hwire, hlen, hfold⟩ := ih (by omega)
    let w := (chainCircuit n j).wires l
    let a := l.getD (2 * j + 2) false && chainValue l j
    let o := l.getD (2 * j + 1) false || a
    have hwl : w.length = n + 2 * j := by simp [w,hwire,hn,hlen]
    have hb : w.getD (2 * j + 2) false = l.getD (2 * j + 2) false := by
      change ((chainCircuit n j).wires l).getD _ _ = _
      rw [hwire, List.getD_append _ _ _ _ (by omega)]
    have hp : w.getD (outputWire n j) false = chainValue l j := hfold
    have ha : (w ++ [a]).getD (2 * j + 1) false = l.getD (2 * j + 1) false := by
      rw [List.getD_append _ _ _ _ (by omega)]
      change ((chainCircuit n j).wires l).getD _ _ = _
      rw [hwire, List.getD_append _ _ _ _ (by omega)]
    have ht : (w ++ [a]).getD (n + 2 * j) false = a := by
      rw [← hwl, List.getD_append_right _ _ _ _ (by omega)]
      simp
    have step : (chainCircuit n (j + 1)).wires l = (w ++ [a]) ++ [o] := by
      change ((chainGates n j ++ [_,_]).foldl _ l) = _
      rw [List.foldl_append]
      change (w ++ [GateOp.and.eval ([2 * j + 2, outputWire n j].map fun i => w.getD i false)] ++
        [GateOp.or.eval ([2 * j + 1, n + 2 * j].map fun i =>
          (w ++ [GateOp.and.eval ([2 * j + 2, outputWire n j].map fun i => w.getD i false)]).getD i false)]) = _
      have land : GateOp.and.eval ([2 * j + 2, outputWire n j].map fun i => w.getD i false) = a := by
        simp only [List.map_cons, List.map_nil, hb, hp]
        simp [GateOp.eval, a]
      rw [land]
      have lor : GateOp.or.eval ([2 * j + 1, n + 2 * j].map fun i => (w ++ [a]).getD i false) = o := by
        simp only [List.map_cons, List.map_nil, ha, ht]
        simp [GateOp.eval, o]
      rw [lor]
    refine ⟨tail ++ [a,o], ?_, ?_, ?_⟩
    · simp [step,w,hwire,List.append_assoc]
    · simp [hlen,Nat.mul_succ]
    · change ((chainCircuit n (j + 1)).wires l).getD (n + 2 * j + 1) false = chainValue l (j + 1)
      rw [step, List.getD_append_right _ _ _ _ (by simp [hwl])]
      simp [hwl, o, a, chainValue, List.range_succ, List.foldl_append]

theorem upper (m : Nat) :
    let F : List Bool → Bool := fun l => (List.range m).foldl
      (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false)
    ∃ C : Circuit, Monotone2 C ∧ C.size = 2 * m ∧
      ∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x) := by
  refine ⟨chainCircuit (2 * m + 1) m, monotone _ _, gateCount _ _, ?_⟩
  intro x
  obtain ⟨_, _, _, hf⟩ := evaluatesChain (2 * m + 1) (List.ofFn x) (by simp) m (by omega)
  exact hf

private def valueOnInputs (m : Nat) (f : Nat → Bool) : Bool :=
  (List.range m).foldl (fun acc j => f (2 * j + 1) || (f (2 * j + 2) && acc)) (f 0)

private theorem valueOnInputs_succ (m : Nat) (f : Nat → Bool) :
    valueOnInputs (m + 1) f = (f (2 * m + 1) || (f (2 * m + 2) && valueOnInputs m f)) := by
  simp [valueOnInputs, List.range_succ, List.foldl_append]

private theorem valueOnInputs_congr {m : Nat} {f g : Nat → Bool} (h : ∀ j, j ≤ 2 * m → f j = g j) :
    valueOnInputs m f = valueOnInputs m g := by
  induction m with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    rw [valueOnInputs_succ, valueOnInputs_succ, h (2 * m + 1) (by omega), h (2 * m + 2) (by omega)]
    rw [ih (fun j hj => h j (by omega))]

private theorem valueOnTrueInputs (m : Nat) : valueOnInputs m (fun _ => true) = true := by
  cases m with
  | zero => rfl
  | succ m => simp [valueOnInputs_succ]

/-- Sensitize a coordinate by passing the previous output through every later stage. -/
private theorem copyCoordinate (m i : Nat) (hi : i ≤ 2 * m) :
    ∃ x : Nat → Bool, ∀ b : Bool, valueOnInputs m (Function.update x i b) = b := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨fun _ => false, fun b => by simp [valueOnInputs]⟩
  | succ m ih =>
    by_cases small : i ≤ 2 * m
    · obtain ⟨x, hx⟩ := ih small
      let y : Nat → Bool := fun j => if j ≤ 2 * m then x j else decide (j = 2 * m + 2)
      refine ⟨y, fun b => ?_⟩
      have oldEval : valueOnInputs m (Function.update y i b) = valueOnInputs m (Function.update x i b) := by
        apply valueOnInputs_congr
        intro j hj
        by_cases e : j = i
        · simp [e]
        · simp [Function.update_of_ne e, y, hj]
      rw [valueOnInputs_succ, oldEval, hx]
      have a : 2 * m + 1 ≠ i := by omega
      have c : 2 * m + 2 ≠ i := by omega
      simp [Function.update_of_ne a, Function.update_of_ne c, y]
    · have which : i = 2 * m + 1 ∨ i = 2 * m + 2 := by omega
      rcases which with rfl | rfl
      · refine ⟨fun _ => false, fun b => ?_⟩
        simp [valueOnInputs_succ]
      · let y : Nat → Bool := fun j => decide (j ≤ 2 * m)
        refine ⟨y, fun b => ?_⟩
        have oldEval : valueOnInputs m (Function.update y (2 * m + 2) b) = true := by
          rw [← valueOnTrueInputs m]
          apply valueOnInputs_congr
          intro j hj
          have ne : j ≠ 2 * m + 2 := by omega
          simp [Function.update_of_ne ne, y, hj]
        simp [valueOnInputs_succ, oldEval, y]

private theorem valueOnFiniteInputs (m : Nat) (u : Nat → Bool) :
    valueOnInputs m (fun j => (List.ofFn (fun k : Fin (2 * m + 1) => u k.val)).getD j false) =
        valueOnInputs m u := by
  apply valueOnInputs_congr
  intro j hj
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]

theorem lower : ∀ m : Nat,
    let F : List Bool → Bool := fun l => (List.range m).foldl
      (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false)
    ∀ s : Nat, PEqualNP.MetaComplexity.HasCircuitSize (2 * m + 1) (fun x => F (List.ofFn x)) s →
      2 * m ≤ s := by
  intro m F s hc
  have hdep : ∀ i : Fin (2 * m + 1), ∃ x : Fin (2 * m + 1) → Bool,
      F (List.ofFn (Function.update x i (!x i))) ≠ F (List.ofFn x) := by
    intro i
    obtain ⟨u, hu⟩ := copyCoordinate m i.val (by omega)
    let x : Fin (2 * m + 1) → Bool := fun k => Function.update u i.val false k.val
    refine ⟨x, ?_⟩
    have eqx : Function.update x i (!x i) =
        fun k : Fin (2 * m + 1) => Function.update u i.val true k.val := by
      funext k
      by_cases e : k = i
      · subst k; simp [x]
      · have ne : k.val ≠ i.val := fun eq => e (Fin.ext eq)
        simp [Function.update_of_ne e, Function.update_of_ne ne, x]
    rw [eqx]
    change valueOnInputs m (fun j => (List.ofFn (fun k : Fin (2 * m + 1) =>
        Function.update u i.val true k.val)).getD j false) ≠
      valueOnInputs m (fun j => (List.ofFn (fun k : Fin (2 * m + 1) =>
        Function.update u i.val false k.val)).getD j false)
    rw [valueOnFiniteInputs, valueOnFiniteInputs, hu, hu]
    decide
  have h := PEqualNP.MetaComplexity.Helpers.dep_lower _ _ hdep _ hc
  omega

end PEqualNP.ChainBaseline

theorem PEqualNP.MetaComplexity.L107371 :
  ∀ m : Nat,
    let F : List Bool → Bool := fun l =>
      (List.range m).foldl
        (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc))
        (l.getD 0 false)
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size = 2 * m ∧
      ∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧
    (∀ s : Nat, PEqualNP.MetaComplexity.HasCircuitSize (2 * m + 1)
      (fun x => F (List.ofFn x)) s → 2 * m ≤ s) := by
  intro m
  exact ⟨PEqualNP.ChainBaseline.upper m, PEqualNP.ChainBaseline.lower m⟩
