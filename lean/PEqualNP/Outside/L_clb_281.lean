import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_281_aux

open PEqualNP.CircuitLowerBounds

/-- The four flags for edge `i` encode the clauses forbidding assignments 00, 01, 10, 11. -/
def blocked (flags : List Bool) (i : ℕ) (a b : Bool) : Bool :=
  flags.getD (4 * i + 2 * a.toNat + b.toNat) false

/-- A satisfying assignment to the vertices of the first `m` edges. -/
def Satisfiable (m : ℕ) (flags : List Bool) : Prop :=
  ∃ x : ℕ → Bool, ∀ i < m, blocked flags i (x i) (x (i + 1)) = false

private def reaches (flags : List Bool) (i : ℕ) (b : Bool) : Prop :=
  ∃ x : ℕ → Bool, x i = b ∧ ∀ j < i, blocked flags j (x j) (x (j + 1)) = false

private def impossible (flags : List Bool) : ℕ → Bool → Bool
  | 0, _ => false
  | i + 1, b =>
    (impossible flags i false || blocked flags i false b) &&
      (impossible flags i true || blocked flags i true b)

private theorem reaches_step (flags : List Bool) (i : ℕ) (b : Bool) :
    reaches flags (i + 1) b ↔
      ∃ a : Bool, reaches flags i a ∧ blocked flags i a b = false := by
  constructor
  · rintro ⟨x, hb, hx⟩
    refine ⟨x i, ⟨x, rfl, fun j hj => hx j (by omega)⟩, ?_⟩
    simpa [hb] using hx i (by omega)
  · rintro ⟨a, ⟨x, ha, hx⟩, hab⟩
    refine ⟨Function.update x (i + 1) b, by simp, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · simpa [Function.update_of_ne (show j ≠ i + 1 by omega),
        Function.update_of_ne (show j + 1 ≠ i + 1 by omega)] using hx j hlt
    · subst j
      simpa [Function.update_of_ne (show i ≠ i + 1 by omega), ha] using hab

private theorem impossible_correct (flags : List Bool) (i : ℕ) (b : Bool) :
    impossible flags i b = false ↔ reaches flags i b := by
  induction i generalizing b with
  | zero =>
    simp [impossible, reaches]
    exact ⟨fun _ => b, rfl⟩
  | succ i ih =>
    rw [reaches_step]
    simp only [impossible, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ih, Bool.exists_bool]

private theorem sat_iff_reaches (flags : List Bool) (m : ℕ) :
    Satisfiable m flags ↔ ∃ b : Bool, reaches flags m b := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x m, x, rfl, hx⟩
  · rintro ⟨_, x, _, hx⟩
    exact ⟨x, hx⟩

private def read (w : List Bool) (i : ℕ) : Bool := w.getD i false

private def perform (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (read w))]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl perform w

private theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (perform w g) := rfl

private theorem run_nil (w : List Bool) : run [] w = w := rfl

private theorem run_append (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := List.foldl_append ..

private theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    rw [run_cons, ih]
    simp [perform]
    omega

private theorem run_read (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    read (run gs w) i = read w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ (by simpa [perform] using Nat.lt_succ_of_lt hi)]
    exact List.getD_append _ _ _ _ hi

private def andGate (i j : ℕ) : Gate := ⟨.and, [i, j]⟩
private def orGate (i j : ℕ) : Gate := ⟨.or, [i, j]⟩
private def notGate (i : ℕ) : Gate := ⟨.not, [i]⟩

private theorem perform_and (w : List Bool) (i j : ℕ) :
    perform w (andGate i j) = w ++ [read w i && read w j] := by
  simp [perform, andGate, GateOp.eval]

private theorem perform_or (w : List Bool) (i j : ℕ) :
    perform w (orGate i j) = w ++ [read w i || read w j] := by
  simp [perform, orGate, GateOp.eval]

private theorem perform_not (w : List Bool) (i : ℕ) :
    perform w (notGate i) = w ++ [!read w i] := rfl

private theorem read_append_lt (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    read (w ++ t) i = read w i := List.getD_append _ _ _ _ hi

private theorem read_append_ge (w t : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    read (w ++ t) i = read t (i - w.length) := List.getD_append_right _ _ _ _ hi

private theorem read_cons_zero (v : Bool) (w : List Bool) :
    read (v :: w) 0 = v := rfl

private theorem read_cons_succ (v : Bool) (w : List Bool) (i : ℕ) :
    read (v :: w) (i + 1) = read w i := List.getD_cons_succ

private def stage (next left right edge : ℕ) : List Gate :=
  [orGate left edge, orGate right (edge + 2), orGate left (edge + 1),
    orGate right (edge + 3), andGate next (next + 1), andGate (next + 2) (next + 3)]

private def finish (next left right edge : ℕ) : List Gate :=
  [andGate edge (edge + 1), andGate (edge + 2) (edge + 3), orGate left next,
    orGate right (next + 1), andGate (next + 2) (next + 3), notGate (next + 4)]

private theorem run_stage (w : List Bool) (l r e : ℕ)
    (hl : l < w.length) (hr : r < w.length) (he : e + 3 < w.length) :
    run (stage w.length l r e) w =
      let a := read w l || read w e
      let b := read w r || read w (e + 2)
      let c := read w l || read w (e + 1)
      let d := read w r || read w (e + 3)
      w ++ [a, b, c, d, a && b, c && d] := by
  simp (disch := omega) only [stage, run_cons, run_nil, perform_and, perform_or,
    List.append_assoc, List.cons_append, List.nil_append, read_append_lt, read_append_ge,
    Nat.sub_self, Nat.add_sub_cancel_left, read_cons_zero, read_cons_succ]

private theorem run_finish (w : List Bool) (l r e : ℕ)
    (hl : l < w.length) (hr : r < w.length) (he : e + 3 < w.length) :
    run (finish w.length l r e) w =
      let a := read w e && read w (e + 1)
      let b := read w (e + 2) && read w (e + 3)
      let c := read w l || a
      let d := read w r || b
      w ++ [a, b, c, d, c && d, !(c && d)] := by
  simp (disch := omega) only [finish, run_cons, run_nil, perform_and, perform_or, perform_not,
    List.append_assoc, List.cons_append, List.nil_append, read_append_lt, read_append_ge,
    Nat.sub_self, Nat.add_sub_cancel_left, read_cons_zero, read_cons_succ]

private def stateWire (n k : ℕ) (b : Bool) : ℕ := n + 6 * k + b.toNat

private def prefixGates (n : ℕ) : ℕ → List Gate
  | 0 => [andGate 0 2, andGate 1 3]
  | k + 1 => prefixGates n k ++ stage (stateWire n k true + 1)
      (stateWire n k false) (stateWire n k true) (4 * (k + 1))

private theorem prefix_length (n k : ℕ) : (prefixGates n k).length = 6 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixGates, stage, ih]; omega

private theorem prefix_reads (flags : List Bool) (k : ℕ) (b : Bool)
    (h : 4 * (k + 1) ≤ flags.length) :
    read (run (prefixGates flags.length k) flags) (stateWire flags.length k b) =
      impossible flags (k + 1) b := by
  induction k generalizing b with
  | zero =>
    cases b <;>
      (simp (disch := omega) only [prefixGates, run_cons, run_nil, perform_and, stateWire,
        List.append_assoc, List.cons_append, List.nil_append, read_append_lt, read_append_ge,
        impossible, Bool.false_or, Bool.toNat, Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel_left];
       rfl)
  | succ k ih =>
    let n := flags.length
    let l := stateWire n k false
    let r := stateWire n k true
    let e := 4 * (k + 1)
    let w := run (prefixGates n k) flags
    have hw : w.length = n + (6 * k + 2) := by simp [w, n, run_length, prefix_length]
    have hl : l < w.length := by simp [l, stateWire, hw]
    have hr : r < w.length := by simp [r, stateWire, hw]; omega
    have he : e + 3 < w.length := by dsimp [e, n] at *; omega
    have hnext : stateWire n k true + 1 = w.length := by simp [stateWire, hw]; omega
    have hv (j : ℕ) (hj : j < n) : read w j = read flags j := run_read _ _ _ hj
    have hsmall : 4 * (k + 1) ≤ flags.length := by omega
    have hleft : read w l = impossible flags (k + 1) false := ih false hsmall
    have hright : read w r = impossible flags (k + 1) true := ih true hsmall
    have hpos : w.length ≤ stateWire n (k + 1) b := by simp [stateWire, hw]; omega
    have hindex : stateWire n (k + 1) b - w.length = 4 + b.toNat := by
      simp [stateWire, hw]; omega
    have hflag : e + 3 < n := by dsimp [e, n]; omega
    change read (run (prefixGates n k ++ stage (stateWire n k true + 1) l r e) flags)
      (stateWire n (k + 1) b) = _
    rw [run_append, hnext, run_stage w l r e hl hr he, read_append_ge _ _ _ hpos, hindex]
    cases b <;>
      (simp (disch := omega) only [Bool.toNat, hleft, hright, hv]; rfl)

private def satisfiesBasis (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem basis_append (gs hs : List Gate) (hg : satisfiesBasis gs) (hh : satisfiesBasis hs) :
    satisfiesBasis (gs ++ hs) := by
  intro g h
  exact (List.mem_append.mp h).elim (hg g) (hh g)

private theorem basis_prefix (n k : ℕ) : satisfiesBasis (prefixGates n k) := by
  induction k with
  | zero => simp [prefixGates, satisfiesBasis, andGate]
  | succ k ih =>
    apply basis_append _ _ ih
    simp [stage, satisfiesBasis, andGate, orGate]

private def factoredCircuit (n k : ℕ) : Circuit :=
  let next := stateWire n k true + 1
  ⟨prefixGates n k ++ finish next (stateWire n k false) (stateWire n k true) (4 * (k + 1)), next + 5⟩

-- At the final edge, an old state fails only if the earlier segment fails or both continuations fail.
private theorem factored_end : ∀ l r a b c d : Bool,
    (!((l || a && b) && (r || c && d))) = true ↔
      ((l || a) && (r || c)) = false ∨ ((l || b) && (r || d)) = false := by decide

private theorem factored_correct (k : ℕ) (flags : List Bool) (h : flags.length = 4 * (k + 2)) :
    (factoredCircuit (4 * (k + 2)) k).eval flags = true ↔ Satisfiable (k + 2) flags := by
  rw [← h]
  let n := flags.length
  let l := stateWire n k false
  let r := stateWire n k true
  let e := 4 * (k + 1)
  let w := run (prefixGates n k) flags
  have hw : w.length = n + (6 * k + 2) := by simp [w, n, run_length, prefix_length]
  have hl : l < w.length := by simp [l, stateWire, hw]
  have hr : r < w.length := by simp [r, stateWire, hw]; omega
  have he : e + 3 < w.length := by dsimp [e, n] at *; omega
  have hnext : stateWire n k true + 1 = w.length := by simp [stateWire, hw]; omega
  have hv (j : ℕ) (hj : j < n) : read w j = read flags j := run_read _ _ _ hj
  have hleft : read w l = impossible flags (k + 1) false := prefix_reads _ _ _ (by omega)
  have hright : read w r = impossible flags (k + 1) true := prefix_reads _ _ _ (by omega)
  have hflag : e + 3 < n := by dsimp [e, n]; omega
  change read (run (prefixGates n k ++ finish (stateWire n k true + 1) l r e) flags)
    (stateWire n k true + 1 + 5) = true ↔ _
  rw [run_append, hnext, run_finish w l r e hl hr he, read_append_ge _ _ _ (by omega)]
  rw [show w.length + 5 - w.length = 5 by omega, sat_iff_reaches]
  simp (disch := omega) only [read_cons_succ, read_cons_zero, hleft, hright, hv]
  rw [Bool.exists_bool, ← impossible_correct, ← impossible_correct]
  exact factored_end (impossible flags (k + 1) false) (impossible flags (k + 1) true)
    (read flags e) (read flags (e + 1)) (read flags (e + 2)) (read flags (e + 3))

private theorem satisfiable_iff_fin (m : ℕ) (flags : List Bool) :
    Satisfiable m flags ↔
      ∃ a : Fin (m + 1) → Bool, ∀ i : Fin m,
        flags.getD (4 * i.val + 2 * (a i.castSucc).toNat + (a i.succ).toNat) false = false := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i => a i.val, fun i => ha i.val i.isLt⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => if hi : i < m + 1 then a ⟨i, hi⟩ else false, ?_⟩
    intro i hi
    have hfirst : i < m + 1 := by omega
    have hnext : i + 1 < m + 1 := Nat.succ_lt_succ hi
    simpa only [blocked, dite_eq_left hfirst, dite_eq_left hnext, Fin.castSucc_mk, Fin.succ_mk]
      using ha ⟨i, hi⟩

end PEqualNP.Outside.L_clb_281_aux

open PEqualNP.Outside.L_clb_281_aux

theorem PEqualNP.Outside.L_clb_281 : (
  ∀ m : ℕ, 2 ≤ m →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6*m-4 ∧
      ∀ x : Fin (4*m) → Bool, (C.eval (List.ofFn x) = true ↔
        ∃ a : Fin (m+1) → Bool, ∀ i : Fin m,
          (List.ofFn x).getD (4*i.val + 2*(a i.castSucc).toNat + (a i.succ).toNat) false = false)
) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let n := 4 * (k + 2)
  let circuit := factoredCircuit n k
  refine ⟨circuit, ?_, ?_, ?_⟩
  · change satisfiesBasis (factoredCircuit n k).gates
    apply basis_append _ _ (basis_prefix n k)
    simp [finish, satisfiesBasis, andGate, orGate, notGate]
  · simp [circuit, factoredCircuit, PEqualNP.CircuitLowerBounds.Circuit.size, prefix_length,
      finish]; omega
  · intro x
    exact (factored_correct k (List.ofFn x) List.length_ofFn).trans
      (satisfiable_iff_fin (k + 2) (List.ofFn x))
