import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_688_aux

open PEqualNP.SyntacticFold PEqualNP.CircuitLowerBounds

def kept (drop : Nat → Bool) (n : Nat) := (List.range n).filter fun k => !drop k

def ren (n : Nat) (drop : Nat → Bool) (self w : Nat) :=
  if w < n then if drop w then self else (kept drop w).length
  else (kept drop n).length + (w - n)

def remap (n : Nat) (drop : Nat → Bool) (j : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (ren n drop ((kept drop n).length + j))⟩

def output (n : Nat) (drop : Nat → Bool) : Val → Val
  | .const b => .const b
  | .wire u => if u < n ∧ drop u = true then .const false else .wire (ren n drop 0 u)

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem finvals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.range_succ]
    simp [List.map_map, Function.comp_def, ih]

theorem compact (drop f : Nat → Bool) {w n : Nat} (hw : w < n) (hd : drop w = false)
    (tail : List Bool) :
    (((kept drop n).map f) ++ tail).getD (kept drop w).length false = f w := by
  obtain ⟨k, hk⟩ : ∃ k, n = w + 1 + k := ⟨n - (w+1), by omega⟩
  subst n
  simp only [kept, List.range_add (n := w+1), List.range_succ, List.filter_append,
    List.filter_cons, hd, Bool.not_false, List.filter_nil, ite_true,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

def zeros (n : Nat) (drop f : Nat → Bool) :=
  (List.range n).map fun k => if drop k then false else f k

theorem oldInput {w n : Nat} (hw : w < n) (drop f : Nat → Bool) (t : List Bool) :
    (zeros n drop f ++ t).getD w false = if drop w then false else f w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [zeros] using hw),
    List.getElem?_eq_getElem (by simpa [zeros] using hw)]
  simp [zeros]

theorem readWire (n : Nat) (drop f : Nat → Bool) (t : List Bool) (w s : Nat)
    (hs : w < n → drop w = true → (kept drop n).length + t.length ≤ s) :
    (((kept drop n).map f ++ t).getD (ren n drop s w) false) =
      (zeros n drop f ++ t).getD w false := by
  by_cases h : w < n
  · rw [oldInput h]
    cases hd : drop w with
    | false => simpa [ren, h, hd] using compact drop f h hd t
    | true =>
      simp [ren, h, hd, List.getD_eq_getElem?_getD, List.getElem?_eq_none
        (by simpa using hs h hd : ((kept drop n).map f ++ t).length ≤ s)]
  · simp only [ren, ite_eq_right_of_eq_false _ _ (eq_false h), List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [zeros]; omega)]
    simp [zeros]

theorem evaluated (n : Nat) (drop f : Nat → Bool) (gs : List Gate) :
    ∃ t : List Bool, t.length = gs.length ∧
      W (gs.mapIdx (remap n drop)) ((kept drop n).map f) = (kept drop n).map f ++ t ∧
      W gs (zeros n drop f) = zeros n drop f ++ t := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp [W], by simp [W]⟩
  | append_singleton gs g ih =>
    obtain ⟨t, ht, ha, hb⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (zeros n drop f ++ t).getD i false)],
      by simp [ht], ?_, ?_⟩
    · rw [List.mapIdx_append]
      simp only [List.mapIdx_singleton, Nat.zero_add, W_concat, ha, List.append_assoc]
      congr 2
      unfold remap
      simp only [List.map_map]
      congr 1
      apply congrArg g.op.eval
      apply List.map_congr_left
      intro i _
      exact readWire n drop f t i _ (by simp [ht])
    · rw [W_concat, hb, List.append_assoc]

open PEqualNP.SyntacticFold in
theorem recorded_statement :
∀ (N : ℕ) (drop : ℕ → Bool) (F : PEqualNP.SyntacticFold.Folded)
    (x : Fin N → Bool) (j : ℕ),
  let zeroed := List.ofFn (fun k : Fin N => if drop k.val then false else x k)
  let free := ((List.finRange N).filter fun k => !(drop k.val)).map x
  (PEqualNP.SyntacticFold.dropInputs N drop F).eval free j = F.eval zeroed j := by
  intro N drop F x j
  dsimp only
  let f := fun k : Nat => (List.ofFn x).getD k false
  have hf (i : Fin N) : f i.val = x i := by
    simp [f, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]
  have hz : zeros N drop f = List.ofFn (fun k : Fin N => if drop k.val then false else x k) := by
    unfold zeros
    rw [← finvals, List.map_map]
    simp [List.finRange, List.map_ofFn, Function.comp_def, hf]
  have hfree : (kept drop N).map f = ((List.finRange N).filter fun k => !(drop k.val)).map x := by
    unfold kept
    rw [← finvals, List.filter_map, List.map_map]
    simp [Function.comp_def, hf]
  obtain ⟨t, _, ha, hb⟩ := evaluated N drop f F.gates
  rw [← hz, ← hfree]
  change (match (F.outs.map (output N drop)).getD j (.const false) with
    | .const b => b
    | .wire w => (W (F.gates.mapIdx (remap N drop)) _).getD w false) =
    (match F.outs.getD j (.const false) with
    | .const b => b
    | .wire w => (W F.gates _).getD w false)
  rw [show Val.const false = output N drop (.const false) from rfl, List.getD_map]
  change (match output N drop (F.outs.getD j (.const false)) with
    | .const b => b
    | .wire w => (W (F.gates.mapIdx (remap N drop)) _).getD w false) = (match F.outs.getD j (.const false) with
    | .const b => b
    | .wire w => (W F.gates _).getD w false)
  cases h : F.outs.getD j (.const false) with
  | const b => rfl
  | wire w =>
    by_cases hd : w < N ∧ drop w = true
    · rw [output, ite_eq_left hd, hb]
      exact (by simpa only [hd.2, ite_true] using (oldInput hd.1 drop f t).symm)
    · simp only [output, ite_eq_right_of_eq_false _ _ (eq_false hd), ha, hb]
      exact readWire N drop f t w 0 (by tauto)

end PEqualNP.Outside.L_lib_688_aux

theorem PEqualNP.Outside.L_lib_688 :
∀ (N : ℕ) (drop : ℕ → Bool) (F : PEqualNP.SyntacticFold.Folded)
    (x : Fin N → Bool) (j : ℕ),
  let zeroed := List.ofFn (fun k : Fin N => if drop k.val then false else x k)
  let free := ((List.finRange N).filter fun k => !(drop k.val)).map x
  (PEqualNP.SyntacticFold.dropInputs N drop F).eval free j = F.eval zeroed j :=
  PEqualNP.Outside.L_lib_688_aux.recorded_statement
