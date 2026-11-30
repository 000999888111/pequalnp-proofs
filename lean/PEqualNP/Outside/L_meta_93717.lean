import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93717

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Word := BitVec 32768

def inputAt (r : Fin 32768) (i : Fin 15) : Bool := r.val.testBit i.val

def joinHalves {n : Nat} (hi lo : BitVec (2^n)) : BitVec (2^(n+1)) :=
  (hi ++ lo).cast (by rw [Nat.pow_succ, Nat.mul_two])

theorem joinBit {n : Nat} (hi lo : BitVec (2^n)) (r : Nat) :
    (joinHalves hi lo).getLsbD r =
      if r < 2^n then lo.getLsbD r else hi.getLsbD (r - 2^n) := by
  simp only [joinHalves, BitVec.getLsbD_cast, BitVec.getLsbD_append]

def binaryColumn : (n i : Nat) → BitVec (2^n)
  | 0, _ => 0
  | n+1, i =>
      if i < n then
        let old := binaryColumn n i
        joinHalves old old
      else
        joinHalves (BitVec.allOnes (2^n)) 0

theorem binaryColumnBit {n i r : Nat} (hi : i < n) (hr : r < 2^n) :
    (binaryColumn n i).getLsbD r = r.testBit i := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    have half : r - 2^n < 2^n := by rw [Nat.pow_succ, Nat.mul_two] at hr; omega
    by_cases lower : i < n
    · rw [binaryColumn, if_pos lower, joinBit]
      by_cases head : r < 2^n
      · exact (if_pos head).trans (ih lower head)
      · rw [if_neg head, ih lower half]
        have split : 2^n+(r-2^n)=r := by omega
        exact ((congrArg (fun t : Nat => t.testBit i) split).symm.trans
          (Nat.testBit_two_pow_add_gt lower (r-2^n))).symm
    · have eq : i=n := by omega
      subst i
      rw [binaryColumn, if_neg (by omega), joinBit]
      by_cases head : r < 2^n
      · rw [if_pos head, Nat.testBit_lt_two_pow head]
        simp [BitVec.getLsbD]
      · rw [if_neg head, BitVec.getLsbD_allOnes,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt head) hr]
        exact decide_eq_true half

def source (i : Fin 15) : Word := binaryColumn 15 i.val

theorem sourceBit (r : Fin 32768) (i : Fin 15) :
    (source i).getLsbD r.val = inputAt r i :=
  binaryColumnBit i.isLt r.isLt

def inputRow (x : Fin 15 → Bool) : Fin 32768 :=
  let bits := BitVec.ofBoolListLE (List.ofFn x)
  ⟨bits.toNat, by simpa using bits.isLt⟩

theorem rowCorrect (x : Fin 15 → Bool) : inputAt (inputRow x) = x := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD i.val = _
  simp only [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    i.isLt, dif_pos, Option.getD_some]

def observe (r : Fin 32768) (w : Word) : Bool := w.getLsbD r.val

def allBits (xs : List Word) : Word := xs.foldr (· &&& ·) (BitVec.allOnes 32768)
def anyBits (xs : List Word) : Word := xs.foldr (· ||| ·) 0

theorem allBitsCorrect (r : Fin 32768) (xs : List Word) :
    observe r (allBits xs) = (xs.map (observe r)).all id := by
  induction xs with
  | nil =>
    change (BitVec.allOnes 32768).getLsbD r.val = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true r.isLt
  | cons x xs ih =>
    change observe r (x &&& allBits xs) = (observe r x && (xs.map (observe r)).all id)
    exact (BitVec.getLsbD_and).trans (congrArg (fun b => observe r x && b) ih)

theorem anyBitsCorrect (r : Fin 32768) (xs : List Word) :
    observe r (anyBits xs) = (xs.map (observe r)).any id := by
  induction xs with
  | nil => simp [anyBits, observe]
  | cons x xs ih =>
    change observe r (x ||| anyBits xs) = (observe r x || (xs.map (observe r)).any id)
    exact (BitVec.getLsbD_or).trans (congrArg (fun b => observe r x || b) ih)

theorem observedRead (r : Fin 32768) (xs : List Word) (i : ℕ) :
    observe r (xs.getD i 0) = (xs.map (observe r)).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : xs[i]? <;> simp [observe, h]

def packedGate (op : GateOp) (xs : List Word) : Word :=
  match op with
  | .and => allBits xs
  | .or => anyBits xs
  | .not => ~~~(xs.headD 0)
  | _ => 0

theorem gateMatches (r : Fin 32768) (g : Gate) (ws : List Word)
    (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    observe r (packedGate g.op (g.inputs.map (fun i => ws.getD i 0))) =
      g.op.eval (g.inputs.map (fun i => (ws.map (observe r)).getD i false)) := by
  have reads : (g.inputs.map (fun i => ws.getD i 0)).map (observe r) =
      g.inputs.map (fun i => (ws.map (observe r)).getD i false) := by
    rw [List.map_map]
    congr 1
    funext i
    exact observedRead r ws i
  rcases ops with h | h | h
  · rw [h]
    change observe r (allBits _) = _
    rw [allBitsCorrect, reads]
    rfl
  · rw [h]
    change observe r (anyBits _) = _
    rw [anyBitsCorrect, reads]
    rfl
  · rw [h]
    change observe r (~~~((g.inputs.map fun i => ws.getD i 0).headD 0)) = !_
    rw [← reads]
    simp only [List.headD_eq_getD, ← observedRead]
    simp [observe, BitVec.getLsbD_not, r.isLt]

def packedRun : List Gate → List Word → List Word
  | [], ws => ws
  | g :: gs, ws => packedRun gs (ws ++ [packedGate g.op (g.inputs.map (fun i => ws.getD i 0))])

theorem runMatches (r : Fin 32768) (gs : List Gate) (ws : List Word)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    (packedRun gs ws).map (observe r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]) (ws.map (observe r)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [packedRun, List.foldl_cons]
    rw [ih _ (fun g' hg' => ops g' (List.mem_cons_of_mem _ hg'))]
    simp only [List.map_append, List.map_singleton]
    rw [gateMatches r g ws (ops g (by simp))]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [15, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [2, 19]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [6, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [16, 23]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [25, 26]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [27, 28]⟩, ⟨.and, [3, 29]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [31, 32]⟩, ⟨.and, [7, 33]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [10, 35]⟩, ⟨.or, [30, 34]⟩, ⟨.or, [37, 36]⟩, ⟨.or, [24, 38]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [40, 41]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [42, 43]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [44, 45]⟩, ⟨.and, [4, 46]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [48, 49]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [50, 51]⟩, ⟨.and, [8, 52]⟩, ⟨.and, [13, 9]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [54, 55]⟩, ⟨.and, [11, 56]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [13, 58]⟩, ⟨.or, [47, 53]⟩, ⟨.or, [60, 57]⟩, ⟨.or, [61, 59]⟩, ⟨.or, [39, 62]⟩], 63⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem witnessOps : ∀ g ∈ witness.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (witnessFit g hg).1

def packedAt (o : ℕ) : Word := (packedRun witness.gates (List.ofFn source)).getD o 0

theorem packedCorrect (o : ℕ) (r : Fin 32768) :
    observe r (packedAt o) = (witness.wires (List.ofFn (inputAt r))).getD o false := by
  have inputs : (List.ofFn source).map (observe r) = List.ofFn (inputAt r) := by
    rw [List.map_ofFn]
    exact congrArg (fun f : Fin 15 → Bool => List.ofFn f) (funext (fun i => sourceBit r i))
  unfold packedAt Circuit.wires
  rw [observedRead, runMatches r witness.gates _ witnessOps, inputs]

def exp6 : Word := ((source 0 &&& source 1 &&& source 5) ||| (source 0 &&& source 2 &&& source 6) ||| (source 0 &&& source 3 &&& source 7) ||| (source 0 &&& source 4 &&& source 8) ||| (source 1 &&& source 2 &&& source 9) ||| (source 1 &&& source 3 &&& source 10) ||| (source 1 &&& source 4 &&& source 11) ||| (source 2 &&& source 3 &&& source 12) ||| (source 2 &&& source 4 &&& source 13) ||| (source 3 &&& source 4 &&& source 14) ||| (source 5 &&& source 6 &&& source 9) ||| (source 5 &&& source 7 &&& source 10) ||| (source 5 &&& source 8 &&& source 11) ||| (source 6 &&& source 7 &&& source 12) ||| (source 6 &&& source 8 &&& source 13) ||| (source 7 &&& source 8 &&& source 14) ||| (source 9 &&& source 10 &&& source 12) ||| (source 9 &&& source 11 &&& source 13) ||| (source 10 &&& source 11 &&& source 14) ||| (source 12 &&& source 13 &&& source 14))

def exp5 : Word := ((source 0 &&& source 1 &&& source 5) ||| (source 0 &&& source 2 &&& source 6) ||| (source 0 &&& source 3 &&& source 7) ||| (source 1 &&& source 2 &&& source 9) ||| (source 1 &&& source 3 &&& source 10) ||| (source 2 &&& source 3 &&& source 12) ||| (source 5 &&& source 6 &&& source 9) ||| (source 5 &&& source 7 &&& source 10) ||| (source 6 &&& source 7 &&& source 12) ||| (source 9 &&& source 10 &&& source 12))

def tgt6 (x : Fin 15 → Bool) : Bool := ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))

def tgt5 (x : Fin 15 → Bool) : Bool := ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 2 && x 3 && x 12) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 6 && x 7 && x 12) || (x 9 && x 10 && x 12))

set_option maxRecDepth 16000 in
theorem exp6Correct (r : Fin 32768) : observe r exp6 = tgt6 (inputAt r) := by
  simp only [exp6, tgt6, observe, BitVec.getLsbD_and, BitVec.getLsbD_or, sourceBit]

set_option maxRecDepth 16000 in
theorem exp5Correct (r : Fin 32768) : observe r exp5 = tgt5 (inputAt r) := by
  simp only [exp5, tgt5, observe, BitVec.getLsbD_and, BitVec.getLsbD_or, sourceBit]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 60000000 in
theorem match6 : packedAt 63 = exp6 := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 60000000 in
theorem match5 : packedAt 39 = exp5 := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem wiresOk : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 15 + k := by
  have h : (List.range witness.gates.length).all (fun k => match witness.gates[k]? with
    | some g => g.inputs.all (fun a => decide (a < 15 + k)) | none => true) = true := by
    decide +kernel
  intro k g hk a ha
  have hl : k < witness.gates.length := by
    rcases List.getElem?_eq_some_iff.mp hk with ⟨hk', _⟩
    exact hk'
  have := List.all_eq_true.mp h k (List.mem_range.mpr hl)
  rw [hk] at this
  simpa using List.all_eq_true.mp this a ha

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 50 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 15 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))) ∧ (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 2 && x 3 && x 12) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 6 && x 7 && x 12) || (x 9 && x 10 && x 12))) := by
  refine ⟨witness, witnessFit, by decide, wiresOk, 63, 39, ?_, ?_⟩
  · intro x
    have h := packedCorrect 63 (inputRow x)
    rw [match6, exp6Correct, rowCorrect] at h
    exact h.symm
  · intro x
    have h := packedCorrect 39 (inputRow x)
    rw [match5, exp5Correct, rowCorrect] at h
    exact h.symm

end PEqualNP.Outside.L_meta_93717

theorem PEqualNP.Outside.L_meta_93717 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 50 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 15 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))) ∧ (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 2 && x 3 && x 12) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 6 && x 7 && x 12) || (x 9 && x 10 && x 12))) :=
  PEqualNP.Outside.L_meta_93717.main
