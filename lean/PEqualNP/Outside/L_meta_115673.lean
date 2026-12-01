import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115673_aux

private def mask64 : ℕ := 18446744073709551615
private def base0 : ℕ := 12297829382473034410
private def base1 : ℕ := 14757395258967641292
private def base2 : ℕ := 17361641481138401520
private def base3 : ℕ := 18374966859414961920
private def base4 : ℕ := 18446462603027742720
private def base5 : ℕ := 18446744069414584320

private def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

private def packHi (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) : ℕ :=
  (if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) + (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0) + (if c6 then 64 else 0) + (if c7 then 128 else 0) + (if c8 then 256 else 0)

private theorem packHi_lt : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    packHi c0 c1 c2 c3 c4 c5 c6 c7 c8 < 512 := by
  decide +kernel

private theorem mask64_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), mask64.testBit (pack6 b0 b1 b2 b3 b4 b5) = true := by decide
private theorem base0_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base0.testBit (pack6 b0 b1 b2 b3 b4 b5) = b0 := by decide
private theorem base1_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base1.testBit (pack6 b0 b1 b2 b3 b4 b5) = b1 := by decide
private theorem base2_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base2.testBit (pack6 b0 b1 b2 b3 b4 b5) = b2 := by decide
private theorem base3_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base3.testBit (pack6 b0 b1 b2 b3 b4 b5) = b3 := by decide
private theorem base4_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base4.testBit (pack6 b0 b1 b2 b3 b4 b5) = b4 := by decide
private theorem base5_bit : ∀ (b0 b1 b2 b3 b4 b5 : Bool), base5.testBit (pack6 b0 b1 b2 b3 b4 b5) = b5 := by decide

private theorem packHi_bit0 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 0 = c0 := by
  decide +kernel
private theorem packHi_bit1 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 1 = c1 := by
  decide +kernel
private theorem packHi_bit2 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 2 = c2 := by
  decide +kernel
private theorem packHi_bit3 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 3 = c3 := by
  decide +kernel
private theorem packHi_bit4 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 4 = c4 := by
  decide +kernel
private theorem packHi_bit5 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 5 = c5 := by
  decide +kernel
private theorem packHi_bit6 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 6 = c6 := by
  decide +kernel
private theorem packHi_bit7 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 7 = c7 := by
  decide +kernel
private theorem packHi_bit8 : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool),
    (packHi c0 c1 c2 c3 c4 c5 c6 c7 c8).testBit 8 = c8 := by
  decide +kernel

private def chunkInputs (q : ℕ) : List ℕ :=
  [base0, base1, base2, base3, base4, base5, (if q.testBit 0 then mask64 else 0), (if q.testBit 1 then mask64 else 0), (if q.testBit 2 then mask64 else 0), (if q.testBit 3 then mask64 else 0), (if q.testBit 4 then mask64 else 0), (if q.testBit 5 then mask64 else 0), (if q.testBit 6 then mask64 else 0), (if q.testBit 7 then mask64 else 0), (if q.testBit 8 then mask64 else 0)]

private def targetWord (q : ℕ) : ℕ :=
  let ws := chunkInputs q
  let w0 := ws.getD 0 0
  let w1 := ws.getD 1 0
  let w2 := ws.getD 2 0
  let w3 := ws.getD 3 0
  let w4 := ws.getD 4 0
  let w5 := ws.getD 5 0
  let w6 := ws.getD 6 0
  let w7 := ws.getD 7 0
  let w8 := ws.getD 8 0
  let w9 := ws.getD 9 0
  let w10 := ws.getD 10 0
  let w11 := ws.getD 11 0
  let w12 := ws.getD 12 0
  let w13 := ws.getD 13 0
  let w14 := ws.getD 14 0
  (w0 &&& w4 &&& w5 &&& w9 &&& w12 &&& w14) ||| (w0 &&& w3 &&& w5 &&& w9 &&& w13 &&& w14) ||| (w0 &&& w4 &&& w5 &&& w10 &&& w12 &&& w13) ||| (w0 &&& w2 &&& w5 &&& w10 &&& w13 &&& w14) ||| (w0 &&& w3 &&& w5 &&& w11 &&& w12 &&& w13) ||| (w0 &&& w2 &&& w5 &&& w11 &&& w12 &&& w14) ||| (w0 &&& w4 &&& w6 &&& w9 &&& w10 &&& w14) ||| (w0 &&& w3 &&& w6 &&& w9 &&& w11 &&& w14) ||| (w0 &&& w4 &&& w6 &&& w10 &&& w11 &&& w12) ||| (w0 &&& w1 &&& w6 &&& w11 &&& w12 &&& w14) ||| (w0 &&& w3 &&& w6 &&& w10 &&& w11 &&& w13) ||| (w0 &&& w1 &&& w6 &&& w10 &&& w13 &&& w14) ||| (w0 &&& w4 &&& w7 &&& w9 &&& w10 &&& w13) ||| (w0 &&& w2 &&& w7 &&& w10 &&& w11 &&& w13) ||| (w0 &&& w4 &&& w7 &&& w9 &&& w11 &&& w12) ||| (w0 &&& w1 &&& w7 &&& w11 &&& w12 &&& w13) ||| (w0 &&& w2 &&& w7 &&& w9 &&& w11 &&& w14) ||| (w0 &&& w1 &&& w7 &&& w9 &&& w13 &&& w14) ||| (w0 &&& w3 &&& w8 &&& w9 &&& w11 &&& w12) ||| (w0 &&& w2 &&& w8 &&& w10 &&& w11 &&& w12) ||| (w0 &&& w3 &&& w8 &&& w9 &&& w10 &&& w13) ||| (w0 &&& w1 &&& w8 &&& w10 &&& w12 &&& w13) ||| (w0 &&& w2 &&& w8 &&& w9 &&& w10 &&& w14) ||| (w0 &&& w1 &&& w8 &&& w9 &&& w12 &&& w14) ||| (w1 &&& w4 &&& w5 &&& w6 &&& w12 &&& w14) ||| (w1 &&& w3 &&& w5 &&& w6 &&& w13 &&& w14) ||| (w1 &&& w4 &&& w5 &&& w7 &&& w12 &&& w13) ||| (w1 &&& w2 &&& w5 &&& w7 &&& w13 &&& w14) ||| (w1 &&& w3 &&& w5 &&& w8 &&& w12 &&& w13) ||| (w1 &&& w2 &&& w5 &&& w8 &&& w12 &&& w14) ||| (w1 &&& w4 &&& w6 &&& w7 &&& w9 &&& w14) ||| (w1 &&& w3 &&& w6 &&& w8 &&& w9 &&& w14) ||| (w1 &&& w4 &&& w7 &&& w8 &&& w9 &&& w12) ||| (w1 &&& w3 &&& w7 &&& w8 &&& w9 &&& w13) ||| (w1 &&& w4 &&& w6 &&& w7 &&& w10 &&& w13) ||| (w1 &&& w2 &&& w7 &&& w8 &&& w10 &&& w13) ||| (w1 &&& w4 &&& w6 &&& w8 &&& w10 &&& w12) ||| (w1 &&& w2 &&& w6 &&& w8 &&& w10 &&& w14) ||| (w1 &&& w3 &&& w6 &&& w8 &&& w11 &&& w12) ||| (w1 &&& w2 &&& w7 &&& w8 &&& w11 &&& w12) ||| (w1 &&& w3 &&& w6 &&& w7 &&& w11 &&& w13) ||| (w1 &&& w2 &&& w6 &&& w7 &&& w11 &&& w14) ||| (w2 &&& w4 &&& w5 &&& w6 &&& w10 &&& w14) ||| (w2 &&& w3 &&& w5 &&& w6 &&& w11 &&& w14) ||| (w2 &&& w4 &&& w6 &&& w7 &&& w10 &&& w11) ||| (w2 &&& w3 &&& w6 &&& w8 &&& w10 &&& w11) ||| (w2 &&& w4 &&& w5 &&& w7 &&& w9 &&& w14) ||| (w2 &&& w3 &&& w5 &&& w8 &&& w9 &&& w14) ||| (w2 &&& w4 &&& w7 &&& w8 &&& w9 &&& w10) ||| (w2 &&& w3 &&& w7 &&& w8 &&& w9 &&& w11) ||| (w2 &&& w4 &&& w5 &&& w7 &&& w11 &&& w12) ||| (w2 &&& w4 &&& w5 &&& w8 &&& w10 &&& w12) ||| (w2 &&& w3 &&& w5 &&& w8 &&& w10 &&& w13) ||| (w2 &&& w3 &&& w5 &&& w7 &&& w11 &&& w13) ||| (w3 &&& w4 &&& w5 &&& w7 &&& w9 &&& w13) ||| (w3 &&& w4 &&& w6 &&& w7 &&& w9 &&& w11) ||| (w3 &&& w4 &&& w5 &&& w6 &&& w10 &&& w13) ||| (w3 &&& w4 &&& w6 &&& w8 &&& w9 &&& w10) ||| (w3 &&& w4 &&& w5 &&& w6 &&& w11 &&& w12) ||| (w3 &&& w4 &&& w5 &&& w8 &&& w9 &&& w12)

private def gateOp64 : PEqualNP.CircuitLowerBounds.GateOp → List ℕ → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.and, l => l.foldl (fun a b => a &&& b) mask64
  | PEqualNP.CircuitLowerBounds.GateOp.or, l => l.foldl (fun a b => a ||| b) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not, l => (l.headD 0) ^^^ mask64
  | _, _ => 0

private def evalWires64 (gs : List PEqualNP.CircuitLowerBounds.Gate) (ws : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [gateOp64 g.op (g.inputs.map fun i => w.getD i 0)]) ws

private theorem foldl_land_testBit (r : ℕ) (l : List ℕ) (acc : ℕ) :
    (l.foldl (fun a b => a &&& b) acc).testBit r = ((acc.testBit r) && (l.all fun w => w.testBit r)) := by
  induction l generalizing acc with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons, List.all_cons, ih]
    rw [Nat.testBit_and]
    exact Bool.and_assoc _ _ _

private theorem foldl_lor_testBit (r : ℕ) (l : List ℕ) (acc : ℕ) :
    (l.foldl (fun a b => a ||| b) acc).testBit r = ((acc.testBit r) || (l.any fun w => w.testBit r)) := by
  induction l generalizing acc with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    rw [Nat.testBit_or]
    exact Bool.or_assoc _ _ _

private theorem gateOp64_sound (r : ℕ) (hm : mask64.testBit r = true)
    (op : PEqualNP.CircuitLowerBounds.GateOp)
    (hop : op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (l : List ℕ) :
    (gateOp64 op l).testBit r = PEqualNP.CircuitLowerBounds.GateOp.eval op (l.map fun w => w.testBit r) := by
  rcases hop with rfl | rfl | rfl
  · simp only [gateOp64, PEqualNP.CircuitLowerBounds.GateOp.eval, List.all_map, foldl_land_testBit, hm, Bool.true_and]; rfl
  · simp only [gateOp64, PEqualNP.CircuitLowerBounds.GateOp.eval, List.any_map, foldl_lor_testBit, Nat.zero_testBit, Bool.false_or]; rfl
  · cases l with
    | nil => simp [gateOp64, PEqualNP.CircuitLowerBounds.GateOp.eval, hm]
    | cons h t =>
      simp only [gateOp64, PEqualNP.CircuitLowerBounds.GateOp.eval, List.headD_cons, List.map_cons, Nat.testBit_xor, hm]
      cases h.testBit r <;> rfl

private theorem map_getD_testBit (r : ℕ) (ws : List ℕ) (i : ℕ) :
    (ws.getD i 0).testBit r = (ws.map fun w => w.testBit r).getD i false := by
  unfold List.getD; rw [List.getElem?_map]; cases ws[i]? <;> simp [Nat.zero_testBit]

private theorem evalWires64_foldl (r : ℕ) (hm : mask64.testBit r = true)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (ws : List ℕ) :
    (evalWires64 gs ws).map (fun w => w.testBit r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map fun w => w.testBit r) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g t ih =>
    have hg := hgs g (by simp)
    have ht : ∀ g' ∈ t, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) :=
      fun g' hg' => hgs g' (by simp [hg'])
    have hstep :
        (ws ++ [gateOp64 g.op (g.inputs.map fun i => ws.getD i 0)]).map (fun w => w.testBit r) =
          (ws.map fun w => w.testBit r) ++ [g.op.eval (g.inputs.map fun i => (ws.map fun w => w.testBit r).getD i false)] := by
      simp only [List.map_append, List.map_singleton, gateOp64_sound r hm g.op hg, List.map_map, Function.comp_def, map_getD_testBit]
    change (evalWires64 t (ws ++ [gateOp64 g.op (g.inputs.map fun i => ws.getD i 0)])).map (fun w => w.testBit r) = _
    rw [ih ht, List.foldl_cons, hstep]

private def wit : PEqualNP.CircuitLowerBounds.Circuit := {
  gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [23, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [25, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [27, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [29, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [31, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [33, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [35, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [37, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [39, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [41, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [43, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 22] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 26] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [26, 30] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 32] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 34] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [32, 36] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [38, 42] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [40, 42] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 44] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 24] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 30] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [54, 55] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [36, 44] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [54, 57] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [55, 57] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 34] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 32] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [60, 61] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 42] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [63, 61] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [63, 60] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 24] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [30, 38] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [66, 67] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [40, 44] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [66, 69] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [67, 69] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [71, 45] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [59, 46] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [65, 47] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [56, 51] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [58, 48] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [64, 49] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [62, 53] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [70, 50] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [68, 52] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [72, 73] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [81, 74] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [82, 75] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [83, 76] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [84, 77] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [85, 78] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [86, 79] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [87, 80] }
],
  output := 88
}

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [wit, PEqualNP.MetaComplexity.FanInTwo]

private theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

private theorem wit_size : wit.size ≤ 74 := by
  decide

private abbrev chunkEq (q : ℕ) : Prop :=
  ((evalWires64 wit.gates (chunkInputs q)).getD 88 0) &&& mask64 = (targetWord q) &&& mask64

private theorem wit_blk_0 : ∀ r : Fin 8, chunkEq (0 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_1 : ∀ r : Fin 8, chunkEq (1 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_2 : ∀ r : Fin 8, chunkEq (2 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_3 : ∀ r : Fin 8, chunkEq (3 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_4 : ∀ r : Fin 8, chunkEq (4 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_5 : ∀ r : Fin 8, chunkEq (5 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_6 : ∀ r : Fin 8, chunkEq (6 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_7 : ∀ r : Fin 8, chunkEq (7 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_8 : ∀ r : Fin 8, chunkEq (8 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_9 : ∀ r : Fin 8, chunkEq (9 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_10 : ∀ r : Fin 8, chunkEq (10 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_11 : ∀ r : Fin 8, chunkEq (11 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_12 : ∀ r : Fin 8, chunkEq (12 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_13 : ∀ r : Fin 8, chunkEq (13 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_14 : ∀ r : Fin 8, chunkEq (14 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_15 : ∀ r : Fin 8, chunkEq (15 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_16 : ∀ r : Fin 8, chunkEq (16 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_17 : ∀ r : Fin 8, chunkEq (17 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_18 : ∀ r : Fin 8, chunkEq (18 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_19 : ∀ r : Fin 8, chunkEq (19 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_20 : ∀ r : Fin 8, chunkEq (20 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_21 : ∀ r : Fin 8, chunkEq (21 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_22 : ∀ r : Fin 8, chunkEq (22 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_23 : ∀ r : Fin 8, chunkEq (23 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_24 : ∀ r : Fin 8, chunkEq (24 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_25 : ∀ r : Fin 8, chunkEq (25 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_26 : ∀ r : Fin 8, chunkEq (26 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_27 : ∀ r : Fin 8, chunkEq (27 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_28 : ∀ r : Fin 8, chunkEq (28 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_29 : ∀ r : Fin 8, chunkEq (29 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_30 : ∀ r : Fin 8, chunkEq (30 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_31 : ∀ r : Fin 8, chunkEq (31 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_32 : ∀ r : Fin 8, chunkEq (32 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_33 : ∀ r : Fin 8, chunkEq (33 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_34 : ∀ r : Fin 8, chunkEq (34 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_35 : ∀ r : Fin 8, chunkEq (35 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_36 : ∀ r : Fin 8, chunkEq (36 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_37 : ∀ r : Fin 8, chunkEq (37 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_38 : ∀ r : Fin 8, chunkEq (38 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_39 : ∀ r : Fin 8, chunkEq (39 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_40 : ∀ r : Fin 8, chunkEq (40 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_41 : ∀ r : Fin 8, chunkEq (41 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_42 : ∀ r : Fin 8, chunkEq (42 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_43 : ∀ r : Fin 8, chunkEq (43 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_44 : ∀ r : Fin 8, chunkEq (44 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_45 : ∀ r : Fin 8, chunkEq (45 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_46 : ∀ r : Fin 8, chunkEq (46 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_47 : ∀ r : Fin 8, chunkEq (47 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_48 : ∀ r : Fin 8, chunkEq (48 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_49 : ∀ r : Fin 8, chunkEq (49 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_50 : ∀ r : Fin 8, chunkEq (50 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_51 : ∀ r : Fin 8, chunkEq (51 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_52 : ∀ r : Fin 8, chunkEq (52 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_53 : ∀ r : Fin 8, chunkEq (53 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_54 : ∀ r : Fin 8, chunkEq (54 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_55 : ∀ r : Fin 8, chunkEq (55 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_56 : ∀ r : Fin 8, chunkEq (56 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_57 : ∀ r : Fin 8, chunkEq (57 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_58 : ∀ r : Fin 8, chunkEq (58 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_59 : ∀ r : Fin 8, chunkEq (59 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_60 : ∀ r : Fin 8, chunkEq (60 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_61 : ∀ r : Fin 8, chunkEq (61 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_62 : ∀ r : Fin 8, chunkEq (62 * 8 + r.val) := by
  decide +kernel
private theorem wit_blk_63 : ∀ r : Fin 8, chunkEq (63 * 8 + r.val) := by
  decide +kernel
private theorem wit_chunks_dispatch (b : Fin 64) (r : Fin 8) :
    chunkEq (b.val * 8 + r.val) := by
  rcases b with ⟨bv, hb⟩
  match bv with
  | 0 => exact wit_blk_0 r
  | 1 => exact wit_blk_1 r
  | 2 => exact wit_blk_2 r
  | 3 => exact wit_blk_3 r
  | 4 => exact wit_blk_4 r
  | 5 => exact wit_blk_5 r
  | 6 => exact wit_blk_6 r
  | 7 => exact wit_blk_7 r
  | 8 => exact wit_blk_8 r
  | 9 => exact wit_blk_9 r
  | 10 => exact wit_blk_10 r
  | 11 => exact wit_blk_11 r
  | 12 => exact wit_blk_12 r
  | 13 => exact wit_blk_13 r
  | 14 => exact wit_blk_14 r
  | 15 => exact wit_blk_15 r
  | 16 => exact wit_blk_16 r
  | 17 => exact wit_blk_17 r
  | 18 => exact wit_blk_18 r
  | 19 => exact wit_blk_19 r
  | 20 => exact wit_blk_20 r
  | 21 => exact wit_blk_21 r
  | 22 => exact wit_blk_22 r
  | 23 => exact wit_blk_23 r
  | 24 => exact wit_blk_24 r
  | 25 => exact wit_blk_25 r
  | 26 => exact wit_blk_26 r
  | 27 => exact wit_blk_27 r
  | 28 => exact wit_blk_28 r
  | 29 => exact wit_blk_29 r
  | 30 => exact wit_blk_30 r
  | 31 => exact wit_blk_31 r
  | 32 => exact wit_blk_32 r
  | 33 => exact wit_blk_33 r
  | 34 => exact wit_blk_34 r
  | 35 => exact wit_blk_35 r
  | 36 => exact wit_blk_36 r
  | 37 => exact wit_blk_37 r
  | 38 => exact wit_blk_38 r
  | 39 => exact wit_blk_39 r
  | 40 => exact wit_blk_40 r
  | 41 => exact wit_blk_41 r
  | 42 => exact wit_blk_42 r
  | 43 => exact wit_blk_43 r
  | 44 => exact wit_blk_44 r
  | 45 => exact wit_blk_45 r
  | 46 => exact wit_blk_46 r
  | 47 => exact wit_blk_47 r
  | 48 => exact wit_blk_48 r
  | 49 => exact wit_blk_49 r
  | 50 => exact wit_blk_50 r
  | 51 => exact wit_blk_51 r
  | 52 => exact wit_blk_52 r
  | 53 => exact wit_blk_53 r
  | 54 => exact wit_blk_54 r
  | 55 => exact wit_blk_55 r
  | 56 => exact wit_blk_56 r
  | 57 => exact wit_blk_57 r
  | 58 => exact wit_blk_58 r
  | 59 => exact wit_blk_59 r
  | 60 => exact wit_blk_60 r
  | 61 => exact wit_blk_61 r
  | 62 => exact wit_blk_62 r
  | 63 => exact wit_blk_63 r
  | _ + 64 => exact False.elim (by omega)
private theorem wit_chunks_eq : ∀ q : Fin 512, chunkEq q.val := by
  intro q
  have hdiv : q.val / 8 < 64 := by omega
  have hmod : q.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have hrew : q.val = (⟨q.val / 8, hdiv⟩ : Fin 64).val * 8 + (⟨q.val % 8, hmod⟩ : Fin 8).val := by
    dsimp; omega
  rw [hrew]
  exact wit_chunks_dispatch ⟨q.val / 8, hdiv⟩ ⟨q.val % 8, hmod⟩

private theorem chunk_inputs_bit (x : Fin 15 → Bool) (i : Fin 15) :
    ((chunkInputs (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14))).getD i.val 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x i := by
  have hmask : mask64.testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = true := mask64_bit _ _ _ _ _ _
  match i with
  | ⟨0, _⟩ => simp only [chunkInputs, List.getD]; exact base0_bit _ _ _ _ _ _
  | ⟨1, _⟩ => simp only [chunkInputs, List.getD]; exact base1_bit _ _ _ _ _ _
  | ⟨2, _⟩ => simp only [chunkInputs, List.getD]; exact base2_bit _ _ _ _ _ _
  | ⟨3, _⟩ => simp only [chunkInputs, List.getD]; exact base3_bit _ _ _ _ _ _
  | ⟨4, _⟩ => simp only [chunkInputs, List.getD]; exact base4_bit _ _ _ _ _ _
  | ⟨5, _⟩ => simp only [chunkInputs, List.getD]; exact base5_bit _ _ _ _ _ _
  | ⟨6, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 0 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 6
    rw [packHi_bit0]
    cases x 6 <;> simp [hmask, Nat.zero_testBit]
  | ⟨7, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 1 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 7
    rw [packHi_bit1]
    cases x 7 <;> simp [hmask, Nat.zero_testBit]
  | ⟨8, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 2 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 8
    rw [packHi_bit2]
    cases x 8 <;> simp [hmask, Nat.zero_testBit]
  | ⟨9, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 3 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 9
    rw [packHi_bit3]
    cases x 9 <;> simp [hmask, Nat.zero_testBit]
  | ⟨10, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 4 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 10
    rw [packHi_bit4]
    cases x 10 <;> simp [hmask, Nat.zero_testBit]
  | ⟨11, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 5 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 11
    rw [packHi_bit5]
    cases x 11 <;> simp [hmask, Nat.zero_testBit]
  | ⟨12, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 6 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 12
    rw [packHi_bit6]
    cases x 12 <;> simp [hmask, Nat.zero_testBit]
  | ⟨13, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 7 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 13
    rw [packHi_bit7]
    cases x 13 <;> simp [hmask, Nat.zero_testBit]
  | ⟨14, _⟩ =>
    simp only [chunkInputs, List.getD]
    change (if (packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)).testBit 8 then mask64 else 0).testBit (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x 14
    rw [packHi_bit8]
    cases x 14 <;> simp [hmask, Nat.zero_testBit]

private theorem eval_eq (x : Fin 15 → Bool) :
    wit.eval (List.ofFn x) = ((x 0 && x 4 && x 5 && x 9 && x 12 && x 14) || (x 0 && x 3 && x 5 && x 9 && x 13 && x 14) || (x 0 && x 4 && x 5 && x 10 && x 12 && x 13) || (x 0 && x 2 && x 5 && x 10 && x 13 && x 14) || (x 0 && x 3 && x 5 && x 11 && x 12 && x 13) || (x 0 && x 2 && x 5 && x 11 && x 12 && x 14) || (x 0 && x 4 && x 6 && x 9 && x 10 && x 14) || (x 0 && x 3 && x 6 && x 9 && x 11 && x 14) || (x 0 && x 4 && x 6 && x 10 && x 11 && x 12) || (x 0 && x 1 && x 6 && x 11 && x 12 && x 14) || (x 0 && x 3 && x 6 && x 10 && x 11 && x 13) || (x 0 && x 1 && x 6 && x 10 && x 13 && x 14) || (x 0 && x 4 && x 7 && x 9 && x 10 && x 13) || (x 0 && x 2 && x 7 && x 10 && x 11 && x 13) || (x 0 && x 4 && x 7 && x 9 && x 11 && x 12) || (x 0 && x 1 && x 7 && x 11 && x 12 && x 13) || (x 0 && x 2 && x 7 && x 9 && x 11 && x 14) || (x 0 && x 1 && x 7 && x 9 && x 13 && x 14) || (x 0 && x 3 && x 8 && x 9 && x 11 && x 12) || (x 0 && x 2 && x 8 && x 10 && x 11 && x 12) || (x 0 && x 3 && x 8 && x 9 && x 10 && x 13) || (x 0 && x 1 && x 8 && x 10 && x 12 && x 13) || (x 0 && x 2 && x 8 && x 9 && x 10 && x 14) || (x 0 && x 1 && x 8 && x 9 && x 12 && x 14) || (x 1 && x 4 && x 5 && x 6 && x 12 && x 14) || (x 1 && x 3 && x 5 && x 6 && x 13 && x 14) || (x 1 && x 4 && x 5 && x 7 && x 12 && x 13) || (x 1 && x 2 && x 5 && x 7 && x 13 && x 14) || (x 1 && x 3 && x 5 && x 8 && x 12 && x 13) || (x 1 && x 2 && x 5 && x 8 && x 12 && x 14) || (x 1 && x 4 && x 6 && x 7 && x 9 && x 14) || (x 1 && x 3 && x 6 && x 8 && x 9 && x 14) || (x 1 && x 4 && x 7 && x 8 && x 9 && x 12) || (x 1 && x 3 && x 7 && x 8 && x 9 && x 13) || (x 1 && x 4 && x 6 && x 7 && x 10 && x 13) || (x 1 && x 2 && x 7 && x 8 && x 10 && x 13) || (x 1 && x 4 && x 6 && x 8 && x 10 && x 12) || (x 1 && x 2 && x 6 && x 8 && x 10 && x 14) || (x 1 && x 3 && x 6 && x 8 && x 11 && x 12) || (x 1 && x 2 && x 7 && x 8 && x 11 && x 12) || (x 1 && x 3 && x 6 && x 7 && x 11 && x 13) || (x 1 && x 2 && x 6 && x 7 && x 11 && x 14) || (x 2 && x 4 && x 5 && x 6 && x 10 && x 14) || (x 2 && x 3 && x 5 && x 6 && x 11 && x 14) || (x 2 && x 4 && x 6 && x 7 && x 10 && x 11) || (x 2 && x 3 && x 6 && x 8 && x 10 && x 11) || (x 2 && x 4 && x 5 && x 7 && x 9 && x 14) || (x 2 && x 3 && x 5 && x 8 && x 9 && x 14) || (x 2 && x 4 && x 7 && x 8 && x 9 && x 10) || (x 2 && x 3 && x 7 && x 8 && x 9 && x 11) || (x 2 && x 4 && x 5 && x 7 && x 11 && x 12) || (x 2 && x 4 && x 5 && x 8 && x 10 && x 12) || (x 2 && x 3 && x 5 && x 8 && x 10 && x 13) || (x 2 && x 3 && x 5 && x 7 && x 11 && x 13) || (x 3 && x 4 && x 5 && x 7 && x 9 && x 13) || (x 3 && x 4 && x 6 && x 7 && x 9 && x 11) || (x 3 && x 4 && x 5 && x 6 && x 10 && x 13) || (x 3 && x 4 && x 6 && x 8 && x 9 && x 10) || (x 3 && x 4 && x 5 && x 6 && x 11 && x 12) || (x 3 && x 4 && x 5 && x 8 && x 9 && x 12)) := by
  set r := pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  set qVal := packHi (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)
  have hq : qVal < 512 := packHi_lt (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)
  have hmask : mask64.testBit r = true := mask64_bit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  have h_in : ∀ i : Fin 15, ((chunkInputs qVal).getD i.val 0).testBit r = x i := chunk_inputs_bit x
  have hmap_in : (chunkInputs qVal).map (fun w => w.testBit r) = List.ofFn x := by
    apply List.ext_getElem
    · simp [chunkInputs]
    · intro k hk1 hk2
      have hk' : k < 15 := by simpa using hk2
      have hk_len : k < (chunkInputs qVal).length := by simpa using hk1
      have hd := h_in ⟨k, hk'⟩
      rw [List.getElem_map, List.getElem_ofFn]
      simpa [List.getD, List.getElem?_eq_getElem hk_len] using hd
  have hfan : ∀ g ∈ wit.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) :=
    fun g hg => (wit_fanInTwo g hg).1
  have hsound := evalWires64_foldl r hmask wit.gates hfan (chunkInputs qVal)
  rw [hmap_in] at hsound
  have hchk := wit_chunks_eq ⟨qVal, hq⟩
  dsimp only [chunkEq] at hchk
  have hbit := congrArg (fun z => z.testBit r) hchk
  simp only [Nat.testBit_and, hmask, Bool.and_true] at hbit
  change ((evalWires64 wit.gates (chunkInputs qVal)).getD 88 0).testBit r = (targetWord qVal).testBit r at hbit
  have hLHS : wit.eval (List.ofFn x) = ((evalWires64 wit.gates (chunkInputs qVal)).getD 88 0).testBit r := by
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
    change (wit.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)).getD 88 false = _
    rw [← hsound]
    exact (map_getD_testBit r (evalWires64 wit.gates (chunkInputs qVal)) 88).symm
  rw [hLHS, hbit]
  have hx0 : ((chunkInputs qVal).getD 0 0).testBit r = x 0 := h_in ⟨0, by decide⟩
  have hx1 : ((chunkInputs qVal).getD 1 0).testBit r = x 1 := h_in ⟨1, by decide⟩
  have hx2 : ((chunkInputs qVal).getD 2 0).testBit r = x 2 := h_in ⟨2, by decide⟩
  have hx3 : ((chunkInputs qVal).getD 3 0).testBit r = x 3 := h_in ⟨3, by decide⟩
  have hx4 : ((chunkInputs qVal).getD 4 0).testBit r = x 4 := h_in ⟨4, by decide⟩
  have hx5 : ((chunkInputs qVal).getD 5 0).testBit r = x 5 := h_in ⟨5, by decide⟩
  have hx6 : ((chunkInputs qVal).getD 6 0).testBit r = x 6 := h_in ⟨6, by decide⟩
  have hx7 : ((chunkInputs qVal).getD 7 0).testBit r = x 7 := h_in ⟨7, by decide⟩
  have hx8 : ((chunkInputs qVal).getD 8 0).testBit r = x 8 := h_in ⟨8, by decide⟩
  have hx9 : ((chunkInputs qVal).getD 9 0).testBit r = x 9 := h_in ⟨9, by decide⟩
  have hx10 : ((chunkInputs qVal).getD 10 0).testBit r = x 10 := h_in ⟨10, by decide⟩
  have hx11 : ((chunkInputs qVal).getD 11 0).testBit r = x 11 := h_in ⟨11, by decide⟩
  have hx12 : ((chunkInputs qVal).getD 12 0).testBit r = x 12 := h_in ⟨12, by decide⟩
  have hx13 : ((chunkInputs qVal).getD 13 0).testBit r = x 13 := h_in ⟨13, by decide⟩
  have hx14 : ((chunkInputs qVal).getD 14 0).testBit r = x 14 := h_in ⟨14, by decide⟩
  simp only [targetWord, Nat.testBit_or, Nat.testBit_and, Bool.or_assoc, Bool.and_assoc, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14]

end PEqualNP.Outside.L_meta_115673_aux

theorem PEqualNP.Outside.L_meta_115673 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 74 ∧
  ∀ x : Fin 15 → Bool, C.eval (List.ofFn x) = ((x 0 && x 4 && x 5 && x 9 && x 12 && x 14) || (x 0 && x 3 && x 5 && x 9 && x 13 && x 14) || (x 0 && x 4 && x 5 && x 10 && x 12 && x 13) || (x 0 && x 2 && x 5 && x 10 && x 13 && x 14) || (x 0 && x 3 && x 5 && x 11 && x 12 && x 13) || (x 0 && x 2 && x 5 && x 11 && x 12 && x 14) || (x 0 && x 4 && x 6 && x 9 && x 10 && x 14) || (x 0 && x 3 && x 6 && x 9 && x 11 && x 14) || (x 0 && x 4 && x 6 && x 10 && x 11 && x 12) || (x 0 && x 1 && x 6 && x 11 && x 12 && x 14) || (x 0 && x 3 && x 6 && x 10 && x 11 && x 13) || (x 0 && x 1 && x 6 && x 10 && x 13 && x 14) || (x 0 && x 4 && x 7 && x 9 && x 10 && x 13) || (x 0 && x 2 && x 7 && x 10 && x 11 && x 13) || (x 0 && x 4 && x 7 && x 9 && x 11 && x 12) || (x 0 && x 1 && x 7 && x 11 && x 12 && x 13) || (x 0 && x 2 && x 7 && x 9 && x 11 && x 14) || (x 0 && x 1 && x 7 && x 9 && x 13 && x 14) || (x 0 && x 3 && x 8 && x 9 && x 11 && x 12) || (x 0 && x 2 && x 8 && x 10 && x 11 && x 12) || (x 0 && x 3 && x 8 && x 9 && x 10 && x 13) || (x 0 && x 1 && x 8 && x 10 && x 12 && x 13) || (x 0 && x 2 && x 8 && x 9 && x 10 && x 14) || (x 0 && x 1 && x 8 && x 9 && x 12 && x 14) || (x 1 && x 4 && x 5 && x 6 && x 12 && x 14) || (x 1 && x 3 && x 5 && x 6 && x 13 && x 14) || (x 1 && x 4 && x 5 && x 7 && x 12 && x 13) || (x 1 && x 2 && x 5 && x 7 && x 13 && x 14) || (x 1 && x 3 && x 5 && x 8 && x 12 && x 13) || (x 1 && x 2 && x 5 && x 8 && x 12 && x 14) || (x 1 && x 4 && x 6 && x 7 && x 9 && x 14) || (x 1 && x 3 && x 6 && x 8 && x 9 && x 14) || (x 1 && x 4 && x 7 && x 8 && x 9 && x 12) || (x 1 && x 3 && x 7 && x 8 && x 9 && x 13) || (x 1 && x 4 && x 6 && x 7 && x 10 && x 13) || (x 1 && x 2 && x 7 && x 8 && x 10 && x 13) || (x 1 && x 4 && x 6 && x 8 && x 10 && x 12) || (x 1 && x 2 && x 6 && x 8 && x 10 && x 14) || (x 1 && x 3 && x 6 && x 8 && x 11 && x 12) || (x 1 && x 2 && x 7 && x 8 && x 11 && x 12) || (x 1 && x 3 && x 6 && x 7 && x 11 && x 13) || (x 1 && x 2 && x 6 && x 7 && x 11 && x 14) || (x 2 && x 4 && x 5 && x 6 && x 10 && x 14) || (x 2 && x 3 && x 5 && x 6 && x 11 && x 14) || (x 2 && x 4 && x 6 && x 7 && x 10 && x 11) || (x 2 && x 3 && x 6 && x 8 && x 10 && x 11) || (x 2 && x 4 && x 5 && x 7 && x 9 && x 14) || (x 2 && x 3 && x 5 && x 8 && x 9 && x 14) || (x 2 && x 4 && x 7 && x 8 && x 9 && x 10) || (x 2 && x 3 && x 7 && x 8 && x 9 && x 11) || (x 2 && x 4 && x 5 && x 7 && x 11 && x 12) || (x 2 && x 4 && x 5 && x 8 && x 10 && x 12) || (x 2 && x 3 && x 5 && x 8 && x 10 && x 13) || (x 2 && x 3 && x 5 && x 7 && x 11 && x 13) || (x 3 && x 4 && x 5 && x 7 && x 9 && x 13) || (x 3 && x 4 && x 6 && x 7 && x 9 && x 11) || (x 3 && x 4 && x 5 && x 6 && x 10 && x 13) || (x 3 && x 4 && x 6 && x 8 && x 9 && x 10) || (x 3 && x 4 && x 5 && x 6 && x 11 && x 12) || (x 3 && x 4 && x 5 && x 8 && x 9 && x 12)) := by
  exact ⟨PEqualNP.Outside.L_meta_115673_aux.wit, PEqualNP.Outside.L_meta_115673_aux.wit_mono, PEqualNP.Outside.L_meta_115673_aux.wit_size, PEqualNP.Outside.L_meta_115673_aux.eval_eq⟩
