import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146361_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def mask6 : ℕ := 0xFFFFFFFFFFFFFFFF

def basis6 : List ℕ :=
  [0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0,
   0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000]

def evalW (bank : List ℕ) (g : Gate) : ℕ :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | .and => args.foldr Nat.land mask6
  | .or => args.foldr Nat.lor 0
  | .not => mask6 ^^^ args.headD 0
  | _ => 0

def stepW (bank : List ℕ) (g : Gate) : List ℕ :=
  bank ++ [evalW bank g]

theorem bitGetD (bank : List ℕ) (r i : ℕ) :
    (bank.getD i 0).testBit r = (bank.map fun w => w.testBit r).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[i]? <;> simp

theorem mask6_bit {r : ℕ} (hr : r < 64) : mask6.testBit r = true := by
  have hm : mask6 = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hr

theorem bitAnd {r : ℕ} (hr : r < 64) (xs : List ℕ) :
    (xs.foldr Nat.land mask6).testBit r = (xs.map fun w => w.testBit r).all id := by
  induction xs with
  | nil => simp [mask6_bit hr]
  | cons w ws ih => simp [Nat.testBit_and, ih]

theorem bitOr (r : ℕ) (xs : List ℕ) :
    (xs.foldr Nat.lor 0).testBit r = (xs.map fun w => w.testBit r).any id := by
  induction xs with
  | nil => simp
  | cons w ws ih => simp [Nat.testBit_or, ih]

theorem bitGate {r : ℕ} (hr : r < 64) (bank : List ℕ) (g : Gate)
    (ho : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (evalW bank g).testBit r =
      g.op.eval (g.inputs.map fun i => (bank.map fun w => w.testBit r).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · simp only [evalW, GateOp.eval, bitAnd hr, List.map_map]
    congr 1; exact List.map_congr_left fun i _ => bitGetD bank r i
  · simp only [evalW, GateOp.eval, bitOr, List.map_map]
    congr 1; exact List.map_congr_left fun i _ => bitGetD bank r i
  · cases ins with
    | nil => simp [evalW, GateOp.eval, mask6_bit hr]
    | cons i is =>
      simp only [evalW, GateOp.eval, List.map_cons, List.headD_cons,
        Nat.testBit_xor, mask6_bit hr, bitGetD]
      cases (bank.map fun w => w.testBit r).getD i false <;> rfl

theorem bitFold {r : ℕ} (hr : r < 64) (bank : List ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gs.foldl stepW bank).map (fun w => w.testBit r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (bank.map fun w => w.testBit r) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp only [stepW, List.map_append, List.map_cons, List.map_nil, bitGate hr bank g (h g List.mem_cons_self)]

def idx6 (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

theorem tableIndex_eq6 (x : Fin 6 → Bool) :
    tableIndex x = idx6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [tableIndex, idx6, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

theorem idx6_ok :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      idx6 b0 b1 b2 b3 b4 b5 < 64 ∧
      basis6.map (fun w => w.testBit (idx6 b0 b1 b2 b3 b4 b5)) = [b0, b1, b2, b3, b4, b5] := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem eval_ok : (witness.gates.foldl stepW basis6).getD witness.output 0 = 14356321033256959 := by
  decide +kernel

theorem main_proof : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14356321033256959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, fan_ok, by decide, fun x => ?_⟩
  have hspec := idx6_ok (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  have hti : tableIndex x = idx6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := tableIndex_eq6 x
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hf := bitFold hspec.1 basis6 witness.gates (fun g hg => (fan_ok g hg).1)
  change (witness.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (List.ofFn x)).getD witness.output false = (14356321033256959 : ℕ).testBit (tableIndex x)
  rw [hof, ← hspec.2, ← hf, ← bitGetD, eval_ok, hti]

end PEqualNP.Outside.L_meta_146361_aux

theorem PEqualNP.Outside.L_meta_146361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14356321033256959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  PEqualNP.Outside.L_meta_146361_aux.main_proof
