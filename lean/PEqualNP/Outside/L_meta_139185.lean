import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139185

def targetFn : (Fin 6 → Bool) → Bool := fun x => (14536157223211157754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inputWord : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j =>
    if j = n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
    else let w := inputWord n j; w ||| (w <<< (2 ^ n))

theorem inputWord_lt (n j : Nat) : inputWord n j < 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [inputWord]
  | succ n ih =>
    have hshift (w : Nat) (hw : w < 2 ^ (2 ^ n)) :
        w <<< (2 ^ n) < 2 ^ (2 ^ (n + 1)) := by
      rw [Nat.shiftLeft_eq, Nat.pow_succ 2 n, Nat.mul_two, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos _)
    simp only [inputWord]
    split
    · exact hshift _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    · apply Nat.or_lt_two_pow
      · exact lt_trans ih (Nat.pow_lt_pow_right (by decide) (by
          rw [Nat.pow_succ, Nat.mul_two]
          have := Nat.two_pow_pos n
          omega))
      · exact hshift _ ih

theorem inputWord_bit {n j r : Nat} (hj : j < n) (hr : r < 2 ^ n) :
    (inputWord n j).testBit r = r.testBit j := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlow : r < 2 ^ n
    · have hn : r.testBit n = false := Nat.testBit_lt_two_pow hlow
      simp only [inputWord]
      by_cases heq : j = n
      · subst j
        simp [Nat.testBit_shiftLeft, hn, Nat.not_le_of_lt hlow]
      · have hj' : j < n := by omega
        simp [heq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt hlow, ih hj' hlow]
    · have hs : r - 2 ^ n < 2 ^ n := by omega
      have he : r = 2 ^ n * 1 + (r - 2 ^ n) := by omega
      have htop : r.testBit n = true := by
        rw [he, Nat.testBit_two_pow_mul_add 1 hs]
        simp
      simp only [inputWord]
      by_cases heq : j = n
      · subst j
        simp [Nat.testBit_shiftLeft, htop, hs, Nat.le_of_not_gt hlow]
      · have hj' : j < n := by omega
        have hlo : r.testBit j = (r - 2 ^ n).testBit j := by
          conv_lhs => rw [he]
          rw [Nat.testBit_two_pow_mul_add 1 hs, ite_eq_left hj']
        simp [heq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_of_not_gt hlow,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (inputWord_lt n j) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hlow))),
          ih hj' hs, hlo]

def mask (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

def evalWordGate (n : Nat) (bank : List Nat) (g : Gate) : Nat :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | .and => args.foldr Nat.land (mask n)
  | .or => args.foldr Nat.lor 0
  | .not => mask n ^^^ args.headD 0
  | _ => 0

def stepWord (n : Nat) (bank : List Nat) (g : Gate) : List Nat :=
  bank ++ [evalWordGate n bank g]

theorem bitGetD (bank : List Nat) (r k : Nat) :
    (bank.getD k 0).testBit r = (bank.map fun w => w.testBit r).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem bitAndWord {n r : Nat} (hr : r < 2 ^ n) (xs : List Nat) :
    (xs.foldr Nat.land (mask n)).testBit r = (xs.map fun w => w.testBit r).all id := by
  induction xs with
  | nil => simp [mask, hr]
  | cons w ws ih => simp [Nat.testBit_and, ih]

theorem bitOrWord (r : Nat) (xs : List Nat) :
    (xs.foldr Nat.lor 0).testBit r = (xs.map fun w => w.testBit r).any id := by
  induction xs with
  | nil => simp
  | cons w ws ih => simp [Nat.testBit_or, ih]

theorem bitGate {n r : Nat} (hr : r < 2 ^ n) (bank : List Nat) (g : Gate)
    (ho : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (evalWordGate n bank g).testBit r =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.testBit r).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · simp only [evalWordGate, GateOp.eval, bitAndWord hr, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact bitGetD bank r k
  · simp only [evalWordGate, GateOp.eval, bitOrWord, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact bitGetD bank r k
  · cases ins with
    | nil => simp [evalWordGate, GateOp.eval, mask, hr]
    | cons i is =>
      simp only [evalWordGate, GateOp.eval, List.map_cons, List.headD_cons,
        Nat.testBit_xor, mask, Nat.testBit_two_pow_sub_one, decide_true, hr, bitGetD]
      cases (bank.map fun w => w.testBit r).getD i false <;> rfl

theorem bitFold {n r : Nat} (hr : r < 2 ^ n) (bank : List Nat) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gs.foldl (stepWord n) bank).map (fun w => w.testBit r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (bank.map fun w => w.testBit r) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp only [stepWord, List.map_append, List.map_cons, List.map_nil, bitGate hr bank g (h g List.mem_cons_self)]

def basis (n : Nat) : List Nat := List.ofFn (fun j : Fin n => inputWord n j.val)
def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem evalPacked {n : Nat} {C : Circuit} {f : (Fin n → Bool) → Bool} {target : Nat}
    (hfan : FanInTwo C)
    (hTarget : ∀ r < 2 ^ n, target.testBit r = f (fun j : Fin n => r.testBit j.val))
    (hEval : (C.gates.foldl (stepWord n) (basis n)).getD C.output 0 = target) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  have hbank : (basis n).map (fun w => w.testBit r) = List.ofFn (fun j : Fin n => r.testBit j.val) := by
    rw [basis, List.map_ofFn]
    congr 1
    funext j
    exact inputWord_bit j.isLt hr
  have hf := bitFold hr (basis n) C.gates (fun g hg => (hfan g hg).1)
  rw [hx]
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (List.ofFn (fun j : Fin n => r.testBit j.val))).getD C.output false = _
  rw [← hbank, ← hf, ← bitGetD, hEval, hTarget r hr]

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fan0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def checksBits (f : Nat → Bool) (word start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (word.testBit k == f (start + k)) && checksBits f word start k

theorem checksBits_sound {f : Nat → Bool} {word start k : Nat}
    (h : checksBits f word start k = true) (i : Nat) (hi : i < k) :
    word.testBit i = f (start + i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checksBits, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 hlt
    · exact beq_iff_eq.mp h.1

def agrees (f : Nat → Bool) (word lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → word.testBit r = f r

theorem fromBlock {f : Nat → Bool} {word start k : Nat}
    (h : checksBits f ((word >>> start) % 2 ^ k) start k = true) :
    agrees f word start (start + k) := by
  intro r hlo hhi
  have hk : r - start < k := by omega
  have hbit := checksBits_sound h (r - start) hk
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk, decide_true,
    Bool.true_and, Nat.add_sub_of_le hlo] using hbit

theorem joinBlocks {f : Nat → Bool} {word lo mid hi : Nat}
    (left : agrees f word lo mid) (right : agrees f word mid hi) :
    agrees f word lo hi := by
  intro r hlo hhi
  by_cases h : r < mid
  · exact left r hlo h
  · exact right r (Nat.le_of_not_gt h) hhi

def goalWord : Nat := 0xc9bacdfa88bac8fa

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 :
    agrees (fun r => targetFn (fun j => r.testBit j.val)) goalWord 0 64 :=
  fromBlock (k := 64) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem goalBit (r : Nat) (hr : r < 2 ^ 6) :
    goalWord.testBit r = targetFn (fun j => r.testBit j.val) :=
  block0 r (Nat.zero_le r) hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem circuitWord : (C0.gates.foldl (stepWord 6) (basis 6)).getD C0.output 0 = goalWord := by
  decide +kernel

end PEqualNP.Outside.L_meta_139185

theorem PEqualNP.Outside.L_meta_139185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14536157223211157754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_139185.C0, PEqualNP.Outside.L_meta_139185.fan0, by decide,
    PEqualNP.Outside.L_meta_139185.evalPacked PEqualNP.Outside.L_meta_139185.fan0 PEqualNP.Outside.L_meta_139185.goalBit PEqualNP.Outside.L_meta_139185.circuitWord⟩
