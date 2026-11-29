import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60581

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Balanced binary search tree of `Nat` keys for O(log N) lookup and direct traversal. -/
inductive BST where
  | leaf : BST
  | node (v : Nat) (l r : BST) : BST

def BST.mem : BST → Nat → Bool
  | .leaf, _ => false
  | .node v l r, k =>
    if k == v then true
    else if k < v then l.mem k
    else r.mem k

def BST.all (p : Nat → Bool) : BST → Bool
  | .leaf => true
  | .node v l r => p v && l.all p && r.all p

theorem BST.all_mem {t : BST} {p : Nat → Bool} (hall : t.all p = true) {x : Nat}
    (hmem : t.mem x = true) : p x = true := by
  induction t with
  | leaf => cases hmem
  | node v l r ihl ihr =>
    simp only [BST.all, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨hpv, hl⟩, hr⟩
    simp only [BST.mem] at hmem
    by_cases hv : x = v
    · subst hv; exact hpv
    · have hbeq : (x == v) = false := beq_eq_false_iff_ne.mpr hv
      rw [hbeq] at hmem
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      by_cases hlt : x < v
      · simp only [hlt, ↓reduceIte] at hmem
        exact ihl hl hmem
      · simp only [hlt, ↓reduceIte] at hmem
        exact ihr hr hmem

/-- The 7 selected input vectors (of length 6) on which no 5-gate FanInTwo circuit agrees with target. -/
def rowPair : Fin 7 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | ⟨3, _⟩ => (⟨3, by decide⟩, ⟨3, by decide⟩)
  | ⟨4, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | ⟨5, _⟩ => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | ⟨6, _⟩ => (⟨4, by decide⟩, ⟨4, by decide⟩)

def rowVec (r : Fin 7) : List Bool :=
  let p := rowPair r
  List.ofFn fun k : Fin 6 => decide (k = p.1 ∨ k = p.2)

/-- Pack 7 booleans into a 7-bit `Nat`. -/
def pack7 (v : Fin 7 → Bool) : Nat :=
  (if v ⟨0, by decide⟩ then 1 else 0) +
  (if v ⟨1, by decide⟩ then 2 else 0) +
  (if v ⟨2, by decide⟩ then 4 else 0) +
  (if v ⟨3, by decide⟩ then 8 else 0) +
  (if v ⟨4, by decide⟩ then 16 else 0) +
  (if v ⟨5, by decide⟩ then 32 else 0) +
  (if v ⟨6, by decide⟩ then 64 else 0)

theorem testBit_zero_of_lt128 {x k : Nat} (hx : x < 128) (hk : 7 ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) hk))

theorem testBit_127_lt7 {k : Nat} (hk : k < 7) : (127 : Nat).testBit k = true := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pack7_lt (v : Fin 7 → Bool) : pack7 v < 128 := by
  unfold pack7
  have h0 : (if v ⟨0, by decide⟩ then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if v ⟨1, by decide⟩ then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if v ⟨2, by decide⟩ then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if v ⟨3, by decide⟩ then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if v ⟨4, by decide⟩ then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if v ⟨5, by decide⟩ then 32 else 0) ≤ 32 := by split <;> omega
  have h6 : (if v ⟨6, by decide⟩ then 64 else 0) ≤ 64 := by split <;> omega
  omega

theorem pack7_testBit_lt (v : Fin 7 → Bool) (k : Fin 7) :
    (pack7 v).testBit k.val = v k := by
  have haux : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (j : Fin 7),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0)).testBit j.val =
      match j.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
    decide
  have h := haux (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
    (v ⟨3, by decide⟩) (v ⟨4, by decide⟩) (v ⟨5, by decide⟩) (v ⟨6, by decide⟩) k
  unfold pack7
  rw [h]
  rcases k with ⟨k, hk⟩
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pack7_testBit (v : Fin 7 → Bool) (k : Nat) :
    (pack7 v).testBit k = if h : k < 7 then v ⟨k, h⟩ else false := by
  by_cases hk : k < 7
  · simp only [hk, ↓reduceDIte]
    exact pack7_testBit_lt v ⟨k, hk⟩
  · simp only [hk, ↓reduceDIte]
    exact testBit_zero_of_lt128 (pack7_lt v) (by omega)

theorem pack7_false : pack7 (fun _ => false) = 0 := by decide

theorem pack7_true : pack7 (fun _ => true) = 127 := by decide

theorem pack7_not (v : Fin 7 → Bool) : pack7 (fun r => !(v r)) = 127 ^^^ pack7 v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, pack7_testBit, pack7_testBit]
  by_cases hk : k < 7
  · simp only [hk, ↓reduceDIte, testBit_127_lt7 hk]
    cases v ⟨k, hk⟩ <;> rfl
  · simp only [hk, ↓reduceDIte, testBit_zero_of_lt128 (k := k) (by decide : (127 : Nat) < 128) (by omega)]
    rfl

theorem pack7_and (v w : Fin 7 → Bool) : pack7 (fun r => v r && w r) = pack7 v &&& pack7 w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, pack7_testBit, pack7_testBit, pack7_testBit]
  by_cases hk : k < 7 <;> simp [hk]

theorem pack7_or (v w : Fin 7 → Bool) : pack7 (fun r => v r || w r) = pack7 v ||| pack7 w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, pack7_testBit, pack7_testBit, pack7_testBit]
  by_cases hk : k < 7 <;> simp [hk]

/-- The 6 base 7-bit truth tables (constants 0, 127 and inputs x0, x3, x4, x5). -/
def baseBank : List Nat := [0, 7, 32, 58, 84, 127]

/-- One gate step from a bank `B`. -/
def OneStep (B : List Nat) (w : Nat) : Prop :=
  w ∈ B ∨ (∃ a ∈ B, w = 127 ^^^ a) ∨ (∃ a ∈ B, ∃ b ∈ B, w = a &&& b ∨ w = a ||| b)

/-- Wire evaluation after a list of gates. -/
def wiresOf (gs : List Gate) (r : Fin 7) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (rowVec r)

theorem wiresOf_length (gs : List Gate) (r : Fin 7) : (wiresOf gs r).length = 6 + gs.length := by
  unfold wiresOf
  have h : ∀ (l : List Gate) (init : List Bool),
      (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).length =
      init.length + l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons g rest ih =>
      intro init
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  rw [h]
  have hr : (rowVec r).length = 6 := by simp [rowVec]
  rw [hr]

def InBank (B : List Nat) (gs : List Gate) : Prop :=
  ∀ i : Nat, pack7 (fun r => (wiresOf gs r).getD i false) ∈ B

theorem inBank_mono {B B' : List Nat} (hsub : ∀ x ∈ B, x ∈ B') {gs : List Gate} (h : InBank B gs) :
    InBank B' gs :=
  fun i => hsub _ (h i)

theorem inBank_nil : InBank baseBank [] := by
  intro i
  have h0 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i := by omega
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | hi
  · change pack7 (fun r => (rowVec r).getD 0 false) ∈ baseBank; decide
  · change pack7 (fun r => (rowVec r).getD 1 false) ∈ baseBank; decide
  · change pack7 (fun r => (rowVec r).getD 2 false) ∈ baseBank; decide
  · change pack7 (fun r => (rowVec r).getD 3 false) ∈ baseBank; decide
  · change pack7 (fun r => (rowVec r).getD 4 false) ∈ baseBank; decide
  · change pack7 (fun r => (rowVec r).getD 5 false) ∈ baseBank; decide
  · have hget : ∀ r : Fin 7, (rowVec r).getD i false = false := by
      intro r
      have hlen : (rowVec r).length ≤ i := by simp [rowVec]; omega
      simp [List.getD, List.getElem?_eq_none hlen]
    have hp : pack7 (fun r => (wiresOf [] r).getD i false) = 0 := by
      change pack7 (fun r => (rowVec r).getD i false) = 0
      simp only [hget, pack7_false]
    rw [hp]; decide

theorem inBank_append_gate {B : List Nat} (h0 : 0 ∈ B) (h127 : 127 ∈ B)
    {gs : List Gate} (hB : InBank B gs) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    ∃ w, OneStep B w ∧ InBank (w :: B) (gs ++ [g]) := by
  let v : Fin 7 → Bool := fun r => g.op.eval (g.inputs.map fun idx => (wiresOf gs r).getD idx false)
  refine ⟨pack7 v, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h_and | h_or | h_not
    · cases hin : g.inputs with
      | nil =>
        have hv : v = fun _ => true := by funext r; simp [v, h_and, hin, GateOp.eval]
        rw [hv, pack7_true]; exact Or.inl h127
      | cons i1 rest =>
        cases rest with
        | nil =>
          have hv : v = fun r => (wiresOf gs r).getD i1 false := by
            funext r; simp [v, h_and, hin, GateOp.eval]
          rw [hv]; exact Or.inl (hB i1)
        | cons i2 rest2 =>
          cases rest2 with
          | nil =>
            have hv : v = fun r => (wiresOf gs r).getD i1 false && (wiresOf gs r).getD i2 false := by
              funext r; simp [v, h_and, hin, GateOp.eval]
            rw [hv, pack7_and]
            exact Or.inr (Or.inr ⟨_, hB i1, _, hB i2, Or.inl rfl⟩)
          | cons _ _ => simp [hin] at hlen
    · cases hin : g.inputs with
      | nil =>
        have hv : v = fun _ => false := by funext r; simp [v, h_or, hin, GateOp.eval]
        rw [hv, pack7_false]; exact Or.inl h0
      | cons i1 rest =>
        cases rest with
        | nil =>
          have hv : v = fun r => (wiresOf gs r).getD i1 false := by
            funext r; simp [v, h_or, hin, GateOp.eval]
          rw [hv]; exact Or.inl (hB i1)
        | cons i2 rest2 =>
          cases rest2 with
          | nil =>
            have hv : v = fun r => (wiresOf gs r).getD i1 false || (wiresOf gs r).getD i2 false := by
              funext r; simp [v, h_or, hin, GateOp.eval]
            rw [hv, pack7_or]
            exact Or.inr (Or.inr ⟨_, hB i1, _, hB i2, Or.inr rfl⟩)
          | cons _ _ => simp [hin] at hlen
    · cases hin : g.inputs with
      | nil =>
        have hv : v = fun _ => true := by funext r; simp [v, h_not, hin, GateOp.eval]
        rw [hv, pack7_true]; exact Or.inl h127
      | cons i1 _ =>
        have hv : v = fun r => !((wiresOf gs r).getD i1 false) := by
          funext r; simp [v, h_not, hin, GateOp.eval]
        rw [hv, pack7_not]
        exact Or.inr (Or.inl ⟨_, hB i1, rfl⟩)
  · intro i
    have hstep : ∀ r : Fin 7, wiresOf (gs ++ [g]) r = wiresOf gs r ++ [v r] := by
      intro r; simp [wiresOf, v]
    by_cases hlt : i < 6 + gs.length
    · have hget : ∀ r : Fin 7, (wiresOf (gs ++ [g]) r).getD i false = (wiresOf gs r).getD i false := by
        intro r
        rw [hstep r]
        have hl : i < (wiresOf gs r).length := by rw [wiresOf_length]; exact hlt
        simp [List.getD, List.getElem?_append_left hl]
      simp only [hget]
      exact List.mem_cons_of_mem _ (hB i)
    · by_cases heq : i = 6 + gs.length
      · subst heq
        have hget : ∀ r : Fin 7, (wiresOf (gs ++ [g]) r).getD (6 + gs.length) false = v r := by
          intro r
          rw [hstep r]
          have hl : (wiresOf gs r).length = 6 + gs.length := wiresOf_length gs r
          simp [List.getD, hl]
        simp only [hget]
        exact List.mem_cons_self
      · have hget : ∀ r : Fin 7, (wiresOf (gs ++ [g]) r).getD i false = false := by
          intro r
          rw [hstep r]
          have hl : (wiresOf gs r ++ [v r]).length ≤ i := by
            simp [wiresOf_length]; omega
          simp [List.getD, List.getElem?_eq_none hl]
        simp only [hget, pack7_false]
        exact List.mem_cons_of_mem _ h0

/-- Insert `w` into sorted 1-, 2-, or 3-element encoded extra wire tuple. -/
def ins1 (w : Nat) : Nat := w

def ins2 (x w : Nat) : Nat :=
  if w ≤ x then (w <<< 7) ||| x else (x <<< 7) ||| w

def ins3 (c w : Nat) : Nat :=
  let a := c >>> 7
  let b := c &&& 127
  if w ≤ a then (((w <<< 7) ||| a) <<< 7) ||| b
  else if w ≤ b then (((a <<< 7) ||| w) <<< 7) ||| b
  else (((a <<< 7) ||| b) <<< 7) ||| w

def bank1 (c : Nat) : List Nat := c :: baseBank

def bank2 (c : Nat) : List Nat := (c >>> 7) :: (c &&& 127) :: baseBank

def bank3 (c : Nat) : List Nat := (c >>> 14) :: ((c >>> 7) &&& 127) :: (c &&& 127) :: baseBank

theorem pack2_hi {p q : Nat} (hq : q < 128) : ((p <<< 7) ||| q) >>> 7 = p := by
  apply Nat.eq_of_testBit_eq; intro k
  simp [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
        testBit_zero_of_lt128 hq (by omega : 7 ≤ 7 + k)]

theorem pack2_lo {p q : Nat} (hq : q < 128) : ((p <<< 7) ||| q) &&& 127 = q := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 7
  · have h1 : ¬ (7 ≤ k) := by omega
    simp [h1, testBit_127_lt7 hk]
  · simp [testBit_zero_of_lt128 (k := k) (by decide : (127 : Nat) < 128) (by omega),
          testBit_zero_of_lt128 (k := k) hq (by omega)]

theorem bank2_ins2_sub (x w : Nat) (hx : x < 128) (hw : w < 128) :
    ∀ y ∈ w :: bank1 x, y ∈ bank2 (ins2 x w) := by
  intro y hy
  unfold bank2 ins2
  by_cases hwx : w ≤ x
  · simp only [hwx, ↓reduceIte, pack2_hi hx, pack2_lo hx]
    exact hy
  · simp only [hwx, ↓reduceIte, pack2_hi hw, pack2_lo hw]
    rcases List.mem_cons.mp hy with rfl | hy1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy2)

theorem pack3_extract {p q r : Nat} (hq : q < 128) (hr : r < 128) :
    (((((p <<< 7) ||| q) <<< 7) ||| r) >>> 14 = p) ∧
    ((((((p <<< 7) ||| q) <<< 7) ||| r) >>> 7) &&& 127 = q) ∧
    (((((p <<< 7) ||| q) <<< 7) ||| r) &&& 127 = r) := by
  have h1 : (((((p <<< 7) ||| q) <<< 7) ||| r) >>> 7) = (p <<< 7) ||| q := pack2_hi hr
  refine ⟨?_, ?_, pack2_lo hr⟩
  · have h14 : ∀ n : Nat, n >>> 14 = (n >>> 7) >>> 7 := by
      intro n; apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight]; congr 1; omega
    rw [h14, h1, pack2_hi hq]
  · rw [h1, pack2_lo hq]

theorem bank3_ins3_sub (c w : Nat) (hc : c < 16384) (hw : w < 128) :
    ∀ y ∈ w :: bank2 c, y ∈ bank3 (ins3 c w) := by
  intro y hy
  have ha : c >>> 7 < 128 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hb : c &&& 127 < 128 := by
    have : c &&& 127 ≤ 127 := Nat.and_le_right
    omega
  unfold bank3 ins3
  dsimp only
  by_cases h1 : w ≤ c >>> 7
  · simp only [h1, ↓reduceIte]
    obtain ⟨e1, e2, e3⟩ := pack3_extract (p := w) ha hb
    rw [e1, e2, e3]; exact hy
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w ≤ c &&& 127
    · simp only [h2, ↓reduceIte]
      obtain ⟨e1, e2, e3⟩ := pack3_extract (p := c >>> 7) hw hb
      rw [e1, e2, e3]
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy2)
    · simp only [h2, ↓reduceIte]
      obtain ⟨e1, e2, e3⟩ := pack3_extract (p := c >>> 7) hb hw
      rw [e1, e2, e3]
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hy2 with rfl | hy3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy3))

/-- Upper-triangular pair check on a list (checks every unordered pair including diagonal). -/
def allPairs (P : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: rest =>
    P a && rest.all (fun b => P (a &&& b) && P (a ||| b)) && allPairs P rest

theorem allPairs_sound {P : Nat → Bool} {L : List Nat} (h : allPairs P L = true) :
    (∀ a ∈ L, P a = true) ∧ (∀ a ∈ L, ∀ b ∈ L, P (a &&& b) = true ∧ P (a ||| b) = true) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨hPx, hrest⟩, htail⟩
    obtain ⟨ih1, ih2⟩ := ih htail
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | haxs
      · exact hPx
      · exact ih1 a haxs
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | haxs
      · rcases List.mem_cons.mp hb with rfl | hbxs
        · rw [Nat.and_self, Nat.or_self]; exact ⟨hPx, hPx⟩
        · exact hrest b hbxs
      · rcases List.mem_cons.mp hb with rfl | hbxs
        · rw [Nat.and_comm, Nat.or_comm]; exact hrest a haxs
        · exact ih2 a haxs b hbxs

/-- Check that every 1-step wire from `B` satisfies predicate `P`. -/
def allOneStep (B : List Nat) (P : Nat → Bool) : Bool :=
  B.all (fun a => P (127 ^^^ a)) && allPairs P B

theorem allOneStep_sound {B : List Nat} {P : Nat → Bool}
    (h : allOneStep B P = true) {w : Nat} (hw : OneStep B w) : P w = true := by
  unfold allOneStep at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hnot, hpairs⟩
  obtain ⟨hmem, hbin⟩ := allPairs_sound hpairs
  rcases hw with hwB | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact hmem w hwB
  · exact hnot a ha
  · exact (hbin a ha b hb).1
  · exact (hbin a ha b hb).2

/-- Check that `w` cannot reach target 13 in 1 step using `B` (and is not 13 itself). -/
def safeOneFrom (B : List Nat) (w : Nat) : Bool :=
  (w != 13) && ((127 ^^^ w) != 13) && B.all (fun x => ((w &&& x) != 13) && ((w ||| x) != 13))

/-- Check that `B` cannot reach target 13 in 0, 1, or 2 steps. -/
def safeBank (B : List Nat) : Bool :=
  allOneStep B (safeOneFrom B)

theorem safeBank_sound {B : List Nat} (hs : safeBank B = true) :
    (13 ∉ B) ∧
    (¬ OneStep B 13) ∧
    (∀ w, OneStep B w → ¬ OneStep (w :: B) 13) := by
  unfold safeBank at hs
  have hno1 : ¬ OneStep B 13 := by
    intro h1
    have hsw := allOneStep_sound hs h1
    unfold safeOneFrom at hsw
    simp at hsw
  have h13B : 13 ∉ B := fun hm => hno1 (Or.inl hm)
  refine ⟨h13B, hno1, ?_⟩
  intro w hw h2
  have hsw := allOneStep_sound hs hw
  unfold safeOneFrom at hsw
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hsw
  rcases hsw with ⟨⟨hw13, hwnot⟩, hwbin⟩
  rcases h2 with hmem | ⟨a, ha, haeq⟩ | ⟨a, ha, b, hb, hab⟩
  · rcases List.mem_cons.mp hmem with rfl | hmB
    · simp at hw13
    · exact h13B hmB
  · rcases List.mem_cons.mp ha with rfl | haB
    · rw [← haeq] at hwnot; simp at hwnot
    · exact hno1 (Or.inr (Or.inl ⟨a, haB, haeq⟩))
  · rcases List.mem_cons.mp ha with rfl | haB
    · rcases List.mem_cons.mp hb with rfl | hbB
      · rcases hab with h | h
        · rw [Nat.and_self] at h; rw [← h] at hw13; simp at hw13
        · rw [Nat.or_self] at h; rw [← h] at hw13; simp at hw13
      · have hx := (Bool.and_eq_true _ _).mp (hwbin b hbB)
        rcases hab with h | h
        · rw [← h] at hx; simp at hx
        · rw [← h] at hx; simp at hx
    · rcases List.mem_cons.mp hb with rfl | hbB
      · have hx := (Bool.and_eq_true _ _).mp (hwbin a haB)
        rcases hab with h | h
        · rw [Nat.and_comm] at h; rw [← h] at hx; simp at hx
        · rw [Nat.or_comm] at h; rw [← h] at hx; simp at hx
      · exact hno1 (Or.inr (Or.inr ⟨a, haB, b, hbB, hab⟩))

def L1Tree : BST := (BST.node 69 (BST.node 39 (BST.node 4 (BST.node 2 BST.leaf BST.leaf) (BST.node 16 BST.leaf BST.leaf)) (BST.node 63 (BST.node 43 BST.leaf BST.leaf) BST.leaf)) (BST.node 116 (BST.node 95 (BST.node 87 BST.leaf BST.leaf) BST.leaf) (BST.node 126 (BST.node 120 BST.leaf BST.leaf) BST.leaf)))

def L2Tree : BST := (BST.node 5079 (BST.node 628 (BST.node 376 (BST.node 319 (BST.node 290 (BST.node 260 (BST.node 254 BST.leaf BST.leaf) (BST.node 272 BST.leaf BST.leaf)) (BST.node 299 (BST.node 295 BST.leaf BST.leaf) BST.leaf)) (BST.node 343 (BST.node 342 (BST.node 325 BST.leaf BST.leaf) BST.leaf) (BST.node 372 (BST.node 351 BST.leaf BST.leaf) BST.leaf))) (BST.node 555 (BST.node 528 (BST.node 382 (BST.node 381 BST.leaf BST.leaf) (BST.node 427 BST.leaf BST.leaf)) (BST.node 551 (BST.node 548 BST.leaf BST.leaf) BST.leaf)) (BST.node 581 (BST.node 575 (BST.node 574 BST.leaf BST.leaf) BST.leaf) (BST.node 607 (BST.node 599 BST.leaf BST.leaf) BST.leaf)))) (BST.node 2135 (BST.node 2071 (BST.node 709 (BST.node 635 (BST.node 632 BST.leaf BST.leaf) (BST.node 638 BST.leaf BST.leaf)) (BST.node 1524 (BST.node 894 BST.leaf BST.leaf) BST.leaf)) (BST.node 2096 (BST.node 2091 (BST.node 2087 BST.leaf BST.leaf) BST.leaf) (BST.node 2117 (BST.node 2111 BST.leaf BST.leaf) BST.leaf))) (BST.node 2623 (BST.node 2168 (BST.node 2159 (BST.node 2143 BST.leaf BST.leaf) (BST.node 2164 BST.leaf BST.leaf)) (BST.node 2391 (BST.node 2174 BST.leaf BST.leaf) BST.leaf)) (BST.node 5035 (BST.node 4391 (BST.node 3423 BST.leaf BST.leaf) BST.leaf) (BST.node 5061 (BST.node 5055 BST.leaf BST.leaf) BST.leaf))))) (BST.node 8190 (BST.node 5591 (BST.node 5207 (BST.node 5111 (BST.node 5087 (BST.node 5080 BST.leaf BST.leaf) (BST.node 5108 BST.leaf BST.leaf)) (BST.node 5118 (BST.node 5112 BST.leaf BST.leaf) BST.leaf)) (BST.node 5563 (BST.node 5551 (BST.node 5419 BST.leaf BST.leaf) BST.leaf) (BST.node 5573 (BST.node 5567 BST.leaf BST.leaf) BST.leaf))) (BST.node 8128 (BST.node 5630 (BST.node 5620 (BST.node 5599 BST.leaf BST.leaf) (BST.node 5624 BST.leaf BST.leaf)) (BST.node 7288 (BST.node 6260 BST.leaf BST.leaf) BST.leaf)) (BST.node 8159 (BST.node 8151 (BST.node 8133 BST.leaf BST.leaf) BST.leaf) (BST.node 8184 (BST.node 8180 BST.leaf BST.leaf) BST.leaf)))) (BST.node 11255 (BST.node 8948 (BST.node 8919 (BST.node 8903 (BST.node 8773 BST.leaf BST.leaf) (BST.node 8917 BST.leaf BST.leaf)) (BST.node 8933 (BST.node 8927 BST.leaf BST.leaf) BST.leaf)) (BST.node 10360 (BST.node 8958 (BST.node 8952 BST.leaf BST.leaf) BST.leaf) (BST.node 11252 (BST.node 11231 BST.leaf BST.leaf) BST.leaf))) (BST.node 14967 (BST.node 12276 (BST.node 11262 (BST.node 11256 BST.leaf BST.leaf) BST.leaf) (BST.node 12286 (BST.node 12280 BST.leaf BST.leaf) BST.leaf)) (BST.node 15482 (BST.node 14974 (BST.node 14968 BST.leaf BST.leaf) BST.leaf) (BST.node 15486 (BST.node 15484 BST.leaf BST.leaf) BST.leaf))))))

def L3Sub0 : BST := (BST.node 34902 (BST.node 33342 (BST.node 27390 (BST.node 21502 (BST.node 17278 (BST.node 17022 (BST.node 16766 BST.leaf BST.leaf) BST.leaf) (BST.node 20734 (BST.node 18558 BST.leaf BST.leaf) BST.leaf)) (BST.node 24062 (BST.node 22014 (BST.node 21957 BST.leaf BST.leaf) BST.leaf) (BST.node 25342 (BST.node 24574 BST.leaf BST.leaf) BST.leaf))) (BST.node 33286 (BST.node 31358 (BST.node 28670 (BST.node 27646 BST.leaf BST.leaf) BST.leaf) (BST.node 33195 (BST.node 31870 BST.leaf BST.leaf) BST.leaf)) (BST.node 33316 (BST.node 33314 (BST.node 33296 BST.leaf BST.leaf) BST.leaf) (BST.node 33323 (BST.node 33319 BST.leaf BST.leaf) BST.leaf)))) (BST.node 33533 (BST.node 33396 (BST.node 33366 (BST.node 33349 (BST.node 33343 BST.leaf BST.leaf) BST.leaf) (BST.node 33375 (BST.node 33367 BST.leaf BST.leaf) BST.leaf)) (BST.node 33405 (BST.node 33403 (BST.node 33400 BST.leaf BST.leaf) BST.leaf) (BST.node 33477 (BST.node 33406 BST.leaf BST.leaf) BST.leaf))) (BST.node 34850 (BST.node 34292 (BST.node 33662 (BST.node 33622 BST.leaf BST.leaf) BST.leaf) (BST.node 34839 (BST.node 34834 BST.leaf BST.leaf) BST.leaf)) (BST.node 34864 (BST.node 34859 (BST.node 34855 BST.leaf BST.leaf) BST.leaf) (BST.node 34885 (BST.node 34879 BST.leaf BST.leaf) BST.leaf))))) (BST.node 37246 (BST.node 37159 (BST.node 34941 (BST.node 34927 (BST.node 34911 (BST.node 34903 BST.leaf BST.leaf) BST.leaf) (BST.node 34936 (BST.node 34932 BST.leaf BST.leaf) BST.leaf)) (BST.node 35159 (BST.node 35158 (BST.node 34942 BST.leaf BST.leaf) BST.leaf) (BST.node 36191 (BST.node 35391 BST.leaf BST.leaf) BST.leaf))) (BST.node 37213 (BST.node 37189 (BST.node 37183 (BST.node 37163 BST.leaf BST.leaf) BST.leaf) (BST.node 37207 (BST.node 37206 BST.leaf BST.leaf) BST.leaf)) (BST.node 37238 (BST.node 37236 (BST.node 37215 BST.leaf BST.leaf) BST.leaf) (BST.node 37245 (BST.node 37240 BST.leaf BST.leaf) BST.leaf)))) (BST.node 37886 (BST.node 37848 (BST.node 37829 (BST.node 37823 (BST.node 37803 BST.leaf BST.leaf) BST.leaf) (BST.node 37847 (BST.node 37846 BST.leaf BST.leaf) BST.leaf)) (BST.node 37879 (BST.node 37876 (BST.node 37855 BST.leaf BST.leaf) BST.leaf) (BST.node 37885 (BST.node 37880 BST.leaf BST.leaf) BST.leaf))) (BST.node 38335 (BST.node 38187 (BST.node 38102 (BST.node 37975 BST.leaf BST.leaf) BST.leaf) (BST.node 38331 (BST.node 38319 BST.leaf BST.leaf) BST.leaf)) (BST.node 38359 (BST.node 38358 (BST.node 38341 BST.leaf BST.leaf) BST.leaf) (BST.node 38388 (BST.node 38367 BST.leaf BST.leaf) BST.leaf))))))
def L3Sub1 : BST := (BST.node 47742 (BST.node 41725 (BST.node 40952 (BST.node 40896 (BST.node 39028 (BST.node 38398 (BST.node 38397 BST.leaf BST.leaf) BST.leaf) (BST.node 40061 (BST.node 40056 BST.leaf BST.leaf) BST.leaf)) (BST.node 40919 (BST.node 40918 (BST.node 40901 BST.leaf BST.leaf) BST.leaf) (BST.node 40948 (BST.node 40927 BST.leaf BST.leaf) BST.leaf))) (BST.node 41686 (BST.node 41541 (BST.node 40958 (BST.node 40957 BST.leaf BST.leaf) BST.leaf) (BST.node 41685 (BST.node 41671 BST.leaf BST.leaf) BST.leaf)) (BST.node 41701 (BST.node 41695 (BST.node 41687 BST.leaf BST.leaf) BST.leaf) (BST.node 41720 (BST.node 41716 BST.leaf BST.leaf) BST.leaf)))) (BST.node 44023 (BST.node 43894 (BST.node 43863 (BST.node 43128 (BST.node 41726 BST.leaf BST.leaf) BST.leaf) (BST.node 43892 (BST.node 43871 BST.leaf BST.leaf) BST.leaf)) (BST.node 43902 (BST.node 43901 (BST.node 43896 BST.leaf BST.leaf) BST.leaf) (BST.node 44020 (BST.node 43999 BST.leaf BST.leaf) BST.leaf))) (BST.node 45053 (BST.node 44030 (BST.node 44029 (BST.node 44024 BST.leaf BST.leaf) BST.leaf) (BST.node 45048 (BST.node 45044 BST.leaf BST.leaf) BST.leaf)) (BST.node 47735 (BST.node 47734 (BST.node 45054 BST.leaf BST.leaf) BST.leaf) (BST.node 47741 (BST.node 47736 BST.leaf BST.leaf) BST.leaf))))) (BST.node 66245 (BST.node 54571 (BST.node 49707 (BST.node 48253 (BST.node 48252 (BST.node 48250 BST.leaf BST.leaf) BST.leaf) (BST.node 48894 (BST.node 48254 BST.leaf BST.leaf) BST.leaf)) (BST.node 51243 (BST.node 50676 (BST.node 49787 BST.leaf BST.leaf) BST.leaf) (BST.node 54187 (BST.node 53675 BST.leaf BST.leaf) BST.leaf))) (BST.node 54751 (BST.node 54719 (BST.node 54715 (BST.node 54703 BST.leaf BST.leaf) BST.leaf) (BST.node 54743 (BST.node 54725 BST.leaf BST.leaf) BST.leaf)) (BST.node 54780 (BST.node 54776 (BST.node 54772 BST.leaf BST.leaf) BST.leaf) (BST.node 64636 (BST.node 54782 BST.leaf BST.leaf) BST.leaf)))) (BST.node 67653 (BST.node 67620 (BST.node 67060 (BST.node 66430 (BST.node 66366 BST.leaf BST.leaf) BST.leaf) (BST.node 67607 (BST.node 67604 BST.leaf BST.leaf) BST.leaf)) (BST.node 67632 (BST.node 67627 (BST.node 67623 BST.leaf BST.leaf) BST.leaf) (BST.node 67647 (BST.node 67646 BST.leaf BST.leaf) BST.leaf))) (BST.node 67707 (BST.node 67695 (BST.node 67679 (BST.node 67671 BST.leaf BST.leaf) BST.leaf) (BST.node 67704 (BST.node 67700 BST.leaf BST.leaf) BST.leaf)) (BST.node 68158 (BST.node 67927 (BST.node 67710 BST.leaf BST.leaf) BST.leaf) (BST.node 68159 BST.leaf BST.leaf))))))
def L3Sub2 : BST := (BST.node 73595 (BST.node 70651 (BST.node 70267 (BST.node 70213 (BST.node 70187 (BST.node 70183 (BST.node 69927 BST.leaf BST.leaf) BST.leaf) (BST.node 70207 (BST.node 70206 BST.leaf BST.leaf) BST.leaf)) (BST.node 70239 (BST.node 70235 (BST.node 70231 BST.leaf BST.leaf) BST.leaf) (BST.node 70264 (BST.node 70260 BST.leaf BST.leaf) BST.leaf))) (BST.node 70615 (BST.node 70590 (BST.node 70571 (BST.node 70270 BST.leaf BST.leaf) BST.leaf) (BST.node 70597 (BST.node 70591 BST.leaf BST.leaf) BST.leaf)) (BST.node 70644 (BST.node 70623 (BST.node 70616 BST.leaf BST.leaf) BST.leaf) (BST.node 70648 (BST.node 70647 BST.leaf BST.leaf) BST.leaf)))) (BST.node 71160 (BST.node 71102 (BST.node 70955 (BST.node 70743 (BST.node 70654 BST.leaf BST.leaf) BST.leaf) (BST.node 71099 (BST.node 71087 BST.leaf BST.leaf) BST.leaf)) (BST.node 71127 (BST.node 71109 (BST.node 71103 BST.leaf BST.leaf) BST.leaf) (BST.node 71156 (BST.node 71135 BST.leaf BST.leaf) BST.leaf))) (BST.node 73537 (BST.node 71796 (BST.node 71166 (BST.node 71163 BST.leaf BST.leaf) BST.leaf) (BST.node 73535 (BST.node 72824 BST.leaf BST.leaf) BST.leaf)) (BST.node 73567 (BST.node 73559 (BST.node 73541 BST.leaf BST.leaf) BST.leaf) (BST.node 73592 (BST.node 73588 BST.leaf BST.leaf) BST.leaf))))) (BST.node 76791 (BST.node 74453 (BST.node 73716 (BST.node 73669 (BST.node 73664 (BST.node 73598 BST.leaf BST.leaf) BST.leaf) (BST.node 73695 (BST.node 73687 BST.leaf BST.leaf) BST.leaf)) (BST.node 73726 (BST.node 73723 (BST.node 73720 BST.leaf BST.leaf) BST.leaf) (BST.node 74439 (BST.node 74309 BST.leaf BST.leaf) BST.leaf))) (BST.node 74491 (BST.node 74469 (BST.node 74463 (BST.node 74455 BST.leaf BST.leaf) BST.leaf) (BST.node 74488 (BST.node 74484 BST.leaf BST.leaf) BST.leaf)) (BST.node 75899 (BST.node 75896 (BST.node 74494 BST.leaf BST.leaf) BST.leaf) (BST.node 76788 (BST.node 76767 BST.leaf BST.leaf) BST.leaf)))) (BST.node 81018 (BST.node 77819 (BST.node 76798 (BST.node 76795 (BST.node 76792 BST.leaf BST.leaf) BST.leaf) (BST.node 77816 (BST.node 77812 BST.leaf BST.leaf) BST.leaf)) (BST.node 80504 (BST.node 80503 (BST.node 77822 BST.leaf BST.leaf) BST.leaf) (BST.node 80510 (BST.node 80507 BST.leaf BST.leaf) BST.leaf))) (BST.node 86725 (BST.node 81022 (BST.node 81020 (BST.node 81019 BST.leaf BST.leaf) BST.leaf) (BST.node 84037 (BST.node 81406 BST.leaf BST.leaf) BST.leaf)) (BST.node 90053 (BST.node 87493 (BST.node 86981 BST.leaf BST.leaf) BST.leaf) (BST.node 90823 (BST.node 90693 BST.leaf BST.leaf) BST.leaf))))))
def L3Sub3 : BST := (BST.node 265151 (BST.node 146039 (BST.node 103934 (BST.node 90874 (BST.node 90853 (BST.node 90847 (BST.node 90839 BST.leaf BST.leaf) BST.leaf) (BST.node 90872 (BST.node 90868 BST.leaf BST.leaf) BST.leaf)) (BST.node 100478 (BST.node 97402 (BST.node 90878 BST.leaf BST.leaf) BST.leaf) (BST.node 103422 (BST.node 103294 BST.leaf BST.leaf) BST.leaf))) (BST.node 110590 (BST.node 107262 (BST.node 106494 (BST.node 106366 BST.leaf BST.leaf) BST.leaf) (BST.node 109566 (BST.node 109438 BST.leaf BST.leaf) BST.leaf)) (BST.node 113918 (BST.node 113790 (BST.node 113278 BST.leaf BST.leaf) BST.leaf) (BST.node 142327 (BST.node 136183 BST.leaf BST.leaf) BST.leaf)))) (BST.node 192500 (BST.node 185844 (BST.node 182388 (BST.node 182260 (BST.node 165364 BST.leaf BST.leaf) BST.leaf) (BST.node 185823 (BST.node 185332 BST.leaf BST.leaf) BST.leaf)) (BST.node 188404 (BST.node 187892 (BST.node 186484 BST.leaf BST.leaf) BST.leaf) (BST.node 191476 (BST.node 189172 BST.leaf BST.leaf) BST.leaf))) (BST.node 264727 (BST.node 195198 (BST.node 195192 (BST.node 195191 BST.leaf BST.leaf) BST.leaf) (BST.node 264535 (BST.node 264471 BST.leaf BST.leaf) BST.leaf)) (BST.node 265131 (BST.node 265127 (BST.node 264767 BST.leaf BST.leaf) BST.leaf) (BST.node 265143 (BST.node 265136 BST.leaf BST.leaf) BST.leaf))))) (BST.node 267351 (BST.node 267184 (BST.node 265204 (BST.node 265183 (BST.node 265175 (BST.node 265157 BST.leaf BST.leaf) BST.leaf) (BST.node 265199 (BST.node 265192 BST.leaf BST.leaf) BST.leaf)) (BST.node 265567 (BST.node 265214 (BST.node 265208 BST.leaf BST.leaf) BST.leaf) (BST.node 267179 (BST.node 266535 BST.leaf BST.leaf) BST.leaf))) (BST.node 267231 (BST.node 267205 (BST.node 267199 (BST.node 267191 BST.leaf BST.leaf) BST.leaf) (BST.node 267224 (BST.node 267223 BST.leaf BST.leaf) BST.leaf)) (BST.node 267255 (BST.node 267252 (BST.node 267247 BST.leaf BST.leaf) BST.leaf) (BST.node 267262 (BST.node 267256 BST.leaf BST.leaf) BST.leaf)))) (BST.node 267768 (BST.node 267711 (BST.node 267695 (BST.node 267631 (BST.node 267563 BST.leaf BST.leaf) BST.leaf) (BST.node 267707 (BST.node 267696 BST.leaf BST.leaf) BST.leaf)) (BST.node 267743 (BST.node 267735 (BST.node 267717 BST.leaf BST.leaf) BST.leaf) (BST.node 267764 (BST.node 267759 BST.leaf BST.leaf) BST.leaf))) (BST.node 268375 (BST.node 268351 (BST.node 268343 (BST.node 267774 BST.leaf BST.leaf) BST.leaf) (BST.node 268367 (BST.node 268357 BST.leaf BST.leaf) BST.leaf)) (BST.node 268404 (BST.node 268399 (BST.node 268383 BST.leaf BST.leaf) BST.leaf) (BST.node 268408 BST.leaf BST.leaf))))))
def L3Sub4 : BST := (BST.node 306007 (BST.node 273396 (BST.node 271047 (BST.node 270319 (BST.node 270277 (BST.node 270272 (BST.node 269432 BST.leaf BST.leaf) BST.leaf) (BST.node 270303 (BST.node 270295 BST.leaf BST.leaf) BST.leaf)) (BST.node 270334 (BST.node 270328 (BST.node 270324 BST.leaf BST.leaf) BST.leaf) (BST.node 270959 (BST.node 270917 BST.leaf BST.leaf) BST.leaf))) (BST.node 271092 (BST.node 271071 (BST.node 271063 (BST.node 271061 BST.leaf BST.leaf) BST.leaf) (BST.node 271087 (BST.node 271077 BST.leaf BST.leaf) BST.leaf)) (BST.node 272504 (BST.node 271102 (BST.node 271096 BST.leaf BST.leaf) BST.leaf) (BST.node 273391 (BST.node 273375 BST.leaf BST.leaf) BST.leaf)))) (BST.node 277112 (BST.node 274424 (BST.node 273406 (BST.node 273400 (BST.node 273399 BST.leaf BST.leaf) BST.leaf) (BST.node 274420 (BST.node 274415 BST.leaf BST.leaf) BST.leaf)) (BST.node 276472 (BST.node 276468 (BST.node 274430 BST.leaf BST.leaf) BST.leaf) (BST.node 277111 (BST.node 276478 BST.leaf BST.leaf) BST.leaf))) (BST.node 299991 (BST.node 277628 (BST.node 277626 (BST.node 277118 BST.leaf BST.leaf) BST.leaf) (BST.node 297943 (BST.node 277630 BST.leaf BST.leaf) BST.leaf)) (BST.node 301399 (BST.node 300503 (BST.node 300119 BST.leaf BST.leaf) BST.leaf) (BST.node 303831 (BST.node 303063 BST.leaf BST.leaf) BST.leaf))))) (BST.node 431583 (BST.node 335808 (BST.node 306174 (BST.node 306164 (BST.node 306157 (BST.node 306143 BST.leaf BST.leaf) BST.leaf) (BST.node 306168 (BST.node 306167 BST.leaf BST.leaf) BST.leaf)) (BST.node 333247 (BST.node 332735 (BST.node 330687 BST.leaf BST.leaf) BST.leaf) (BST.node 335679 (BST.node 334399 BST.leaf BST.leaf) BST.leaf))) (BST.node 335864 (BST.node 335839 (BST.node 335831 (BST.node 335813 BST.leaf BST.leaf) BST.leaf) (BST.node 335860 (BST.node 335851 BST.leaf BST.leaf) BST.leaf)) (BST.node 398296 (BST.node 384983 (BST.node 335870 BST.leaf BST.leaf) BST.leaf) (BST.node 431071 (BST.node 430047 BST.leaf BST.leaf) BST.leaf)))) (BST.node 562111 (BST.node 438245 (BST.node 434917 (BST.node 434911 (BST.node 434143 BST.leaf BST.leaf) BST.leaf) (BST.node 438111 (BST.node 437215 BST.leaf BST.leaf) BST.leaf)) (BST.node 438270 (BST.node 438264 (BST.node 438260 BST.leaf BST.leaf) BST.leaf) (BST.node 562091 (BST.node 516063 BST.leaf BST.leaf) BST.leaf))) (BST.node 562164 (BST.node 562136 (BST.node 562135 (BST.node 562117 BST.leaf BST.leaf) BST.leaf) (BST.node 562143 (BST.node 562141 BST.leaf BST.leaf) BST.leaf)) (BST.node 562168 (BST.node 562167 (BST.node 562166 BST.leaf BST.leaf) BST.leaf) (BST.node 578475 (BST.node 562174 BST.leaf BST.leaf) BST.leaf))))))
def L3Sub5 : BST := (BST.node 650335 (BST.node 647159 (BST.node 644599 (BST.node 644543 (BST.node 644395 (BST.node 644183 (BST.node 627710 BST.leaf BST.leaf) BST.leaf) (BST.node 644539 (BST.node 644527 BST.leaf BST.leaf) BST.leaf)) (BST.node 644568 (BST.node 644567 (BST.node 644549 BST.leaf BST.leaf) BST.leaf) (BST.node 644596 (BST.node 644575 BST.leaf BST.leaf) BST.leaf))) (BST.node 647104 (BST.node 645236 (BST.node 644606 (BST.node 644600 BST.leaf BST.leaf) BST.leaf) (BST.node 646264 (BST.node 645495 BST.leaf BST.leaf) BST.leaf)) (BST.node 647128 (BST.node 647127 (BST.node 647109 BST.leaf BST.leaf) BST.leaf) (BST.node 647156 (BST.node 647135 BST.leaf BST.leaf) BST.leaf)))) (BST.node 647927 (BST.node 647895 (BST.node 647749 (BST.node 647166 (BST.node 647160 BST.leaf BST.leaf) BST.leaf) (BST.node 647893 (BST.node 647879 BST.leaf BST.leaf) BST.leaf)) (BST.node 647909 (BST.node 647903 (BST.node 647896 BST.leaf BST.leaf) BST.leaf) (BST.node 647924 (BST.node 647911 BST.leaf BST.leaf) BST.leaf))) (BST.node 650207 (BST.node 649304 (BST.node 647934 (BST.node 647928 BST.leaf BST.leaf) BST.leaf) (BST.node 650200 (BST.node 649336 BST.leaf BST.leaf) BST.leaf)) (BST.node 650232 (BST.node 650231 (BST.node 650228 BST.leaf BST.leaf) BST.leaf) (BST.node 650332 (BST.node 650238 BST.leaf BST.leaf) BST.leaf))))) (BST.node 666612 (BST.node 653950 (BST.node 651252 (BST.node 650360 (BST.node 650359 (BST.node 650356 BST.leaf BST.leaf) BST.leaf) (BST.node 650366 (BST.node 650362 BST.leaf BST.leaf) BST.leaf)) (BST.node 651262 (BST.node 651256 (BST.node 651255 BST.leaf BST.leaf) BST.leaf) (BST.node 653944 (BST.node 653943 BST.leaf BST.leaf) BST.leaf))) (BST.node 660951 (BST.node 654458 (BST.node 654334 (BST.node 654328 BST.leaf BST.leaf) BST.leaf) (BST.node 654462 (BST.node 654460 BST.leaf BST.leaf) BST.leaf)) (BST.node 663511 (BST.node 661463 (BST.node 660984 BST.leaf BST.leaf) BST.leaf) (BST.node 666591 (BST.node 664279 BST.leaf BST.leaf) BST.leaf)))) (BST.node 693748 (BST.node 693691 (BST.node 666620 (BST.node 666616 (BST.node 666615 BST.leaf BST.leaf) BST.leaf) (BST.node 693679 (BST.node 666622 BST.leaf BST.leaf) BST.leaf)) (BST.node 693717 (BST.node 693701 (BST.node 693695 BST.leaf BST.leaf) BST.leaf) (BST.node 693727 (BST.node 693719 BST.leaf BST.leaf) BST.leaf))) (BST.node 710597 (BST.node 697045 (BST.node 693758 (BST.node 693752 BST.leaf BST.leaf) BST.leaf) (BST.node 710591 (BST.node 710587 BST.leaf BST.leaf) BST.leaf)) (BST.node 710623 (BST.node 710615 (BST.node 710608 BST.leaf BST.leaf) BST.leaf) (BST.node 710644 BST.leaf BST.leaf))))))
def L3Sub6 : BST := (BST.node 795380 (BST.node 713445 (BST.node 712640 (BST.node 712133 (BST.node 711800 (BST.node 710772 (BST.node 710654 BST.leaf BST.leaf) BST.leaf) (BST.node 712132 (BST.node 712127 BST.leaf BST.leaf) BST.leaf)) (BST.node 712180 (BST.node 712159 (BST.node 712151 BST.leaf BST.leaf) BST.leaf) (BST.node 712190 (BST.node 712184 BST.leaf BST.leaf) BST.leaf))) (BST.node 712702 (BST.node 712671 (BST.node 712663 (BST.node 712645 BST.leaf BST.leaf) BST.leaf) (BST.node 712696 (BST.node 712692 BST.leaf BST.leaf) BST.leaf)) (BST.node 713429 (BST.node 713415 (BST.node 713285 BST.leaf BST.leaf) BST.leaf) (BST.node 713439 (BST.node 713431 BST.leaf BST.leaf) BST.leaf)))) (BST.node 716792 (BST.node 715743 (BST.node 713464 (BST.node 713460 (BST.node 713455 BST.leaf BST.leaf) BST.leaf) (BST.node 714872 (BST.node 713470 BST.leaf BST.leaf) BST.leaf)) (BST.node 715768 (BST.node 715767 (BST.node 715764 BST.leaf BST.leaf) BST.leaf) (BST.node 716788 (BST.node 715774 BST.leaf BST.leaf) BST.leaf))) (BST.node 719995 (BST.node 719480 (BST.node 719479 (BST.node 716798 BST.leaf BST.leaf) BST.leaf) (BST.node 719994 (BST.node 719486 BST.leaf BST.leaf) BST.leaf)) (BST.node 780408 (BST.node 719998 (BST.node 719996 BST.leaf BST.leaf) BST.leaf) (BST.node 794612 (BST.node 793588 BST.leaf BST.leaf) BST.leaf))))) (BST.node 1040455 (BST.node 926456 (BST.node 801406 (BST.node 798708 (BST.node 797684 (BST.node 796660 BST.leaf BST.leaf) BST.leaf) (BST.node 801400 (BST.node 801399 BST.leaf BST.leaf) BST.leaf)) (BST.node 860148 (BST.node 834167 (BST.node 830455 BST.leaf BST.leaf) BST.leaf) (BST.node 926407 (BST.node 925688 BST.leaf BST.leaf) BST.leaf))) (BST.node 932986 (BST.node 928760 (BST.node 927864 (BST.node 926712 BST.leaf BST.leaf) BST.leaf) (BST.node 932472 (BST.node 929784 BST.leaf BST.leaf) BST.leaf)) (BST.node 975429 (BST.node 932990 (BST.node 932988 BST.leaf BST.leaf) BST.leaf) (BST.node 1040453 (BST.node 1023998 BST.leaf BST.leaf) BST.leaf)))) (BST.node 1041119 (BST.node 1040506 (BST.node 1040480 (BST.node 1040479 (BST.node 1040471 BST.leaf BST.leaf) BST.leaf) (BST.node 1040504 (BST.node 1040500 BST.leaf BST.leaf) BST.leaf)) (BST.node 1041095 (BST.node 1040965 (BST.node 1040510 BST.leaf BST.leaf) BST.leaf) (BST.node 1041111 (BST.node 1041109 BST.leaf BST.leaf) BST.leaf))) (BST.node 1043423 (BST.node 1041144 (BST.node 1041140 (BST.node 1041125 BST.leaf BST.leaf) BST.leaf) (BST.node 1042552 (BST.node 1041150 BST.leaf BST.leaf) BST.leaf)) (BST.node 1043448 (BST.node 1043447 (BST.node 1043444 BST.leaf BST.leaf) BST.leaf) (BST.node 1043454 BST.leaf BST.leaf))))))
def L3Sub7 : BST := (BST.node 1143544 (BST.node 1139700 (BST.node 1123031 (BST.node 1047674 (BST.node 1047159 (BST.node 1044478 (BST.node 1044472 BST.leaf BST.leaf) BST.leaf) (BST.node 1047166 (BST.node 1047160 BST.leaf BST.leaf) BST.leaf)) (BST.node 1057528 (BST.node 1047678 (BST.node 1047676 BST.leaf BST.leaf) BST.leaf) (BST.node 1123029 (BST.node 1123015 BST.leaf BST.leaf) BST.leaf))) (BST.node 1123070 (BST.node 1123045 (BST.node 1123044 (BST.node 1123039 BST.leaf BST.leaf) BST.leaf) (BST.node 1123064 (BST.node 1123060 BST.leaf BST.leaf) BST.leaf)) (BST.node 1139679 (BST.node 1139671 (BST.node 1139669 BST.leaf BST.leaf) BST.leaf) (BST.node 1139687 (BST.node 1139685 BST.leaf BST.leaf) BST.leaf)))) (BST.node 1141733 (BST.node 1141477 (BST.node 1140856 (BST.node 1139710 (BST.node 1139704 BST.leaf BST.leaf) BST.leaf) (BST.node 1141471 (BST.node 1141463 BST.leaf BST.leaf) BST.leaf)) (BST.node 1141496 (BST.node 1141493 (BST.node 1141492 BST.leaf BST.leaf) BST.leaf) (BST.node 1141727 (BST.node 1141502 BST.leaf BST.leaf) BST.leaf))) (BST.node 1142772 (BST.node 1141752 (BST.node 1141751 (BST.node 1141748 BST.leaf BST.leaf) BST.leaf) (BST.node 1142757 (BST.node 1141758 BST.leaf BST.leaf) BST.leaf)) (BST.node 1143527 (BST.node 1142782 (BST.node 1142776 BST.leaf BST.leaf) BST.leaf) (BST.node 1143541 (BST.node 1143540 BST.leaf BST.leaf) BST.leaf))))) (BST.node 1440382 (BST.node 1325176 (BST.node 1145978 (BST.node 1145463 (BST.node 1145461 (BST.node 1143550 BST.leaf BST.leaf) BST.leaf) (BST.node 1145470 (BST.node 1145464 BST.leaf BST.leaf) BST.leaf)) (BST.node 1145982 (BST.node 1145981 (BST.node 1145980 BST.leaf BST.leaf) BST.leaf) (BST.node 1323000 (BST.node 1321976 BST.leaf BST.leaf) BST.leaf))) (BST.node 1437684 (BST.node 1326204 (BST.node 1326202 (BST.node 1325688 BST.leaf BST.leaf) BST.leaf) (BST.node 1420286 (BST.node 1326206 BST.leaf BST.leaf) BST.leaf)) (BST.node 1437694 (BST.node 1437688 (BST.node 1437687 BST.leaf BST.leaf) BST.leaf) (BST.node 1440376 (BST.node 1440375 BST.leaf BST.leaf) BST.leaf)))) (BST.node 1571964 (BST.node 1454072 (BST.node 1440890 (BST.node 1440766 (BST.node 1440760 BST.leaf BST.leaf) BST.leaf) (BST.node 1440894 (BST.node 1440892 BST.leaf BST.leaf) BST.leaf)) (BST.node 1571448 (BST.node 1571447 (BST.node 1552382 BST.leaf BST.leaf) BST.leaf) (BST.node 1571962 (BST.node 1571454 BST.leaf BST.leaf) BST.leaf))) (BST.node 1916028 (BST.node 1915896 (BST.node 1849976 (BST.node 1571966 BST.leaf BST.leaf) BST.leaf) (BST.node 1916026 (BST.node 1915902 BST.leaf BST.leaf) BST.leaf)) (BST.node 1981822 (BST.node 1981820 (BST.node 1916030 BST.leaf BST.leaf) BST.leaf) (BST.node 1982078 BST.leaf BST.leaf))))))

def L3Tree : BST :=
  BST.node 268414
    (BST.node 68959 (BST.node 38392 L3Sub0 L3Sub1) (BST.node 90837 L3Sub2 L3Sub3))
    (BST.node 710648 (BST.node 594932 L3Sub4 L3Sub5) (BST.node 1044468 L3Sub6 L3Sub7))

def check01 : Bool :=
  allOneStep baseBank (fun w => baseBank.contains w || L1Tree.mem (ins1 w))

def check12Node (c : Nat) : Bool :=
  let B := bank1 c
  (c < 128) && allOneStep B (fun w => (w < 128) && (B.contains w || L2Tree.mem (ins2 c w)))

def check23Node (c : Nat) : Bool :=
  let B := bank2 c
  (c < 16384) && allOneStep B (fun w => (w < 128) && (B.contains w || L3Tree.mem (ins3 c w)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_check01 : check01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_check12 : L1Tree.all check12Node = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_check23 : L2Tree.all check23Node = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe0 : safeBank baseBank = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe1 : L1Tree.all (fun c => safeBank (bank1 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe2 : L2Tree.all (fun c => safeBank (bank2 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_0 : L3Sub0.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_1 : L3Sub1.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_2 : L3Sub2.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_3 : L3Sub3.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_4 : L3Sub4.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_5 : L3Sub5.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_6 : L3Sub6.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_7 : L3Sub7.all (fun c => safeBank (bank3 c)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_safe3_roots :
    safeBank (bank3 268414) = true ∧ safeBank (bank3 68959) = true ∧
    safeBank (bank3 710648) = true ∧ safeBank (bank3 38392) = true ∧
    safeBank (bank3 90837) = true ∧ safeBank (bank3 594932) = true ∧
    safeBank (bank3 1044468) = true := by decide +kernel

theorem h_safe3 : L3Tree.all (fun c => safeBank (bank3 c)) = true := by
  obtain ⟨hr0, hrL, hrR, hrLL, hrLR, hrRL, hrRR⟩ := h_safe3_roots
  simp only [L3Tree, BST.all, hr0, hrL, hrR, hrLL, hrLR, hrRL, hrRR,
    h_safe3_0, h_safe3_1, h_safe3_2, h_safe3_3, h_safe3_4, h_safe3_5, h_safe3_6, h_safe3_7,
    Bool.and_self]

theorem step01 {w : Nat} (hw : OneStep baseBank w) :
    w ∈ baseBank ∨ ∃ c, L1Tree.mem c = true ∧ ∀ y ∈ w :: baseBank, y ∈ bank1 c := by
  have h := allOneStep_sound h_check01 hw
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Or.inl (List.contains_iff_mem.mp h1)
  · exact Or.inr ⟨w, h2, fun y hy => hy⟩

theorem step12 {c : Nat} (hc : L1Tree.mem c = true) {w : Nat} (hw : OneStep (bank1 c) w) :
    w ∈ bank1 c ∨ ∃ c', L2Tree.mem c' = true ∧ ∀ y ∈ w :: bank1 c, y ∈ bank2 c' := by
  have hrec := BST.all_mem h_check12 hc
  unfold check12Node at hrec
  rw [Bool.and_eq_true] at hrec
  rcases hrec with ⟨hclt, hall⟩
  have hclt' : c < 128 := of_decide_eq_true hclt
  have h := allOneStep_sound hall hw
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hwlt, hor⟩
  have hwlt' : w < 128 := of_decide_eq_true hwlt
  rcases Bool.or_eq_true_iff.mp hor with h1 | h2
  · exact Or.inl (List.contains_iff_mem.mp h1)
  · exact Or.inr ⟨ins2 c w, h2, bank2_ins2_sub c w hclt' hwlt'⟩

theorem step23 {c : Nat} (hc : L2Tree.mem c = true) {w : Nat} (hw : OneStep (bank2 c) w) :
    w ∈ bank2 c ∨ ∃ c', L3Tree.mem c' = true ∧ ∀ y ∈ w :: bank2 c, y ∈ bank3 c' := by
  have hrec := BST.all_mem h_check23 hc
  unfold check23Node at hrec
  rw [Bool.and_eq_true] at hrec
  rcases hrec with ⟨hclt, hall⟩
  have hclt' : c < 16384 := of_decide_eq_true hclt
  have h := allOneStep_sound hall hw
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hwlt, hor⟩
  have hwlt' : w < 128 := of_decide_eq_true hwlt
  rcases Bool.or_eq_true_iff.mp hor with h1 | h2
  · exact Or.inl (List.contains_iff_mem.mp h1)
  · exact Or.inr ⟨ins3 c w, h2, bank3_ins3_sub c w hclt' hwlt'⟩

/-- Every valid bank at depth ≤ 3 is in one of L0, L1Tree, L2Tree, L3Tree. -/
def BankLe3 (B : List Nat) : Prop :=
  B = baseBank ∨
  (∃ c, L1Tree.mem c = true ∧ B = bank1 c) ∨
  (∃ c, L2Tree.mem c = true ∧ B = bank2 c) ∨
  (∃ c, L3Tree.mem c = true ∧ B = bank3 c)

theorem bankLe3_safe {B : List Nat} (hB : BankLe3 B) : safeBank B = true := by
  rcases hB with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact h_safe0
  · exact BST.all_mem h_safe1 hc
  · exact BST.all_mem h_safe2 hc
  · exact BST.all_mem h_safe3 hc

theorem bankLe3_0_127 {B : List Nat} (hB : BankLe3 B) : 0 ∈ B ∧ 127 ∈ B := by
  rcases hB with rfl | ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ <;>
    simp [bank1, bank2, bank3, baseBank]

theorem after_le3 (gs : List Gate)
    (hfg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hlen : gs.length ≤ 3) :
    ∃ B, BankLe3 B ∧ InBank B gs := by
  cases gs with
  | nil => exact ⟨baseBank, Or.inl rfl, inBank_nil⟩
  | cons g1 gs1 =>
    have h1 := hfg g1 List.mem_cons_self
    obtain ⟨w1, hw1, hi1⟩ := inBank_append_gate (by decide : 0 ∈ baseBank)
      (by decide : 127 ∈ baseBank) inBank_nil g1 h1.1 h1.2
    have hB1 : ∃ B1, (B1 = baseBank ∨ ∃ c, L1Tree.mem c = true ∧ B1 = bank1 c) ∧ InBank B1 [g1] := by
      rcases step01 hw1 with hmem | ⟨c1, hc1, hsub⟩
      · exact ⟨baseBank, Or.inl rfl, inBank_mono (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi1⟩
      · exact ⟨bank1 c1, Or.inr ⟨c1, hc1, rfl⟩, inBank_mono hsub hi1⟩
    obtain ⟨B1, hB1k, hI1⟩ := hB1
    cases gs1 with
    | nil =>
      refine ⟨B1, ?_, hI1⟩
      rcases hB1k with rfl | ⟨c, hc, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
    | cons g2 gs2 =>
      have h2 := hfg g2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have h0127_1 : 0 ∈ B1 ∧ 127 ∈ B1 := by
        rcases hB1k with rfl | ⟨c, _, rfl⟩ <;> simp [bank1, baseBank]
      obtain ⟨w2, hw2, hi2⟩ := inBank_append_gate h0127_1.1 h0127_1.2 hI1 g2 h2.1 h2.2
      have hB2 : ∃ B2, (B2 = baseBank ∨ (∃ c, L1Tree.mem c = true ∧ B2 = bank1 c) ∨
          (∃ c, L2Tree.mem c = true ∧ B2 = bank2 c)) ∧ InBank B2 [g1, g2] := by
        rcases hB1k with rfl | ⟨c1, hc1, rfl⟩
        · rcases step01 hw2 with hmem | ⟨c', hc', hsub⟩
          · exact ⟨baseBank, Or.inl rfl, inBank_mono (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi2⟩
          · exact ⟨bank1 c', Or.inr (Or.inl ⟨c', hc', rfl⟩), inBank_mono hsub hi2⟩
        · rcases step12 hc1 hw2 with hmem | ⟨c', hc', hsub⟩
          · exact ⟨bank1 c1, Or.inr (Or.inl ⟨c1, hc1, rfl⟩), inBank_mono (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi2⟩
          · exact ⟨bank2 c', Or.inr (Or.inr ⟨c', hc', rfl⟩), inBank_mono hsub hi2⟩
      obtain ⟨B2, hB2k, hI2⟩ := hB2
      cases gs2 with
      | nil =>
        refine ⟨B2, ?_, hI2⟩
        rcases hB2k with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))
      | cons g3 gs3 =>
        cases gs3 with
        | cons _ _ => simp at hlen; omega
        | nil =>
          have h3 := hfg g3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have h0127_2 : 0 ∈ B2 ∧ 127 ∈ B2 := by
            rcases hB2k with rfl | ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ <;> simp [bank1, bank2, baseBank]
          obtain ⟨w3, hw3, hi3⟩ := inBank_append_gate h0127_2.1 h0127_2.2 hI2 g3 h3.1 h3.2
          rcases hB2k with rfl | ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
          · rcases step01 hw3 with hmem | ⟨c', hc', hsub⟩
            · exact ⟨baseBank, Or.inl rfl, inBank_mono (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi3⟩
            · exact ⟨bank1 c', Or.inr (Or.inl ⟨c', hc', rfl⟩), inBank_mono hsub hi3⟩
          · rcases step12 hc1 hw3 with hmem | ⟨c', hc', hsub⟩
            · exact ⟨bank1 c1, Or.inr (Or.inl ⟨c1, hc1, rfl⟩), inBank_mono (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi3⟩
            · exact ⟨bank2 c', Or.inr (Or.inr (Or.inl ⟨c', hc', rfl⟩)), inBank_mono hsub hi3⟩
          · rcases step23 hc2 hw3 with hmem | ⟨c', hc', hsub⟩
            · exact ⟨bank2 c2, Or.inr (Or.inr (Or.inl ⟨c2, hc2, rfl⟩)), inBank_mono (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'; exact hmem; exact hy') hi3⟩
            · exact ⟨bank3 c', Or.inr (Or.inr (Or.inr ⟨c', hc', rfl⟩)), inBank_mono hsub hi3⟩

theorem target_eq (C : Circuit)
    (hev : ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2147223 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :
    pack7 (fun r => (wiresOf C.gates r).getD C.output false) = 13 := by
  have hr : ∀ r : Fin 7, (wiresOf C.gates r).getD C.output false =
      (2147223 : ℕ).testBit (6 * min (rowPair r).1.val (rowPair r).2.val +
        max (rowPair r).1.val (rowPair r).2.val) := by
    intro r
    exact hev (rowPair r).1 (rowPair r).2
  simp only [hr]
  decide

end PEqualNP.Outside.L_meta_60581

open PEqualNP.Outside.L_meta_60581 in
theorem PEqualNP.Outside.L_meta_60581 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147223 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hC, hsz, hev⟩
  have h13 := target_eq C hev
  have hlen : C.gates.length ≤ 5 := hsz
  by_cases hle3 : C.gates.length ≤ 3
  · obtain ⟨B, hB, hI⟩ := after_le3 C.gates hC hle3
    have hsafe := safeBank_sound (bankLe3_safe hB)
    have hmem := hI C.output
    rw [h13] at hmem
    exact hsafe.1 hmem
  · have hsplit : ∃ (p : List PEqualNP.CircuitLowerBounds.Gate) (g4 : PEqualNP.CircuitLowerBounds.Gate),
        p.length = 3 ∧ (C.gates = p ++ [g4] ∨ ∃ g5, C.gates = p ++ [g4, g5]) := by
      cases hgs : C.gates with
      | nil => simp [hgs] at hle3
      | cons a l1 => cases l1 with
        | nil => simp [hgs] at hle3
        | cons b l2 => cases l2 with
          | nil => simp [hgs] at hle3
          | cons c l3 => cases l3 with
            | nil => simp [hgs] at hle3
            | cons d l4 => cases l4 with
              | nil => exact ⟨[a, b, c], d, rfl, Or.inl rfl⟩
              | cons e l5 => cases l5 with
                | nil => exact ⟨[a, b, c], d, rfl, Or.inr ⟨e, rfl⟩⟩
                | cons _ _ => simp [hgs] at hlen; omega
    obtain ⟨p, g4, hplen, h4 | ⟨g5, h5⟩⟩ := hsplit
    · have hpC : ∀ g ∈ p, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
          PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set _) ∧
          g.inputs.length ≤ 2 := fun g hg => hC g (h4 ▸ List.mem_append_left _ hg)
      obtain ⟨B, hB, hIp⟩ := after_le3 p hpC (by omega)
      have hg4 := hC g4 (h4 ▸ List.mem_append_right _ List.mem_cons_self)
      have h0127 := bankLe3_0_127 hB
      obtain ⟨w4, hw4, hI4⟩ := inBank_append_gate h0127.1 h0127.2 hIp g4 hg4.1 hg4.2
      have hmem := hI4 C.output
      rw [← h4, h13] at hmem
      have hsafe := safeBank_sound (bankLe3_safe hB)
      rcases List.mem_cons.mp hmem with rfl | hmB
      · exact hsafe.2.1 hw4
      · exact hsafe.1 hmB
    · have hpC : ∀ g ∈ p, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
          PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set _) ∧
          g.inputs.length ≤ 2 := fun g hg => hC g (h5 ▸ List.mem_append_left _ hg)
      obtain ⟨B, hB, hIp⟩ := after_le3 p hpC (by omega)
      have hg4 := hC g4 (h5 ▸ List.mem_append_right _ List.mem_cons_self)
      have hg5 := hC g5 (h5 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h0127 := bankLe3_0_127 hB
      obtain ⟨w4, hw4, hI4⟩ := inBank_append_gate h0127.1 h0127.2 hIp g4 hg4.1 hg4.2
      have h0127_4 : 0 ∈ w4 :: B ∧ 127 ∈ w4 :: B :=
        ⟨List.mem_cons_of_mem _ h0127.1, List.mem_cons_of_mem _ h0127.2⟩
      obtain ⟨w5, hw5, hI5⟩ := inBank_append_gate h0127_4.1 h0127_4.2 hI4 g5 hg5.1 hg5.2
      have hmem := hI5 C.output
      have h5' : p ++ [g4] ++ [g5] = C.gates := by simp [h5]
      rw [h5', h13] at hmem
      have hsafe := safeBank_sound (bankLe3_safe hB)
      rcases List.mem_cons.mp hmem with rfl | hm4
      · exact hsafe.2.2 w4 hw4 hw5
      · rcases List.mem_cons.mp hm4 with rfl | hmB
        · exact hsafe.2.1 hw4
        · exact hsafe.1 hmB
