import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114382

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  Nat.testBit 309256621701676426498476994630754281608
    (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩,
    ⟨.and, [0, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩,
    ⟨.and, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]

theorem witness_size : witness.size = 11 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel


-- Signed live wires, contraction, and row separation adapt the Apache 2.0
-- proof lean/PEqualNP/Outside/L_meta_12046.lean at 0d2d325380bcbc7ff6362a4b0de16561bf21ea9a.
-- Numeric tables memoize the rejected states, while the checker verifies closure.
abbrev Row := Fin 128
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
lemma bin_lt (d a b : Nat) (ha : a < 2^128) (hb : b < 2^128) : bin d a b < 2^128 := by
  have h1 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x &&& y) < 2^128 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x ||| y) < 2^128 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x ^^^ y) < 2^128 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^128 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^128 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^128 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^128 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^128 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
lemma normPack_lt (f : Wire) : normPack f < 2^128 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).isLt
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 128 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 128 <;> simp [h]
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^128) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 128
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 128
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 128 <;> simp [hr]
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 128
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^128 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (127 ^^^ z)) ||| o) % 128, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^128 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 128
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 128 ≤ r)))
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^128) (hb : b < 2^128) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 128 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^128) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^128 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^128 := hS a (by simp)
    have hblt : b < 2^128 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^128 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^128 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^128 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^128 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^128) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000
  | _ => 0
def ALL128 : Nat := 0xffffffffffffffffffffffffffffffff
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 7).filterMap fun i => if m.testBit i then some (VAR i) else none
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 128) && decide (s < 128) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL128 || other.contains w
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL128]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 128 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^128) && !w.testBit 0
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^128 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^128) && !a.testBit 0
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^128 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^128)
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def evalInput (r : Row) : Fin 7 → Bool := fun i => r.val.testBit i.val
lemma var_testBit (i : Fin 7) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
lemma sw_extract_full (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (evalInput r)) = T.testBit r.val) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ varsOf 127 := by
  let seeds : List SWire := (varsOf 127).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hall : (varsOf 127).all (fun a => decide (a < 2^128) && !a.testBit 0) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^128 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (evalInput r) := by
    apply List.ext_getElem
    · simp only [seeds, List.length_map, List.length_ofFn]; decide
    · intro i hi1 hi2
      have hi7 : i < 7 := by simpa using hi2
      have hv : (varsOf 127)[i]? = some (VAR i) := by
        interval_cases i <;> decide
      simp only [List.getElem_map, List.getElem_ofFn, seeds, evalInput, swRead, Bool.false_bne]
      have hget : (varsOf 127)[i]'(by simpa [seeds] using hi1) = VAR i := by
        have := List.getElem?_eq_some_iff.mp hv; exact this.2
      rw [hget]
      exact var_testBit ⟨i, hi7⟩ r
  have hev (r : Row) : swRead r.val out = T.testBit r.val := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = false := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · have h := hev ⟨r, hr⟩
      simpa [swRead, hout0] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub

-- At a binary merge each parent may be kept for another use or consumed.
-- Bounds on the live set and separation of sensitive row pairs prune the search.
def tryMove (go : List Decor → Bool) (cap mask : Nat) (ws : List Decor) (cov : Cov)
    (a b z : Decor) (flags : Bool × Bool) : Bool :=
  let (ka, kb) := flags
  let len := 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
  if ((restCov cov (dsep a) (dsep b) ka kb ||| dsep z) &&& mask) != mask then true else
  go (z :: delTwo ws a b ka kb)

def tryOp (T : Nat) (go : List Decor → Bool) (cap mask : Nat) (ws : List Decor) (cov : Cov)
    (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  if z.1 == 0 || ws.any (fun w => w.1 == z.1) then true else
  if z.1 == T then false else
  tryMove go cap mask ws cov a b z (false, false) &&
  if ws.length > cap then true else
  tryMove go cap mask ws cov a b z (true, false) &&
  tryMove go cap mask ws cov a b z (false, true) &&
  (if ws.length == cap then true else tryMove go cap mask ws cov a b z (true, true))

def tryPair (T : Nat) (go : List Decor → Bool) (cap mask : Nat) (ws : List Decor) (cov : Cov)
    (a b : Decor) : Bool :=
  (List.range 4).all (tryOp T go cap mask ws cov a b)

def allPairs (step : Decor → Decor → Bool) : List Decor → Bool
  | [] => true
  | a :: bs => bs.all (step a) && allPairs step bs

lemma allPairs_covers {step : Decor → Decor → Bool} {ws : List Decor}
    (ok : allPairs step ws = true) {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    step a b = true ∨ step b a = true := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at ok
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (ok.1 b ((List.mem_cons.mp hb).resolve_left ne.symm))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (ok.1 a ha')
      · exact ih ok.2 ha' hb'

lemma tryOp_flags {T cap mask ws cov a b d}
    (out : bin d a.1 b.1 ∉ ws.map Prod.fst) (nz : bin d a.1 b.1 ≠ 0)
    (ok : tryOp T (go := go) cap mask ws cov a b d = true)
    {ka kb : Bool} (len : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) ≤ cap) :
    tryMove go cap mask ws cov a b (dbin d a b) (ka, kb) = true := by
  have chk : (ws.any (fun w => w.1 == bin d a.1 b.1)) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    exact out (beq_iff_eq.mp heq ▸ List.mem_map_of_mem hv)
  have z0 : (bin d a.1 b.1 == 0) = false := beq_false_of_ne nz
  have zT : (bin d a.1 b.1 == T) = false := by
    cases h : (bin d a.1 b.1 == T)
    · rfl
    · simp only [tryOp, dbin, z0, chk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h] at ok
  simp only [tryOp, dbin, z0, chk, zT, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at ok
  cases ka <;> cases kb
  · exact ok.1
  · have h : ¬ ws.length > cap := by simp at len; omega
    simp only [h, ↓reduceIte, Bool.and_eq_true] at ok
    exact ok.2.1.2
  · have h : ¬ ws.length > cap := by simp at len; omega
    simp only [h, ↓reduceIte, Bool.and_eq_true] at ok
    exact ok.2.1.1
  · have h : ¬ ws.length > cap := by simp at len; omega
    have h' : (ws.length == cap) = false := by simp at len; exact beq_false_of_ne (by omega)
    simp only [h, h', ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at ok
    exact ok.2.2

lemma rejectsNode_sound {T cap mask pos neg ws} {go : List Decor → Bool}
    (gp : goodPairs T pos neg) (mf : mask = fullMask pos.length) (positive : 0 < cap)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (out : T ∉ ws.map Prod.fst)
    (ih : ∀ xs : List Decor, (∀ x ∈ xs, faithful pos neg x) → (xs.map Prod.fst).Nodup →
      go xs = true → Impossible T (cap - 1) (xs.map Prod.fst).toFinset)
    (all : allPairs (tryPair T go cap mask ws (coverage ws)) ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne nz fresh _
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  have one (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1)
      (d : Nat) (hd : d < 4) (ka kb : Bool)
      (nz : bin d a.1 b.1 ≠ 0) (fresh : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (haB : tryPair T go cap mask ws (coverage ws) a b = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [← delTwo_map_toFinset nd ha hb ne d ka kb]
    let z := dbin d a b
    let rest := delTwo ws a b ka kb
    have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
    have ndc : ((z :: rest).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
    have hfc : ∀ w ∈ z :: rest, faithful pos neg w := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact faithful_bin _ (hf _ ha) (hf _ hb)
      · exact hf _ (sub.subset hw)
    intro k hk run
    have capRun := live_size run
    change ((z :: rest).map Prod.fst).toFinset.card ≤ k + 1 at capRun
    rw [List.toFinset_card_of_nodup ndc] at capRun
    have hdel := delTwo_len ws a b ka kb ha hb (fun h => ne (congrArg Prod.fst h))
    have childLen : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) ≤ cap := by
      simp only [List.length_map, List.length_cons, rest, hdel] at capRun
      omega
    have hcov := cov_required gp hfc run
    have hcov' : ((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& mask) = mask := by
      change ((dsep z ||| (coverage rest).1) &&& fullMask pos.length) = fullMask pos.length at hcov
      rw [cov_delTwo a b ha hb (fun e => ne (congrArg Prod.fst e)) ka kb, Nat.or_comm] at hcov
      rwa [mf]
    have checkOp := (List.all_eq_true.mp haB) d (List.mem_range.mpr hd)
    have check := tryOp_flags fresh nz checkOp childLen
    have nlen : ¬ 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) > cap := by omega
    have childOK : go (z :: rest) = true := by
      simpa only [tryMove, nlen, ↓reduceIte, show dbin d a b = z from rfl, hcov',
        bne_self_eq_false, Bool.false_eq_true, rest] using check
    exact ih (z :: rest) hfc ndc childOK k hk run
  rcases allPairs_covers all hx hy (fun eq => ne (congrArg Prod.fst eq)) with h | h
  · exact one x y hx hy ne d hd ka kb nz fresh h
  · rw [childTwo_swap _ nd _ _ d hd]
    rw [bin_comm_flip d hd x.1 y.1] at nz fresh
    exact one y x hy hx ne.symm (flipOp d) (flipOp_lt hd) kb ka nz fresh h

def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff

lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp

-- The checked block-composition pattern adapts lean/PEqualNP/Outside/L_meta_12044.lean
-- at 0d2d325380bcbc7ff6362a4b0de16561bf21ea9a, Apache 2.0.

-- Each table entry records one live set and its possible non-pruned children.
-- Numeric entries are merely hints: the kernel rechecks every applicable transition.
def block (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => block test start n && test (start+n)

lemma block_at (test : Nat → Bool) {s n i} (ok : block test s n = true)
    (lo : s ≤ i) (hi : i < s+n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

lemma block_join {c : Nat → Bool} {s a b : Nat} (x : block c s a = true)
    (y : block c (s+a) b = true) : block c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change block c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

abbrev Look (α : Type) := Nat → α

def cutAt {α : Type} (mid : Nat) (a b : Look α) : Look α :=
  fun i => if i < mid then a i else b i

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x == 0 then [] else (x % 8192 - 1) :: decode n (x / 8192)

abbrev MemoNode := Nat × Nat

def memoState (readWire : Look Decor) (a : MemoNode) : List Decor :=
  (decode 9 a.1).map readWire

def memoKnown (readWire : Look Decor) (previous : Look MemoNode) (size : Nat) (a : MemoNode)
    (ws : List Decor) : Bool :=
  let key := sortNats (ws.map Prod.fst)
  (decode 70 a.2).any fun i => i < size && (memoState readWire (previous i)).map Prod.fst == key

lemma memoKnown_sound {T k readWire previous size a ws}
    (valid : ∀ i < size, Impossible T k ((memoState readWire (previous i)).map Prod.fst).toFinset)
    (known : memoKnown readWire previous size a ws = true) : Impossible T k (ws.map Prod.fst).toFinset := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp known
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  have h := valid i hi.1
  rw [hi.2, sortNats_toFinset] at h
  exact h

def memoCheck (T cap mask : Nat) (readWire : Look Decor) (previous : Look MemoNode)
    (size : Nat) (a : MemoNode) : Bool :=
  let ws := memoState readWire a
  !(ws.any fun v => v.1 == T) && decide (ws.map Prod.fst).Nodup &&
  allPairs (tryPair T (memoKnown readWire previous size a) cap mask ws (coverage ws)) ws

lemma memoCheck_sound {T cap mask pos neg readWire previous size a}
    (gp : goodPairs T pos neg) (mf : mask = fullMask pos.length) (positive : 0 < cap)
    (faith : ∀ i, faithful pos neg (readWire i))
    (valid : ∀ i < size, Impossible T (cap-1) ((memoState readWire (previous i)).map Prod.fst).toFinset)
    (check : memoCheck T cap mask readWire previous size a = true) :
    Impossible T cap ((memoState readWire a).map Prod.fst).toFinset := by
  let ws := memoState readWire a
  have hf : ∀ w ∈ ws, faithful pos neg w := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact faith i
  simp only [memoCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at check
  have out : T ∉ ws.map Prod.fst := by
    intro ht
    obtain ⟨w, hw, he⟩ := List.mem_map.mp ht
    have found : ws.any (fun v => v.1 == T) = true := List.any_eq_true.mpr ⟨w, hw, beq_iff_eq.mpr he⟩
    exact Bool.false_ne_true (check.1.1.symm.trans found)
  exact rejectsNode_sound gp mf positive hf check.1.2 out (fun _ _ _ => memoKnown_sound valid) check.2

def wireCheck (pos neg : List Nat) (x : Decor) : Bool :=
  x.2.1 == projBits pos x.1 && x.2.2 == projBits neg x.1

lemma wireCheck_sound {pos neg x} (ok : wireCheck pos neg x = true) : faithful pos neg x := by
  simpa only [wireCheck, faithful, Bool.and_eq_true, beq_iff_eq] using ok

def targetWord : Nat := 309256621701676426498476994630754281608
def restrictedTarget : Nat := 0xe8a8a8a8a8a8a888e8a8a8a8a8a8a888
def posRows : List Nat := [3, 7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 3, 7, 11, 19, 27, 35, 43, 51, 59, 62, 13, 21, 29, 37, 45, 53, 61, 62, 13, 62, 21, 62, 37, 62]
def negRows : List Nat := [2, 6, 10, 12, 14, 18, 20, 22, 26, 28, 30, 34, 36, 38, 42, 44, 46, 50, 52, 54, 58, 60, 1, 5, 9, 17, 25, 33, 41, 49, 57, 60, 9, 17, 25, 33, 41, 49, 57, 58, 5, 54, 5, 46, 5, 30]
def edgeMask : Nat := 0x3fffffffffff
def wireData_0 (i : Nat) : Nat := ([0x54040700000010101c0001f000000000000aaaa, 0x5c00001c00017000000000000cccc, 0x5400020000681010080001a000000000000f0f0, 0x4040000701010100001c000000000000ff00, 0x54080b00000040202c000e30000000000aa00aa, 0x28c00002c000a30000000000cc00cc, 0x540002000308402008000c20000000000f000f0, 0x808000380402020000e00000000000ff0000, 0x1c1d00000000007400125000000000a0a0a0a, 0x49400007400125000000000c0c0c0c, 0x141400041000005000104000000000f000f00, 0x181800048000006000120000000000f0f0000, 0x541c1f000000507000002480000000022222222, 0x540002000920507000002480000000030303030, 0x1414000820105000002080000000033003300, 0x1818000900406000002400000000033330000, 0x8000000016dc000000000000000000044444444, 0x800000001b68000000000000000000050505050, 0xd40002001b681010080001a000000005050f0f0, 0xd40002001b68402008000c20000000050f050f0, 0x800000001c70000000000000000000055005500, 0x800000001f80000000000000000000055550000, 0xd40407001f8010101c0001f000000005555aaaa, 0xd4080b001c7040202c000e30000000055aa55aa, 0xd41c1f0016dc507000002480000000066666666, 0xd40002001b68507000002480000000070707070, 0x7c005b70000000088888888, 0x540002000000507008006da00000000a0a0a0a0, 0x14140000001050500071c00000000aa00aa00, 0x1818000000406060007e000000000aaaa0000, 0x541c1f00000050707c007ff00000000aaaaaaaa, 0x8000000012480000080049200000000c0c0c0c0] : List Nat).getD (i - 0) 0
def wireData_32 (i : Nat) : Nat := ([0xd400020012681010080049a00000000c0c0f0f0, 0xd40002001348402008004d200000000c0f0c0f0, 0x8000000014500000500051400000000cc00cc00, 0x800000001680000060005a000000000cccc0000, 0x8000000016dc00007c005b700000000cccccccc, 0xd404070016dc10107c005bf00000000cccceeee, 0xd400020016fc10107c005bf00000000ccccfcfc, 0xd4080b0016dc40207c005f700000000cceeccee, 0xd400020017dc40207c005f700000000ccfcccfc, 0xd40002001248507008006da00000000e0e0e0e0, 0xd41c1f00124850707c007ff00000000eaeaeaea, 0xd400020016dc50707c007ff00000000ecececec, 0xd41c1f00145050707c007ff00000000eeaaeeaa, 0xd41c1f00168050707c007ff00000000eeeeaaaa, 0xd41c1f0016dc50707c007ff00000000eeeeeeee, 0x8000000018601050000061800000000f000f000, 0xd400020018681050080061a00000000f000f0f0, 0xd400020019605070000065800000000f030f030, 0xd40002001860507008006da00000000f0a0f0a0, 0x800000001b00406000006c000000000f0f00000, 0xd40002001b08406008006c200000000f0f000f0, 0xd40002001b20507000006c800000000f0f03030, 0xd40002001b00507008006da00000000f0f0a0a0, 0xd40002001b68507008006da00000000f0f0f0f0, 0xd40407001b6850701c006df00000000f0f0fafa, 0xd40002001b7c50701c006df00000000f0f0fcfc, 0xd40406001b78507018006de00000000f0f0fff0, 0xd4080b001b6850702c006fb00000000f0faf0fa, 0xd40002001bec50702c006fb00000000f0fcf0fc, 0xd4080a001be8507028006fa00000000f0fff0f0, 0xd41c1f001b68507008006da00000000f2f2f2f2, 0xd41416001b68507008006da00000000f3f0f3f0] : List Nat).getD (i - 32) 0
def wireData_64 (i : Nat) : Nat := ([0xd4181a001b68507008006da00000000f3f3f0f0, 0xd40002001ffc507008006da00000000f4f4f4f4, 0xd40002001f78507008006da00000000f5f0f5f0, 0xd40002001fe8507008006da00000000f5f5f0f0, 0xd40002001b6850707c007ff00000000f8f8f8f8, 0xd41c1f00186050707c007ff00000000faaafaaa, 0xd41416001b68507058007de00000000faf0faf0, 0xd41c1f001b0050707c007ff00000000fafaaaaa, 0xd4181a001b68507068007fa00000000fafaf0f0, 0xd41c1f001b6850707c007ff00000000fafafafa, 0xd40002001f78507058007de00000000fcf0fcf0, 0xd40002001fe8507068007fa00000000fcfcf0f0, 0xd40002001ffc50707c007ff00000000fcfcfcfc, 0xd41c1f001ffc50707c007ff00000000fefefefe, 0x801010001c000040400070000000000ff000000, 0x801414001c701050500071c00000000ff00ff00, 0xd41417001c7010505c0071f00000000ff00ffaa, 0xd41416001c781050580071e00000000ff00fff0, 0xd41c1f001c705070500075c00000000ff22ff22, 0xd41416001d705070500075c00000000ff30ff30, 0xd41416001c70507058007de00000000ffa0ffa0, 0xd41c1f001c0050707c007ff00000000ffaaaaaa, 0xd41c1f001c7050707c007ff00000000ffaaffaa, 0x801414001efc10507c007bf00000000ffccffcc, 0xd41c1f001efc50707c007ff00000000ffeeffee, 0xd41012001f68507048007da00000000fff0f0f0, 0xd41416001f78507058007de00000000fff0fff0, 0xd41c1f001f7850707c007ff00000000fffafffa, 0xd41416001ffc50707c007ff00000000fffcfffc, 0x801818001f80406060007e000000000ffff0000, 0xd4181b001f8040606c007e300000000ffff00aa, 0xd4181a001f88406068007e200000000ffff00f0] : List Nat).getD (i - 64) 0
def wireData_96 (i : Nat) : Nat := ([0xd41c1f001f80507060007e800000000ffff2222, 0xd4181a001fa0507060007e800000000ffff3030, 0xd4181a001f80507068007fa00000000ffffa0a0, 0xd41c1f001f8050707c007ff00000000ffffaaaa, 0x801818001fdc40607c007f700000000ffffcccc, 0xd41c1f001fdc50707c007ff00000000ffffeeee, 0xd4181a001fe8507068007fa00000000fffff0f0, 0xd41c1f001fe850707c007ff00000000fffffafa, 0xd4181a001ffc50707c007ff00000000fffffcfc, 0x801c1c001ff0507070007fc00000000ffffff00, 0xd41c1f001ff050707c007ff00000000ffffffaa, 0xd41c1e001ff8507078007fe00000000fffffff0, 0x54202300000100808c03803000000aa000000aa, 0xa00c00008c02803000000cc000000cc, 0x54000200c00900800803002000000f0000000f0, 0x202000e00100808003800000000ff00000000, 0x64650000000001940480500000a0a00000a0a, 0x120140001940480500000c0c00000c0c, 0x44440100100001100400400000f0000000f00, 0x60600120000001800480000000f0f00000000, 0x546467000001119000090080000222200002222, 0x540002024021119000090080000303000003030, 0x4444020020111000080080000330000003300, 0x6060024001018000090000000333300000000, 0x20000005a05c000000000000000444400004444, 0x20000006c068000000000000000505000005050, 0x74000206c0681010080001a000050500000f0f0, 0xf4000206db68507008006da00005050f0f0f0f0, 0x74000206c06900800803002000050f0000050f0, 0x200000070070000000000000000550000005500, 0x20000007e000000000000000000555500000000, 0x74040707e00010101c0001f000055550000aaaa] : List Nat).getD (i - 96) 0
def wireData_128 (i : Nat) : Nat := ([0x74202307007100808c03803000055aa000055aa, 0x74646705a05d119000090080000666600006666, 0x74000206c069119000090080000707000007070, 0x19c168170000888800008888, 0x5400020000011190081b01a0000a0a00000a0a0, 0x44440000001111101c01c0000aa000000aa00, 0x60600000010181801f8000000aaaa00000000, 0x54646700000111919c1f81f0000aaaa0000aaaa, 0x547c7f00000151f1fc1ffff0000aaaaaaaaaaaa, 0x200000048048000008120120000c0c00000c0c0, 0x7400020480681010081201a0000c0c00000f0f0, 0xf40002049b68507008126da0000c0c0f0f0f0f0, 0x74000204c049008008130120000c0f00000c0f0, 0x200000050050000110140140000cc000000cc00, 0x20000005a000000180168000000cccc00000000, 0x20000005a05c00019c168170000cccc0000cccc, 0x74040705a05c10119c1681f0000cccc0000eeee, 0x74000205a07c10119c1681f0000cccc0000fcfc, 0xa0000005b6dc0001fc16db70000cccccccccccc, 0xf4000205bb7c50719c16edf0000ccccf0f0fcfc, 0xa0181805bfdc4061fc16ff70000ccccffffcccc, 0x74202305a05d00819c178170000ccee0000ccee, 0x74000205e05d00819c178170000ccfc0000ccfc, 0x7400020480491190081b01a0000e0e00000e0e0, 0x74646704804911919c1f81f0000eaea0000eaea, 0x74000205a05d11919c1f81f0000ecec0000ecec, 0x74646705005111919c1f81f0000eeaa0000eeaa, 0x74646705a00111919c1f81f0000eeee0000aaaa, 0x74646705a05d11919c1f81f0000eeee0000eeee, 0x200000060060111000180180000f0000000f000, 0x7400020600681110081801a0000f0000000f0f0, 0xf40002061b68517008186da0000f000f0f0f0f0] : List Nat).getD (i - 128) 0
def wireData_160 (i : Nat) : Nat := ([0x740002064061119000190180000f0300000f030, 0x7400020600611190081b01a0000f0a00000f0a0, 0x20000006c0010180001b0000000f0f000000000, 0x74000206c0090180081b0020000f0f0000000f0, 0x74000206c0211190001b0080000f0f000003030, 0x74000206c0011190081b01a0000f0f00000a0a0, 0x74000206c0691190081b01a0000f0f00000f0f0, 0x74040706c06911901c1b01f0000f0f00000fafa, 0x74000206c07d11901c1b01f0000f0f00000fcfc, 0x74040606c0791190181b01e0000f0f00000fff0, 0xf4000206db691190081b01a0000f0f05050f0f0, 0xf4000206d2691190081b49a0000f0f0c0c0f0f0, 0xf4000206d6fd11907c1b5bf0000f0f0ccccfcfc, 0xf4000206d86911d0081b61a0000f0f0f000f0f0, 0xa0000006db0141e0001b6c00000f0f0f0f00000, 0xf4000206db6951f0081b6da0000f0f0f0f0f0f0, 0xf4141606dc7911d0581b71e0000f0f0ff00fff0, 0xa0181806df8141e0601b7e00000f0f0ffff0000, 0x74202306c06911908c1b81b0000f0fa0000f0fa, 0x74000206e06d11908c1b81b0000f0fc0000f0fc, 0x74202206e0691190881b81a0000f0ff0000f0f0, 0x74646706c0691190081b01a0000f2f20000f2f2, 0x74444606c0691190081b01a0000f3f00000f3f0, 0x74606206c0691190081b01a0000f3f30000f0f0, 0x74000207e07d1190081b01a0000f4f40000f4f4, 0x74000207c0791190081b01a0000f5f00000f5f0, 0x74000207e0691190081b01a0000f5f50000f0f0, 0x74000206c06911919c1f81f0000f8f80000f8f8, 0x74646706006111919c1f81f0000faaa0000faaa, 0x74444606c0691191181f01e0000faf00000faf0, 0x74646706c00111919c1f81f0000fafa0000aaaa, 0x74606206c0691191881f81a0000fafa0000f0f0] : List Nat).getD (i - 160) 0
def wireData_192 (i : Nat) : Nat := ([0x74646706c06911919c1f81f0000fafa0000fafa, 0x74000207c0791191181f01e0000fcf00000fcf0, 0x74000207e0691191881f81a0000fcfc0000f0f0, 0x74000207e07d11919c1f81f0000fcfc0000fcfc, 0x74646707e07d11919c1f81f0000fefe0000fefe, 0x2040400700000101001c0000000ff0000000000, 0x2044440700701111101c01c0000ff000000ff00, 0x74444707007011111c1c01f0000ff000000ffaa, 0x7444460700781111181c01e0000ff000000fff0, 0xf44446071b785171181c6de0000ff00f0f0fff0, 0xa05454071c701151501c71c0000ff00ff00ff00, 0xa05c5c071ff05171701c7fc0000ff00ffffff00, 0x7464670700711191101d01c0000ff220000ff22, 0x7444460740711191101d01c0000ff300000ff30, 0x7444460700711191181f01e0000ffa00000ffa0, 0x74646707000111919c1f81f0000ffaa0000aaaa, 0x74646707007111919c1f81f0000ffaa0000ffaa, 0x20444407a07c11119c1e81f0000ffcc0000ffcc, 0x74646707a07d11919c1f81f0000ffee0000ffee, 0x74404207c0691191081f01a0000fff00000f0f0, 0x74444607c0791191181f01e0000fff00000fff0, 0x74646707c07911919c1f81f0000fffa0000fffa, 0x74444607e07d11919c1f81f0000fffc0000fffc, 0x20606007e0010181801f8000000ffff00000000, 0x74606307e00101818c1f8030000ffff000000aa, 0x74606207e0090181881f8020000ffff000000f0, 0x74646707e0011191801f8080000ffff00002222, 0x74606207e0211191801f8080000ffff00003030, 0x74606207e0011191881f81a0000ffff0000a0a0, 0x74646707e00111919c1f81f0000ffff0000aaaa, 0x20606007e05d01819c1f8170000ffff0000cccc, 0x74646707e05d11919c1f81f0000ffff0000eeee] : List Nat).getD (i - 192) 0
def wireData_224 (i : Nat) : Nat := ([0x74606207e0691191881f81a0000ffff0000f0f0, 0x74646707e06911919c1f81f0000ffff0000fafa, 0x74606207e07d11919c1f81f0000ffff0000fcfc, 0x20646407e0711191901f81c0000ffff0000ff00, 0x74646707e07111919c1f81f0000ffff0000ffaa, 0x74646607e0791191981f81e0000ffff0000fff0, 0xa0606007f6dd0181fc1fdb70000ffffcccccccc, 0xa0606007fb0141e1801fec00000fffff0f00000, 0xa0747407fc7111d1d01ff1c0000ffffff00ff00, 0xa0787807ff8141e1e01ffe00000ffffffff0000, 0xa0787807ffdd41e1fc1fff70000ffffffffcccc, 0xa07c7c07fff151f1f01fffc0000ffffffffff00, 0xa8a90000000002a420821000a000a000a000a, 0x820840002a420821000c000c000c000c, 0x888808008000022020020000f0000000f0000, 0xa0a008200000028020800000f000f00000000, 0x54a8ab00000142a000410400022002200220022, 0x54000210410142a000410400030003000300030, 0x8888100100422000400400033000000330000, 0xa0a0104001028000410000033003300000000, 0x8000028a28c000000000000044004400440044, 0x8000030c308000000000000050005000500050, 0x5c000230c308402008000c20050005000f000f0, 0xdc000230db68507008006da00500050f0f0f0f0, 0x5c000230c30900800803002005000f0005000f0, 0x7c000236c3691190081b01a0050f0f00050f0f0, 0x80000380380000000000000055000000550000, 0x8000038e000000000000000055005500000000, 0x5c080b38e00040202c000e30055005500aa00aa, 0x5c202338038100808c03803005500aa005500aa, 0x5ca8ab28a28d42a000410400066006600660066, 0x5c000230c30942a000410400070007000700070] : List Nat).getD (i - 224) 0
def wireData_256 (i : Nat) : Nat := ([0x2aca28a30088008800880088, 0x54000200000142a008c30c200a000a000a000a0, 0x8888000000422220e00e000aa000000aa0000, 0xa0a0000001028280e380000aa00aa00000000, 0x54a8ab00000142a2ace38e300aa00aa00aa00aa, 0x54bcbf00000152f2fce3fff00aa00aaaaaaaaaa, 0x54ecef00000153b3bcff8ff00aaaaaa00aaaaaa, 0x800002082080000088208200c000c000c000c0, 0x5c0002208308402008820c200c000c000f000f0, 0xdc0002209b68507008826da00c000c0f0f0f0f0, 0x5c000220c2090080088308200c000f000c000f0, 0x7c000226c2691190089b09a00c0f0f000c0f0f0, 0x80000280280000220a00a000cc000000cc0000, 0x8000028a000000280a280000cc00cc00000000, 0x8000028a28c0002aca28a300cc00cc00cc00cc, 0x5c080b28a28c4022aca28e300cc00cc00ee00ee, 0x5c000228a38c4022aca28e300cc00cc00fc00fc, 0x88000028b6dc0002fca2db700cc00cccccccccc, 0xdc000228bbec5072aca2efb00cc00ccf0fcf0fc, 0x88141428befc1052fca2fbf00cc00ccffccffcc, 0x5c202328a28d0082aca38a300cc00ee00cc00ee, 0x5c000228e28d0082aca38a300cc00fc00cc00fc, 0x2800002da2dc0003bcb68b700cccccc00cccccc, 0x7c00022ee2ed1192acbb8bb00ccf0fc00ccf0fc, 0x2844442fa2fc1113bcbe8bf00ccffcc00ccffcc, 0x5c000220820942a008c30c200e000e000e000e0, 0x5ca8ab20820942a2ace38e300ea00ea00ea00ea, 0x5c000228a28d42a2ace38e300ec00ec00ec00ec, 0x5ca8ab28028142a2ace38e300ee00aa00ee00aa, 0x5ca8ab28a00142a2ace38e300ee00ee00aa00aa, 0x5ca8ab28a28d42a2ace38e300ee00ee00ee00ee, 0x80000300300422000c00c000f0000000f00000] : List Nat).getD (i - 256) 0
def wireData_288 (i : Nat) : Nat := ([0x5c0002300308422008c00c200f0000000f000f0, 0xdc0002301b68527008c06da00f00000f0f0f0f0, 0x5c000230430142a000c10c000f0003000f00030, 0x5c000230030142a008c30c200f000a000f000a0, 0x8000030c001028000c300000f000f000000000, 0x5c000230c009028008c300200f000f0000000f0, 0x5c000230c10142a000c304000f000f000300030, 0x5c000230c00142a008c30c200f000f000a000a0, 0x5c000230c30942a008c30c200f000f000f000f0, 0x5c080b30c30942a02cc30e300f000f000fa00fa, 0x5c000230c38d42a02cc30e300f000f000fc00fc, 0x5c080a30c38942a028c30e200f000f000ff00f0, 0xdc000230db6942a008c30c200f000f050f050f0, 0xdc000230d34942a008c34d200f000f0c0f0c0f0, 0xdc000230d7dd42a07cc35f700f000f0ccfcccfc, 0x88000030d86112d000c361800f000f0f000f000, 0xdc000230db0942e008c36c200f000f0f0f000f0, 0xdc000230db6952f008c36da00f000f0f0f0f0f0, 0x88141430dc7112d050c371c00f000f0ff00ff00, 0xdc181a30df8942e068c37e200f000f0ffff00f0, 0x5c202330c30942a08cc38c300f000fa00f000fa, 0x5c000230e30d42a08cc38c300f000fc00f000fc, 0x5c202230e30942a088c38c200f000ff00f000f0, 0x7c000236c36942a008c30c200f050f000f050f0, 0x7c000234c34942a008d30d200f0c0f000f0c0f0, 0x7c000235e35d42a19cd78d700f0ccfc00f0ccfc, 0x280000360360533000d80d800f0f00000f0f000, 0x7c000236c069139008db01a00f0f0f00000f0f0, 0x7c000236c30943a008db0c200f0f0f000f000f0, 0x7c000236c36953b008db0da00f0f0f000f0f0f0, 0x284444370370533110dc0dc00f0ff0000f0ff00, 0x7c606237e30943a188df8c200f0ffff00f000f0] : List Nat).getD (i - 288) 0
def wireData_320 (i : Nat) : Nat := ([0x5ca8ab30c30942a008c30c200f200f200f200f2, 0x5c888a30c30942a008c30c200f300f000f300f0, 0x5ca0a230c30942a008c30c200f300f300f000f0, 0x5c000238e38d42a008c30c200f400f400f400f4, 0x5c000238c38942a008c30c200f500f000f500f0, 0x5c000238e30942a008c30c200f500f500f000f0, 0x5c000230c30942a2ace38e300f800f800f800f8, 0x5ca8ab30030142a2ace38e300fa00aa00fa00aa, 0x5c888a30c30942a228e30e200fa00f000fa00f0, 0x5ca8ab30c00142a2ace38e300fa00fa00aa00aa, 0x5ca0a230c30942a288e38c200fa00fa00f000f0, 0x5ca8ab30c30942a2ace38e300fa00fa00fa00fa, 0x5c000238c38942a228e30e200fc00f000fc00f0, 0x5c000238e30942a288e38c200fc00fc00f000f0, 0x5c000238e38d42a2ace38e300fc00fc00fc00fc, 0x5ca8ab38e38d42a2ace38e300fe00fe00fe00fe, 0x88080380000020200e000000ff000000000000, 0x88888380380422220e00e000ff000000ff0000, 0x5c888b38038042222ce00e300ff000000ff00aa, 0x5c888a380388422228e00e200ff000000ff00f0, 0xdc888a381be8527228e06fa00ff0000f0fff0f0, 0x889898381f80426260e07e000ff0000ffff0000, 0x889c9c381ff0527270e07fc00ff0000ffffff00, 0x5ca8ab38038142a220e10e000ff002200ff0022, 0x5c888a38438142a220e10e000ff003000ff0030, 0x5c888a38038142a228e30e200ff00a000ff00a0, 0x5ca8ab38000142a2ace38e300ff00aa00aa00aa, 0x5ca8ab38038142a2ace38e300ff00aa00ff00aa, 0x8888838a38c4222ace28e300ff00cc00ff00cc, 0x5ca8ab38a38d42a2ace38e300ff00ee00ff00ee, 0x5c808238c30942a208e30c200ff00f000f000f0, 0x5c888a38c38942a228e30e200ff00f000ff00f0] : List Nat).getD (i - 320) 0
def wireData_352 (i : Nat) : Nat := ([0x5ca8ab38c38942a2ace38e300ff00fa00ff00fa, 0x5c888a38e38d42a2ace38e300ff00fc00ff00fc, 0x8a0a038e001028280e380000ff00ff00000000, 0x5ca0a338e00102828ce380300ff00ff000000aa, 0x5ca0a238e009028288e380200ff00ff000000f0, 0x5ca8ab38e00142a280e384000ff00ff00220022, 0x5ca0a238e10142a280e384000ff00ff00300030, 0x5ca0a238e00142a288e38c200ff00ff00a000a0, 0x5ca8ab38e00142a2ace38e300ff00ff00aa00aa, 0x8a0a038e28d0282ace38a300ff00ff00cc00cc, 0x5ca8ab38e28d42a2ace38e300ff00ff00ee00ee, 0x5ca0a238e30942a288e38c200ff00ff00f000f0, 0x5ca8ab38e30942a2ace38e300ff00ff00fa00fa, 0x5ca0a238e38d42a2ace38e300ff00ff00fc00fc, 0x8a8a838e38142a2a0e38e000ff00ff00ff0000, 0x5ca8ab38e38142a2ace38e300ff00ff00ff00aa, 0x5ca8aa38e38942a2a8e38e200ff00ff00ff00f0, 0x88a0a038f6dd0282fce3db700ff00ffcccccccc, 0x88a0a038f86112d280e3e1800ff00fff000f000, 0x88b4b438fc7112d2d0e3f1c00ff00ffff00ff00, 0x88b4b438fefd12d2fce3fbf00ff00ffffccffcc, 0x88b8b838ff8142e2e0e3fe000ff00ffffff0000, 0x88bcbc38fff152f2f0e3ffc00ff00ffffffff00, 0x2888883da3dc4223bcf68f700ffcccc00ffcccc, 0x2888883e03e0533220f80f800fff00000fff000, 0x7ca0a23ee069139288fb81a00fff0ff0000f0f0, 0x28cccc3f03f0533330fc0fc00ffff0000ffff00, 0xa8dcdc3f1ff0537370fc7fc00ffff00ffffff00, 0x28cccc3fa3fc5333bcfe8ff00ffffcc00ffffcc, 0x28e0e03fe001038380ff80000ffffff00000000, 0x28e4e43fe071139390ff81c00ffffff0000ff00, 0x28e8e83fe38143a3a0ff8e000ffffff00ff0000] : List Nat).getD (i - 352) 0
def wireData_384 (i : Nat) : Nat := ([0x28ecec3fe3f153b3b0ff8fc00ffffff00ffff00, 0xa8f4f43ffc7113d3d0fff1c00ffffffff00ff00, 0xa8f8f83fff8143e3e0fffe000ffffffffff0000, 0xa8fcfc3ffff153f3f0ffffc00ffffffffffff00, 0x1fdfd000000000000000000202020202020202, 0x15554000000000000000000300030003000300, 0x19998000000000000000000303000003030000, 0x1e1e0000000000000000000303030300000000, 0x20000492494000000000000404040404040404, 0x20000410410000000000000500050005000500, 0x20000480480000000000000505000005050000, 0x20000492000000000000000505050500000000, 0x3fdfd492494000000000000606060606060606, 0x7f5249250808080808080808, 0x15554000000000551041040a000a000a000a00, 0x19998000000000661201200a0a00000a0a0000, 0x1e1e0000000000781248000a0a0a0a00000000, 0x1fdfd0000000007f5249250a0a0a0a0a0a0a0a, 0x55fdff0000005077fd24fff0a0a0a0aaaaaaaaa, 0xd5fdff001b685077fd24fff0a0a0a0afafafafa, 0x55fdff0000011197fd3f93f0a0aaaaa0a0aaaaa, 0x75fdff06c0691197fd3f93f0a0afafa0a0afafa, 0x55fdff00000142a7fde79e70aaa0aaa0aaa0aaa, 0x5dfdff30c30942a7fde79e70afa0afa0afa0afa, 0x20000410410000551041040c000c000c000c00, 0x20000480480000661201200c0c00000c0c0000, 0x20000492000000781248000c0c0c0c00000000, 0x200004924940007f5249250c0c0c0c0c0c0c0c, 0x8200004936dc0007fd24db70c0c0c0ccccccccc, 0xd60002493ffc5077fd24fff0c0c0c0cfcfcfcfc, 0x2200004da4dc0007fd369370c0ccccc0c0ccccc, 0x7600024fe4fd1197fd3f93f0c0cfcfc0c0cfcfc] : List Nat).getD (i - 384) 0
def wireData_416 (i : Nat) : Nat := ([0xa000069a69c0007fda69a70ccc0ccc0ccc0ccc, 0x5e000279e79d42a7fde79e70cfc0cfc0cfc0cfc, 0x3fdfd4104100007f5249250e0a0e0a0e0a0e0a, 0x3fdfd4804800007f5249250e0e0a0a0e0e0a0a, 0x3fdfd4920000007f5249250e0e0e0e0a0a0a0a, 0x3fdfd4924940007f5249250e0e0e0e0e0e0e0e, 0xd7fdff4936dc5077fd24fff0e0e0e0eeeeeeeee, 0x77fdff4da4dd1197fd3f93f0e0eeeee0e0eeeee, 0x5ffdff69a69d42a7fde79e70eee0eee0eee0eee, 0x31110400400000441001000f0000000f000000, 0x34140410000000501040000f000f0000000000, 0x35554410410000551041040f000f000f000f00, 0x835554411c701055510471c0f000f00ff00ff00, 0xd75556411f78507559047de0f000f00fff0fff0, 0x2355544704701115511c11c0f00ff000f00ff00, 0x77555647c4791195591f11e0f00fff00f00fff0, 0x3fdfd410410000551041040f020f020f020f02, 0x3fdfd4004000007f5249250f0a0a0a0f0a0a0a, 0x3fdfd4100000007f5249250f0a0f0a0a0a0a0a, 0x3fdfd4104100007f5249250f0a0f0a0f0a0f0a, 0xd7fdff411c705077fd24fff0f0a0f0affaaffaa, 0x77fdff4704711197fd3f93f0f0affaa0f0affaa, 0x355544924940007f5249250f0c0f0c0f0c0f0c, 0x3fdfd4924940007f5249250f0e0f0e0f0e0f0e, 0x38180480000000601200000f0f000000000000, 0x39998480480000661201200f0f00000f0f0000, 0x839998481f80406661207e00f0f0000ffff0000, 0xd7999a481fe8507669207fa0f0f0000fffff0f0, 0x3fdfd480480000661201200f0f02020f0f0202, 0x3fdfd4800000007f5249250f0f0a0a0a0a0a0a, 0x3fdfd4804800007f5249250f0f0a0a0f0f0a0a, 0xd7fdff481f805077fd24fff0f0f0a0affffaaaa] : List Nat).getD (i - 416) 0
def wireData_448 (i : Nat) : Nat := ([0x399984924940007f5249250f0f0c0c0f0f0c0c, 0x3fdfd4924940007f5249250f0f0e0e0f0f0e0e, 0x3dddc490490000771241240f0f0f000f0f0f00, 0x3fdfd4904900007f5249250f0f0f0a0f0f0f0a, 0x3e1e0492000000781248000f0f0f0f00000000, 0x3fdfd492000000781248000f0f0f0f02020202, 0x3fdfd4920000007f5249250f0f0f0f0a0a0a0a, 0x3e1e04924940007f5249250f0f0f0f0c0c0c0c, 0x3fdfd4924940007f5249250f0f0f0f0e0e0e0e, 0x3f5f44924100007d1249040f0f0f0f0f000f00, 0x3fdfd4924100007f5249250f0f0f0f0f0a0f0a, 0x3f9f84924800007e1249200f0f0f0f0f0f0000, 0x3fdfd4924800007f5249250f0f0f0f0f0f0a0a, 0x3fdfc4924900007f1249240f0f0f0f0f0f0f00, 0xd7e1e2493b6850778924eda0f0f0f0ff0f0f0f0, 0xd7e1e2493ffc5077fd24fff0f0f0f0ffcfcfcfc, 0x77999a4ec4e91196693b13a0f0ff0f00f0ff0f0, 0xa399984edf8141e6613b7e00f0ff0f0ffff0000, 0x77999a4fe4fd1197fd3f93f0f0ffcfc0f0ffcfc, 0x23e1e04fe0010187813f8000f0fffff00000000, 0x77e1e24fe0691197893f81a0f0fffff0000f0f0, 0x77fdff4fe0011197fd3f93f0f0fffff0a0aaaaa, 0xa3e1e04ffb0141e7813fec00f0ffffff0f00000, 0xa3f9f84fff8141e7e13ffe00f0fffffffff0000, 0x5f555671c71942a559c71c60ff00ff00ff00ff0, 0x8b555471dc7112d551c771c0ff00ff0ff00ff00, 0x2b5554770770533551dc1dc0ff0ff000ff0ff00, 0x5f555679e79d42a7fde79e70ffc0ffc0ffc0ffc, 0xb9998780780422661e01e00fff00000fff0000, 0x5f999a78c78942a669e31e20fff00f00fff00f0, 0x5ffdff78078142a7fde79e70fff0aaa0fff0aaa, 0xbe1e079e001028781e78000fff0fff00000000] : List Nat).getD (i - 448) 0
def wireData_480 (i : Nat) : Nat := ([0x5fe1e279e30942a789e78c20fff0fff00f000f0, 0x5ffdff79e00142a7fde79e70fff0fff0aaa0aaa, 0x8be1e079f86112d781e7e180fff0ffff000f000, 0x8bf5f479fc7112d7d1e7f1c0fff0fffff00ff00, 0x2b99987e07e0533661f81f80ffff0000ffff000, 0x2bdddc7f07f0533771fc1fc0fffff000fffff00, 0x200924920000000000001010101010101010, 0xd40202925b68507008006da10101010f0f0f0f0, 0x74020296c9691190081b01a1010f0f01010f0f0, 0x5c0202b2cb2942a008c30c210f010f010f010f0, 0x200820820000000000001100110011001100, 0x200900900000000000001111000011110000, 0x200924000000000000001111111100000000, 0x54000200000157f002492482020202020202020, 0x15554000000155002082082200220022002200, 0x19998000000466002402402222000022220000, 0x1e1e0000001078002490002222222200000000, 0x55fdff00000157f002492482222222222222222, 0x55fdff00000157f07e497ff22222222aaaaaaaa, 0x55fdff00000157f19e5fa5f2222aaaa2222aaaa, 0x55fdff00000157f2aeebaeb22aa22aa22aa22aa, 0x55fdff00000157f7f76db6d2a2a2a2a2a2a2a2a, 0x200820820155002082083000300030003000, 0xd40202821b6855700a086da30003000f0f0f0f0, 0x74020286c86915d00a1b21a3000f0f03000f0f0, 0x200900900466002402403030000030300000, 0xd40202901b6856700a406da30300000f0f0f0f0, 0x200924001078002490003030303000000000, 0x54020292492157f002492483030303030303030, 0xd40202925b6957f00a496da30303030f0f0f0f0, 0x74020296c06917900a5b01a3030f0f00000f0f0, 0x74020296c96957f00a5b25a3030f0f03030f0f0] : List Nat).getD (i - 480) 0
def wireData_512 (i : Nat) : Nat := ([0x5c0202b0cb0946e00ac32c230f000f030f000f0, 0x5c0202b2c30947a00acb0c230f030f000f000f0, 0x5c0202b2cb2957f00acb2ca30f030f030f030f0, 0x55ffff82082157f002492483222322232223222, 0x55ffff90090157f002492483232222232322222, 0x55ffff92400157f002492483232323222222222, 0x55ffff92492157f002492483232323232323232, 0x11310800800044002002003300000033000000, 0x14340820000050002080003300330000000000, 0x15754820820155002082083300330033003300, 0xd55756821b6855700a086da33003300f3f0f3f0, 0x815754821c701550520871c33003300ff00ff00, 0x75575686c86915d00a1b21a3300f3f03300f3f0, 0x2157548708701551121c21c3300ff003300ff00, 0x55ffff80080157f002492483322222233222222, 0x55ffff82000157f002492483322332222222222, 0x55ffff82082157f002492483322332233223322, 0x55575692492157f002492483330333033303330, 0x55ffff92492157f002492483332333233323332, 0x18380900000060002400003333000000000000, 0x19b98900900466002402403333000033330000, 0xd59b9a901b6856700a406da33330000f3f3f0f0, 0x819b98901f80466062407e033330000ffff0000, 0x55ffff90000157f002492483333222222222222, 0x55ffff90090157f002492483333222233332222, 0x559b9a92492157f002492483333303033333030, 0x55ffff92492157f002492483333323233333232, 0x1dfdc920920577002482483333330033333300, 0x55ffff92092157f002492483333332233333322, 0x1e3e0924001078002490003333333300000000, 0x55ffff92400157f002492483333333322222222, 0x55e3e292492157f002492483333333330303030] : List Nat).getD (i - 512) 0
def wireData_544 (i : Nat) : Nat := ([0x55ffff92492157f002492483333333332323232, 0x1f7f492482117d002492083333333333003300, 0x55ffff92482157f002492483333333333223322, 0x1fbf892490147e002492403333333333330000, 0x55ffff92490157f002492483333333333332222, 0x81e3e09256dd07807e495b733333333cccccccc, 0x81f7f4925c7117d0524971c33333333ff00ff00, 0x81fbf8925f8147e062497e033333333ffff0000, 0x219b9895a95c46619e56a573333cccc3333cccc, 0x75e3e296c06917900a5b01a3333f3f30000f0f0, 0x21dfdc9709705771125c25c3333ff003333ff00, 0x21e3e097e0010781825f8003333ffff00000000, 0x21fbf897e90147e1825fa403333ffff33330000, 0xa1fbf897ff8147e1e25ffe03333ffffffff0000, 0x95754aaaaac1552aeaaaab33cc33cc33cc33cc, 0x5d9b9ab0cb0946e00ac32c233f300f033f300f0, 0x5de3e2b2c30947a00acb0c233f333f300f000f0, 0x99b98b80b80466222e02e033ff000033ff0000, 0x9dfdcba0ba0577222e82e833ff330033ff3300, 0x9e3e0bae001078282eb80033ff33ff00000000, 0x9f7f4bae82117d282eba0833ff33ff33003300, 0x89f7f4bafc7117d2d2ebf1c33ff33ffff00ff00, 0x29dfdcbf0bf0577332fc2fc33ffff0033ffff00, 0x560202db6db557f7f76db6d3c3c3c3c3c3c3c3c, 0x820200db76dd0787ff6ddb73c3c3c3ccccccccc, 0x220200ddaddc4667ff76b773c3ccccc3c3ccccc, 0xa0200ebaebc1557ffaebaf3ccc3ccc3ccc3ccc, 0x35754c30c301555530c30c3f003f003f003f00, 0x39b98d80d80466663603603f3f00003f3f0000, 0x3e3e0db60010787836d8003f3f3f3f00000000, 0xa8000024924aa80800000004040404040404040, 0xa20000451452a80800000004400440044004400] : List Nat).getD (i - 544) 0
def wireData_576 (i : Nat) : Nat := ([0xa21414451c72b858500071c44004400ff00ff00, 0xa24444471472b919101c01c4400ff004400ff00, 0x8a0000681682a80800000004444000044440000, 0x8a1818681f82e86860007e044440000ffff0000, 0x2a00006da002a80800000004444444400000000, 0xaa00006db6dea80800000004444444444444444, 0xaa00006db6dea8087c005b744444444cccccccc, 0xaa00006db6dea8099c168174444cccc4444cccc, 0x2a60606fe003a989801f8004444ffff00000000, 0xaa00006db6dea80aaca28a344cc44cc44cc44cc, 0x8a8888781782ea2a20e00e044ff000044ff0000, 0x2aa0a07de003aa8a80e380044ff44ff00000000, 0xaa00006db6dea80ff5249254c4c4c4c4c4c4c4c, 0xaa00006db6dea80ffd24db74c4c4c4ccccccccc, 0xaa00006db6dea80ffd369374c4ccccc4c4ccccc, 0xaa00006db6dea80ffda69a74ccc4ccc4ccc4ccc, 0xa00200861862a80800000005000500050005000, 0xa00200861862b858000061850005000f000f000, 0xa01614861c72b858500071c50005000ff00ff00, 0xa00200861862b91800180185000f0005000f000, 0xa04644871872b919101c01c5000ff005000ff00, 0x880200b01b02a80800000005050000050500000, 0x880200b01b02e86800006c050500000f0f00000, 0x881a18b01f82e86860007e050500000ffff0000, 0x280200b6c002a80800000005050505000000000, 0xa80200b6db6aa80800000005050505050505050, 0xfc0202b6db6af87808006da50505050f0f0f0f0, 0x280200b6c003a988001b0005050f0f000000000, 0xfc0202b6db6bb998081b01a5050f0f05050f0f0, 0x286260b7e003a989801f8005050ffff00000000, 0x880200b01b02ea2800c00c050f0000050f00000, 0x280200b6c003aa8800c300050f050f000000000] : List Nat).getD (i - 576) 0
def wireData_608 (i : Nat) : Nat := ([0xfc0202b6db6beaa808c30c250f050f050f050f0, 0x888a88b81b82ea2a20e00e050ff000050ff0000, 0x28a2a0bee003aa8a80e380050ff50ff00000000, 0xaa0200fffffea80800000005454545454545454, 0x820200c01c02a80800000005500000055000000, 0x821614c01c72b858500071c55000000ff00ff00, 0x821a18c01f82e86860007e055000000ffff0000, 0x220200c70002a80800000005500550000000000, 0xa20200c71c72a80800000005500550055005500, 0xa20604c71c72b818100001c550055005500ff00, 0xa21614c71c72b85800002085500550077007700, 0x221614c70002b858500071c55005500aa00aa00, 0xa20200c71c72b858000061855005500f500f500, 0xa21614c71c72b858500071c55005500ff00ff00, 0xa24644c71c72b91800080085500770055007700, 0x824644c01c02b919101c01c5500aa005500aa00, 0xa20200c71c72b91800180185500f5005500f500, 0x224644c70072b919101c01c5500ff000000ff00, 0xa24644c71c72b919101c01c5500ff005500ff00, 0xa25654c71c72b959501c71c5500ff00ff00ff00, 0x226260c7e003a989801f8005500ffff00000000, 0xaa0200efbefea80800000005544554455445544, 0xaa0200f7df7aa80800000005550555055505550, 0xaa0200fffffea80800000005554555455545554, 0xa0200f80002a80800000005555000000000000, 0x8a0200f81f82a80800000005555000055550000, 0x8a0a08f81f82e82820000e05555000055ff0000, 0x8a1a18f81f82e86800002405555000077770000, 0xa1a18f80002e86860007e055550000aaaa0000, 0x8a0200f81f82e86800006c055550000f5f50000, 0x8a1a18f81f82e86860007e055550000ffff0000, 0xaa0200fdbfdea80800000005555444455554444] : List Nat).getD (i - 608) 0
def wireData_640 (i : Nat) : Nat := ([0xaa0200fedfeaa80800000005555505055555050, 0xaa0200fffffea80800000005555545455555454, 0xaa0200ff1ff2a80800000005555550055555500, 0x2a0200ffe002a80800000005555555500000000, 0xaa0200fff6dea80800000005555555544444444, 0xaa0200fffb6aa80800000005555555550505050, 0xaa0200fffffea80800000005555555554545454, 0xaa0200fffc72a80800000005555555555005500, 0xaa0200ffff82a80800000005555555555550000, 0x7e1e1fffe002f8787c007ff55555555aaaaaaaa, 0x2a2220ffe003a8888003800555555ff00000000, 0x2a6260ffe003a98800090005555777700000000, 0xa6260f80003a989801f8005555aaaa00000000, 0xde6667f81f83b9999c1f81f5555aaaa5555aaaa, 0x2a0200ffe003a988001b0005555f5f500000000, 0x2a6260ffe003a989801f8005555ffff00000000, 0x8a8a88f81f82ea2800400405577000055770000, 0x2aa2a0ffe003aa8800410005577557700000000, 0x828a88c01c02ea2a20e00e055aa000055aa0000, 0x22a2a0c70003aa8a80e380055aa55aa00000000, 0xf6aaabc71c73eaaaace38e355aa55aa55aa55aa, 0x8a0200f81f82ea2800c00c055f5000055f50000, 0x2a0200ffe003aa8800c300055f555f500000000, 0xa8a88f80382ea2a20e00e055ff000000ff0000, 0x8a8a88f81f82ea2a20e00e055ff000055ff0000, 0x8a9a98f81f82ea6a60e07e055ff0000ffff0000, 0xaa2a0f8e003aa8a80e380055ff00ff00000000, 0x2aa2a0ffe003aa8a80e380055ff55ff00000000, 0x2ae2e0ffe003ab8b80ff80055ffffff00000000, 0xa9fffdb6db6aa80ff5249255a5a5a5a5a5a5a5a, 0x7dffffb6c002f87ffd24fff5a5a5a5aaaaaaaaa, 0xddffffb01b03b99ffd3f93f5a5aaaaa5a5aaaaa] : List Nat).getD (i - 640) 0
def wireData_672 (i : Nat) : Nat := ([0xf5ffff861863eaaffde79e75aaa5aaa5aaa5aaa, 0xa35754c71c72a80d51041045f005f005f005f00, 0xa35754c71c72b85d510471c5f005f00ff00ff00, 0xa35754c71c72b91d511c11c5f00ff005f00ff00, 0x8b9b98f81f82a80e61201205f5f00005f5f0000, 0x8b9b98f81f82e86e61207e05f5f0000ffff0000, 0x2be3e0ffe002a80f81248005f5f5f5f00000000, 0x2be3e0ffe003a98f813f8005f5fffff00000000, 0x8b9b98f81f82ea2e61e01e05fff00005fff0000, 0x2be3e0ffe003aa8f81e78005fff5fff00000000, 0xfc000224924bfff802492486060606060606060, 0xa35554451452bd5802082086600660066006600, 0x8b9998681682ee6802402406666000066660000, 0x2be1e06da003af8802490006666666600000000, 0xfffdff6db6dffff802492486666666666666666, 0xa00200861862bd5802082087000700070007000, 0xf40202965963fff802492487030703070307030, 0x880200b01b02ee6802402407070000070700000, 0xdc0202b25b23fff802492487070303070703030, 0x280200b6c003af8802490007070707000000000, 0x7c0202b6c923fff802492487070707030303030, 0xfc0202b6db6bfff802492487070707070707070, 0xfc0202b6db6bfff80a496da70707070f0f0f0f0, 0xfc0202b6db6bfff80a5b25a7070f0f07070f0f0, 0xfc0202b6db6bfff80acb2ca70f070f070f070f0, 0xa15754861862bd5802082087300730073007300, 0x899b98b01b02ee6802402407373000073730000, 0x29e3e0b6c003af8802490007373737300000000, 0xa20200c71c72bd5802082087500750075007500, 0x8a0200f81f82ee6802402407575000075750000, 0x2a0200ffe003af8802490007575757500000000, 0x835754c21c22bd5802082087700330077003300] : List Nat).getD (i - 672) 0
def wireData_704 (i : Nat) : Nat := ([0x235754c70822bd5802082087700770033003300, 0xa35754c71c72bd5802082087700770077007700, 0xa35754c71c72bd58520871c77007700ff00ff00, 0xa35754c71c72bd59121c21c7700ff007700ff00, 0x839b98d01d02ee6802402407733000077330000, 0x23e3e0d74003af8802490007733773300000000, 0xb9b98f80902ee6802402407777000033330000, 0x8b9b98f81f82ee6802402407777000077770000, 0x8b9b98f81f82ee6862407e077770000ffff0000, 0xbe3e0fa4003af8802490007777333300000000, 0x2be3e0ffe003af8802490007777777700000000, 0x2be3e0ffe003af89825f8007777ffff00000000, 0x8b9b98f81f82ee6a22e02e077ff000077ff0000, 0x2be3e0ffe003af8a82eb80077ff77ff00000000, 0xa35754c71c72bd5d530c30c7f007f007f007f00, 0x8b9b98f81f82ee6e63603607f7f00007f7f0000, 0x2be3e0ffe003af8f836d8007f7f7f7f00000000, 0x8924928080808080808080, 0xd40002001b68507008926da80808080f0f0f0f0, 0x74000206c0691190089b49a8080f0f08080f0f0, 0x5c000230c30942a008d34d280f080f080f080f0, 0x551145148800880088008800, 0x661a05a08888000088880000, 0x781b68008888888800000000, 0x7fdb6db78888888888888888, 0x541c1f0000005077fdb6fff88888888aaaaaaaa, 0x8000000016dc0007fdb6db788888888cccccccc, 0xd40002001b685077fdb6fff88888888f8f8f8f8, 0x5464670000011197fdbfdbf8888aaaa8888aaaa, 0x20000005a05c0007fdb6db78888cccc8888cccc, 0x74000206c0691197fdbfdbf8888f8f88888f8f8, 0x54a8ab00000142a7fdf7df788aa88aa88aa88aa] : List Nat).getD (i - 704) 0
def wireData_736 (i : Nat) : Nat := ([0x8000028a28c0007fdb6db788cc88cc88cc88cc, 0x5c000230c30942a7fdf7df788f888f888f888f8, 0x1fdfd0000000007fdb6db78a8a8a8a8a8a8a8a, 0x200004924940007fdb6db78c8c8c8c8c8c8c8c, 0x2009249200007fdb6db79898989898989898, 0x15500218618a000a000a000a000, 0xd40002001b6855700a186daa000a000f0f0f0f0, 0x74000206c06915d00a1b61aa000f0f0a000f0f0, 0x466002c06c0a0a00000a0a00000, 0xd40002001b6856700ac06daa0a00000f0f0f0f0, 0x1078002db000a0a0a0a000000000, 0x54000200000157f00adb6daa0a0a0a0a0a0a0a0, 0x541c1f00000157f07edb7ffa0a0a0a0aaaaaaaa, 0xd40002001b6957f00adb6daa0a0a0a0f0f0f0f0, 0x54646700000157f19edfedfa0a0aaaaa0a0aaaa, 0x74000206c06917900adb01aa0a0f0f00000f0f0, 0x74000206c06957f00adb6daa0a0f0f0a0a0f0f0, 0x54a8ab00000157f2aefbefba0aaa0aaa0aaa0aa, 0x5c000230c30946e00ac36c2a0f000f0a0f000f0, 0x5c000230c30947a00adb0c2a0f0a0f000f000f0, 0x5c000230c30957f00adb6daa0f0a0f0a0f0a0f0, 0x55fdff00000157f00adb6daa2a2a2a2a2a2a2a2, 0x56000249249557f00adb6daa4a4a4a4a4a4a4a4, 0x54000200000157f7fffffffa8a8a8a8a8a8a8a8, 0x541c1f00000157f7fffffffa8a8a8a8aaaaaaaa, 0x54646700000157f7fffffffa8a8aaaaa8a8aaaa, 0x54a8ab00000157f7fffffffa8aaa8aaa8aaa8aa, 0x1111000000004444300700aa000000aa000000, 0x141400000000505031c000aa00aa0000000000, 0x155540000001555531c71caa00aa00aa00aa00, 0x555d5f00000055757f1c7ffaa00aa00aaaaaaaa, 0xd55556001b6855755b1c7deaa00aa00faf0faf0] : List Nat).getD (i - 736) 0
def wireData_768 (i : Nat) : Nat := ([0x815554001c701555531c71caa00aa00ff00ff00, 0x55757700000115d5df1ff1faa00aaaaaa00aaaa, 0x75555606c06915d55b1f71eaa00faf0aa00faf0, 0x2155540700701555531c71caa00ff00aa00ff00, 0x1fdfd0000001557f73cf3daa0aaa0aaa0aaa0a, 0x55fdff00000157f5535d75caa22aa22aa22aa22, 0x9fdfd30c3081557f73cf3daa5aaa5aaa5aaa5a, 0x155540000001557ffbefbfaa88aa88aa88aa88, 0x55555600000157f55bdf7deaaa0aaa0aaa0aaa0, 0x55555600000157f7fffffffaaa8aaa8aaa8aaa8, 0x18180000000060603e0000aaaa000000000000, 0x19998000000466663e07e0aaaa0000aaaa0000, 0x559d9f00000056767fe07ffaaaa0000aaaaaaaa, 0xd5999a001b6856766be07faaaaa0000fafaf0f0, 0x819998001f80466663e07e0aaaa0000ffff0000, 0x55b9bb00000146e6efe3fe3aaaa00aaaaaa00aa, 0x1fdfd0000004667f7e4fe5aaaa0a0aaaaa0a0a, 0x55fdff00000157f663e97e8aaaa2222aaaa2222, 0x21fdfd06c0684667f7e4fe5aaaa5a5aaaaa5a5a, 0x199980000004667fff6ff7aaaa8888aaaa8888, 0x55999a00000157f66bfb7faaaaaa0a0aaaaa0a0, 0x55999a00000157f7fffffffaaaaa8a8aaaaa8a8, 0x1dddc000000577773fc7fcaaaaaa00aaaaaa00, 0x1e1e0000001078783ff800aaaaaaaa00000000, 0x55e5e700000117979fff81faaaaaaaa0000aaaa, 0x55e9eb00000147a7afff8e3aaaaaaaa00aa00aa, 0x1fdfd0000010787f7ff925aaaaaaaa0a0a0a0a, 0x55fdff00000157f783ffa48aaaaaaaa22222222, 0x81fdfd001b690787f7ff925aaaaaaaa5a5a5a5a, 0x1e1e00000010787ffffdb7aaaaaaaa88888888, 0x55e1e200000157f78bffedaaaaaaaaaa0a0a0a0, 0x55e1e200000157f7fffffffaaaaaaaaa8a8a8a8] : List Nat).getD (i - 768) 0
def wireData_800 (i : Nat) : Nat := ([0x1f5f400000117d7d3fff1caaaaaaaaaa00aa00, 0x1f9f800000147e7e3fffe0aaaaaaaaaaaa0000, 0x55fdff00000157f7fffffffaaaaaaaaaaaaaaaa, 0x81e1e00016dd0787ffffdb7aaaaaaaacccccccc, 0xd5fdff0016dd57f7fffffffaaaaaaaaeeeeeeee, 0xd5fdff001b6957f7fffffffaaaaaaaafafafafa, 0x81f5f4001c7117d7d3fff1caaaaaaaaff00ff00, 0xd5fdff001c7157f7fffffffaaaaaaaaffaaffaa, 0x81f9f8001f8147e7e3fffe0aaaaaaaaffff0000, 0xd5fdff001f8157f7fffffffaaaaaaaaffffaaaa, 0x21999805a05c4667fff6ff7aaaaccccaaaacccc, 0x75fdff05a05d57f7fffffffaaaaeeeeaaaaeeee, 0x75e1e206c06917978bff81aaaaafafa0000f0f0, 0x75fdff06c06957f7fffffffaaaafafaaaaafafa, 0x21dddc070070577773fc7fcaaaaff00aaaaff00, 0x75fdff07007157f7fffffffaaaaffaaaaaaffaa, 0x21e1e007e001078783ff800aaaaffff00000000, 0x21f9f807e00147e7e3fffe0aaaaffffaaaa0000, 0x75fdff07e00157f7fffffffaaaaffffaaaaaaaa, 0xa1f9f807ff8147e7e3fffe0aaaaffffffff0000, 0x9555428a28c1557ffbefbfaaccaaccaaccaacc, 0x5dfdff28a28d57f7fffffffaaeeaaeeaaeeaaee, 0x5d999a30c30946e66be37e2aafa00f0aafa00f0, 0x5de1e230c30947a78bff8c2aafaaafa00f000f0, 0x5dfdff30c30957f7fffffffaafaaafaaafaaafa, 0x99998380380466663e07e0aaff0000aaff0000, 0x9dddc380380577773fc7fcaaffaa00aaffaa00, 0x5dfdff38038157f7fffffffaaffaaaaaaffaaaa, 0x9e1e038e001078783ff800aaffaaff00000000, 0x9f5f438e00117d7d3fff1caaffaaffaa00aa00, 0x5dfdff38e00157f7fffffffaaffaaffaaaaaaaa, 0x89f5f438fc7117d7d3fff1caaffaaffff00ff00] : List Nat).getD (i - 800) 0
def wireData_832 (i : Nat) : Nat := ([0x29dddc3f03f0577773fc7fcaaffff00aaffff00, 0x55fdff00000157f7fffffffabaaabaaabaaabaa, 0x55fdff00000157f7fffffffababaaaaababaaaa, 0x55fdff00000157f7fffffffababababaaaaaaaa, 0x56000249249557f7fffffffacacacacacacacac, 0x57fdff49249557f7fffffffaeaeaeaeaeaeaeae, 0x355544104101555531c71caf00af00af00af00, 0x57fdff41041157f7fffffffafaaafaaafaaafaa, 0x39998480480466663e07e0afaf0000afaf0000, 0x57fdff48048157f7fffffffafafaaaaafafaaaa, 0x3e1e0492001078783ff800afafafaf00000000, 0x57fdff49200157f7fffffffafafafafaaaaaaaa, 0x54020292492157f00adb6dab0b0b0b0b0b0b0b0, 0x55ffff92492157f7fffffffbabababababababa, 0x157548208201555531c71cbb00bb00bb00bb00, 0x55ffff82082157f7fffffffbbaabbaabbaabbaa, 0x19b98900900466663e07e0bbbb0000bbbb0000, 0x55ffff90090157f7fffffffbbbbaaaabbbbaaaa, 0x1e3e0924001078783ff800bbbbbbbb00000000, 0x55ffff92400157f7fffffffbbbbbbbbaaaaaaaa, 0xa00000041042a8080010410c000c000c000c000, 0xa00000041862b8580010618c000c000f000f000, 0xa01414041c72b858501071cc000c000ff00ff00, 0xa00000061062b9180018418c000f000c000f000, 0xa04444071072b919101c41cc000ff00c000ff00, 0x880000201202a8080080480c0c00000c0c00000, 0x880000201b02e86800806c0c0c00000f0f00000, 0x881818201f82e86860807e0c0c00000ffff0000, 0x280000248002a8080092000c0c0c0c000000000, 0xa8000024924aa8080892492c0c0c0c0c0c0c0c0, 0xa800002496dea8087c925b7c0c0c0c0cccccccc, 0xfc0002249b6af87808926dac0c0c0c0f0f0f0f0] : List Nat).getD (i - 832) 0
def wireData_864 (i : Nat) : Nat := ([0xa8000025b25ea8099c96c97c0c0ccccc0c0cccc, 0x28000026c003a988009b000c0c0f0f000000000, 0xfc000226d26bb998089b49ac0c0f0f0c0c0f0f0, 0x28606027e003a989809f800c0c0ffff00000000, 0xa800002cb2cea80aacb2cb3c0ccc0ccc0ccc0cc, 0x880000301302ea2800c04c0c0f00000c0f00000, 0x28000034c003aa8800d3000c0f0c0f000000000, 0xfc000234d34beaa808d34d2c0f0c0f0c0f0c0f0, 0x888888381382ea2a20e04e0c0ff0000c0ff0000, 0x28a0a03ce003aa8a80f3800c0ffc0ff00000000, 0xa9fdfd24924aa8080892492c2c2c2c2c2c2c2c2, 0xaa00006db6dea8080892492c4c4c4c4c4c4c4c4, 0xa00000041042a80ffdb6db7c888c888c888c888, 0x880000201202a80ffdb6db7c8c88888c8c88888, 0x280000248002a80ffdb6db7c8c8c8c888888888, 0xa8000024924aa80ffdb6db7c8c8c8c8c8c8c8c8, 0xa800002496dea80ffdb6db7c8c8c8c8cccccccc, 0xa8000025b25ea80ffdb6db7c8c8ccccc8c8cccc, 0xa800002cb2cea80ffdb6db7c8ccc8ccc8ccc8cc, 0xa9fdfd24924aa80ffdb6db7cacacacacacacaca, 0x820000401402a80c4100500cc000000cc000000, 0x821414401c72b85c510071ccc000000ff00ff00, 0x821818401f82e86c61007e0cc000000ffff0000, 0x824444421422b91c4108508cc003300cc003300, 0x220000450002a80d0114000cc00cc0000000000, 0x221414450822b85d0114208cc00cc0033003300, 0xa20000451452a80d5114514cc00cc00cc00cc00, 0xa20404451472b81d511451ccc00cc00cc00ff00, 0xa200004516dea80d7d145b7cc00cc00cccccccc, 0xa21414451452b85d511471ccc00cc00ee00ee00, 0xa20000451c72b85d511471ccc00cc00fc00fc00, 0xa21414451c72b85d511471ccc00cc00ff00ff00] : List Nat).getD (i - 864) 0
def wireData_896 (i : Nat) : Nat := ([0xa2000045b45ea80ddd16d17cc00cccccc00cccc, 0xa24444451452b91d511c51ccc00ee00cc00ee00, 0xa20000471472b91d511c51ccc00fc00cc00fc00, 0x224444470072b91d111c01ccc00ff000000ff00, 0xa24444471472b91d511c51ccc00ff00cc00ff00, 0xa25454471c72b95d511c71ccc00ff00ff00ff00, 0x22606047e003a98d811f800cc00ffff00000000, 0xa200004d34d6a80ff534d35cc0ccc0ccc0ccc0c, 0xa200004d36dea80ffd34db7cc0ccc0ccccccccc, 0xa200004db4dea80ffd36d37cc0ccccccc0ccccc, 0xf6a8ab451453eaad5155554cc22cc22cc22cc22, 0x828888501502ea2c4140540cc330000cc330000, 0x22a0a0554003aa8d0155000cc33cc3300000000, 0xf600025d75d7eaaff575d75cc3ccc3ccc3ccc3c, 0xaa00006db6dea80d5114514cc44cc44cc44cc44, 0x820000401402a80ffdb6db7cc888888cc888888, 0x220000450002a80ffdb6db7cc88cc8888888888, 0xa20000451452a80ffdb6db7cc88cc88cc88cc88, 0xa200004516dea80ffdb6db7cc88cc88cccccccc, 0xa2000045b45ea80ffdb6db7cc88cccccc88cccc, 0xa200004d34d6a80ffdb6db7cc8ccc8ccc8ccc8c, 0xf6a8ab451453eaaffdf7df7ccaaccaaccaaccaa, 0xaa000065965aa80d5996596ccc0ccc0ccc0ccc0, 0xaa000065965aa80ffdb6db7ccc8ccc8ccc8ccc8, 0xa0000680002a80e01a0000cccc000000000000, 0xa1818680902e86e01a0240cccc000033330000, 0x8a0000681682a80e61a05a0cccc0000cccc0000, 0x8a00006816dea80e7da05b7cccc0000cccccccc, 0x8a0808681782e82e61a05e0cccc0000ccff0000, 0x8a1818681682e86e61a07e0cccc0000eeee0000, 0x8a0000681f82e86e61a07e0cccc0000fcfc0000, 0x8a1818681f82e86e61a07e0cccc0000ffff0000] : List Nat).getD (i - 896) 0
def wireData_928 (i : Nat) : Nat := ([0x8a000068b68ea80eeda2da3cccc00cccccc00cc, 0x8a0000693696a80ff5a4da5cccc0c0ccccc0c0c, 0x8a00006936dea80ffda4db7cccc0c0ccccccccc, 0x8a000069b69ea80ffda6da7cccc0ccccccc0ccc, 0xde6467681683b99e61a95a8cccc2222cccc2222, 0xa60606a4003a98e01a9000cccc333300000000, 0xde00026b76b7b99ff5addadcccc3c3ccccc3c3c, 0xaa00006db6dea80e61a05a0cccc4444cccc4444, 0xa0000680002a80ffdb6db7cccc888888888888, 0x8a0000681682a80ffdb6db7cccc8888cccc8888, 0x8a00006816dea80ffdb6db7cccc8888cccccccc, 0x8a000068b68ea80ffdb6db7cccc88cccccc88cc, 0x8a0000693696a80ffdb6db7cccc8c8ccccc8c8c, 0xde6467681683b99ffdbfdbfccccaaaaccccaaaa, 0xaa00006c96caa80e69b25b2ccccc0c0ccccc0c0, 0xaa00006c96caa80ffdb6db7ccccc8c8ccccc8c8, 0xaa00006d16d2a80f71b45b4cccccc00cccccc00, 0xaa00006d16d2a80ffdb6db7cccccc88cccccc88, 0x2a00006da002a80f81b6800cccccccc00000000, 0x2a00006da05ea80f9db6817cccccccc0000cccc, 0x2a00006da28ea80fadb68a3cccccccc00cc00cc, 0x2a00006da496a80ff5b6925cccccccc0c0c0c0c, 0x2a00006da4dea80ffdb6937cccccccc0c0ccccc, 0x2a00006da69ea80ffdb69a7cccccccc0ccc0ccc, 0x7e1c1f6da002f87f81b6a48cccccccc22222222, 0x7e00026dadb6f87ff5b6b6dcccccccc3c3c3c3c, 0xaa00006db6dea80f81b6800cccccccc44444444, 0x2a00006da002a80ffdb6db7cccccccc88888888, 0x2a00006da05ea80ffdb6db7cccccccc8888cccc, 0x2a00006da28ea80ffdb6db7cccccccc88cc88cc, 0x2a00006da496a80ffdb6db7cccccccc8c8c8c8c, 0x7e1c1f6da002f87ffdb6fffccccccccaaaaaaaa] : List Nat).getD (i - 928) 0
def wireData_960 (i : Nat) : Nat := ([0xaa00006db24aa80f89b6c92ccccccccc0c0c0c0, 0xaa00006db24aa80ffdb6db7ccccccccc8c8c8c8, 0xaa00006db452a80fd1b6d14cccccccccc00cc00, 0xaa00006db452a80ffdb6db7cccccccccc88cc88, 0xaa00006db682a80fe1b6da0cccccccccccc0000, 0xaa00006db682a80ffdb6db7cccccccccccc8888, 0xaa00006db6dea80ffdb6db7cccccccccccccccc, 0xaa00006dbffea80ffdb6db7ccccccccdcdcdcdc, 0xaa00006dbefea80ffdb6db7ccccccccddccddcc, 0xaa00006dbfdea80ffdb6db7ccccccccddddcccc, 0xfe1c1f6db6def87ffdb6fffcccccccceeeeeeee, 0xaa00006dbefeb85ffdb6fbfccccccccfcccfccc, 0xaa00006dbfdee86ffdb6ff7ccccccccfcfccccc, 0xfe00026dbffef87ffdb6fffccccccccfcfcfcfc, 0xaa14146dbefeb85ffdb6fbfccccccccffccffcc, 0xaa18186dbfdee86ffdb6ff7ccccccccffffcccc, 0x2a20206de003a88f81b7800ccccccff00000000, 0xaa00006ff6fea80ffdb6db7ccccdcdcccccdcdc, 0xaa00006fb6fea80ffdb6db7ccccddccccccddcc, 0xaa00006ff6dea80ffdb6db7ccccddddcccccccc, 0x2a60606da003a98f81bf800cccceeee00000000, 0xfe64676db6dfb99ffdbfdbfcccceeeecccceeee, 0xaa00006fb6feb91ffdbedbfccccfcccccccfccc, 0x2a00006fe003a98f81bf800ccccfcfc00000000, 0xaa00006ff6dfa98ffdbfdb7ccccfcfccccccccc, 0xfe00026ff6ffb99ffdbfdbfccccfcfcccccfcfc, 0xaa44446fb6feb91ffdbedbfccccffccccccffcc, 0x2a60606fe003a98f81bf800ccccffff00000000, 0xaa60606ff6dfa98ffdbfdb7ccccffffcccccccc, 0xaa00007df7dea80ffdb6db7ccdcccdcccdcccdc, 0xaa00007db7dea80ffdb6db7ccddccccccddcccc, 0xaa00007df6dea80ffdb6db7ccddccddcccccccc] : List Nat).getD (i - 960) 0
def wireData_992 (i : Nat) : Nat := ([0x8a8888681682ea2e61e05e0ccee0000ccee0000, 0x2aa0a06da003aa8f81f7800cceeccee00000000, 0xfea8ab6db6dfeaaffdf7df7cceecceecceeccee, 0x8a0000781782ea2e61e05e0ccfc0000ccfc0000, 0xaa00007db7deea2ffdf6df7ccfcccccccfccccc, 0x2a00007de003aa8f81f7800ccfcccfc00000000, 0xaa00007df6dfaa8ffdf7db7ccfcccfccccccccc, 0xfe00027df7dfeaaffdf7df7ccfcccfcccfcccfc, 0xa8888780382ea2e21e00e0ccff000000ff0000, 0x8a8888781782ea2e61e05e0ccff0000ccff0000, 0x8a9898781f82ea6e61e07e0ccff0000ffff0000, 0xaa0a078e003aa8e81e3800ccff00ff00000000, 0xaa88887db7deea2ffdf6df7ccffccccccffcccc, 0x2aa0a07de003aa8f81f7800ccffccff00000000, 0xaaa0a07df6dfaa8ffdf7db7ccffccffcccccccc, 0x2ae0e07fe003ab8f81ff800ccffffff00000000, 0xaa00006db6dea80ffdb6db7cdcccdcccdcccdcc, 0xaa00006db6dea80ffdb6db7cdcdcccccdcdcccc, 0xaa00006db6dea80ffdb6db7cdcdcdcdcccccccc, 0xabfdfd6db6dea80ffdb6db7cececececececece, 0xa35554451452a80d5114514cf00cf00cf00cf00, 0xa35554451c72b85d511471ccf00cf00ff00ff00, 0xa35554471472b91d511c51ccf00ff00cf00ff00, 0xab55546db6dea80ffdb6db7cfcccfcccfcccfcc, 0x8b9998681682a80e61a05a0cfcf0000cfcf0000, 0x8b9998681f82e86e61a07e0cfcf0000ffff0000, 0xab99986db6dea80ffdb6db7cfcfcccccfcfcccc, 0x2be1e06da002a80f81b6800cfcfcfcf00000000, 0xabe1e06db6dea80ffdb6db7cfcfcfcfcccccccc, 0x2be1e06fe003a98f81bf800cfcfffff00000000, 0x8b9998781782ea2e61e05e0cfff0000cfff0000, 0x2be1e07de003aa8f81f7800cfffcfff00000000] : List Nat).getD (i - 992) 0
def wireData_1024 (i : Nat) : Nat := ([0xa80200b6db6aa8080892492d0d0d0d0d0d0d0d0, 0xaa0200fffffea80ffdb6db7dcdcdcdcdcdcdcdc, 0xa20200c71c72a80d5114514dd00dd00dd00dd00, 0xa21614c71c72b85d511471cdd00dd00ff00ff00, 0xa24644c71c72b91d511c51cdd00ff00dd00ff00, 0xaa0200efbefea80ffdb6db7ddccddccddccddcc, 0x8a0200f81f82a80e61a05a0dddd0000dddd0000, 0x8a1a18f81f82e86e61a07e0dddd0000ffff0000, 0xaa0200fdbfdea80ffdb6db7ddddccccddddcccc, 0x2a0200ffe002a80f81b6800dddddddd00000000, 0xaa0200fff6dea80ffdb6db7ddddddddcccccccc, 0x2a6260ffe003a98f81bf800ddddffff00000000, 0x8a8a88f81f82ea2e61e05e0ddff0000ddff0000, 0x2aa2a0ffe003aa8f81f7800ddffddff00000000, 0xa00000041042bd580218618e000e000e000e000, 0xf40002041043fff80adb6dae0a0e0a0e0a0e0a0, 0x880000201202ee6802c06c0e0e00000e0e00000, 0xdc0002201203fff80adb6dae0e0a0a0e0e0a0a0, 0x280000248003af8802db000e0e0e0e000000000, 0x7c0002248003fff80adb6dae0e0e0e0a0a0a0a0, 0xfc000224924bfff80adb6dae0e0e0e0e0e0e0e0, 0xfc0002249b6bfff80adb6dae0e0e0e0f0f0f0f0, 0xfc000226d26bfff80adb6dae0e0f0f0e0e0f0f0, 0xfc000234d34bfff80adb6dae0f0e0f0e0f0e0f0, 0xfc000224924bfffffffffffe8e8e8e8e8e8e8e8, 0xa15554041042bd5d531c71cea00ea00ea00ea00, 0x899998201202ee6e63e07e0eaea0000eaea0000, 0x29e1e0248003af8f83ff800eaeaeaea00000000, 0xfdfdff24924bfffffffffffeaeaeaeaeaeaeaea, 0xa20000451452bd5d531c71cec00ec00ec00ec00, 0xaa00006db6debd5fffbefbfeccceccceccceccc, 0x8a0000681682ee6e63e07e0ecec0000ecec0000] : List Nat).getD (i - 1024) 0
def wireData_1056 (i : Nat) : Nat := ([0xaa00006db6deee6ffff6ff7ececccccececcccc, 0x2a00006da003af8f83ff800ecececec00000000, 0xaa00006db6dfaf8fffffdb7ececececcccccccc, 0xfe00026db6dffffffffffffecececececececec, 0x835554401402bd5d531c71cee00aa00ee00aa00, 0x235554450002bd5d531c71cee00ee00aa00aa00, 0xa35554451452bd5d531c71cee00ee00ee00ee00, 0xa35554451c72bd5d531c71cee00ee00ff00ff00, 0xa35554471472bd5d531c71cee00ff00ee00ff00, 0xa3fdfd4d34d6bd5ff73cf3dee0eee0eee0eee0e, 0x839998401402ee6e63e07e0eeaa0000eeaa0000, 0x23e1e0450003af8f83ff800eeaaeeaa00000000, 0xf7fdff451453fffffffffffeeaaeeaaeeaaeeaa, 0xab55546db6debd5fffbefbfeecceecceecceecc, 0xb9998680002ee6e63e07e0eeee0000aaaa0000, 0x8b9998681682ee6e63e07e0eeee0000eeee0000, 0x8b9998681f82ee6e63e07e0eeee0000ffff0000, 0x8bfdfd693696ee6ff7e4fe5eeee0e0eeeee0e0e, 0xbe1e0680003af8f83ff800eeeeaaaa00000000, 0xdffdff681683fffffffffffeeeeaaaaeeeeaaaa, 0xab99986db6deee6ffff6ff7eeeecccceeeecccc, 0x2be1e06da003af8f83ff800eeeeeeee00000000, 0x2bfdfd6da497af8ff7ff925eeeeeeee0e0e0e0e, 0x7ffdff6da003fffffffffffeeeeeeeeaaaaaaaa, 0xabe1e06db6dfaf8fffffdb7eeeeeeeecccccccc, 0xfffdff6db6dffffffffffffeeeeeeeeeeeeeeee, 0x2be1e06fe003af8f83ff800eeeeffff00000000, 0x8b9998781782ee6e63e07e0eeff0000eeff0000, 0x2be1e07de003af8f83ff800eeffeeff00000000, 0xa35554451452bd5d531c71cef00ef00ef00ef00, 0x8b9998681682ee6e63e07e0efef0000efef0000, 0x2be1e06da003af8f83ff800efefefef00000000] : List Nat).getD (i - 1056) 0
def wireData_1088 (i : Nat) : Nat := ([0x800200801802ac480200600f0000000f0000000, 0x800200801862bc580200618f0000000f000f000, 0x800200801b02ec6802006c0f0000000f0f00000, 0x801614801c72bc58520071cf0000000ff00ff00, 0x801a18801f82ec6862007e0f0000000ffff0000, 0xd4020280d80bacc80a03602f00000f0f00000f0, 0x800200821822bd580208608f0003000f0003000, 0x800200801802bd580218618f000a000f000a000, 0x200200860002ad080218000f000f00000000000, 0x200200860062bd180218018f000f0000000f000, 0x74020286030aed280a180c2f000f00000f000f0, 0x200200860822bd580218208f000f00030003000, 0x200200860002bd580218618f000f000a000a000, 0xa00200861862bd580218618f000f000f000f000, 0xa00604861872bd58121861cf000f000f000ff00, 0xa00200861b6abd580218618f000f000f050f050, 0xa00200861a6abd580a1869af000f000f0c0f0c0, 0xa00200861b62fd7802186d8f000f000f0f0f000, 0xf40202861b6afd780a186daf000f000f0f0f0f0, 0xa01614861862bd580218618f000f000f300f300, 0xa00200861c72bd580218618f000f000f500f500, 0xa01614861862bd58521871cf000f000fa00fa00, 0xa00200861c72bd58521871cf000f000fc00fc00, 0xa00200861efebd587e187bff000f000fcccfccc, 0xa01210861c62bd584218718f000f000ff00f000, 0xa01614861c72bd58521871cf000f000ff00ff00, 0xa01a18861fe2fd7862187f8f000f000fffff000, 0xa0020086d86abd580218618f000f050f000f050, 0xa0020086986abd580a1a61af000f0c0f000f0c0, 0x20020086c003ad88021b000f000f0f000000000, 0xa0020086d863bdd8021b618f000f0f0f000f000, 0xf4020286d86bbdd80a1b61af000f0f0f000f0f0] : List Nat).getD (i - 1088) 0
def wireData_1120 (i : Nat) : Nat := ([0xa04644861862bd580218618f000f300f000f300, 0xa00200871872bd580218618f000f500f000f500, 0xa04644861862bd59121c61cf000fa00f000fa00, 0xa00200871872bd59121c61cf000fc00f000fc00, 0xa0020087b87ebd599e1ee1ff000fcccf000fccc, 0x204644870072bd19121c01cf000ff000000ff00, 0xa04240871862bd59021c618f000ff00f000f000, 0xa04644871872bd59121c61cf000ff00f000ff00, 0xa05654871c72bd59521c71cf000ff00ff00ff00, 0x20626087e003ad89821f800f000ffff00000000, 0xa0626087f863bdd9821fe18f000fffff000f000, 0xa0aaa9861862bd5aa638e39f00af00af00af00a, 0xa00200965962bd580218618f010f010f010f010, 0xf40202861863fff80259658f020f020f020f020, 0x800200901902ee680240640f0300000f0300000, 0xd40202925923fff80249648f0303030f0303030, 0xa00200961962ff780258658f030f000f030f000, 0x200200964003af880259000f030f03000000000, 0x740202964923fff80259248f030f03030303030, 0xa00200965863bfd80259618f030f030f000f000, 0xa00200965963fff80259658f030f030f030f000, 0xf40202965963fff80259658f030f030f030f030, 0xf40202965b6bfff80a596daf030f030f0f0f0f0, 0xf4020296d96bfff80a5b65af030f0f0f030f0f0, 0xa80200b6db6abd580218618f050f050f050f050, 0xfc0202b6db6bfff80259658f070f070f070f070, 0xa00200861862bd580a9a69af080f080f080f080, 0x800200801802ee6802c06c0f0a00000f0a00000, 0xd40202801803fff80adb6daf0a0a0a0f0a0a0a0, 0xa00200861862ff7802d86d8f0a0f000f0a0f000, 0x200200860003af8802db000f0a0f0a000000000, 0x740202860003fff80adb6daf0a0f0a0a0a0a0a0] : List Nat).getD (i - 1120) 0
def wireData_1152 (i : Nat) : Nat := ([0xa00200861863bfd802db618f0a0f0a0f000f000, 0xa00200861863fff802db6d8f0a0f0a0f0a0f000, 0xf40202861863fff80adb6daf0a0f0a0f0a0f0a0, 0xf40202861b6bfff80adb6daf0a0f0a0f0f0f0f0, 0xf4020286d86bfff80adb6daf0a0f0f0f0a0f0f0, 0xf40202965963fff80adb6daf0b0f0b0f0b0f0b0, 0xa80200a69a6abd580a9a69af0c0f0c0f0c0f0c0, 0xfc0202a69a6bfff80adb6daf0e0f0e0f0e0f0e0, 0x80200b00002ae0802c0000f0f0000000000000, 0x5c0202b0006abe180ac001af0f000000000f0f0, 0x80200b00302ee2802c00c0f0f0000000f00000, 0x80200b00902ee6802c0240f0f0000030300000, 0x80200b00002ee6802c06c0f0f00000a0a00000, 0x880200b01b02ee6802c06c0f0f00000f0f00000, 0x880200b01b6aee6802c06c0f0f00000f0f05050, 0x880200b01b4aee680ac06d2f0f00000f0f0c0c0, 0x880200b01b62fe7802c06d8f0f00000f0f0f000, 0xdc0202b01b6afe780ac06daf0f00000f0f0f0f0, 0x880a08b01b82ee6822c06e0f0f00000f0ff0000, 0x881a18b01b02ee6802c06c0f0f00000f3f30000, 0x880200b01f82ee6802c06c0f0f00000f5f50000, 0x881a18b01b02ee6862c07e0f0f00000fafa0000, 0x880200b01f82ee6862c07e0f0f00000fcfc0000, 0x880200b01fdeee687ec07f7f0f00000fcfccccc, 0x881210b01f02ee6842c07c0f0f00000fff00000, 0x881614b01f72fe7852c07dcf0f00000fff0ff00, 0x881a18b01f82ee6862c07e0f0f00000ffff0000, 0x880200b0db0aee6802c06c0f0f00050f0f00050, 0x880200b09b0aee680ac26c2f0f000c0f0f000c0, 0x80200b0c003ae8802c3000f0f000f000000000, 0x880200b0db03eee802c36c0f0f000f0f0f00000, 0xdc0202b0db0beee80ac36c2f0f000f0f0f000f0] : List Nat).getD (i - 1152) 0
def wireData_1184 (i : Nat) : Nat := ([0x886665b01b02ee6996c4ec5f0f00a0af0f00a0a, 0x880200b25b22ee6802c06c0f0f01010f0f01010, 0xdc0202b01b03fff802c96c8f0f02020f0f02020, 0x880200b21b22ff7802c86c8f0f03000f0f03000, 0x80200b24003af8802c9000f0f0303000000000, 0x5c0202b24923fff802c9248f0f0303030303030, 0x880200b25b03efe802c96c0f0f03030f0f00000, 0x880200b25b23fff802c96c8f0f03030f0f03000, 0xdc0202b25b23fff802c96c8f0f03030f0f03030, 0xdc0202b25b6bfff80ac96daf0f03030f0f0f0f0, 0xdc0202b2db2bfff80acb6caf0f030f0f0f030f0, 0xa80200b6db6aee6802c06c0f0f05050f0f05050, 0xfc0202b6db6bfff802c96c8f0f07070f0f07070, 0x880200b01b02ee680ad26d2f0f08080f0f08080, 0x880200b01b02ff7802d86d8f0f0a000f0f0a000, 0x80200b00003af8802db000f0f0a0a000000000, 0x5c0202b00003fff80adb6daf0f0a0a0a0a0a0a0, 0x880200b01b03efe802db6c0f0f0a0a0f0f00000, 0x880200b01b03fff802db6d8f0f0a0a0f0f0a000, 0xdc0202b01b03fff80adb6daf0f0a0a0f0f0a0a0, 0xdc0202b01b6bfff80adb6daf0f0a0a0f0f0f0f0, 0xdc0202b0db0bfff80adb6daf0f0a0f0f0f0a0f0, 0xdc0202b25b23fff80adb6daf0f0b0b0f0f0b0b0, 0xa80200b49b4aee680ad26d2f0f0c0c0f0f0c0c0, 0xfc0202b49b4bfff80adb6daf0f0e0e0f0f0e0e0, 0xa80200b61b62ff7802d86d8f0f0f000f0f0f000, 0xfc0202b65b63fff802d96d8f0f0f030f0f0f030, 0xfc0202b61b63fff80adb6daf0f0f0a0f0f0f0a0, 0x280200b6c003af8802db000f0f0f0f000000000, 0x280200b6c06baf8802db000f0f0f0f000005050, 0x280200b6c04baf880adb012f0f0f0f00000c0c0, 0x280200b6c063bf9802db018f0f0f0f00000f000] : List Nat).getD (i - 1184) 0
def wireData_1216 (i : Nat) : Nat := ([0x7c0202b6c06bbf980adb01af0f0f0f00000f0f0, 0x280200b6c30baf8802db000f0f0f0f000500050, 0x280200b6c20baf880adb082f0f0f0f000c000c0, 0x280200b6c303efa802db0c0f0f0f0f000f00000, 0x7c0202b6c30befa80adb0c2f0f0f0f000f000f0, 0x281e1db6c003af8876db125f0f0f0f00a0a0a0a, 0x280200b6c923af8802db000f0f0f0f010101010, 0x7c0202b6c003fff802db248f0f0f0f020202020, 0x280200b6c823bfd802db208f0f0f0f030003000, 0x280200b6c903efe802db240f0f0f0f030300000, 0x280200b6c923fff802db248f0f0f0f030303000, 0x7c0202b6c923fff802db248f0f0f0f030303030, 0x7c0202b6c96bfff80adb25af0f0f0f03030f0f0, 0x7c0202b6cb2bfff80adb2caf0f0f0f030f030f0, 0xa80200b6db6baf8802db000f0f0f0f050505050, 0xfc0202b6db6bfff802db248f0f0f0f070707070, 0x280200b6c003af880adb492f0f0f0f080808080, 0x280200b6c003bfd802db618f0f0f0f0a000a000, 0x280200b6c003efe802db6c0f0f0f0f0a0a00000, 0x280200b6c003fff802db6d8f0f0f0f0a0a0a000, 0x7c0202b6c003fff80adb6daf0f0f0f0a0a0a0a0, 0x7c0202b6c06bfff80adb6daf0f0f0f0a0a0f0f0, 0x7c0202b6c30bfff80adb6daf0f0f0f0a0f0a0f0, 0x7c0202b6c923fff80adb6daf0f0f0f0b0b0b0b0, 0xa80200b6d24baf880adb492f0f0f0f0c0c0c0c0, 0xfc0202b6d24bfff80adb6daf0f0f0f0e0e0e0e0, 0xa80200b6d863bfd802db618f0f0f0f0f000f000, 0xfc0202b6d963fff802db658f0f0f0f0f030f030, 0xfc0202b6d863fff80adb6daf0f0f0f0f0a0f0a0, 0xa80200b6db03efe802db6c0f0f0f0f0f0f00000, 0xfc0202b6db23fff802db6c8f0f0f0f0f0f03030, 0xfc0202b6db03fff80adb6daf0f0f0f0f0f0a0a0] : List Nat).getD (i - 1216) 0
def wireData_1248 (i : Nat) : Nat := ([0xa80200b6db63fff802db6d8f0f0f0f0f0f0f000, 0xfc0202b6db6bfff80adb6daf0f0f0f0f0f0f0f0, 0xfc0202b6db7ffff81edb6dff0f0f0f0f0f0fcfc, 0xfc0202b6dbeffff82edb6fbf0f0f0f0f0fcf0fc, 0xfc0202b6dffffff80adb6daf0f0f0f0f4f4f4f4, 0xfc0202b6df7bfff80adb6daf0f0f0f0f5f0f5f0, 0xfc0202b6dfebfff80adb6daf0f0f0f0f5f5f0f0, 0xfc0202b6db6bfff87edb7fff0f0f0f0f8f8f8f8, 0xfc1e1fb6db6bfff87edb7fff0f0f0f0fafafafa, 0xfc0202b6df7bfff85adb7def0f0f0f0fcf0fcf0, 0xfc0202b6dfebfff86adb7faf0f0f0f0fcfcf0f0, 0xfc0202b6dffffff87edb7fff0f0f0f0fcfcfcfc, 0xfc1616b6df7bfff85adb7def0f0f0f0fff0fff0, 0xfc1a1ab6dfebfff86adb7faf0f0f0f0fffff0f0, 0xfc0202b6fb6ffff88edbedbf0f0f0fcf0f0f0fc, 0x282220b6e003af8882db800f0f0f0ff00000000, 0x286260b6c003af8802db000f0f0f3f300000000, 0xfc0202b7fb7ffff80adb6daf0f0f4f4f0f0f4f4, 0xfc0202b7db7bfff80adb6daf0f0f5f0f0f0f5f0, 0x280200b7e003af8802db000f0f0f5f500000000, 0xfc0202b7fb6bfff80adb6daf0f0f5f5f0f0f0f0, 0xfc0202b6db6bfff99edfedff0f0f8f8f0f0f8f8, 0x286260b6c003af8982df800f0f0fafa00000000, 0xfc6667b6db6bfff99edfedff0f0fafaf0f0fafa, 0xfc0202b7db7bfff91adf6def0f0fcf0f0f0fcf0, 0x280200b7e003af8982df800f0f0fcfc00000000, 0x280200b7e05faf899edf817f0f0fcfc0000cccc, 0xfc0202b7fb6bfff98adfedaf0f0fcfcf0f0f0f0, 0xfc0202b7fb7ffff99edfedff0f0fcfcf0f0fcfc, 0xfc0202b7fffffff9fedfffff0f0fcfcfcfcfcfc, 0x284240b7c003af8902df000f0f0fff000000000, 0x284644b7c073bf9912df01cf0f0fff00000ff00] : List Nat).getD (i - 1248) 0
def wireData_1280 (i : Nat) : Nat := ([0xfc4646b7db7bfff91adf6def0f0fff0f0f0fff0, 0x286260b7e003af8982df800f0f0ffff00000000, 0xfc6262b7fb6bfff98adfedaf0f0fffff0f0f0f0, 0x888a88b01b02ee6802c06c0f0f30000f0f30000, 0x28a2a0b6c003af8802db000f0f3f0f300000000, 0xfc0202befbeffff80adb6daf0f4f0f4f0f4f0f4, 0x880200b81b82ee6802c06c0f0f50000f0f50000, 0xfc0202bedbebfff80adb6daf0f5f0f0f0f5f0f0, 0x280200bee003af8802db000f0f5f0f500000000, 0xfc0202befb6bfff80adb6daf0f5f0f5f0f0f0f0, 0xfc0202b6db6bfffaaefbefbf0f8f0f8f0f8f0f8, 0x888a88b01b02ee6a22e06e0f0fa0000f0fa0000, 0x28a2a0b6c003af8a82fb800f0faf0fa00000000, 0xfcaaabb6db6bfffaaefbefbf0faf0faf0faf0fa, 0x880200b81b82ee6a22e06e0f0fc0000f0fc0000, 0x880200b8bb8eee6aaee2ee3f0fc00ccf0fc00cc, 0xfc0202bedbebfffa2afb6faf0fcf0f0f0fcf0f0, 0x280200bee003af8a82fb800f0fcf0fc00000000, 0x280200bee28faf8aaefb8a3f0fcf0fc00cc00cc, 0xfc0202befb6bfffa8afbedaf0fcf0fcf0f0f0f0, 0xfc0202befbeffffaaefbefbf0fcf0fcf0fcf0fc, 0xfc0202befffffffafefbffff0fcf0fcfcfcfcfc, 0xfc0202bffbfffffbbeffefff0fcfcfcf0fcfcfc, 0x88a88b80382ee2a22e00e0f0ff000000ff0000, 0x888280b81b02ee6a02e06c0f0ff0000f0f00000, 0x888a88b81b82ee6a22e06e0f0ff0000f0ff0000, 0x889a98b81f82ee6a62e07e0f0ff0000ffff0000, 0x8a2a0b8e003ae8a82e3800f0ff00ff00000000, 0x88a2a0b8fb03eeea82e3ec0f0ff00fff0f00000, 0x288280bec003af8a02fb000f0fff0f000000000, 0x288a88bec383efaa22fb0e0f0fff0f000ff0000, 0xfc8a8abedbebfffa2afb6faf0fff0f0f0fff0f0] : List Nat).getD (i - 1280) 0
def wireData_1312 (i : Nat) : Nat := ([0x28a2a0bee003af8a82fb800f0fff0ff00000000, 0xfca2a2befb6bfffa8afbedaf0fff0fff0f0f0f0, 0x28e2e0bfe003af8b82ff800f0ffffff00000000, 0xa00200861862bd580218618f100f100f100f100, 0xfc0202b6db6bfff80adb6daf1f0f1f0f1f0f1f0, 0x880200b01b02ee6802c06c0f1f10000f1f10000, 0xfc0202b6db6bfff80adb6daf1f1f0f0f1f1f0f0, 0x280200b6c003af8802db000f1f1f1f100000000, 0xfc0202b6db6bfff80adb6daf1f1f1f1f0f0f0f0, 0xa15754861862bd580218618f200f200f200f200, 0x899b98b01b02ee6802c06c0f2f20000f2f20000, 0x29e3e0b6c003af8802db000f2f2f2f200000000, 0xfdffffb6db6bfff80adb6daf2f2f2f2f2f2f2f2, 0x815754821822bd580208608f3003300f3003300, 0xa11310861862bd580218618f300f000f300f000, 0x215754860822bd580218208f300f30033003300, 0xa14340861862bd580218618f300f300f000f000, 0xa15754861862bd580218618f300f300f300f300, 0xa15754861c72bd58521871cf300f300ff00ff00, 0xa15754871872bd59121c61cf300ff00f300ff00, 0x819b98901902ee680240640f3330000f3330000, 0xa19b98961962ff780258658f333f000f333f000, 0x21e3e0964003af880259000f333f33300000000, 0xa1e3e0965863bfd80259618f333f333f000f000, 0x891310b01b02ee6802c06c0f3f00000f3f00000, 0x895754b21b22ff7802c86c8f3f03300f3f03300, 0x294340b6c003af8802db000f3f0f3f000000000, 0x295754b6c823bfd802db208f3f0f3f033003300, 0xfd5756b6db6bfff80adb6daf3f0f3f0f3f0f3f0, 0x99b98b00902ee6802c0240f3f3000033330000, 0x898380b01b02ee6802c06c0f3f30000f0f00000, 0x899b98b01b02ee6802c06c0f3f30000f3f30000] : List Nat).getD (i - 1312) 0
def wireData_1344 (i : Nat) : Nat := ([0x899b98b01f82ee6862c07e0f3f30000ffff0000, 0x9e3e0b24003af8802c9000f3f3333300000000, 0x89e3e0b25b03efe802c96c0f3f33333f0f00000, 0x298380b6c003af8802db000f3f3f0f000000000, 0x299b98b6c903efe802db240f3f3f0f033330000, 0xfd9b9ab6db6bfff80adb6daf3f3f0f0f3f3f0f0, 0x29e3e0b6c003af8802db000f3f3f3f300000000, 0xfde3e2b6db6bfff80adb6daf3f3f3f3f0f0f0f0, 0x29e3e0b7e003af8982df800f3f3ffff00000000, 0x899b98b81b82ee6a22e06e0f3ff0000f3ff0000, 0x29e3e0bee003af8a82fb800f3fff3ff00000000, 0xa20200c71c72bd580218618f400f400f400f400, 0x8a0200f81f82ee6802c06c0f4f40000f4f40000, 0x2a0200ffe003af8802db000f4f4f4f400000000, 0xfe0202fffffffff80adb6daf4f4f4f4f4f4f4f4, 0xa20200c61c62bd580218618f500f000f500f000, 0xa20200c71862bd580218618f500f500f000f000, 0xa20200c71c72bd580218618f500f500f500f500, 0xa21614c71c72bd58521871cf500f500ff00ff00, 0xa24644c71c72bd59121c61cf500ff00f500ff00, 0x8a0200f01f02ee6802c06c0f5f00000f5f00000, 0x2a0200f7c003af8802db000f5f0f5f000000000, 0xfe0202f7df7bfff80adb6daf5f0f5f0f5f0f5f0, 0x8a0200f81b02ee6802c06c0f5f50000f0f00000, 0x8a0200f81f82ee6802c06c0f5f50000f5f50000, 0x8a1a18f81f82ee6862c07e0f5f50000ffff0000, 0x2a0200fec003af8802db000f5f5f0f000000000, 0xfe0202fedfebfff80adb6daf5f5f0f0f5f5f0f0, 0x2a0200ffe003af8802db000f5f5f5f500000000, 0xfe0202fffb6bfff80adb6daf5f5f5f5f0f0f0f0, 0x2a6260ffe003af8982df800f5f5ffff00000000, 0x8a8a88f81f82ee6a22e06e0f5ff0000f5ff0000] : List Nat).getD (i - 1344) 0
def wireData_1376 (i : Nat) : Nat := ([0x2aa2a0ffe003af8a82fb800f5fff5ff00000000, 0xa35754c71c72bd580218618f700f700f700f700, 0x8b9b98f81f82ee6802c06c0f7f70000f7f70000, 0x2be3e0ffe003af8802db000f7f7f7f700000000, 0xa00200861862bd5d531c71cf800f800f800f800, 0xa00200861862bd5fffbefbff888f888f888f888, 0xfc0202b6db6bfffd5bdf7def8f0f8f0f8f0f8f0, 0x880200b01b02ee6e63e07e0f8f80000f8f80000, 0x880200b01b02ee6ffff6ff7f8f88888f8f88888, 0xfc0202b6db6bfffe6bfb7faf8f8f0f0f8f8f0f0, 0x280200b6c003af8f83ff800f8f8f8f800000000, 0x280200b6c003af8fffffdb7f8f8f8f888888888, 0xfc0202b6db6bffff8bffedaf8f8f8f8f0f0f0f0, 0xfc0202b6db6bffffffffffff8f8f8f8f8f8f8f8, 0xfc0202b6dfffffffffffffff8f8f8f8fcfcfcfc, 0xfc0202b7fb7fffffffffffff8f8fcfcf8f8fcfc, 0xfc0202befbefffffffffffff8fcf8fcf8fcf8fc, 0x815754801802bd5d531c71cfa00aa00fa00aa00, 0xa11310861862bd5c4318718fa00f000fa00f000, 0x215754860002bd5d531c71cfa00fa00aa00aa00, 0xa14340861862bd5d031c618fa00fa00f000f000, 0xa15754861862bd5d531c71cfa00fa00fa00fa00, 0xa15754861c72bd5d531c71cfa00fa00ff00ff00, 0xa15754871872bd5d531c71cfa00ff00fa00ff00, 0xa1fffd861862bd5ff73cf3dfa0afa0afa0afa0a, 0x819b98801802ee6e63e07e0faaa0000faaa0000, 0xa19b98861862ff7e63f87f8faaaf000faaaf000, 0x21e3e0860003af8f83ff800faaafaaa00000000, 0xa1e3e0861863bfdf83ffe18faaafaaaf000f000, 0xf5ffff861863ffffffffffffaaafaaafaaafaaa, 0x891310b01b02ee6c43c07c0faf00000faf00000, 0x895754b01b02ff7d53dc7dcfaf0aa00faf0aa00] : List Nat).getD (i - 1376) 0
def wireData_1408 (i : Nat) : Nat := ([0x294340b6c003af8d03df000faf0faf000000000, 0x295754b6c003bfdd53df71cfaf0faf0aa00aa00, 0xfd5756b6db6bfffd5bdf7defaf0faf0faf0faf0, 0x99b98b00002ee6e63e07e0fafa0000aaaa0000, 0x898380b01b02ee6e03e06c0fafa0000f0f00000, 0x899b98b01b02ee6e63e07e0fafa0000fafa0000, 0x899b98b01f82ee6e63e07e0fafa0000ffff0000, 0x89fffdb01b02ee6ff7e4fe5fafa0a0afafa0a0a, 0x9e3e0b00003af8f83ff800fafaaaaa00000000, 0x89e3e0b01b03efef83ffec0fafaaaaaf0f00000, 0xddffffb01b03ffffffffffffafaaaaafafaaaaa, 0x298380b6c003af8e03fb000fafaf0f000000000, 0x299b98b6c003efee63fb7e0fafaf0f0aaaa0000, 0xfd9b9ab6db6bfffe6bfb7fafafaf0f0fafaf0f0, 0x29e3e0b6c003af8f83ff800fafafafa00000000, 0x29fffdb6c003af8ff7ff925fafafafa0a0a0a0a, 0x7dffffb6c003ffffffffffffafafafaaaaaaaaa, 0xfde3e2b6db6bffff8bffedafafafafaf0f0f0f0, 0xfdffffb6db6bffffffffffffafafafafafafafa, 0x29e3e0b7e003af8f83ff800fafaffff00000000, 0x899b98b81b82ee6e63e07e0faff0000faff0000, 0x29e3e0bee003af8f83ff800fafffaff00000000, 0xa15754861862bd5d531c71cfb00fb00fb00fb00, 0x899b98b01b02ee6e63e07e0fbfb0000fbfb0000, 0x29e3e0b6c003af8f83ff800fbfbfbfb00000000, 0xa20200c61c62bd5c4318718fc00f000fc00f000, 0xa20200c71862bd5d031c618fc00fc00f000f000, 0xa20200c71c72bd5d531c71cfc00fc00fc00fc00, 0xa21614c71c72bd5d531c71cfc00fc00ff00ff00, 0xa24644c71c72bd5d531c71cfc00ff00fc00ff00, 0xa20200cf3cf6bd5ff73cf3dfc0cfc0cfc0cfc0c, 0xaa0200efbefebd5fffbefbffcccfcccfcccfccc] : List Nat).getD (i - 1408) 0
def wireData_1440 (i : Nat) : Nat := ([0x8a0200f01f02ee6c43c07c0fcf00000fcf00000, 0x2a0200f7c003af8d03df000fcf0fcf000000000, 0xfe0202f7df7bfffd5bdf7defcf0fcf0fcf0fcf0, 0x8a0200f81b02ee6e03e06c0fcfc0000f0f00000, 0x8a0200f81f82ee6e63e07e0fcfc0000fcfc0000, 0x8a1a18f81f82ee6e63e07e0fcfc0000ffff0000, 0x8a0200f93f96ee6ff7e4fe5fcfc0c0cfcfc0c0c, 0xaa0200fdbfdeee6ffff6ff7fcfcccccfcfccccc, 0x2a0200fec003af8e03fb000fcfcf0f000000000, 0xfe0202fedfebfffe6bfb7fafcfcf0f0fcfcf0f0, 0x2a0200ffe003af8f83ff800fcfcfcfc00000000, 0x2a0200ffe497af8ff7ff925fcfcfcfc0c0c0c0c, 0xaa0200fff6dfaf8fffffdb7fcfcfcfccccccccc, 0xfe0202fffb6bffff8bffedafcfcfcfcf0f0f0f0, 0xfe0202ffffffffffffffffffcfcfcfcfcfcfcfc, 0x2a6260ffe003af8f83ff800fcfcffff00000000, 0x8a8a88f81f82ee6e63e07e0fcff0000fcff0000, 0x2aa2a0ffe003af8f83ff800fcfffcff00000000, 0xa20200c71c72bd5d531c71cfd00fd00fd00fd00, 0x8a0200f81f82ee6e63e07e0fdfd0000fdfd0000, 0x2a0200ffe003af8f83ff800fdfdfdfd00000000, 0xa35754c71c72bd5d531c71cfe00fe00fe00fe00, 0x8b9b98f81f82ee6e63e07e0fefe0000fefe0000, 0x2be3e0ffe003af8f83ff800fefefefe00000000, 0xffffffffffffffffffffffffefefefefefefefe, 0x30300c00002ac0c0300000ff00000000000000, 0x30704c00072bc1c130001cff0000000000ff00, 0x30b08c00382ec2c23000e0ff00000000ff0000, 0x831310c01c02ac4c4300700ff000000ff000000, 0x831714c01c22bc5c4300708ff000000ff003300, 0x831714c01c02bc5c530071cff000000ff00aa00, 0x831310c01c62bc5c4300718ff000000ff00f000] : List Nat).getD (i - 1440) 0
def wireData_1472 (i : Nat) : Nat := ([0x831714c01c72bc5c530071cff000000ff00ff00, 0x831b18c01d02ec6c4300740ff000000ff330000, 0x831b18c01c02ec6c63007e0ff000000ffaa0000, 0x831310c01f02ec6c43007c0ff000000fff00000, 0x831b18c01f82ec6c63007e0ff000000ffff0000, 0x831f1cc01ff2fc7c73007fcff000000ffffff00, 0xd73333c01c03accccf03f03ff0000aaff0000aa, 0xd71312c0dc0baccc4b03702ff0000f0ff0000f0, 0x32320c0e003ac8c8303800ff0000ff00000000, 0x835754c11c12ac4d5304704ff000f00ff000f00, 0x835754c11c72bc5d530471cff000f00ff00ff00, 0xd75756c1dc1baccd5b07706ff000ff0ff000ff0, 0x835754c01c02bd5c4308708ff002200ff002200, 0x831310c21c22bd5c4308708ff003000ff003000, 0x35754c20822bd5c0308208ff00330033003300, 0x835754c21c22bd5c4308708ff003300ff003300, 0x835754c21c72bd5c530871cff003300ff00ff00, 0x835f5cc21fa2fd7c63087e8ff003300ffff3300, 0x835754c31c32bd5d530c70cff003f00ff003f00, 0xa31310c71c72ac4c4300700ff005500ff005500, 0xa31714c71c72bc5c530071cff005500ff00ff00, 0xa35754c71c72bd5c4308708ff007700ff007700, 0x831310c01c02bd5c4318718ff00a000ff00a000, 0x35754c00002bd5d531c71cff00aa00aa00aa00, 0x835754c01c02bd5d531c71cff00aa00ff00aa00, 0x835754c01c72bd5d531c71cff00aa00ff00ff00, 0x835f5cc01f82fd7d731c7fcff00aa00ffffaa00, 0xd77777c01c03bddddf1ff1fff00aaaaff00aaaa, 0x835754c11c12bd5d531c71cff00af00ff00af00, 0x835754c21c22bd5d531c71cff00bb00ff00bb00, 0xa31310c51c52ac4d5314714ff00cc00ff00cc00, 0xa31714c51c72bc5d531471cff00cc00ff00ff00] : List Nat).getD (i - 1472) 0
def wireData_1504 (i : Nat) : Nat := ([0xa35754c51c52bd5d531c71cff00ee00ff00ee00, 0xa30300c61862bd5c0318618ff00f000f000f000, 0xa31310c61c62bd5c4318718ff00f000ff00f000, 0xa31714c61c72bd5c531871cff00f000ff00ff00, 0xa35754c61c62bd5c4318718ff00f300ff00f300, 0xa31310c71c72bd5c4318718ff00f500ff00f500, 0xa35754c61c62bd5d531c71cff00fa00ff00fa00, 0xa31310c71c72bd5d531c71cff00fc00ff00fc00, 0x234340c70002ad0d031c000ff00ff0000000000, 0x234744c70022bd1d031c008ff00ff0000003300, 0x234744c70002bd1d131c01cff00ff000000aa00, 0x234340c70062bd1d031c018ff00ff000000f000, 0x234744c70072bd1d131c01cff00ff000000ff00, 0x774b4bc70002ed2d2f1c0e3ff00ff0000aa00aa, 0x774342c7030aed2d0b1c0c2ff00ff0000f000f0, 0x235754c70412ad0d531c104ff00ff000f000f00, 0x235754c70472bd1d531c11cff00ff000f00ff00, 0x775756c7071aed2d5b1c1c6ff00ff000ff00ff0, 0x235754c70002bd5d031c208ff00ff0022002200, 0x234340c70822bd5d031c208ff00ff0030003000, 0x235754c70822bd5d031c208ff00ff0033003300, 0x235754c70872bd5d131c21cff00ff003300ff00, 0x235754c70c32bd5d531c30cff00ff003f003f00, 0xa34340c71c72ad0d031c000ff00ff0055005500, 0xa34744c71c72bd1d131c01cff00ff005500ff00, 0xa35754c71c72bd5d031c208ff00ff0077007700, 0x234340c70002bd5d031c618ff00ff00a000a000, 0x235754c70002bd5d531c71cff00ff00aa00aa00, 0x235754c70072bd5d531c71cff00ff00aa00ff00, 0x775f5fc70002fd7d7f1c7ffff00ff00aaaaaaaa, 0x235754c70412bd5d531c71cff00ff00af00af00, 0x235754c70822bd5d531c71cff00ff00bb00bb00] : List Nat).getD (i - 1504) 0
def wireData_1536 (i : Nat) : Nat := ([0xa34340c71452ad0d531c514ff00ff00cc00cc00, 0xa34744c71472bd1d531c51cff00ff00cc00ff00, 0xa35754c71452bd5d531c71cff00ff00ee00ee00, 0xa34340c71862bd5d031c618ff00ff00f000f000, 0xa34744c71872bd5d131c61cff00ff00f000ff00, 0xa35754c71862bd5d031c618ff00ff00f300f300, 0xa34340c71c72bd5d031c618ff00ff00f500f500, 0xa35754c71862bd5d531c71cff00ff00fa00fa00, 0xa34340c71c72bd5d531c71cff00ff00fc00fc00, 0xa35350c71c02ad4d431c700ff00ff00ff000000, 0xa35754c71c22bd5d431c708ff00ff00ff003300, 0xa35754c71c02bd5d531c71cff00ff00ff00aa00, 0xa35350c71c62bd5d431c718ff00ff00ff00f000, 0xa35754c71c72bd5d531c71cff00ff00ff00ff00, 0xa35754c71c7ebd5d5f1c71fff00ff00ff00ffcc, 0xa35f5dc71c72bd5d771c73dff00ff00ff0aff0a, 0xa35754c71cf6bd5d771c73dff00ff00ff0cff0c, 0xa35f5cc71cf2bd5d731c73cff00ff00ff0fff00, 0xa35f5cc71d72fd7d531c75cff00ff00ff33ff00, 0xa35754c71efebd5d531c71cff00ff00ff44ff44, 0xa35754c71f7abd5d531c71cff00ff00ff50ff50, 0xa35754c71ff2bd5d531c71cff00ff00ff55ff00, 0xa35754c71c72bd5d7f1c7bfff00ff00ff88ff88, 0xa35f5cc71c72fd7d731c7fcff00ff00ffaaff00, 0xf75f5fc71c72fd7d7f1c7ffff00ff00ffaaffaa, 0xa35754c71e7abd5d5b1c79eff00ff00ffc0ffc0, 0xa35754c71ef2bd5d731c7bcff00ff00ffccff00, 0xa35754c71efebd5d7f1c7bfff00ff00ffccffcc, 0xa35754c71f72fd7d531c7dcff00ff00fff0ff00, 0xf75756c71f7afd7d5b1c7deff00ff00fff0fff0, 0xa35f5cc71ff2fd7d731c7fcff00ff00ffffff00, 0xa35f5cc71ffefd7d7f1c7ffff00ff00ffffffcc] : List Nat).getD (i - 1536) 0
def wireData_1568 (i : Nat) : Nat := ([0xa37775c71c72bd5dd71cf1dff00ff0aff00ff0a, 0xa35754c73c76bd5dd71cf1dff00ff0cff00ff0c, 0xa37774c73c72bd5dd31cf1cff00ff0fff00ff00, 0x236360c74003ad8d031d000ff00ff3300000000, 0xa37774c75c73bddd531d71cff00ff33ff00ff00, 0xa35754c7bc7ebd5d531c71cff00ff44ff00ff44, 0xa35754c7dc7abd5d531c71cff00ff50ff00ff50, 0xa35754c7fc72bd5d531c71cff00ff55ff00ff00, 0xa35754c71c72bd5ddf1ef1fff00ff88ff00ff88, 0x236360c70003ad8d831f800ff00ffaa00000000, 0xa37774c71c73bdddd31ff1cff00ffaaff00ff00, 0xf77777c71c73bddddf1ff1fff00ffaaff00ffaa, 0xa35754c79c7abd5d5b1e71eff00ffc0ff00ffc0, 0xa35754c7bc72bd5dd31ef1cff00ffccff00ff00, 0xa35754c7bc7ebd5ddf1ef1fff00ffccff00ffcc, 0xa35754c7befebd5dff1efbfff00ffccffccffcc, 0x234340c7c003ad8d031f000ff00fff000000000, 0xa35754c7dc73bddd531f71cff00fff0ff00ff00, 0xf75756c7dc7bbddd5b1f71eff00fff0ff00fff0, 0x236360c7e003ad8d831f800ff00ffff00000000, 0x236764c7e073bd9d931f81cff00ffff0000ff00, 0x237774c7e823bddd831fa08ff00ffff33003300, 0x237774c7e003bdddd31ff1cff00ffffaa00aa00, 0xa37774c7fc73bdddd31ff1cff00ffffff00ff00, 0xa37774c7fc7fbddddf1ff1fff00ffffff00ffcc, 0xa37f7cc7fff3fdfdf31fffcff00ffffffffff00, 0xa3fffdc71c72bd5d531c71cff02ff02ff02ff02, 0xa3dfdcc71c72bd5d531c71cff03ff00ff03ff00, 0xa3f7f4c71c72bd5d531c71cff03ff03ff00ff00, 0xa35754cf3cf6bd5d531c71cff04ff04ff04ff04, 0xa35754cf1cf2bd5d531c71cff05ff00ff05ff00, 0xa35754cf3c72bd5d531c71cff05ff05ff00ff00] : List Nat).getD (i - 1568) 0
def wireData_1600 (i : Nat) : Nat := ([0xa35754c71c72bd5ff73cf3dff08ff08ff08ff08, 0xa3dfdcc71c72bd5f733c73cff0aff00ff0aff00, 0xa3f7f4c71c72bd5fd33cf1cff0aff0aff00ff00, 0xa3fffdc71c72bd5ff73cf3dff0aff0aff0aff0a, 0xa35754cf1cf2bd5f733c73cff0cff00ff0cff00, 0xa35754cf3c72bd5fd33cf1cff0cff0cff00ff00, 0xa35754cf3cf6bd5ff73cf3dff0cff0cff0cff0c, 0xa35754cf3efebd5fff3cfbfff0cff0cffccffcc, 0xa35754cfbcfebd5fff3ef3fff0cffccff0cffcc, 0xa3fffdcf3cf6bd5ff73cf3dff0eff0eff0eff0e, 0x839b98c81c82ac4e6320720ff0f0000ff0f0000, 0x839b98c81f82ec6e63207e0ff0f0000ffff0000, 0xd79b9ac8dc8bacce6b23722ff0f00f0ff0f00f0, 0x83fffdc81c82bd5ff73cf3dff0faa0aff0faa0a, 0xa39b98ce1ce2bd5e6338738ff0ff000ff0ff000, 0xa3d7d4cf1c72bd5f533c71cff0fff00ff00ff00, 0xa3dfdccf1cf2bd5f733c73cff0fff00ff0fff00, 0xa3dfdccf1ff2fd7f733c7fcff0fff00ffffff00, 0xa3fffdcf1cf2bd5ff73cf3dff0fff0aff0fff0a, 0xa3dfdccf3cf6bd5ff73cf3dff0fff0cff0fff0c, 0x23e3e0cf2002ad0f833c800ff0fff0f00000000, 0x77e3e2cf230aed2f8b3c8c2ff0fff0f00f000f0, 0x23fffdcf2002bd5ff73cf3dff0fff0faa0aaa0a, 0xa3e3e0cf3862bd5f833ce18ff0fff0ff000f000, 0xa3f7f4cf3c72bd5fd33cf1cff0fff0fff00ff00, 0xa3fffdcf3c72bd5ff73cf3dff0fff0fff0aff0a, 0xa3f7f4cf3cf6bd5ff73cf3dff0fff0fff0cff0c, 0xa3fffccf3cf2bd5ff33cf3cff0fff0fff0fff00, 0x23e3e0cfe003ad8f833f800ff0fffff00000000, 0xa3f7f4cffc73bddfd33ff1cff0fffffff00ff00, 0xa35754d75d72bd5d531c71cff10ff10ff10ff10, 0xa35754d71d72bd5d531c71cff11ff00ff11ff00] : List Nat).getD (i - 1600) 0
def wireData_1632 (i : Nat) : Nat := ([0xa35754d75c72bd5d531c71cff11ff11ff00ff00, 0x839b98c01c02ee6c4340740ff220000ff220000, 0xa3dfdcc71c72ff7d535c75cff22ff00ff22ff00, 0x23e3e0c70003af8d035d000ff22ff2200000000, 0xa3f7f4c71c73bfdd535d71cff22ff22ff00ff00, 0xf7ffffc71c73fffd535d75cff22ff22ff22ff22, 0x831310d01d02ee6c4340740ff300000ff300000, 0xa35754d71d72ff7d535c75cff30ff00ff30ff00, 0x234340d74003af8d035d000ff30ff3000000000, 0xa35754d75c73bfdd535d71cff30ff30ff00ff00, 0xf75756d75d73fffd535d75cff30ff30ff30ff30, 0x39b98d00902ee6c0340240ff33000033330000, 0x839b98d01d02ee6c4340740ff330000ff330000, 0x839f9cd01d72fe7c534075cff330000ff33ff00, 0x839b98d01f82ee6c63407e0ff330000ffff0000, 0x83dfdcd21d22ff7c4348748ff333300ff333300, 0x3e3e0d24003af8c0349000ff33333300000000, 0x83dfdcd01d02ff7d535c75cff33aa00ff33aa00, 0xa3d7d4d71c72bf5d535c71cff33ff00ff00ff00, 0xa3dfdcd71d72ff7d535c75cff33ff00ff33ff00, 0xa3dfdcd71ff2ff7d735c7fcff33ff00ffffff00, 0x23e3e0d74003af8d035d000ff33ff3300000000, 0x23e7e4d74073bf9d135d01cff33ff330000ff00, 0x23f7f4d74823bfdd035d208ff33ff3333003300, 0x23f7f4d74003bfdd535d71cff33ff33aa00aa00, 0xa3f7f4d75c73bfdd535d71cff33ff33ff00ff00, 0xa3fffcd75d73fffd535d75cff33ff33ff33ff00, 0xa3f7f4d75effbfdd7f5d7bfff33ff33ffccffcc, 0xa3dfdcd7bd7eff7ddf5ef5fff33ffccff33ffcc, 0x23e3e0d7e003af8d835f800ff33ffff00000000, 0xa3f7f4d7fc73bfddd35ff1cff33ffffff00ff00, 0x839b98d81d82ee6e6360760ff3f0000ff3f0000] : List Nat).getD (i - 1632) 0
def wireData_1664 (i : Nat) : Nat := ([0xa3dfdcdf1df2ff7f737c77cff3fff00ff3fff00, 0x23e3e0df6003af8f837d800ff3fff3f00000000, 0xa3f7f4df7c73bfdfd37df1cff3fff3fff00ff00, 0xab5754efbefebd5d531c71cff44ff44ff44ff44, 0xab5754f7df7abd5d531c71cff50ff50ff50ff50, 0x8b1310f81f82ac4c4300700ff550000ff550000, 0x8b1b18f81f82ec6c63007e0ff550000ffff0000, 0xab5754ff1ff2bd5d531c71cff55ff00ff55ff00, 0x2b4340ffe002ad0d031c000ff55ff5500000000, 0xab5754fffc72bd5d531c71cff55ff55ff00ff00, 0x2b6360ffe003ad8d831f800ff55ffff00000000, 0x8b9b98f81f82ee6c4340740ff770000ff770000, 0x2be3e0ffe003af8d035d000ff77ff7700000000, 0xa35754c71c72bd5d5b9e79eff80ff80ff80ff80, 0xa35754c71c72bd5f73bc7bcff88ff00ff88ff00, 0xa35754c71c72bd5fd3bef1cff88ff88ff00ff00, 0xa35754c71c72bd5fffbefbfff88ff88ff88ff88, 0xa35754c71efebd5fffbefbfff88ff88ffccffcc, 0xa35754c7bc7ebd5fffbefbfff88ffccff88ffcc, 0xa3fffdc71c72bd5fffbefbfff8aff8aff8aff8a, 0xa35754cf3cf6bd5fffbefbfff8cff8cff8cff8c, 0x831310c01c02ee6c43c07c0ffa00000ffa00000, 0xa35754c71c72ff7d53dc7dcffa0ff00ffa0ff00, 0x234340c70003af8d03df000ffa0ffa000000000, 0xa35754c71c73bfdd53df71cffa0ffa0ff00ff00, 0xf75756c71c73fffd5bdf7deffa0ffa0ffa0ffa0, 0x39b98c00002ee6e63e07e0ffaa0000aaaa0000, 0x839b98c01c02ee6e63e07e0ffaa0000ffaa0000, 0x839f9cc01c72fe7e73e07fcffaa0000ffaaff00, 0x839b98c01f82ee6e63e07e0ffaa0000ffff0000, 0xd7bbbbc01c03eeeeefe3fe3ffaa00aaffaa00aa, 0x83fffdc11c12ee6ff7e4fe5ffaa0f0affaa0f0a] : List Nat).getD (i - 1664) 0
def wireData_1696 (i : Nat) : Nat := ([0x83dfdcc21c22ff7e63e87e8ffaa3300ffaa3300, 0x83dfdcc01c02ff7f73fc7fcffaaaa00ffaaaa00, 0x3e3e0c00003af8f83ff800ffaaaaaa00000000, 0xd7ffffc01c03fffffffffffffaaaaaaffaaaaaa, 0xa3d7d4c71c72bf5f53fc71cffaaff00ff00ff00, 0xa3dfdcc71c72ff7f73fc7fcffaaff00ffaaff00, 0xa3dfdcc71ff2ff7f73fc7fcffaaff00ffffff00, 0xa3fffdc71c72ff7ff7fcffdffaaff0affaaff0a, 0xa3dfdcc71c72ff7ffffefffffaaff88ffaaff88, 0x23e3e0c70003af8f83ff800ffaaffaa00000000, 0x23e7e4c70073bf9f93ff81cffaaffaa0000ff00, 0x77ebebc70003efafafff8e3ffaaffaa00aa00aa, 0x23fffdc70413af8ff7ff925ffaaffaa0f0a0f0a, 0x23f7f4c70823bfdf83ffa08ffaaffaa33003300, 0x23f7f4c70003bfdfd3fff1cffaaffaaaa00aa00, 0x77ffffc70003fffffffffffffaaffaaaaaaaaaa, 0xa3f7f4c71c73bfdfd3fff1cffaaffaaff00ff00, 0xa3fffdc71c73bfdff7fff3dffaaffaaff0aff0a, 0xa3f7f4c71c73bfdffffffbfffaaffaaff88ff88, 0xa3fffcc71c73fffff3ffffcffaaffaaffaaff00, 0xf7ffffc71c73fffffffffffffaaffaaffaaffaa, 0x23e3e0c7e003af8f83ff800ffaaffff00000000, 0xa3f7f4c7fc73bfdfd3fff1cffaaffffff00ff00, 0x839b98c81c82ee6e63e07e0ffaf0000ffaf0000, 0xa3dfdccf1cf2ff7f73fc7fcffafff00ffafff00, 0x23e3e0cf2003af8f83ff800ffafffaf00000000, 0xa3f7f4cf3c73bfdfd3fff1cffafffafff00ff00, 0x839b98d01d02ee6e63e07e0ffbb0000ffbb0000, 0xa3dfdcd71d72ff7f73fc7fcffbbff00ffbbff00, 0x23e3e0d74003af8f83ff800ffbbffbb00000000, 0xa3f7f4d75c73bfdfd3fff1cffbbffbbff00ff00, 0xab5754e79e7abd5d5b9e79effc0ffc0ffc0ffc0] : List Nat).getD (i - 1696) 0
def wireData_1728 (i : Nat) : Nat := ([0x8b1310e81e82ac4e63a07a0ffcc0000ffcc0000, 0x8b1b18e81f82ec6e63a07e0ffcc0000ffff0000, 0xab1310edbedeac4fffb6fb7ffccccccffcccccc, 0xab5754ef1ef2bd5f73bc7bcffccff00ffccff00, 0x2b4340efa002ad0f83be800ffccffcc00000000, 0xab4340efb6dead0fffbedb7ffccffcccccccccc, 0xab5754efbc72bd5fd3bef1cffccffccff00ff00, 0xab5754efbefebd5fffbefbfffccffccffccffcc, 0x2b6360efe003ad8f83bf800ffccffff00000000, 0x8b9b98e81e82ee6e63e07e0ffee0000ffee0000, 0x2be3e0efa003af8f83ff800ffeeffee00000000, 0xffffffefbefffffffffffffffeeffeeffeeffee, 0x8b0300f01b02ee6c03c06c0fff00000f0f00000, 0x8b1310f01f02ee6c43c07c0fff00000fff00000, 0x8b1b18f01f82ee6c63c07e0fff00000ffff0000, 0x8b5754f11f12ee6d53c47c4fff00f00fff00f00, 0x2b0300f6c003af8c03db000fff0f0f000000000, 0xff1312f6df6bfffc4bdb7dafff0f0f0fff0f0f0, 0xab5754f71f72ff7d53dc7dcfff0ff00fff0ff00, 0x2b4340f7c003af8d03df000fff0fff000000000, 0x2b5754f7c413af8d53df104fff0fff00f000f00, 0xff4342f7db6bfffd0bdf6dafff0fff0f0f0f0f0, 0xab5754f7dc73bfdd53df71cfff0fff0ff00ff00, 0xff5756f7df7bfffd5bdf7defff0fff0fff0fff0, 0x2b6360f7e003af8d83df800fff0ffff00000000, 0x8b9b98f01f02ee6c43c07c0fff30000fff30000, 0x2be3e0f7c003af8d03df000fff3fff300000000, 0x8b1310f81f82ee6c43c07c0fff50000fff50000, 0x2b4340ffe003af8d03df000fff5fff500000000, 0x8b9b98f01f02ee6e63e07e0fffa0000fffa0000, 0x2be3e0f7c003af8f83ff800fffafffa00000000, 0xfffffff7df7bffffffffffffffafffafffafffa] : List Nat).getD (i - 1728) 0
def wireData_1760 (i : Nat) : Nat := ([0x8b1310f81f82ee6e63e07e0fffc0000fffc0000, 0x2b4340ffe003af8f83ff800fffcfffc00000000, 0xff5756ffffffffffffffffffffcfffcfffcfffc, 0xb8380f80002ae0e03e0000ffff000000000000, 0x5f8787f80002be1e1fe001fffff00000000aaaa, 0x5f8382f8006abe1e0be001affff00000000f0f0, 0xb8b88f80102ee2e03e0040ffff000000330000, 0xb8b88f80002ee2e23e00e0ffff000000aa0000, 0xb8380f80302ee2e03e00c0ffff000000f00000, 0xb8b88f80382ee2e23e00e0ffff000000ff0000, 0xb9b98f80482ae0e63e0120ffff00000f0f0000, 0x5f9b9af804eabe1e6be013affff00000f0ff0f0, 0xb9b98f80782ee2e63e01e0ffff00000fff0000, 0xb9b98f80002ee6e03e0240ffff000022220000, 0xb8380f80902ee6e03e0240ffff000030300000, 0xb9b98f80902ee6e03e0240ffff000033330000, 0xb9b98f80b82ee6e23e02e0ffff000033ff0000, 0xb9b98f80d82ee6e63e0360ffff00003f3f0000, 0x8b8380f81f82ae0e03e0000ffff000055550000, 0x8b8b88f81f82ee2e23e00e0ffff000055ff0000, 0x8b9b98f81f82ee6e03e0240ffff000077770000, 0xb8380f80002ee6e03e06c0ffff0000a0a00000, 0xb9b98f80002ee6e63e07e0ffff0000aaaa0000, 0x5f9f9ff80002fe7e7fe07ffffff0000aaaaaaaa, 0xb9b98f80382ee6e63e07e0ffff0000aaff0000, 0xb9b98f80482ee6e63e07e0ffff0000afaf0000, 0xb9b98f80902ee6e63e07e0ffff0000bbbb0000, 0x8b8380f81682ae0e63e05a0ffff0000cccc0000, 0x8b8b88f81782ee2e63e05e0ffff0000ccff0000, 0x8b9b98f81682ee6e63e07e0ffff0000eeee0000, 0x8b8380f81b02ee6e03e06c0ffff0000f0f00000, 0x8b8b88f81b82ee6e23e06e0ffff0000f0ff0000] : List Nat).getD (i - 1760) 0
def wireData_1792 (i : Nat) : Nat := ([0x8b9b98f81b02ee6e03e06c0ffff0000f3f30000, 0x8b8380f81f82ee6e03e06c0ffff0000f5f50000, 0x8b9b98f81b02ee6e63e07e0ffff0000fafa0000, 0x8b8380f81f82ee6e63e07e0ffff0000fcfc0000, 0x8b9390f81c02ae4e43e0700ffff0000ff000000, 0x8b9b98f81d02ee6e43e0740ffff0000ff330000, 0x8b9b98f81c02ee6e63e07e0ffff0000ffaa0000, 0x8b9390f81f02ee6e43e07c0ffff0000fff00000, 0x8b9b98f81f82ee6e63e07e0ffff0000ffff0000, 0x8b9b98f81f8eee6e6fe07e3ffff0000ffff00cc, 0x8b9f9df81f82ee6e77e07e5ffff0000ffff0a0a, 0x8b9b98f81f96ee6e77e07e5ffff0000ffff0c0c, 0x8b9f9cf81f92ee6e73e07e4ffff0000ffff0f00, 0x8b9f9cf81fa2fe7e63e07e8ffff0000ffff3300, 0x8b9b98f81fdeee6e63e07e0ffff0000ffff4444, 0x8b9b98f81feaee6e63e07e0ffff0000ffff5050, 0x8b9b98f81ff2ee6e63e07e0ffff0000ffff5500, 0x8b9b98f81f82ee6e7fe07f7ffff0000ffff8888, 0x8b9f9cf81f82fe7e73e07fcffff0000ffffaa00, 0xdf9f9ff81f82fe7e7fe07ffffff0000ffffaaaa, 0x8b9b98f81fcaee6e6be07f2ffff0000ffffc0c0, 0x8b9b98f81fd2ee6e73e07f4ffff0000ffffcc00, 0x8b9b98f81fdeee6e7fe07f7ffff0000ffffcccc, 0x8b9b98f81fe2fe7e63e07f8ffff0000fffff000, 0xdf9b9af81feafe7e6be07faffff0000fffff0f0, 0x8b9f9cf81ff2fe7e73e07fcffff0000ffffff00, 0x8b9f9cf81ffefe7e7fe07ffffff0000ffffffcc, 0x8bbbb9f81f82ee6ee7e0fe1ffff000affff000a, 0x8b9b98f83f86ee6ee7e0fe1ffff000cffff000c, 0x8bbbb8f83f82ee6ee3e0fe0ffff000fffff0000, 0xba3a0f84003ae8e03e1000ffff003300000000, 0x8bbbb8f85f83eeee63e17e0ffff0033ffff0000] : List Nat).getD (i - 1792) 0
def wireData_1824 (i : Nat) : Nat := ([0x8b9b98f8bf8eee6e63e07e0ffff0044ffff0044, 0x8b9b98f8df8aee6e63e07e0ffff0050ffff0050, 0x8b9b98f8ff82ee6e63e07e0ffff0055ffff0000, 0x8b9b98f81f82ee6eefe2fe3ffff0088ffff0088, 0xba3a0f80003ae8e83e3800ffff00aa00000000, 0x8bbbb8f81f83eeeee3e3fe0ffff00aaffff0000, 0xdfbbbbf81f83eeeeefe3fe3ffff00aaffff00aa, 0x8b9b98f89f8aee6e6be27e2ffff00c0ffff00c0, 0x8b9b98f8bf82ee6ee3e2fe0ffff00ccffff0000, 0x8b9b98f8bf8eee6eefe2fe3ffff00ccffff00cc, 0x8b9b98f8bfdeee6effe2ff7ffff00ccffffcccc, 0xb8380f8c003ae8e03e3000ffff00f000000000, 0x8b9b98f8df83eeee63e37e0ffff00f0ffff0000, 0xdf9b9af8df8beeee6be37e2ffff00f0ffff00f0, 0xba3a0f8e003ae8e83e3800ffff00ff00000000, 0xbaba8f8e383eeaea3e38e0ffff00ff00ff0000, 0xbbbb8f8e903eeee83e3a40ffff00ff33330000, 0xbbbb8f8e003eeeee3e3fe0ffff00ffaaaa0000, 0x8bbbb8f8ff83eeeee3e3fe0ffff00ffffff0000, 0x8bbbb8f8ff8feeeeefe3fe3ffff00ffffff00cc, 0x8bbfbcf8fff3fefef3e3ffcffff00ffffffff00, 0x8bfffdf81f82ee6e63e07e0ffff0202ffff0202, 0x8bdfdcf81f82ee6e63e07e0ffff0300ffff0300, 0x8bfbf8f81f82ee6e63e07e0ffff0303ffff0000, 0x8b9b98f93f96ee6e63e07e0ffff0404ffff0404, 0x8b9b98f91f92ee6e63e07e0ffff0500ffff0500, 0x8b9b98f93f82ee6e63e07e0ffff0505ffff0000, 0x8b9b98f81f82ee6ff7e4fe5ffff0808ffff0808, 0x8bdfdcf81f82ee6f73e47e4ffff0a00ffff0a00, 0x8bfbf8f81f82ee6fe3e4fe0ffff0a0affff0000, 0x8bfffdf81f82ee6ff7e4fe5ffff0a0affff0a0a, 0x8b9b98f91f92ee6f73e47e4ffff0c00ffff0c00] : List Nat).getD (i - 1824) 0
def wireData_1856 (i : Nat) : Nat := ([0x8b9b98f93f82ee6fe3e4fe0ffff0c0cffff0000, 0x8b9b98f93f96ee6ff7e4fe5ffff0c0cffff0c0c, 0x8b9b98f93fdeee6fffe4ff7ffff0c0cffffcccc, 0x8b9b98f9bf9eee6fffe6fe7ffff0cccffff0ccc, 0x8bfffdf93f96ee6ff7e4fe5ffff0e0effff0e0e, 0x8bdbd8f91f82ee6f63e47e0ffff0f00ffff0000, 0x8bdfdcf91f92ee6f73e47e4ffff0f00ffff0f00, 0x8bdfdcf91ff2fe7f73e47fcffff0f00ffffff00, 0x8bfffdf91f92ee6ff7e4fe5ffff0f0affff0f0a, 0x8bdfdcf93f96ee6ff7e4fe5ffff0f0cffff0f0c, 0xbe3e0f92002ae0f83e4800ffff0f0f00000000, 0x5fe3e2f9206abe1f8be481affff0f0f0000f0f0, 0xbfffdf92002ee6ff7e4fe5ffff0f0faaaa0a0a, 0x8be3e0f93b02ee6f83e4ec0ffff0f0ff0f00000, 0x8bfbf8f93f82ee6fe3e4fe0ffff0f0fffff0000, 0x8bfffdf93f82ee6ff7e4fe5ffff0f0fffff0a0a, 0x8bfbf8f93f96ee6ff7e4fe5ffff0f0fffff0c0c, 0x8bfffcf93f92ee6ff3e4fe4ffff0f0fffff0f00, 0xbe3e0f9e003ae8f83e7800ffff0fff00000000, 0x8bfbf8f9ff83eeefe3e7fe0ffff0fffffff0000, 0x8b9b98fa5fa2ee6e63e07e0ffff1010ffff1010, 0x8b9b98fa1fa2ee6e63e07e0ffff1100ffff1100, 0x8b9b98fa5f82ee6e63e07e0ffff1111ffff0000, 0x8bdfdcf81f82ff7e63e87e8ffff2200ffff2200, 0xbe3e0f80003af8e03e9000ffff222200000000, 0x8bfbf8f81f83efee63e97e0ffff2222ffff0000, 0xdffffff81f83fffe63e97e8ffff2222ffff2222, 0x8b9b98fa1fa2ff7e63e87e8ffff3000ffff3000, 0xb8380fa4003af8e03e9000ffff303000000000, 0x8b9b98fa5f83efee63e97e0ffff3030ffff0000, 0xdf9b9afa5fa3fffe63e97e8ffff3030ffff3030, 0x8bdbd8fa1f82ef6e63e87e0ffff3300ffff0000] : List Nat).getD (i - 1856) 0
def wireData_1888 (i : Nat) : Nat := ([0x8bdfdcfa1fa2ff7e63e87e8ffff3300ffff3300, 0x8bdfdcfa1ff2ff7e73e87fcffff3300ffffff00, 0xbe3e0fa4003af8e03e9000ffff333300000000, 0xbebe8fa4383efae23e90e0ffff333300ff0000, 0xbfbf8fa4903efee03e9240ffff333333330000, 0xbfbf8fa4003efee63e97e0ffff3333aaaa0000, 0x8bfbf8fa5f83efee63e97e0ffff3333ffff0000, 0x8bfffcfa5fa3fffe63e97e8ffff3333ffff3300, 0x8bfbf8fa5fdfefee7fe97f7ffff3333ffffcccc, 0x8bdfdcfabfaeff7eefeafebffff33ccffff33cc, 0xbe3e0fae003af8e83eb800ffff33ff00000000, 0x8bfbf8faff83efeee3ebfe0ffff33ffffff0000, 0x8bdfdcfb1fb2ff7f73ec7ecffff3f00ffff3f00, 0xbe3e0fb6003af8f83ed800ffff3f3f00000000, 0x8bfbf8fb7f83efefe3edfe0ffff3f3fffff0000, 0xab9b98fdbfdeee6e63e07e0ffff4444ffff4444, 0xab9b98fedfeaee6e63e07e0ffff5050ffff5050, 0xab9b98ff1ff2ee6e63e07e0ffff5500ffff5500, 0x2b8380ffe002ae0e03e0000ffff555500000000, 0xab9b98ffff82ee6e63e07e0ffff5555ffff0000, 0x2ba3a0ffe003ae8e83e3800ffff55ff00000000, 0x2be3e0ffe003af8e03e9000ffff777700000000, 0x8b9b98f81f82ee6e6bf27f2ffff8080ffff8080, 0x8b9b98f81f82ee6f73f47f4ffff8800ffff8800, 0x8b9b98f81f82ee6fe3f6fe0ffff8888ffff0000, 0x8b9b98f81f82ee6ffff6ff7ffff8888ffff8888, 0x8b9b98f81fdeee6ffff6ff7ffff8888ffffcccc, 0x8b9b98f8bf8eee6ffff6ff7ffff88ccffff88cc, 0x8bfffdf81f82ee6ffff6ff7ffff8a8affff8a8a, 0x8b9b98f93f96ee6ffff6ff7ffff8c8cffff8c8c, 0x8b9b98f81f82ff7e63f87f8ffffa000ffffa000, 0xb8380f80003af8e03fb000ffffa0a000000000] : List Nat).getD (i - 1888) 0
def wireData_1920 (i : Nat) : Nat := ([0x8b9b98f81f83efee63fb7e0ffffa0a0ffff0000, 0xdf9b9af81f83fffe6bfb7faffffa0a0ffffa0a0, 0x8bdbd8f81f82ef6f63fc7e0ffffaa00ffff0000, 0x8bdfdcf81f82ff7f73fc7fcffffaa00ffffaa00, 0x8bdfdcf81ff2ff7f73fc7fcffffaa00ffffff00, 0x8bfffdf81f82ff7ff7fcffdffffaa0affffaa0a, 0x8bdfdcf81f82ff7ffffefffffffaa88ffffaa88, 0xbe3e0f80003af8f83ff800ffffaaaa00000000, 0x5fe7e7f80003bf9f9fff81fffffaaaa0000aaaa, 0xbebe8f80383efafa3ff8e0ffffaaaa00ff0000, 0xbfffdf80483af8ff7ff925ffffaaaa0f0f0a0a, 0xbfbf8f80903efef83ffa40ffffaaaa33330000, 0xbfbf8f80003efefe3fffe0ffffaaaaaaaa0000, 0x5ffffff80003fffffffffffffffaaaaaaaaaaaa, 0x8bfbf8f81f83efefe3fffe0ffffaaaaffff0000, 0x8bfffdf81f83efeff7fffe5ffffaaaaffff0a0a, 0x8bfbf8f81f83efefffffff7ffffaaaaffff8888, 0x8bfffcf81f83fffff3ffffcffffaaaaffffaa00, 0xdffffff81f83fffffffffffffffaaaaffffaaaa, 0xbe3e0f8e003af8f83ff800ffffaaff00000000, 0x8bfbf8f8ff83efefe3fffe0ffffaaffffff0000, 0x8bdfdcf91f92ff7f73fc7fcffffaf00ffffaf00, 0xbe3e0f92003af8f83ff800ffffafaf00000000, 0x8bfbf8f93f83efefe3fffe0ffffafafffff0000, 0x8bdfdcfa1fa2ff7f73fc7fcffffbb00ffffbb00, 0xbe3e0fa4003af8f83ff800ffffbbbb00000000, 0x8bfbf8fa5f83efefe3fffe0ffffbbbbffff0000, 0xab9b98fc9fcaee6e6bf27f2ffffc0c0ffffc0c0, 0xab9b98fd1fd2ee6f73f47f4ffffcc00ffffcc00, 0x2b8380fda002ae0f83f6800ffffcccc00000000, 0xab8380fdb6deae0ffff6db7ffffcccccccccccc, 0xab9b98fdbf82ee6fe3f6fe0ffffccccffff0000] : List Nat).getD (i - 1920) 0
def wireData_1952 (i : Nat) : Nat := ([0xab9b98fdbfdeee6ffff6ff7ffffccccffffcccc, 0x2ba3a0fde003ae8f83f7800ffffccff00000000, 0x2be3e0fda003af8f83ff800ffffeeee00000000, 0xfffffffdbfdffffffffffffffffeeeeffffeeee, 0xab9b98fe1fe2ff7e63f87f8fffff000fffff000, 0x2b8380fec003af8e03fb000fffff0f000000000, 0x2b9b98fec483af8e63fb120fffff0f00f0f0000, 0xff8382fedb6bfffe0bfb6dafffff0f0f0f0f0f0, 0xab9b98fedf83efee63fb7e0fffff0f0ffff0000, 0xff9b9afedfebfffe6bfb7fafffff0f0fffff0f0, 0x2ba3a0fee003af8e83fb800fffff0ff00000000, 0x2be3e0fec003af8e03fb000fffff3f300000000, 0x2b8380ffe003af8e03fb000fffff5f500000000, 0x2be3e0fec003af8f83ff800fffffafa00000000, 0xfffffffedfebffffffffffffffffafafffffafa, 0x2b8380ffe003af8f83ff800fffffcfc00000000, 0xff9b9affffffffffffffffffffffcfcfffffcfc, 0x2bc3c0ff0002af0f03fc000ffffff0000000000, 0xabd7d4ff1c72bf5f53fc71cffffff00ff00ff00, 0xabdbd8ff1f82ef6f63fc7e0ffffff00ffff0000, 0xabdfdcff1ff2ff7f73fc7fcffffff00ffffff00, 0x2be3e0ff4003af8f03fd000ffffff3300000000, 0x2be3e0ff0003af8f83ff800ffffffaa00000000, 0xffffffff1ff3fffffffffffffffffaaffffffaa, 0xabdfdcffbffeff7ffffefffffffffccffffffcc, 0x2bc3c0ffc003af8f03ff000fffffff000000000, 0xffdfdeffdffbffff7bff7fefffffff0fffffff0, 0x2be3e0ffe003af8f83ff800ffffffff00000000, 0x2be3e0ffe00faf8f8fff803ffffffff000000cc, 0x2be7e5ffe003af8f97ff805ffffffff00000a0a, 0x2be3e0ffe017af8f97ff805ffffffff00000c0c, 0x2be7e4ffe013af8f93ff804ffffffff00000f00] : List Nat).getD (i - 1952) 0
def wireData_1984 (i : Nat) : Nat := ([0x2be7e4ffe023bf9f83ff808ffffffff00003300, 0x2be3e0ffe05faf8f83ff800ffffffff00004444, 0x2be3e0ffe06baf8f83ff800ffffffff00005050, 0x2be3e0ffe073af8f83ff800ffffffff00005500, 0x2be3e0ffe003af8f9fff817ffffffff00008888, 0x2be7e4ffe003bf9f93ff81cffffffff0000aa00, 0x7fe7e7ffe003bf9f9fff81fffffffff0000aaaa, 0x2be3e0ffe04baf8f8bff812ffffffff0000c0c0, 0x2be3e0ffe053af8f93ff814ffffffff0000cc00, 0x2be3e0ffe05faf8f9fff817ffffffff0000cccc, 0x2be3e0ffe063bf9f83ff818ffffffff0000f000, 0x7fe3e2ffe06bbf9f8bff81affffffff0000f0f0, 0x2be7e4ffe073bf9f93ff81cffffffff0000ff00, 0x2be7e4ffe07fbf9f9fff81fffffffff0000ffcc, 0x2bebe9ffe003af8fa7ff821ffffffff000a000a, 0x2be3e0ffe087af8fa7ff821ffffffff000c000c, 0x2bebe8ffe083af8fa3ff820ffffffff000f0000, 0x2bebe8ffe103efaf83ff840ffffffff00330000, 0x2be3e0ffe28faf8f83ff800ffffffff00440044, 0x2be3e0ffe30baf8f83ff800ffffffff00500050, 0x2be3e0ffe383af8f83ff800ffffffff00550000, 0x2be3e0ffe003af8fafff8a3ffffffff00880088, 0x2bebe8ffe003efafa3ff8e0ffffffff00aa0000, 0x7febebffe003efafafff8e3ffffffff00aa00aa, 0x2be3e0ffe20baf8f8bff882ffffffff00c000c0, 0x2be3e0ffe283af8fa3ff8a0ffffffff00cc0000, 0x2be3e0ffe28faf8fafff8a3ffffffff00cc00cc, 0x2be3e0ffe2dfaf8fbfff8b7ffffffff00cccccc, 0x2be3e0ffe303efaf83ff8c0ffffffff00f00000, 0x7fe3e2ffe30befaf8bff8c2ffffffff00f000f0, 0x2bebe8ffe383efafa3ff8e0ffffffff00ff0000, 0x2bebe8ffe38fefafafff8e3ffffffff00ff00cc] : List Nat).getD (i - 1984) 0
def wireData_2016 (i : Nat) : Nat := ([0x2befecffe3f3ffbfb3ff8fcffffffff00ffff00, 0x2bfffdffe003af8f83ff800ffffffff02020202, 0x2bf7f4ffe003af8f83ff800ffffffff03000300, 0x2bfbf8ffe003af8f83ff800ffffffff03030000, 0x2be3e0ffe497af8f83ff800ffffffff04040404, 0x2be3e0ffe413af8f83ff800ffffffff05000500, 0x2be3e0ffe483af8f83ff800ffffffff05050000, 0x2be3e0ffe003af8ff7ff925ffffffff08080808, 0x2bf7f4ffe003af8fd3ff904ffffffff0a000a00, 0x2bfbf8ffe003af8fe3ff920ffffffff0a0a0000, 0x2bfffdffe003af8ff7ff925ffffffff0a0a0a0a, 0x2be3e0ffe413af8fd3ff904ffffffff0c000c00, 0x2be3e0ffe483af8fe3ff920ffffffff0c0c0000, 0x2be3e0ffe497af8ff7ff925ffffffff0c0c0c0c, 0x2be3e0ffe4dfaf8fffff937ffffffff0c0ccccc, 0x2be3e0ffe69faf8fffff9a7ffffffff0ccc0ccc, 0x2bfffdffe497af8ff7ff925ffffffff0e0e0e0e, 0x2bf3f0ffe403af8fc3ff900ffffffff0f000000, 0x2bf7f4ffe413af8fd3ff904ffffffff0f000f00, 0x2bf7f4ffe473bf9fd3ff91cffffffff0f00ff00, 0x2bfffdffe413af8ff7ff925ffffffff0f0a0f0a, 0x2bf7f4ffe497af8ff7ff925ffffffff0f0c0f0c, 0x2bfbf8ffe483af8fe3ff920ffffffff0f0f0000, 0x2bfffdffe483af8ff7ff925ffffffff0f0f0a0a, 0x2bfbf8ffe497af8ff7ff925ffffffff0f0f0c0c, 0x2bfffcffe493af8ff3ff924ffffffff0f0f0f00, 0x2bfbf8ffe783efafe3ff9e0ffffffff0fff0000, 0x2be3e0ffe923af8f83ff800ffffffff10101010, 0x2be3e0ffe823af8f83ff800ffffffff11001100, 0x2be3e0ffe903af8f83ff800ffffffff11110000, 0x2bf7f4ffe003bfdf83ffa08ffffffff22002200, 0x2bfbf8ffe003efef83ffa40ffffffff22220000] : List Nat).getD (i - 2016) 0
def wireData_2048 (i : Nat) : Nat := ([0x7fffffffe003ffff83ffa48ffffffff22222222, 0x2be3e0ffe823bfdf83ffa08ffffffff30003000, 0x2be3e0ffe903efef83ffa40ffffffff30300000, 0x7fe3e2ffe923ffff83ffa48ffffffff30303030, 0x2bf3f0ffe803afcf83ffa00ffffffff33000000, 0x2bf7f4ffe823bfdf83ffa08ffffffff33003300, 0x2bf7f4ffe873bfdf93ffa1cffffffff3300ff00, 0x2bfbf8ffe903efef83ffa40ffffffff33330000, 0x2bfffcffe923ffff83ffa48ffffffff33333300, 0x2bfbf8ffe95fefef9fffa57ffffffff3333cccc, 0x2bf7f4ffeaafbfdfafffaabffffffff33cc33cc, 0x2bfbf8ffeb83efefa3ffae0ffffffff33ff0000, 0x2bf7f4ffec33bfdfd3ffb0cffffffff3f003f00, 0x2bfbf8ffed83efefe3ffb60ffffffff3f3f0000, 0xabe3e0fff6dfaf8f83ff800ffffffff44444444, 0xabe3e0fffb6baf8f83ff800ffffffff50505050, 0xabe3e0fffc73af8f83ff800ffffffff55005500, 0xabe3e0ffff83af8f83ff800ffffffff55550000, 0x2be3e0ffe003af8f8bffc92ffffffff80808080, 0x2be3e0ffe003af8fd3ffd14ffffffff88008800, 0x2be3e0ffe003af8fe3ffda0ffffffff88880000, 0x2be3e0ffe003af8fffffdb7ffffffff88888888, 0x2be3e0ffe05faf8fffffdb7ffffffff8888cccc, 0x2be3e0ffe28faf8fffffdb7ffffffff88cc88cc, 0x2bfffdffe003af8fffffdb7ffffffff8a8a8a8a, 0x2be3e0ffe497af8fffffdb7ffffffff8c8c8c8c, 0x2be3e0ffe003bfdf83ffe18ffffffffa000a000, 0x2be3e0ffe003efef83ffec0ffffffffa0a00000, 0x7fe3e2ffe003ffff8bffedaffffffffa0a0a0a0, 0x2bf3f0ffe003afcfc3fff00ffffffffaa000000, 0x2bf7f4ffe003bfdfd3fff1cffffffffaa00aa00, 0x2bf7f4ffe073bfdfd3fff1cffffffffaa00ff00] : List Nat).getD (i - 2048) 0
def wireData_2080 (i : Nat) : Nat := ([0x2bfffdffe003bfdff7fff3dffffffffaa0aaa0a, 0x2bf7f4ffe003bfdffffffbfffffffffaa88aa88, 0x2bfbf8ffe003efefe3fffe0ffffffffaaaa0000, 0x2bfffdffe003efeff7fffe5ffffffffaaaa0a0a, 0x2bfbf8ffe003efefffffff7ffffffffaaaa8888, 0x2bfffcffe003fffff3ffffcffffffffaaaaaa00, 0x7fffffffe003fffffffffffffffffffaaaaaaaa, 0x2bfbf8ffe383efefe3fffe0ffffffffaaff0000, 0x2bf7f4ffe413bfdfd3fff1cffffffffaf00af00, 0x2bfbf8ffe483efefe3fffe0ffffffffafaf0000, 0x2bf7f4ffe823bfdfd3fff1cffffffffbb00bb00, 0x2bfbf8ffe903efefe3fffe0ffffffffbbbb0000, 0xabe3e0fff24baf8f8bffc92ffffffffc0c0c0c0, 0xabe3e0fff453af8fd3ffd14ffffffffcc00cc00, 0xabe3e0fff683af8fe3ffda0ffffffffcccc0000, 0xabe3e0fff6dfaf8fffffdb7ffffffffcccccccc, 0xfffffffff6dffffffffffffffffffffeeeeeeee, 0xabe3e0fff863bfdf83ffe18fffffffff000f000, 0xabe3e0fffb03efef83ffec0fffffffff0f00000, 0xffe3e2fffb6bffff8bffedafffffffff0f0f0f0, 0xfffffffffb6bffffffffffffffffffffafafafa, 0xffe3e2ffffffffffffffffffffffffffcfcfcfc, 0xabf3f0fffc03afcfc3fff00ffffffffff000000, 0xabf7f4fffc73bfdfd3fff1cffffffffff00ff00, 0xfffffffffc73fffffffffffffffffffffaaffaa, 0xabf7f4fffeffbfdffffffbfffffffffffccffcc, 0xfff7f6ffff7bffffdbfffdefffffffffff0fff0, 0xabfbf8ffff83efefe3fffe0ffffffffffff0000, 0xffffffffff83fffffffffffffffffffffffaaaa, 0xabfbf8ffffdfefefffffff7ffffffffffffcccc, 0xfffbfaffffebffffebffffafffffffffffff0f0, 0xabfffcfffff3fffff3ffffcffffffffffffff00] : List Nat).getD (i - 2080) 0
def wireData : Look Nat := (cutAt 1056 (cutAt 512 (cutAt 256 (cutAt 128 (cutAt 64 (cutAt 32 wireData_0 wireData_32) (cutAt 96 wireData_64 wireData_96)) (cutAt 192 (cutAt 160 wireData_128 wireData_160) (cutAt 224 wireData_192 wireData_224))) (cutAt 384 (cutAt 320 (cutAt 288 wireData_256 wireData_288) (cutAt 352 wireData_320 wireData_352)) (cutAt 448 (cutAt 416 wireData_384 wireData_416) (cutAt 480 wireData_448 wireData_480)))) (cutAt 768 (cutAt 640 (cutAt 576 (cutAt 544 wireData_512 wireData_544) (cutAt 608 wireData_576 wireData_608)) (cutAt 704 (cutAt 672 wireData_640 wireData_672) (cutAt 736 wireData_704 wireData_736))) (cutAt 896 (cutAt 832 (cutAt 800 wireData_768 wireData_800) (cutAt 864 wireData_832 wireData_864)) (cutAt 960 (cutAt 928 wireData_896 wireData_928) (cutAt 992 wireData_960 (cutAt 1024 wireData_992 wireData_1024)))))) (cutAt 1568 (cutAt 1312 (cutAt 1184 (cutAt 1120 (cutAt 1088 wireData_1056 wireData_1088) (cutAt 1152 wireData_1120 wireData_1152)) (cutAt 1248 (cutAt 1216 wireData_1184 wireData_1216) (cutAt 1280 wireData_1248 wireData_1280))) (cutAt 1440 (cutAt 1376 (cutAt 1344 wireData_1312 wireData_1344) (cutAt 1408 wireData_1376 wireData_1408)) (cutAt 1504 (cutAt 1472 wireData_1440 wireData_1472) (cutAt 1536 wireData_1504 wireData_1536)))) (cutAt 1824 (cutAt 1696 (cutAt 1632 (cutAt 1600 wireData_1568 wireData_1600) (cutAt 1664 wireData_1632 wireData_1664)) (cutAt 1760 (cutAt 1728 wireData_1696 wireData_1728) (cutAt 1792 wireData_1760 wireData_1792))) (cutAt 1952 (cutAt 1888 (cutAt 1856 wireData_1824 wireData_1856) (cutAt 1920 wireData_1888 wireData_1920)) (cutAt 2016 (cutAt 1984 wireData_1952 wireData_1984) (cutAt 2048 wireData_2016 (cutAt 2080 wireData_2048 wireData_2080)))))))
def readWire (i : Nat) : Decor :=
  if i < 2112 then
    let p := wireData i
    let w := p % 2^64
    (w + (w <<< 64), (p >>> 64) % 2^46, p >>> 110)
  else (0, 0, 0)
def checkWireAt (i : Nat) : Bool := wireCheck posRows negRows (readWire i)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_0 : block checkWireAt 0 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_48 : block checkWireAt 48 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_96 : block checkWireAt 96 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_144 : block checkWireAt 144 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_192 : block checkWireAt 192 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_240 : block checkWireAt 240 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_288 : block checkWireAt 288 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_336 : block checkWireAt 336 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_384 : block checkWireAt 384 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_432 : block checkWireAt 432 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_480 : block checkWireAt 480 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_528 : block checkWireAt 528 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_576 : block checkWireAt 576 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_624 : block checkWireAt 624 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_672 : block checkWireAt 672 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_720 : block checkWireAt 720 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_768 : block checkWireAt 768 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_816 : block checkWireAt 816 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_864 : block checkWireAt 864 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_912 : block checkWireAt 912 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_960 : block checkWireAt 960 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1008 : block checkWireAt 1008 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1056 : block checkWireAt 1056 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1104 : block checkWireAt 1104 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1152 : block checkWireAt 1152 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1200 : block checkWireAt 1200 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1248 : block checkWireAt 1248 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1296 : block checkWireAt 1296 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1344 : block checkWireAt 1344 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1392 : block checkWireAt 1392 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1440 : block checkWireAt 1440 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1488 : block checkWireAt 1488 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1536 : block checkWireAt 1536 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1584 : block checkWireAt 1584 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1632 : block checkWireAt 1632 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1680 : block checkWireAt 1680 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1728 : block checkWireAt 1728 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1776 : block checkWireAt 1776 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1824 : block checkWireAt 1824 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1872 : block checkWireAt 1872 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1920 : block checkWireAt 1920 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_1968 : block checkWireAt 1968 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_2016 : block checkWireAt 2016 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wires_2064 : block checkWireAt 2064 48 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma wiresChecked : block checkWireAt 0 2112 = true :=
  (@block_join checkWireAt 0 1056 1056 (@block_join checkWireAt 0 528 528 (@block_join checkWireAt 0 240 288 (@block_join checkWireAt 0 96 144 (@block_join checkWireAt 0 48 48 wires_0 wires_48) (@block_join checkWireAt 96 48 96 wires_96 (@block_join checkWireAt 144 48 48 wires_144 wires_192))) (@block_join checkWireAt 240 144 144 (@block_join checkWireAt 240 48 96 wires_240 (@block_join checkWireAt 288 48 48 wires_288 wires_336)) (@block_join checkWireAt 384 48 96 wires_384 (@block_join checkWireAt 432 48 48 wires_432 wires_480)))) (@block_join checkWireAt 528 240 288 (@block_join checkWireAt 528 96 144 (@block_join checkWireAt 528 48 48 wires_528 wires_576) (@block_join checkWireAt 624 48 96 wires_624 (@block_join checkWireAt 672 48 48 wires_672 wires_720))) (@block_join checkWireAt 768 144 144 (@block_join checkWireAt 768 48 96 wires_768 (@block_join checkWireAt 816 48 48 wires_816 wires_864)) (@block_join checkWireAt 912 48 96 wires_912 (@block_join checkWireAt 960 48 48 wires_960 wires_1008))))) (@block_join checkWireAt 1056 528 528 (@block_join checkWireAt 1056 240 288 (@block_join checkWireAt 1056 96 144 (@block_join checkWireAt 1056 48 48 wires_1056 wires_1104) (@block_join checkWireAt 1152 48 96 wires_1152 (@block_join checkWireAt 1200 48 48 wires_1200 wires_1248))) (@block_join checkWireAt 1296 144 144 (@block_join checkWireAt 1296 48 96 wires_1296 (@block_join checkWireAt 1344 48 48 wires_1344 wires_1392)) (@block_join checkWireAt 1440 48 96 wires_1440 (@block_join checkWireAt 1488 48 48 wires_1488 wires_1536)))) (@block_join checkWireAt 1584 240 288 (@block_join checkWireAt 1584 96 144 (@block_join checkWireAt 1584 48 48 wires_1584 wires_1632) (@block_join checkWireAt 1680 48 96 wires_1680 (@block_join checkWireAt 1728 48 48 wires_1728 wires_1776))) (@block_join checkWireAt 1824 144 144 (@block_join checkWireAt 1824 48 96 wires_1824 (@block_join checkWireAt 1872 48 48 wires_1872 wires_1920)) (@block_join checkWireAt 1968 48 96 wires_1968 (@block_join checkWireAt 2016 48 48 wires_2016 wires_2064))))))
lemma wireFaithful (i : Nat) : faithful posRows negRows (readWire i) := by
  by_cases ok : i < 2112
  · exact wireCheck_sound (block_at checkWireAt wiresChecked (Nat.zero_le _) (by simpa using ok))
  · simpa only [readWire, ok, ↓reduceIte] using (faithful_zero (pos := posRows) (neg := negRows))
lemma pairsOK : goodPairs restrictedTarget posRows negRows := goodPairs_of (by decide +kernel)
lemma maskOK : edgeMask = fullMask posRows.length := by decide

def nodes2 : Look MemoNode := fun _ => (0, 0)
lemma lowerTier2 (i : Nat) (h : i < 0) :
    Impossible restrictedTarget 2 ((memoState readWire (nodes2 i)).map Prod.fst).toFinset := (Nat.not_lt_zero _ h).elim

def nodes3_0 (i : Nat) : MemoNode := ([(0x2dd138478e323, 0x0), (0x2710f1c646184, 0x0), (0x2de935078e323, 0x0), (0x2de932c78e323, 0x0), (0x2f492cc78e323, 0x0), (0x2f492a078e323, 0x0), (0x372120878e323, 0x0), (0x37211d478e323, 0x0)] : List MemoNode).getD (i - 0) (0, 0)
def nodes3 : Look MemoNode := nodes3_0
def checkTier3 (i : Nat) := memoCheck restrictedTarget 3 edgeMask readWire nodes2 0 (nodes3 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier3_0 : block checkTier3 0 8 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier3Checked : block checkTier3 0 8 = true :=
  tier3_0
lemma lowerTier3 (i : Nat) (hi : i < 8) :
    Impossible restrictedTarget 3 ((memoState readWire (nodes3 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier2
    (block_at checkTier3 tier3Checked (Nat.zero_le _) (by simpa using hi))

def nodes4_0 (i : Nat) : MemoNode := ([(0x7bc38498389c42af, 0x0), (0x7bc384983882a2d9, 0x0), (0x7bc38498386e02f8, 0x0), (0x7bc384959478e2f8, 0x0), (0x7bc30715a078e2f8, 0x0), (0x70930715ac78e2f8, 0x0), (0x7bc3849838adc2af, 0x0), (0x7bc38498388322d9, 0x0), (0x7bc38498386e02ec, 0x0), (0x7bc38498386bc2f8, 0x0), (0x7bc384913878e2f8, 0x0), (0x7bc307123878e2f8, 0x0), (0x70930712f478e2f8, 0x0), (0x7bc38498385b22ab, 0x0), (0x7bc384983856c2af, 0x0), (0x7bc3849a449c42af, 0x0), (0x7bc3849a4482a2d9, 0x0), (0x7bc38493885842af, 0x0), (0x7bc38490545b22c2, 0x0), (0x7bc3bd18389c42af, 0x0), (0x7bc3bd183882a2d9, 0x0), (0x7bc30713885902af, 0x0), (0x7bc30710545b22c8, 0x0), (0x81638498389c42af, 0x0), (0x816384983882a2d9, 0x0), (0x70930713885962af, 0x0), (0x70930710545b22cb, 0x0), (0x7bc384983855e2ab, 0x0), (0x7bc384983855e18d, 0x0), (0x7bc384938855e2ac, 0x0), (0x7bc384938855e0ff, 0x0), (0x7bc307138855e2ad, 0x0)] : List MemoNode).getD (i - 0) (0, 0)
def nodes4_32 (i : Nat) : MemoNode := ([(0x7bc307138855e082, 0x0), (0x709307138855e2ae, 0x0), (0x709307138855e019, 0x0), (0x7bc384938889c2af, 0x0), (0x7bc384938855e129, 0x0), (0x7bc307138891c2af, 0x0), (0x7bc307138855e0a7, 0x0), (0x709307138897a2af, 0x0), (0x709307138855e038, 0x0), (0x7bc384983882a2af, 0x0), (0x7bc384983855e1a6, 0x0), (0x7bc384938884e2af, 0x0), (0x7bc384938855e11f, 0x0), (0x7bc30713888602af, 0x0), (0x7bc307138855e09d, 0x0), (0x709307138886c2af, 0x0), (0x709307138855e02f, 0x0), (0x7bc384905481e2d9, 0x0), (0x7bc38490545b211a, 0x0), (0x7bc30710548222d9, 0x0), (0x7bc30710545b2098, 0x0), (0x70930710548262d9, 0x0), (0x70930710545b202a, 0x0), (0x7bc384909c82a2d9, 0x0), (0x7bc38490545b211f, 0x0), (0x7bc30710c082a2d9, 0x0), (0x7bc30710545b209d, 0x0), (0x70930710d882a2d9, 0x0), (0x70930710545b202f, 0x0), (0x7bc384913882a2d9, 0x0), (0x7bc38490545b2129, 0x0), (0x7bc307123882a2d9, 0x0)] : List MemoNode).getD (i - 32) (0, 0)
def nodes4_64 (i : Nat) : MemoNode := ([(0x7bc30710545b20a7, 0x0), (0x70930712f482a2d9, 0x0), (0x70930710545b2038, 0x0), (0x7bc38498389c42e5, 0x0), (0x7bc38491388482d9, 0x0), (0x7bc30712388482d9, 0x0), (0x70930712f48482d9, 0x0), (0x7bc384959878e2ec, 0x0), (0x7bc30715a478e2ec, 0x0), (0x70930715b078e2ec, 0x0), (0x7bc38495986461fd, 0x0), (0x7bc30715a46461fd, 0x0), (0x70930715b06461fd, 0x0), (0x7bc38498388202d9, 0x0), (0x7bc38498388242d9, 0x0), (0x7bc38498388282d9, 0x0), (0x7bc38498386d6323, 0x0), (0x7bc3849388716323, 0x0), (0x7bc307138874a323, 0x0), (0x7093071388772323, 0x0), (0x7bc384983878e2f7, 0x0), (0x7bc384983878e29e, 0x0), (0x7bc38495e478e2ec, 0x0), (0x7bc307162078e2ec, 0x0), (0x709307164078e2ec, 0x0), (0x7bc38498386e029e, 0x0), (0x7bc384983853c207, 0x0), (0x7bc38495d878e29e, 0x0), (0x7bc3848f1c53c14c, 0x0), (0x7bc307161878e29e, 0x0), (0x7bc3070f1c53c0c1, 0x0), (0x709307163c78e29e, 0x0)] : List MemoNode).getD (i - 64) (0, 0)
def nodes4_96 (i : Nat) : MemoNode := ([(0x7093070f1c53c04a, 0x0), (0x7bc38495d86e02ec, 0x0), (0x7bc3848dc05d814c, 0x0), (0x7bc30716186e02ec, 0x0), (0x7bc3070dc05d80c1, 0x0), (0x709307163c6e02ec, 0x0), (0x7093070dc05d804a, 0x0), (0x7bc384913878e29e, 0x0), (0x7bc3848f1c53c129, 0x0), (0x7bc307123878e29e, 0x0), (0x7bc3070f1c53c0a7, 0x0), (0x70930712f478e29e, 0x0), (0x7093070f1c53c038, 0x0), (0x7bc38491386e02ec, 0x0), (0x7bc3848dc05d8129, 0x0), (0x7bc30712386e02ec, 0x0), (0x7bc3070dc05d80a7, 0x0), (0x70930712f46e02ec, 0x0), (0x7093070dc05d8038, 0x0), (0x7bc38491386da2ec, 0x0), (0x7bc38498386da2ec, 0x0), (0x7bc30712386dc2ec, 0x0), (0x7bc38498386dc2ec, 0x0), (0x70930712f46de2ec, 0x0), (0x7bc38498386de2ec, 0x0), (0x7bc38495d878e2f8, 0x0), (0x7bc307161878e2f8, 0x0), (0x709307163c78e2f8, 0x0), (0x7bc384991078e29e, 0x0), (0x7bc38491b078e323, 0x0), (0x55225e923878e323, 0x0), (0x5592a912f478e323, 0x0)] : List MemoNode).getD (i - 96) (0, 0)
def nodes4_128 (i : Nat) : MemoNode := ([(0x55d2a9123878e323, 0x0), (0x7bc384954878e29e, 0x0), (0x7bc39f983878e29e, 0x0), (0x7bc307128478e323, 0x0), (0x55925e913878e323, 0x0), (0x55d2ac913878e323, 0x0), (0x7bc307156478e29e, 0x0), (0x7eb384983878e29e, 0x0), (0x709307131878e323, 0x0), (0x55d247113878e323, 0x0), (0x709307157478e29e, 0x0), (0x7bc384938878e295, 0x0), (0x7bc3c21388724323, 0x0), (0x7bc3c2120c78e323, 0x0), (0x7bc351138878e323, 0x0), (0x784355138878e323, 0x0), (0x7bc3c211d878e323, 0x0), (0x7bc339138878e323, 0x0), (0x78433b138878e323, 0x0), (0x7bc2578f1c646129, 0x0), (0x60e25e92bc78e323, 0x0), (0x78431a138878e323, 0x0), (0x7bc2ed938878e323, 0x0), (0x7bc3c2138878e295, 0x0), (0x7bc2710f1c532295, 0x0), (0x81f3849388724323, 0x0), (0x81f384920c78e323, 0x0), (0x81f34e138878e323, 0x0), (0x709357938878e323, 0x0), (0x81f38491d878e323, 0x0), (0x81f336938878e323, 0x0), (0x70933c938878e323, 0x0)] : List MemoNode).getD (i - 128) (0, 0)
def nodes4_160 (i : Nat) : MemoNode := ([(0x7092690f1c646129, 0x0), (0x60e269123878e323, 0x0), (0x70931b938878e323, 0x0), (0x81f2e2938878e323, 0x0), (0x81f384938878e295, 0x0), (0x7092710f1c538295, 0x0), (0x7bc2710f1c52a293, 0x0), (0x7bc2710f1c52a081, 0x0), (0x7092710f1c52a294, 0x0), (0x7092710f1c52a018, 0x0), (0x7bc271123878e295, 0x0), (0x7bc2710f1c52a0a7, 0x0), (0x70927112f478e295, 0x0), (0x7092710f1c52a038, 0x0), (0x7bc3849388724295, 0x0), (0x7bc384938852a211, 0x0), (0x7bc384920c78e295, 0x0), (0x7bc3848f1c52a1b4, 0x0), (0x7bc34e138878e295, 0x0), (0x7bc2710f1c52a0d1, 0x0), (0x709355138878e295, 0x0), (0x7092710f1c52a057, 0x0), (0x7bc384920c7242fe, 0x0), (0x7bc384920c78e308, 0x0), (0x7bc3b09388724323, 0x0), (0x7bc3b0920c78e323, 0x0), (0x7bc350938878e323, 0x0), (0x761355138878e323, 0x0), (0x8063849388724323, 0x0), (0x806384920c78e323, 0x0), (0x80634e138878e323, 0x0), (0x709357138878e323, 0x0)] : List MemoNode).getD (i - 160) (0, 0)
def nodes4_192 (i : Nat) : MemoNode := ([(0x7cd3849388724323, 0x0), (0x7bc38d1388724323, 0x0), (0x7bc384920c78e305, 0x0), (0x7cd384920c78e323, 0x0), (0x7bc38d120c78e323, 0x0), (0x7cd34e138878e323, 0x0), (0x709355938878e323, 0x0), (0x7bc34e938878e323, 0x0), (0x71a355138878e323, 0x0), (0x7bc2e3938878e323, 0x0), (0x7092f7138878e323, 0x0), (0x7bc2710f1c682323, 0x0), (0x7092710f1c680323, 0x0), (0x7bc307138878e28e, 0x0), (0x7bc3531388754323, 0x0), (0x7bc35312d078e323, 0x0), (0x788353138878e323, 0x0), (0x7bc35312a478e323, 0x0), (0x763353138878e323, 0x0), (0x7bc23f0f1c6460a7, 0x0), (0x70925e91f878e323, 0x0), (0x72f353138878e323, 0x0), (0x7bc353138878e28e, 0x0), (0x7bc2710f1c51c273, 0x0), (0x8233071388754323, 0x0), (0x82330712d078e323, 0x0), (0x8232ec938878e323, 0x0), (0x78d307138878e323, 0x0), (0x82330712a478e323, 0x0), (0x8232e8138878e323, 0x0), (0x766307138878e323, 0x0), (0x709269913878e323, 0x0)] : List MemoNode).getD (i - 192) (0, 0)
def nodes4_224 (i : Nat) : MemoNode := ([(0x60e2698f1c6460a7, 0x0), (0x732307138878e323, 0x0), (0x8232e0938878e323, 0x0), (0x823307138878e28e, 0x0), (0x60e2710f1c52028e, 0x0), (0x7bc2710f1c51c270, 0x0), (0x7bc2710f1c51c0fe, 0x0), (0x60e2710f1c51c28d, 0x0), (0x60e2710f1c51c017, 0x0), (0x7bc271113878e28e, 0x0), (0x7bc2710f1c51c129, 0x0), (0x60e27112f478e28e, 0x0), (0x60e2710f1c51c038, 0x0), (0x7bc307138875428e, 0x0), (0x7bc307138851c219, 0x0), (0x7bc30712d078e28e, 0x0), (0x7bc3070f1c51c1bf, 0x0), (0x7bc2ec938878e28e, 0x0), (0x7bc2710f1c51c15c, 0x0), (0x788307138878e28e, 0x0), (0x60e2710f1c51c064, 0x0), (0x7bc30712d075430c, 0x0), (0x7bc30712d078e314, 0x0), (0x7bc33a1388754323, 0x0), (0x7bc33a12d078e323, 0x0), (0x78833a138878e323, 0x0), (0x8083071388754323, 0x0), (0x80830712d078e323, 0x0), (0x8082ec938878e323, 0x0), (0x78c307138878e323, 0x0), (0x7df3071388754323, 0x0), (0x7bc30f9388754323, 0x0)] : List MemoNode).getD (i - 224) (0, 0)
def nodes4_256 (i : Nat) : MemoNode := ([(0x7bc30712d078e311, 0x0), (0x7df30712d078e323, 0x0), (0x7bc30f92d078e323, 0x0), (0x7df2ec938878e323, 0x0), (0x78a307138878e323, 0x0), (0x78830f938878e323, 0x0), (0x6e5307138878e323, 0x0), (0x60e2710f1c668323, 0x0), (0x709307138878e28a, 0x0), (0x7093589388778323, 0x0), (0x709358935478e323, 0x0), (0x6f7358938878e323, 0x0), (0x709358933078e323, 0x0), (0x6f0358938878e323, 0x0), (0x7bc247120478e323, 0x0), (0x7092408f1c646038, 0x0), (0x6ea358938878e323, 0x0), (0x709358938878e28a, 0x0), (0x7092710f1c51426e, 0x0), (0x78f3071388778323, 0x0), (0x78f307135478e323, 0x0), (0x78f2fe138878e323, 0x0), (0x78f307133078e323, 0x0), (0x78f2fa938878e323, 0x0), (0x7bc259113878e323, 0x0), (0x60e2590f1c646038, 0x0), (0x78f2f6938878e323, 0x0), (0x78f307138878e28a, 0x0), (0x60e2710f1c51427f, 0x0), (0x7092710f1c51426c, 0x0), (0x7092710f1c5140fd, 0x0), (0x60e2710f1c51427d, 0x0)] : List MemoNode).getD (i - 256) (0, 0)
def nodes4_288 (i : Nat) : MemoNode := ([(0x60e2710f1c514080, 0x0), (0x709271113878e28a, 0x0), (0x7092710f1c514129, 0x0), (0x60e271123878e28a, 0x0), (0x60e2710f1c5140a7, 0x0), (0x709307138877828a, 0x0), (0x709307138851421f, 0x0), (0x709307135478e28a, 0x0), (0x7093070f1c5141c7, 0x0), (0x7092fe138878e28a, 0x0), (0x7092710f1c514169, 0x0), (0x6f7307138878e28a, 0x0), (0x60e2710f1c5140de, 0x0), (0x7093071354778318, 0x0), (0x709307135478e31e, 0x0), (0x70933d1388778323, 0x0), (0x70933d135478e323, 0x0), (0x6f733d138878e323, 0x0), (0x7673071388778323, 0x0), (0x767307135478e323, 0x0), (0x7672fe138878e323, 0x0), (0x7333071388778323, 0x0), (0x70931c1388778323, 0x0), (0x709307135478e31b, 0x0), (0x733307135478e323, 0x0), (0x70931c135478e323, 0x0), (0x7332fe138878e323, 0x0), (0x6f731c138878e323, 0x0), (0x7bc3849838646238, 0x0), (0x7bc38498385f0238, 0x0), (0x7bc38496706bc2f8, 0x0), (0x7bc3848d785f014f, 0x0)] : List MemoNode).getD (i - 288) (0, 0)
def nodes4_320 (i : Nat) : MemoNode := ([(0x7bc30716946bc2f8, 0x0), (0x7bc3070d785f00c4, 0x0), (0x70930716ac6bc2f8, 0x0), (0x7093070d785f004d, 0x0), (0x7bc38498384c8238, 0x0), (0x7bc3849670646238, 0x0), (0x7bc3848c8c47014f, 0x0), (0x7bc3071694646238, 0x0), (0x7bc3070c8c4700c4, 0x0), (0x70930716ac646238, 0x0), (0x7093070c8c47004d, 0x0), (0x7bc38491386bc2f8, 0x0), (0x7bc3848d785f0129, 0x0), (0x7bc30712386bc2f8, 0x0), (0x7bc3070d785f00a7, 0x0), (0x70930712f46bc2f8, 0x0), (0x7093070d785f0038, 0x0), (0x7bc3849138646238, 0x0), (0x7bc3848c8c470129, 0x0), (0x7bc3071238646238, 0x0), (0x7bc3070c8c4700a7, 0x0), (0x70930712f4646238, 0x0), (0x7093070c8c470038, 0x0), (0x7bc38494c878e2f8, 0x0), (0x7bc307150078e2f8, 0x0), (0x709307151c78e2f8, 0x0), (0x7bc38491385f01fd, 0x0), (0x7bc30712385f01fd, 0x0), (0x70930712f45f01fd, 0x0), (0x7bc247113878e2f8, 0x0), (0x7bc2270f1c5f00a7, 0x0), (0x70925e913878e2f8, 0x0)] : List MemoNode).getD (i - 320) (0, 0)
def nodes4_352 (i : Nat) : MemoNode := ([(0x7092270f1c5f0038, 0x0), (0x7bc2470f1c5f0129, 0x0), (0x70925e8f1c5f0129, 0x0), (0x7bc38498386ca2f8, 0x0), (0x7bc307146878e2f8, 0x0), (0x709307148478e2f8, 0x0), (0x60e25e923878e2f8, 0x0), (0x60e2470f1c5f0038, 0x0), (0x60e25e8f1c5f00a7, 0x0), (0x7bc38498386c22f8, 0x0), (0x7bc38491a078e2f8, 0x0), (0x709307140878e2f8, 0x0), (0x7bc38498386be2f8, 0x0), (0x7bc384916878e2f8, 0x0), (0x7bc307126c78e2f8, 0x0), (0x7bc3848f1c5f01a2, 0x0), (0x7bc2d2913878e2f8, 0x0), (0x7bc2270f1c5f00c4, 0x0), (0x7092d5913878e2f8, 0x0), (0x7092270f1c5f004d, 0x0), (0x7bc3070f1c5f01a0, 0x0), (0x7bc2ce123878e2f8, 0x0), (0x7bc2470f1c5f014f, 0x0), (0x60e2d5923878e2f8, 0x0), (0x60e2470f1c5f004d, 0x0), (0x7093070f1c5f019e, 0x0), (0x7092ce12f478e2f8, 0x0), (0x70925e8f1c5f014f, 0x0), (0x60e2d292f478e2f8, 0x0), (0x60e25e8f1c5f00c4, 0x0), (0x7bc3848c8c3fa1a2, 0x0), (0x7bc3070c8c3fa1a0, 0x0)] : List MemoNode).getD (i - 352) (0, 0)
def nodes4_384 (i : Nat) : MemoNode := ([(0x7093070c8c3fa19e, 0x0), (0x5ab2d2913878e323, 0x0), (0x5ab247113878e323, 0x0), (0x5a525e913878e323, 0x0), (0x7bc384913878e30a, 0x0), (0x7bc3848f1c6461dc, 0x0), (0x5ab2ce123878e323, 0x0), (0x59c25e923878e323, 0x0), (0x7bc307123878e316, 0x0), (0x7bc3070f1c6461d3, 0x0), (0x5a52ce12f478e323, 0x0), (0x70930712f478e320, 0x0), (0x7093070f1c6461d0, 0x0), (0x7bc384991c646238, 0x0), (0x7bc38494c8646238, 0x0), (0x7bc3a11838646238, 0x0), (0x7bc3071500646238, 0x0), (0x7ee3849838646238, 0x0), (0x709307151c646238, 0x0), (0x7bc384938864622f, 0x0), (0x7bc2710f1c646237, 0x0), (0x7092710f1c646236, 0x0), (0x7bc3b5138864622f, 0x0), (0x7bc2710e3064622f, 0x0), (0x80b384938864622f, 0x0), (0x7092710e3464622f, 0x0), (0x7bc271123864622f, 0x0), (0x7bc2710c8c45e0a7, 0x0), (0x70927112f464622f, 0x0), (0x7092710c8c45e038, 0x0), (0x7bc2710f1c64617d, 0x0), (0x7092710f1c646175, 0x0)] : List MemoNode).getD (i - 384) (0, 0)
def nodes4_416 (i : Nat) : MemoNode := ([(0x7bc384945464622f, 0x0), (0x7bc3b091d878e323, 0x0), (0x80638491d878e323, 0x0), (0x7bc38491d87d0323, 0x0), (0x7cd38491d878e323, 0x0), (0x7bc38d11d878e323, 0x0), (0x7bc38491d864622f, 0x0), (0x7bc395138864622f, 0x0), (0x7bc338138878e323, 0x0), (0x806336938878e323, 0x0), (0x7cd336938878e323, 0x0), (0x7bc337138878e323, 0x0), (0x7bc336938864622f, 0x0), (0x7db384938864622f, 0x0), (0x70933c138878e323, 0x0), (0x76133b138878e323, 0x0), (0x71a33b138878e323, 0x0), (0x70933b938878e323, 0x0), (0x70933b138864622f, 0x0), (0x7bc3b0938864622f, 0x0), (0x7bc2710fa864622f, 0x0), (0x806384938864622f, 0x0), (0x7092710fb864622f, 0x0), (0x7bc2520f1c646129, 0x0), (0x60e25e929078e323, 0x0), (0x76131a138878e323, 0x0), (0x7bc2e9138878e323, 0x0), (0x7092648f1c646129, 0x0), (0x60e264923878e323, 0x0), (0x70931b138878e323, 0x0), (0x8062e2938878e323, 0x0), (0x7bc3071388646229, 0x0)] : List MemoNode).getD (i - 416) (0, 0)
def nodes4_448 (i : Nat) : MemoNode := ([(0x60e2710f1c64622e, 0x0), (0x7bc33e9388646229, 0x0), (0x7bc2710de0646229, 0x0), (0x80a3071388646229, 0x0), (0x60e2710e98646229, 0x0), (0x7bc2711138646229, 0x0), (0x7bc2710c8c452129, 0x0), (0x60e27112f4646229, 0x0), (0x60e2710c8c452038, 0x0), (0x60e2710f1c6460eb, 0x0), (0x7bc30713f4646229, 0x0), (0x7bc33a12a478e323, 0x0), (0x80830712a478e323, 0x0), (0x7bc30712a47b4323, 0x0), (0x7df30712a478e323, 0x0), (0x7bc30f92a478e323, 0x0), (0x7bc30712a4646229, 0x0), (0x7bc3179388646229, 0x0), (0x8082e8138878e323, 0x0), (0x7df2e8138878e323, 0x0), (0x7bc2e81388646229, 0x0), (0x7ca3071388646229, 0x0), (0x76333a138878e323, 0x0), (0x765307138878e323, 0x0), (0x764307138878e323, 0x0), (0x76330f938878e323, 0x0), (0x7633071388646229, 0x0), (0x7bc33a1388646229, 0x0), (0x7bc2710e14646229, 0x0), (0x8083071388646229, 0x0), (0x60e2710f70646229, 0x0), (0x7bc2388f1c6460a7, 0x0)] : List MemoNode).getD (i - 448) (0, 0)
def nodes4_480 (i : Nat) : MemoNode := ([(0x70925e91c478e323, 0x0), (0x72f33a138878e323, 0x0), (0x709265113878e323, 0x0), (0x60e2650f1c6460a7, 0x0), (0x731307138878e323, 0x0), (0x8082e0938878e323, 0x0), (0x7093071388646226, 0x0), (0x70933e1388646226, 0x0), (0x7092710de8646226, 0x0), (0x7693071388646226, 0x0), (0x60e2710e68646226, 0x0), (0x7092711138646226, 0x0), (0x7092710c8c44c129, 0x0), (0x60e2711238646226, 0x0), (0x60e2710c8c44c0a7, 0x0), (0x70930713b0646226, 0x0), (0x70933d133078e323, 0x0), (0x767307133078e323, 0x0), (0x709307133079c323, 0x0), (0x733307133078e323, 0x0), (0x70931c133078e323, 0x0), (0x7093071330646226, 0x0), (0x70930e1388646226, 0x0), (0x7672fa938878e323, 0x0), (0x7332fa938878e323, 0x0), (0x7092fa9388646226, 0x0), (0x7173071388646226, 0x0), (0x6f033d138878e323, 0x0), (0x6f031c138878e323, 0x0), (0x6f03071388646226, 0x0), (0x70933d1388646226, 0x0), (0x7092710e00646226, 0x0)] : List MemoNode).getD (i - 480) (0, 0)
def nodes4_512 (i : Nat) : MemoNode := ([(0x7673071388646226, 0x0), (0x60e2710e80646226, 0x0), (0x7bc24711d078e323, 0x0), (0x70923a0f1c646038, 0x0), (0x6ea33d138878e323, 0x0), (0x7bc253913878e323, 0x0), (0x60e2538f1c646038, 0x0), (0x7672f6938878e323, 0x0), (0x7bc384938878e2a1, 0x0), (0x7bc384938864623b, 0x0), (0x7bc2710f1c6461e5, 0x0), (0x709262113878e323, 0x0), (0x7092710f1c6461e3, 0x0), (0x7bc24f913878e323, 0x0), (0x4bd247113878e323, 0x0), (0x7bc2270f1c6461d1, 0x0), (0x7a6247113878e323, 0x0), (0x7092270f1c6461cf, 0x0), (0x6ff25e913878e323, 0x0), (0x6e426f113878e323, 0x0), (0x4e22270f1c6460ea, 0x0), (0x7bc3848f1c6461d9, 0x0), (0x7bc2710f1c6461e6, 0x0), (0x7bc2710f1c646179, 0x0), (0x7092710f1c6461e4, 0x0), (0x7092710f1c646173, 0x0), (0x7bc3670f1c6461d9, 0x0), (0x7bc1e38c8c3b20d5, 0x0), (0x70936a0f1c6461d9, 0x0), (0x7091e38c8c3b205b, 0x0), (0x6d4367113878e323, 0x0), (0x7bc2470f1c6461d9, 0x0)] : List MemoNode).getD (i - 512) (0, 0)
def nodes4_544 (i : Nat) : MemoNode := ([(0x7bc1e38c8c3b20a7, 0x0), (0x70925e8f1c6461d9, 0x0), (0x7091e38c8c3b2038, 0x0), (0x6d4247113878e323, 0x0), (0x6ce25e913878e323, 0x0), (0x7bc384938878e307, 0x0), (0x7bc384938871c323, 0x0), (0x7bc326938878e323, 0x0), (0x70932b138878e323, 0x0), (0x7bc1e38c8c3a2129, 0x0), (0x7091e38c8c39e129, 0x0), (0x4e21e38c8c2520ea, 0x0), (0x7bc2710f1c64613f, 0x0), (0x7bc2e4138878e323, 0x0), (0x7092710f1c646133, 0x0), (0x7092f7938878e323, 0x0), (0x7bc3a38f1c6461d9, 0x0), (0x7bc28d0f1c6461d9, 0x0), (0x7f33848f1c6461d9, 0x0), (0x7092908f1c6461d9, 0x0), (0x7bc307138878e2a0, 0x0), (0x7bc307138864623a, 0x0), (0x7bc2710f1c6461db, 0x0), (0x60e260123878e323, 0x0), (0x60e2710f1c6461d7, 0x0), (0x7bc247117c78e323, 0x0), (0x60e2470f1c6461cf, 0x0), (0x60425e923878e323, 0x0), (0x5e926d923878e323, 0x0), (0x4e22470f1c646174, 0x0), (0x7bc3070f1c6461d1, 0x0), (0x60e2710f1c6461d8, 0x0)] : List MemoNode).getD (i - 544) (0, 0)
def nodes4_576 (i : Nat) : MemoNode := ([(0x60e2710f1c6460e8, 0x0), (0x7bc2f18f1c6461d1, 0x0), (0x7bc1e38c8c3a2160, 0x0), (0x7a63070f1c6461d1, 0x0), (0x60e1e38c8c3a2067, 0x0), (0x7a62f1923878e323, 0x0), (0x60e25e8f1c6461d1, 0x0), (0x60e1e38c8c3a2038, 0x0), (0x5e325e923878e323, 0x0), (0x7bc307138878e313, 0x0), (0x7bc307138874e323, 0x0), (0x7bc2e6138878e323, 0x0), (0x74c307138878e323, 0x0), (0x60e1e38c8c39e0a7, 0x0), (0x4e21e38c8c2e80a7, 0x0), (0x60e2710f1c6460b2, 0x0), (0x6e6307138878e323, 0x0), (0x7bc3288f1c6461d1, 0x0), (0x7bc2340f1c6461d1, 0x0), (0x7f73070f1c6461d1, 0x0), (0x60e2810f1c6461d1, 0x0), (0x709307138878e29f, 0x0), (0x7093071388646239, 0x0), (0x7092710f1c6461da, 0x0), (0x60e25e924478e323, 0x0), (0x60e2710f1c6461d2, 0x0), (0x70925e914878e323, 0x0), (0x5bd25e92e878e323, 0x0), (0x4e225e8f1c64617b, 0x0), (0x7093070f1c6461cf, 0x0), (0x7093020f1c6461cf, 0x0), (0x7091e38c8c39e16c, 0x0)] : List MemoNode).getD (i - 576) (0, 0)
def nodes4_608 (i : Nat) : MemoNode := ([(0x6ff3070f1c6461cf, 0x0), (0x60e1e38c8c39e0e1, 0x0), (0x6ff30212f478e323, 0x0), (0x709307138878e31d, 0x0), (0x7093071388774323, 0x0), (0x7092f9138878e323, 0x0), (0x6ec307138878e323, 0x0), (0x4e21e38c8c2f6038, 0x0), (0x70932c8f1c6461cf, 0x0), (0x70922d0f1c6461cf, 0x0), (0x74f3070f1c6461cf, 0x0), (0x60e24d8f1c6461cf, 0x0), (0x7bc3da9388720323, 0x0), (0x7bc3da91f478e323, 0x0), (0x7bc352138878e317, 0x0), (0x7b5351938878e323, 0x0), (0x7bc3da91c078e323, 0x0), (0x7b5338938878e323, 0x0), (0x7bc2710c8c438117, 0x0), (0x7bc2710f1c64613b, 0x0), (0x7bc25d0f1c64613e, 0x0), (0x7bc2710f1c64617b, 0x0), (0x7bc2710f1c64617c, 0x0), (0x8402dd138878e323, 0x4001), (0x7092710f1c646182, 0x0), (0x60e2710f1c646183, 0x0), (0x7bc2e3138878e323, 0x0), (0x4e21e38c8c2fc06a, 0x2), (0x8262de938878e323, 0x3), (0x8092de938878e323, 0x4), (0x7bc271111878e323, 0x0), (0x7e12710f1c64617b, 0x0)] : List MemoNode).getD (i - 608) (0, 0)
def nodes4_640 (i : Nat) : MemoNode := ([(0x5c92710f1c64617b, 0x0), (0x7e12de938878e323, 0x0), (0x7b52e4938878e323, 0x0), (0x7bc2de938478e323, 0x1), (0x7bc2710f1c646181, 0x0), (0x4e21e38c8c2fe05e, 0x2), (0x4e21e38c8c300050, 0x2), (0x709307135078e323, 0x3), (0x709307132c78e323, 0x4), (0x4e21e38c8c2ae0d8, 0x2), (0x7092f4938478e323, 0x1), (0x7092710f1c646177, 0x0), (0x4e21e38c8c2c60cc, 0x2), (0x6e4307138478e323, 0x1), (0x60e2710f1c6460ec, 0x0), (0x7bc250118078e323, 0x0), (0x70931a938878e323, 0x0), (0x7cd2e2938878e323, 0x0), (0x7cd2710f1c64617b, 0x0), (0x730307138878e323, 0x0), (0x72f30f938878e323, 0x0), (0x72f2710f1c64617b, 0x0), (0x7df2710f1c64617b, 0x0), (0x6342710f1c64617b, 0x0), (0x4e21e38c8c2ec0c7, 0x2), (0x7df2e0938878e323, 0x0), (0x71a31a138878e323, 0x0), (0x4e21e38c8c2a40e9, 0x2), (0x8383849388722323, 0x0), (0x838384920078e323, 0x0), (0x709358138878e321, 0x0), (0x83834d938878e323, 0x0)] : List MemoNode).getD (i - 640) (0, 0)
def nodes4_672 (i : Nat) : MemoNode := ([(0x83838491cc78e323, 0x0), (0x838336138878e323, 0x0), (0x7092710c8c444112, 0x0), (0x7092710f1c646130, 0x0), (0x70926d8f1c646132, 0x0), (0x7092710f1c646174, 0x0), (0x4e21e38c8c2ac0e4, 0x2), (0x7922f4938878e323, 0x5), (0x7682f4938878e323, 0x6), (0x709271112c78e323, 0x0), (0x7352710f1c646174, 0x0), (0x5bc2710f1c646174, 0x0), (0x7352f4938878e323, 0x0), (0x8382de138878e323, 0x0), (0x7bc30712cc78e323, 0x5), (0x7bc30712a078e323, 0x6), (0x709262914c78e323, 0x0), (0x71a2710f1c646174, 0x0), (0x6ea31c138878e323, 0x0), (0x6ea2710f1c646174, 0x0), (0x7332710f1c646174, 0x0), (0x5c52710f1c646174, 0x0), (0x7332f6938878e323, 0x0), (0x83c3071388752323, 0x0), (0x83c30712c478e323, 0x0), (0x83c2ec138878e323, 0x0), (0x78e307138878e322, 0x0), (0x83c307129878e323, 0x0), (0x83c2e7938878e323, 0x0), (0x60e2710c8c448093, 0x0), (0x60e2710f1c6460af, 0x0), (0x60e26f0f1c6460b0, 0x0)] : List MemoNode).getD (i - 672) (0, 0)
def nodes4_704 (i : Nat) : MemoNode := ([(0x4e21e38c8c2de0cb, 0x2), (0x60e2710f1c6460ea, 0x0), (0x6e435a138878e323, 0x7), (0x6e433d938878e323, 0x8), (0x60e271122878e323, 0x0), (0x63a2710f1c6460ea, 0x0), (0x5bb2710f1c6460ea, 0x0), (0x6e431d138878e323, 0x0), (0x83c2dd938878e323, 0x0), (0x7bc384920878e323, 0x7), (0x7bc38491d478e323, 0x8), (0x60e260924878e323, 0x0), (0x61f2710f1c6460ea, 0x0), (0x5ed2710f1c6460ea, 0x0), (0x6382710f1c6460ea, 0x0), (0x5c12710f1c6460ea, 0x0)] : List MemoNode).getD (i - 704) (0, 0)
def nodes4 : Look MemoNode := (cutAt 352 (cutAt 160 (cutAt 64 (cutAt 32 nodes4_0 nodes4_32) (cutAt 96 nodes4_64 (cutAt 128 nodes4_96 nodes4_128))) (cutAt 256 (cutAt 192 nodes4_160 (cutAt 224 nodes4_192 nodes4_224)) (cutAt 288 nodes4_256 (cutAt 320 nodes4_288 nodes4_320)))) (cutAt 544 (cutAt 448 (cutAt 384 nodes4_352 (cutAt 416 nodes4_384 nodes4_416)) (cutAt 480 nodes4_448 (cutAt 512 nodes4_480 nodes4_512))) (cutAt 640 (cutAt 576 nodes4_544 (cutAt 608 nodes4_576 nodes4_608)) (cutAt 672 nodes4_640 (cutAt 704 nodes4_672 nodes4_704)))))
def checkTier4 (i : Nat) := memoCheck restrictedTarget 4 edgeMask readWire nodes3 8 (nodes4 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_0 : block checkTier4 0 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_24 : block checkTier4 24 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_48 : block checkTier4 48 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_72 : block checkTier4 72 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_96 : block checkTier4 96 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_120 : block checkTier4 120 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_144 : block checkTier4 144 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_168 : block checkTier4 168 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_192 : block checkTier4 192 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_216 : block checkTier4 216 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_240 : block checkTier4 240 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_264 : block checkTier4 264 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_288 : block checkTier4 288 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_312 : block checkTier4 312 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_336 : block checkTier4 336 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_360 : block checkTier4 360 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_384 : block checkTier4 384 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_408 : block checkTier4 408 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_432 : block checkTier4 432 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_456 : block checkTier4 456 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_480 : block checkTier4 480 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_504 : block checkTier4 504 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_528 : block checkTier4 528 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_552 : block checkTier4 552 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_576 : block checkTier4 576 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_600 : block checkTier4 600 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_624 : block checkTier4 624 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_648 : block checkTier4 648 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_672 : block checkTier4 672 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4_696 : block checkTier4 696 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier4Checked : block checkTier4 0 720 = true :=
  (@block_join checkTier4 0 360 360 (@block_join checkTier4 0 168 192 (@block_join checkTier4 0 72 96 (@block_join checkTier4 0 24 48 tier4_0 (@block_join checkTier4 24 24 24 tier4_24 tier4_48)) (@block_join checkTier4 72 48 48 (@block_join checkTier4 72 24 24 tier4_72 tier4_96) (@block_join checkTier4 120 24 24 tier4_120 tier4_144))) (@block_join checkTier4 168 96 96 (@block_join checkTier4 168 48 48 (@block_join checkTier4 168 24 24 tier4_168 tier4_192) (@block_join checkTier4 216 24 24 tier4_216 tier4_240)) (@block_join checkTier4 264 48 48 (@block_join checkTier4 264 24 24 tier4_264 tier4_288) (@block_join checkTier4 312 24 24 tier4_312 tier4_336)))) (@block_join checkTier4 360 168 192 (@block_join checkTier4 360 72 96 (@block_join checkTier4 360 24 48 tier4_360 (@block_join checkTier4 384 24 24 tier4_384 tier4_408)) (@block_join checkTier4 432 48 48 (@block_join checkTier4 432 24 24 tier4_432 tier4_456) (@block_join checkTier4 480 24 24 tier4_480 tier4_504))) (@block_join checkTier4 528 96 96 (@block_join checkTier4 528 48 48 (@block_join checkTier4 528 24 24 tier4_528 tier4_552) (@block_join checkTier4 576 24 24 tier4_576 tier4_600)) (@block_join checkTier4 624 48 48 (@block_join checkTier4 624 24 24 tier4_624 tier4_648) (@block_join checkTier4 672 24 24 tier4_672 tier4_696)))))
lemma lowerTier4 (i : Nat) (hi : i < 720) :
    Impossible restrictedTarget 4 ((memoState readWire (nodes4 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier3
    (block_at checkTier4 tier4Checked (Nat.zero_le _) (by simpa using hi))

def nodes5_0 (i : Nat) : MemoNode := ([(0xf78709307138878e323, 0x0), (0xf7870930713888742d9, 0x4001), (0xf78709307138848c1f2, 0x1), (0xf787093070f1c6462b6, 0x0), (0xf78709347138878e323, 0x0), (0xf787092710f1c6462cf, 0x0), (0xf78777307138878e323, 0x0), (0xf7860e2710f1c6462d0, 0x0), (0x1026709307138878e323, 0x0), (0xe1260e2710f1c6462d1, 0x0), (0xf7870930715b878e2f8, 0x30014008003), (0xf7870930715b878e25a, 0x0), (0xf7870930715b86e0323, 0x3), (0xf7870930715b86461fd, 0x0), (0xf787092b7159478e323, 0x4), (0xf787092b70f1c646147, 0x0), (0xf7860e2b715a078e323, 0x5), (0xf7860e2b70f1c6460bc, 0x0), (0xe1260e2b715ac78e323, 0x6), (0xe1260e2b70f1c646045, 0x0), (0xf7870934895b878e323, 0x0), (0xf787092b70f1c6462c2, 0x0), (0xf7877a30715b878e323, 0x0), (0xf7860e2b70f1c6462c8, 0x0), (0x102c70930715b878e323, 0x0), (0xe1260e2b70f1c6462cb, 0x0), (0xf7870930715b88742d9, 0x10007), (0xf7870930715b878e2ec, 0x9), (0xf78709307138878e2f8, 0x6803001600a), (0xf7870930715b86bc323, 0xa), (0xf7870930713886e0323, 0x9), (0xf787092b7113878e323, 0xb)] : List MemoNode).getD (i - 0) (0, 0)
def nodes5_32 (i : Nat) : MemoNode := ([(0xf787092b70f1c646129, 0x0), (0xf7860e2b7123878e323, 0xc), (0xf7860e2b70f1c6460a7, 0x0), (0xe1260e2b712f478e323, 0xd), (0xe1260e2b70f1c646038, 0x0), (0xf787092b2938878e323, 0x0), (0xf787092710f1c646147, 0x0), (0xf7860e2b4138878e323, 0x0), (0xf7860e2710f1c6460bc, 0x0), (0xe1260e2b5938878e323, 0x0), (0xe1260e2710f1c646045, 0x0), (0xf7870930715b878e323, 0x0), (0xf78709320938878e323, 0x0), (0xf787092b1138878e323, 0x0), (0xf7873c307138878e323, 0x0), (0xf7860e2b1938878e323, 0x0), (0xfd0709307138878e323, 0x0), (0xe1260e2b2138878e323, 0x0), (0xf787091e38c8c56c2b0, 0x0), (0xf787091e38c8c56c100, 0x0), (0xf7860e1e38c8c56c2b2, 0x0), (0xf7860e1e38c8c56c083, 0x0), (0xe1260e1e38c8c56c2b4, 0x0), (0xe1260e1e38c8c56c01a, 0x0), (0xf787093488f1c6462b6, 0x0), (0xf787091e38c8c5842b6, 0x0), (0xf7877a3070f1c6462b6, 0x0), (0xf7860e1e38c8c5902b6, 0x0), (0x102c7093070f1c6462b6, 0x0), (0xe1260e1e38c8c5962b6, 0x0), (0xf7870930710e85b22b6, 0x1e00e), (0xf787092710f1c6462b0, 0x0)] : List MemoNode).getD (i - 32) (0, 0)
def nodes5_64 (i : Nat) : MemoNode := ([(0xf787092710f1c646100, 0x0), (0xf7860e2710f1c6462b2, 0x0), (0xf7860e2710f1c646083, 0x0), (0xe1260e2710f1c6462b4, 0x0), (0xe1260e2710f1c64601a, 0x0), (0xf787092270f1c6462b6, 0x0), (0xf787091e38c8c56c129, 0x0), (0xf7860e2470f1c6462b6, 0x0), (0xf7860e1e38c8c56c0a7, 0x0), (0xe1260e25e8f1c6462b6, 0x0), (0xe1260e1e38c8c56c038, 0x0), (0xf78709307159c78e323, 0x0), (0xf787093070f1c6462b9, 0x0), (0xf787092710f1c6462c2, 0x0), (0xf78778307138878e323, 0x0), (0xf7860e2710f1c6462cd, 0x0), (0x1028709307138878e323, 0x0), (0xe1260e2710f1c6462ce, 0x0), (0xf787093489388724323, 0x0), (0xf78709348938864620a, 0x0), (0xf7870927111ec78e323, 0x0), (0xf78691271123878e323, 0x0), (0xf786912710f1c6460a7, 0x0), (0xe1269127112f478e323, 0x0), (0xe126912710f1c646038, 0x0), (0xf7877a348938878e323, 0x0), (0xf786912710f1c6462c8, 0x0), (0x102c709348938878e323, 0x0), (0xe126912710f1c6462cb, 0x0), (0xf7870934893888742d9, 0x22010), (0xf7870934893886f6323, 0x0), (0xf787093071388724323, 0x0)] : List MemoNode).getD (i - 64) (0, 0)
def nodes5_96 (i : Nat) : MemoNode := ([(0xf78709307142c78e323, 0x0), (0xf7870930711e878e323, 0x0), (0xf78709348938878e323, 0x0), (0xf78724307138878e323, 0x0), (0xf7868c307138878e323, 0x0), (0xfac709307138878e323, 0x0), (0xe1268d307138878e323, 0x0), (0xf787092710f1c6462d5, 0x0), (0xf784e22470f1c6462c2, 0x0), (0xf784e21e38c8c5840a7, 0x0), (0xe124e225e8f1c6462c2, 0x0), (0xe124e21e38c8c584038, 0x0), (0xf7877a2710f1c6462c2, 0x0), (0xf784e21e38c8c5902c2, 0x0), (0x102c7092710f1c6462c2, 0x0), (0xe124e21e38c8c5962c2, 0x0), (0xf7870927110e85b22c2, 0x26012), (0xf7870930715a878e323, 0x0), (0xf787093070f1c6462b8, 0x0), (0xf78709347938878e323, 0x0), (0xf787092710f1c6462c4, 0x0), (0xf7860e2710f1c6462c8, 0x0), (0x102a709307138878e323, 0x0), (0xe1260e2710f1c6462cc, 0x0), (0xf7877a3071388754323, 0x0), (0xf7877a3071388646215, 0x0), (0xf7877a271113878e323, 0x0), (0xf7877a2710f1c646129, 0x0), (0xf7860e27112b878e323, 0x0), (0xef460e27112f478e323, 0x0), (0xef460e2710f1c646038, 0x0), (0x102c77a307138878e323, 0x0)] : List MemoNode).getD (i - 96) (0, 0)
def nodes5_128 (i : Nat) : MemoNode := ([(0xef460e2710f1c6462cb, 0x0), (0xf7877a30713888742d9, 0x2a014), (0xf7877a3071388736323, 0x0), (0xf787093071388754323, 0x0), (0xf7870930713d878e323, 0x0), (0xf7870930712b478e323, 0x0), (0xf78709314938878e323, 0x0), (0xf787092eb138878e323, 0x0), (0xf7877a307138878e323, 0x0), (0xf8a709307138878e323, 0x0), (0xeec709307138878e323, 0x0), (0xf7860e2710f1c6462d4, 0x0), (0xf784e22270f1c6462c8, 0x0), (0xf784e21e38c8c590129, 0x0), (0xc1c4e225e8f1c6462c8, 0x0), (0xc1c4e21e38c8c590038, 0x0), (0x102c60e2710f1c6462c8, 0x0), (0xc1c4e21e38c8c5962c8, 0x0), (0xf7860e27110e85b22c8, 0x2e016), (0xf7870930715b478e323, 0x0), (0xf787093070f1c6462b7, 0x0), (0xf78709348138878e323, 0x0), (0xf787092710f1c6462c3, 0x0), (0xf78779307138878e323, 0x0), (0xf7860e2710f1c6462c9, 0x0), (0xe1260e2710f1c6462cb, 0x0), (0x102c7093071388778323, 0x0), (0x102c709307138864621e, 0x0), (0x102c709271113878e323, 0x0), (0x102c7092710f1c646129, 0x0), (0x102c60e271123878e323, 0x0), (0x102c60e2710f1c6460a7, 0x0)] : List MemoNode).getD (i - 128) (0, 0)
def nodes5_160 (i : Nat) : MemoNode := ([(0xe1260e271134478e323, 0x0), (0x102c70930713888742d9, 0x32018), (0x102c7093071388766323, 0x0), (0xf787093071388778323, 0x0), (0xf7870930713a078e323, 0x0), (0xf78709307134078e323, 0x0), (0xf7870930b938878e323, 0x0), (0xf787092fd138878e323, 0x0), (0xf78712307138878e323, 0x0), (0xf786f5307138878e323, 0x0), (0x102c709307138878e323, 0x0), (0xe1260e2710f1c6462d3, 0x0), (0xe124e22270f1c6462cb, 0x0), (0xe124e21e38c8c596129, 0x0), (0xc1c4e22470f1c6462cb, 0x0), (0xc1c4e21e38c8c5960a7, 0x0), (0xe1260e27110e85b22cb, 0x3601a), (0x7bc38498389c42af, 0x52028013809804a024011808804202000f807803a01c), (0xf7870930713885b22af, 0x1a00c0058028012008003c01c007), (0xf7870930713888742af, 0x1880c005e02e01680b005602a), (0x7bc384983882a2d9, 0x6e03601a80d006603200d806402e015009804401c008), (0xf7870930710e882a2d9, 0xf407803b01d00e407002a), (0xf78709307138882a2d9, 0x86042020810007e03e), (0xf7870930710e85b21a6, 0x56002), (0xf7870930713885b21e7, 0x88002), (0xf7870927110e884e2d9, 0x7002c), (0xf7870927110e85b211f, 0x7202d), (0xf7860e27110e88602d9, 0x7402e), (0xf7860e27110e85b209d, 0x7602f), (0xe1260e27110e886c2d9, 0x78030), (0xe1260e27110e85b202f, 0x7a031), (0xf7870927111388742d9, 0x7c024)] : List MemoNode).getD (i - 160) (0, 0)
def nodes5_192 (i : Nat) : MemoNode := ([(0xf7870927110e85b2129, 0x7e025), (0xf7860e27112388742d9, 0x80026), (0xf7860e27110e85b20a7, 0x82027), (0xe1260e27112f48742d9, 0x84028), (0xe1260e27110e85b2038, 0x86029), (0xf7870930713886462af, 0x0), (0xf7870930710546462d9, 0x0), (0xf78709271109c6462d9, 0x0), (0xf7860e27110c06462d9, 0x0), (0xe1260e27110d86462d9, 0x0), (0xf78709307138878e2af, 0x0), (0xf78709307105478e2d9, 0x0), (0xf7870930713888482d9, 0x23811808a002), (0xf787093070d785d82d9, 0x28012002), (0xf787092270f1c5d82d9, 0x12008a00b), (0xf7860e2470f1c5d82d9, 0x12408c00c), (0xe1260e25e8f1c5d82d9, 0x12808e00d), (0xf787093070b644b41fd, 0x0), (0xf78709307138883a2d9, 0x2), (0xf787092270c8c5b21fd, 0x4b), (0xf7860e2470c8c5b21fd, 0x4c), (0xe1260e25e8c8c5b21fd, 0x4d), (0xf78709307138885a2d9, 0x4e), (0xf7860e2710fa86462d9, 0x0), (0xe1260e2710fb86462d9, 0x0), (0xf7870930713888682d9, 0x4f), (0xf787092710e146462d9, 0x0), (0xe1260e2710f706462d9, 0x0), (0xf7870930713888702d9, 0x50), (0xf787092710e006462d9, 0x0), (0xf7860e2710e806462d9, 0x0), (0xf787092b3138878e323, 0x96048)] : List MemoNode).getD (i - 192) (0, 0)
def nodes5_224 (i : Nat) : MemoNode := ([(0xf787092710f1c6462e2, 0x0), (0xf7860e2b4938878e323, 0x98049), (0xf7860e2710f1c6462df, 0x0), (0xe1260e2b6138878e323, 0x9a04a), (0xe1260e2710f1c6462dc, 0x0), (0xf7870930710546461f2, 0x2), (0xf78709271109c6461f2, 0x0), (0xf7860e27110c06461f2, 0x0), (0xe1260e27110d86461f2, 0x0), (0xf78709307105478e246, 0x2), (0xf7870920a903c78e323, 0x32), (0xf7870920a8f1c64611a, 0x33), (0xf7860e20a904478e323, 0x34), (0xf7860e20a8f1c646098, 0x35), (0xe1260e20a904c78e323, 0x36), (0xe1260e20a8f1c64602a, 0x37), (0xf787093070f1c6461a6, 0x0), (0xf78709213905478e323, 0x38), (0xf7870920a8f1c64611f, 0x39), (0xf7860e218105478e323, 0x3a), (0xf7860e20a8f1c64609d, 0x3b), (0xe1260e21b105478e323, 0x3c), (0xe1260e20a8f1c64602f, 0x3d), (0xf78709271103c78e323, 0x0), (0xf787092710f1c64611a, 0x0), (0xf7860e271104478e323, 0x0), (0xf7860e2710f1c646098, 0x0), (0xe1260e271104c78e323, 0x0), (0xe1260e2710f1c64602a, 0x0), (0xf78709227105478e323, 0x3e), (0xf7870920a8f1c646129, 0x3f), (0xf7860e247105478e323, 0x40)] : List MemoNode).getD (i - 224) (0, 0)
def nodes5_256 (i : Nat) : MemoNode := ([(0xf7860e20a8f1c6460a7, 0x41), (0xe1260e25e905478e323, 0x42), (0xe1260e20a8f1c646038, 0x43), (0xf78709307138878e264, 0x0), (0xf787093071388646207, 0x0), (0xf787092db138878e323, 0x0), (0xf787092710f1c646150, 0x0), (0xf7860e2db938878e323, 0x0), (0xf7860e2710f1c6460c5, 0x0), (0xe1260e2dc138878e323, 0x0), (0xe1260e2710f1c64604e, 0x0), (0xf787093250f1c6461a6, 0x0), (0xf787092920f1c6461a6, 0x0), (0xf787453070f1c6461a6, 0x0), (0xf7860e2930f1c6461a6, 0x0), (0xfe27093070f1c6461a6, 0x0), (0xe1260e2940f1c6461a6, 0x0), (0xf78709307105478e323, 0x2), (0xf787092138f1c6461a6, 0x0), (0xf787091e38c8c34c11f, 0x0), (0xf7860e2180f1c6461a6, 0x0), (0xf7860e1e38c8c34c09d, 0x0), (0xe1260e21b0f1c6461a6, 0x0), (0xe1260e1e38c8c34c02f, 0x0), (0xf78709325138878e323, 0x0), (0xf78709292138878e323, 0x0), (0xf78745307138878e323, 0x0), (0xf7860e293138878e323, 0x0), (0xfe2709307138878e323, 0x0), (0xe1260e294138878e323, 0x0), (0xf787092270f1c6461a6, 0x0), (0xf787091e38c8c34c129, 0x0)] : List MemoNode).getD (i - 256) (0, 0)
def nodes5_288 (i : Nat) : MemoNode := ([(0xf7860e2470f1c6461a6, 0x0), (0xf7860e1e38c8c34c0a7, 0x0), (0xe1260e25e8f1c6461a6, 0x0), (0xe1260e1e38c8c34c038, 0x0), (0xf7870932f938878e323, 0x0), (0xf7870927110f878e323, 0x0), (0xf78755307138878e323, 0x0), (0xf7860e27110fc78e323, 0x0), (0xff8709307138878e323, 0x0), (0xe1260e271110078e323, 0x0), (0xf787092710f1c6461ea, 0x0), (0xf784e2247109c78e323, 0x0), (0xf784e22138f1c6460a7, 0x0), (0xe124e225e909c78e323, 0x0), (0xe124e22138f1c646038, 0x0), (0xf787092710f1c64611f, 0x0), (0xf784e2218109c78e323, 0x0), (0xf784e22138f1c64609d, 0x0), (0xe124e221b109c78e323, 0x0), (0xe124e22138f1c64602f, 0x0), (0xf787093071388646211, 0x0), (0xf78709307122078e323, 0x0), (0xf787093070f1c6461b8, 0x0), (0xf786ca307138878e323, 0x0), (0xf7860e2710f1c6460d3, 0x0), (0xe126cb307138878e323, 0x0), (0xe1260e2710f1c646059, 0x0), (0xf7870927111b478e323, 0x0), (0xf784e22470f1c64611f, 0x0), (0xf784e21e38c8c23e0a7, 0x0), (0xe124e225e8f1c64611f, 0x0), (0xe124e21e38c8c23e038, 0x0)] : List MemoNode).getD (i - 288) (0, 0)
def nodes5_320 (i : Nat) : MemoNode := ([(0xf78709271109c78e323, 0x0), (0xf784e22180f1c64611f, 0x0), (0xf784e21e38c8c23e09d, 0x0), (0xe124e221b0f1c64611f, 0x0), (0xe124e21e38c8c23e02f, 0x0), (0xf78709307149478e323, 0x0), (0xf78709307106078e323, 0x0), (0xf78756307138878e323, 0x0), (0xf7860e27110f078e323, 0x0), (0xffa709307138878e323, 0x0), (0xe1260e27110f478e323, 0x0), (0xf7860e2710f1c6461e9, 0x0), (0xf784e222710c078e323, 0x0), (0xf784e22180f1c646129, 0x0), (0xc1c4e225e90c078e323, 0x0), (0xc1c4e22180f1c646038, 0x0), (0xf7860e2710f1c64609d, 0x0), (0xc1c4e221b10c078e323, 0x0), (0xc1c4e22180f1c64602f, 0x0), (0xf787093071388646219, 0x0), (0xf7870930712e478e323, 0x0), (0xf787093070f1c6461c2, 0x0), (0xf787092f0938878e323, 0x0), (0xf787092710f1c64615e, 0x0), (0xf46709307138878e323, 0x0), (0xe1260e2710f1c646066, 0x0), (0xf7860e271128878e323, 0x0), (0xf784e22270f1c64609d, 0x0), (0xf784e21e38c8c25209d, 0x0), (0xc1c4e225e8f1c64609d, 0x0), (0xc1c4e21e38c8c13a038, 0x0), (0xf7860e27110c078e323, 0x0)] : List MemoNode).getD (i - 320) (0, 0)
def nodes5_352 (i : Nat) : MemoNode := ([(0xc1c4e221b0f1c64609d, 0x0), (0xc1c4e21e38c8c13a02f, 0x0), (0xf78709307149c78e323, 0x0), (0xf78709307105c78e323, 0x0), (0xf78709330138878e323, 0x0), (0xf7870927110a478e323, 0x0), (0xffc709307138878e323, 0x0), (0xe1260e27110ec78e323, 0x0), (0xe1260e2710f1c6461e8, 0x0), (0xe124e222710d878e323, 0x0), (0xe124e221b0f1c646129, 0x0), (0xc1c4e224710d878e323, 0x0), (0xc1c4e221b0f1c6460a7, 0x0), (0xe1260e2710f1c64602f, 0x0), (0xf78709307138864621f, 0x0), (0xf78709307136878e323, 0x0), (0xf787093070f1c6461c9, 0x0), (0xf78709301938878e323, 0x0), (0xf787092710f1c64616b, 0x0), (0xf786fe307138878e323, 0x0), (0xf7860e2710f1c6460e0, 0x0), (0xe1260e271131c78e323, 0x0), (0xe124e22270f1c64602f, 0x0), (0xe124e21e38c8c25202f, 0x0), (0xc1c4e22470f1c64602f, 0x0), (0xc1c4e21e38c8c14e02f, 0x0), (0xe1260e27110d878e323, 0x0), (0xf7870930714a478e323, 0x0), (0xf78709307105878e323, 0x0), (0xf78709330938878e323, 0x0), (0xf7870927110a078e323, 0x0), (0xf78757307138878e323, 0x0)] : List MemoNode).getD (i - 352) (0, 0)
def nodes5_384 (i : Nat) : MemoNode := ([(0xf7860e27110c478e323, 0x0), (0xf787092710f1c6461a9, 0x0), (0xf7870927110a878e323, 0x0), (0xf7860e2710f1c6461a8, 0x0), (0xf7860e27110c878e323, 0x0), (0xe1260e2710f1c6461a7, 0x0), (0xe1260e27110dc78e323, 0x0), (0xf787092270f1c6461ee, 0x0), (0xf7860e2470f1c6461ee, 0x0), (0xe1260e25e8f1c6461ee, 0x0), (0xf7870930714b46461fd, 0x51), (0xf78709295138878e323, 0x0), (0xf787092710f1c646141, 0x0), (0xf7860e295938878e323, 0x0), (0xf7860e2710f1c6460b6, 0x0), (0xe1260e296138878e323, 0x0), (0xe1260e2710f1c64603f, 0x0), (0xf7870931d938878e323, 0x0), (0xf787092d9938878e323, 0x0), (0xf78736307138878e323, 0x0), (0xf7860e2da138878e323, 0x0), (0xfc4709307138878e323, 0x0), (0xe1260e2da938878e323, 0x0), (0xf787093070d78646185, 0xa200a), (0xf787092270f1c646185, 0xb), (0xf7860e2470f1c646185, 0xc), (0xe1260e25e8f1c646185, 0xd), (0xf78758307138878e323, 0x0), (0xf7860e271103478e323, 0x0), (0xffe709307138878e323, 0x0), (0xe1260e271103878e323, 0x0), (0xf78709333138864620a, 0x52)] : List MemoNode).getD (i - 384) (0, 0)
def nodes5_416 (i : Nat) : MemoNode := ([(0xf7870930711b878e323, 0x0), (0xf787093070f1c6461b1, 0x0), (0xf78662307138878e323, 0x0), (0xf7860e2710f1c6460cd, 0x0), (0xe12664307138878e323, 0x0), (0xe1260e2710f1c646053, 0x0), (0xf787092710dec6460f1, 0x52), (0xf78709331938878e323, 0x0), (0xf78709271101478e323, 0x0), (0x1000709307138878e323, 0x0), (0xe1260e271103078e323, 0x0), (0xf7875b3071388646215, 0x53), (0xf78709307128c78e323, 0x0), (0xf787093070f1c6461bd, 0x0), (0xf787092e6938878e323, 0x0), (0xf787092710f1c646158, 0x0), (0xeb2709307138878e323, 0x0), (0xe1260e2710f1c646061, 0x0), (0xf7860e2710e6c646075, 0x53), (0xf78709332938878e323, 0x0), (0xf78709271101078e323, 0x0), (0xf7875a307138878e323, 0x0), (0xf7860e271102078e323, 0x0), (0x1002709307138864621e, 0x54), (0xf78709307132078e323, 0x0), (0xf787093070f1c6461c6, 0x0), (0xf787092f9938878e323, 0x0), (0xf787092710f1c646166, 0x0), (0xf786ee307138878e323, 0x0), (0xf7860e2710f1c6460db, 0x0), (0xe1260e2710ecc64600d, 0x54), (0xf78709307138855e1f2, 0x0)] : List MemoNode).getD (i - 416) (0, 0)
def nodes5_448 (i : Nat) : MemoNode := ([(0xf78709307138855e246, 0x0), (0xf78709271113848c1f2, 0x24), (0xf7870927109183e4129, 0x25), (0xf7860e271123848c1f2, 0x26), (0xf7860e27109183e40a7, 0x27), (0xe1260e27112f448c1f2, 0x28), (0xe1260e27109183e4038, 0x29), (0xf78709307138869c1f2, 0x44), (0xf787092270c8c3fa1f2, 0x0), (0xf7860e2470c8c3fa1f2, 0x0), (0xe1260e25e8c8c3fa1f2, 0x0), (0xf7870930713886a01f2, 0x0), (0xf7860e2710fa86461f2, 0x0), (0xe1260e2710fb86461f2, 0x0), (0xf7870930713886a41f2, 0x0), (0xf787092710e146461f2, 0x0), (0xe1260e2710f706461f2, 0x0), (0xf7870930713886a81f2, 0x0), (0xf787092710e006461f2, 0x0), (0xf7860e2710e806461f2, 0x0), (0xf78709307153c78e25a, 0x55), (0xf787092a7913878e323, 0x0), (0xf7860e2a7923878e323, 0x0), (0xe1260e2a792f478e323, 0x0), (0xf787092a6138878e323, 0x0), (0xf787092710f1c646144, 0x0), (0xf7860e2a6938878e323, 0x0), (0xf7860e2710f1c6460b9, 0x0), (0xe1260e2a7138878e323, 0x0), (0xe1260e2710f1c646042, 0x0), (0xf7870931f138878e323, 0x0), (0xf787092cb938878e323, 0x0)] : List MemoNode).getD (i - 448) (0, 0)
def nodes5_480 (i : Nat) : MemoNode := ([(0xf78739307138878e323, 0x0), (0xf7860e2cc138878e323, 0x0), (0xfca709307138878e323, 0x0), (0xe1260e2cc938878e323, 0x0), (0xf787093070f1c5d8189, 0xaa009), (0xf787092270f1c69a323, 0x0), (0xf7860e2470f1c69a323, 0x0), (0xe1260e25e8f1c69a323, 0x0), (0xf78709307141878e323, 0x0), (0xf78709307121878e323, 0x0), (0xf78721307138878e323, 0x0), (0xf786bc307138878e323, 0x0), (0xfa6709307138878e323, 0x0), (0xe126be307138878e323, 0x0), (0xf78799307138878e323, 0x0), (0xf7860e2710f1c64624b, 0x0), (0x1056709307138878e323, 0x0), (0xe1260e2710f1c64624c, 0x0), (0xf7870930713c878e323, 0x0), (0xf7870930712dc78e323, 0x0), (0xf78709313138878e323, 0x0), (0xf787092ef138878e323, 0x0), (0xf84709307138878e323, 0x0), (0xf34709307138878e323, 0x0), (0xf7870935e938878e323, 0x0), (0xf787092710f1c646242, 0x0), (0x1058709307138878e323, 0x0), (0xe1260e2710f1c646249, 0x0), (0xf78709307139478e323, 0x0), (0xf78709307136078e323, 0x0), (0xf7870930a138878e323, 0x0), (0xf78709300138878e323, 0x0)] : List MemoNode).getD (i - 480) (0, 0)
def nodes5_512 (i : Nat) : MemoNode := ([(0xf7870f307138878e323, 0x0), (0xf786fb307138878e323, 0x0), (0xf7870935f938878e323, 0x0), (0xf787092710f1c646241, 0x0), (0xf7879b307138878e323, 0x0), (0xf7860e2710f1c646244, 0x0), (0xf787092270f1c5d8246, 0x0), (0xf7860e2470f1c5d8246, 0x0), (0xe1260e25e8f1c5d8246, 0x0), (0xf787093071388804246, 0x44), (0xf78709307164c78e2ec, 0xac009), (0xf787093070f1c4b4192, 0x56), (0xf787092270f1c5d8192, 0x57), (0xf7860e2470f1c5d8192, 0x58), (0xe1260e25e8f1c5d8192, 0x59), (0xf78709322138878e323, 0x0), (0xf787092a9138878e323, 0x0), (0xf7873f307138878e323, 0x0), (0xf7860e2ac938878e323, 0x0), (0xfd6709307138878e323, 0x0), (0xe1260e2ae938878e323, 0x0), (0xf787092270f1c646192, 0x0), (0xf7860e2470f1c646192, 0x0), (0xe1260e25e8f1c646192, 0x0), (0xf7870930710906bc323, 0xa), (0xf78709271107878e323, 0x0), (0xf787092710f1c64611c, 0x0), (0xf7860e271108078e323, 0x0), (0xf7860e2710f1c64609a, 0x0), (0xe1260e271108878e323, 0x0), (0xe1260e2710f1c64602c, 0x0), (0xf78709227109078e323, 0x8a00b)] : List MemoNode).getD (i - 512) (0, 0)
def nodes5_544 (i : Nat) : MemoNode := ([(0xf7860e247109078e323, 0x8c00c), (0xe1260e25e909078e323, 0x8e00d), (0xf78709307138883e323, 0x0), (0xf787093071388646250, 0x0), (0xf7877f307138878e323, 0x0), (0xf7860e2710f1c6462a9, 0x0), (0x1036709307138878e323, 0x0), (0xe1260e2710f1c6462aa, 0x0), (0xf7870934d113878e323, 0x0), (0xf78709307120c78e323, 0x0), (0xf78696307138878e323, 0x0), (0xf7860e2710f1c6460cf, 0x0), (0xe12698307138878e323, 0x0), (0xe1260e2710f1c646055, 0x0), (0xf787092270f1c646102, 0x0), (0xf787093071388842323, 0x0), (0xf78709307138864624f, 0x0), (0xf7870934b938878e323, 0x0), (0xf787092710f1c6462a4, 0x0), (0x1038709307138878e323, 0x0), (0xe1260e2710f1c6462a8, 0x0), (0xf78782307123878e323, 0x0), (0xf7870930712d078e323, 0x0), (0xf787092eb938878e323, 0x0), (0xf787092710f1c64615a, 0x0), (0xf00709307138878e323, 0x0), (0xe1260e2710f1c646063, 0x0), (0xf7860e2470f1c646085, 0x0), (0xf787093071388846323, 0x0), (0xf78709307138864624e, 0x0), (0xf7870934c938878e323, 0x0), (0xf787092710f1c6462a3, 0x0)] : List MemoNode).getD (i - 544) (0, 0)
def nodes5_576 (i : Nat) : MemoNode := ([(0xf78781307138878e323, 0x0), (0xf7860e2710f1c6462a6, 0x0), (0x103a70930712f478e323, 0x0), (0xf78709307135478e323, 0x0), (0xf787092fd938878e323, 0x0), (0xf787092710f1c646168, 0x0), (0xf786f6307138878e323, 0x0), (0xf7860e2710f1c6460dd, 0x0), (0xe1260e25e8f1c64601c, 0x0), (0x7bc384983878e29e, 0x0), (0xf787093070f1c5d829e, 0x0), (0xf78709307164c78e29e, 0x3081800be05e02e81700b605a), (0x7bc38498386e02ec, 0x0), (0xf787093070f1c6e02ec, 0x0), (0xf78709307164c6e02ec, 0x19c0cc065032018c0c405a), (0xf78709307164c5d8207, 0xb6009), (0xf787092c995d878e2ec, 0xc405c), (0xf787092c98f1c5d814c, 0xc605d), (0xf7860e2c9961878e2ec, 0xc805e), (0xf7860e2c98f1c5d80c1, 0xca05f), (0xe1260e2c9963c78e2ec, 0xcc060), (0xe1260e2c98f1c5d804a, 0xce061), (0xf787093070f1c64629e, 0x0), (0xf787093070dc06462ec, 0x0), (0xf787092bb0f1c6462ec, 0x0), (0xf7860e2c30f1c6462ec, 0x0), (0xe1260e2c78f1c6462ec, 0x0), (0xf78709307138878e29e, 0xda06c03581a80d2068), (0xf7870930713886e02ec, 0xe607203881c00de06e), (0xf787092c9913878e2ec, 0xdc068), (0xf787092c98f1c5d8129, 0x1bc0d2057), (0xf7860e2c9923878e2ec, 0xe006a)] : List MemoNode).getD (i - 576) (0, 0)
def nodes5_608 (i : Nat) : MemoNode := ([(0xf7860e2c98f1c5d80a7, 0x1c40d6058), (0xe1260e2c992f478e2ec, 0xe406c), (0xe1260e2c98f1c5d8038, 0x1cc0da059), (0xf78709307107478e2ec, 0x9), (0xf787093070f1c68a323, 0x0), (0xf787092990f1c6462ec, 0x0), (0xf7860e2a00f1c6462ec, 0x0), (0xe1260e2a38f1c6462ec, 0x0), (0xf78709241913878e323, 0x0), (0xf787092bf113878e2ec, 0x74), (0xf787092270f1c5d8197, 0x0), (0xf7848e2270f1c6462ec, 0x0), (0xf7844e1e38c8c5d80a7, 0x0), (0xe124bd2270f1c6462ec, 0x0), (0xe1244e1e38c8c5d8038, 0x0), (0xf7870930715f878e2ec, 0x75), (0xf787092270f1c6462ec, 0x0), (0xf7848e1e38c8c5d8129, 0x0), (0xe124bd1e38c8c5d8129, 0x0), (0xf7860e28d0f1c6462ec, 0x0), (0xe1260e2908f1c6462ec, 0x0), (0xf7860e25a123878e323, 0x0), (0xf7860e2c5923878e2ec, 0x76), (0xf7860e2470f1c5d8195, 0x0), (0xc1c4bd2470f1c6462ec, 0x0), (0xc1c48e1e38c8c5d8038, 0x0), (0xf78709307162c78e2ec, 0x77), (0xf7860e2470f1c6462ec, 0x0), (0xc1c4bd1e38c8c5d80a7, 0x0), (0xf787092340f1c6462ec, 0x0), (0xe1260e2810f1c6462ec, 0x0), (0xe1260e26a92f478e323, 0x0)] : List MemoNode).getD (i - 608) (0, 0)
def nodes5_640 (i : Nat) : MemoNode := ([(0xe1260e2c892f478e2ec, 0x78), (0xe1260e25e8f1c5d8193, 0x0), (0xf78709307164478e2ec, 0x79), (0xe1260e25e8f1c6462ec, 0x0), (0xf7870922d0f1c6462ec, 0x0), (0xf7860e24d8f1c6462ec, 0x0), (0xf787093070dc0646192, 0x9), (0xf787092bb0f1c646192, 0x0), (0xf7860e2c30f1c646192, 0x0), (0xe1260e2c78f1c646192, 0x0), (0xf7870930713886e025a, 0x9), (0xf78709307164c78e2f8, 0x3e01ec0f4003), (0xf7870930716bc6e0323, 0x3), (0xf787092d795d878e323, 0x7a), (0xf7860e2d7961878e323, 0x7b), (0xe1260e2d7963c78e323, 0x7c), (0xf787093070f1c6e8323, 0x0), (0xf787093070dc06461fd, 0x0), (0xf787092bb0f1c6461fd, 0x0), (0xf7860e2c30f1c6461fd, 0x0), (0xe1260e2c78f1c6461fd, 0x0), (0xf7870927111386e0323, 0x6e), (0xf787092710dc0646129, 0x6f), (0xf7860e27112386e0323, 0x70), (0xf7860e2710dc06460a7, 0x71), (0xe1260e27112f46e0323, 0x72), (0xe1260e2710dc0646038, 0x73), (0xf787092bb13886e0323, 0x62), (0xf787092710dc064614c, 0x63), (0xf7860e2c313886e0323, 0x64), (0xf7860e2710dc06460c1, 0x65), (0xe1260e2c793886e0323, 0x66)] : List MemoNode).getD (i - 640) (0, 0)
def nodes5_672 (i : Nat) : MemoNode := ([(0xe1260e2710dc064604a, 0x67), (0xf787092711138646207, 0x0), (0xf787092710c8c40e129, 0x0), (0xf7860e2711238646207, 0x0), (0xf7860e2710c8c40e0a7, 0x0), (0xe1260e27112f4646207, 0x0), (0xe1260e2710c8c40e038, 0x0), (0xf787092bb1388646207, 0x0), (0xf787092710c8c40e14c, 0x0), (0xf7860e2c31388646207, 0x0), (0xf7860e2710c8c40e0c1, 0x0), (0xe1260e2c79388646207, 0x0), (0xe1260e2710c8c40e04a, 0x0), (0xf787092710f1c646198, 0x0), (0xf78586271113878e323, 0x0), (0xf784e22270f1c6460c1, 0x0), (0xe1258f271113878e323, 0x0), (0xe124e22270f1c64604a, 0x0), (0xf787092bc938878e323, 0x57), (0xf785862710f1c646129, 0x0), (0xf784e21e38c8c2520c1, 0x0), (0xe1258f2710f1c646129, 0x0), (0xe124e21e38c8c25204a, 0x0), (0xf7860e2710f1c646196, 0x0), (0xf78576271123878e323, 0x0), (0xf784e22470f1c64614c, 0x0), (0xc1c58f271123878e323, 0x0), (0xc1c4e22470f1c64604a, 0x0), (0xf7860e2c4138878e323, 0x58), (0xf785762710f1c6460a7, 0x0), (0xf784e21e38c8c2980a7, 0x0), (0xc1c58f2710f1c6460a7, 0x0)] : List MemoNode).getD (i - 672) (0, 0)
def nodes5_704 (i : Nat) : MemoNode := ([(0xc1c4e21e38c8c14e04a, 0x0), (0xe1260e2710f1c646194, 0x0), (0xe1257627112f478e323, 0x0), (0xe124e225e8f1c64614c, 0x0), (0xc1c58627112f478e323, 0x0), (0xc1c4e225e8f1c6460c1, 0x0), (0xe1260e2c8138878e323, 0x59), (0xe125762710f1c646038, 0x0), (0xe124e21e38c8c298038, 0x0), (0xc1c5862710f1c646038, 0x0), (0xc1c4e21e38c8c182038, 0x0), (0xf78709271113878e323, 0x0), (0xf787092710f1c646129, 0x0), (0xf787092710f1c64614c, 0x0), (0xf785862bb138878e323, 0x0), (0xf785762710f1c6460c1, 0x0), (0xe1258f2bb138878e323, 0x0), (0xe125762710f1c64604a, 0x0), (0xf787093071388730323, 0x0), (0xf787093071388646213, 0x0), (0xf787093070f1c6461b4, 0x0), (0xf786de307138878e323, 0x0), (0xf7860e2710f1c6460d6, 0x0), (0xe126df307138878e323, 0x0), (0xe1260e2710f1c64605c, 0x0), (0xf787092bb138878e323, 0x0), (0xf785862710f1c64614c, 0x0), (0xf784e21e38c8c2980c1, 0x0), (0xe1258f2710f1c64614c, 0x0), (0xe124e21e38c8c29804a, 0x0), (0xf7870930713887e2323, 0x0), (0xf7870930713886e6323, 0x0)] : List MemoNode).getD (i - 704) (0, 0)
def nodes5_736 (i : Nat) : MemoNode := ([(0xf7873a307138878e323, 0x0), (0xf7860e2ca938878e323, 0x0), (0xfcc709307138878e323, 0x0), (0xe1260e2cb138878e323, 0x0), (0xf7860e271123878e323, 0x0), (0xf7860e2710f1c6460a7, 0x0), (0xf7860e2710f1c6460c1, 0x0), (0xc1c58f2c3138878e323, 0x0), (0xc1c5862710f1c64604a, 0x0), (0xf787093071388760323, 0x0), (0xf78709307138864621b, 0x0), (0xf787093070f1c6461bf, 0x0), (0xf787092f3938878e323, 0x0), (0xf787092710f1c646161, 0x0), (0xf5c709307138878e323, 0x0), (0xe1260e2710f1c646068, 0x0), (0xf7860e2c3138878e323, 0x0), (0xc1c58f2710f1c6460c1, 0x0), (0xc1c4e21e38c8c18204a, 0x0), (0xf7870930713887e4323, 0x0), (0xf7870930713886e4323, 0x0), (0xf7870931f938878e323, 0x0), (0xf787092bc138878e323, 0x0), (0xfce709307138878e323, 0x0), (0xe1260e2ca138878e323, 0x0), (0xe1260e27112f478e323, 0x0), (0xe1260e2710f1c646038, 0x0), (0xe1260e2710f1c64604a, 0x0), (0xf787093071388784323, 0x0), (0xf787093071388646221, 0x0), (0xf787093070f1c6461c7, 0x0), (0xf78709304138878e323, 0x0)] : List MemoNode).getD (i - 736) (0, 0)
def nodes5_768 (i : Nat) : MemoNode := ([(0xf787092710f1c64616d, 0x0), (0xf78703307138878e323, 0x0), (0xf7860e2710f1c6460e2, 0x0), (0xe1260e2c7938878e323, 0x0), (0xf7870930713887e6323, 0x0), (0xf7870930713886e2323, 0x0), (0xf78709320138878e323, 0x0), (0xf787092bb938878e323, 0x0), (0xf7873b307138878e323, 0x0), (0xf7860e2c3938878e323, 0x0), (0xf787093070fd064619c, 0x51), (0xf787092270fd078e323, 0x0), (0xf7860e2470fd078e323, 0x0), (0xe1260e25e8fd078e323, 0x0), (0xf7873d307138878e323, 0x0), (0xf7860e2b0138878e323, 0x0), (0xfd2709307138878e323, 0x0), (0xe1260e2b0938878e323, 0x0), (0xf78709322113878e323, 0x0), (0xf787093220f1c6461b4, 0x0), (0xf78644271123878e323, 0x0), (0xf786442710f1c6460a7, 0x0), (0xe1264427112f478e323, 0x0), (0xe126442710f1c646038, 0x0), (0xf7873f322138878e323, 0x0), (0xf786442ac938878e323, 0x0), (0xfd6709322138878e323, 0x0), (0xe126442ae938878e323, 0x0), (0xf787093220f1c4b4192, 0x7d), (0xf786442470f1c646192, 0x0), (0xe1264425e8f1c646192, 0x0), (0xf787093220f1c6461ac, 0x7e)] : List MemoNode).getD (i - 768) (0, 0)
def nodes5_800 (i : Nat) : MemoNode := ([(0xf7871c307138878e323, 0x0), (0xf786dc307138878e323, 0x0), (0xf9e709307138878e323, 0x0), (0xe126dd307138878e323, 0x0), (0xf787092270f1c6460ed, 0x7e), (0xf78552271123878e323, 0x7f), (0xf785522710f1c6460a7, 0x0), (0xe1255227112f478e323, 0x7f), (0xe125522710f1c646038, 0x0), (0xf7873f2a9138878e323, 0x0), (0xf785592a9138878e323, 0x80), (0xfd67092a9138878e323, 0x0), (0xe1255d2a9138878e323, 0x81), (0xf787092a90f1c4b4192, 0x82), (0xf785522470f1c646192, 0x81), (0xe1255225e8f1c646192, 0x80), (0xf78709321138878e323, 0x0), (0xf787092aa138878e323, 0x0), (0xfd4709307138878e323, 0x0), (0xe1260e2af938878e323, 0x0), (0xf7873f271113878e323, 0x0), (0xf7873f2710f1c646129, 0x0), (0xf7873f307123878e323, 0x0), (0xf7873f3070f1c6461bf, 0x0), (0xe7e60e27112f478e323, 0x0), (0xe7e60e2710f1c646038, 0x0), (0xfd673f307138878e323, 0x0), (0xe7e60e2ae938878e323, 0x0), (0xf7873f3070f1c4b4192, 0x83), (0xf7873f2270f1c646192, 0x0), (0xe7e60e25e8f1c646192, 0x0), (0xf7873f3070f1c6461ba, 0x84)] : List MemoNode).getD (i - 800) (0, 0)
def nodes5_832 (i : Nat) : MemoNode := ([(0xf78709310938878e323, 0x0), (0xf787092f3138878e323, 0x0), (0xf7c709307138878e323, 0x0), (0xf5a709307138878e323, 0x0), (0xf7860e2470f1c646071, 0x84), (0xf78559271113878e323, 0x85), (0xf785592710f1c646129, 0x0), (0xc1c55927112f478e323, 0x85), (0xc1c5592710f1c646038, 0x0), (0xfd660e2ac938878e323, 0x0), (0xc1c55d2ac938878e323, 0x86), (0xf7860e2ac8f1c4b4192, 0x87), (0xf785592270f1c646192, 0x86), (0xc1c55925e8f1c646192, 0x80), (0xf78709321938878e323, 0x0), (0xf787092a9938878e323, 0x0), (0xf7873e307138878e323, 0x0), (0xf7860e2ad138878e323, 0x0), (0xfd6709271113878e323, 0x0), (0xfd67092710f1c646129, 0x0), (0xfd660e271123878e323, 0x0), (0xfd660e2710f1c6460a7, 0x0), (0xfd670930712f478e323, 0x0), (0xfd67093070f1c6461c7, 0x0), (0xfd67093070f1c4b4192, 0x88), (0xfd67092270f1c646192, 0x0), (0xfd660e2470f1c646192, 0x0), (0xfd67093070f1c6461c5, 0x89), (0xf78709308138878e323, 0x0), (0xf78709303938878e323, 0x0), (0xf7870b307138878e323, 0x0), (0xf78702307138878e323, 0x0)] : List MemoNode).getD (i - 832) (0, 0)
def nodes5_864 (i : Nat) : MemoNode := ([(0xe1260e25e8f1c646009, 0x89), (0xe1255d271113878e323, 0x8a), (0xe1255d2710f1c646129, 0x0), (0xc1c55d271123878e323, 0x8a), (0xc1c55d2710f1c6460a7, 0x0), (0xe1260e2ae8f1c4b4192, 0x8b), (0xe1255d2270f1c646192, 0x86), (0xc1c55d2470f1c646192, 0x81), (0xf787093070f1c53c192, 0x116088043820c10407d), (0xf787093070f1c53c25a, 0x0), (0xf787092270f1c4b4192, 0x68), (0xf787091e38968324129, 0x69), (0xf7860e2470f1c4b4192, 0x6a), (0xf7860e1e389683240a7, 0x6b), (0xe1260e25e8f1c4b4192, 0x6c), (0xe1260e1e38968324038, 0x6d), (0xf787093070f1c68c192, 0x55), (0xf787092990f1c646192, 0x0), (0xf7860e2a00f1c646192, 0x0), (0xe1260e2a38f1c646192, 0x0), (0xf787092bc8f1c646192, 0x57), (0xf787092bc913878e323, 0x0), (0xf7848e2270f1c646192, 0x8a), (0xf7844e1e38c8c3240a7, 0x0), (0xe124bd2270f1c646192, 0x85), (0xe1244e1e38c8c324038, 0x0), (0xf7848e1e38c8c324129, 0x0), (0xe124bd1e38c8c324129, 0x0), (0xf787093070f1c690192, 0x0), (0xf7860e28d0f1c646192, 0x0), (0xe1260e2908f1c646192, 0x0), (0xf7860e2c40f1c646192, 0x58)] : List MemoNode).getD (i - 864) (0, 0)
def nodes5_896 (i : Nat) : MemoNode := ([(0xf7860e2c4123878e323, 0x0), (0xc1c4bd2470f1c646192, 0x7f), (0xc1c48e1e38c8c324038, 0x0), (0xc1c4bd1e38c8c3240a7, 0x0), (0xf787093070f1c694192, 0x0), (0xf787092340f1c646192, 0x0), (0xe1260e2810f1c646192, 0x0), (0xe1260e2c80f1c646192, 0x59), (0xe1260e2c812f478e323, 0x0), (0xf787093070f1c698192, 0x0), (0xf7870922d0f1c646192, 0x0), (0xf7860e24d8f1c646192, 0x0), (0xf7870934a938878e323, 0x0), (0xf787092710f1c6462ba, 0x0), (0xf7877e307138878e323, 0x0), (0xf7860e2710f1c6462bb, 0x0), (0x1034709307138878e323, 0x0), (0xe1260e2710f1c6462bc, 0x0), (0xf787093070c8c5c81fd, 0x0), (0xf7870930713887bc323, 0x0), (0xf78709307138872a323, 0x0), (0xf78722307138878e323, 0x0), (0xf786b8307138878e323, 0x0), (0xfa8709307138878e323, 0x0), (0xe126ba307138878e323, 0x0), (0xf78796307138878e323, 0x0), (0xf7860e2710f1c646262, 0x0), (0x1052709307138878e323, 0x0), (0xe1260e2710f1c646263, 0x0), (0xf7870930713887a4323, 0x0), (0xf78709307138875a323, 0x0), (0xf78709313938878e323, 0x0)] : List MemoNode).getD (i - 896) (0, 0)
def nodes5_928 (i : Nat) : MemoNode := ([(0xf787092ee938878e323, 0x0), (0xf86709307138878e323, 0x0), (0xf2e709307138878e323, 0x0), (0xf7870935c938878e323, 0x0), (0xf787092710f1c646255, 0x0), (0x1054709307138878e323, 0x0), (0xe1260e2710f1c64625e, 0x0), (0xf787093071388790323, 0x0), (0xf78709307138877e323, 0x0), (0xf7870930a938878e323, 0x0), (0xf787092ff938878e323, 0x0), (0xf78710307138878e323, 0x0), (0xf786fa307138878e323, 0x0), (0xf7870935d938878e323, 0x0), (0xf787092710f1c646253, 0x0), (0xf78798307138878e323, 0x0), (0xf7860e2710f1c646258, 0x0), (0xf787093070f1c5f025a, 0x0), (0xf787093070f1c5c625a, 0x0), (0xf7870935a938878e2fe, 0x8c), (0xf787092710f1c4d2105, 0x8c), (0xf7870927110b86f6323, 0x0), (0xf787092c1913878e323, 0x0), (0xf7860e2bf938878e323, 0x0), (0xf7860e2710f1c6460be, 0x0), (0xe1260e2c0938878e323, 0x0), (0xe1260e2710f1c646047, 0x0), (0xf7860e2710f1c64625f, 0x0), (0xf7860e2710f1c64607d, 0x0), (0xe1260e2710f1c646260, 0x0), (0xe1260e2710f1c646014, 0x0), (0xf787092270f1c646261, 0x0)] : List MemoNode).getD (i - 928) (0, 0)
def nodes5_960 (i : Nat) : MemoNode := ([(0xf787842710f1c646269, 0x0), (0x103e7092710f1c646269, 0x0), (0xf787092710f1c646273, 0x0), (0xf7860e2710f1c646299, 0x0), (0x103c709307138878e323, 0x0), (0xe1260e2710f1c64629d, 0x0), (0xf7878435a938878e323, 0x48023c11c08d), (0xf787842710f1c6f6323, 0x0), (0xf787842710f1c64610f, 0x24c124091), (0xf78784271113878e323, 0x0), (0xf787842710f1c646129, 0x94), (0xf7860e27112bc78e323, 0x12a094), (0xf0860e27112f478e323, 0x95), (0xf0860e2710f1c646038, 0x0), (0xf787842ec938878e323, 0x0), (0xf787842710f1c646152, 0x96), (0xf787842f4938878e323, 0x0), (0xf787842710f1c646163, 0x97), (0x103e784307138878e323, 0x0), (0xf0860e2710f1c64629c, 0x0), (0xf7878435a938878e2fe, 0x98), (0xf787842de938878e323, 0x0), (0xf787092ec938878e323, 0x0), (0xf78784307138878e323, 0x0), (0xf8c709307138878e323, 0x0), (0xeea709307138878e323, 0x0), (0xf7860e2710f1c6462e8, 0x0), (0xf784e22270f1c646299, 0x0), (0xf784e21e38c8c532129, 0x0), (0xc1c4e225e8f1c646299, 0x0), (0xc1c4e21e38c8c532038, 0x0), (0x103e60e2710f1c646299, 0x0)] : List MemoNode).getD (i - 960) (0, 0)
def nodes5_992 (i : Nat) : MemoNode := ([(0xc1c4e21e38c8c538299, 0x0), (0xf786b52710f1c5fc299, 0x99), (0xf787092710f1c64626e, 0x0), (0xf78783307138878e323, 0x0), (0xf7860e2710f1c64629a, 0x0), (0xe1260e2710f1c64629c, 0x0), (0x103e70935a938878e323, 0x4e827013609a), (0x103e7092710f1c6f6323, 0x0), (0x103e7092710f1c64610f, 0x28013e09e), (0x103e709271113878e323, 0x0), (0x103e7092710f1c646129, 0xa1), (0x103e60e271123878e323, 0xa2), (0x103e60e2710f1c6460a7, 0x0), (0xe1260e271134878e323, 0x1440a1), (0x103e7092de938878e323, 0x0), (0x103e7092710f1c646152, 0xa3), (0x103e7092fe138878e323, 0x0), (0x103e7092710f1c646163, 0xa4), (0x103e70935a938878e2fe, 0xa5), (0x103e7092f4938878e323, 0x0), (0xf787092fe138878e323, 0x0), (0xf78713307138878e323, 0x0), (0xf786f4307138878e323, 0x0), (0x103e709307138878e323, 0x0), (0xe1260e2710f1c6462e7, 0x0), (0xe124e22270f1c64629c, 0x0), (0xe124e21e38c8c538129, 0x0), (0xc1c4e22470f1c64629c, 0x0), (0xc1c4e21e38c8c5380a7, 0x0), (0xe126b52710f1c5fc29c, 0xa6), (0x7bc384938878e295, 0x5702b41580ab05502a41500a7), (0xf787092710f1c5fc295, 0x530294132098)] : List MemoNode).getD (i - 992) (0, 0)
def nodes5_1024 (i : Nat) : MemoNode := ([(0xf7870935a938878e295, 0x5b02d41680b305902c41600af), (0xf7870935a93887242fe, 0x16e0af), (0xf7870935a93885fc211, 0xb0), (0xf7870935a920c78e2fe, 0x16e0b1), (0xf7870935a8f1c5fc1b4, 0xb2), (0xf786b5271123878e2fe, 0xab), (0xf786b52710f1c5fc0a7, 0xac), (0xe126b527112f478e2fe, 0xad), (0xe126b52710f1c5fc038, 0xae), (0xf786b534e138878e2fe, 0xb3), (0xf786b52710f1c5fc0d1, 0xb4), (0xe126b5355138878e2fe, 0xb5), (0xe126b52710f1c5fc057, 0xb6), (0xf787092710f1c646295, 0x0), (0xf787092710e486462fe, 0x13408d), (0xf787092418f1c6462fe, 0x13608e), (0xf7869c2710f1c6462fe, 0x13808f), (0xe126aa2710f1c6462fe, 0x13a090), (0xf78709307138878e295, 0x0), (0xf7870927110b478e2fe, 0x0), (0xf787092710f1c66a323, 0x0), (0xf7870923b0f1c6462fe, 0x13c091), (0xf7866d2710f1c6462fe, 0x13e092), (0xe126762710f1c6462fe, 0x140093), (0xf787092bf138878e2fe, 0x0), (0xf7860e2c0138878e323, 0x0), (0xf7860e2710f1c646303, 0x0), (0xe1260e2c1138878e323, 0x0), (0xe1260e2710f1c646300, 0x0), (0xf78709352138878e2fe, 0x0), (0xf787092710f1c676323, 0x0), (0xe126342710f1c6462fe, 0x146096)] : List MemoNode).getD (i - 1024) (0, 0)
def nodes5_1056 (i : Nat) : MemoNode := ([(0xf78709358138878e2fe, 0x0), (0xf787092710f1c67c323, 0x0), (0xf785c52710f1c6462fe, 0x148097), (0xf787092710e48646105, 0x0), (0xf787092418f1c646105, 0x0), (0xf7869c2710f1c646105, 0x0), (0xe126aa2710f1c646105, 0x0), (0xf7870935a938878e308, 0xb8), (0xf787093641388724323, 0x0), (0xf78709364120c78e323, 0xb8), (0xf786c834e138878e323, 0x0), (0xe126c8355138878e323, 0x0), (0xf787092710f1c72c323, 0x0), (0xf7876135a938878e323, 0x5e02ec1740b9), (0x100c70935a938878e323, 0x6002fc17c0bd), (0xf787092710e4864620a, 0x17a0b9), (0xf787092418f1c64620a, 0x17c0ba), (0xf7869c2710f1c64620a, 0x17e0bb), (0xe126aa2710f1c64620a, 0x1800bc), (0xf787092711138724323, 0x0), (0xf787092710e48646129, 0x0), (0xf7860e2711238724323, 0x0), (0xf7860e2710e486460a7, 0x0), (0xe1260e27112f4724323, 0x0), (0xe1260e2710e48646038, 0x0), (0xf787b53849388724323, 0x0), (0xf787092710e486460c7, 0xc1), (0x10707bc3849388724323, 0x0), (0xf787092710e48646050, 0xc2), (0xf78709307120c724323, 0xb7), (0xf787093070e486461b4, 0x0), (0xf7869c3071388724323, 0x0)] : List MemoNode).getD (i - 1056) (0, 0)
def nodes5_1088 (i : Nat) : MemoNode := ([(0xf7860e2710e486460d1, 0x0), (0xe126aa3071388724323, 0x0), (0xe1260e2710e48646057, 0x0), (0xf787092711138646211, 0x0), (0xf787092710c8c422129, 0x0), (0xf7860e2711238646211, 0x0), (0xf7860e2710c8c4220a7, 0x0), (0xe1260e27112f4646211, 0x0), (0xe1260e2710c8c422038, 0x0), (0xf78709307120c646211, 0x0), (0xf787093070c8c4221b4, 0x0), (0xf7869c3071388646211, 0x0), (0xf7860e2710c8c4220d1, 0x0), (0xe126aa3071388646211, 0x0), (0xe1260e2710c8c422057, 0x0), (0xf787092270f1c6461b4, 0x0), (0xf7869c271113878e323, 0x0), (0xf784e22270f1c6460d1, 0x0), (0xe126aa271113878e323, 0x0), (0xe124e22270f1c646057, 0x0), (0xf7870935a938878e305, 0xc3), (0xf787092418f1c646129, 0xc3), (0xf787091e38c8c368129, 0x0), (0xf7869c2710f1c646129, 0x0), (0xf784e21e38c8c2520d1, 0x0), (0xe126aa2710f1c646129, 0x0), (0xe124e21e38c8c252057, 0x0), (0xf787092418f1c646102, 0xc3), (0xf7860e24191f078e323, 0x0), (0xf7860e2418f1c6460a2, 0x0), (0xe1260e24191fc78e323, 0x0), (0xe1260e2418f1c646033, 0x0)] : List MemoNode).getD (i - 1088) (0, 0)
def nodes5_1120 (i : Nat) : MemoNode := ([(0xf787b5384920c78e323, 0x0), (0xf787092418f1c6460c7, 0xc4), (0x10707bc384920c78e323, 0x0), (0xf787092418f1c646050, 0xc5), (0xf7860e27111f078e323, 0x0), (0xf7860e2710f1c6460a2, 0x0), (0xe1260e27111fc78e323, 0x0), (0xe1260e2710f1c646033, 0x0), (0xf7860e247120c78e323, 0x0), (0xf7860e2418f1c6460a7, 0x0), (0xe1260e25e920c78e323, 0x0), (0xe1260e2418f1c646038, 0x0), (0xf7869c307120c78e323, 0x0), (0xf7860e2418f1c6460d1, 0x0), (0xe126aa307120c78e323, 0x0), (0xe1260e2418f1c646057, 0x0), (0xf787493070f1c6461b4, 0x0), (0xf7860e2838f1c6461b4, 0x0), (0xfea7093070f1c6461b4, 0x0), (0xe1260e2848f1c6461b4, 0x0), (0xf78749307138878e323, 0x0), (0xf7860e283938878e323, 0x0), (0xfea709307138878e323, 0x0), (0xe1260e284938878e323, 0x0), (0xf7860e2470f1c6461b4, 0x0), (0xf7860e1e38c8c3680a7, 0x0), (0xe1260e25e8f1c6461b4, 0x0), (0xe1260e1e38c8c368038, 0x0), (0xf7869c3070f1c6461b4, 0x0), (0xf7860e1e38c8c3680d1, 0x0), (0xe126aa3070f1c6461b4, 0x0), (0xe1260e1e38c8c368057, 0x0)] : List MemoNode).getD (i - 1120) (0, 0)
def nodes5_1152 (i : Nat) : MemoNode := ([(0xf7860e2710f1c6461b6, 0x0), (0xd5460e271123878e323, 0x0), (0xc1c4e22470f1c646057, 0x0), (0xf786a0307138878e323, 0x0), (0xd5460e2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e057, 0x0), (0xe1260e2710f1c6461b5, 0x0), (0xd3860e27112f478e323, 0x0), (0xc1c4e225e8f1c6460d1, 0x0), (0xe126ad307138878e323, 0x0), (0xd3860e2710f1c646038, 0x0), (0xc1c4e21e38c8c1a2038, 0x0), (0xf7870935a938878e317, 0x0), (0xf787b534e138878e323, 0x0), (0xf78709353138878e323, 0x0), (0xf6a709355138878e323, 0x0), (0xf7870934f938878e323, 0x0), (0xf9a70935a938878e323, 0x6383181880c1), (0xf7869c2710f1c6460c7, 0xc6), (0xe126aa2710f1c6460c7, 0xc7), (0xf7870935a938878e321, 0x0), (0x10707bc34e138878e323, 0x0), (0x1070709355138878e323, 0x0), (0xf78709358938878e323, 0x0), (0xf78709356138878e323, 0x0), (0xf7871a35a938878e323, 0x64832018a0c2), (0xf7869c2710f1c646050, 0xc8), (0xe126aa2710f1c646050, 0xc9), (0xf7860e2710f1c6460fa, 0x0), (0xf786a634e138878e323, 0x0), (0xf7860e2710f1c6460d1, 0x0), (0xd5469c307138878e323, 0x0)] : List MemoNode).getD (i - 1152) (0, 0)
def nodes5_1184 (i : Nat) : MemoNode := ([(0xd3860e2710f1c646057, 0x0), (0xf787093071388764323, 0x0), (0xf78709307138864621d, 0x0), (0xf7870930712f078e323, 0x0), (0xf787093070f1c6461c4, 0x0), (0xf787092710f1c64615c, 0x0), (0xf6e709307138878e323, 0x0), (0xe1260e2710f1c64606b, 0x0), (0xf7860e271127078e323, 0x0), (0xf7869c307138878e323, 0x0), (0xd5460e2710f1c6460d1, 0x0), (0xc1c4e21e38c8c1a2057, 0x0), (0xf7870930713887be323, 0x0), (0xf787093071388728323, 0x0), (0xf78709307142078e323, 0x0), (0xf78709307121478e323, 0x0), (0xfaa709307138878e323, 0x0), (0xe126b6307138878e323, 0x0), (0xe1260e2710f1c6460f8, 0x0), (0xe126b1355138878e323, 0x0), (0xe1260e2710f1c646057, 0x0), (0xf787093071388788323, 0x0), (0xf787093071388646223, 0x0), (0xf78709307137478e323, 0x0), (0xf787093070f1c6461cb, 0x0), (0xf787092710f1c646169, 0x0), (0xf78707307138878e323, 0x0), (0xf7860e2710f1c6460e5, 0x0), (0xe1260e271130878e323, 0x0), (0xe126aa307138878e323, 0x0), (0xf7870930713887c0323, 0x0), (0xf787093071388726323, 0x0)] : List MemoNode).getD (i - 1184) (0, 0)
def nodes5_1216 (i : Nat) : MemoNode := ([(0xf78709307142878e323, 0x0), (0xf78709307121078e323, 0x0), (0xf78723307138878e323, 0x0), (0xf7869e307138878e323, 0x0), (0xf787092710f8c64610f, 0x52), (0xf7860e2710f8478e323, 0x0), (0xf7860e2710f1c646096, 0x0), (0xe1260e2710f8878e323, 0x0), (0xe1260e2710f1c646028, 0x0), (0xf787092870f1c646129, 0x7e), (0xf7860e286138878e323, 0x0), (0xf7860e2710f1c6460b3, 0x0), (0xe1260e286938878e323, 0x0), (0xe1260e2710f1c64603c, 0x0), (0xf7870923c8f1c646129, 0x0), (0xfae709307138878e323, 0x0), (0xe1268b307138878e323, 0x0), (0xf787272710f1c646152, 0xca), (0xe4a709307138878e323, 0x0), (0xe1260e2710f1c64605f, 0x0), (0xf785bd2710f1c64606d, 0xca), (0xf78726307138878e323, 0x0), (0xf78687307138878e323, 0x0), (0xfb07092710f1c646163, 0xcb), (0xf786e8307138878e323, 0x0), (0xf7860e2710f1c6460d9, 0x0), (0xe125e92710f1c646005, 0xcb), (0xf787092710f1c52a105, 0x0), (0xf787092710f1c52a269, 0x0), (0xf784e22470f1c4d2105, 0xab), (0xf784e21e389a420a0a7, 0xac), (0xe124e225e8f1c4d2105, 0xad)] : List MemoNode).getD (i - 1216) (0, 0)
def nodes5_1248 (i : Nat) : MemoNode := ([(0xe124e21e389a420a038, 0xae), (0xf787092710f1c66c105, 0x0), (0xf7870923b0f1c646105, 0x0), (0xf7866d2710f1c646105, 0x0), (0xe126762710f1c646105, 0x0), (0xf787092710f1c672105, 0x0), (0xf787092710f1c678105, 0x0), (0xe126342710f1c646105, 0x0), (0xf787092710f1c67e105, 0x0), (0xf785c52710f1c646105, 0x0), (0xf7870930715c478e323, 0x0), (0xf787093070f1c6462b1, 0x0), (0xf7877c307138878e323, 0x0), (0xf7860e2710f1c6462c5, 0x0), (0x1030709307138878e323, 0x0), (0xe1260e2710f1c6462c6, 0x0), (0xf787092710c8c5c220a, 0x0), (0xf787092ab913878e323, 0x0), (0xf7860e2ab923878e323, 0x0), (0xe1260e2ab92f478e323, 0x0), (0xf7860e2aa938878e323, 0x0), (0xf7860e2710f1c6460ba, 0x0), (0xe1260e2ab138878e323, 0x0), (0xe1260e2710f1c646043, 0x0), (0xf787092270f1c6462f5, 0x0), (0xf7860e2470f1c6462f5, 0x0), (0xe1260e25e8f1c6462f5, 0x0), (0xf787b52710f1c646265, 0xcc), (0xf7870930713887a6323, 0x0), (0xf787093071388758323, 0x0), (0xf7870930713cc78e323, 0x0), (0xf7870930712d878e323, 0x0)] : List MemoNode).getD (i - 1248) (0, 0)
def nodes5_1280 (i : Nat) : MemoNode := ([(0xf88709307138878e323, 0x0), (0xf28709307138878e323, 0x0), (0x1050709307138878e323, 0x0), (0xe1260e2710f1c646275, 0x0), (0xf784e21e38ce86460c7, 0xcc), (0x10707092710f1c646268, 0xcd), (0xf787093071388792323, 0x0), (0xf78709307138877c323, 0x0), (0xf78709307139878e323, 0x0), (0xf78709307135c78e323, 0x0), (0xf78711307138878e323, 0x0), (0xf786f9307138878e323, 0x0), (0xf78795307138878e323, 0x0), (0xf7860e2710f1c646267, 0x0), (0xe124e21e38cf4646050, 0xcd), (0xf787092710f1c5c0269, 0x0), (0xf787612710f1c646269, 0x0), (0x100c7092710f1c646269, 0x0), (0xf787092710f1c4d2197, 0x0), (0xf787092710f1c620269, 0x0), (0xf9a7092710f1c646269, 0x0), (0xf787092710f1c634269, 0x0), (0xf7871a2710f1c646269, 0x0), (0xf78793307138878e30c, 0xce), (0xf7860e2710f1c4f4088, 0xce), (0xf7860e27110d4736323, 0x0), (0xf7860e2c7123878e323, 0x0), (0xf787092b9938878e323, 0x0), (0xf787092710f1c646149, 0x0), (0xe1260e2c6138878e323, 0x0), (0xe1260e2710f1c646049, 0x0), (0xf787092710f1c646254, 0x0)] : List MemoNode).getD (i - 1280) (0, 0)
def nodes5_1312 (i : Nat) : MemoNode := ([(0xf787092710f1c6460f9, 0x0), (0xe1260e2710f1c64625c, 0x0), (0xe1260e2710f1c646013, 0x0), (0xf7860e2470f1c64625d, 0x0), (0xf78793353138878e323, 0x68834019e08f), (0xf786a62710f1c64627a, 0x0), (0xf786a62710f1c736323, 0x0), (0xf786a62710f1c646090, 0x34c1a40bb), (0xf7870927111f878e323, 0x1aa0d4), (0xf786a6271123878e323, 0x0), (0xf786a62710f1c6460a7, 0xd4), (0xe126a627112f478e323, 0xd5), (0xe126a62710f1c646038, 0x0), (0xf786a62710f1c6460c7, 0xd6), (0xf786e4353138878e323, 0x0), (0xf786a62710f1c6460d8, 0xc8), (0x1046709353138878e323, 0x0), (0xe126a62710f1c646290, 0x0), (0xf78793353138878e30c, 0xd7), (0xf786a62de938878e323, 0x0), (0xf787092710f1c6462f3, 0x0), (0xf784e22470f1c646273, 0x0), (0xf784e21e38c8c4e60a7, 0x0), (0xe124e225e8f1c646273, 0x0), (0xe124e21e38c8c4e6038, 0x0), (0x10467092710f1c646273, 0x0), (0xe124e21e38c8c520273, 0x0), (0xf787932710f1c618273, 0xd8), (0x104660e2710f1c64627a, 0x0), (0xf78709352938878e323, 0x0), (0xf787092710f1c646274, 0x0), (0xf7860e2710f1c64627f, 0x0)] : List MemoNode).getD (i - 1312) (0, 0)
def nodes5_1344 (i : Nat) : MemoNode := ([(0xe1260e2710f1c646290, 0x0), (0x1046793307138878e323, 0x6e036c1b40d9), (0x104660e2710f1c736323, 0x0), (0x104660e2710f1c646090, 0x37c1bc0dd), (0x1046709271113878e323, 0xe0), (0x10467092710f1c646129, 0x0), (0x104660e271123878e323, 0x0), (0x104660e2710f1c6460a7, 0xe1), (0xe1260e271134c78e323, 0x1c20e0), (0x104660e2de938878e323, 0x0), (0x104660e2710f1c6460c7, 0xe2), (0x10466f7307138878e323, 0x0), (0x104660e2710f1c6460d8, 0xe3), (0x1046793307138878e30c, 0xe4), (0x10466e4307138878e323, 0x0), (0xf786f7307138878e323, 0x0), (0xf7870930c138878e323, 0x0), (0xf787092fc938878e323, 0x0), (0x1046709307138878e323, 0x0), (0xe1260e2710f1c6462ea, 0x0), (0xe124e22270f1c646290, 0x0), (0xe124e21e38c8c520129, 0x0), (0xc1c4e22470f1c646290, 0x0), (0xc1c4e21e38c8c5200a7, 0x0), (0xf2660e2710f1c618290, 0xe5), (0x7bc307138878e28e, 0x7683b01d60ea07483a01ce0e6), (0xf7860e2710f1c61828e, 0x7283901b00d7), (0xf78793307138878e28e, 0x7a83d01e60f207883c01de0ee), (0xf78793307138875430c, 0x1ec0ee), (0xf787933071388618219, 0xef), (0xf78793271113878e30c, 0xea), (0xf787932710f1c618129, 0xeb)] : List MemoNode).getD (i - 1344) (0, 0)
def nodes5_1376 (i : Nat) : MemoNode := ([(0xf7879330712d078e30c, 0x1ec0f0), (0xf787933070f1c6181bf, 0xf1), (0xf2660e27112f478e30c, 0xec), (0xf2660e2710f1c618038, 0xed), (0xf787932ec938878e30c, 0xf2), (0xf787932710f1c61815c, 0xf3), (0xf26788307138878e30c, 0xf4), (0xf2660e2710f1c618064, 0xf5), (0xf7860e2710f1c64628e, 0x0), (0xf7860e2710ea864630c, 0x1b20cf), (0xf7860e25a0f1c64630c, 0x1b40d0), (0xf785d92710f1c64630c, 0x1b608f), (0xf1060e2710f1c64630c, 0x1b80d1), (0xf78709307138878e28e, 0x0), (0xf7860e27110d078e30c, 0x0), (0xf7860e2710f1c656323, 0x0), (0xf7860e2548f1c64630c, 0x1ba0d2), (0xf785d02710f1c64630c, 0x1bc0bb), (0xec660e2710f1c64630c, 0x1be0d3), (0xf787092bd938878e323, 0x0), (0xf787092710f1c66e323, 0x0), (0xf7860e2c5938878e30c, 0x0), (0xe1260e2c6938878e323, 0x0), (0xe1260e2710f1c64630e, 0x0), (0xf786a4307138878e30c, 0x0), (0xf7860e2710f1c65e323, 0x0), (0xe5e60e2710f1c64630c, 0x1c40d6), (0xf7878e307138878e30c, 0x0), (0xf7860e2710f1c664323, 0x0), (0xf785c12710f1c64630c, 0x1c60c8), (0xf7860e2710ea8646088, 0x0), (0xf7860e25a0f1c646088, 0x0)] : List MemoNode).getD (i - 1376) (0, 0)
def nodes5_1408 (i : Nat) : MemoNode := ([(0xf785d92710f1c646088, 0x0), (0xf1060e2710f1c646088, 0x0), (0xf78793307138878e314, 0xf7), (0xf787a13071388754323, 0x0), (0xf787a130712d078e323, 0xf7), (0xf787a12ec938878e323, 0x0), (0xf42788307138878e323, 0x0), (0xf7879333a138878e323, 0x7d03e41f0092), (0xf7860e2710f1c75c323, 0x0), (0x1010793307138878e323, 0x7f03f41f80fb), (0xf7860e2710ea8646215, 0x1f60f8), (0xf7860e25a0f1c646215, 0x1f80f9), (0xf785d92710f1c646215, 0x1fa092), (0xf1060e2710f1c646215, 0x1fc0fa), (0xf787092711138754323, 0x0), (0xf787092710ea8646129, 0x0), (0xf7860e2711238754323, 0x0), (0xf7860e2710ea86460a7, 0x0), (0xe1260e27112f4754323, 0x0), (0xe1260e2710ea8646038, 0x0), (0xf787b53071388754323, 0x0), (0xf7860e2710ea8646152, 0xff), (0x10787bc3071388754323, 0x0), (0xf7860e2710ea864605e, 0x100), (0xf7870930712d0754323, 0xf6), (0xf787093070ea86461bf, 0x0), (0xf787092ec9388754323, 0x0), (0xf787092710ea864615c, 0x0), (0xf107093071388754323, 0x0), (0xe1260e2710ea8646064, 0x0), (0xf787092711138646219, 0x0), (0xf787092710c8c432129, 0x0)] : List MemoNode).getD (i - 1408) (0, 0)
def nodes5_1440 (i : Nat) : MemoNode := ([(0xf7860e2711238646219, 0x0), (0xf7860e2710c8c4320a7, 0x0), (0xe1260e27112f4646219, 0x0), (0xe1260e2710c8c432038, 0x0), (0xf7870930712d0646219, 0x0), (0xf787093070c8c4321bf, 0x0), (0xf787092ec9388646219, 0x0), (0xf787092710c8c43215c, 0x0), (0xf107093071388646219, 0x0), (0xe1260e2710c8c432064, 0x0), (0xf78709271112078e323, 0x0), (0xf787092710f1c6461df, 0x0), (0xf7870925a113878e323, 0x0), (0xf787092270f1c6461bf, 0x0), (0xf10709271113878e323, 0x0), (0xe124e22270f1c646064, 0x0), (0xf787092710f1c646124, 0x0), (0xf78709327138878e323, 0x0), (0xf7870925a0f1c646129, 0x0), (0xf787091e38c8c37e129, 0x0), (0xf107092710f1c646129, 0x0), (0xe124e21e38c8c252064, 0x0), (0xf7860e2470f1c6461bf, 0x0), (0xf785d9271123878e323, 0x0), (0xf784e22470f1c64615c, 0x0), (0xf1060e271123878e323, 0x0), (0xc1c4e22470f1c646064, 0x0), (0xf78793307138878e311, 0x101), (0xf7860e25a0f1c6460a7, 0x101), (0xf7860e1e38c8c37e0a7, 0x0), (0xf785d92710f1c6460a7, 0x0), (0xf784e21e38c8c2b80a7, 0x0)] : List MemoNode).getD (i - 1440) (0, 0)
def nodes5_1472 (i : Nat) : MemoNode := ([(0xf1060e2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e064, 0x0), (0xf7870925a112078e323, 0x0), (0xf7870925a0f1c646124, 0x0), (0xf7860e25a0f1c646085, 0x101), (0xe1260e25a12c078e323, 0x0), (0xe1260e25a0f1c646037, 0x0), (0xf787b530712d078e323, 0x0), (0xf7860e25a0f1c646152, 0x102), (0x10787bc30712d078e323, 0x0), (0xf7860e25a0f1c64605e, 0x103), (0xe1260e27112c078e323, 0x0), (0xe1260e2710f1c646037, 0x0), (0xe1260e25e92d078e323, 0x0), (0xe1260e25a0f1c646038, 0x0), (0xf787092ec92d078e323, 0x0), (0xf7870925a0f1c64615c, 0x0), (0xf1070930712d078e323, 0x0), (0xe1260e25a0f1c646064, 0x0), (0xf787093298f1c6461bf, 0x0), (0xf787092310f1c6461bf, 0x0), (0xff07093070f1c6461bf, 0x0), (0xe1260e27a0f1c6461bf, 0x0), (0xf78709329938878e323, 0x0), (0xf78709271118878e323, 0x0), (0xff0709307138878e323, 0x0), (0xe1260e27a138878e323, 0x0), (0xe1260e25e8f1c6461bf, 0x0), (0xe1260e1e38c8c37e038, 0x0), (0xf787092ec8f1c6461bf, 0x0), (0xf787091e38c8c37e15c, 0x0), (0xf107093070f1c6461bf, 0x0)] : List MemoNode).getD (i - 1472) (0, 0)
def nodes5_1504 (i : Nat) : MemoNode := ([(0xe1260e1e38c8c37e064, 0x0), (0xe1260e2710f1c6461c0, 0x0), (0xe125d927112f478e323, 0x0), (0xe124e225e8f1c64615c, 0x0), (0xf16709307138878e323, 0x0), (0xe125d92710f1c646038, 0x0), (0xe124e21e38c8c2b8038, 0x0), (0xf78793307138878e317, 0x0), (0xf787b52ec938878e323, 0x0), (0xf6a788307138878e323, 0x0), (0xf7860e2ee138878e323, 0x0), (0xfbe793307138878e323, 0x8284102040ff), (0xf785d92710f1c646152, 0x104), (0xf1060e2710f1c646152, 0x105), (0xf787092710f1c646138, 0x0), (0x10787bc2ec938878e323, 0x0), (0xf785d92710f1c64605e, 0x97), (0xf107092ec938878e323, 0x0), (0xe125d92710f1c646064, 0x0), (0xf78709271117078e323, 0x0), (0xf107092710f1c64615c, 0x0), (0xe124e21e38c8c2b8064, 0x0), (0xf78793307138878e322, 0x0), (0x1078788307138878e323, 0x0), (0xf7878f307138878e323, 0x0), (0xf7879330f938878e323, 0x83040c200097), (0xf78789307138878e323, 0x0), (0xf1060e2710f1c64605e, 0x106), (0xe1260e2710f1c64607c, 0x0), (0xf1e788307138878e323, 0x0), (0xe1260e2710f1c646064, 0x0), (0xf78709307138878c323, 0x0)] : List MemoNode).getD (i - 1504) (0, 0)
def nodes5_1536 (i : Nat) : MemoNode := ([(0xf787093071388646225, 0x0), (0xf78709307138078e323, 0x0), (0xf787093070f1c6461cd, 0x0), (0xf78709306138878e323, 0x0), (0xf787092710f1c646170, 0x0), (0xf7860e2710f1c6460de, 0x0), (0xe1260e27112f878e323, 0x0), (0xf10709307138878e323, 0x0), (0xf7870930713887a8323, 0x0), (0xf787093071388756323, 0x0), (0xf7870930713d478e323, 0x0), (0xf7870930712d478e323, 0x0), (0xf78709314138878e323, 0x0), (0xf787092ed138878e323, 0x0), (0xf7860e2710f58646090, 0x53), (0xf787092710f1c704323, 0x0), (0xf787092710f1c646115, 0x0), (0xe1260e2710f5478e323, 0x0), (0xe1260e2710f1c646026, 0x0), (0xf7860e27c0f1c6460a7, 0x84), (0xf78709271118c78e323, 0x0), (0xf787092710f1c646135, 0x0), (0xe1260e27b938878e323, 0x0), (0xe1260e2710f1c646039, 0x0), (0xf7860e2560f1c6460a7, 0x0), (0xf7862c2710f1c6460c7, 0xca), (0xe1262a307138878e323, 0x0), (0xe1260e2710f1c646051, 0x0), (0xf78709315938878e323, 0x0), (0xf787092ea938878e323, 0x0), (0xf787092f5938878e323, 0x0), (0xf787092710f1c646164, 0x0)] : List MemoNode).getD (i - 1536) (0, 0)
def nodes5_1568 (i : Nat) : MemoNode := ([(0xf8e60e2710f1c6460d8, 0x107), (0xdc860e2710f1c646001, 0x107), (0xf7860e2710f1c51c088, 0x0), (0xf7860e2710f1c51c27a, 0x0), (0xf784e22270f1c4f4088, 0xea), (0xf784e21e389e8252088, 0xeb), (0xc1c4e225e8f1c4f4088, 0xec), (0xc1c4e21e389e8110038, 0xed), (0xf7860e2710f1c658088, 0x0), (0xf7860e2548f1c646088, 0x0), (0xf785d02710f1c646088, 0x0), (0xec660e2710f1c646088, 0x0), (0xf7860e2710f1c65c088, 0x0), (0xf7860e2710f1c660088, 0x0), (0xe5e60e2710f1c646088, 0x0), (0xf7860e2710f1c666088, 0x0), (0xf785c12710f1c646088, 0x0), (0xf7870930715c078e323, 0x0), (0xf787093070f1c6462b3, 0x0), (0xf78709349938878e323, 0x0), (0xf787092710f1c6462c0, 0x0), (0x102e709307138878e323, 0x0), (0xe1260e2710f1c6462ca, 0x0), (0xf7860e2710c8c5bc215, 0x0), (0xf787092ae113878e323, 0x0), (0xf7860e2ae123878e323, 0x0), (0xe1260e2ae12f478e323, 0x0), (0xf787092a8138878e323, 0x0), (0xf787092710f1c646145, 0x0), (0xe1260e2ad938878e323, 0x0), (0xe1260e2710f1c646044, 0x0), (0xf787092270f1c6462f1, 0x0)] : List MemoNode).getD (i - 1568) (0, 0)
def nodes5_1600 (i : Nat) : MemoNode := ([(0xf7860e2470f1c6462f1, 0x0), (0xe1260e25e8f1c6462f1, 0x0), (0x1040709307138878e323, 0x0), (0xe1260e2710f1c64629b, 0x0), (0xf784e21e38c8c608152, 0xcc), (0x107860e2710f1c646279, 0x108), (0xf787093071388794323, 0x0), (0xf78709307138877a323, 0x0), (0xf78709307139c78e323, 0x0), (0xf78709307135878e323, 0x0), (0xf7870930b138878e323, 0x0), (0xf787092fe938878e323, 0x0), (0xf7870935b938878e323, 0x0), (0xf787092710f1c646266, 0x0), (0xc1c4e21e38cc464605e, 0x108), (0xf7860e2710f1c5ba27a, 0x0), (0xf786742710f1c64627a, 0x0), (0x101060e2710f1c64627a, 0x0), (0xf7860e2710f1c4f4195, 0x0), (0xf7860e2710f1c60427a, 0x0), (0xfbe60e2710f1c64627a, 0x0), (0xf7860e2710f1c63227a, 0x0), (0xf7861f2710f1c64627a, 0x0), (0x104e709307138878e318, 0x109), (0xe1260e2710f1c50801f, 0x109), (0xe1260e27110e4766323, 0x0), (0xe1260e2c912f478e323, 0x0), (0xf787092ba938878e323, 0x0), (0xf787092710f1c64614b, 0x0), (0xf7860e2c2938878e323, 0x0), (0xf7860e2710f1c6460c0, 0x0), (0xf787092710f1c646252, 0x0)] : List MemoNode).getD (i - 1600) (0, 0)
def nodes5_1632 (i : Nat) : MemoNode := ([(0xf787092710f1c6460f7, 0x0), (0xf7860e2710f1c646257, 0x0), (0xf7860e2710f1c64607b, 0x0), (0xe1260e25e8f1c64625b, 0x0), (0x104e709358938878e323, 0x86042c21409d), (0xe126b12710f1c646284, 0x0), (0xe126b12710f1c766323, 0x0), (0xe126b12710f1c646025, 0x43821a0c0), (0xf78709271120478e323, 0x22010f), (0xf786b1271123878e323, 0x10f), (0xf786b12710f1c6460a7, 0x0), (0xe126b127112f478e323, 0x0), (0xe126b12710f1c646038, 0x110), (0xe126b12710f1c646050, 0x111), (0xe126e4358938878e323, 0x0), (0xe126b12710f1c64605e, 0xc7), (0xf7878f358938878e323, 0x0), (0xf786b12710f1c64627f, 0x0), (0x104e709358938878e318, 0x112), (0xe126b12f4938878e323, 0x0), (0xf787092710f1c6462f4, 0x0), (0xf784e22470f1c64626e, 0x0), (0xf784e21e38c8c4dc0a7, 0x0), (0xe124e225e8f1c64626e, 0x0), (0xe124e21e38c8c4dc038, 0x0), (0xf7878f2710f1c64626e, 0x0), (0xf784e21e38c8c4fe26e, 0x0), (0x104e7092710f1c63026e, 0x113), (0x104e78f307138878e323, 0x8b04542280dc), (0xf1e60e2710f1c646284, 0x0), (0xf1e60e2710f1c766323, 0x0), (0xf1e60e2710f1c646025, 0x46022e0fe)] : List MemoNode).getD (i - 1632) (0, 0)
def nodes5_1664 (i : Nat) : MemoNode := ([(0xf7878f271113878e323, 0x119), (0xf7878f2710f1c646129, 0x0), (0xf7860e27112c878e323, 0x234119), (0xf1e60e27112f478e323, 0x0), (0xf1e60e2710f1c646038, 0x11a), (0xf1e60e2f4938878e323, 0x0), (0xf1e60e2710f1c646050, 0x105), (0xf1e60e2710f1c64605e, 0x11b), (0x104e78f307138878e318, 0x11c), (0xf1e6e4307138878e323, 0x0), (0xf7860e2710f1c6462f0, 0x0), (0xf784e22270f1c64627f, 0x0), (0xf784e21e38c8c4fe129, 0x0), (0xc1c4e225e8f1c64627f, 0x0), (0xc1c4e21e38c8c4fe038, 0x0), (0x104e60e2710f1c63027f, 0x11d), (0x709307138878e28a, 0x928490246122090848023e11e), (0xe1260e2710f1c63028a, 0x8e8470226112), (0x104e709307138878e28a, 0x9684b025612a09484a024e126), (0x104e7093071388778318, 0x25c126), (0x104e709307138863021f, 0x127), (0x104e709271113878e318, 0x122), (0x104e7092710f1c630129, 0x123), (0x104e60e271123878e318, 0x124), (0x104e60e2710f1c6300a7, 0x125), (0x104e709307135478e318, 0x25c128), (0x104e7093070f1c6301c7, 0x129), (0x104e7092fe138878e318, 0x12a), (0x104e7092710f1c630169, 0x12b), (0x104e6f7307138878e318, 0x12c), (0x104e60e2710f1c6300de, 0x12d), (0xe1260e2710f1c64628a, 0x0)] : List MemoNode).getD (i - 1664) (0, 0)
def nodes5_1696 (i : Nat) : MemoNode := ([(0xe1260e2710ef0646318, 0x22810a), (0xe1260e26a8f1c646318, 0x22a10b), (0xe125fc2710f1c646318, 0x22c09d), (0xdee60e2710f1c646318, 0x2180dc), (0xf78709307138878e28a, 0x0), (0xe1260e27110e078e318, 0x0), (0xe1260e2710f1c648323, 0x0), (0xe1260e2660f1c646318, 0x22e10d), (0xe125f52710f1c646318, 0x2300c0), (0xde060e2710f1c646318, 0x21c0fe), (0xf787092be938878e323, 0x0), (0xf787092710f1c670323, 0x0), (0xf7860e2c5138878e323, 0x0), (0xf7860e2710f1c65a323, 0x0), (0xe1260e2c8938878e318, 0x0), (0xe126b0307138878e318, 0x0), (0xe1260e2710f1c64e323, 0x0), (0xdd460e2710f1c646318, 0x222105), (0xf1c709307138878e318, 0x0), (0xe1260e2710f1c652323, 0x0), (0xe125ed2710f1c646318, 0x2360c7), (0xe1260e2710ef064601f, 0x0), (0xe1260e26a8f1c64601f, 0x0), (0xe125fc2710f1c64601f, 0x0), (0xdee60e2710f1c64601f, 0x0), (0x104e709307138878e31e, 0x12f), (0x10607093071388778323, 0x0), (0x1060709307135478e323, 0x12f), (0x10607092fe138878e323, 0x0), (0x10606f7307138878e323, 0x0), (0x104e70933d138878e323, 0x9904c42600a0), (0x104e767307138878e323, 0x9a84d02660df)] : List MemoNode).getD (i - 1696) (0, 0)
def nodes5_1728 (i : Nat) : MemoNode := ([(0xe1260e2710f1c780323, 0x0), (0xe1260e2710ef064621e, 0x266130), (0xe1260e26a8f1c64621e, 0x268131), (0xe125fc2710f1c64621e, 0x26a0a0), (0xdee60e2710f1c64621e, 0x2640df), (0xf787092711138778323, 0x0), (0xf787092710ef0646129, 0x0), (0xf7860e2711238778323, 0x0), (0xf7860e2710ef06460a7, 0x0), (0xe1260e27112f4778323, 0x0), (0xe1260e2710ef0646038, 0x0), (0x10707093071388778323, 0x0), (0xe1260e2710ef0646163, 0x136), (0x10787093071388778323, 0x0), (0xe1260e2710ef06460d8, 0x137), (0xf787093071354778323, 0x12e), (0xf787093070ef06461c7, 0x0), (0xf787092fe1388778323, 0x0), (0xf787092710ef0646169, 0x0), (0xf786f73071388778323, 0x0), (0xf7860e2710ef06460de, 0x0), (0xf78709271113864621f, 0x0), (0xf787092710c8c43e129, 0x0), (0xf7860e271123864621f, 0x0), (0xf7860e2710c8c43e0a7, 0x0), (0xe1260e27112f464621f, 0x0), (0xe1260e2710c8c43e038, 0x0), (0xf78709307135464621f, 0x0), (0xf787093070c8c43e1c7, 0x0), (0xf787092fe138864621f, 0x0), (0xf787092710c8c43e169, 0x0), (0xf786f7307138864621f, 0x0)] : List MemoNode).getD (i - 1728) (0, 0)
def nodes5_1760 (i : Nat) : MemoNode := ([(0xf7860e2710c8c43e0de, 0x0), (0xf78709271113478e323, 0x0), (0xf787092710f1c6461e2, 0x0), (0xf7870926a913878e323, 0x0), (0xf787092270f1c6461c7, 0x0), (0xf786f7271113878e323, 0x0), (0xf784e22270f1c6460de, 0x0), (0xf787092710f1c646128, 0x0), (0xf7870932b938878e323, 0x0), (0xf7870926a8f1c646129, 0x0), (0xf787091e38c8c38e129, 0x0), (0xf786f72710f1c646129, 0x0), (0xf784e21e38c8c2520de, 0x0), (0xf7860e271123478e323, 0x0), (0xf7860e2710f1c6461d6, 0x0), (0xf7860e26a923878e323, 0x0), (0xf7860e2470f1c6461c7, 0x0), (0xf785fc271123878e323, 0x0), (0xf784e22470f1c646169, 0x0), (0xf7860e2710f1c6460a6, 0x0), (0xf7874d307138878e323, 0x0), (0xf7860e26a8f1c6460a7, 0x0), (0xf7860e1e38c8c38e0a7, 0x0), (0xf785fc2710f1c6460a7, 0x0), (0xf784e21e38c8c2d20a7, 0x0), (0xe1260e25e8f1c6461c7, 0x0), (0xe125fc27112f478e323, 0x0), (0xe124e225e8f1c646169, 0x0), (0xdee60e27112f478e323, 0x0), (0xc1c4e225e8f1c6460de, 0x0), (0x104e709307138878e31b, 0x138), (0xe1260e26a8f1c646038, 0x138)] : List MemoNode).getD (i - 1760) (0, 0)
def nodes5_1792 (i : Nat) : MemoNode := ([(0xe1260e1e38c8c38e038, 0x0), (0xe125fc2710f1c646038, 0x0), (0xe124e21e38c8c2d2038, 0x0), (0xdee60e2710f1c646038, 0x0), (0xc1c4e21e38c8c1bc038, 0x0), (0xf7870926a913478e323, 0x0), (0xf7870926a8f1c646128, 0x0), (0xf7860e26a923478e323, 0x0), (0xf7860e26a8f1c6460a6, 0x0), (0xe1260e26a8f1c64601c, 0x138), (0x1070709307135478e323, 0x0), (0xe1260e26a8f1c646163, 0x139), (0x1078709307135478e323, 0x0), (0xe1260e26a8f1c6460d8, 0x13a), (0xf787092fe135478e323, 0x0), (0xf7870926a8f1c646169, 0x0), (0xf786f7307135478e323, 0x0), (0xf7860e26a8f1c6460de, 0x0), (0xf7870932d0f1c6461c7, 0x0), (0xf7870922a8f1c6461c7, 0x0), (0xf787503070f1c6461c7, 0x0), (0xf7860e24a8f1c6461c7, 0x0), (0xf7870932d138878e323, 0x0), (0xf78709271115478e323, 0x0), (0xf78750307138878e323, 0x0), (0xf7860e271125478e323, 0x0), (0xf787092fe0f1c6461c7, 0x0), (0xf787091e38c8c38e169, 0x0), (0xf786f73070f1c6461c7, 0x0), (0xf7860e1e38c8c38e0de, 0x0), (0x104e709307138878e321, 0x0), (0x10707092fe138878e323, 0x0)] : List MemoNode).getD (i - 1792) (0, 0)
def nodes5_1824 (i : Nat) : MemoNode := ([(0x10706f7307138878e323, 0x0), (0x104e733307138878e323, 0x9d84e426c0e2), (0xe1260e2ff138878e323, 0x0), (0xe125fc2710f1c646163, 0x13b), (0xdee60e2710f1c646163, 0xe2), (0xf787092710f1c64612d, 0x0), (0x10787092fe138878e323, 0x0), (0xe125fc2710f1c6460d8, 0xa3), (0xf786f72fe138878e323, 0x0), (0xf785fc2710f1c6460de, 0x0), (0xf78709271114078e323, 0x0), (0xf786f72710f1c646169, 0x0), (0xf784e21e38c8c2d20de, 0x0), (0x104e709307138878e322, 0x0), (0x10786f7307138878e323, 0x0), (0x104e70931c138878e323, 0x9e04e826e0a3), (0xe126f8307138878e323, 0x0), (0xdee60e2710f1c6460d8, 0x13c), (0xf7860e2710f1c6460ab, 0x0), (0xf7860e271123c78e323, 0x0), (0xe1260e2710f2c646025, 0x54), (0xf787092710f1c6fc323, 0x0), (0xf787092710f1c646110, 0x0), (0xf7860e2710f1c73c323, 0x0), (0xf7860e2710f1c646091, 0x0), (0xe1260e2748f1c646038, 0x89), (0xf78709271115878e323, 0x0), (0xf787092710f1c64612a, 0x0), (0xf7860e271125878e323, 0x0), (0xf7860e2710f1c6460a8, 0x0), (0xe1260e2678f1c646038, 0x0), (0xe126192710f1c646050, 0xcb)] : List MemoNode).getD (i - 1824) (0, 0)
def nodes5_1856 (i : Nat) : MemoNode := ([(0xf7860e2e1938878e323, 0x0), (0xf7860e2710f1c6460c8, 0x0), (0xf787092df938878e323, 0x0), (0xf787092710f1c646153, 0x0), (0xe2860e2710f1c64605e, 0x107), (0xe1260e2710f1c51401f, 0x0), (0xe1260e2710f1c514284, 0x0), (0xe124e22270f1c50801f, 0x122), (0xe124e21e38a1025201f, 0x123), (0xc1c4e22470f1c50801f, 0x124), (0xc1c4e21e38a1014e01f, 0x125), (0xe1260e2710f1c64a01f, 0x0), (0xe1260e2660f1c64601f, 0x0), (0xe125f52710f1c64601f, 0x0), (0xde060e2710f1c64601f, 0x0), (0xe1260e2710f1c64c01f, 0x0), (0xe1260e2710f1c65001f, 0x0), (0xdd460e2710f1c64601f, 0x0), (0xe1260e2710f1c65401f, 0x0), (0xe125ed2710f1c64601f, 0x0), (0xf7870930715bc78e323, 0x0), (0xf787093070f1c6462b5, 0x0), (0xf78709349138878e323, 0x0), (0xf787092710f1c6462c1, 0x0), (0xf7877b307138878e323, 0x0), (0xf7860e2710f1c6462c7, 0x0), (0xe1260e2710c8c5b621e, 0x0), (0xf787092af113878e323, 0x0), (0xf7860e2af123878e323, 0x0), (0xe1260e2af12f478e323, 0x0), (0xf787092a8938878e323, 0x0), (0xf787092710f1c646146, 0x0)] : List MemoNode).getD (i - 1856) (0, 0)
def nodes5_1888 (i : Nat) : MemoNode := ([(0xf7860e2ac138878e323, 0x0), (0xf7860e2710f1c6460bb, 0x0), (0xf787092270f1c6462ee, 0x0), (0xf7860e2470f1c6462ee, 0x0), (0xe1260e25e8f1c6462ee, 0x0), (0xf78785307138878e323, 0x0), (0xf7860e2710f1c646298, 0x0), (0xe124e21e38c8c602163, 0xcd), (0xf78709353938878e323, 0x0), (0xf787092710f1c646272, 0x0), (0xc1c4e21e38c8c61e0d8, 0x108), (0xe1260e2710f1c5b4284, 0x0), (0xe1267a2710f1c646284, 0x0), (0xece60e2710f1c646284, 0x0), (0xe1260e2710f1c508193, 0x0), (0xe1260e2710f1c5fe284, 0x0), (0xe6660e2710f1c646284, 0x0), (0xe1260e2710f1c61a284, 0x0), (0xe126382710f1c646284, 0x0), (0xf78709271106878e323, 0x0), (0xf787092710f1c64611b, 0x0), (0xf7860e271106c78e323, 0x0), (0xf7860e2710f1c646099, 0x0), (0xe1260e271107078e323, 0x0), (0xe1260e2710f1c64602b, 0x0), (0xf7870930716bc6bc323, 0x27a00a), (0xf787093070c8c3fa19c, 0x13d), (0xf78709323938878e323, 0x0), (0xf78709299138878e323, 0x0), (0xf78742307138878e323, 0x0), (0xf7860e2a0138878e323, 0x0), (0xfdc709307138878e323, 0x0)] : List MemoNode).getD (i - 1888) (0, 0)
def nodes5_1920 (i : Nat) : MemoNode := ([(0xe1260e2a3938878e323, 0x0), (0xf787092270f1c6461fd, 0x0), (0xf7860e2470f1c6461fd, 0x0), (0xe1260e25e8f1c6461fd, 0x0), (0xf7870930711d878e323, 0x0), (0xf78728307138878e323, 0x0), (0xf78680307138878e323, 0x0), (0xfb2709307138878e323, 0x0), (0xe12682307138878e323, 0x0), (0xf7876d307138878e323, 0x0), (0xf7860e2710f1c6d2323, 0x0), (0x101a709307138878e323, 0x0), (0xe1260e2710f1c6d4323, 0x0), (0xf7870930712a478e323, 0x0), (0xf78709316938878e323, 0x0), (0xf787092e9938878e323, 0x0), (0xf90709307138878e323, 0x0), (0xedc709307138878e323, 0x0), (0xf78709340938878e323, 0x0), (0xf787092710f1c6b2323, 0x0), (0x101c709307138878e323, 0x0), (0xe1260e2710f1c6c8323, 0x0), (0xf78709307133078e323, 0x0), (0xf7870930d138878e323, 0x0), (0xf787092fb938878e323, 0x0), (0xf78715307138878e323, 0x0), (0xf786f2307138878e323, 0x0), (0xf78709341938878e323, 0x0), (0xf787092710f1c6ae323, 0x0), (0xf7876f307138878e323, 0x0), (0xf7860e2710f1c6b8323, 0x0), (0x7bc38498386bc2f8, 0x0)] : List MemoNode).getD (i - 1920) (0, 0)
def nodes5_1952 (i : Nat) : MemoNode := ([(0xf787093070d786462f8, 0x0), (0xf7870930716bc6bc2f8, 0x5102861420a0850027e13e), (0xf7870930716bc6bc264, 0x28a00a), (0x7bc3849838646238, 0x0), (0xf787093070d78646238, 0x0), (0xf7870930716bc646238, 0xa585282921480a3851828a13e), (0xf787092d796706bc323, 0x28c13f), (0xf787092d78d7864614f, 0x28e140), (0xf7860e2d796946bc323, 0x290141), (0xf7860e2d78d786460c4, 0x292142), (0xe1260e2d796ac6bc323, 0x294143), (0xe1260e2d78d7864604d, 0x296144), (0xf787093070f1c6bc2f8, 0x0), (0xf787093070f1c646238, 0x0), (0xf7870930713886bc2f8, 0x2a21500a7853829a14c), (0xf787093071388646238, 0x2ae1560aa85502a6152), (0xf787092d791386bc323, 0x2a414c), (0xf787092d78d78646129, 0x2a614d), (0xf7860e2d792386bc323, 0x2a814e), (0xf7860e2d78d786460a7, 0x2aa14f), (0xe1260e2d792f46bc323, 0x2ac150), (0xe1260e2d78d78646038, 0x2ae151), (0xf787093070f1c5f019c, 0xad05642b000a), (0xf7870930713885f01fd, 0xae85702b600a), (0x7bc384913878e2f8, 0x0), (0xf78709271113878e2f8, 0x2c21600af85782b614c), (0xf78709307113878e2f8, 0x0), (0xf787092710f1c5f0129, 0xb1858829a00b), (0xf787093070f1c5f01ac, 0xb305942c800b), (0x7bc307123878e2f8, 0x0), (0xf7860e271123878e2f8, 0x2d01670b105782b814e), (0xf78709307123878e2f8, 0x0)] : List MemoNode).getD (i - 1952) (0, 0)
def nodes5_1984 (i : Nat) : MemoNode := ([(0xf7860e2710f1c5f00a7, 0xb4857c29e00c), (0xf787093070f1c5f01ba, 0xb605ac2d400c), (0x70930712f478e2f8, 0x0), (0xe1260e27112f478e2f8, 0x2d21670b185802ba150), (0xf7870930712f478e2f8, 0x0), (0xe1260e2710f1c5f0038, 0xb405842a200d), (0xf787093070f1c5f01c5, 0xb785b82da00d), (0xf787092270f1c6462f8, 0x0), (0xf7860e2470f1c6462f8, 0x0), (0xe1260e25e8f1c6462f8, 0x0), (0xf787092d7913878e2f8, 0x2e81730b905c42e015b), (0xf7860e2d7923878e2f8, 0x2f21780bb85d82ea15c), (0xe1260e2d792f478e2f8, 0x2fc17d0be05ec2f415d), (0xf787092ce138878e2f8, 0xbd85d827e00b), (0xf787092710f1c5f014f, 0xbe05dc28000b), (0xf7860e2d2938878e2f8, 0xbe85c428200c), (0xf7860e2710f1c5f00c4, 0xbf05c828400c), (0xe1260e2d5938878e2f8, 0xbc05cc28600d), (0xe1260e2710f1c5f004d, 0xbc85d028800d), (0xf78709271113878e264, 0x0), (0xf787092710f1c4c8129, 0x0), (0xf7860e271123878e264, 0x0), (0xf7860e2710f1c4c80a7, 0x0), (0xe1260e27112f478e264, 0x0), (0xe1260e2710f1c4c8038, 0x0), (0xf787092d7913878e264, 0xb), (0xf7860e2d7923878e264, 0xc), (0xe1260e2d792f478e264, 0xd), (0xf787092ce138878e264, 0x0), (0xf787092710f1c4c814f, 0x0), (0xf7860e2d2938878e264, 0x0), (0xf7860e2710f1c4c80c4, 0x0)] : List MemoNode).getD (i - 1984) (0, 0)
def nodes5_2016 (i : Nat) : MemoNode := ([(0xe1260e2d5938878e264, 0x0), (0xe1260e2710f1c4c804d, 0x0), (0xf787092d794c878e323, 0x158), (0xf7860e2d7950078e323, 0x159), (0xe1260e2d7951c78e323, 0x15a), (0xf787092d791386461fd, 0x2fe15b), (0xf7860e2d792386461fd, 0x30015c), (0xe1260e2d792f46461fd, 0x30215d), (0xf787092270f1c6461a2, 0x0), (0xf787092d78f1c6461a2, 0x2fe170), (0xf785af2d2913878e323, 0x304171), (0xf785af2270f1c6460c4, 0x172), (0xe125af2d5913878e323, 0x304173), (0xe125af2270f1c64604d, 0x174), (0xf787092710f1c6461a2, 0x17f), (0xf785af247113878e323, 0x30615e), (0xf785af2270f1c6460a7, 0x15f), (0xe125af25e913878e323, 0x308160), (0xe125af2270f1c646038, 0x161), (0xf785a5271113878e323, 0x184), (0xf784e22270f1c6460c4, 0x0), (0xe125ab271113878e323, 0x183), (0xe124e22270f1c64604d, 0x0), (0xf78709371913878e323, 0x30c185), (0xf787092270f1c64614f, 0x0), (0xf787092d7913878e323, 0xb), (0xf787092cf938878e323, 0x0), (0xf785af2470f1c646129, 0x162), (0xe125af25e8f1c646129, 0x163), (0xf785a52710f1c646129, 0x0), (0xf784e21e38c8c2520c4, 0x0), (0xe125ab2710f1c646129, 0x0)] : List MemoNode).getD (i - 2016) (0, 0)
def nodes5_2048 (i : Nat) : MemoNode := ([(0xe124e21e38c8c25204d, 0x0), (0xf7870930716bc6ca323, 0x164), (0xf78709307145478e323, 0x0), (0xf7860e2d7946878e323, 0x165), (0xe1260e2d7948478e323, 0x166), (0xf787091e38c8c35814f, 0x186), (0xf7860e2470f1c6461a0, 0x0), (0xf7860e2d78f1c6461a0, 0x300175), (0xf785af2ce123878e323, 0x30e176), (0xf785af2470f1c64614f, 0x177), (0xc1c5af2d5923878e323, 0x30e178), (0xc1c5af2470f1c64604d, 0x179), (0xf7860e2710f1c6461a0, 0x180), (0xc1c5af25e923878e323, 0x310167), (0xc1c5af2470f1c646038, 0x168), (0xf7859c271123878e323, 0x188), (0xf784e22470f1c64614f, 0x0), (0xc1c5ab271123878e323, 0x183), (0xc1c4e22470f1c64604d, 0x0), (0xf787b1307123878e323, 0x314189), (0xf7860e2470f1c6460c4, 0x0), (0xf7860e2d7923878e323, 0xc), (0xf7860e2d3938878e323, 0x0), (0xc1c5af25e8f1c6460a7, 0x169), (0xf7859c2710f1c6460a7, 0x0), (0xf784e21e38c8c29e0a7, 0x0), (0xc1c5ab2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e04d, 0x0), (0xf7870930716bc6c2323, 0x16a), (0xf7870930713f478e323, 0x0), (0xf787092d791a078e323, 0x16b), (0xe1260e2d7940878e323, 0x16c)] : List MemoNode).getD (i - 2048) (0, 0)
def nodes5_2080 (i : Nat) : MemoNode := ([(0xf7860e1e38c8c3740c4, 0x18a), (0xe1260e25e8f1c64619e, 0x0), (0xe1260e2d78f1c64619e, 0x30217a), (0xe125af2ce12f478e323, 0x31617b), (0xe125af25e8f1c64614f, 0x17c), (0xc1c5af2d292f478e323, 0x31617d), (0xc1c5af25e8f1c6460c4, 0x17e), (0xe1260e2710f1c64619e, 0x181), (0xe1259c27112f478e323, 0x188), (0xe124e225e8f1c64614f, 0x0), (0xc1c5a527112f478e323, 0x184), (0xc1c4e225e8f1c6460c4, 0x0), (0x106c70930712f478e323, 0x31a18c), (0xe1260e25e8f1c64604d, 0x0), (0xe1260e2d792f478e323, 0xd), (0xe1260e2d6138878e323, 0x0), (0xe1259c2710f1c646038, 0x0), (0xe124e21e38c8c29e038, 0x0), (0xc1c5a52710f1c646038, 0x0), (0xc1c4e21e38c8c188038, 0x0), (0xf7870930716bc6be323, 0x16d), (0xf7870930713b078e323, 0x0), (0xf787092d7916878e323, 0x16e), (0xf7860e2d7926c78e323, 0x16f), (0xe1260e1e38c8c38a04d, 0x18d), (0xf787092710f1c64614f, 0x0), (0xf785a52ce138878e323, 0x18b), (0xf7859c2710f1c6460c4, 0x0), (0xe125ab2ce138878e323, 0x187), (0xe1259c2710f1c64604d, 0x0), (0xf78709307138878e30a, 0x185), (0xf78709307138878e278, 0x0)] : List MemoNode).getD (i - 2080) (0, 0)
def nodes5_2112 (i : Nat) : MemoNode := ([(0xf786e1307138878e323, 0x0), (0xf7860e2710f1c6460d7, 0x0), (0xe126e2307138878e323, 0x0), (0xe1260e2710f1c64605d, 0x0), (0xf7870928a8f1c64614f, 0x0), (0xf787092ce138878e323, 0x0), (0xf785a52710f1c64614f, 0x0), (0xf784e21e38c8c29e0c4, 0x0), (0xe125ab2710f1c64614f, 0x0), (0xe124e21e38c8c29e04d, 0x0), (0xf78709307138878e342, 0x0), (0xf78709307138878e2fb, 0x0), (0xf78737307138878e323, 0x0), (0xf7860e2d8938878e323, 0x0), (0xfc6709307138878e323, 0x0), (0xe1260e2d9138878e323, 0x0), (0xf7860e2710f1c6460c4, 0x0), (0xc1c5ab2d2938878e323, 0x182), (0xc1c5a52710f1c64604d, 0x0), (0xf78709307138878e316, 0x189), (0xf78709307138878e282, 0x0), (0xf787092f4138878e323, 0x0), (0xf787092710f1c646162, 0x0), (0xf60709307138878e323, 0x0), (0xe1260e2710f1c646069, 0x0), (0xf7860e27e8f1c6460c4, 0x0), (0xf7860e2d2938878e323, 0x0), (0xc1c5ab2710f1c6460c4, 0x0), (0xc1c4e21e38c8c18804d, 0x0), (0xf78709307138878e343, 0x0), (0xf78709307138878e2fa, 0x0), (0xf7870931e138878e323, 0x0)] : List MemoNode).getD (i - 2112) (0, 0)
def nodes5_2144 (i : Nat) : MemoNode := ([(0xf787092cf138878e323, 0x0), (0xfc8709307138878e323, 0x0), (0xe1260e2d8138878e323, 0x0), (0xe1260e2710f1c64604d, 0x0), (0xf78709307138878e320, 0x18c), (0xf78709307138878e287, 0x0), (0xf78709304938878e323, 0x0), (0xf787092710f1c64616e, 0x0), (0xf78704307138878e323, 0x0), (0xf7860e2710f1c6460e3, 0x0), (0xe1260e2760f1c64604d, 0x0), (0xe1260e2d5938878e323, 0x0), (0xf78709307138878e344, 0x0), (0xf78709307138878e2f9, 0x0), (0xf7870931e938878e323, 0x0), (0xf787092ce938878e323, 0x0), (0xf78738307138878e323, 0x0), (0xf7860e2d3138878e323, 0x0), (0xf78740307138878e323, 0x0), (0xf7860e2a5138878e323, 0x0), (0xfd8709307138878e323, 0x0), (0xe1260e2a5938878e323, 0x0), (0xf78647271123878e323, 0x0), (0xf786472710f1c6460a7, 0x0), (0xe1264727112f478e323, 0x0), (0xe126472710f1c646038, 0x0), (0xf78742323938878e323, 0x0), (0xf786472a0138878e323, 0x0), (0xfdc709323938878e323, 0x0), (0xe126472a3938878e323, 0x0), (0xf787093238c8c3fa19c, 0x18e), (0xf7871d307138878e323, 0x0)] : List MemoNode).getD (i - 2144) (0, 0)
def nodes5_2176 (i : Nat) : MemoNode := ([(0xf786da307138878e323, 0x0), (0xfa0709307138878e323, 0x0), (0xe126db307138878e323, 0x0), (0xf787092990f1c6461fd, 0x0), (0xf78532271123878e323, 0x0), (0xf785322710f1c6460a7, 0x0), (0xe1253227112f478e323, 0x0), (0xe125322710f1c646038, 0x0), (0xf78742299138878e323, 0x0), (0xf78540299138878e323, 0x0), (0xfdc709299138878e323, 0x0), (0xe12547299138878e323, 0x0), (0xf787092990c8c3fa19c, 0x18f), (0xf78709322938878e323, 0x0), (0xf7870929a138878e323, 0x0), (0xfda709307138878e323, 0x0), (0xe1260e2a4938878e323, 0x0), (0xf78742271113878e323, 0x0), (0xf787422710f1c646129, 0x0), (0xe8460e27112f478e323, 0x0), (0xe8460e2710f1c646038, 0x0), (0xfdc742307138878e323, 0x0), (0xe8460e2a3938878e323, 0x0), (0xf787423070c8c3fa19c, 0x190), (0xf78709311138878e323, 0x0), (0xf787092f2938878e323, 0x0), (0xf7e709307138878e323, 0x0), (0xf58709307138878e323, 0x0), (0xf7860e2a00f1c6461fd, 0x0), (0xf78540271113878e323, 0x0), (0xf785402710f1c646129, 0x0), (0xc1c54027112f478e323, 0x0)] : List MemoNode).getD (i - 2176) (0, 0)
def nodes5_2208 (i : Nat) : MemoNode := ([(0xc1c5402710f1c646038, 0x0), (0xfdc60e2a0138878e323, 0x0), (0xc1c5472a0138878e323, 0x0), (0xf7860e2a00c8c3fa19c, 0x191), (0xf78709323138878e323, 0x0), (0xf78709299938878e323, 0x0), (0xf78741307138878e323, 0x0), (0xf7860e2a0938878e323, 0x0), (0xfdc709271113878e323, 0x0), (0xfdc7092710f1c646129, 0x0), (0xfdc60e271123878e323, 0x0), (0xfdc60e2710f1c6460a7, 0x0), (0xfdc7093070c8c3fa19c, 0x192), (0xf78709308938878e323, 0x0), (0xf78709303138878e323, 0x0), (0xf7870c307138878e323, 0x0), (0xf78701307138878e323, 0x0), (0xe1260e2a38f1c6461fd, 0x0), (0xe12547271113878e323, 0x0), (0xe125472710f1c646129, 0x0), (0xc1c547271123878e323, 0x0), (0xc1c5472710f1c6460a7, 0x0), (0xe1260e2a38c8c3fa19c, 0x193), (0xf787093070c8c47019c, 0x3261920c8864031e18e), (0xf787093070c8c4701fd, 0x0), (0xf787092270c8c3fa19c, 0x152), (0xf7870919187f4338129, 0x2fe153), (0xf7860e2470c8c3fa19c, 0x154), (0xf7860e19187f43380a7, 0x300155), (0xe1260e25e8c8c3fa19c, 0x156), (0xe1260e19187f4338038, 0x302157), (0xf7870934a138878e323, 0x0)] : List MemoNode).getD (i - 2208) (0, 0)
def nodes5_2240 (i : Nat) : MemoNode := ([(0xf787092710f1c6462bd, 0x0), (0xf7877d307138878e323, 0x0), (0xf7860e2710f1c6462be, 0x0), (0x1032709307138878e323, 0x0), (0xe1260e2710f1c6462bf, 0x0), (0xf787092270f1c6462e3, 0x0), (0xf7860e2470f1c6462e3, 0x0), (0xe1260e25e8f1c6462e3, 0x0), (0xf7875c307138878e323, 0x0), (0xf7860e2710ffc78e323, 0x0), (0x1004709307138878e323, 0x0), (0xe1260e271100078e323, 0x0), (0xf78709335913878e323, 0x0), (0xf78667307138878e323, 0x0), (0xf7860e2710f1c6460ce, 0x0), (0xe12669307138878e323, 0x0), (0xe1260e2710f1c646054, 0x0), (0xf787092270f1c6460f2, 0x0), (0xf78709334138878e323, 0x0), (0xf787092710fdc78e323, 0x0), (0x1006709307138878e323, 0x0), (0xe1260e2710ff878e323, 0x0), (0xf7875f307123878e323, 0x0), (0xf787092e7138878e323, 0x0), (0xf787092710f1c646159, 0x0), (0xeba709307138878e323, 0x0), (0xe1260e2710f1c646062, 0x0), (0xf7860e2470f1c646076, 0x0), (0xf78709335138878e323, 0x0), (0xf787092710fd878e323, 0x0), (0xf7875e307138878e323, 0x0), (0xf7860e2710fe878e323, 0x0)] : List MemoNode).getD (i - 2240) (0, 0)
def nodes5_2272 (i : Nat) : MemoNode := ([(0x100870930712f478e323, 0x0), (0xf787092fa138878e323, 0x0), (0xf787092710f1c646167, 0x0), (0xf786ef307138878e323, 0x0), (0xf7860e2710f1c6460dc, 0x0), (0xe1260e25e8f1c64600e, 0x0), (0xf7870923b113878e323, 0x0), (0xf787092d011386461fd, 0x0), (0xf787092270c8c3fa1a1, 0x0), (0xf7848e2270f1c6461fd, 0x0), (0xf7844e1e38c8c3fa0a7, 0x0), (0xe124bd2270f1c6461fd, 0x0), (0xe1244e1e38c8c3fa038, 0x0), (0xf787093070c8c3fa1a1, 0x0), (0xf7848e1e38c8c3fa129, 0x0), (0xe124bd1e38c8c3fa129, 0x0), (0xf7860e28d0f1c6461fd, 0x0), (0xe1260e2908f1c6461fd, 0x0), (0xf7860e254923878e323, 0x0), (0xf7860e2d412386461fd, 0x0), (0xf7860e2470c8c3fa19f, 0x0), (0xc1c4bd2470f1c6461fd, 0x0), (0xc1c48e1e38c8c3fa038, 0x0), (0xf787093070c8c3fa19f, 0x0), (0xc1c4bd1e38c8c3fa0a7, 0x0), (0xf787092340f1c6461fd, 0x0), (0xe1260e2810f1c6461fd, 0x0), (0xe1260e26612f478e323, 0x0), (0xe1260e2d692f46461fd, 0x0), (0xe1260e25e8c8c3fa19d, 0x0), (0xf787093070c8c3fa19d, 0x0), (0xf7870922d0f1c6461fd, 0x0)] : List MemoNode).getD (i - 2272) (0, 0)
def nodes5_2304 (i : Nat) : MemoNode := ([(0xf7860e24d8f1c6461fd, 0x0), (0xf78709307104078e323, 0x4e), (0xf787093070f1c6461a3, 0x0), (0xf7860e27110ac78e323, 0x0), (0xf7860e2710f1c64609b, 0x0), (0xe1260e27110b078e323, 0x0), (0xe1260e2710f1c64602d, 0x0), (0xf7870936413886f6323, 0x194), (0xf787092710c8c41410f, 0x194), (0xf7872a307138878e323, 0x0), (0xf7866d307138878e323, 0x0), (0xfb6709307138878e323, 0x0), (0xe12676307138878e323, 0x0), (0xf787092d1913878e323, 0x0), (0xf7860e2d1923878e323, 0x0), (0xe1260e2d192f478e323, 0x0), (0xf7860e2d0938878e323, 0x0), (0xf7860e2710f1c6460c2, 0x0), (0xe1260e2d1138878e323, 0x0), (0xe1260e2710f1c64604b, 0x0), (0xf787092270f1c646203, 0x0), (0xf7860e2470f1c646203, 0x0), (0xe1260e25e8f1c646203, 0x0), (0xf787612710f1c6f6323, 0x0), (0x100c7092710f1c6f6323, 0x0), (0xf78761307138878e323, 0x0), (0xf7860e2710fa878e323, 0x0), (0x100c709307138878e323, 0x0), (0xe1260e2710fb878e323, 0x0), (0xf787b52710f1c6ea323, 0x195), (0xf7870930713e478e323, 0x0), (0xf7870930712ac78e323, 0x0)] : List MemoNode).getD (i - 2304) (0, 0)
def nodes5_2336 (i : Nat) : MemoNode := ([(0xf787092e8138878e323, 0x0), (0xf92709307138878e323, 0x0), (0xed6709307138878e323, 0x0), (0xf787092710f1c70a323, 0x0), (0x1018709307138878e323, 0x0), (0xe1260e2710f1c70e323, 0x0), (0xf784e21e38c8c4640c7, 0x195), (0x10707092710f1c6f2323, 0x196), (0xf7870930713a878e323, 0x0), (0xf78709307133878e323, 0x0), (0xf787092fa938878e323, 0x0), (0xf78716307138878e323, 0x0), (0xf786f1307138878e323, 0x0), (0xf787092710f1c700323, 0x0), (0xf7876c307138878e323, 0x0), (0xf7860e2710f1c6ee323, 0x0), (0xe124e21e38c8c468050, 0x196), (0xf787092710dec646308, 0x0), (0x7bc384938864622f, 0xcf067433819b0cd0664330197), (0xf787092710dec64622f, 0x0), (0xf78709364138864622f, 0x0), (0xf786c827112386f6323, 0x19b), (0xf786c82710dec6460a7, 0x19c), (0xe126c827112f46f6323, 0x19d), (0xe126c82710dec646038, 0x19e), (0xf787092710f1c64622f, 0x0), (0xf78709307138864622f, 0x0), (0xf787092d013886f6323, 0x0), (0xf787092710f1c646233, 0x0), (0xf787092710f6c6f6323, 0x0), (0xf9a7092710f1c6f6323, 0x0), (0xf787092710f1c646235, 0x0)] : List MemoNode).getD (i - 2336) (0, 0)
def nodes5_2368 (i : Nat) : MemoNode := ([(0xf787092710f3c6f6323, 0x0), (0xf7871a2710f1c6f6323, 0x0), (0xf78787307138878e323, 0x0), (0xf7860e2710f1c646291, 0x0), (0x1044709307138878e323, 0x0), (0xe1260e2710f1c646292, 0x0), (0xf7870936411d878e323, 0x0), (0xf786c8336938878e323, 0x0), (0xe126c833b138878e323, 0x0), (0xf787093641388710323, 0x0), (0xf787092438f1c646129, 0x0), (0xf787091e38c8c36e129, 0x186), (0xf7874a307138878e323, 0x0), (0xf7860e282138878e323, 0x0), (0xfec709307138878e323, 0x0), (0xe1260e282938878e323, 0x0), (0xf787092710f1c646119, 0x0), (0xf787b92de938878e323, 0x19f), (0xf787093641388702323, 0x0), (0xf78709317938878e323, 0x0), (0xe126c831a138878e323, 0x0), (0xf784e21e38c8c2a40d2, 0x19f), (0xf787092710f1c646114, 0x0), (0x10747092f4938878e323, 0x1a0), (0xf7870936413886fa323, 0x0), (0xf7870930e138878e323, 0x0), (0xf786c82e2938878e323, 0x0), (0xe124e21e38c8c2c6058, 0x1a0), (0xf9c709307138878e323, 0x0), (0xe3e709307138878e323, 0x0), (0xf7870933a138878e323, 0x0), (0xfa4709307138878e323, 0x0)] : List MemoNode).getD (i - 2368) (0, 0)
def nodes5_2400 (i : Nat) : MemoNode := ([(0xe126c9307138878e323, 0x0), (0xf7871b307138878e323, 0x0), (0xf786e7307138878e323, 0x0), (0xf7870933d138878e323, 0x0), (0xf78720307138878e323, 0x0), (0xf786c2307138878e323, 0x0), (0xf7870928a913878e323, 0x0), (0xf7860e28a943c78e323, 0x0), (0xf7860e28a8f1c6460b4, 0x0), (0xe1260e28a944878e323, 0x0), (0xe1260e28a8f1c64603d, 0x0), (0xf7872a307145478e323, 0x0), (0xf7866d307145478e323, 0x0), (0xfb6709307145478e323, 0x0), (0xe12676307145478e323, 0x0), (0xf7870928a8c8c41410f, 0x1a1), (0xf7870928a8f1c646129, 0x0), (0xf7860e28a923878e323, 0x0), (0xf7860e28a8f1c6460a7, 0x0), (0xe1260e28a92f478e323, 0x0), (0xe1260e28a8f1c646038, 0x0), (0xf7860e287938878e323, 0x0), (0xf7860e2710f1c6460b4, 0x0), (0xe1260e289138878e323, 0x0), (0xe1260e2710f1c64603d, 0x0), (0xf7870923b0f1c64620a, 0x3461a2), (0xf7870923b0f1c6460f2, 0x1a4), (0xf7860e23b11bc78e323, 0x0), (0xf7860e23b0f1c6460a1, 0x0), (0xe1260e23b11c878e323, 0x0), (0xe1260e23b0f1c646032, 0x0), (0xf787b538491d878e323, 0x0)] : List MemoNode).getD (i - 2400) (0, 0)
def nodes5_2432 (i : Nat) : MemoNode := ([(0xf7870923b0f1c6460c7, 0x1a5), (0x10707bc38491d878e323, 0x0), (0xf7870923b0f1c646050, 0x1a6), (0xf7872a30711d878e323, 0x0), (0xf7866d30711d878e323, 0x0), (0xfb670930711d878e323, 0x0), (0xe1267630711d878e323, 0x0), (0xf7870923b0c8c41410f, 0x1a7), (0xf7860e27111bc78e323, 0x0), (0xf7860e2710f1c6460a1, 0x0), (0xe1260e27111c878e323, 0x0), (0xe1260e2710f1c646032, 0x0), (0xf7870923b0f1c646129, 0x1a4), (0xf7860e24711d878e323, 0x0), (0xf7860e23b0f1c6460a7, 0x0), (0xe1260e25e91d878e323, 0x0), (0xe1260e23b0f1c646038, 0x0), (0xf78709307144478e323, 0x0), (0xf7870930711e078e323, 0x0), (0xfb4709307138878e323, 0x0), (0xe1267e307138878e323, 0x0), (0xf7872a271113878e323, 0x0), (0xf7872a2710f1c646129, 0x0), (0xf7860e271127478e323, 0x0), (0xe5460e27112f478e323, 0x0), (0xe5460e2710f1c646038, 0x0), (0xfb672a307138878e323, 0x0), (0xe54676307138878e323, 0x0), (0xf7872a2710c8c41410f, 0x1a8), (0xf7870930713bc78e323, 0x0), (0xf7870930712ec78e323, 0x0), (0xf7a709307138878e323, 0x0)] : List MemoNode).getD (i - 2432) (0, 0)
def nodes5_2464 (i : Nat) : MemoNode := ([(0xf6c709307138878e323, 0x0), (0xf7866d2710f1c64620a, 0x3541a9), (0xf7866d271113878e323, 0x0), (0xf7866d2710f1c646129, 0x0), (0xf7860e2710f1c64610c, 0x0), (0xcda60e27112f478e323, 0x0), (0xcda60e2710f1c646038, 0x0), (0xf78674336938878e323, 0x0), (0xf7866d2710f1c6460c7, 0x1ab), (0x10707bc336938878e323, 0x0), (0xf7866d2710f1c646050, 0x1ac), (0xfb666d307138878e323, 0x0), (0xcec66d307138878e323, 0x0), (0xf7866d2710c8c41410f, 0x1ad), (0xf787b5336938878e323, 0x0), (0xf78709307145078e323, 0x0), (0xf7870930711dc78e323, 0x0), (0xf78729307138878e323, 0x0), (0xf7866f307138878e323, 0x0), (0xfb6709271113878e323, 0x0), (0xfb67092710f1c646129, 0x0), (0xfb660e271123878e323, 0x0), (0xfb660e2710f1c6460a7, 0x0), (0xe1260e271130c78e323, 0x0), (0xfb67092710c8c41410f, 0x1ae), (0xf78709307139078e323, 0x0), (0xf78709307137078e323, 0x0), (0xf7870a307138878e323, 0x0), (0xf78706307138878e323, 0x0), (0xe126762710f1c64620a, 0x3601af), (0xe12676271113878e323, 0x0), (0xe126762710f1c646129, 0x0)] : List MemoNode).getD (i - 2464) (0, 0)
def nodes5_2496 (i : Nat) : MemoNode := ([(0xe1260e2710f1c64610a, 0x0), (0xcec60e271123878e323, 0x0), (0xcec60e2710f1c6460a7, 0x0), (0xe1267a33b138878e323, 0x0), (0xe126762710f1c646050, 0x1b1), (0xf6a70933b138878e323, 0x0), (0xe126762710f1c6460c7, 0x1b2), (0xe126762710c8c41410f, 0x1b3), (0x107070933b138878e323, 0x0), (0xf787092710c8c45e10f, 0x3661ae0d686a034e1a1), (0xf787092710c8c45e20a, 0xdb86d836a1b4), (0xf787612710c8c41410f, 0x1b4), (0xf784e21f50c8c41410f, 0x1b5), (0x100c7092710c8c41410f, 0x1b6), (0xe124e21f70c8c41410f, 0x1b7), (0xf784e22470c8c41410f, 0x19b), (0xf784e2191882821e0a7, 0x19c), (0xe124e225e8c8c41410f, 0x19d), (0xe124e2191882821e038, 0x19e), (0xf787612710f1c64610f, 0x6c03521a2), (0x100c7092710f1c64610f, 0x6bc3541a3), (0xf787092710fa064610f, 0x1a4), (0xf7860e288138878e323, 0x0), (0xf7860e2710f1c646118, 0x0), (0xe1260e289938878e323, 0x0), (0xe1260e2710f1c646113, 0x0), (0xf787092710c8c43810f, 0x0), (0xf9a7092710f1c64610f, 0x6c83561a5), (0xf787092710c8c44410f, 0x0), (0xf7871a2710f1c64610f, 0x6c43581a6), (0xf7870929e913878e323, 0x0), (0xf7860e29c938878e323, 0x0)] : List MemoNode).getD (i - 2496) (0, 0)
def nodes5_2528 (i : Nat) : MemoNode := ([(0xf7860e2710f1c6460b7, 0x0), (0xe1260e29d938878e323, 0x0), (0xe1260e2710f1c646040, 0x0), (0xf7860e2710f1c6cc323, 0x0), (0xf7860e2710f1c64608d, 0x0), (0xe1260e2710f1c6ce323, 0x0), (0xe1260e2710f1c646022, 0x0), (0xf787092270f1c6d0323, 0x0), (0x100a709307138878e323, 0x0), (0xe1260e2710fc078e323, 0x0), (0xf78761271113878e323, 0x0), (0xf787612710f1c646129, 0x1b8), (0xf7860e271129078e323, 0x3721b8), (0xec260e27112f478e323, 0x1b9), (0xec260e2710f1c646038, 0x0), (0xf787612e8138878e323, 0x0), (0xf787612710f1c646152, 0x1ba), (0xf787612f4938878e323, 0x0), (0xf787612710f1c646163, 0x1bb), (0x100c761307138878e323, 0x0), (0xec260e2710fb878e323, 0x0), (0xf787612de938878e323, 0x0), (0xf82709307138878e323, 0x0), (0xf44709307138878e323, 0x0), (0xf7860e2710f1c6461f9, 0x0), (0xf784e22270fa878e323, 0x0), (0xf784e21f50f1c646129, 0x0), (0xc1c4e225e8fa878e323, 0x0), (0xc1c4e21f50f1c646038, 0x0), (0x100c60e2710fa878e323, 0x0), (0xc1c4e21f70fa878e323, 0x0), (0xf78760307138878e323, 0x0)] : List MemoNode).getD (i - 2528) (0, 0)
def nodes5_2560 (i : Nat) : MemoNode := ([(0xf7860e2710fac78e323, 0x0), (0x100c709271113878e323, 0x0), (0x100c7092710f1c646129, 0x1bc), (0x100c60e271123878e323, 0x1bd), (0x100c60e2710f1c6460a7, 0x0), (0xe1260e271132478e323, 0x37a1bc), (0x100c7092de938878e323, 0x0), (0x100c7092710f1c646152, 0x1be), (0x100c7092fa938878e323, 0x0), (0x100c7092710f1c646163, 0x1bf), (0x100c7092f4938878e323, 0x0), (0xf7870e307138878e323, 0x0), (0xf786fd307138878e323, 0x0), (0xe1260e2710f1c6461f8, 0x0), (0xe124e22270fb878e323, 0x0), (0xe124e21f70f1c646129, 0x0), (0xc1c4e22470fb878e323, 0x0), (0xc1c4e21f70f1c6460a7, 0x0), (0xf787092710c8c4141a1, 0x0), (0xf7860e29d138878e323, 0x0), (0xf7860e2710f1c64620d, 0x0), (0xe1260e29e138878e323, 0x0), (0xe1260e2710f1c64620b, 0x0), (0xf787092710c8c414117, 0x0), (0xe126342710f1c64620a, 0x37c1ba), (0xf787092710c8c414112, 0x0), (0xf785c52710f1c64620a, 0x37e1bb), (0xf78709307104878e323, 0x4f), (0xf787093070f1c6461a4, 0x0), (0xf78709271109478e323, 0x0), (0xf787092710f1c64611d, 0x0), (0xe1260e27110cc78e323, 0x0)] : List MemoNode).getD (i - 2560) (0, 0)
def nodes5_2592 (i : Nat) : MemoNode := ([(0xe1260e2710f1c64602e, 0x0), (0xf787a13071388736323, 0x1c0), (0xf7860e2710c8c42a090, 0x1c0), (0xf94709307138878e323, 0x0), (0xec6709307138878e323, 0x0), (0xf787092d5113878e323, 0x0), (0xf7860e2d5123878e323, 0x0), (0xe1260e2d512f478e323, 0x0), (0xf787092cd138878e323, 0x0), (0xf787092710f1c64614d, 0x0), (0xe1260e2d4938878e323, 0x0), (0xe1260e2710f1c64604c, 0x0), (0xf787092270f1c646200, 0x0), (0xf7860e2470f1c646200, 0x0), (0xe1260e25e8f1c646200, 0x0), (0x100e709307138878e323, 0x0), (0xe1260e2710fb078e323, 0x0), (0xf784e21e38c8c41c152, 0x195), (0xf786742710f1c736323, 0x0), (0x101060e2710f1c736323, 0x0), (0x1010709307138878e323, 0x0), (0xe1260e2710f7078e323, 0x0), (0x107860e2710f1c732323, 0x1c1), (0xf7870930713ac78e323, 0x0), (0xf78709307133478e323, 0x0), (0xf7870930d938878e323, 0x0), (0xf787092fb138878e323, 0x0), (0xf786f0307138878e323, 0x0), (0xf7870933f938878e323, 0x0), (0xf787092710f1c6ec323, 0x0), (0xf7860e2710f1c740323, 0x0), (0xc1c4e21e38c8c45805e, 0x1c1)] : List MemoNode).getD (i - 2592) (0, 0)
def nodes5_2624 (i : Nat) : MemoNode := ([(0xf7860e2710e6c646314, 0x0), (0x7bc3071388646229, 0xe4872038e1c60e287103861c2), (0xf7860e2710e6c646229, 0x0), (0xf787a13071388646229, 0x0), (0xf787a12711138736323, 0x1c6), (0xf787a12710e6c646129, 0x1c7), (0xf4260e27112f4736323, 0x1c8), (0xf4260e2710e6c646038, 0x1c9), (0xf7860e2710f1c646229, 0x0), (0xf787093071388646229, 0x0), (0xf7860e2d41388736323, 0x0), (0xf7860e2710f1c64622b, 0x0), (0xf7860e2710fb4736323, 0x0), (0xfbe60e2710f1c736323, 0x0), (0xf7860e2710f1c64622d, 0x0), (0xf7860e2710f40736323, 0x0), (0xf7861f2710f1c736323, 0x0), (0xf78709354938878e323, 0x0), (0xf787092710f1c64626f, 0x0), (0x104a709307138878e323, 0x0), (0xe1260e2710f1c64628c, 0x0), (0xf787a130712a478e323, 0x0), (0xf787a12e8138878e323, 0x0), (0xf42763307138878e323, 0x0), (0xf787a13071388744323, 0x0), (0xf7860e25c0f1c6460a7, 0x0), (0xf7860e1e38c8c3820a7, 0x18a), (0xf7870932a138878e323, 0x0), (0xf78709271118478e323, 0x0), (0xff2709307138878e323, 0x0), (0xe1260e278938878e323, 0x0), (0xf7860e2710f1c646178, 0x0)] : List MemoNode).getD (i - 2624) (0, 0)
def nodes5_2656 (i : Nat) : MemoNode := ([(0xf787a13071388742323, 0x0), (0xf4272f307138878e323, 0x0), (0xf784e21e38c8c2ba0c7, 0x19f), (0xfc0709307138878e323, 0x0), (0xe12624307138878e323, 0x0), (0xf7860e2710f1c646095, 0x0), (0x107c6e4307138878e323, 0x1ca), (0xf787a13071388738323, 0x0), (0xf787a12e0938878e323, 0x0), (0xf78717307138878e323, 0x0), (0xc1c4e21e38c8c1b0065, 0x1ca), (0xf78709310138878e323, 0x0), (0xf787092f5138878e323, 0x0), (0xf78709312938878e323, 0x0), (0xf787092f0138878e323, 0x0), (0xf78767307138878e323, 0x0), (0xf7870927e919078e323, 0x0), (0xf7870927e8f1c646136, 0x0), (0xf7860e27e923878e323, 0x0), (0xe1260e27e93e878e323, 0x0), (0xe1260e27e8f1c64603a, 0x0), (0xf7870931793f478e323, 0x0), (0xf787092e813f478e323, 0x0), (0xf9470930713f478e323, 0x0), (0xec670930713f478e323, 0x0), (0xf7860e27e8c8c42a090, 0x1cb), (0xf7870927e913878e323, 0x0), (0xf7870927e8f1c646129, 0x0), (0xf7860e27e8f1c6460a7, 0x0), (0xe1260e27e92f478e323, 0x0), (0xe1260e27e8f1c646038, 0x0), (0xf78709271119078e323, 0x0)] : List MemoNode).getD (i - 2656) (0, 0)
def nodes5_2688 (i : Nat) : MemoNode := ([(0xf787092710f1c646136, 0x0), (0xe1260e27d138878e323, 0x0), (0xe1260e2710f1c64603a, 0x0), (0xf7860e2548f1c646215, 0x39a1cc), (0xf78709254911c78e323, 0x0), (0xf787092548f1c646123, 0x0), (0xf7860e2548f1c646076, 0x1ce), (0xe1260e254929478e323, 0x0), (0xe1260e2548f1c646036, 0x0), (0xf787b530712a478e323, 0x0), (0xf7860e2548f1c646152, 0x1cf), (0x10787bc30712a478e323, 0x0), (0xf7860e2548f1c64605e, 0x1d0), (0xf7870931792a478e323, 0x0), (0xf787092e812a478e323, 0x0), (0xf9470930712a478e323, 0x0), (0xec670930712a478e323, 0x0), (0xf7860e2548c8c42a090, 0x1d1), (0xf78709271111c78e323, 0x0), (0xf787092710f1c646123, 0x0), (0xe1260e271129478e323, 0x0), (0xe1260e2710f1c646036, 0x0), (0xf78709254913878e323, 0x0), (0xf787092548f1c646129, 0x0), (0xf7860e2548f1c6460a7, 0x1ce), (0xe1260e25e92a478e323, 0x0), (0xe1260e2548f1c646038, 0x0), (0xf78709271117478e323, 0x0), (0xf7862f271123878e323, 0x0), (0xf7862f2710f1c6460a7, 0x0), (0xe1262f27112f478e323, 0x0), (0xe1262f2710f1c646038, 0x0)] : List MemoNode).getD (i - 2688) (0, 0)
def nodes5_2720 (i : Nat) : MemoNode := ([(0xf94709317938878e323, 0x0), (0xec6709317938878e323, 0x0), (0xf7862f2710c8c42a090, 0x1d2), (0xf785d02710f1c646215, 0x3a61a9), (0xf787092710f1c646139, 0x0), (0xf785d0271123878e323, 0x0), (0xf785d02710f1c6460a7, 0x0), (0xe125d027112f478e323, 0x0), (0xe125d02710f1c646038, 0x0), (0xf785d02710f1c646152, 0x1d4), (0x10787bc2e8138878e323, 0x0), (0xf785d02710f1c64605e, 0x1bb), (0xf947092e8138878e323, 0x0), (0xec67092e8138878e323, 0x0), (0xf785d02710c8c42a090, 0x1d5), (0xf787b52e8138878e323, 0x0), (0xf7870930713f078e323, 0x0), (0xf7870930712a878e323, 0x0), (0xf78709317138878e323, 0x0), (0xf787092e8938878e323, 0x0), (0xf94709271113878e323, 0x0), (0xf947092710f1c646129, 0x0), (0xf9460e271123878e323, 0x0), (0xf9460e2710f1c6460a7, 0x0), (0xe1260e27112fc78e323, 0x0), (0xf9460e2710c8c42a090, 0x1d6), (0xf78709307138c78e323, 0x0), (0xf78709307137c78e323, 0x0), (0xf78709307938878e323, 0x0), (0xf78709305938878e323, 0x0), (0xec660e2710f1c646215, 0x3b01d7), (0xec6709271113878e323, 0x0)] : List MemoNode).getD (i - 2720) (0, 0)
def nodes5_2752 (i : Nat) : MemoNode := ([(0xec67092710f1c646129, 0x0), (0xec660e271123878e323, 0x0), (0xec660e2710f1c6460a7, 0x0), (0xe1260e2710f1c64608c, 0x0), (0xf6a763307138878e323, 0x0), (0xec660e2710f1c646152, 0x1d9), (0xece763307138878e323, 0x0), (0xec660e2710f1c64605e, 0x1da), (0xec660e2710c8c42a090, 0x1db), (0x1078763307138878e323, 0x0), (0xf7860e2710c8c452090, 0x3b61d60ea87483a21cb), (0xf7860e2710c8c452215, 0xef87783ba1dc), (0xf786742710c8c42a090, 0x1dc), (0xf784e21c28c8c42a090, 0x1dd), (0x101060e2710c8c42a090, 0x1de), (0xc1c4e21ee0c8c42a090, 0x1df), (0xf784e22270c8c42a090, 0x1c6), (0xf784e21918854252090, 0x1c7), (0xc1c4e225e8c8c42a090, 0x1c8), (0xc1c4e21918854120038, 0x1c9), (0xf786742710f1c646090, 0x75c3981a9), (0x101060e2710f1c646090, 0x7603a61cd), (0xf78709271119478e323, 0x0), (0xf787092710f1c64613a, 0x0), (0xf7860e2710f68646090, 0x1ce), (0xe1260e27d938878e323, 0x0), (0xe1260e2710f1c646094, 0x0), (0xf7860e2710c8c438090, 0x0), (0xfbe60e2710f1c646090, 0x7643a81cf), (0xf7860e2710c8c448090, 0x0), (0xf7861f2710f1c646090, 0x7683a01bb), (0xf7860e2a3123878e323, 0x0)] : List MemoNode).getD (i - 2752) (0, 0)
def nodes5_2784 (i : Nat) : MemoNode := ([(0xf78709297938878e323, 0x0), (0xf787092710f1c646142, 0x0), (0xe1260e2a2138878e323, 0x0), (0xe1260e2710f1c646041, 0x0), (0xf787092710f1c6b0323, 0x0), (0xf787092710f1c64610b, 0x0), (0xe1260e2710f1c6c4323, 0x0), (0xe1260e2710f1c646021, 0x0), (0xf7860e2470f1c6c6323, 0x0), (0xf7870927111c478e323, 0x3c21e0), (0xf78674271123878e323, 0x0), (0xf786742710f1c6460a7, 0x1e0), (0xe1267427112f478e323, 0x1e1), (0xe126742710f1c646038, 0x0), (0xf786742710f1c6460c7, 0x1e2), (0xf786e433a138878e323, 0x0), (0xf786742710f1c6460d8, 0x1ac), (0x101070933a138878e323, 0x0), (0xe126742710f7078e323, 0x0), (0xf786742de938878e323, 0x0), (0xf787092710f1c646201, 0x0), (0xf784e22470f1c70a323, 0x0), (0xf784e21e38e146460a7, 0x0), (0xe124e225e8f1c70a323, 0x0), (0xe124e21e38e14646038, 0x0), (0x10107092710f1c70a323, 0x0), (0xe124e21ee0f1c70a323, 0x0), (0xf78709339938878e323, 0x0), (0xf787092710f1c70c323, 0x0), (0x1010709271113878e323, 0x1e3), (0x10107092710f1c646129, 0x0), (0x101060e271123878e323, 0x0)] : List MemoNode).getD (i - 2784) (0, 0)
def nodes5_2816 (i : Nat) : MemoNode := ([(0x101060e2710f1c6460a7, 0x1e4), (0xe1260e271132878e323, 0x3c81e3), (0x101060e2de938878e323, 0x0), (0x101060e2710f1c6460c7, 0x1e5), (0x10106f0307138878e323, 0x0), (0x101060e2710f1c6460d8, 0x1e6), (0x10106e4307138878e323, 0x0), (0xf78709309938878e323, 0x0), (0xf78709301138878e323, 0x0), (0xe1260e2710f1c6461fb, 0x0), (0xe124e22270f7078e323, 0x0), (0xe124e21ee0f1c646129, 0x0), (0xc1c4e22470f7078e323, 0x0), (0xc1c4e21ee0f1c6460a7, 0x0), (0xf7870929b138878e323, 0x0), (0xf787092710f1c646230, 0x0), (0xf7860e2710c8c42a19f, 0x0), (0xe1260e2a2938878e323, 0x0), (0xe1260e2710f1c646216, 0x0), (0xf7860e2710c8c42a117, 0x0), (0xe5e60e2710f1c646215, 0x3ca1e2), (0xf7860e2710c8c42a093, 0x0), (0xf785c12710f1c646215, 0x3cc1ac), (0xf78709307105078e323, 0x50), (0xf787093070f1c6461a5, 0x0), (0xf78709271109878e323, 0x0), (0xf787092710f1c64611e, 0x0), (0xf7860e27110bc78e323, 0x0), (0xf7860e2710f1c64609c, 0x0), (0x10607093071388766323, 0x1e7), (0xe1260e2710c8c43c025, 0x1e7), (0xf787092d7113878e323, 0x0)] : List MemoNode).getD (i - 2816) (0, 0)
def nodes5_2848 (i : Nat) : MemoNode := ([(0xf7860e2d7123878e323, 0x0), (0xe1260e2d712f478e323, 0x0), (0xf787092cd938878e323, 0x0), (0xf787092710f1c64614e, 0x0), (0xf7860e2d2138878e323, 0x0), (0xf7860e2710f1c6460c3, 0x0), (0xf787092270f1c6461fe, 0x0), (0xf7860e2470f1c6461fe, 0x0), (0xe1260e25e8f1c6461fe, 0x0), (0xf78762307138878e323, 0x0), (0xf7860e2710fa478e323, 0x0), (0xe124e21e38c8c418163, 0x196), (0xf7870933a938878e323, 0x0), (0xf787092710f1c708323, 0x0), (0xc1c4e21e38c8c42e0d8, 0x1c1), (0xe1267a2710f1c766323, 0x0), (0xece60e2710f1c766323, 0x0), (0xe1260e2710ecc64631e, 0x0), (0x7093071388646226, 0xf787b83da1ec0f587a83d21e8), (0xe1260e2710ecc646226, 0x0), (0x10607093071388646226, 0x0), (0x10607092711138766323, 0x1ec), (0x10607092710ecc646129, 0x1ed), (0x106060e2711238766323, 0x1ee), (0x106060e2710ecc6460a7, 0x1ef), (0xe1260e2710f1c646226, 0x0), (0xf787093071388646226, 0x0), (0xe1260e2d69388766323, 0x0), (0xe1260e2710f1c646227, 0x0), (0xe1260e2710fbc766323, 0x0), (0xe6660e2710f1c766323, 0x0), (0xe1260e2710f1c646228, 0x0)] : List MemoNode).getD (i - 2848) (0, 0)
def nodes5_2880 (i : Nat) : MemoNode := ([(0xe1260e2710f74766323, 0x0), (0xe126382710f1c766323, 0x0), (0xf78709359938878e323, 0x0), (0xf787092710f1c64626b, 0x0), (0xf78791307138878e323, 0x0), (0xf7860e2710f1c64627c, 0x0), (0x1060709307133078e323, 0x0), (0x10607092fa938878e323, 0x0), (0x10606f0307138878e323, 0x0), (0x1060709307138876c323, 0x0), (0xe1260e26c8f1c646038, 0x0), (0xe1260e1e38c8c390038, 0x18d), (0xf7870932d938878e323, 0x0), (0xf78709271115078e323, 0x0), (0xf78751307138878e323, 0x0), (0xf7860e271125078e323, 0x0), (0xe1260e2710f1c646172, 0x0), (0x1060709307138876a323, 0x0), (0x10606ea307138878e323, 0x0), (0xe124e21e38c8c2d4050, 0x1a0), (0xf78734307138878e323, 0x0), (0xf7860e2e1138878e323, 0x0), (0xe1260e2710f1c6460e7, 0x0), (0x10607093071388768323, 0x0), (0x10607092f6938878e323, 0x0), (0xc1c4e21e38c8c1be05e, 0x1ca), (0xf7870931c938878e323, 0x0), (0xf787092df138878e323, 0x0), (0xf78709276115c78e323, 0x0), (0xf787092760f1c64612b, 0x0), (0xf7860e276125c78e323, 0x0), (0xf7860e2760f1c6460a9, 0x0)] : List MemoNode).getD (i - 2880) (0, 0)
def nodes5_2912 (i : Nat) : MemoNode := ([(0xe1260e27612f478e323, 0x0), (0xf7870930e13b078e323, 0x0), (0xf787092fa93b078e323, 0x0), (0xf7871730713b078e323, 0x0), (0xf786f030713b078e323, 0x0), (0xe1260e2760c8c43c025, 0x1f0), (0xf78709276113878e323, 0x0), (0xf787092760f1c646129, 0x0), (0xf7860e276123878e323, 0x0), (0xf7860e2760f1c6460a7, 0x0), (0xe1260e2760f1c646038, 0x0), (0xf78709271115c78e323, 0x0), (0xf787092710f1c64612b, 0x0), (0xf7860e271125c78e323, 0x0), (0xf7860e2710f1c6460a9, 0x0), (0xe1260e2660f1c64621e, 0x3e41f1), (0xf78709266113078e323, 0x0), (0xf787092660f1c646127, 0x0), (0xf7860e266123078e323, 0x0), (0xf7860e2660f1c6460a5, 0x0), (0xe1260e2660f1c64600e, 0x1f3), (0x1070709307133078e323, 0x0), (0xe1260e2660f1c646163, 0x1f4), (0x1078709307133078e323, 0x0), (0xe1260e2660f1c6460d8, 0x1f5), (0xf7870930e133078e323, 0x0), (0xf787092fa933078e323, 0x0), (0xf78717307133078e323, 0x0), (0xf786f0307133078e323, 0x0), (0xe1260e2660c8c43c025, 0x1f6), (0xf78709271113078e323, 0x0), (0xf787092710f1c646127, 0x0)] : List MemoNode).getD (i - 2912) (0, 0)
def nodes5_2944 (i : Nat) : MemoNode := ([(0xf7860e271123078e323, 0x0), (0xf7860e2710f1c6460a5, 0x0), (0xf78709266113878e323, 0x0), (0xf787092660f1c646129, 0x0), (0xf7860e266123878e323, 0x0), (0xf7860e2660f1c6460a7, 0x0), (0xe1260e2660f1c646038, 0x1f3), (0xf78709271114478e323, 0x0), (0xf7861c271123878e323, 0x0), (0xf7861c2710f1c6460a7, 0x0), (0xe1261c27112f478e323, 0x0), (0xe1261c2710f1c646038, 0x0), (0xf7871730e138878e323, 0x0), (0xf786f030e138878e323, 0x0), (0xe1261c2710c8c43c025, 0x1f7), (0xe125f52710f1c64621e, 0x3f01af), (0xf787092710f1c64612e, 0x0), (0xf785f5271123878e323, 0x0), (0xf785f52710f1c6460a7, 0x0), (0xe125f527112f478e323, 0x0), (0xe125f52710f1c646038, 0x0), (0xe125f52710f1c646163, 0x1f9), (0x10787092fa938878e323, 0x0), (0xe125f52710f1c6460d8, 0x1be), (0xf787172fa938878e323, 0x0), (0xf786f02fa938878e323, 0x0), (0xe125f52710c8c43c025, 0x1fa), (0x10707092fa938878e323, 0x0), (0xf78717271113878e323, 0x0), (0xf787172710f1c646129, 0x0), (0xf7860e271124078e323, 0x0), (0xe2e60e27112f478e323, 0x0)] : List MemoNode).getD (i - 2944) (0, 0)
def nodes5_2976 (i : Nat) : MemoNode := ([(0xe2e60e2710f1c646038, 0x0), (0xe2e60e2710c8c43c025, 0x1fb), (0xde060e2710f1c64621e, 0x3f81d8), (0xf786f0271113878e323, 0x0), (0xf786f02710f1c646129, 0x0), (0xf7860e2710f1c6460ac, 0x0), (0xde060e27112f478e323, 0x0), (0xde060e2710f1c646038, 0x0), (0x10706f0307138878e323, 0x0), (0xde060e2710f1c646163, 0x1e5), (0xde060e2710f1c6460d8, 0x1fd), (0xde060e2710c8c43c025, 0x1fe), (0x10786f0307138878e323, 0x0), (0xe1260e2710c8c44c025, 0x3fc1fb0fd07dc3ec1f0), (0xe1260e2710c8c44c21e, 0x10108044001ff), (0xe1267a2710c8c43c025, 0x1ff), (0xe124e21c00c8c43c025, 0x200), (0xece60e2710c8c43c025, 0x201), (0xc1c4e21d00c8c43c025, 0x202), (0xe124e22270c8c43c025, 0x1ec), (0xe124e21918878252025, 0x1ed), (0xc1c4e22470c8c43c025, 0x1ee), (0xc1c4e2191887814e025, 0x1ef), (0xe1267a2710f1c646025, 0x7f03e21af), (0xece60e2710f1c646025, 0x7e03e41d8), (0xf78709271116078e323, 0x0), (0xf787092710f1c64612f, 0x0), (0xf7860e271126078e323, 0x0), (0xf7860e2710f1c6460ad, 0x0), (0xe1260e2710f38646025, 0x1f3), (0xe1260e2710c8c444025, 0x0), (0xe6660e2710f1c646025, 0x7e43e81e5)] : List MemoNode).getD (i - 2976) (0, 0)
def nodes5_3008 (i : Nat) : MemoNode := ([(0xe1260e2710c8c448025, 0x0), (0xe126382710f1c646025, 0x7f43ea1be), (0xe1260e2a412f478e323, 0x0), (0xf78709298938878e323, 0x0), (0xf787092710f1c646143, 0x0), (0xf7860e29f938878e323, 0x0), (0xf7860e2710f1c6460b8, 0x0), (0xf787092710f1c6ac323, 0x0), (0xf787092710f1c646109, 0x0), (0xf7860e2710f1c6b6323, 0x0), (0xf7860e2710f1c64608b, 0x0), (0xe1260e25e8f1c6c0323, 0x0), (0xf7870927111d078e323, 0x408203), (0xf7867a271123878e323, 0x203), (0xf7867a2710f1c6460a7, 0x0), (0xe1267a27112f478e323, 0x0), (0xe1267a2710f1c646038, 0x204), (0xe1267a2710f1c646050, 0x205), (0xe126e433d138878e323, 0x0), (0xe1267a2710f1c64605e, 0x1b2), (0xf7876733d138878e323, 0x0), (0xf7867a2710f1c740323, 0x0), (0xe1267a2f4938878e323, 0x0), (0xf787092710f1c646202, 0x0), (0xf784e22470f1c700323, 0x0), (0xf784e21e38e006460a7, 0x0), (0xe124e225e8f1c700323, 0x0), (0xe124e21e38e00646038, 0x0), (0xf787672710f1c700323, 0x0), (0xf784e21e38e80700323, 0x0), (0xf78767271113878e323, 0x206), (0xf787672710f1c646129, 0x0)] : List MemoNode).getD (i - 3008) (0, 0)
def nodes5_3040 (i : Nat) : MemoNode := ([(0xf7860e271129c78e323, 0x40e206), (0xece60e27112f478e323, 0x0), (0xece60e2710f1c646038, 0x207), (0xece60e2f4938878e323, 0x0), (0xece60e2710f1c646050, 0x1d9), (0xece60e2710f1c64605e, 0x208), (0xece6e4307138878e323, 0x0), (0xf7860e2710f1c6461ff, 0x0), (0xf784e22270f1c740323, 0x0), (0xf784e21e38e80646129, 0x0), (0xc1c4e225e8f1c740323, 0x0), (0xc1c4e21e38e80646038, 0x0), (0xf7870929c138878e323, 0x0), (0xf787092710f1c646231, 0x0), (0xf7860e2a1938878e323, 0x0), (0xf7860e2710f1c64622a, 0x0), (0xe1260e2710c8c43c19d, 0x0), (0xe1260e2710c8c43c112, 0x0), (0xdd460e2710f1c64621e, 0x40a1d9), (0xe1260e2710c8c43c093, 0x0), (0xe125ed2710f1c64621e, 0x4101b2), (0xf78709271113883e323, 0x0), (0xf787092711138646250, 0x0), (0xf7877f271113878e323, 0x0), (0xf784e22270f1c6462a9, 0x0), (0x1036709271113878e323, 0x0), (0xe124e22270f1c6462aa, 0x0), (0xf787092bf138878e2e6, 0x209), (0xf7870927111386da323, 0x74), (0xf787092711138646204, 0x0), (0xf7857a271113878e323, 0x0), (0xf784e22270f1c6460bd, 0x0)] : List MemoNode).getD (i - 3040) (0, 0)
def nodes5_3072 (i : Nat) : MemoNode := ([(0xe1257c271113878e323, 0x0), (0xe124e22270f1c646046, 0x0), (0xf787092710f1c4a2197, 0x209), (0xf787092d013886aa323, 0x20a), (0xf78744271113878e323, 0x0), (0xf78535271113878e323, 0x0), (0xfe0709271113878e323, 0x0), (0xe12537271113878e323, 0x0), (0xf787092710c8c3ee1a1, 0x20a), (0xf7875c271113878e323, 0x0), (0xf784e22270ffc78e323, 0x0), (0x1004709271113878e323, 0x0), (0xe124e2227100078e323, 0x0), (0xf787092270f1c646305, 0x0), (0xf787092270fa078e323, 0x0), (0xf787092270f1c646129, 0x0), (0xf784e22470f1c646129, 0x0), (0xf784e21e38c8c2520a7, 0x0), (0xe124e225e8f1c646129, 0x0), (0xe124e21e38c8c252038, 0x0), (0xf7848e2270f1c646129, 0x0), (0xf7844e1e38c8c2520a7, 0x0), (0xe124bd2270f1c646129, 0x0), (0xe1244e1e38c8c252038, 0x0), (0xf787092270f1c64613e, 0x0), (0xf787a5271110478e323, 0x20b), (0xf7870927111387ae323, 0x0), (0xf787092711138748323, 0x0), (0xf78709250113878e323, 0x0), (0xf96709271113878e323, 0x0), (0xea6709271113878e323, 0x0), (0xf784e21e38c8c3ba09e, 0x20b)] : List MemoNode).getD (i - 3072) (0, 0)
def nodes5_3104 (i : Nat) : MemoNode := ([(0xff6709271113878e323, 0x20c), (0xe124e2235113878e323, 0x0), (0xf787092270f1c646132, 0x0), (0x1064709271112478e323, 0x20d), (0xf787092711138798323, 0x0), (0xf787092711138770323, 0x0), (0xf78709262913878e323, 0x0), (0xf78718271113878e323, 0x0), (0xf786ed271113878e323, 0x0), (0xe124e21e38c8c3c0030, 0x20d), (0xf78754271113878e323, 0x20e), (0xf784e2227111478e323, 0x0), (0xf7848e2270f1c6460a7, 0x0), (0xf784e22270f1c6460a7, 0x0), (0x4bd247113878e323, 0x0), (0x9c44bd247113878e323, 0x0), (0xf784bd247113878e323, 0x0), (0x9c448e2270f1c646038, 0x20f), (0xf7848e2270f1c6461c5, 0x20f), (0xf787aa247113878e323, 0x422210), (0xe124bd247113878e323, 0x0), (0xf787092710f1c6461de, 0x0), (0xf4c709271113878e323, 0x211), (0xe124e22270f1c646067, 0x0), (0xf784e2247113878e323, 0x20f), (0x9c44bd2270f1c6460a7, 0x20f), (0x9c444e1e38c8c14e038, 0x0), (0xf7844e1e38c8c3740a7, 0x210), (0xf78709327938878e323, 0x0), (0xfee709271113878e323, 0x0), (0xe12502271113878e323, 0x0), (0xe124bd2270f1c6461ba, 0x20f)] : List MemoNode).getD (i - 3104) (0, 0)
def nodes5_3136 (i : Nat) : MemoNode := ([(0xe124bd2270f1c646038, 0x0), (0xe124e22270f1c646038, 0x0), (0x106870925e913878e323, 0x426212), (0xf787092710f1c6461e1, 0x0), (0xf786ff271113878e323, 0x213), (0xf784e22270f1c6460e1, 0x0), (0xe124e225e913878e323, 0x20f), (0xe1244e1e38c8c38a038, 0x212), (0xf7870932c138878e323, 0x0), (0xf7874f271113878e323, 0x0), (0xf784e224d913878e323, 0x0), (0x10786e4271113878e323, 0x42a214), (0xf7870926f113878e323, 0x214), (0xf787092270f1c6461cc, 0x0), (0xf78709271116c78e323, 0x0), (0xf78709271112878e323, 0x0), (0x9c444e1e38c8c1b005e, 0x215), (0xf7870927111ac78e323, 0x0), (0xf78709271110878e323, 0x0), (0xf7870930713886da323, 0x75), (0xf787093071388646204, 0x0), (0xf7860e2bd138878e323, 0x0), (0xf7860e2710f1c6460bd, 0x0), (0xe1260e2be138878e323, 0x0), (0xe1260e2710f1c646046, 0x0), (0xf78744307138878e323, 0x0), (0xf7860e29a938878e323, 0x0), (0xfe0709307138878e323, 0x0), (0xe1260e29b938878e323, 0x0), (0xf7870936c113878e323, 0x216), (0xf787091e38c8c358129, 0x216), (0xf78747271113878e323, 0x0)] : List MemoNode).getD (i - 3136) (0, 0)
def nodes5_3168 (i : Nat) : MemoNode := ([(0xf7851a271113878e323, 0x0), (0xfe6709271113878e323, 0x0), (0xe12521271113878e323, 0x0), (0xf78747307138878e323, 0x0), (0xf7860e28d138878e323, 0x0), (0xfe6709307138878e323, 0x0), (0xe1260e290938878e323, 0x0), (0xf787b5271110478e323, 0x217), (0xf787a52de938878e323, 0x218), (0xf787092f1938878e323, 0x0), (0xf7870930713887ae323, 0x0), (0xf787093071388748323, 0x0), (0xf96709307138878e323, 0x0), (0xea6709307138878e323, 0x0), (0xf784e21e38c8c2a409e, 0x218), (0xf7870927111a078e323, 0x0), (0xff6709307138878e323, 0x0), (0xe1260e27111a878e323, 0x0), (0xf784e21e38c8c3ba0c7, 0x217), (0x1070709271112478e323, 0x219), (0x10647092f4938878e323, 0x21a), (0xf78709302138878e323, 0x0), (0xf787093071388798323, 0x0), (0xf787093071388770323, 0x0), (0xf78718307138878e323, 0x0), (0xf786ed307138878e323, 0x0), (0xe124e21e38c8c2c6030, 0x21a), (0xf78709271116878e323, 0x0), (0xf78754307138878e323, 0x0), (0xf7860e271111478e323, 0x0), (0xe124e21e38c8c3c0050, 0x219), (0xf787092270f1c646309, 0x0)] : List MemoNode).getD (i - 3168) (0, 0)
def nodes5_3200 (i : Nat) : MemoNode := ([(0xf787092270f1c646212, 0x0), (0x7bc3848f1c6461d9, 0x0), (0xf787092270f1c6461d9, 0x0), (0xf7870936c0f1c6461d9, 0x10f087443821b), (0xf786d8367113878e323, 0x43e21b), (0xf786d82270f1c6460d5, 0x21c), (0xe126d836a113878e323, 0x43e21d), (0xe126d82270f1c64605b, 0x21e), (0xf787092710f1c6461d9, 0x1118888442220), (0xf786d8247113878e323, 0x448220), (0xf786d82270f1c6460a7, 0x221), (0xe126d825e913878e323, 0x44a222), (0xe126d82270f1c646038, 0x223), (0xf786ce271113878e323, 0x225), (0xf784e22270f1c6460d5, 0x0), (0xe126d4271113878e323, 0x224), (0xe124e22270f1c64605b, 0x0), (0xf787093070f1c6461d9, 0x0), (0xc1c4bd247113878e323, 0x0), (0xf78709369113878e323, 0x0), (0xf78709280913878e323, 0x0), (0xf9a709271113878e323, 0x0), (0xe5e709271113878e323, 0x0), (0xfbe709271113878e323, 0x20c), (0xe12634271113878e323, 0x0), (0xf7870936b113878e323, 0x0), (0xf78709276913878e323, 0x0), (0xf7871a271113878e323, 0x0), (0xf786ea271113878e323, 0x0), (0xf78733271113878e323, 0x20e), (0xf785c5271113878e323, 0x0), (0xf786ce2710f1c646129, 0x0)] : List MemoNode).getD (i - 3200) (0, 0)
def nodes5_3232 (i : Nat) : MemoNode := ([(0xf784e21e38c8c2520d5, 0x0), (0xe126d42710f1c646129, 0x0), (0xe124e21e38c8c25205b, 0x0), (0xf7860e2710f1c6461b0, 0x0), (0xda860e271123878e323, 0x224), (0xc1c4e22470f1c64605b, 0x0), (0xf786d0307138878e323, 0x0), (0xda860e2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e05b, 0x0), (0xe1260e2710f1c6461ae, 0x0), (0xd9c60e27112f478e323, 0x225), (0xc1c4e225e8f1c6460d5, 0x0), (0xe126d5307138878e323, 0x0), (0xd9c60e2710f1c646038, 0x0), (0xc1c4e21e38c8c1aa038, 0x0), (0xf7860e2710f1c6460d5, 0x0), (0xda86ce307138878e323, 0x21f), (0xd9c60e2710f1c64605b, 0x0), (0xf787092710f1c646160, 0x0), (0xf74709307138878e323, 0x0), (0xe1260e2710f1c64606c, 0x0), (0xf786ce307138878e323, 0x0), (0xda860e2710f1c6460d5, 0x0), (0xc1c4e21e38c8c1aa05b, 0x0), (0xf78709328938878e323, 0x0), (0xfa2709307138878e323, 0x0), (0xe126d9307138878e323, 0x0), (0xe1260e2710f1c64605b, 0x0), (0xf787092710f1c64616c, 0x0), (0xf78708307138878e323, 0x0), (0xf7860e2710f1c6460e6, 0x0), (0xe126d4307138878e323, 0x0)] : List MemoNode).getD (i - 3232) (0, 0)
def nodes5_3264 (i : Nat) : MemoNode := ([(0xf7870932c938878e323, 0x0), (0xf7871e307138878e323, 0x0), (0xf786cf307138878e323, 0x0), (0xf787092710f1c672102, 0x226), (0xf787092710f78646129, 0x0), (0xf787092710e54646129, 0x0), (0xf787222710f1c646129, 0x0), (0xf786b82710f1c646129, 0x0), (0xfa87092710f1c646129, 0x0), (0xe126ba2710f1c646129, 0x0), (0xf787092710f1c60a0f6, 0x44c0c3), (0xf787862710f1c646129, 0x94), (0xf784e21e38c8c52c129, 0x0), (0x10427092710f1c646129, 0xa1), (0xe124e21e38c8c52e129, 0x0), (0xf787282710f1c646129, 0x0), (0xf786802710f1c646129, 0x0), (0xfb27092710f1c646129, 0x0), (0xe126822710f1c646129, 0x0), (0xf787092710fa0646108, 0x44e1a4), (0xf784e21f20f1c646129, 0x0), (0xf784e21e38c8c252097, 0x1b8), (0xe124e21f30f1c646129, 0x0), (0xe124e21e38c8c252029, 0x1bc), (0xf787092710e206460f2, 0x227), (0xf787092710f94646129, 0x0), (0xf787092710e28646129, 0x0), (0xf787092300f1c646129, 0x0), (0xfba7092710f1c646129, 0x0), (0xe1265d2710f1c646129, 0x0), (0xf7872e2710f1c646120, 0x228), (0xe587092710f1c646129, 0x0)] : List MemoNode).getD (i - 3264) (0, 0)
def nodes5_3296 (i : Nat) : MemoNode := ([(0xe124e21e38c8c252060, 0x0), (0xf7870925d0f1c646129, 0x0), (0xf7864b2710f1c64606f, 0x228), (0xf787092710f9c646129, 0x0), (0xf787092710e24646129, 0x0), (0xf787092298f1c646129, 0x0), (0xf7872d2710f1c646129, 0x0), (0xf7864c2710f1c646129, 0x0), (0xfbc7092710f1c646125, 0x229), (0xf786e92710f1c646129, 0x0), (0xf784e21e38c8c2520da, 0x0), (0xf7870926d8f1c646129, 0x0), (0xe126552710f1c646007, 0x229), (0xf7848e1e38c8c2520a7, 0x0), (0x9c44bd2470f1c646129, 0x20f), (0x9c448e1e38c8c252038, 0x0), (0xf787aa2470f1c646129, 0x22a), (0xf4c7092710f1c646129, 0x0), (0xe124e21e38c8c252067, 0x0), (0x9c44bd1e38c8c2520a7, 0x0), (0x9c43c719184a414e038, 0x0), (0xf783c719186e82520a7, 0x22a), (0xfee7092710f1c646129, 0x0), (0xe125022710f1c646129, 0x0), (0xe124bd1e38c8c252038, 0x0), (0x106870925e8f1c646129, 0x22b), (0xf786ff2710f1c646129, 0x0), (0xf784e21e38c8c2520e1, 0x0), (0xe123c71918714252038, 0x22b), (0xf7874f2710f1c646129, 0x0), (0xf784e224d8f1c646129, 0x0), (0x10786e42710f1c646129, 0x22c)] : List MemoNode).getD (i - 3296) (0, 0)
def nodes5_3328 (i : Nat) : MemoNode := ([(0xf787092710f1c646134, 0x0), (0xf787092710f1c646126, 0x0), (0x9c43c719184a41b005e, 0x22c), (0xf787092710f1c646140, 0x0), (0xf787092710f1c646121, 0x0), (0xf78786307138878e323, 0x0), (0xf7860e2710f1c646296, 0x0), (0x1042709307138878e323, 0x0), (0xe1260e2710f1c646297, 0x0), (0xf7860e2710f9078e323, 0x0), (0xf7860e2710f1c646097, 0x0), (0xe1260e2710f9878e323, 0x0), (0xe1260e2710f1c646029, 0x0), (0xf7870930713887ca323, 0x0), (0xf787093071388714323, 0x0), (0xfba709307138878e323, 0x0), (0xe1265d307138878e323, 0x0), (0xf784e21e38c8c2400c7, 0x22d), (0xf7872e2710f1c646152, 0x22e), (0xe58709307138878e323, 0x0), (0xe1260e2710f1c646060, 0x0), (0xf785bd2710f1c64606f, 0x22e), (0xf787b5325938878e323, 0x22d), (0xf7870930713887ce323, 0x0), (0xf787093071388712323, 0x0), (0xf7872d307138878e323, 0x0), (0xf7864c307138878e323, 0x0), (0xe124e21e38c8c24a050, 0x22f), (0xfbc7092710f1c646163, 0x230), (0xf786e9307138878e323, 0x0), (0xf7860e2710f1c6460da, 0x0), (0xe125e92710f1c646007, 0x230)] : List MemoNode).getD (i - 3328) (0, 0)
def nodes5_3360 (i : Nat) : MemoNode := ([(0x107070932a938878e323, 0x22f), (0xf787091e38c8c3b2129, 0x0), (0xf787091e38c8c3b21ac, 0x11a08cc464231), (0xf787471e38c8c358129, 0x231), (0xf7851a1e38c8c358129, 0x232), (0xfe67091e38c8c358129, 0x233), (0xe125211e38c8c358129, 0x234), (0xf787472710f1c646129, 0x0), (0xf7851a2710f1c646129, 0x0), (0xfe67092710f1c646129, 0x0), (0xe125212710f1c646129, 0x0), (0xf7848e1e38c8c358129, 0x220), (0xf783c719186b02520a7, 0x221), (0xe124bd1e38c8c358129, 0x222), (0xe123c719186b0252038, 0x223), (0xf787091e38c8c386129, 0x0), (0xf9a7092710f1c646129, 0x0), (0xe5e7092710f1c646129, 0x0), (0xf787092900f1c646129, 0x0), (0xfbe7092710f1c646129, 0x0), (0xe126342710f1c646129, 0x0), (0xf787091e38c8c394129, 0x0), (0xf7871a2710f1c646129, 0x0), (0xf786ea2710f1c646129, 0x0), (0xf787092910f1c646129, 0x0), (0xf787332710f1c646129, 0x0), (0xf785c52710f1c646129, 0x0), (0xfe4709307138878e323, 0x0), (0xe1260e291938878e323, 0x0), (0xe8e60e27112f478e323, 0x0), (0xe8e60e2710f1c646038, 0x0), (0xfe6747307138878e323, 0x0)] : List MemoNode).getD (i - 3360) (0, 0)
def nodes5_3392 (i : Nat) : MemoNode := ([(0xe8e60e290938878e323, 0x0), (0xf80709307138878e323, 0x0), (0xf56709307138878e323, 0x0), (0xc1c51a27112f478e323, 0x0), (0xc1c51a2710f1c646038, 0x0), (0xfe660e28d138878e323, 0x0), (0xc1c52128d138878e323, 0x0), (0xf78746307138878e323, 0x0), (0xf7860e28d938878e323, 0x0), (0xfe660e271123878e323, 0x0), (0xfe660e2710f1c6460a7, 0x0), (0xf7870d307138878e323, 0x0), (0xf78700307138878e323, 0x0), (0xc1c521271123878e323, 0x0), (0xc1c5212710f1c6460a7, 0x0), (0xc1c4bd2470f1c6461ac, 0x20f), (0xf7860e2711238842323, 0x0), (0xf7860e271123864624f, 0x0), (0xf78697271123878e323, 0x0), (0xf784e22470f1c6462a4, 0x0), (0x103860e271123878e323, 0x0), (0xc1c4e22470f1c6462a8, 0x0), (0xf7860e2c5938878e2e9, 0x235), (0xf7860e27112386dc323, 0x76), (0xf7860e2711238646205, 0x0), (0xf78572271123878e323, 0x0), (0xf784e22470f1c646148, 0x0), (0xc1c589271123878e323, 0x0), (0xc1c4e22470f1c646048, 0x0), (0xf7860e2710f1c4ac195, 0x235), (0xf7860e2d413886b4323, 0x236), (0xf78649271123878e323, 0x0)] : List MemoNode).getD (i - 3392) (0, 0)
def nodes5_3424 (i : Nat) : MemoNode := ([(0xf7852e271123878e323, 0x0), (0xfde60e271123878e323, 0x0), (0xc1c542271123878e323, 0x0), (0xf7860e2710c8c3f419f, 0x236), (0xf78668271123878e323, 0x0), (0xf784e22470fdc78e323, 0x0), (0x100660e271123878e323, 0x0), (0xc1c4e22470ff878e323, 0x0), (0xf7860e2470f1c646311, 0x0), (0xf7860e2470f6878e323, 0x0), (0xf7860e2470f1c6460a7, 0x0), (0xc1c4e225e8f1c6460a7, 0x0), (0xc1c4e21e38c8c14e038, 0x0), (0xc1c4bd2470f1c6460a7, 0x0), (0xc1c48e1e38c8c14e038, 0x0), (0xf7860e2470f1c64613e, 0x0), (0xf786d3271110478e323, 0x237), (0xf7860e27112387ca323, 0x0), (0xf7860e2711238714323, 0x0), (0xf7860e247118078e323, 0x0), (0xfba60e271123878e323, 0x0), (0xcba60e271123878e323, 0x0), (0xf784e21e38c8c35e120, 0x237), (0xfe860e271123878e323, 0x238), (0xc1c51c271123878e323, 0x0), (0xf7860e2470f1c6460b0, 0x0), (0x106660e271122478e323, 0x239), (0xf7860e271123879a323, 0x0), (0xf7860e271123876e323, 0x0), (0xf7860e260923878e323, 0x0), (0xf7861d271123878e323, 0x0), (0xf785f1271123878e323, 0x0)] : List MemoNode).getD (i - 3424) (0, 0)
def nodes5_3456 (i : Nat) : MemoNode := ([(0xc1c4e21e38c8c3a8034, 0x239), (0xf7865e271123878e323, 0x23a), (0xf784e2247111078e323, 0x0), (0xc1c4bd2470f1c646038, 0x0), (0xc1c4e22470f1c646038, 0x0), (0x106860e25e923878e323, 0x47823b), (0xf7860e2710f1c6461d5, 0x0), (0xf78604271123878e323, 0x23c), (0xf784e22470f1c64616c, 0x0), (0xc1c4e225e923878e323, 0x20f), (0xc1c48e1e38c8c38a038, 0x23b), (0xf7874e307138878e323, 0x0), (0xf78659271123878e323, 0x0), (0xf784e2247116878e323, 0x0), (0x10705e9271123878e323, 0x47c23d), (0xf7860e26d923878e323, 0x23d), (0xf7860e2470f1c6461ca, 0x0), (0xf7860e271126878e323, 0x0), (0xf7860e271122c78e323, 0x0), (0x9c448e1e38c8c2c6050, 0x23e), (0xf7860e28e938878e323, 0x0), (0xf7860e271110c78e323, 0x0), (0xf7870930713886dc323, 0x77), (0xf787093071388646205, 0x0), (0xf787092b9138878e323, 0x0), (0xf787092710f1c646148, 0x0), (0xe1260e2c4938878e323, 0x0), (0xe1260e2710f1c646048, 0x0), (0xf78709324938878e323, 0x0), (0xf78709297138878e323, 0x0), (0xfde709307138878e323, 0x0), (0xe1260e2a1138878e323, 0x0)] : List MemoNode).getD (i - 3456) (0, 0)
def nodes5_3488 (i : Nat) : MemoNode := ([(0xf787aa307123878e323, 0x23f), (0xf7860e1e38c8c3740a7, 0x23f), (0xf786d32de938878e323, 0x22d), (0xfe8709307138878e323, 0x0), (0xe1260e28e138878e323, 0x0), (0xf784e21e38c8c35e152, 0x217), (0xf78651271123878e323, 0x0), (0xf784e224711a078e323, 0x0), (0xfee60e271123878e323, 0x0), (0xc1c502271123878e323, 0x0), (0xfee709307138878e323, 0x0), (0xe1260e281138878e323, 0x0), (0x107860e271122478e323, 0x240), (0x10666e4307138878e323, 0x241), (0xf786ff307138878e323, 0x0), (0xf78709307138879a323, 0x0), (0xf78709307138876e323, 0x0), (0xf7870930e938878e323, 0x0), (0xf787092f8938878e323, 0x0), (0xc1c4e21e38c8c1b0034, 0x241), (0xf7870932f138878e323, 0x0), (0xf78709271111078e323, 0x0), (0xf7860e271126c78e323, 0x0), (0xc1c4e21e38c8c3a805e, 0x240), (0xf7860e2470f1c646315, 0x0), (0xf7860e2470f1c64621a, 0x0), (0x7bc3070f1c6461d1, 0x0), (0xf7860e2470f1c6461d1, 0x0), (0xf787aa3070f1c6461d1, 0x1228910486242), (0xf787aa2f1923878e323, 0x48c242), (0xf787aa2470f1c646160, 0x243), (0xf547a6307123878e323, 0x48c244)] : List MemoNode).getD (i - 3488) (0, 0)
def nodes5_3520 (i : Nat) : MemoNode := ([(0xf5460e2470f1c646067, 0x245), (0xf7860e2710f1c6461d1, 0x124091c454210), (0xf5460e25e923878e323, 0x492247), (0xf5460e2470f1c646038, 0x248), (0xf785e3271123878e323, 0x249), (0xf784e22470f1c646160, 0x0), (0xf4c60e271123878e323, 0x211), (0xc1c4e22470f1c646067, 0x0), (0xf787093070f1c6461d1, 0x0), (0xf786d2307123878e323, 0x0), (0xf9a60e271123878e323, 0x238), (0xe5e60e271123878e323, 0x0), (0xf7860e290123878e323, 0x0), (0xfbe60e271123878e323, 0x0), (0xc6860e271123878e323, 0x0), (0xf787a8307123878e323, 0x0), (0xf7860e277123878e323, 0x0), (0xf7861f271123878e323, 0x0), (0xf785ed271123878e323, 0x0), (0xf78638271123878e323, 0x23a), (0xf785c1271123878e323, 0x0), (0xf785e32710f1c6460a7, 0x0), (0xf784e21e38c8c2c00a7, 0x0), (0xf4c60e2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e067, 0x0), (0xe1260e2710f1c6461bc, 0x0), (0xe125e327112f478e323, 0x249), (0xe124e225e8f1c646160, 0x0), (0xf4e709307138878e323, 0x0), (0xe125e32710f1c646038, 0x0), (0xe124e21e38c8c2c0038, 0x0), (0xf4c7092f1938878e323, 0x246)] : List MemoNode).getD (i - 3520) (0, 0)
def nodes5_3552 (i : Nat) : MemoNode := ([(0xe125e32710f1c646067, 0x0), (0xf4c7092710f1c646160, 0x0), (0xe124e21e38c8c2c0067, 0x0), (0xe1260e2710f1c646067, 0x0), (0xf78709306938878e323, 0x0), (0xf787092710f1c646171, 0x0), (0xf7860e2710f1c6460e1, 0x0), (0xf4c709307138878e323, 0x0), (0xf78709311938878e323, 0x0), (0xf787092f2138878e323, 0x0), (0xf7874f307138878e323, 0x0), (0xf7860e2710f1c65c085, 0x24a), (0xf7860e2710f486460a7, 0x0), (0xf7860e2710eb46460a7, 0x0), (0xf786272710f1c6460a7, 0x0), (0xf785dd2710f1c6460a7, 0x0), (0xf8660e2710f1c6460a7, 0x0), (0xf2e60e2710f1c6460a7, 0x0), (0xf7860e2710f1c62207a, 0x494101), (0xf786a82710f1c6460a7, 0xd4), (0xf784e21e38c8c4e20a7, 0x0), (0x104860e2710f1c6460a7, 0xe1), (0xc1c4e21e38c8c51e0a7, 0x0), (0xf7862d2710f1c6460a7, 0x0), (0xf785d32710f1c6460a7, 0x0), (0xf9060e2710f1c6460a7, 0x0), (0xedc60e2710f1c6460a7, 0x0), (0xf7860e2710f6864608a, 0x4961ce), (0xf784e21e38e0c6460a7, 0x0), (0xf784e21e38c8c22c0a7, 0x1e0), (0xc1c4e21ec0f1c6460a7, 0x0), (0xc1c4e21e38c8c14e027, 0x1e4)] : List MemoNode).getD (i - 3552) (0, 0)
def nodes5_3584 (i : Nat) : MemoNode := ([(0xf7860e2710e88646076, 0x24b), (0xf7860e2710f5c6460a7, 0x0), (0xf7860e2710e906460a7, 0x0), (0xf7860e2500f1c6460a7, 0x0), (0xf9660e2710f1c6460a7, 0x0), (0xea660e2710f1c6460a7, 0x0), (0xf786332710f1c64609e, 0x24c), (0xc6260e2710f1c6460a7, 0x0), (0xc1c4e21e38c8c14e052, 0x0), (0xf7860e25d0f1c6460a7, 0x0), (0xf785ca2710f1c64606f, 0x24c), (0xf7860e2710f646460a7, 0x0), (0xf7860e2710e8c6460a7, 0x0), (0xf7860e2490f1c6460a7, 0x0), (0xf786322710f1c6460a7, 0x0), (0xf785cb2710f1c6460a7, 0x0), (0xf9860e2710f1c6460a3, 0x24d), (0xf785ec2710f1c6460a7, 0x0), (0xf784e21e38c8c2ca0a7, 0x0), (0xf7860e26f0f1c6460a7, 0x0), (0xe9660e2710f1c646003, 0x24d), (0xc1c4bd1e38c8c14e038, 0x0), (0x106860e25e8f1c6460a7, 0x24e), (0xf786042710f1c6460a7, 0x0), (0xf784e21e38c8c2d80a7, 0x0), (0xc1c3c7191871414e038, 0x24e), (0xf786592710f1c6460a7, 0x0), (0xf784e222d0f1c6460a7, 0x0), (0x10705e92710f1c6460a7, 0x24f), (0xf7860e2710f1c6460b1, 0x0), (0xf7860e2710f1c6460a4, 0x0), (0x9c43c7191858c14e050, 0x24f)] : List MemoNode).getD (i - 3584) (0, 0)
def nodes5_3616 (i : Nat) : MemoNode := ([(0xf7860e2710f1c64617a, 0x0), (0xf7860e2710f1c64609f, 0x0), (0xf78709354138878e323, 0x0), (0xf787092710f1c646271, 0x0), (0x1048709307138878e323, 0x0), (0xe1260e2710f1c64628f, 0x0), (0xf787092710f1c706323, 0x0), (0xf787092710f1c646116, 0x0), (0xe1260e2710f6078e323, 0x0), (0xe1260e2710f1c646027, 0x0), (0xf786332710f1c6460c7, 0x22e), (0xe12631307138878e323, 0x0), (0xe1260e2710f1c646052, 0x0), (0xf787b52e5138878e323, 0x218), (0xf7870930713887b2323, 0x0), (0xf787093071388746323, 0x0), (0xf78709319138878e323, 0x0), (0xf787092e5938878e323, 0x0), (0xc1c4e21e38c8c14605e, 0x250), (0xf787092f6138878e323, 0x0), (0xf787092710f1c646165, 0x0), (0xf9860e2710f1c6460d8, 0x251), (0xdc860e2710f1c646003, 0x251), (0x107874b307138878e323, 0x250), (0xf7860e1e38c8c3a20a7, 0x0), (0xf7860e1e38c8c3a21ba, 0x12a89504a6252), (0xf786511e38c8c3740a7, 0x252), (0xf784681e38c8c3740a7, 0x253), (0xfee60e1e38c8c3740a7, 0x254), (0xc1c5021e38c8c3740a7, 0x255), (0xf786512710f1c6460a7, 0x0), (0xf784e22340f1c6460a7, 0x0)] : List MemoNode).getD (i - 3616) (0, 0)
def nodes5_3648 (i : Nat) : MemoNode := ([(0xfee60e2710f1c6460a7, 0x0), (0xc1c5022710f1c6460a7, 0x0), (0xc1c4bd1e38c8c3740a7, 0x247), (0xc1c3c719186e814e038, 0x248), (0xf7860e1e38c8c3860a7, 0x0), (0xf7860e2808f1c6460a7, 0x0), (0xf9a60e2710f1c6460a7, 0x0), (0xe5e60e2710f1c6460a7, 0x0), (0xfbe60e2710f1c6460a7, 0x0), (0xc6860e2710f1c6460a7, 0x0), (0xf7860e1e38c8c3980a7, 0x0), (0xf7861f2710f1c6460a7, 0x0), (0xf785ed2710f1c6460a7, 0x0), (0xf7860e2818f1c6460a7, 0x0), (0xf786382710f1c6460a7, 0x0), (0xf785c12710f1c6460a7, 0x0), (0xe1265127112f478e323, 0x0), (0xe126512710f1c646038, 0x0), (0xfee709328938878e323, 0x0), (0xe12651281138878e323, 0x0), (0xe124e225e91a078e323, 0x0), (0xe124e22340f1c646038, 0x0), (0xfee70927111a078e323, 0x0), (0xe1250227111a078e323, 0x0), (0xf78709328138878e323, 0x0), (0xf7870927111a478e323, 0x0), (0xf78709309138878e323, 0x0), (0xf78709302938878e323, 0x0), (0xe1260e27112f4846323, 0x0), (0xe1260e27112f464624e, 0x0), (0xe1269927112f478e323, 0x0), (0xe124e225e8f1c6462a3, 0x0)] : List MemoNode).getD (i - 3648) (0, 0)
def nodes5_3680 (i : Nat) : MemoNode := ([(0xf0260e27112f478e323, 0x0), (0xc1c4e225e8f1c6462a6, 0x0), (0xe1260e2c8938878e2eb, 0x256), (0xe1260e27112f46de323, 0x78), (0xe1260e27112f4646206, 0x0), (0xe1257427112f478e323, 0x0), (0xe124e225e8f1c64614a, 0x0), (0xc1c58427112f478e323, 0x0), (0xc1c4e225e8f1c6460bf, 0x0), (0xe1260e2710f1c4b2193, 0x256), (0xe1260e2d693886ba323, 0x257), (0xe1264827112f478e323, 0x0), (0xe1253027112f478e323, 0x0), (0xe8660e27112f478e323, 0x0), (0xc1c53e27112f478e323, 0x0), (0xe1260e2710c8c3f819d, 0x257), (0xe1266a27112f478e323, 0x0), (0xe124e225e8fd878e323, 0x0), (0xebc60e27112f478e323, 0x0), (0xc1c4e225e8fe878e323, 0x0), (0xe1260e25e8f1c64631b, 0x0), (0xe1260e25e8f3878e323, 0x0), (0xe1260e25e8f1c646038, 0x0), (0xe1260e25e8f1c646132, 0x0), (0xe126d7271112478e323, 0x258), (0xe1260e27112f47ce323, 0x0), (0xe1260e27112f4712323, 0x0), (0xe1260e25e914c78e323, 0x0), (0xe5a60e27112f478e323, 0x0), (0xc9860e27112f478e323, 0x0), (0xe124e21e38c8c35a125, 0x258), (0xe9060e27112f478e323, 0x259)] : List MemoNode).getD (i - 3680) (0, 0)
def nodes5_3712 (i : Nat) : MemoNode := ([(0xc1c51827112f478e323, 0x0), (0xe1260e25e8f1c6460b0, 0x0), (0xf5260e271122478e323, 0x25a), (0xe1260e27112f47b2323, 0x0), (0xe1260e27112f4746323, 0x0), (0xe1260e25e924878e323, 0x0), (0xe1263227112f478e323, 0x0), (0xe125cb27112f478e323, 0x0), (0xc1c4e21e38c8c3760a3, 0x25a), (0xe1265227112f478e323, 0x25b), (0xe124e225e919878e323, 0x0), (0xf6a5bd27112f478e323, 0x4ba25c), (0xe1260e25e92e878e323, 0x25c), (0xe1260e25e8f1c6461c3, 0x0), (0xe1260e280138878e323, 0x0), (0xe1260e271127878e323, 0x0), (0x9c44bd1e38c8c2a40c7, 0x25d), (0xe1260e28f938878e323, 0x0), (0xe1260e271117878e323, 0x0), (0xf7870930713886de323, 0x79), (0xf787093071388646206, 0x0), (0xf787092ba138878e323, 0x0), (0xf787092710f1c64614a, 0x0), (0xf7860e2c2138878e323, 0x0), (0xf7860e2710f1c6460bf, 0x0), (0xf78709324138878e323, 0x0), (0xf78709298138878e323, 0x0), (0xf78743307138878e323, 0x0), (0xf7860e29f138878e323, 0x0), (0x106870930712f478e323, 0x25e), (0xe1260e1e38c8c38a038, 0x25e), (0xe126d72f4938878e323, 0x22f)] : List MemoNode).getD (i - 3712) (0, 0)
def nodes5_3744 (i : Nat) : MemoNode := ([(0xf78748307138878e323, 0x0), (0xf7860e28c138878e323, 0x0), (0xe124e21e38c8c35a163, 0x219), (0xf526e4307138878e323, 0x250), (0xf78709329138878e323, 0x0), (0xf78709271119878e323, 0x0), (0xc1c4e21e38c8c3760d8, 0x240), (0xe1265927112f478e323, 0x0), (0xe124e225e916878e323, 0x0), (0xe9e60e27112f478e323, 0x0), (0xc1c4e225e926c78e323, 0x0), (0xe1260e25e8f1c64631f, 0x0), (0xe1260e25e8f1c646220, 0x0), (0x7093070f1c6461cf, 0x0), (0xe1260e25e8f1c6461cf, 0x0), (0x10687093070f1c6461cf, 0x13109844c025f), (0x106870930212f478e323, 0x4c625f), (0x106870925e8f1c64616c, 0x260), (0x10686ff30712f478e323, 0x4c6261), (0x106860e25e8f1c6460e1, 0x262), (0xe1260e2710f1c6461cf, 0x12708ec456212), (0xe1260427112f478e323, 0x23c), (0xe124e225e8f1c64616c, 0x0), (0xdfe60e27112f478e323, 0x213), (0xc1c4e225e8f1c6460e1, 0x0), (0xf787093070f1c6461cf, 0x0), (0xe126d630712f478e323, 0x0), (0xe3460e27112f478e323, 0x259), (0xdd460e27112f478e323, 0x0), (0xe1260e29112f478e323, 0x0), (0xe6660e27112f478e323, 0x0), (0xc1c5c527112f478e323, 0x0)] : List MemoNode).getD (i - 3744) (0, 0)
def nodes5_3776 (i : Nat) : MemoNode := ([(0xf5070930712f478e323, 0x0), (0xe1261f27112f478e323, 0x25b), (0xe125ed27112f478e323, 0x0), (0xe1260e28192f478e323, 0x0), (0xe1263827112f478e323, 0x0), (0xe125c127112f478e323, 0x0), (0xe126042710f1c646038, 0x0), (0xe124e21e38c8c2d8038, 0x0), (0xdfe60e2710f1c646038, 0x0), (0xc1c4e21e38c8c1c2038, 0x0), (0xf786ff302138878e323, 0x263), (0xf786042710f1c6460e1, 0x0), (0xf786ff2710f1c64616c, 0x0), (0xf784e21e38c8c2d80e1, 0x0), (0xe1260e2710f1c64c01c, 0x264), (0xe1260e2710f20646038, 0x0), (0xe1260e2710efc646038, 0x0), (0xe126152710f1c646038, 0x0), (0xe125ff2710f1c646038, 0x0), (0xe2060e2710f1c646038, 0x0), (0xdf460e2710f1c646038, 0x0), (0xe1260e2710f1c636012, 0x4c8138), (0xe126b22710f1c646038, 0x110), (0xe124e21e38c8c4da038, 0x0), (0xf2060e2710f1c646038, 0x11a), (0xc1c4e21e38c8c4fc038, 0x0), (0xe1261a2710f1c646038, 0x0), (0xe125f72710f1c646038, 0x0), (0xe2a60e2710f1c646038, 0x0), (0xde460e2710f1c646038, 0x0), (0xe1260e2710f38646020, 0x4ca1f3), (0xe124e21e38dfc646038, 0x0)] : List MemoNode).getD (i - 3776) (0, 0)
def nodes5_3808 (i : Nat) : MemoNode := ([(0xe124e21e38c8c222038, 0x204), (0xc1c4e21e38e7c646038, 0x0), (0xc1c4e21e38c8c124038, 0x207), (0xe1260e2710ed864600e, 0x265), (0xe1260e2710f30646038, 0x0), (0xe1260e2710ee0646038, 0x0), (0xe1260e2628f1c646038, 0x0), (0xe3060e2710f1c646038, 0x0), (0xdda60e2710f1c646038, 0x0), (0xe1261e2710f1c646030, 0x266), (0xc1c5c42710f1c646038, 0x0), (0xc1c4e21e38c8c192038, 0x0), (0xe1260e26d8f1c646038, 0x0), (0xe125f02710f1c646007, 0x266), (0xe1260e2710f34646038, 0x0), (0xe1260e2710edc646038, 0x0), (0xe1260e2608f1c646038, 0x0), (0xe1261d2710f1c646038, 0x0), (0xe125f12710f1c646038, 0x0), (0xe3260e2710f1c646034, 0x267), (0xe125c02710f1c646038, 0x0), (0xe124e21e38c8c2a8038, 0x0), (0xe1260e26f0f1c646038, 0x0), (0xdd660e2710f1c646003, 0x267), (0xf6a5bd2710f1c646038, 0x268), (0xe1260e2710f1c6460ca, 0x0), (0xe1260e2710f1c646035, 0x0), (0x9c43c7191854818e038, 0x268), (0xe1260e2710f1c646155, 0x0), (0xe1260e2710f1c646031, 0x0), (0xf78709359138878e323, 0x0), (0xf787092710f1c64626d, 0x0)] : List MemoNode).getD (i - 3808) (0, 0)
def nodes5_3840 (i : Nat) : MemoNode := ([(0xf78790307138878e323, 0x0), (0xf7860e2710f1c64627e, 0x0), (0xf787092710f1c6fe323, 0x0), (0xf787092710f1c646111, 0x0), (0xf7860e2710f1c73e323, 0x0), (0xf7860e2710f1c646092, 0x0), (0xe1261e2710f1c646050, 0x230), (0xf7860e2e2138878e323, 0x0), (0xf7860e2710f1c6460c9, 0x0), (0x10707092f8138878e323, 0x21a), (0xf787092e0138878e323, 0x0), (0xf787092710f1c646154, 0x0), (0xe3260e2710f1c64605e, 0x251), (0x10786eb307138878e323, 0x241), (0xe1260e1e38c8c39e038, 0x0), (0xe1260e1e38c8c39e1c5, 0x13609ac4d4269), (0xe126591e38c8c38a038, 0x269), (0xe1245a1e38c8c38a038, 0x26a), (0xe9e60e1e38c8c38a038, 0x26b), (0xc1c49b1e38c8c38a038, 0x26c), (0xe126592710f1c646038, 0x0), (0xe124e222d0f1c646038, 0x0), (0xe9e60e2710f1c646038, 0x0), (0xc1c4e224d8f1c646038, 0x0), (0xe1260e1e38c8c394038, 0x0), (0xe1260e2768f1c646038, 0x0), (0xe3460e2710f1c646038, 0x0), (0xdd460e2710f1c646038, 0x0), (0xe6660e2710f1c646038, 0x0), (0xc1c5c52710f1c646038, 0x0), (0xe1260e1e38c8c398038, 0x0), (0xe1260e2770f1c646038, 0x0)] : List MemoNode).getD (i - 3840) (0, 0)
def nodes5_3872 (i : Nat) : MemoNode := ([(0xe1261f2710f1c646038, 0x0), (0xe125ed2710f1c646038, 0x0), (0xe126382710f1c646038, 0x0), (0xe125c12710f1c646038, 0x0), (0xf7874f32c938878e323, 0x0), (0xf78659271126c78e323, 0x0), (0xf7874f271116878e323, 0x0), (0xf784e224d916878e323, 0x0), (0xf787093071388720323, 0x26d), (0xf78709307138864620f, 0x0), (0xf7870930711f478e323, 0x26e), (0xf787093070f1c6461b2, 0x0), (0xf787b5352138878e323, 0x27013789b84da08f), (0xe126a3307138878e323, 0x270), (0xe1260e2710f1c646056, 0x0), (0xf78709307145c78e323, 0x0), (0xf7870930711c078e323, 0x271), (0xfb8709307138878e323, 0x0), (0xe12671307138878e323, 0x272), (0xf787b52710f1c646117, 0x13989c84e21a9), (0xe126d1307138878e323, 0x0), (0xe1260e2710f1c64605a, 0x0), (0xf787b52710f1c64613e, 0x4ea274), (0xf787b52de938878e323, 0x276), (0xf9a7092de938878e323, 0x0), (0xf784e21e38c8c2a40c7, 0x276), (0xf9a709307138878e323, 0x0), (0xe5e709307138878e323, 0x0), (0xfbe60e2de938878e323, 0x0), (0xfbe709307138878e323, 0x0), (0xe12634307138878e323, 0x0), (0xf787b52dd138878e323, 0x4f0277)] : List MemoNode).getD (i - 3872) (0, 0)
def nodes5_3904 (i : Nat) : MemoNode := ([(0x10707092dd138878e323, 0x4f2278), (0x107860e2dd138878e323, 0x4f4278), (0xf787092f6938878e323, 0x0), (0xf786ea307138878e323, 0x0), (0xf787092e0938878e323, 0x0), (0xf7860e2e2938878e323, 0x0), (0xf787b52710f1c64617e, 0x4f827b), (0xe124e21e38c8c2fc050, 0x279), (0xc1c4e21e38c8c2fc05e, 0x27a), (0xf785bd2710f1c646317, 0x9f44de08f), (0xf785bd2710f1c64621c, 0x9f84e61a9), (0xf785bd27112e878e323, 0x9d44e825c), (0x7bc2710f1c64617b, 0x50228013f89d04d025d), (0xf785bd2710f1c64617b, 0x282), (0xf787b52710f1c64617b, 0x283), (0x10807bc2de938878e323, 0xa14508278), (0xf785bd2710f1c64606a, 0x4f827b), (0xf7860e2710f1c64617b, 0x0), (0xf787092710f1c64617b, 0x0), (0xf787092710f1c64617f, 0x286), (0x10705bd2710f1c64605e, 0x286), (0xf7871a2de938878e323, 0x0), (0x10785bd2710f1c646050, 0x287), (0xf7860e2710f1c646180, 0x287), (0xf7861f2de938878e323, 0x0), (0x104c709307138878e323, 0x51027d), (0xe1260e2710f1c64628b, 0x0), (0x1012709307138878e323, 0x51227e), (0xe1260e2710f4478e323, 0x0), (0xff4709307138878e323, 0x0), (0xe1260e278138878e323, 0x0), (0xf6a72f307138878e323, 0x0)] : List MemoNode).getD (i - 3904) (0, 0)
def nodes5_3936 (i : Nat) : MemoNode := ([(0xf6a70931a138878e323, 0x0), (0xf787092710f1c646157, 0x28a), (0xf6a5e92710f1c6460d8, 0x28a), (0x10807092f4938878e323, 0xa30516278), (0xf787b52e2938878e323, 0x0), (0xf7870930f938878e323, 0x0), (0xf6a6e42710f1c646163, 0x28d), (0xe124e21e38c8c2c606a, 0x28c), (0xf7860e2710f1c6460cc, 0x28d), (0x10806e4307138878e323, 0xa3c51c278), (0xf787b52e0938878e323, 0x0), (0xf7871a307138878e323, 0x0), (0xc1c4e21e38c8c1b006a, 0x28f), (0xf78709307138478e323, 0xa38516284), (0xf787093070f1c6461ce, 0x0), (0xf7870931c138878e323, 0x0), (0xf78733307138878e323, 0x0), (0xe1260e27f938878e323, 0x0), (0xe1260e2710f1c64603b, 0x0), (0xf784e22500f1c646152, 0x52027f), (0xe1260e271130078e323, 0x238), (0xf9a7092710f1c646152, 0x291), (0xf9a7092f6938878e323, 0x0), (0xf9a7092710f1c646163, 0x292), (0xf9a4e21e38c8c2a40c7, 0x293), (0xf9a7092f4938878e323, 0x0), (0xe1260e2710f1c6460a0, 0x0), (0xe5e60e2710f1c646152, 0x294), (0xe6672f307138878e323, 0x0), (0xe5e60e2710f1c64605e, 0x295), (0xe5e4e21e38c8c2a40c7, 0x296), (0x107872f307138878e323, 0x0)] : List MemoNode).getD (i - 3936) (0, 0)
def nodes5_3968 (i : Nat) : MemoNode := ([(0xf784e21e38c8c2f60c7, 0x52c293), (0xf784e21e38c8c2f6152, 0x530297), (0xf784e22300f1c6460c7, 0x52027f), (0xfbe4e21e38c8c2a40c7, 0x297), (0xc684e21e38c8c2a40c7, 0x298), (0xfbe60e2710f1c6460c7, 0x294), (0xe126342710f1c6460c7, 0x291), (0xf784e21e38c8c2ac0c7, 0x277), (0x10785e92710f1c6460c7, 0x299), (0xf785c52710f1c6460c7, 0x292), (0x9c43c7191858c18e05e, 0xa6451a286), (0xf784e21e38c8c2de0c7, 0x285), (0xf7861f2710f1c6460c7, 0x295), (0xe1260e28f138878e323, 0x0), (0xe1260e2710f1c64603e, 0x0), (0xe1260e271131078e323, 0x20c), (0xfbe6ea307138878e323, 0x0), (0xfbe60e2710f1c6460d8, 0x29a), (0xfbe6e4307138878e323, 0x0), (0xe1260e2710f1c646122, 0x0), (0xe1263831a138878e323, 0x0), (0xe126342710f1c646050, 0x29b), (0x107070931a138878e323, 0x0), (0x10706e42710f1c646152, 0x29c), (0xf784e21e38c8c2a40e4, 0x285), (0xf7871a2710f1c646152, 0x29b), (0x9c43c719185481b0050, 0xa70514287), (0xf784e21e38c8c2a40cb, 0x277), (0xf785c12710f1c646152, 0x29a), (0xf787093071388722323, 0x29d), (0xf787093071388646210, 0x0), (0xf78709307120078e323, 0x29e)] : List MemoNode).getD (i - 3968) (0, 0)
def nodes5_4000 (i : Nat) : MemoNode := ([(0xf787093070f1c6461b3, 0x0), (0x1070709358138878e323, 0x2a014f8a7853a09d), (0xf7869b307138878e323, 0x2a0), (0xf7860e2710f1c6460d0, 0x0), (0xf78709307145878e323, 0x0), (0xf7870930711cc78e323, 0x2a1), (0xf7872b307138878e323, 0x0), (0xf7866c307138878e323, 0x2a2), (0x10707092710f1c646112, 0x1518a885421af), (0xf786cd307138878e323, 0x0), (0xf7860e2710f1c6460d4, 0x0), (0x10707092710f1c646132, 0x54a2a4), (0xf7871a2f4938878e323, 0x0), (0x10707092f4938878e323, 0x2a6), (0xe124e21e38c8c2c6050, 0x2a6), (0x10707092710f1c646156, 0x54e291), (0xc1c4e21e38c8c2ac0d8, 0x27a), (0xe6660e2f4938878e323, 0x0), (0xe125e92710f1c646321, 0xaa053e09d), (0xe125e92710f1c646222, 0xaa45461af), (0xe125e9271136c78e323, 0xa9454823d), (0x7092710f1c646174, 0x5582ab1550a9049e23e), (0xe125e92710f1c646174, 0x2ad), (0x10707092710f1c646174, 0x2ae), (0xe125e92710f1c6460e4, 0x54e291), (0xe1260e2710f1c646174, 0x0), (0xf787092710f1c646174, 0x0), (0xe1260e2710f1c646176, 0x299), (0xe126382f4938878e323, 0x0), (0xf78792307138878e323, 0x55e2a8), (0xf7860e2710f1c64627b, 0x0), (0xf78768307138878e323, 0x5602a9)] : List MemoNode).getD (i - 4000) (0, 0)
def nodes5_4032 (i : Nat) : MemoNode := ([(0xf7860e2710f1c73a323, 0x0), (0xf78752307138878e323, 0x0), (0xf7860e271124c78e323, 0x0), (0x10706ea307138878e323, 0x0), (0x10707bc2e2938878e323, 0x0), (0xe1260e2710f1c6460e9, 0x29c), (0x10707092f6938878e323, 0x0), (0xc1c4e21e38c8c1c805e, 0x28f), (0xf7860e271126478e323, 0x0), (0xf7860e2710f1c6460aa, 0x0), (0xe124e22628f1c646163, 0x5622aa), (0xf7860e271124478e323, 0x259), (0xf7871a2e0938878e323, 0x0), (0xf7871a2710f1c646163, 0x27b), (0xe344e21e38c8c2c6050, 0x2b2), (0xf7860e2710f1c6460ae, 0x0), (0xdd460e2710f1c646163, 0x294), (0xdd460e2710f1c6460d8, 0x2b3), (0xdd44e21e38c8c2c6050, 0x2b4), (0x10786ea307138878e323, 0x0), (0xe124e21e38c8c2e8050, 0x5682b2), (0xe124e21e38c8c2e8163, 0x56c2b5), (0xe124e22298f1c646050, 0x5622aa), (0xe664e21e38c8c2c6050, 0x2b5), (0xb8a4e21e38c8c2c6050, 0x2b6), (0xe6660e2710f1c646050, 0x294), (0xf785c52710f1c646050, 0x27b), (0xe124e21e38c8c2de050, 0x28c), (0xe126382710f1c646050, 0x2b3), (0xf7860e28c938878e323, 0x0), (0xf7860e2710f1c6460b5, 0x0), (0xf7860e271127c78e323, 0x20e)] : List MemoNode).getD (i - 4032) (0, 0)
def nodes5_4064 (i : Nat) : MemoNode := ([(0xe6660e2710f1c64605e, 0x2b7), (0xe666e4307138878e323, 0x0), (0xf7860e2710f1c64613c, 0x0), (0xf7861f2e2938878e323, 0x0), (0xe124e21e38c8c2c60cb, 0x279), (0xe125ed2710f1c646163, 0x2b7), (0xf787093071388752323, 0x2b8), (0xf787093071388646218, 0x0), (0xf7870930712c478e323, 0x2b9), (0xf787093070f1c6461be, 0x0), (0xf787092ec138878e323, 0x2ba), (0xf787092710f1c64615b, 0x0), (0x107878e307138878e323, 0x2bb15d0ae45700dc), (0xf7870930713f878e323, 0x0), (0xf78709307129878e323, 0x2bc), (0xf78709318138878e323, 0x0), (0xf787092e7938878e323, 0x2bd), (0x107860e2710f1c646093, 0x15f0af45781d8), (0xf787092f1138878e323, 0x0), (0xf787092710f1c64615f, 0x0), (0x107860e2710f1c6460b0, 0x5802bf), (0x107860e2710f1c6460cb, 0x582294), (0xf786e430f938878e323, 0x0), (0x10786e4307138878e323, 0x2c2), (0xc1c4e21e38c8c1b005e, 0x2c2), (0xe126e431c138878e323, 0x0), (0xdc860e2710f1c646322, 0xb0c5760dc), (0xdc860e2710f1c646224, 0xb1057c1d8), (0xdc860e271137878e323, 0xb0057e214), (0xdc860e2710f1c64616f, 0x582294), (0x60e2710f1c6460ea, 0x58e2c61628afc458215), (0xdc860e2710f1c6460ea, 0x2c8)] : List MemoNode).getD (i - 4064) (0, 0)
def nodes5_4096 (i : Nat) : MemoNode := ([(0x107860e2710f1c6460ea, 0x2c9), (0xe1260e2710f1c6460ea, 0x0), (0xf7860e2710f1c6460ea, 0x0), (0xf7870935a138878e323, 0x5942c3), (0xf787092710f1c64626a, 0x0), (0xf7870933d938878e323, 0x5962c4), (0xf787092710f1c6f8323, 0x0), (0xf7870932e138878e323, 0x0), (0xf78709271113c78e323, 0x0), (0x10787092f6938878e323, 0x0), (0x10787bc2e0938878e323, 0x0), (0xf78709271116478e323, 0x0), (0xf787092710f1c64612c, 0x0), (0xc1c4e22608f1c6460d8, 0x5982c5), (0xf78709271114878e323, 0x25b), (0xf7861f2710f1c6460d8, 0x27b), (0xc3e4e21e38c8c1b005e, 0x2cd), (0xf787092710f1c646131, 0x0), (0xe125ed2710f1c6460d8, 0x291), (0xbda4e21e38c8c1b005e, 0x2ce), (0xc1c4e21e38c8c1d405e, 0x59c2cd), (0xc1c4e21e38c8c1d40d8, 0x5a02cf), (0xc1c4e22490f1c64605e, 0x5982c5), (0xc704e21e38c8c1b005e, 0x2cf), (0xb824e21e38c8c1b005e, 0x2d0), (0xe126382710f1c64605e, 0x291), (0xf785c12710f1c64605e, 0x27b), (0xf78709271119c78e323, 0x0), (0xf787092710f1c646137, 0x0), (0xf78709271117c78e323, 0x23a), (0xf787092710f1c64613d, 0x0)] : List MemoNode).getD (i - 4096) (0, 0)
def nodes5 : Look MemoNode := (cutAt 2048 (cutAt 1024 (cutAt 512 (cutAt 256 (cutAt 128 (cutAt 64 (cutAt 32 nodes5_0 nodes5_32) (cutAt 96 nodes5_64 nodes5_96)) (cutAt 192 (cutAt 160 nodes5_128 nodes5_160) (cutAt 224 nodes5_192 nodes5_224))) (cutAt 384 (cutAt 320 (cutAt 288 nodes5_256 nodes5_288) (cutAt 352 nodes5_320 nodes5_352)) (cutAt 448 (cutAt 416 nodes5_384 nodes5_416) (cutAt 480 nodes5_448 nodes5_480)))) (cutAt 768 (cutAt 640 (cutAt 576 (cutAt 544 nodes5_512 nodes5_544) (cutAt 608 nodes5_576 nodes5_608)) (cutAt 704 (cutAt 672 nodes5_640 nodes5_672) (cutAt 736 nodes5_704 nodes5_736))) (cutAt 896 (cutAt 832 (cutAt 800 nodes5_768 nodes5_800) (cutAt 864 nodes5_832 nodes5_864)) (cutAt 960 (cutAt 928 nodes5_896 nodes5_928) (cutAt 992 nodes5_960 nodes5_992))))) (cutAt 1536 (cutAt 1280 (cutAt 1152 (cutAt 1088 (cutAt 1056 nodes5_1024 nodes5_1056) (cutAt 1120 nodes5_1088 nodes5_1120)) (cutAt 1216 (cutAt 1184 nodes5_1152 nodes5_1184) (cutAt 1248 nodes5_1216 nodes5_1248))) (cutAt 1408 (cutAt 1344 (cutAt 1312 nodes5_1280 nodes5_1312) (cutAt 1376 nodes5_1344 nodes5_1376)) (cutAt 1472 (cutAt 1440 nodes5_1408 nodes5_1440) (cutAt 1504 nodes5_1472 nodes5_1504)))) (cutAt 1792 (cutAt 1664 (cutAt 1600 (cutAt 1568 nodes5_1536 nodes5_1568) (cutAt 1632 nodes5_1600 nodes5_1632)) (cutAt 1728 (cutAt 1696 nodes5_1664 nodes5_1696) (cutAt 1760 nodes5_1728 nodes5_1760))) (cutAt 1920 (cutAt 1856 (cutAt 1824 nodes5_1792 nodes5_1824) (cutAt 1888 nodes5_1856 nodes5_1888)) (cutAt 1984 (cutAt 1952 nodes5_1920 nodes5_1952) (cutAt 2016 nodes5_1984 nodes5_2016)))))) (cutAt 3072 (cutAt 2560 (cutAt 2304 (cutAt 2176 (cutAt 2112 (cutAt 2080 nodes5_2048 nodes5_2080) (cutAt 2144 nodes5_2112 nodes5_2144)) (cutAt 2240 (cutAt 2208 nodes5_2176 nodes5_2208) (cutAt 2272 nodes5_2240 nodes5_2272))) (cutAt 2432 (cutAt 2368 (cutAt 2336 nodes5_2304 nodes5_2336) (cutAt 2400 nodes5_2368 nodes5_2400)) (cutAt 2496 (cutAt 2464 nodes5_2432 nodes5_2464) (cutAt 2528 nodes5_2496 nodes5_2528)))) (cutAt 2816 (cutAt 2688 (cutAt 2624 (cutAt 2592 nodes5_2560 nodes5_2592) (cutAt 2656 nodes5_2624 nodes5_2656)) (cutAt 2752 (cutAt 2720 nodes5_2688 nodes5_2720) (cutAt 2784 nodes5_2752 nodes5_2784))) (cutAt 2944 (cutAt 2880 (cutAt 2848 nodes5_2816 nodes5_2848) (cutAt 2912 nodes5_2880 nodes5_2912)) (cutAt 3008 (cutAt 2976 nodes5_2944 nodes5_2976) (cutAt 3040 nodes5_3008 nodes5_3040))))) (cutAt 3584 (cutAt 3328 (cutAt 3200 (cutAt 3136 (cutAt 3104 nodes5_3072 nodes5_3104) (cutAt 3168 nodes5_3136 nodes5_3168)) (cutAt 3264 (cutAt 3232 nodes5_3200 nodes5_3232) (cutAt 3296 nodes5_3264 nodes5_3296))) (cutAt 3456 (cutAt 3392 (cutAt 3360 nodes5_3328 nodes5_3360) (cutAt 3424 nodes5_3392 nodes5_3424)) (cutAt 3520 (cutAt 3488 nodes5_3456 nodes5_3488) (cutAt 3552 nodes5_3520 nodes5_3552)))) (cutAt 3840 (cutAt 3712 (cutAt 3648 (cutAt 3616 nodes5_3584 nodes5_3616) (cutAt 3680 nodes5_3648 nodes5_3680)) (cutAt 3776 (cutAt 3744 nodes5_3712 nodes5_3744) (cutAt 3808 nodes5_3776 nodes5_3808))) (cutAt 3968 (cutAt 3904 (cutAt 3872 nodes5_3840 nodes5_3872) (cutAt 3936 nodes5_3904 nodes5_3936)) (cutAt 4032 (cutAt 4000 nodes5_3968 nodes5_4000) (cutAt 4064 nodes5_4032 (cutAt 4096 nodes5_4064 nodes5_4096))))))))
def checkTier5 (i : Nat) := memoCheck restrictedTarget 5 edgeMask readWire nodes4 720 (nodes5 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_0 : block checkTier5 0 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_24 : block checkTier5 24 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_48 : block checkTier5 48 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_72 : block checkTier5 72 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_96 : block checkTier5 96 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_120 : block checkTier5 120 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_144 : block checkTier5 144 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_168 : block checkTier5 168 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_192 : block checkTier5 192 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_216 : block checkTier5 216 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_240 : block checkTier5 240 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_264 : block checkTier5 264 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_288 : block checkTier5 288 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_312 : block checkTier5 312 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_336 : block checkTier5 336 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_360 : block checkTier5 360 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_384 : block checkTier5 384 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_408 : block checkTier5 408 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_432 : block checkTier5 432 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_456 : block checkTier5 456 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_480 : block checkTier5 480 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_504 : block checkTier5 504 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_528 : block checkTier5 528 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_552 : block checkTier5 552 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_576 : block checkTier5 576 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_600 : block checkTier5 600 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_624 : block checkTier5 624 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_648 : block checkTier5 648 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_672 : block checkTier5 672 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_696 : block checkTier5 696 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_720 : block checkTier5 720 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_744 : block checkTier5 744 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_768 : block checkTier5 768 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_792 : block checkTier5 792 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_816 : block checkTier5 816 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_840 : block checkTier5 840 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_864 : block checkTier5 864 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_888 : block checkTier5 888 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_912 : block checkTier5 912 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_936 : block checkTier5 936 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_960 : block checkTier5 960 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_984 : block checkTier5 984 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1008 : block checkTier5 1008 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1032 : block checkTier5 1032 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1056 : block checkTier5 1056 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1080 : block checkTier5 1080 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1104 : block checkTier5 1104 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1128 : block checkTier5 1128 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1152 : block checkTier5 1152 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1176 : block checkTier5 1176 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1200 : block checkTier5 1200 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1224 : block checkTier5 1224 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1248 : block checkTier5 1248 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1272 : block checkTier5 1272 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1296 : block checkTier5 1296 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1320 : block checkTier5 1320 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1344 : block checkTier5 1344 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1368 : block checkTier5 1368 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1392 : block checkTier5 1392 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1416 : block checkTier5 1416 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1440 : block checkTier5 1440 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1464 : block checkTier5 1464 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1488 : block checkTier5 1488 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1512 : block checkTier5 1512 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1536 : block checkTier5 1536 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1560 : block checkTier5 1560 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1584 : block checkTier5 1584 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1608 : block checkTier5 1608 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1632 : block checkTier5 1632 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1656 : block checkTier5 1656 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1680 : block checkTier5 1680 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1704 : block checkTier5 1704 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1728 : block checkTier5 1728 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1752 : block checkTier5 1752 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1776 : block checkTier5 1776 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1800 : block checkTier5 1800 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1824 : block checkTier5 1824 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1848 : block checkTier5 1848 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1872 : block checkTier5 1872 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1896 : block checkTier5 1896 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1920 : block checkTier5 1920 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1944 : block checkTier5 1944 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1968 : block checkTier5 1968 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_1992 : block checkTier5 1992 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2016 : block checkTier5 2016 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2040 : block checkTier5 2040 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2064 : block checkTier5 2064 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2088 : block checkTier5 2088 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2112 : block checkTier5 2112 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2136 : block checkTier5 2136 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2160 : block checkTier5 2160 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2184 : block checkTier5 2184 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2208 : block checkTier5 2208 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2232 : block checkTier5 2232 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2256 : block checkTier5 2256 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2280 : block checkTier5 2280 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2304 : block checkTier5 2304 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2328 : block checkTier5 2328 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2352 : block checkTier5 2352 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2376 : block checkTier5 2376 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2400 : block checkTier5 2400 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2424 : block checkTier5 2424 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2448 : block checkTier5 2448 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2472 : block checkTier5 2472 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2496 : block checkTier5 2496 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2520 : block checkTier5 2520 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2544 : block checkTier5 2544 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2568 : block checkTier5 2568 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2592 : block checkTier5 2592 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2616 : block checkTier5 2616 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2640 : block checkTier5 2640 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2664 : block checkTier5 2664 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2688 : block checkTier5 2688 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2712 : block checkTier5 2712 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2736 : block checkTier5 2736 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2760 : block checkTier5 2760 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2784 : block checkTier5 2784 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2808 : block checkTier5 2808 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2832 : block checkTier5 2832 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2856 : block checkTier5 2856 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2880 : block checkTier5 2880 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2904 : block checkTier5 2904 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2928 : block checkTier5 2928 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2952 : block checkTier5 2952 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_2976 : block checkTier5 2976 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3000 : block checkTier5 3000 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3024 : block checkTier5 3024 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3048 : block checkTier5 3048 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3072 : block checkTier5 3072 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3096 : block checkTier5 3096 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3120 : block checkTier5 3120 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3144 : block checkTier5 3144 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3168 : block checkTier5 3168 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3192 : block checkTier5 3192 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3216 : block checkTier5 3216 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3240 : block checkTier5 3240 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3264 : block checkTier5 3264 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3288 : block checkTier5 3288 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3312 : block checkTier5 3312 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3336 : block checkTier5 3336 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3360 : block checkTier5 3360 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3384 : block checkTier5 3384 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3408 : block checkTier5 3408 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3432 : block checkTier5 3432 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3456 : block checkTier5 3456 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3480 : block checkTier5 3480 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3504 : block checkTier5 3504 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3528 : block checkTier5 3528 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3552 : block checkTier5 3552 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3576 : block checkTier5 3576 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3600 : block checkTier5 3600 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3624 : block checkTier5 3624 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3648 : block checkTier5 3648 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3672 : block checkTier5 3672 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3696 : block checkTier5 3696 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3720 : block checkTier5 3720 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3744 : block checkTier5 3744 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3768 : block checkTier5 3768 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3792 : block checkTier5 3792 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3816 : block checkTier5 3816 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3840 : block checkTier5 3840 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3864 : block checkTier5 3864 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3888 : block checkTier5 3888 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3912 : block checkTier5 3912 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3936 : block checkTier5 3936 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3960 : block checkTier5 3960 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_3984 : block checkTier5 3984 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_4008 : block checkTier5 4008 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_4032 : block checkTier5 4032 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_4056 : block checkTier5 4056 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_4080 : block checkTier5 4080 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5_4104 : block checkTier5 4104 23 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier5Checked : block checkTier5 0 4127 = true :=
  (@block_join checkTier5 0 2064 2063 (@block_join checkTier5 0 1032 1032 (@block_join checkTier5 0 504 528 (@block_join checkTier5 0 240 264 (@block_join checkTier5 0 120 120 (@block_join checkTier5 0 48 72 (@block_join checkTier5 0 24 24 tier5_0 tier5_24) (@block_join checkTier5 48 24 48 tier5_48 (@block_join checkTier5 72 24 24 tier5_72 tier5_96))) (@block_join checkTier5 120 48 72 (@block_join checkTier5 120 24 24 tier5_120 tier5_144) (@block_join checkTier5 168 24 48 tier5_168 (@block_join checkTier5 192 24 24 tier5_192 tier5_216)))) (@block_join checkTier5 240 120 144 (@block_join checkTier5 240 48 72 (@block_join checkTier5 240 24 24 tier5_240 tier5_264) (@block_join checkTier5 288 24 48 tier5_288 (@block_join checkTier5 312 24 24 tier5_312 tier5_336))) (@block_join checkTier5 360 72 72 (@block_join checkTier5 360 24 48 tier5_360 (@block_join checkTier5 384 24 24 tier5_384 tier5_408)) (@block_join checkTier5 432 24 48 tier5_432 (@block_join checkTier5 456 24 24 tier5_456 tier5_480))))) (@block_join checkTier5 504 264 264 (@block_join checkTier5 504 120 144 (@block_join checkTier5 504 48 72 (@block_join checkTier5 504 24 24 tier5_504 tier5_528) (@block_join checkTier5 552 24 48 tier5_552 (@block_join checkTier5 576 24 24 tier5_576 tier5_600))) (@block_join checkTier5 624 72 72 (@block_join checkTier5 624 24 48 tier5_624 (@block_join checkTier5 648 24 24 tier5_648 tier5_672)) (@block_join checkTier5 696 24 48 tier5_696 (@block_join checkTier5 720 24 24 tier5_720 tier5_744)))) (@block_join checkTier5 768 120 144 (@block_join checkTier5 768 48 72 (@block_join checkTier5 768 24 24 tier5_768 tier5_792) (@block_join checkTier5 816 24 48 tier5_816 (@block_join checkTier5 840 24 24 tier5_840 tier5_864))) (@block_join checkTier5 888 72 72 (@block_join checkTier5 888 24 48 tier5_888 (@block_join checkTier5 912 24 24 tier5_912 tier5_936)) (@block_join checkTier5 960 24 48 tier5_960 (@block_join checkTier5 984 24 24 tier5_984 tier5_1008)))))) (@block_join checkTier5 1032 504 528 (@block_join checkTier5 1032 240 264 (@block_join checkTier5 1032 120 120 (@block_join checkTier5 1032 48 72 (@block_join checkTier5 1032 24 24 tier5_1032 tier5_1056) (@block_join checkTier5 1080 24 48 tier5_1080 (@block_join checkTier5 1104 24 24 tier5_1104 tier5_1128))) (@block_join checkTier5 1152 48 72 (@block_join checkTier5 1152 24 24 tier5_1152 tier5_1176) (@block_join checkTier5 1200 24 48 tier5_1200 (@block_join checkTier5 1224 24 24 tier5_1224 tier5_1248)))) (@block_join checkTier5 1272 120 144 (@block_join checkTier5 1272 48 72 (@block_join checkTier5 1272 24 24 tier5_1272 tier5_1296) (@block_join checkTier5 1320 24 48 tier5_1320 (@block_join checkTier5 1344 24 24 tier5_1344 tier5_1368))) (@block_join checkTier5 1392 72 72 (@block_join checkTier5 1392 24 48 tier5_1392 (@block_join checkTier5 1416 24 24 tier5_1416 tier5_1440)) (@block_join checkTier5 1464 24 48 tier5_1464 (@block_join checkTier5 1488 24 24 tier5_1488 tier5_1512))))) (@block_join checkTier5 1536 264 264 (@block_join checkTier5 1536 120 144 (@block_join checkTier5 1536 48 72 (@block_join checkTier5 1536 24 24 tier5_1536 tier5_1560) (@block_join checkTier5 1584 24 48 tier5_1584 (@block_join checkTier5 1608 24 24 tier5_1608 tier5_1632))) (@block_join checkTier5 1656 72 72 (@block_join checkTier5 1656 24 48 tier5_1656 (@block_join checkTier5 1680 24 24 tier5_1680 tier5_1704)) (@block_join checkTier5 1728 24 48 tier5_1728 (@block_join checkTier5 1752 24 24 tier5_1752 tier5_1776)))) (@block_join checkTier5 1800 120 144 (@block_join checkTier5 1800 48 72 (@block_join checkTier5 1800 24 24 tier5_1800 tier5_1824) (@block_join checkTier5 1848 24 48 tier5_1848 (@block_join checkTier5 1872 24 24 tier5_1872 tier5_1896))) (@block_join checkTier5 1920 72 72 (@block_join checkTier5 1920 24 48 tier5_1920 (@block_join checkTier5 1944 24 24 tier5_1944 tier5_1968)) (@block_join checkTier5 1992 24 48 tier5_1992 (@block_join checkTier5 2016 24 24 tier5_2016 tier5_2040))))))) (@block_join checkTier5 2064 1032 1031 (@block_join checkTier5 2064 504 528 (@block_join checkTier5 2064 240 264 (@block_join checkTier5 2064 120 120 (@block_join checkTier5 2064 48 72 (@block_join checkTier5 2064 24 24 tier5_2064 tier5_2088) (@block_join checkTier5 2112 24 48 tier5_2112 (@block_join checkTier5 2136 24 24 tier5_2136 tier5_2160))) (@block_join checkTier5 2184 48 72 (@block_join checkTier5 2184 24 24 tier5_2184 tier5_2208) (@block_join checkTier5 2232 24 48 tier5_2232 (@block_join checkTier5 2256 24 24 tier5_2256 tier5_2280)))) (@block_join checkTier5 2304 120 144 (@block_join checkTier5 2304 48 72 (@block_join checkTier5 2304 24 24 tier5_2304 tier5_2328) (@block_join checkTier5 2352 24 48 tier5_2352 (@block_join checkTier5 2376 24 24 tier5_2376 tier5_2400))) (@block_join checkTier5 2424 72 72 (@block_join checkTier5 2424 24 48 tier5_2424 (@block_join checkTier5 2448 24 24 tier5_2448 tier5_2472)) (@block_join checkTier5 2496 24 48 tier5_2496 (@block_join checkTier5 2520 24 24 tier5_2520 tier5_2544))))) (@block_join checkTier5 2568 264 264 (@block_join checkTier5 2568 120 144 (@block_join checkTier5 2568 48 72 (@block_join checkTier5 2568 24 24 tier5_2568 tier5_2592) (@block_join checkTier5 2616 24 48 tier5_2616 (@block_join checkTier5 2640 24 24 tier5_2640 tier5_2664))) (@block_join checkTier5 2688 72 72 (@block_join checkTier5 2688 24 48 tier5_2688 (@block_join checkTier5 2712 24 24 tier5_2712 tier5_2736)) (@block_join checkTier5 2760 24 48 tier5_2760 (@block_join checkTier5 2784 24 24 tier5_2784 tier5_2808)))) (@block_join checkTier5 2832 120 144 (@block_join checkTier5 2832 48 72 (@block_join checkTier5 2832 24 24 tier5_2832 tier5_2856) (@block_join checkTier5 2880 24 48 tier5_2880 (@block_join checkTier5 2904 24 24 tier5_2904 tier5_2928))) (@block_join checkTier5 2952 72 72 (@block_join checkTier5 2952 24 48 tier5_2952 (@block_join checkTier5 2976 24 24 tier5_2976 tier5_3000)) (@block_join checkTier5 3024 24 48 tier5_3024 (@block_join checkTier5 3048 24 24 tier5_3048 tier5_3072)))))) (@block_join checkTier5 3096 504 527 (@block_join checkTier5 3096 240 264 (@block_join checkTier5 3096 120 120 (@block_join checkTier5 3096 48 72 (@block_join checkTier5 3096 24 24 tier5_3096 tier5_3120) (@block_join checkTier5 3144 24 48 tier5_3144 (@block_join checkTier5 3168 24 24 tier5_3168 tier5_3192))) (@block_join checkTier5 3216 48 72 (@block_join checkTier5 3216 24 24 tier5_3216 tier5_3240) (@block_join checkTier5 3264 24 48 tier5_3264 (@block_join checkTier5 3288 24 24 tier5_3288 tier5_3312)))) (@block_join checkTier5 3336 120 144 (@block_join checkTier5 3336 48 72 (@block_join checkTier5 3336 24 24 tier5_3336 tier5_3360) (@block_join checkTier5 3384 24 48 tier5_3384 (@block_join checkTier5 3408 24 24 tier5_3408 tier5_3432))) (@block_join checkTier5 3456 72 72 (@block_join checkTier5 3456 24 48 tier5_3456 (@block_join checkTier5 3480 24 24 tier5_3480 tier5_3504)) (@block_join checkTier5 3528 24 48 tier5_3528 (@block_join checkTier5 3552 24 24 tier5_3552 tier5_3576))))) (@block_join checkTier5 3600 264 263 (@block_join checkTier5 3600 120 144 (@block_join checkTier5 3600 48 72 (@block_join checkTier5 3600 24 24 tier5_3600 tier5_3624) (@block_join checkTier5 3648 24 48 tier5_3648 (@block_join checkTier5 3672 24 24 tier5_3672 tier5_3696))) (@block_join checkTier5 3720 72 72 (@block_join checkTier5 3720 24 48 tier5_3720 (@block_join checkTier5 3744 24 24 tier5_3744 tier5_3768)) (@block_join checkTier5 3792 24 48 tier5_3792 (@block_join checkTier5 3816 24 24 tier5_3816 tier5_3840)))) (@block_join checkTier5 3864 120 143 (@block_join checkTier5 3864 48 72 (@block_join checkTier5 3864 24 24 tier5_3864 tier5_3888) (@block_join checkTier5 3912 24 48 tier5_3912 (@block_join checkTier5 3936 24 24 tier5_3936 tier5_3960))) (@block_join checkTier5 3984 72 71 (@block_join checkTier5 3984 24 48 tier5_3984 (@block_join checkTier5 4008 24 24 tier5_4008 tier5_4032)) (@block_join checkTier5 4056 24 47 tier5_4056 (@block_join checkTier5 4080 24 23 tier5_4080 tier5_4104))))))))
lemma lowerTier5 (i : Nat) (hi : i < 4127) :
    Impossible restrictedTarget 5 ((memoState readWire (nodes5 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier4
    (block_at checkTier5 tier5Checked (Nat.zero_le _) (by simpa using hi))

def nodes6_0 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c5b21f2, 0xc004001), (0x1ef0e1260e2710f1c6461f2, 0x3), (0x1ef0e1260e2710c8c5b2246, 0xc004001), (0x1ef0e1260e2710f1c646246, 0x3), (0x1ef0e1260e2710f1c6462d2, 0x28012008003801800a004), (0xf7870930715b878e323, 0x28013009004402000f007003401800b), (0x1ef0e1260e2b70f1c6462d9, 0xd806803201800b805802a004), (0x1ef0e1260e2b7138878e323, 0x5602a01480a004e0260128090046022010808003e01e00e807001c00c), (0x1ef0e1260e2710f1c64618e, 0xc806203001780b805a02c), (0xf787093070f1c6462b6, 0x7003701b00d4068033), (0x1ef0e1260e1e38c8c5b22b6, 0x1f80f807a03c01d80e807202c), (0x1ef0e1260e2710f1c6462b6, 0x258128092048023811808a0440218108082040), (0x1ef0e1260e2710f1c6462d6, 0x1480a2050027813809a04c), (0xf78709348938878e323, 0x2c81600ae05602a81500a6041), (0x1ef0e126912710f1c6462d9, 0x2f01740b805b02d0138072015), (0x1ef0e12691307138878e323, 0x1800be054), (0x1ef0e1260e2710f1c646101, 0x19c0cc065032018c0c4061), (0xf787092710f1c6462c2, 0xd806b03501a40d0040), (0x1ef0e124e21e38c8c5b22c2, 0x3881c00de06e036818c074016), (0x1ef0e1260e2710f1c6462c2, 0x0), (0x1ef0e1260e2710f1c6462d7, 0x1e00ee07603a81d00e6072), (0xf7877a307138878e323, 0x3f81f80fa07c03d81e80f2043), (0x1ef0ef460e2710f1c6462d9, 0x4102041000760368168076017), (0x1ef0ef4709307138878e323, 0x21010607a), (0x1ef0e1260e2710f1c646084, 0x22c114089044021c10c085), (0xf7860e2710f1c6462c8, 0x12008f0470234118042), (0x1ef0c1c4e21e38c8c5b22c8, 0x498248122089037016c078018), (0x1ef0e1260e2710f1c6462c8, 0x0), (0x1ef0e1260e2710f1c6462d8, 0x26813209804b825812a094), (0x102c709307138878e323, 0x50828013e09e04e8270136045), (0x2058e1260e2710f1c6462d9, 0x510268122080037817007a019), (0x2058f78709307138878e323, 0x29014609c)] : List MemoNode).getD (i - 0) (0, 0)
def nodes6_32 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64601b, 0x2ac1540a9054029c14c0a5), (0xe1260e2710f1c6462cb, 0x1600af05702b4158044), (0x1c24c1c4e21e38c8c5b22cb, 0x5882ac124081038017407c01a), (0x1ef0e1260e2710f1c6462cb, 0x0), (0xf7870930713888742d9, 0x6283101860c2060830017e0be05e82f01760ba05c82e016e0b605a82d01660b20588288126082038817807e01b), (0x1ef0e1260e27110e86462d9, 0xca064832018e0c6), (0x1ef0e1260e27110e878e2d9, 0x1980cb), (0x1ef0e1260e2710f1c5d82d9, 0x3441a00cf067033403a01c), (0x1ef0e1260e2710f1c5b225a, 0x34817200c), (0x1ef0e1260e2710d786462d9, 0x69833803e01e), (0x1ef0e1260e2710c8c5b21fd, 0x1ac0d506a034817200e), (0x1ef0e1260e2710dec6462d9, 0x35c0c005f), (0x1ef0e1260e2710c8c5b220a, 0x3641b0054), (0x1ef0e1260e2710e6c6462d9, 0x368108083), (0x1ef0e1260e2710c8c5b2215, 0x3701b607a), (0x1ef0e1260e2710ecc6462d9, 0x3741480a3), (0x1ef0e1260e2710c8c5b221e, 0x37c1bc09c), (0x1ef0e124e22270f1c6462d9, 0x3801a80cf06002b413a08d03d8118080020), (0x1ef0e124e21e38c8c5b2129, 0xe106082b813c08e03e011c082021), (0x1ef0c1c4e22470f1c6462d9, 0x3881aa0d006102bc13e06902b0120084022), (0x1ef0c1c4e21e38c8c5b20a7, 0xe306182c014006a02b8124086023), (0x1c24c1c4e225e8f1c6462d9, 0x3901ac0d1062023c0fc06b02c0128088024), (0x1c24c1c4e21e38c8c5b2038, 0xe506282400fe06c02c812c08a025), (0x1ef0e1260e27110e86461f2, 0x3a41d00e7073000c004001), (0x1ef0e1260e27110e878e246, 0x75000c004001), (0xf78709307105478e323, 0x3c01de0ee07683b01d60ea073033018e0b5), (0x1ef0e1260e21d105478e323, 0x1ee0f607a83d01e60f207883a81cc0b6), (0x1ef0e1260e271105478e323, 0x10308104042000ff07f03f41f80fb07d03e41f00b7), (0x1ef0e1260e2dc938878e323, 0x10b085042421010708304142080f1), (0xf787093070f1c6461a6, 0x222110087843821a10c), (0x1ef0e1260e21d0f1c6461a6, 0x8c045c22c11508a044c2240b8), (0x1ef0e1260e2710f1c6461a6, 0x92048c244121090047c23c11d08e046c234119)] : List MemoNode).getD (i - 32) (0, 0)
def nodes6_64 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c6461e7, 0x9504a425012709304942240b9), (0xf78709271109c78e323, 0x9784b825a12c09583e01ce0c8), (0x1ef0e124e221d109c78e323, 0x13409984c826213008983c81ce0ba), (0x1ef0e1260e271109c78e323, 0x0), (0x1ef0e126cc307138878e323, 0x9d84e827213809b84d826a130), (0xf787092710f1c64611f, 0x28013f09f04f42780f9), (0x1ef0e124e221d0f1c64611f, 0xa285102861420a084501e60bb), (0x1ef0e1260e2710f1c64611f, 0x0), (0x1ef0e1260e2710f1c6461eb, 0x52c2941490a4051c28c141), (0xf7860e27110c078e323, 0xa8053c29c14d0a603e81d00c9), (0x1ef0c1c4e221d10c078e323, 0x1530a9054428413108a83d01d00bc), (0x1ef0e1260e27110c078e323, 0x0), (0x1ef0f48709307138878e323, 0xad05642b01570ab05542a8151), (0xf7860e2710f1c64609d, 0x2be15e0ae85702b60fb), (0x1ef0c1c4e221d0f1c64609d, 0xb105842c014309904581ea0bd), (0x1ef0e1260e2710f1c64609d, 0x0), (0x1ef0e1260e2710f1c6461ec, 0x5a02ce1660b285902c6160), (0xe1260e27110d878e323, 0xb685b02d616a0b483f01d20ca), (0x1c24c1c4e221d10d878e323, 0x16e0b0854828813308b83d81d20be), (0x1ef0e1260e27110d878e323, 0x0), (0x20c4f78709307138878e323, 0xba85d02e61720b885c02de16e), (0xe1260e2710f1c64602f, 0x2f41790bc05dc2ec0fd), (0x1c24c1c4e221d0f1c64602f, 0xbd85882a614509a04601ee0bf), (0x1ef0e1260e2710f1c64602f, 0x0), (0x1ef0e1260e2710f1c6461ed, 0x60430017f0bf05f42f817b), (0x1ef0e124e222710e878e323, 0x1820bb85a82b814d08f83f81f00c0), (0x1ef0e124e221d0f1c646129, 0x1830bc05ac2ba14e09003fc1f20c1), (0x1ef0c1c4e224710e878e323, 0x1840bc85b027a12c09084001f40c2), (0x1ef0c1c4e221d0f1c6460a7, 0x1850bd05b427c12d09104041f60c3), (0x1c24c1c4e225e90e878e323, 0x1860af053c27e12e09184081f80c4), (0x1c24c1c4e221d0f1c646038, 0x1870af854028012f092040c1fa0c5), (0x1ef0e1260e2710f1c6462d9, 0xab04d02240ec06302700b0008002)] : List MemoNode).getD (i - 64) (0, 0)
def nodes6_96 (i : Nat) : MemoNode := ([(0x1ef0e1260e27110e878e323, 0x17b0b705802a214109804481e2002), (0x1ef0e1260e2710f1c6461ee, 0x628312188), (0x1ef0e1260e296938878e323, 0xc8864031e18e0c68630316105), (0x1ef0e1260e2710f1c646185, 0x66c3341990cc065c32c1950ca064c32401d), (0x1ef0e1260e271100478e323, 0x0), (0x1ef0e1260e2710f1c6461ef, 0xcf867833a19c), (0x1ef0e12666307138878e323, 0xd306943481a30d10684340135), (0x1ef0e1260e2710f1c6460f1, 0x1a7), (0x1ef0e1260e271100c78e323, 0x0), (0x1ef0e1260e2710f1c6461f0, 0xd586a83521a8), (0x1ef0eb6709307138878e323, 0xd906c43601af0d706b4358154), (0x1ef0e1260e2710f1c646075, 0x1b3), (0x1ef0e1260e271101c78e323, 0x0), (0x1ef0e1260e2710f1c6461f1, 0xdb86d836a1b4), (0x2004f78709307138878e323, 0xdf06f43781bb0dd06e437016f), (0x1ef0e1260e2710f1c64600d, 0x1bf), (0x1ef0e1260e271102878e323, 0x0), (0xf78709307138848c1f2, 0x1c70e307143881c30e107043800b2), (0x1ef0e1260e2710c8c48c1f2, 0xc6), (0x1ef0e1260e2710f1c48c1f2, 0xcb), (0x1ef0e1260e2710d786461f2, 0x198), (0x1ef0e1260e2710c8c3fa1f2, 0x3961ca0e48720316105), (0x1ef0e1260e2710dec6461f2, 0x1a7), (0x1ef0e1260e2710c8c4141f2, 0x1ce0e68730340135), (0x1ef0e1260e2710e6c6461f2, 0x1b3), (0x1ef0e1260e2710c8c42a1f2, 0x1d10e8073c358154), (0x1ef0e1260e2710ecc6461f2, 0x1bf), (0x1ef0e1260e2710c8c43c1f2, 0x1d40e9874837016f), (0x1ef0e124e22270f1c6461f2, 0xe48708332188), (0x1ef0e124e21e38c8c3e4129, 0x1c3), (0x1ef0c1c4e22470f1c6461f2, 0xe50710334189), (0x1ef0c1c4e21e38c8c3e40a7, 0x1c5)] : List MemoNode).getD (i - 96) (0, 0)
def nodes6_128 (i : Nat) : MemoNode := ([(0x1c24c1c4e225e8f1c6461f2, 0xe5871833618a), (0x1c24c1c4e21e38c8c3e4038, 0x1c7), (0x1ef0e1260e2710f1c64623f, 0x0), (0x1ef0e1260e2a7938878e323, 0x7783ba1dc0ed87683b21d80eb87583aa104), (0x1ef0e1260e2710f1c646189, 0xf287903c61e20f087803be01f), (0x1ef0e1260e2710f1c69a323, 0x7a03ce1e6), (0x1ef0e1260e2710f1c646240, 0x0), (0x1ef0e12684307138878e323, 0x0), (0x1ef0e1260e2710f1c6460f5, 0x7b83da1ec0f587a83d2060), (0x1ef0e1260e2710f1c69e323, 0xf907c43e01ef), (0x1ef0e1260e2710f1c646243, 0x0), (0x1ef0ee0709307138878e323, 0x0), (0x1ef0e1260e2710f1c646079, 0x7e03ee1f60fa87d03e6084), (0x1ef0e1260e2710f1c6a2323, 0xfe07ec3f41f9), (0x1ef0e1260e2710f1c646245, 0x0), (0x203cf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646011, 0x8084022000ff87f83fa0a4), (0x1ef0e1260e2710f1c6a6323, 0x1030814408203), (0x1ef0e1260e2710f1c5d8246, 0x104882040e1e5), (0x1ef0e1260e2710f1c4b4246, 0x8283aa104), (0x1ef0e124e22270f1c646246, 0x10387983ac1c2), (0x1ef0e124e21e38c8c48c129, 0x1c3), (0x1ef0c1c4e22470f1c646246, 0x104079c3ae1c4), (0x1ef0c1c4e21e38c8c48c0a7, 0x1c5), (0x1c24c1c4e225e8f1c646246, 0x10487a03b01c6), (0x1c24c1c4e21e38c8c48c038, 0x1c7), (0x1ef0e1260e2710f1c5d8192, 0x41e20e1068830416001), (0x1ef0e1260e2710f1c646192, 0x43021710b0854428213109084442020c), (0x1ef0e1260e271109078e323, 0x222110888043e21e10e887043621a10c844819a01d), (0x1ef0e1260e2710f1c64624d, 0x0), (0x1ef0e1260e1e38c8c5d825a, 0x830416001), (0x1ef0e1260e2710f1c64625a, 0x20c)] : List MemoNode).getD (i - 128) (0, 0)
def nodes6_160 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c6462e6, 0x4502271130894448223), (0x1ef0e1269a307138878e323, 0x45c22d11608ac454229), (0x1ef0e1260e2710f1c646102, 0x22f), (0x1ef0e1260e2710f1c6462a2, 0x0), (0x1ef0e1260e2710f1c6462e9, 0x46a23411988c8462230), (0x1ef0f04709307138878e323, 0x47623a11c88e046e236), (0x1ef0e1260e2710f1c646085, 0x23c), (0x1ef0e1260e2710f1c6462a5, 0x0), (0x1ef0e1260e2710f1c6462eb, 0x48424112008fc47c23d), (0x2074f78709307138878e323, 0x4902471230914488243), (0x1ef0e1260e2710f1c64601c, 0x249), (0x1ef0e1260e2710f1c6462a7, 0x0), (0xf78709307164c78e2ec, 0x4ac25512a094c4a4251128093c49c24d126092c4941e5), (0x1ef0e1260e2c98f1c6462ec, 0x25b12d09644b0257), (0x1ef0e1260e2c9938878e2ec, 0x13189884c226012f89784ba25c), (0x1ef0e1260e1e38d786462ec, 0x13208642240ce), (0x1ef0e1260e1e38c8c5d819c, 0x26813389984ca1e5), (0xf787092270f1c6462ec, 0x4d626a13488bc440216106881c3100cf), (0x1ef0e124e22270f1c6462ec, 0x4de26e13689b04bc20d), (0x1ef0e1260e2270f1c6462ec, 0x13808bc454229), (0x1ef0e124e21e38c8c5d8129, 0x13989c84e225f), (0x1ef0e1260e1e38c8c5d81ac, 0x9d44e8271), (0xf7860e2470f1c6462ec, 0x4f027713b08f044221710708203120d0), (0x1ef0c1c4e22470f1c6462ec, 0x4f427913909b04c020e), (0x1ef0e1260e2470f1c6462ec, 0x13d88f046e236), (0x1ef0c1c4e21e38c8c5d80a7, 0x13e89f04da261), (0x1ef0e1260e1e38c8c5d81ba, 0x9fc4fc27c), (0xe1260e25e8f1c6462ec, 0x504281140092444421810788243140d1), (0x1c24c1c4e225e8f1c6462ec, 0x4fa27913989b84c420f), (0x1ef0e1260e25e8f1c6462ec, 0x1418924488243), (0x1c24c1c4e21e38c8c5d8038, 0x14209e84de263), (0x1ef0e1260e1e38c8c5d81c5, 0xa1850a284)] : List MemoNode).getD (i - 160) (0, 0)
def nodes6_192 (i : Nat) : MemoNode := ([(0x1ef0e1260e2c98f1c646192, 0xa285122881438830416001), (0x1ef0e1260e2c9938878e25a, 0x1458830416001), (0x1ef0e1260e2d7964c78e323, 0x52028f1470a3451802c), (0x1ef0e1260e2c98f1c6461fd, 0x29514a0a4c524291), (0xf7870930713886e0323, 0x29b14d0a6453029714b0a4851628712e896049a00d), (0x1ef0e1260e2710f1c6e0323, 0x1490a3449c02c), (0x1ef0e1260e2c993886e0323, 0x5422a014f8a7853a29c1458a1c49e105), (0xf787093071388646207, 0x54e2a61528a905462a2), (0x1ef0e1260e2710f1c646207, 0x0), (0x1ef0e1260e2c99388646207, 0x1568ab05562aa1548aa04a001f), (0x1ef0e12593271113878e323, 0x2b21588ac055e2ae1510a584bc216), (0x1ef0e125932710f1c646129, 0x15b8ad856a2b41598a8c52e25f), (0x1ef0c1c593271123878e323, 0x2bc15d8ae85722b81520a604c0217), (0x1ef0c1c5932710f1c6460a7, 0x1608b0057e2be15e8a94532261), (0x1c24c1c59327112f478e323, 0x2c61628b105862c21530a684c4218), (0x1c24c1c5932710f1c646038, 0x1658b285922c81638a9c536263), (0xf787092bb138878e323, 0x59a2cc1640b0c57c2b91498a38510259), (0x1ef0e125932bb138878e323, 0x2d21688b4059e2ce1540a70510251), (0x1ef0e1260e2bb138878e323, 0x0), (0x1ef0e126e0307138878e323, 0x16c8b605ae2d616a8b505a62ce), (0xf787092710f1c64614c, 0x59a2cc1648b1057e2ba), (0x1ef0e125932710f1c64614c, 0x16f0b745b82db16d0aa453a252), (0x1ef0e1260e2710f1c64614c, 0x0), (0x1ef0e1260e2710f1c64618a, 0xb905c62e21708b805be2da), (0xf7860e2c3138878e323, 0x5cc2e51650b145682af14a0a3c51225a), (0x1ef0c1c5932c3138878e323, 0x2e91740b9c5b62cf1550a78512253), (0x1ef0e1260e2c3138878e323, 0x0), (0x1ef0f5e709307138878e323, 0x1780bbc5dc2ed1760bac5d42e7), (0xf7860e2710f1c6460c1, 0x5cc2e51658b1856a2b0), (0x1ef0c1c5932710f1c6460c1, 0x1798bc85e22dc1680aac53e254), (0x1ef0e1260e2710f1c6460c1, 0x0), (0x1ef0e1260e2710f1c64618b, 0xbe45f02f717b0bd45e82f1)] : List MemoNode).getD (i - 192) (0, 0)
def nodes6_224 (i : Nat) : MemoNode := ([(0xe1260e2c7938878e323, 0x5f62fa1600aec56c2b114a8a4051425b), (0x1c24c1c5932c7938878e323, 0x2fc1790ba05ba2d11560a80514255), (0x1ef0e1260e2c7938878e323, 0x0), (0x20d4f78709307138878e323, 0x1818c0860230017f8bf85fa2fc), (0xe1260e2710f1c64604a, 0x5f62fa1608af056e2b2), (0x1c24c1c5932710f1c64604a, 0x1820bcc5d22de1690ab4542256), (0x1ef0e1260e2710f1c64604a, 0x0), (0x1ef0e1260e2710f1c64618c, 0xc286123081838c1860a304), (0x1ef0e1260e2710f1c6462ec, 0x14209f04e220b), (0x1ef0e1260e2710fd078e323, 0x30e1868c306160f1), (0x1ef0e1260e2710f1c6d8323, 0x0), (0x1ef0e1260e2c9938878e323, 0x30417e0bc45ce2da167082c20a01f), (0x1ef0e1260e2710f1c64618f, 0x3121888c4061e211), (0xf78709322138878e323, 0x18c0c5c62c31518a0c4c59a2cc), (0x1ef0e126442710f1c646192, 0x31f18f0c7463831b18d0c6442c211), (0x1ef0e12644307138878e323, 0xc806262d5), (0x1ef0e1260e2710f1c6460ed, 0x64a3241918c88642210), (0xf787092a9138878e323, 0x6523281938c9859a2cc), (0x1ef0e125522710f1c646192, 0x3301978cb865a32c1958ca842c210), (0x1ef0e1260e2a9138878e323, 0x0), (0x1ef0e1260e2710f1c646190, 0x3341998cc8662213), (0xf7873f307138878e323, 0x19d0ce467033719b0cd45cc2e5), (0x1ef0e7e60e2710f1c646192, 0x33f19f0cf467833b1950c6442e213), (0x1ef0e7e709307138878e323, 0xd0066e2ec), (0x1ef0e1260e2710f1c646071, 0x68a3441a18d08682212), (0xf7860e2ac938878e323, 0x6923481a38d185cc2e5), (0x1ef0c1c5592710f1c646192, 0x34e1a68d3069634a1958c6842e212), (0x1ef0e1260e2ac938878e323, 0x0), (0x1ef0e1260e2710f1c646191, 0x3521a88d4069e215), (0xfd6709307138878e323, 0x1ac0d5c6ac3551aa0d4c5f62fa), (0x1face1260e2710f1c646192, 0x35b1ad0d6469433b1960c6c430215), (0x1facf78709307138878e323, 0xd706ae2ff)] : List MemoNode).getD (i - 224) (0, 0)
def nodes6_256 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c646009, 0x6c23601af8d786ba214), (0xe1260e2ae938878e323, 0x6ca3641b18d885f62fa), (0x1c24c1c55d2710f1c646192, 0x3681b38d9869633c1968c70430214), (0x1ef0e1260e2ae938878e323, 0x0), (0xf787093070f1c4b4192, 0x36a1b48d986b234c19e8cb863a24a), (0x1ef0e1260e1e38c8c4b4192, 0x257), (0x1ef0e1260e2710f1c4b4192, 0xdc06de36e1b68db06d625c), (0x1ef0e1260e1e38d78646192, 0x522198), (0x1ef0e1260e1e38c8c338192, 0x6e83731b90dc46160f1), (0xf787092270f1c646192, 0x6ec3751b38d6869a33e18609c441a199), (0x1ef0e124e22270f1c646192, 0xde86f23781bb8dac6c43531a30cd456620d), (0x1ef0e1260e2270f1c646192, 0x64a313), (0x1ef0e124e21e38c8c324129, 0x37c1bd8db06c63541a38cd855c216), (0x1ef0e1260e1e38c8c358192, 0x6fe37e1be8c805aa216), (0xf7860e2470f1c646192, 0x7023801b40d6c65e31e18689f041c19a), (0x1ef0c1c4e22470f1c646192, 0xe0c70437b1bb8db46c83551930c5457a20e), (0x1ef0e1260e2470f1c646192, 0x68a337), (0x1ef0c1c4e21e38c8c3240a7, 0x3841bc0db86ca3561938c58570217), (0x1ef0e1260e1e38c8c374192, 0x70e3861c28d005d8217), (0xe1260e25e8f1c646192, 0x7123881a70cfc66031f1870a1041e19b), (0x1c24c1c4e225e8f1c646192, 0xe1070437c1bc8dbc6903391940c5c58e20f), (0x1ef0e1260e25e8f1c646192, 0x6c2357), (0x1c24c1c4e21e38c8c324038, 0x3831bd0dc069233a1948c60584218), (0x1ef0e1260e1e38c8c38a192, 0x71838b1c50d705fe218), (0x1ef0e1260e271100878e323, 0x414104), (0x1ef0e1260e2710f1c6462e4, 0x1c98e487223901c78e3871a004), (0x1ef0e1260e2710f1c646251, 0x0), (0x1ef0e12685307138878e323, 0x0), (0x1ef0e1260e2710f1c6460f6, 0xe647303971cb0e5472822a), (0x1ef0e1260e2710f1c68e323, 0x1ce8e7073639a), (0x1ef0e1260e2710f1c646256, 0x0), (0x1ef0ee2709307138878e323, 0x0)] : List MemoNode).getD (i - 256) (0, 0)
def nodes6_288 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64607a, 0xe8c7443a11d00e7c73c237), (0x1ef0e1260e2710f1c692323, 0x1d38e9874a3a4), (0x1ef0e1260e2710f1c646259, 0x0), (0x2040f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646012, 0xeb47583ab1d50ea4750244), (0x1ef0e1260e2710f1c696323, 0x1d88ec075e3ae), (0x1ef0e1260e2d78f1c64625a, 0x764265), (0x1ef0e1260e1e38c8c4b41fd, 0x1d98e4c1a4004), (0x1ef0e124e22270f1c64625a, 0x6d6271), (0x1ef0e124e21e38c8c4b4129, 0x36c), (0x1ef0c1c4e22470f1c64625a, 0x6da27c), (0x1ef0c1c4e21e38c8c4b40a7, 0x36e), (0x1c24c1c4e225e8f1c64625a, 0x6de284), (0x1c24c1c4e21e38c8c4b4038, 0x370), (0x1ef0e1260e2710f1c5fc105, 0xed4768001), (0x1ef0e1260e2710f1c646105, 0x3b5), (0x1ef0e1260e27110b878e323, 0x76c141), (0x1ef0e1260e2710f1c64624a, 0x0), (0x1ef0e1260e2c1938878e323, 0xeec7743b91dc0edc5b42cd), (0x1ef0e1260e2710f1c646261, 0x7803bf1df0ef47782cd), (0x1ef0e124e21e38c8c5fc269, 0x3c21e08ed4768001), (0x1ef0e1260e2710f1c646269, 0x3b5), (0x1ef0e1260e2710f1c6462fc, 0x1e30f147883c3), (0xf78784307138878e323, 0x7a43d11e80f3c79c3cd1e60f2c7943c91e40f1c7823bd), (0x1ef0f0860e2710f1c6462fe, 0x3d51ea0f4c7883c1), (0x1ef0f08709307138878e323, 0xf5c7ac3d0), (0x1ef0e1260e2710f1c646086, 0xf687b23d8), (0xf7860e2710f1c646299, 0x7be3de1ee8f707b63bc), (0x1ef0c1c4e21e38c8c5fc299, 0x1f10f847c03d8), (0x1ef0e1260e2710f1c646299, 0x0), (0x1ef0e1260e2710f1c6462fd, 0x1f30f947c83e3), (0x103e709307138878e323, 0x7e43f11f80fbc7dc3ed1f60fac7d43e91f40f9c7843bf)] : List MemoNode).getD (i - 288) (0, 0)
def nodes6_320 (i : Nat) : MemoNode := ([(0x207ce1260e2710f1c6462fe, 0x3f31f30f807a63c2), (0x207cf78709307138878e323, 0xfd47e83f2), (0x1ef0e1260e2710f1c64601d, 0xfe07ee3f6), (0xe1260e2710f1c64629c, 0x7fa3fc1fd8fe87f23be), (0x1c24c1c4e21e38c8c5fc29c, 0x1ff0fe07c23d4), (0x1ef0e1260e2710f1c64629c, 0x0), (0xf7870935a938878e2fe, 0x103481840b2051024810407203101480840320110048003ff1ff0fcc7c43d5), (0x1ef0e126b52710f1c6462fe, 0x104882241020790387ce3c7), (0x1ef0e126b5307138878e2fe, 0x413), (0x1ef0e124e21e38dec6462fe, 0x4141f40f2076c141), (0x1ef0e124e21e38c8c5fc10f, 0x83041720b10547d23c9), (0x1ef0e124e22270f1c6462fe, 0x20c8fe87d43dc1e50f0076e2da), (0x1ef0e124e21e38c8c5fc129, 0x1fd8fac7ba3cb), (0x1ef0c1c4e22470f1c6462fe, 0x41a2030ff07d83bc), (0x1ef0c1c4e21e38c8c5fc0a7, 0x41b2038ff47da3bd), (0x1c24c1c4e225e8f1c6462fe, 0x41c2040f7879a3be), (0x1c24c1c4e21e38c8c5fc038, 0x41d2048f7c79c3bf), (0x1ef0e125bd2710f1c6462fe, 0x20f0fbc7ae3d6), (0x1ef0e124e21e38c8c5fc152, 0x210107c7e03d0), (0x1ef0e125e92710f1c6462fe, 0x2108fd47e83d1), (0x1ef0e124e21e38c8c5fc163, 0x21190887e43d2), (0x1ef0e126b52710f1c646105, 0x109c84c4252120ed4768001), (0x1ef0e126b5307138878e269, 0xed4768001), (0x1ef0e126c835a938878e323, 0x85842b21510a4850063), (0x1ef0e126b52710f1c64620a, 0x10cc86443121810bc85c42d), (0xf787093071388724323, 0x87a43c21d90e887243821b90d886a434218109081e053), (0x1ef0e1260e2710f1c724323, 0x10c0852063), (0x1ef0e126b53071388724323, 0x443221110488043f21f1090804135), (0xf787093071388646211, 0x892448223911888a444), (0x1ef0e1260e2710f1c646211, 0x0), (0x1ef0e126b53071388646211, 0x227913889a44c2259128806060), (0x1ef0e126b5271113878e323, 0x22a114c8a44512281110868269)] : List MemoNode).getD (i - 320) (0, 0)
def nodes6_352 (i : Nat) : MemoNode := ([(0x1ef0e126b52710f1c646129, 0x8b645a22c91608ae45622a911486a210), (0xf78709307120c78e323, 0x8c846323111848c045f22f11748b84312151094820269), (0x1ef0e1260e271120c78e323, 0x11b08d646a23491a08ce4662329158598269), (0x1ef0e126b5307120c78e323, 0x47023791b88da44a21f10948082d5), (0xf787093070f1c6461b4, 0x8e847323911c48a0314), (0x1ef0e1260e2710f1c6461b4, 0x23e11ec8f447923c11dc8ec47522b9140598210), (0x1ef0e126b53070f1c6461b4, 0x24011fc8fc47d22590fc80a22a), (0x1ef0d6a60e271123878e323, 0x48324112048f2469232911886c406), (0x1ef0d6a60e2710f1c6460a7, 0x48624292108f446a233111c86e407), (0x1c24d6a60e27112f478e323, 0x489244121c8f646b2339120870408), (0x1c24d6a60e2710f1c646038, 0x48c24592288f846c2341124872409), (0x1ef0f6a70935a938878e323, 0x92048f24712348c243a), (0x1ef0e126b52710f1c6460c7, 0x92849324912448c443b), (0x20e0f7870935a938878e323, 0x93049724b12548c643c), (0x1ef0e126b52710f1c646050, 0x93849b24d12648c843d), (0xf7869c307138878e323, 0x93c49d24d925892648b24411948b045121910ac84c411), (0x1ef0d6a69c307138878e323, 0x4a1250127c8fa46d226110084c40a), (0x1ef0e1269c307138878e323, 0x124c91e48e), (0x1ef0f70709307138878e323, 0x254129c94c4a5252128c94449f), (0xf7860e2710f1c6460d1, 0x95248c24491988b2452), (0x1ef0d6a60e2710f1c6460d1, 0x25612ac95447e237113488240b), (0x1ef0e1260e2710f1c6460d1, 0x0), (0x1ef0e1260e2710f1c6460fb, 0x12c89624b025792b895a4aa), (0xe126aa307138878e323, 0x9684b324e1250920485241119c8b445321990b084e412), (0x1c24d6a6aa307138878e323, 0x4b525592808fe46f227110884e40c), (0x1ef0e126aa307138878e323, 0x1270930497), (0x20e4f78709307138878e323, 0x25e12ec9744b925c12dc96c4b5), (0xe1260e2710f1c646057, 0x97a48624191a08b6454), (0x1c24d6a60e2710f1c646057, 0x25f12b0942480238113c88640d), (0x1ef0e1260e2710f1c646057, 0x0), (0x1ef0e1260e2710f1c6460fc, 0x13109864c2260930097e4be), (0x1ef0e1260e2710f1c6462fe, 0x3f81f30f607883b4)] : List MemoNode).getD (i - 352) (0, 0)
def nodes6_384 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f8c78e323, 0x9924c8263931898a130), (0x1ef0e1260e2710f1c71e323, 0x0), (0x1ef0e1260e287138878e323, 0x133899a4cc265932859c2cc), (0x1ef0e1260e27111e478e323, 0x99e2cc), (0x1ef0e126b5307138878e323, 0x4be25a92a893e3b416a88a826a060), (0x1ef0e1260e2710f1c646103, 0x13449a048f), (0x1ef0e4e709307138878e323, 0x26a134c9a44a6), (0x1ef0e1260e2710f1c64606d, 0x4d5), (0x1ef0e12686307138878e323, 0x0), (0x1ef0e1260e2710f1c646104, 0x135c9ac498), (0x1f60f78709307138878e323, 0x26d13649b04ba), (0x1ef0e1260e2710f1c646005, 0x4db), (0x1ef0e12689307138878e323, 0x0), (0xf787092710f1c4d2105, 0x13849c04df26f13749b83ff), (0x1ef0e124e21e38c8c4d2105, 0x40e), (0x1ef0e1260e2710f1c4d2105, 0x413), (0x1ef0e124e21e38dec646105, 0x85a1a7), (0x1ef0e124e21e38c8c21e105, 0x9ca4e4271938898a130), (0x1ef0e124e22270f1c646105, 0x64a22f), (0x1ef0e124e21e38c8c252105, 0x273133c9942ce), (0x1ef0c1c4e22470f1c646105, 0x4de), (0x1ef0c1c4e21e38c8c20a0a7, 0x4df), (0x1c24c1c4e225e8f1c646105, 0x4e0), (0x1c24c1c4e21e38c8c20a038, 0x4e1), (0x1ef0e125bd2710f1c646105, 0x9aa491), (0x1ef0e124e21e38c8c2a4105, 0x274139c9a44a6), (0x1ef0e125e92710f1c646105, 0x9b6499), (0x1ef0e124e21e38c8c2c6105, 0x27513a49b04ba), (0x1ef0e1260e271101878e323, 0x0), (0x1ef0e1260e2710f1c6462e1, 0x27893c09de4ee27693b09d604e), (0x1ef0e1260e2ab938878e323, 0x4f827b93d89ea4f427993c859a211), (0x1ef0e1260e2710f1c6462f5, 0x27d93e89f22cd)] : List MemoNode).getD (i - 384) (0, 0)
def nodes6_416 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c646265, 0x4fc), (0x1ef0ee4709307138878e323, 0x0), (0x1ef0e1260e2710f1c64607e, 0x1408a0250027f93f89fa3d7), (0x1ef0e1260e2710f1c674323, 0x2829410a063c3), (0x1ef0e1260e2710f1c646268, 0x506), (0x2044f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646015, 0x1430a1650a2849420a0e3f5), (0x1ef0e1260e2710f1c67a323, 0x2879438a1a3e3), (0x1ef0e126c82710f1c646269, 0x415), (0x1ef0e124e21e38c8c4d220a, 0x51228894409e204e), (0x1ef0e124e22270f1c646269, 0x28993e49e4211), (0x1ef0e124e21e38c8c4d2129, 0x0), (0x1ef0c1c4e22470f1c646269, 0x13e89e64de), (0x1ef0c1c4e21e38c8c4d20a7, 0x4df), (0x1c24c1c4e225e8f1c646269, 0x13ec9e84e0), (0x1c24c1c4e21e38c8c4d2038, 0x4e1), (0x1ef0f6a7092710f1c646269, 0x9f841f), (0x1ef0e124e21e38c8c4d20c7, 0x28a9450a0a3c3), (0x20e0f787092710f1c646269, 0xa0c422), (0x1ef0e124e21e38c8c4d2050, 0x28b9458a1e3e3), (0x1ef0e1260e2710f1c618088, 0x1464a30001), (0x1ef0e1260e2710f1c646088, 0x519), (0x1ef0e1260e27110d478e323, 0xa34160), (0x1ef0e1260e2710f1c646248, 0x0), (0x1ef0e1260e2c7138878e323, 0x147ca3c51d28e146c5e22e6), (0x1ef0e1260e2710f1c64625d, 0xa485232911484a402e6), (0xf78709353138878e323, 0xa6052f29714b4a5852b29514a4a505272931494a4249e), (0x1ef0e126a62710f1c64630c, 0x53329914c4a4c3c3), (0x1ef0e126a6307138878e323, 0x14d0a5c4aa), (0xf787092710f1c646273, 0xa7253829b94d8a6a520), (0x1ef0e124e21e38c8c618273, 0x29e14eca7448f), (0x1ef0e1260e2710f1c646273, 0x0)] : List MemoNode).getD (i - 416) (0, 0)
def nodes6_448 (i : Nat) : MemoNode := ([(0x1ef0c1c4e21e38c8c61827a, 0x53d2931464a30001), (0x1ef0e1260e2710f1c64627a, 0x519), (0x1ef0e1260e2710f1c64630b, 0x2a09500a7e53e), (0x1046709307138878e323, 0xa9a54c2a59528a925482a39518a8a5442a19508a7a523), (0x208ce1260e2710f1c64630c, 0x54e2a094f4a74531), (0x208cf78709307138878e323, 0x1540a9e54d), (0x1ef0e1260e2710f1c64601e, 0x154caa4551), (0xe1260e2710f1c646290, 0xab05572ab1554aa8522), (0x1c24c1c4e21e38c8c618290, 0x2ac954ca76532), (0x1ef0e1260e2710f1c646290, 0x0), (0xf78793307138878e30c, 0x15a0ace5662b29590ac65622b09580abe55e2ae9570ab655a2ac9538a78533), (0x1ef0f2660e2710f1c64630c, 0x15b4ad856b2b515a4a84525), (0x1ef0f26709307138878e30c, 0x56e), (0x1ef0c1c4e21e38e6c64630c, 0x56f2a1949ca34160), (0x1ef0c1c4e21e38c8c618090, 0xae65722b895c0a88528), (0x1ef0e124e22270f1c64630c, 0x5742af9554a8a520), (0x1ef0e124e21e38c8c618129, 0x5752b01558a8c521), (0x1ef0c1c4e22470f1c64630c, 0x2bb155ca8e5362951490a362f1), (0x1ef0c1c4e21e38c8c6180a7, 0x2ac1520a6e52b), (0x1c24c1c4e225e8f1c64630c, 0x5772b194e0a58522), (0x1c24c1c4e21e38c8c618038, 0x5782b214e4a5a523), (0x1ef0c1c5bd2710f1c64630c, 0x2bc9528a684aa), (0x1ef0c1c4e21e38c8c6180c7, 0x2bd95e8a9652e), (0x1ef0dc860e2710f1c64630c, 0x2be1540a9e52f), (0x1ef0c1c4e21e38c8c6180d8, 0x2bf15f4a9a530), (0x1ef0f2660e2710f1c646088, 0x1608b025802bf9464a30001), (0x1ef0f26709307138878e27a, 0x1464a30001), (0x1ef0f42793307138878e323, 0xb0e5862c29610b06089), (0x1ef0f2660e2710f1c646215, 0x1638b1a58c2c59628b12588), (0xf787093071388754323, 0xb305972cb1654b285932c91644b2058f2c595fcad4079), (0x1ef0e1260e2710f1c754323, 0x162cb08089), (0x1ef0f267093071388754323, 0x59e2ce9670b3659a2cc95fcaba154)] : List MemoNode).getD (i - 448) (0, 0)
def nodes6_480 (i : Nat) : MemoNode := ([(0xf787093071388646219, 0xb485a32d11684b4059f), (0x1ef0e1260e2710f1c646219, 0x0), (0x1ef0f267093071388646219, 0x2d516a4b505a72d31694abc084), (0x1ef0f26709271113878e323, 0x5b02d796b8b5a5ac2d5967cb1e55f), (0x1ef0f267092710f1c646129, 0x5b62da96d0b665b22d89680b20560), (0x1ef0f2660e271123878e323, 0x2dd96e8b725b82db9684b22276), (0x1ef0f2660e2710f1c6460a7, 0xb845c12e016fcb7c5bd2de1688b24212), (0xf7870930712d078e323, 0xb965ca2e49720b8e5c62e29710b8658c2c29600ad6276), (0x1ef0e1260e27112d078e323, 0x173cb9c5cd2e616f4b665b12d696ac5ca276), (0x1ef0f2670930712d078e323, 0x5d32e91744ba05a52cc9600ac22ec), (0xf787093070f1c6461bf, 0xbae5d62ea9750b6e338), (0x1ef0e1260e2710f1c6461bf, 0x2ee9770bb65da2ec9760b7c5b72da16b85ca212), (0x1ef0f267093070f1c6461bf, 0x2f09780bbe5de2d31668ac4237), (0x1e4ce1260e27112f478e323, 0x5e42f19788bb85ce2e6168cb26563), (0x1e4ce1260e2710f1c646038, 0x5e72f31794bba5cf2e69690b28564), (0x1ef0f6a793307138878e323, 0xbd45e92f41720b2a3d8), (0x1ef0f2660e2710f1c646152, 0xbdc5ed2f617acb92596), (0xf787092ec938878e323, 0xbe25f02f797b4bcc5e32df96e0b5658d2c31604ad83cf), (0x1ef0e1260e2ec938878e323, 0x17b4bd23d8), (0x1ef0f267092ec938878e323, 0x5f32f91778ba05a72cd9604aca4a6), (0xf787092710f1c64615c, 0xbe85e72f21700b725b1), (0x1ef0e1260e2710f1c64615c, 0x0), (0x1ef0f267092710f1c64615c, 0x2fb17d4bbe5d12d41670acc3d7), (0x20f0f78793307138878e323, 0xbf25f82fb97c0b94597), (0x1ef0f2660e2710f1c64605e, 0xbf85fb2fd17c4b96598), (0xf10709307138878e323, 0xbfc5fd2fe17b8bd45cc2e096e8b6a5af2c7161cb0456d), (0x1e4cf10709307138878e323, 0x5ff2fa97c8bc05d22d49674b04567), (0x1ef0f10709307138878e323, 0x17f0bf25f8), (0x20f4f78709307138878e323, 0x3031814c086033011804c005ff), (0xe1260e2710f1c646064, 0xc0e5cd2e116ecb6c5b0), (0x1e4ce1260e2710f1c646064, 0x30417d8be65e12e996a8b3c568), (0x1ef0e1260e2710f1c646064, 0x0)] : List MemoNode).getD (i - 480) (0, 0)
def nodes6_512 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64607f, 0x1838c1a60c3059828c12608), (0x1ef0e1260e2710f1c64630c, 0x5532a0946091e3c3), (0x1ef0e1260e2710f5878e323, 0xc266123089840c1e151), (0x1ef0e1260e2710f1c750323, 0x0), (0x1ef0e1260e27c138878e323, 0x1860c2e61630a98505ce2e5), (0x1ef0e1260e27112b078e323, 0xc322e5), (0x1ef0e1262c307138878e323, 0x30e186cc3449f), (0x1ef0e1260e2ea138878e323, 0x0), (0x1ef0f26709307138878e323, 0x6082ff946094c3d717608dc2a8084), (0x1ef0e1260e2710f1c646087, 0x1878c3a5f9), (0x1f1cf78709307138878e323, 0x3109880c3e606), (0x1ef0e1260e2710f1c646001, 0x622), (0x1ef0ee6709307138878e323, 0x0), (0xf7860e2710f1c4f4088, 0x18a0c4e6263129890c4655a), (0x1ef0c1c4e21e38c8c4f4088, 0x569), (0x1ef0e1260e2710f1c4f4088, 0x56e), (0x1ef0c1c4e21e38e6c646088, 0xb121b3), (0x1ef0c1c4e21e38c8c120088, 0xc5862b31518a4c1e151), (0x1ef0e124e22270f1c646088, 0x625), (0x1ef0e124e21e38c8c252088, 0x626), (0x1ef0c1c4e22470f1c646088, 0x68a23c), (0x1ef0c1c4e21e38c8c14e088, 0x3169864c282e7), (0x1c24c1c4e225e8f1c646088, 0x627), (0x1c24c1c4e21e38c8c110038, 0x628), (0x1ef0c1c5bd2710f1c646088, 0xbd64d5), (0x1ef0c1c4e21e38c8c18e088, 0x31798b8c3449f), (0x1ef0dc860e2710f1c646088, 0xc445fb), (0x1ef0c1c4e21e38c8c1b0088, 0x31898c0c42606), (0x1ef0e1260e271102478e323, 0x0), (0x1ef0e1260e2710f1c6462de, 0x31c18dcc6c63531a18ccc64076), (0x1ef0e1260e2ae138878e323, 0x63f31f18f4c7863b31d18e45cc213), (0x1ef0e1260e2710f1c6462f1, 0x3211904c802e6)] : List MemoNode).getD (i - 512) (0, 0)
def nodes6_544 (i : Nat) : MemoNode := ([(0x1ef0e12688307138878e323, 0x0), (0x1ef0e1260e2710f1c646304, 0x3229910c863c4), (0x1ef0e1260e2710f1c646279, 0x646), (0x2048f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646016, 0x1930c9664a3249920c8e550), (0x1ef0e1260e2710f1c662323, 0x3279938c9a540), (0x1ef0f4260e2710f1c64627a, 0x570), (0x1ef0c1c4e21e38c8c4f4215, 0x6523289940c70076), (0x1ef0e124e22270f1c64627a, 0x1900c72625), (0x1ef0e124e21e38c8c4f4129, 0x626), (0x1ef0c1c4e22470f1c64627a, 0x3299904c74213), (0x1ef0c1c4e21e38c8c4f40a7, 0x0), (0x1c24c1c4e225e8f1c64627a, 0x1908c76627), (0x1c24c1c4e21e38c8c4f4038, 0x628), (0x1ef0f6a60e2710f1c64627a, 0xaf44fc), (0x1ef0c1c4e21e38c8c4f4152, 0x32a9950c8a3c4), (0x20f0f7860e2710f1c64627a, 0xc8c57d), (0x1ef0c1c4e21e38c8c4f405e, 0x32b9958c9e540), (0x1ef0e1260e2710f1c63001f, 0x1964cb0001), (0x1ef0e1260e2710f1c64601f, 0x659), (0x1ef0e1260e27110e478e323, 0xcb417b), (0x1ef0e1260e2710f1c646247, 0x0), (0x1ef0e1260e2c9138878e323, 0x197ccbc65d32e196c6082fb), (0x1ef0e1260e2710f1c64625b, 0xcc86633311984cc02fb), (0xf78709358938878e323, 0xce066f33719b4cd866b33519a4cd06673331994cc24b4), (0x1ef0e126b12710f1c646318, 0x67333919c4ccc3e3), (0x1ef0e126b1307138878e323, 0x19d0cdc4be), (0xf787092710f1c64626e, 0xcf267833b99d8cea660), (0x1ef0e124e21e38c8c63026e, 0x33e19eccf4498), (0x1ef0e1260e2710f1c64626e, 0x0), (0xf7878f307138878e323, 0xd106873431a14d086833411a04d0067f33f19f4cc65fe), (0x1ef0f1e60e2710f1c646318, 0x68933f19e8ce2540)] : List MemoNode).getD (i - 544) (0, 0)
def nodes6_576 (i : Nat) : MemoNode := ([(0x1ef0f1e709307138878e323, 0x1a28d10608), (0xf7860e2710f1c64627f, 0xd1e68e3469a30d16662), (0x1ef0c1c4e21e38c8c63027f, 0x34819ecce45f9), (0x1ef0e1260e2710f1c64627f, 0x0), (0x1c24c1c4e21e38c8c630284, 0x67e3331964cb0001), (0x1ef0e1260e2710f1c646284, 0x659), (0x104e709307138878e318, 0x1a7cd3c69d34e1a6cd3469934c1a5cd2c69534a1a4cd246913481a24cf8673), (0x209ce1260e2710f1c646318, 0x1a90d466a23509a80cfa665), (0x209cf78709307138878e318, 0x6a5), (0x1c24c1c4e21e38ecc646318, 0x6a633f999ccb417b), (0x1c24c1c4e21e38c8c630025, 0xd546a93541a9cd00668), (0x1ef0e124e22270f1c646318, 0x6ab34b1a30d02660), (0x1ef0e124e21e38c8c630129, 0x6ac34b9a34d04661), (0x1ef0c1c4e22470f1c646318, 0x6ad34c19d8cd4662), (0x1ef0c1c4e21e38c8c6300a7, 0x6ae34c99dccd6663), (0x1c24c1c4e225e8f1c646318, 0x3579a38d086783361990cb6304), (0x1c24c1c4e21e38c8c630038, 0x3479a14cf266d), (0x1c24c1c5e92710f1c646318, 0x3581a18ce84be), (0x1c24c1c4e21e38c8c630050, 0x3591ac4d0e66e), (0x1c24dc860e2710f1c646318, 0x3599a28cde608), (0x1c24c1c4e21e38c8c63005e, 0x35a9ad0d10670), (0x209ce1260e2710f1c64601f, 0x1ae4d706b735b1964cb0001), (0x209cf78709307138878e284, 0x1964cb0001), (0x20c104e709307138878e323, 0xd7c6bd35e1aecd740ab), (0x209ce1260e2710f1c64621e, 0x1b14d886c33611b04d806bf), (0xf787093071388778323, 0xd9e6ce3669b30d966ca3649b20d8e6c63611ad8d4209b), (0x1ef0e1260e2710f1c778323, 0x1b08d760ab), (0x209cf787093071388778323, 0x6d536a1b4cda46d13681ad8d2816f), (0xf78709307138864621f, 0xdb66da36c9b60dae6d6), (0x1ef0e1260e2710f1c64621f, 0x0), (0x209cf78709307138864621f, 0x3709b80dbe6de36e9b70d2a0a4), (0x209cf78709271113878e323, 0x6e73731b94dc86e33711b58d8c696)] : List MemoNode).getD (i - 576) (0, 0)
def nodes6_608 (i : Nat) : MemoNode := ([(0x209cf787092710f1c646129, 0x6ed3761bacdd46e93741b5cd8e697), (0x209cf7860e271123878e323, 0x6f33791bc4de06ef3771b60d90698), (0x209cf7860e2710f1c6460a7, 0x6f937c1bdcdec6f537a1b64d92699), (0x209ce1260e27112f478e323, 0x37f1bf4df86fb37d1b68d94280), (0x209ce1260e2710f1c646038, 0xe0a7043819c08e0270037f9b6cd96214), (0xf78709307135478e323, 0xe1c70d3861c2ce147093841c1ce0c6c335e1adcd44280), (0x1ef0e1260e271135478e323, 0x1c00dec6f43781bb8dd46e83721b885f4280), (0x209cf78709307135478e323, 0x7123889c40e1e6dc3681adcd342ff), (0xf787093070f1c6461c7, 0xe2c71538a1c4cdf4358), (0x1ef0e1260e2710f1c6461c7, 0x38d1c64e307173809be8dee6f13759b945f4214), (0x209cf787093070f1c6461c7, 0x38f1c74e3871b36e9b44d36244), (0x20e104e709307138878e323, 0xe4272038f9c2cd983f8), (0x209ce1260e2710f1c646163, 0xe4a7243919c88e186cd), (0xf787092fe138878e323, 0xe507273931c90e046fb37c1bc8dc46c435e9ae0d463f1), (0x1ef0e1260e2fe138878e323, 0x1c90e403f8), (0x209cf787092fe138878e323, 0x72a3949c6ce1e6de3691ae0d384ba), (0xf787092710f1c646169, 0xe5670337e1be4de66e8), (0x1ef0e1260e2710f1c646169, 0x0), (0x209cf787092710f1c646169, 0x3969cb0e3871036f9b4cd3a3f5), (0x20f104e709307138878e323, 0xe5e72e3939c34d9c553), (0x209ce1260e2710f1c6460d8, 0xe647313981ca0e1c6cf), (0xf786f7307138878e323, 0xe667323929c84e086fd3771bb0dcc6c535f1ae4d4854c), (0x1ef0e126f7307138878e323, 0x1cc8e5e553), (0x209cf786f7307138878e323, 0x72c3949c74e226e036a1ae4d3c606), (0xf7860e2710f1c6460de, 0xe6870537f1bd0dda6e7), (0x1ef0e1260e2710f1c6460de, 0x0), (0x209cf7860e2710f1c6460de, 0x3969ca8e3c7123709b54d3e550), (0x1ef0e1260e2710f1c646318, 0x6582fc95009303e3), (0x1ef0e1260e2710f2c78e323, 0xe7273839b9cd8e6a16e), (0x1ef0e1260e2710f1c776323, 0x0), (0x1ef0e1260e274938878e323, 0x1cf8e7a73c39d9ce85f82fa), (0x1ef0e1260e271133c78e323, 0xe7e2fa)] : List MemoNode).getD (i - 608) (0, 0)
def nodes6_640 (i : Nat) : MemoNode := ([(0x1ef0e12619307138878e323, 0x3a11d04e804b5), (0x1ef0e1260e2fc138878e323, 0x0), (0x1ef0e28709307138878e323, 0x3a29d10e865ff), (0x1ef0e126f3307138878e323, 0x0), (0x209cf78709307138878e323, 0x65830315409743f517f89102de0a4), (0xe1260e2710f1c50801f, 0x1d2ce947493a41d1ce8c691), (0x1c24c1c4e21e38c8c50801f, 0x6a0), (0x1ef0e1260e2710f1c50801f, 0x6a5), (0x1c24c1c4e21e38ecc64601f, 0xd821bf), (0x1c24c1c4e21e38c8c04a01f, 0xe9e74e3a69d30e6a16e), (0x1ef0e124e22270f1c64601f, 0x748), (0x1ef0e124e21e38c8c25201f, 0x749), (0x1ef0c1c4e22470f1c64601f, 0x74a), (0x1ef0c1c4e21e38c8c14e01f, 0x74b), (0x1c24c1c4e225e8f1c64601f, 0x6c2249), (0x1c24c1c4e21e38c8c07001f, 0x3a81cfce742fc), (0x1c24c1c5e92710f1c64601f, 0xe464db), (0x1c24c1c4e21e38c8c0a001f, 0x3a91d44e804b5), (0x1c24dc860e2710f1c64601f, 0xe62622), (0x1c24c1c4e21e38c8c0bc01f, 0x3aa1d4ce8a5ff), (0x1ef0e1260e271102c78e323, 0x0), (0x1ef0e1260e2710f1c6462db, 0x3ad9d68eb27583ab9d58eaa09a), (0x1ef0e1260e2af138878e323, 0x7623b09d80ebe75e3ae9d705f6215), (0x1ef0e1260e2710f1c6462ee, 0x3b29d90ec62fb), (0x1ef0e1268a307138878e323, 0x0), (0x1ef0e1260e2710f1c646301, 0x3b41d9cecc3e6), (0x1ef0ee8709307138878e323, 0x0), (0x1ef0e1260e2710f1c64630f, 0x3b59da8ed2541), (0x20c0e1260e2710f1c646284, 0x6a7), (0x1c24c1c4e21e38c8c50821e, 0x76e3b69db0eb609a), (0x1ef0e124e22270f1c646284, 0x1d8ceb8748), (0x1ef0e124e21e38c8c508129, 0x749)] : List MemoNode).getD (i - 640) (0, 0)
def nodes6_672 (i : Nat) : MemoNode := ([(0x1ef0c1c4e22470f1c646284, 0x1d90eba74a), (0x1ef0c1c4e21e38c8c5080a7, 0x74b), (0x1c24c1c4e225e8f1c646284, 0x3b79d94ebc215), (0x1c24c1c4e21e38c8c508038, 0x0), (0x20e0e1260e2710f1c646284, 0xd62506), (0x1c24c1c4e21e38c8c508163, 0x3b89dc0ed03e6), (0x20f0e1260e2710f1c646284, 0xd68646), (0x1c24c1c4e21e38c8c5080d8, 0x3b99dc8ed6541), (0x1ef0e1260e271107478e323, 0xef27783bb9dd8eea77413204481a601f), (0x1ef0e1260e2710f1c6461f6, 0x0), (0x1ef0e1260e2710d7864619c, 0x1decef4001), (0x1ef0e1260e2710f1c64619c, 0x1e04f0077f3bf1df4ef877b), (0x1ef0e1260e1e38d786461fd, 0x1decef4001), (0x1ef0e1260e2710f1c6461fd, 0x3c21e0cf0477b), (0x1ef0e1260e2710f1c6aa323, 0x0), (0x1ef0e126c0307138878e323, 0x0), (0x1ef0e1260e2710f1c646108, 0x7893c41e1cf0c785), (0x1ef0e1260e2710f1c64623c, 0x3c69e30f1678a), (0x1ef0e1260e2710f1c6b4323, 0x0), (0x1ef0f38709307138878e323, 0x0), (0x1ef0e1260e2710f1c64608a, 0x7923c89e40f1e78e), (0x1ef0e1260e2710f1c64623d, 0x3cb1e54f28793), (0x1ef0e1260e2710f1c6ba323, 0x0), (0x20b4f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646020, 0x79b3cd1e64f30797), (0x1ef0e1260e2710f1c64623e, 0x3cf9e78f3a79c), (0xf7870930716bc6bc323, 0xf587ab3d51ea4f507a73d31e94f487a33d11e84f40198), (0x1ef0e1260e2d78f1c6bc323, 0xf5c7ad), (0x1ef0e1260e2d793886bc323, 0x3db1ed4f687b33d91ec4f607af), (0x1ef0e124e22270f1c6bc323, 0xf62782), (0x1ef0e124e21e38d78646129, 0x7b2), (0x1ef0c1c4e22470f1c6bc323, 0xf66783)] : List MemoNode).getD (i - 672) (0, 0)
def nodes6_704 (i : Nat) : MemoNode := ([(0x1ef0c1c4e21e38d786460a7, 0x7b4), (0x1c24c1c4e225e8f1c6bc323, 0xf6a784), (0x1c24c1c4e21e38d78646038, 0x7b6), (0xf78709307138878e2f8, 0xf8e7c63e29f10f867c23e09f00f7e7be3de9ef0f767ba3dc9ee0f6e7af3d69e8076400b), (0x1ef0e1260e2710f1c6462f8, 0x1f28f927c83d08ec851802c), (0x1ef0e1260e2d7938878e2f8, 0x7d33e91f44fa07cf3e71f34f987cb3dc1edcf44104), (0xf78709307138878e264, 0xfb27d83eb9f58faa7d4), (0x1ef0e1260e2710f1c646264, 0x0), (0x1ef0e1260e2d7938878e264, 0x1f88fc27e03ef9f78fba7dc3ed9f68f4601d), (0x1ef0e1260e2d78f1c64619c, 0x1f94fc87e33db9decef4001), (0x1ef0e1260e2d793886461fd, 0x1fa0fce7e63dc1decef4001), (0xf787092d7913878e323, 0x7ee3f69fb0fd67ea3f49f98fb47cb3e41ee4f04199), (0x1ef0e125af271113878e323, 0x7f73fb1fd4fe87f33f91fc4fe07ef3f31f50f747b1), (0x1ef0e1260e2d7913878e323, 0x1fe4ff07bb), (0x1ef0e125af2710f1c646129, 0x20050007ff3ff1ff4ff87fb3fd1f54f787b2), (0x1ef0e1260e2d78f1c6461ac, 0x201900a804401a008ff47bd), (0xf7860e2d7923878e323, 0x80c405a0290128084039f9cfb67cc3e49ef8f0619a), (0x1ef0c1c5af271123878e323, 0x813409204502080f4072034ff87f03f39f58f7e7b3), (0x1ef0e1260e2d7923878e323, 0x20550287c0), (0x1ef0c1c5af2710f1c6460a7, 0x207103681a40ca06102e8163f89f5cf827b4), (0x1ef0e1260e2d78f1c6461ba, 0x208504081f40f207502c7c2), (0xe1260e2d792f478e323, 0x82741320950488234111fa0fb87cd3e51f0cf0819b), (0x1c24c1c5af27112f478e323, 0x82c415a0a905282840c2038ffa7f23f41f60f887b5), (0x1ef0e1260e2d792f478e323, 0x20b905a7c5), (0x1c24c1c5af2710f1c646038, 0x20d1066832418a0c105e80f3f99f64f8c7b6), (0x1ef0e1260e2d78f1c6461c5, 0x20e507083741b20d505e7c7), (0xf787092ce138878e323, 0x106282940ca04059a2cc), (0x1ef0e125af2ce138878e323, 0x20f907a83c41da0e90488093fd1f74f9c7a7), (0x1ef0e1260e2ce138878e323, 0x0), (0x1ef0e126e3307138878e323, 0x422210d08484142020fd0747f8), (0xf787092710f1c64614f, 0x422a0c905481a4089fe459a2cc), (0x1ef0e125af2710f1c64614f, 0x2129092848423a11904a80a3fd1f78f9e7a8)] : List MemoNode).getD (i - 704) (0, 0)
def nodes6_736 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64614f, 0x20190067f9), (0x1ef0e1260e2710f1c646186, 0x214109e84e426a131096846), (0xf7860e2d2938878e323, 0x106682b3ff1fd05cc2e5), (0x1ef0c1c5af2d2938878e323, 0x214d0a4851423a0ed04c8163f59f7cfa07a9), (0x1ef0e1260e2d2938878e323, 0x0), (0x1ef0f62709307138878e323, 0x42ca1610ae85642aa1510a2814), (0xf7860e2710f1c6460c4, 0x42d20d10588153ff9fd45cc2e5), (0x1ef0c1c5af2710f1c6460c4, 0x21750b885b42420f104e8163f61f80fa27aa), (0x1ef0e1260e2710f1c6460c4, 0x208503c815), (0x1ef0e1260e2710f1c646187, 0x218d0c4861430217d0bc85b), (0xe1260e2d5938878e323, 0x10368124001fd85f62fa), (0x1c24c1c5af2d5938878e323, 0x21910b8852424a0f505e80b3f69f84fa47ab), (0x1ef0e1260e2d5938878e323, 0x0), (0x20d8f78709307138878e323, 0x43521a50d086743321950c882d), (0xe1260e2710f1c64604d, 0x435a0b90388134009fdc5f62fa), (0x1c24c1c5af2710f1c64604d, 0x21b10ba85342520f905e80c3f71f88fa67ac), (0x1ef0e1260e2710f1c64604d, 0x20e506c82e), (0x1ef0e1260e2710f1c646188, 0x21c90e2870437a1b90da86c), (0x1ef0e1260e2710f1c68c323, 0x6e20f1), (0x1ef0e1260e2710f1c6462f6, 0x0), (0x1ef0e1260e2710f1c6bc323, 0x77a), (0x1ef0e1260e2d7938878e323, 0x43621910b685142320e905e8163fd1de820801d), (0x1ef0e1260e2710f1c646199, 0x87643aa1d10e677d), (0xf78709323938878e323, 0x10f487943c21dc59a2cc), (0x1ef0e126472710f1c64619c, 0x10fe87e43ea1f10f677d), (0x1ef0e12647307138878e323, 0x0), (0x1ef0e1260e2710f1c6460ee, 0x1106882440a20100677c), (0xf78709299138878e323, 0x111088744322151087e31b90b34598266), (0x1ef0e125322710f1c64619c, 0x223511888b4452224fc677c), (0x1ef0e1260e299138878e323, 0x0), (0x1ef0e1260e2710f1c64619a, 0x891448223d11c77f), (0xf78742307138878e323, 0x112a894449a2485cc2e5)] : List MemoNode).getD (i - 736) (0, 0)
def nodes6_768 (i : Nat) : MemoNode := ([(0x1ef0e8460e2710f1c64619c, 0x113089744b22250f677f), (0x1ef0e84709307138878e323, 0x0), (0x1ef0e1260e2710f1c646072, 0x113889b44d226503c77e), (0xf7860e2a0138878e323, 0x11428a044fa27913a7e41b98b985ca267), (0x1ef0c1c5402710f1c64619c, 0x22911468a244521f0fc877e), (0x1ef0e1260e2a0138878e323, 0x0), (0x1ef0e1260e2710f1c64619b, 0x8a8453a29914a781), (0xfdc709307138878e323, 0x11588ab45522a45f62fa), (0x1fb8e1260e2710f1c64619c, 0x115a8a244b222d0fa781), (0x1fb8f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c64600a, 0x11628b0457a2b906c780), (0xe1260e2a3938878e323, 0x116c8b545a22cd1647e51ba0bec5f4268), (0x1c24c1c5472710f1c64619c, 0x22dd14689744621f8fca780), (0x1ef0e1260e2a3938878e323, 0x0), (0xf787093070c8c3fa19c, 0x8b945c22dd15a8a444c22350fe7a4), (0x1ef0e1260e1e38c8c3fa19c, 0x45922751087ae), (0x1ef0e1260e2710c8c3fa19c, 0x22fd17c8bd45e22ed1747b0), (0x1ef0e124e22270f1c64619c, 0x22e91668a944f2248ff67fa), (0x1ef0e124e21e38c8c338129, 0x11768b4455227d1267ef), (0x1ef0c1c4e22470f1c64619c, 0x22f116a8ab442a1dd02e816), (0x1ef0c1c4e21e38c8c3380a7, 0x117a8b645622190f080d), (0x1c24c1c4e225e8f1c64619c, 0x22f9140894443a1e506082f), (0x1c24c1c4e21e38c8c338038, 0x117e8a144aa2210f4828), (0x1ef0e1260e2710f1c69c323, 0x390105), (0x1ef0e1260e2710f1c6462e3, 0x232118e8c6462a3111868c2460a300766004), (0x1ef0e1260e2710f1c6461f7, 0x466232d1948c9), (0x1ef0e1266b307138878e323, 0x11a28d0467a33919a785), (0x1ef0e1260e2710f1c6460f2, 0x8d2), (0x1ef0e1260e2710fd478e323, 0x0), (0x1ef0e1260e2710f1c6461fa, 0x46b23551a88d3), (0x1ef0ebe709307138878e323, 0x11b68da46ca3611ae78e), (0x1ef0e1260e2710f1c646076, 0x8dc)] : List MemoNode).getD (i - 768) (0, 0)
def nodes6_800 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710fe478e323, 0x0), (0x1ef0e1260e2710f1c6461fc, 0x470237d1bc8dd), (0x2010f78709307138878e323, 0x11ca8e4471a3891c2797), (0x1ef0e1260e2710f1c64600e, 0x8e6), (0x1ef0e1260e2710ff078e323, 0x0), (0xf787092270f1c6461fd, 0x11d28e8473a34918c7fa3f307243100d4), (0x1ef0e124e22270f1c6461fd, 0x11da8ec475a3a91747e6), (0x1ef0e1260e2270f1c6461fd, 0x477234919a785), (0x1ef0e124e21e38c8c3fa129, 0x47823bd176782), (0x1ef0e1260e1e38c8c3fa1ac, 0x23c91e2782), (0xf7860e2470f1c6461fd, 0x11ea8f4479a37118e8163f387283120d5), (0x1ef0c1c4e22470f1c6461fd, 0x11ee8f6477a3a91787e7), (0x1ef0e1260e2470f1c6461fd, 0x47c23711ae78e), (0x1ef0c1c4e21e38c8c3fa0a7, 0x47ca3ad17a783), (0x1ef0e1260e1e38c8c3fa1ba, 0x23ed1f4783), (0xe1260e25e8f1c6461fd, 0x11fc8fd47e239919082f3f4072c3140d6), (0x1c24c1c4e225e8f1c6461fd, 0x11f28f647823b117c7e8), (0x1ef0e1260e25e8f1c6461fd, 0x47fa3991c2797), (0x1c24c1c4e21e38c8c3fa038, 0x47ba3b517e784), (0x1ef0e1260e1e38c8c3fa1c5, 0x2405200784), (0x1ef0e1260e27110b478e323, 0x120e906482a41120690220a05041ae060), (0x1ef0e1260e2710f1c6461f5, 0x0), (0x1ef0e1260e2710dec64610f, 0x2425210001), (0x1ef0e1260e2710f1c64610f, 0x243521890b4852425006785), (0x1ef0e1260e2d1938878e323, 0x914489a449222910487a43908c2cd), (0x1ef0e1260e2710f1c646203, 0x48ba45922a2cd), (0x1ef0e124e21e38dec64620a, 0x91948c2425210001), (0x1ef0e1260e2710f1c64620a, 0x91d48e246d234909), (0x1ef0e1260e2710f1c6ea323, 0x91e), (0x1ef0f3a709307138878e323, 0x0), (0x1ef0e1260e2710f1c64608e, 0x923491248524091f), (0x1ef0e1260e2710f1c646232, 0x493a49924a924)] : List MemoNode).getD (i - 800) (0, 0)
def nodes6_832 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c6f2323, 0x928), (0x20b8f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646023, 0x92d49624ad254929), (0x1ef0e1260e2710f1c646234, 0x498a4c125e92e), (0xf7870936413886f6323, 0x93949c24dd26c93549a24cd2641a7), (0x1ef0e126c82710f1c6f6323, 0x93a), (0x1ef0e126c830713886f6323, 0x93b), (0x1ef0e124e22270f1c6f6323, 0x49e245521c846), (0x1ef0e124e21e38dec646129, 0x0), (0x1ef0c1c4e22470f1c6f6323, 0x24d922c90f), (0x1ef0c1c4e21e38dec6460a7, 0x937), (0x1c24c1c4e225e8f1c6f6323, 0x24e122e910), (0x1c24c1c4e21e38dec646038, 0x939), (0x1ef0f6a7092710f1c6f6323, 0x127a91e), (0x1ef0e124e21e38dec6460c7, 0x49fa4f924e924), (0x20e0f787092710f1c6f6323, 0x1280928), (0x1ef0e124e21e38dec646050, 0x4a1250526292e), (0x1ef0e1260e2710f1c646308, 0x251928a9444a1a4c8850063), (0x1ef0e1260e2710f1c646276, 0x0), (0x1ef0e126c82710f1c64610f, 0x12929484a3a425210001), (0x1ef0e126c8307138864620a, 0x2425210001), (0x1ef0e126c8271113878e323, 0x11a47f8), (0x1ef0e126c82710f1c646129, 0x4a6252d29477c), (0x1ef0e1260e271121c78e323, 0x12962cc), (0x1ef0e1260e2710f1c6461b7, 0x254129e94e4a6a530ef82cc), (0x1ef0d9060e271123878e323, 0x936), (0x1ef0d9060e2710f1c6460a7, 0x937), (0x1c24d9060e27112f478e323, 0x938), (0x1c24d9060e2710f1c646038, 0x939), (0x1ef0e126c82de938878e323, 0x12a4951), (0x1ef0e126c82710f1c646152, 0x4ab25552a8953), (0x1ef0e126c82f4938878e323, 0x12b0957)] : List MemoNode).getD (i - 832) (0, 0)
def nodes6_864 (i : Nat) : MemoNode := ([(0x1ef0e126c82710f1c646163, 0x4ae256d2b4959), (0x1ef0e126c1307138878e323, 0x0), (0x1ef0f72709307138878e323, 0x952), (0x1ef0e1260e2710f1c6460d2, 0x4af25752ac954), (0x1ef0e1260e2710f1c6460f3, 0x25852c095f), (0x1ef0e126c5307138878e323, 0x0), (0x20e8f78709307138878e323, 0x958), (0x1ef0e1260e2710f1c646058, 0x4b1a5892b895a), (0x1ef0e1260e2710f1c6460f4, 0x25992ca964), (0x1ef0e1260e2710f1c66c323, 0x9c4130), (0x1ef0e1260e2710f1c646306, 0x0), (0x1ef0e1260e2710f1c6f6323, 0x908), (0xf78709307145478e323, 0x12d696a4b4a5a12ce845), (0x1ef0e1260e28a8f1c64610f, 0x12e096f4b725b52d8785), (0x1ef0e1260e28a938878e323, 0x4bca5e12ee9764baa5d12e69724b8a59d0742cc), (0xf7870930711d878e323, 0x13069824c0a6012fe97e4bea5f12f697a4a3a39c9c6416), (0x1ef0e1260e23b0f1c64610f, 0x262130e9864c2a61128e803), (0x1ef0e1260e27111d878e323, 0x264532098f4c7263531898b4c526251ce2cc), (0x1ef0e126c8307138878e323, 0x908), (0x1ef0e1260e2710f1c64610d, 0x9954ca264d32490b), (0xf7872a307138878e323, 0x13349994cc265d32c98a), (0x1ef0e5460e2710f1c64610f, 0x133a99c4cda6112d890b), (0x1ef0e54709307138878e323, 0x0), (0x1ef0e1260e2710f1c64606e, 0x13429a04cfa6792a890a), (0xf7866d307138878e323, 0x13569aa4d4a6a134e9a64d2a6913469a24c4a5209c8417), (0x1ef0cda60e2710f1c64610f, 0x26b935a9ac4c2a5b529090a), (0x1ef0e1266d307138878e323, 0x26bd35295f), (0x1ef0e1260e2710f1c64610e, 0x9b34d926c536090d), (0xfb6709307138878e323, 0x13709b74db26d536898c), (0x1f6ce1260e2710f1c64610f, 0x13729ac4cda6192dc90d), (0x1f6cf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646006, 0x137a9bc4dda6e92b490c)] : List MemoNode).getD (i - 864) (0, 0)
def nodes6_896 (i : Nat) : MemoNode := ([(0xe12676307138878e323, 0x138e9c64e2a7113869c24e0a70137e9be4c5a5249ca418), (0x1c24cec60e2710f1c64610f, 0x272135a99c4c3a5bd29290c), (0x1ef0e12676307138878e323, 0x272538a964), (0xf787092710c8c41410f, 0x9d34e927453a09cf4e727353989cb4e527213729ae4cea6212e0933), (0x1ef0e124e21e38c8c41410f, 0x13aa9d44df26892f493a), (0x1ef0e1260e2710c8c41410f, 0x93b), (0x1ef0e124e22270f1c64610f, 0x137e9b44d1a6592ce8e7), (0x1ef0e124e21e38c8c25210f, 0x4eb270136a9a44cba6352e283a), (0x1ef0c1c4e22470f1c64610f, 0x275d3a09c24db2639312972), (0x1ef0c1c4e21e38c8c21e0a7, 0x27613a29c34dba63d314973), (0x1c24c1c4e225e8f1c64610f, 0x27653a49a64cca641316974), (0x1c24c1c4e21e38c8c21e038, 0x27693a69a74cd2645318975), (0x1ef0f6a7092710f1c64610f, 0x9db4e326bd30095f), (0x1ef0e124e21e38c8c21e0c7, 0x9dc4e3a6a5302951), (0x20e0f787092710f1c64610f, 0x9dd4e4a6a9304964), (0x1ef0e124e21e38c8c21e050, 0x9de4e2a6ad306957), (0x1ef0e1260e2710f1c6a0323, 0x398135), (0x1ef0e1260e2710f1c6462e0, 0xa2004e), (0x1ef0e1260e29e938878e323, 0x278d3c49e14f0277cefa2cd), (0x1ef0e1260e2710f1c6d0323, 0x13d09e74f327953c82cd), (0x1ef0e1260e2710f1c646208, 0x4f527a524891b), (0xf78761307138878e323, 0x13e69f24f8a7c13de9ee4f6a7b13d69e54ea2460a2242e), (0x1ef0ec260e2710f1c64620a, 0x9f54fa2731236918), (0x1ef0ec2709307138878e323, 0x27d93e2921), (0x1ef0e1260e2710f1c646077, 0x27e13ee91a), (0xf7860e2710fa878e323, 0x4fea7f13f69fa4fca79039a0d8), (0x1ef0c1c4e21f50f1c64620a, 0x4ffa7f939a91a), (0x1ef0e1260e2710fa878e323, 0x0), (0x1ef0e1260e2710f1c646209, 0x500a80125c91d), (0x100c709307138878e323, 0x1414a09504281d40ca05502280d4049e74eaa464a2442f), (0x2018e1260e2710f1c64620a, 0x9fe4fa273923a919), (0x2018f78709307138878e323, 0x282d41492b)] : List MemoNode).getD (i - 896) (0, 0)
def nodes6_928 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64600f, 0x283541891c), (0xe1260e2710fb878e323, 0x5092845420a0f507279839c0d9), (0x1c24c1c4e21f70f1c64620a, 0x4ffa7d539e91c), (0x1ef0e1260e2710fb878e323, 0x0), (0x1ef0e124e22270f1c64620a, 0x509a83d4049fa4f5a7a13be77d), (0x1ef0e124e21e38c8c414129, 0x508280d3f69ec), (0x1ef0c1c4e22470f1c64620a, 0xa14508a8113c89d0), (0x1ef0c1c4e21e38c8c4140a7, 0xa1550928153ca9d1), (0x1c24c1c4e225e8f1c64620a, 0xa164fe27b93cc9d2), (0x1c24c1c4e21e38c8c414038, 0xa174fea7bd3ce9d3), (0x1ef0e125bd2710f1c64620a, 0x50c281d3ec921), (0x1ef0e124e21e38c8c414152, 0x50ca8213e293d), (0x1ef0e125e92710f1c64620a, 0x50d282d3e492b), (0x1ef0e124e21e38c8c414163, 0x50da8293e6940), (0x1ef0e1260e27110d078e323, 0x1442a2050fa87943aa1c2b785801b4084), (0x1ef0e1260e2710f1c6461f4, 0x0), (0x1ef0e1260e2710e6c646090, 0x288d444001), (0x1ef0e1260e2710f1c646090, 0x2895448a234aa248503c78e), (0x1ef0e1260e2d5138878e323, 0xa2c515a8a9452a28513a8990b62e6), (0x1ef0e1260e2710f1c646200, 0x517a8b945a2e6), (0x1ef0e126c4307138878e323, 0x0), (0x1ef0e1260e2710f1c64620e, 0x51928c546091b), (0x1ef0c1c4e21e38e6c646215, 0xa34519a88d444001), (0x1ef0e1260e2710f1c646215, 0xa3651aa88d2be924), (0x1ef0e1260e2710f1c732323, 0xa37), (0x20bcf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646024, 0xa3c51da8e9472a38), (0x1ef0e1260e2710f1c64622c, 0x52028fd47ca3d), (0xf787a13071388736323, 0xa48523a91948aa44521a9094821b3), (0x1ef0f4260e2710f1c736323, 0xa49), (0x1ef0f427093071388736323, 0xa4a), (0x1ef0e124e22270f1c736323, 0x291545aa26)] : List MemoNode).getD (i - 928) (0, 0)
def nodes6_960 (i : Nat) : MemoNode := ([(0x1ef0e124e21e38e6c646129, 0xa46), (0x1ef0c1c4e22470f1c736323, 0x525a8b944e85b), (0x1ef0c1c4e21e38e6c6460a7, 0x0), (0x1c24c1c4e225e8f1c736323, 0x291d45ea28), (0x1c24c1c4e21e38e6c646038, 0xa48), (0x1ef0f6a60e2710f1c736323, 0x149891e), (0x1ef0c1c4e21e38e6c646152, 0x527293546491b), (0x20f0f7860e2710f1c736323, 0x149ea37), (0x1ef0c1c4e21e38e6c64605e, 0x528a941480a3f), (0x1ef0e1260e2710f1c646314, 0x29554a8a535292904b06089), (0x1ef0e1260e2710f1c646280, 0x0), (0x1ef0f4260e2710f1c646090, 0x14b0a5752b288d444001), (0x1ef0f427093071388646215, 0x288d444001), (0x1ef0f42709271113878e323, 0xa45), (0x1ef0f427092710f1c646129, 0xa46), (0x1ef0f4260e271123878e323, 0x11b8814), (0x1ef0f4260e2710f1c6460a7, 0x52da9694b277e), (0x1ef0e1260e27112e078e323, 0x14b42e5), (0x1ef0e1260e2710f1c6461c1, 0x297d4bca5d52e296cefc2e5), (0x1e84e1260e27112f478e323, 0xa47), (0x1e84e1260e2710f1c646038, 0xa48), (0x1ef0f4260e2de938878e323, 0x14c0952), (0x1ef0f4260e2710f1c6460c7, 0x531a9894c290a), (0x1ef0e1260e2ef938878e323, 0x0), (0x1ef0e1260e2710f1c64615d, 0x532a9914c690a), (0x1ef0f426e4307138878e323, 0x14cea66), (0x1ef0f4260e2710f1c6460d8, 0x535a9a94d2a68), (0x1ef0f3c709307138878e323, 0x0), (0x20f8f78709307138878e323, 0xa67), (0x1ef0e1260e2710f1c646065, 0x536a9b14d6a6a), (0x1ef0e1260e2710f1c646078, 0x29c14dea6e), (0x1ef0e1260e2710f1c658323, 0xc52151)] : List MemoNode).getD (i - 960) (0, 0)
def nodes6_992 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c646312, 0x0), (0x1ef0e1260e2710f1c736323, 0xa22), (0xf7870930713f478e323, 0x14eaa74539a9c94e285a), (0x1ef0e1260e27e8f1c646090, 0x14f4a7953c29dd4ec78e), (0x1ef0e1260e27e938878e323, 0x541aa09502a8053fa9f94faa7c53da9cd0a22e5), (0xf7870930712a478e323, 0x151aa8c545aa29512a88543aa1950aa8452b23ccc54571), (0x1ef0e1260e2548f1c646090, 0x2a49522a90547aa394ac81e), (0x1ef0e1260e27112a478e323, 0x2a6d534a9954c2a5d52ca9554a2a4d1e62e5), (0xf78709317938878e323, 0x1540a9f54f2a75538a94), (0x1ef0e1262f2710f1c646090, 0x1546aa2550aa394ec921), (0x1ef0e1262f307138878e323, 0x0), (0xf787092e8138878e323, 0x1558aab5552aa5550aa75532a95548a9352ba7c0c56572), (0x1ef0e125d02710f1c646090, 0x2abd55caad547a9dd4ae954), (0x1ef0e1260e2e8138878e323, 0x2ac155491a), (0x1ef0f42709307138878e323, 0xa22), (0x1ef0e1260e2710f1c64608f, 0xab4559aac9562a25), (0xf94709307138878e323, 0x1572ab855baad956aa96), (0x1f28e1260e2710f1c646090, 0x1574aad550aa414f0a25), (0x1f28f78709307138878e323, 0x0), (0x1ef0e1260e2710f1c646002, 0x157cabd55e2aed4d4a24), (0xec6709307138878e323, 0x1590ac75632b15588ac35612b05580abf54aa960c58573), (0x1d8ce1260e2710f1c646090, 0x2b2555caa2548a9e54b0a24), (0x1ef0ec6709307138878e323, 0x2b29590a70), (0xf7860e2710c8c42a090, 0xad4569ab495a2ad0567ab3959aacc565ab25574aaf551aa494f4a42), (0x1ef0c1c4e21e38c8c42a090, 0x15acad555faa91508a49), (0x1ef0e1260e2710c8c42a090, 0xa4a), (0x1ef0e124e22270f1c646090, 0x2b5d5a2ac055aaa5d526a7b), (0x1ef0e124e21e38c8c252090, 0x2b615a4ac155b2a61528a7c), (0x1ef0c1c4e22470f1c646090, 0x1584ab75532a754e68f3), (0x1ef0c1c4e21e38c8c14e090, 0x56cab0d570aa754f2a654fa851), (0x1c24c1c4e225e8f1c646090, 0x2b695a6aa854faa6952aa7e), (0x1c24c1c4e21e38c8c120038, 0x2b6d5a8aa95502a6d52ca7f)] : List MemoNode).getD (i - 992) (0, 0)
def nodes6_1024 (i : Nat) : MemoNode := ([(0x1ef0f6a60e2710f1c646090, 0xadc562aac151491a), (0x1ef0c1c4e21e38c8c2a4090, 0xadd5632aa9516a60), (0x20f0f7860e2710f1c646090, 0xade5652aad518a70), (0x1ef0c1c4e21e38c8c12005e, 0xadf5642ab151aa66), (0x1ef0e1260e2710f1c6a4323, 0x39e154), (0x1ef0e1260e2710f1c6462dd, 0xca0076), (0x1ef0e1260e2a3138878e323, 0x2b915c6ae2570ab80efe2e6), (0x1ef0e1260e2710f1c6c6323, 0x15d2ae8573ab995ca2e6), (0xf7870933a138878e323, 0x15e2af0577abb95daaec575aba95ccad5519a6a0ca2588), (0x1ef0e126742710f1c646215, 0xaf35792b35466924), (0x1ef0e12674307138878e323, 0x2bd15de90b), (0xf787092710f1c70a323, 0x57cabe15eeaf657aab943a00db), (0x1ef0e124e21e38e14646215, 0x57dabe959c95f), (0x1ef0e1260e2710f1c70a323, 0x0), (0x1ef0e1260e2710f1c646214, 0x57eabf147ea36), (0x1010709307138878e323, 0x160cb055822c0d604b015802bfd5fcae856b28d0ca458a), (0x2020e1260e2710f1c646215, 0xafa5792b3d46ca34), (0x2020f78709307138878e323, 0x2c1d60ca3c), (0x1ef0e1260e2710f1c646010, 0x2c25610a35), (0xe1260e2710f7078e323, 0x5872c35618b0b5852b9c3a20dc), (0x1c24c1c4e21ee0f1c646215, 0x57dabcd5a0a35), (0x1ef0e1260e2710f7078e323, 0x0), (0x1ef0e124e22270f1c646215, 0xb0f585abf95caad1), (0x1ef0e124e21e38c8c42a129, 0xb105862bfd5ccad2), (0x1ef0c1c4e22470f1c646215, 0x588ac35600af6575aba55c077f), (0x1ef0c1c4e21e38c8c42a0a7, 0x5872c055eeaec), (0x1c24c1c4e225e8f1c646215, 0xb1257c2bb55cead3), (0x1c24c1c4e21e38c8c42a038, 0xb1357cabb95d0ad4), (0x1ef0c1c5bd2710f1c646215, 0x58a2c0d5e890b), (0x1ef0c1c4e21e38c8c42a0c7, 0x58aac115dea4c), (0x1ef0dc860e2710f1c646215, 0x58b2c1d5e0a3c), (0x1ef0c1c4e21e38c8c42a0d8, 0x58bac195e2a4f)] : List MemoNode).getD (i - 1024) (0, 0)
def nodes6_1056 (i : Nat) : MemoNode := ([(0x1ef0e1260e27110e078e323, 0x163ab1c58dac69632b1835305ec1ba0a4), (0x1ef0e1260e2710f1c6461f3, 0x0), (0x1ef0e1260e2710ecc646025, 0x2c7d63c001), (0x1ef0e1260e2710f1c646025, 0x2c7d4d4a3c4ad24ad06c797), (0x1ef0e1260e2d7138878e323, 0xb26592ac91646b22590ac810d82fb), (0x1ef0e1260e2710f1c6461fe, 0x594aca164e2fb), (0x1ef0e126c7307138878e323, 0x0), (0x1ef0e1260e2710f1c64620c, 0x5962cad65491d), (0x1ef0f40709307138878e323, 0x0), (0x1ef0e1260e2710f1c646217, 0x597acb965aa36), (0x1c24c1c4e21e38ecc64621e, 0xb315982c7d63c001), (0x1ef0e1260e2710f1c64621e, 0xb1f53828fd2c892e), (0x10607093071388766323, 0xb3959c2cdd66cb3559a2ccd6641bf), (0x20c0e1260e2710f1c766323, 0xb3a), (0x20c0f787093071388766323, 0xb3b), (0x1ef0e124e22270f1c766323, 0x2cd964eb20), (0x1ef0e124e21e38ecc646129, 0xb37), (0x1ef0c1c4e22470f1c766323, 0x2ce1650b21), (0x1ef0c1c4e21e38ecc6460a7, 0xb39), (0x1c24c1c4e225e8f1c766323, 0x59e2ca564486c), (0x1c24c1c4e21e38ecc646038, 0x0), (0x20e0e1260e2710f1c766323, 0x167a928), (0x1c24c1c4e21e38ecc646163, 0x59facf965891d), (0x20f0e1260e2710f1c766323, 0x1680a37), (0x1c24c1c4e21e38ecc6460d8, 0x5a12d0565ea36), (0x1ef0e1260e2710f1c64631e, 0x2d1968ab445a1acc8d740ab), (0x1ef0e1260e2710f1c646285, 0x0), (0x20c0e1260e2710f1c646025, 0x1692b485a3ac7d63c001), (0x20c0f78709307138864621e, 0x2c7d63c001), (0x20c0f78709271113878e323, 0xb36), (0x20c0f787092710f1c646129, 0xb37), (0x20c0f7860e271123878e323, 0xb38)] : List MemoNode).getD (i - 1056) (0, 0)
def nodes6_1088 (i : Nat) : MemoNode := ([(0x20c0f7860e2710f1c6460a7, 0xb39), (0x20c0e1260e27112f478e323, 0x11cc82d), (0x20c0e1260e2710f1c646038, 0x5a62d2d694780), (0x1ef0e1260e271136478e323, 0x16962fa), (0x1ef0e1260e2710f1c6461c8, 0x2d4169eb4e5a6ad30f002fa), (0x20c0e1260e2f4938878e323, 0x16a2958), (0x20c0e1260e2710f1c646050, 0x5aa2d4d6a490c), (0x1ef0e1260e300938878e323, 0x0), (0x1ef0e1260e2710f1c64616a, 0x5ab2d556a890c), (0x20c0e126e4307138878e323, 0x16aea67), (0x20c0e1260e2710f1c64605e, 0x5ad2d656b0a24), (0x1ef0e126fc307138878e323, 0x0), (0x1ef0e1260e2710f1c6460df, 0x5ae2d6d6b4a24), (0x1ef0e1260e2710f1c64a323, 0xe9816e), (0x1ef0e1260e2710f1c64631c, 0x0), (0x1ef0e1260e2710f1c766323, 0xb1e), (0xf7870930713b078e323, 0x16c2b605afad796ba86b), (0x1ef0e1260e2760f1c646025, 0x16ccb655b22d8d6c4797), (0x1ef0e1260e276138878e323, 0x5b7adb96dab6c5b5ada96d2b685b3ad850c82fa), (0xf78709307133078e323, 0x16f2b785bbadd96eab745b9adc96e2b705a3a3f0e9a6a8), (0x1ef0e1260e2660f1c646025, 0x2df96fab7c5bdade968e836), (0x1ef0e1260e271133078e323, 0x2e1d70cb855c22e0d704b815c02dfd1f82fa), (0xf7870930e138878e323, 0x1718b8b5c52e25710b80), (0x1ef0e1261c2710f1c646025, 0x171eb8e5c6ade96c492b), (0x1ef0e1261c307138878e323, 0x0), (0xf787092fa938878e323, 0x1730b975cb2e55728b935c92e45720b7f5a42824e9c6a9), (0x1ef0e125f52710f1c646025, 0x2e6d734b995bdad8d69095a), (0x1ef0e1260e2fa938878e323, 0x2e7172c91c), (0xf78717307138878e323, 0x1742ba05cfae7973ab82), (0x1ef0e2e60e2710f1c646025, 0x1744b995c6adf16c8a3c), (0x1ef0e2e709307138878e323, 0x0), (0xf786f0307138878e323, 0x1756baa5d4aea174eba65d2ae91746b815a4ac14e9e6aa)] : List MemoNode).getD (i - 1088) (0, 0)
def nodes6_1120 (i : Nat) : MemoNode := ([(0x1ef0de060e2710f1c646025, 0x2eb1734b8e5bead95692a6a), (0x1ef0e126f0307138878e323, 0x2eb5756a35), (0x20c0f78709307138878e323, 0xb1e), (0xe1260e2710c8c43c025, 0xbb75db2ed5768bb35d92ec5760baf5d72eb1744b9b5c7adf96ccb33), (0x1c24c1c4e21e38c8c43c025, 0x1772bb85d1ae416e0b3a), (0x1ef0e1260e2710c8c43c025, 0xb3b), (0x1ef0e124e22270f1c646025, 0x2ee9768ba45ceae0d6feb67), (0x1ef0e124e21e38c8c252025, 0x2eed76aba55cf2e11700b68), (0x1ef0c1c4e22470f1c646025, 0x2ef176cb925c4ae15702b69), (0x1ef0c1c4e21e38c8c14e025, 0x2ef576eb935c52e19704b6a), (0x1c24c1c4e225e8f1c646025, 0x174eba05ca2e2d6c28fc), (0x1c24c1c4e21e38c8c070025, 0x5df2ea1742b955c62e1d6d6864), (0x20e0e1260e2710f1c646025, 0xbbf5d4ae716ec91c), (0x1c24c1c4e21e38c8c2c6025, 0xbc05d52e596eeb51), (0x20f0e1260e2710f1c646025, 0xbc15d6ae5d6f0a35), (0x1c24c1c4e21e38c8c1b0025, 0xbc25d5ae616f2b57), (0x1ef0e1260e2710f1c6a8323, 0x3a416f), (0x1ef0e1260e2710f1c6462da, 0xed809a), (0x1ef0e1260e2a4138878e323, 0x2f1d78cbc55e22f0cf022fb), (0x1ef0e1260e2710f1c6c0323, 0x1798bcb5e52f257902fb), (0xf7870933d138878e323, 0x17a8bd35e92f457a0bcf5e72f35792bb85982710eda6bf), (0x1ef0e1267a2710f1c64621e, 0xbd65eaaec166092e), (0x1ef0e1267a307138878e323, 0x2f5d7a490d), (0xf787092710f1c700323, 0x5ee2f6d7b4bd95ec2f203a60de), (0x1ef0e124e21e38e0064621e, 0x5ef2f75762964), (0x1ef0e1260e2710f1c700323, 0x0), (0xf78767307138878e323, 0x17ccbe55f22f8d7c4be15f02f7d796bb9598ab1cedc6c0), (0x1ef0ece60e2710f1c64621e, 0xbdd5eaaec9662a3f), (0x1ef0ece709307138878e323, 0x2f9d7cca25), (0xf7860e2710f1c740323, 0x5f62fad7d4be95f42f283a80df), (0x1ef0c1c4e21e38e8064621e, 0x5ef2f59766a70), (0x1ef0e1260e2710f1c740323, 0x0)] : List MemoNode).getD (i - 1120) (0, 0)
def nodes6_1152 (i : Nat) : MemoNode := ([(0x1ef0e124e22270f1c64621e, 0xbed5f4af7d790bb4), (0x1ef0e124e21e38c8c43c129, 0xbee5f52f81792bb5), (0x1ef0c1c4e22470f1c64621e, 0xbef5ecaf39794bb6), (0x1ef0c1c4e21e38c8c43c0a7, 0xbf05ed2f3d796bb7), (0x1c24c1c4e225e8f1c64621e, 0x5f8afad7c4bdb5e82f31786781), (0x1c24c1c4e21e38c8c43c038, 0x5f62f8d7b8bd1), (0x1c24c1c5e92710f1c64621e, 0x5f92f917ae90d), (0x1c24c1c4e21e38c8c43c050, 0x5f9af957a4b3d), (0x1c24dc860e2710f1c64621e, 0x5fa2f9d7a6a25), (0x1c24c1c4e21e38c8c43c05e, 0x5faaf997a8b40), (0x1ef0e124e22270f1c6462e6, 0x5fe2fed7f4bf95fc2fdd7ec3c0), (0x1ef0e1257e271113878e323, 0x1804c016002ffd7fcbfd5fe09a84d2216), (0x1ef0e124e22270f1c646197, 0x60189ac45e216), (0x1ef0e124e22270f1c646251, 0x18064f9), (0x1ef0e124e22270f1c6aa323, 0x1808915), (0x1ef0e125a0271113878e323, 0x60223a11a47fa), (0x1ef0e124e22270f1c6461a1, 0x604b02180ec06602a3a51ce7fa), (0x1ef0e124e22270f1c6461f7, 0x181ac0c605b0298129e8), (0xf787092270f1c646129, 0x181ec0e4690b3459822f), (0xf787092710f1c646129, 0x1828c1360930458202cc), (0x1ef0e124e22270f1c646129, 0x60c305d82cc15), (0x1ef0e124e2227110478e323, 0x1834c19), (0x1ef0f4a709271113878e323, 0xc1a), (0x1ef0e124e22270f1c64609e, 0x1840c1f60f3075838c1b), (0x1ef0e124e22270f1c6461dd, 0x3089842c20), (0x1ef0e124e2227112478e323, 0x1848c23), (0x20c8f78709271113878e323, 0xc24), (0x1ef0e124e22270f1c646030, 0x1854c29614309d84cc25), (0x1ef0e124e22270f1c6461e0, 0x30b1856c2a), (0xf784e2247113878e323, 0xc3361930c5860c2f61730b582ac114751fc06ee26c), (0x1ef0e124e2247113878e323, 0x30d5868c2d), (0x1ef0f54709271113878e323, 0xc3861bb0d9868c2e)] : List MemoNode).getD (i - 1152) (0, 0)
def nodes6_1184 (i : Nat) : MemoNode := ([(0xf784e22270f1c6460a7, 0x1876c3a61cb0b582cc124759fc46f026d), (0x1ef0e124e22270f1c6460a7, 0x1878c2d), (0x1ef0e124e22270f1c6461ba, 0x1880c3f61f30f5878c39), (0xe124e225e913878e323, 0xc42620b101874c3561830bd82ec134761fc86f226e), (0x1ef0e124e225e913878e323, 0x310d882c31), (0x20d0f78709271113878e323, 0xc46622b111886c42), (0xe124e22270f1c646038, 0x188ec4161db0c9830c144769fcc6f426f), (0x1ef0e124e22270f1c646038, 0x1890c41), (0x1ef0e124e22270f1c6461c5, 0x1896c4a624b12188ec33), (0x1ef0e126e4271113878e323, 0xc4c), (0x20f0f78709271113878e323, 0x313989ac4c), (0x1ef0e124e22270f1c64605e, 0x31458a0c4f), (0x1ef0e124e22270f1c6460d8, 0x314d8a4c51), (0x1ef0e1260e2bf138878e323, 0x18b2c5862bb1598aac5420c8b684e022a), (0x1ef0e1260e2710f1c646197, 0xa26211), (0x1ef0e1260e2d0138878e323, 0x1278846), (0x1ef0e1260e2710f1c6461a1, 0x62eb1718b6c5a509a3b8f0a77d), (0x1ef0e1260e2270f1c646129, 0x317d8bc001), (0x1ef0e1260e2710f1c646129, 0x18bec10), (0x1ef0e124e22270f1c6461ac, 0x318d8c4c61630317d8bc001), (0x1ef0e1260e2710f1c6461ac, 0x18cec66632b1918be2cc), (0x1ef0e1260e271110478e323, 0xc68), (0x1ef0f4a709307138878e323, 0x18d4c69), (0x1ef0e1260e2710f1c64609e, 0xc6f63731b58d8c6b), (0x1ef0e1260e2710f1c6461dd, 0x639b1c98e2c70), (0x1ef0e1260e271112478e323, 0xc74), (0x20c8f78709307138878e323, 0x18ecc75), (0x1ef0e1260e2710f1c646030, 0xc7b63d31e58f0c77), (0x1ef0e1260e2710f1c6461e0, 0x63fb1f98fac7c), (0xf7870936c113878e323, 0x322190ec86642b211906c82640b200ff0325), (0x1ef0e126d8271113878e323, 0xc91648323d91cc8d646322d914c89), (0x1ef0e126d8307113878e323, 0x1924c10)] : List MemoNode).getD (i - 1184) (0, 0)
def nodes6_1216 (i : Nat) : MemoNode := ([(0x1ef0c1c4e2247113878e323, 0x324d914c15), (0x1ef0c1c4e22270f1c6460a7, 0x1916c16), (0x1c24c1c4e225e913878e323, 0x324d918c17), (0x1c24c1c4e22270f1c646038, 0x191ac18), (0x1ef0e125bd271113878e323, 0x64a31a98d2c19), (0x1ef0f6a709271113878e323, 0xc68), (0x1ef0e124e22270f1c6460c7, 0x192ec9664ab1cd8e0c1d), (0x1ef0e124e22270f1c646152, 0x3265930c6f), (0x1ef0e125e9271113878e323, 0x64d31d98eac23), (0x20e0f78709271113878e323, 0xc74), (0x1ef0e124e22270f1c646050, 0x193ac9c64db1fd8f8c27), (0x1ef0e124e22270f1c646163, 0x327d93cc7b), (0x1ef0e1260e2710f1c646309, 0xc80), (0x1ef0e1260e2710f1c646277, 0x0), (0x1ef0e1260e2710f1c72e323, 0x0), (0x1ef0e1260e2710f1c646212, 0xc81), (0x1ef0e126d82710f1c646129, 0x328d944ca1650317d8bc001), (0x1ef0e126d83070f1c6461ac, 0x317d8bc001), (0x1ef0db060e271123878e323, 0xca6652b291914c11), (0x1ef0db060e2710f1c6460a7, 0xca9654329d916c12), (0x1c24db060e27112f478e323, 0xcac655b2a9918c13), (0x1c24db060e2710f1c646038, 0xcaf65732b591ac14), (0xf786ce307138878e323, 0x195ccab65032385cc2e5), (0x1ef0db06ce307138878e323, 0xcb2658b2c1940c85), (0x1ef0e126ce307138878e323, 0x0), (0x1ef0f76709307138878e323, 0x65ab2d1966cb0), (0xf7860e2710f1c6460d5, 0x195ecac650b23c5cc2e5), (0x1ef0db060e2710f1c6460d5, 0xcb865bb2d9942c86), (0x1ef0e1260e2710f1c6460d5, 0x0), (0x1ef0e1260e2710f1c6460ef, 0x65db2e9972cb6), (0xe126d4307138878e323, 0x1950ca565132405f62fa), (0x1c24db06d4307138878e323, 0xcbc65bb2c5944c87)] : List MemoNode).getD (i - 1216) (0, 0)
def nodes6_1248 (i : Nat) : MemoNode := ([(0x1ef0e126d4307138878e323, 0x0), (0x20ecf78709307138878e323, 0x65fb2f997acbc), (0xe1260e2710f1c64605b, 0x1952ca6651b2445f62fa), (0x1c24db060e2710f1c64605b, 0xcc065c32c9946c88), (0x1ef0e1260e2710f1c64605b, 0x0), (0x1ef0e1260e2710f1c6460f0, 0x661b309982cc0), (0x1ef0e124e21e38c8c252102, 0x331099e22f), (0x1ef0e124e21e38ce4646129, 0xcc4), (0x1ef0e124e21e38c8c2520f6, 0x665b329992cc8663b31998a456), (0x1ef0e124e21e38c8c60a129, 0x199ecce666b331996c0e), (0x1ef0e124e21e38c8c252108, 0x19a8cd366933459a098d), (0x1ef0e124e21f40f1c646129, 0x19b0cd766b33559a8c0f), (0x1ef0e124e21e38c8c2520f2, 0x33652968d2), (0x1ef0e124e21e38e20646129, 0xcd9), (0xf78709271113878e323, 0x188ec4261cb0b98207fa3c10b344e2216), (0x1ef0e124e21e38c8c252120, 0x19becde66eb3719b6cda), (0x1ef0e5c7092710f1c646129, 0x33859c0cdf), (0x1ef0e124e21e38c8c25206f, 0x19c6ce2), (0x1ef0e1264b2710f1c646129, 0xce3), (0x1ef0e124e21e38c8c252125, 0x19d2ce8673b3999cace4), (0x1f78f787092710f1c646129, 0x33ad9d4ce9), (0x1ef0e124e21e38c8c252007, 0x19dacec), (0x1ef0e126552710f1c646129, 0xced), (0xf784e22470f1c646129, 0x19e0cef67730e582ac124779ff06f6272), (0x1ef0e124e22470f1c646129, 0x19e2cee), (0x1ef0f547092710f1c646129, 0xcf367933c587ac12), (0xf784e21e38c8c2520a7, 0x19eacf467730b982cc11), (0x1ef0e124e21e38c8c2520a7, 0x19eccee), (0x1ef0e124e21e38c8c374129, 0xcf867bb3d986cc11), (0xe124e225e8f1c646129, 0x19f2cf4677b11d82ec144781ff46f8273), (0x1ef0e124e225e8f1c646129, 0x19f4cf9), (0x20d0f787092710f1c646129, 0xcfc67db3e9892c14)] : List MemoNode).getD (i - 1248) (0, 0)
def nodes6_1280 (i : Nat) : MemoNode := ([(0xe124e21e38c8c252038, 0x19f2cf56783109830c13), (0x1ef0e124e21e38c8c252038, 0x19facf9), (0x1ef0e124e21e38c8c38a129, 0xcff67f33f5888c13), (0x1ef0e126e42710f1c646129, 0xd00), (0x20f0f787092710f1c646129, 0xd00), (0x1ef0e124e21e38c8c25205e, 0x340da04d01), (0x1ef0e124e21e38c8c2520d8, 0x3415a08d03), (0x1ef0e1260e2710f1c672323, 0x9cc2ce), (0x1ef0e1260e2710f1c646305, 0x3425a10d0768330388aa210), (0x1ef0e1260e2710fa078e323, 0x3435a18d0b685303d3ac83a), (0x1ef0e1260e2710f1c710323, 0x129477c), (0x1ef0e1260e271113878e323, 0x18bcc10), (0x1ef0e126d8307138878e323, 0x1980cbc65b32c18bc2cd), (0x1ef0e1260e2710f1c646120, 0xd12688b441a1ed0e), (0x1ef0e5c709307138878e323, 0x68ab451a26cb3), (0x1ef0e1260e2710f1c64606f, 0xd16), (0x1ef0e1264b307138878e323, 0x1a2ecb9), (0x1ef0e1260e2710f1c646125, 0xd1c68db469a32d18), (0x1f78f78709307138878e323, 0x68fb479a3acbd), (0x1ef0e1260e2710f1c646007, 0xd20), (0x1ef0e12655307138878e323, 0x1a42cc1), (0xf787091e38c8c358129, 0x349da4cd25692348da44c82), (0x1ef0e124e21e38c8c358129, 0xd2f69734b5a58d2b69534a5a50c89), (0x1ef0e1260e1e38c8c358129, 0x1924c10), (0x1ef0c1c4e22470f1c646129, 0x1a58c15), (0x1ef0c1c4e21e38c8c2520a7, 0x1a5ac16), (0x1c24c1c4e225e8f1c646129, 0x1a5cc17), (0x1c24c1c4e21e38c8c252038, 0x1a5ec18), (0x1ef0e125bd2710f1c646129, 0xd16), (0x1ef0f6a7092710f1c646129, 0x698345d9c4cb9), (0x1ef0e124e21e38c8c2520c7, 0x34c9a62d12), (0x1ef0e124e21e38c8c2a4129, 0x1a6ad34699b44d9b8cb3)] : List MemoNode).getD (i - 1280) (0, 0)
def nodes6_1312 (i : Nat) : MemoNode := ([(0x1ef0e125e92710f1c646129, 0xd20), (0x20e0f787092710f1c646129, 0x69b34859d8cc1), (0x1ef0e124e21e38c8c252050, 0x34e1a6ed1c), (0x1ef0e124e21e38c8c2c6129, 0x1a76d3a69cb4759cccbd), (0x1ef0e1260e2710f1c690323, 0x6fa2d5), (0x1ef0e1260e2710f1c6462f2, 0x0), (0x1ef0e1260e2710fe078e323, 0x0), (0x1ef0e1260e2710f1c6ca323, 0x1006802), (0x1ef0e1260e2710f1c6461aa, 0x69eb4f18e0c65), (0xf78747307138878e323, 0x1a7ed3e69431805cc2e5), (0x1ef0e8e60e2710f1c6461ac, 0xd416a034918cac60), (0x1ef0e8e709307138878e323, 0x0), (0x1ef0e1260e2710f1c646073, 0x6a1b5098d4c64), (0xf7860e28d138878e323, 0x1a8ad44694b1851e28041bf0b985ca274), (0x1ef0c1c51a2710f1c6461ac, 0xd476a334958c8c61), (0x1ef0e1260e28d138878e323, 0x0), (0x1ef0e1260e2710f1c6461ab, 0x6a4b5218f8c67), (0xfe6709307138878e323, 0x1a96d4a69531885f62fa), (0x1fcce1260e2710f1c6461ac, 0xd466a034998cec62), (0x1fccf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c64600b, 0x6a6b5318ecc66), (0xe1260e290938878e323, 0x1a9ed4e695b18d1e48051bf8bec5f4275), (0x1c24c1c5212710f1c6461ac, 0xd476a0b49d8ccc63), (0x1ef0e1260e290938878e323, 0x0), (0x1ef0c1c4e22470f1c6461ac, 0x1aa0d4e6a534b194ec39), (0x1ef0c1c4e21e38c8c3580a7, 0xd4f6a5b4b5948c2e), (0x1c24c1c4e225e8f1c6461ac, 0x1aa0d4469f34b995ac47), (0x1c24c1c4e21e38c8c358038, 0xd4569fb4bd954c42), (0x1ef0c1c4e22470f1c6462e9, 0x6abb559aaad546a9b549aa2524), (0x1ef0c1c58b271123878e323, 0x1abad5c6adb569ab2d586ab89dc4ec217), (0x1ef0c1c4e22470f1c646195, 0x6af09e0478217), (0x1ef0c1c4e22470f1c646256, 0x1abc641)] : List MemoNode).getD (i - 1312) (0, 0)
def nodes6_1344 (i : Nat) : MemoNode := ([(0x1ef0c1c4e22470f1c6b4323, 0x1abea2e), (0x1ef0c1c5a8271123878e323, 0x6afa3d11b8816), (0x1ef0c1c4e22470f1c64619f, 0x6b2358dac4d616b023d51e6816), (0x1ef0c1c4e22470f1c6461fa, 0x1ad0d676b33595ac8ae9), (0xf7860e2470f1c6460a7, 0x1ad4d6946e0b985ca23c), (0xf7860e2710f1c6460a7, 0x1adad6c6b5b0b98242e5), (0x1ef0c1c4e22470f1c6460a7, 0x6b7b5b99dcc2d), (0x1ef0c1c4e2247110478e323, 0x1ae2d70), (0x1ef0da660e271123878e323, 0xd71), (0x1ef0c1c4e22470f1c646120, 0x1aeed766bab5d1ae6d72), (0x1ef0c1c4e22470f1c6461af, 0x35e5af0d77), (0x1ef0c1c4e2247122478e323, 0x1af6d7a), (0x20ccf7860e271123878e323, 0xd7b), (0x1ef0c1c4e22470f1c646034, 0x1b02d806bfb5f9afad7c), (0x1ef0c1c4e22470f1c6461d4, 0x360db04d81), (0xc1c4e225e923878e323, 0xd856c235b9ad8d50677b24d860c2f47b2038704279), (0x1ef0c1c4e225e923878e323, 0x3619b08c31), (0x20d0f7860e271123878e323, 0xd896c4361db0cd85), (0xc1c4e22470f1c646038, 0x1b14d846b7b5b59e0c3247ba03c70627a), (0x1ef0c1c4e22470f1c646038, 0x1b16d84), (0x1ef0c1c4e22470f1c6461c5, 0x1b1cd8d6c6362db14c33), (0x1ef0c1c5e9271123878e323, 0xd8f), (0x20e0f7860e271123878e323, 0x3645b20d8f), (0x1ef0c1c4e22470f1c646050, 0x3651b26d92), (0x1ef0c1c4e22470f1c646163, 0x3659b2ad94), (0x1ef0e1260e2c5938878e323, 0x1b38d9b6cd3665b30d972bb0bc44f6237), (0x1ef0e1260e2710f1c646195, 0xca6213), (0x1ef0e1260e2d4138878e323, 0x149685b), (0x1ef0e1260e2710f1c64619f, 0x6d0367db3cd9d588a3e0f1c77f), (0x1ef0e1260e2470f1c6460a7, 0x3689b42001), (0x1ef0e1260e2710f1c6460a7, 0x1b44d6b), (0x1ef0e126d3307138878e323, 0x1b46cb6)] : List MemoNode).getD (i - 1344) (0, 0)
def nodes6_1376 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c6461af, 0x6d33695b48c65), (0x1ef0c1c4e22470f1c6461ba, 0x36a9b52da86d3b689b42001), (0x1ef0e1260e2710f1c6461ba, 0x1b58dab6d132e58e02e5), (0x1ef0e1260e271122478e323, 0xdad), (0x20ccf78709307138878e323, 0x1b5edae), (0x1ef0e1260e2710f1c646034, 0xdb46d9b6c9b62db0), (0x1ef0e1260e2710f1c6461d4, 0x6dc36ddb6cdb5), (0xf787aa307123878e323, 0x3705b80dbf6df36f5b78dbb6dd36e5028345), (0x1ef0f5460e271123878e323, 0xdc86e3b719b8adc46e1b7099e2c34), (0x1ef0f54709307123878e323, 0x1b92d6b), (0x1c24c1c4e225e923878e323, 0x370dadcc35), (0x1c24c1c4e22470f1c646038, 0x1b88d6f), (0x1ef0c1c5bd271123878e323, 0x6e5368dae0cb6), (0x1ef0f6a60e271123878e323, 0xc68), (0x1ef0c1c4e22470f1c6460c7, 0x3731b96d12), (0x1ef0c1c4e22470f1c646152, 0x1b9edce6e6b699ae8c65), (0x1ef0dc860e271123878e323, 0x6e836bdb5cd7a), (0x20f0f7860e271123878e323, 0xdad), (0x1ef0c1c4e22470f1c64605e, 0x1ba6dd26e8b6e1b6ed7e), (0x1ef0c1c4e22470f1c6460d8, 0x3755ba8db4), (0x1ef0e1260e2710f1c646315, 0xdb9), (0x1ef0e1260e2710f1c646281, 0x0), (0x1ef0e1260e2710f1c75e323, 0x0), (0x1ef0e1260e2710f1c64621a, 0xdba), (0x1ef0f5460e2710f1c6460a7, 0x3765bb0dd76eb3689b42001), (0x1ef0f547093070f1c6461ba, 0x3689b42001), (0x1ea8e1260e27112f478e323, 0xddc6edb769b86d6c), (0x1ea8e1260e2710f1c646038, 0xddf6ef3775b88d6d), (0xf787092f1938878e323, 0x1bbcddb6eb371459a2cc), (0x1ef0e1260e2f1938878e323, 0x0), (0x1ef0f547092f1938878e323, 0xde16f03759b7ccb3), (0xf787092710f1c646160, 0x1bbeddc6ebb71859a2cc)] : List MemoNode).getD (i - 1376) (0, 0)
def nodes6_1408 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c646160, 0x0), (0x1ef0f547092710f1c646160, 0xde36f1375db7ec6a), (0xf4c709307138878e323, 0x1bb0dc767930dc5f62fa), (0x1ea8f4c709307138878e323, 0xde46f13781bb0dc0), (0x1ef0f4c709307138878e323, 0x0), (0x20fcf78709307138878e323, 0x6f3b799bcade4), (0xe1260e2710f1c646067, 0x1bb2dc8679b0e05f62fa), (0x1ea8e1260e2710f1c646067, 0xde86f1b785bb2dc1), (0x1ef0e1260e2710f1c646067, 0x0), (0x1ef0e1260e2710f1c646074, 0x6f5b7a9bd2de8), (0x1ef0c1c4e21e38c8c14e085, 0x37b0c3223c), (0x1ef0c1c4e21e38cb86460a7, 0xdec), (0x1ef0c1c4e21e38c8c14e07a, 0x6f9b7c9be2df06f7b7b9bda5bd), (0x1ef0c1c4e21e38c8c6220a7, 0x1beedf66fab7d1be6d69), (0x1ef0c1c4e21e38c8c14e08a, 0x1bf8dfb6fd37e5bf0a99), (0x1ef0c1c4e21ed0f1c6460a7, 0x1c00dff6ff37f5bf8d6a), (0x1ef0c1c4e21e38c8c14e076, 0x38054b48dc), (0x1ef0c1c4e21e38e886460a7, 0xe01), (0xf7860e271123878e323, 0x1b14d856b5b0e58228163c18b984f8217), (0x1ef0c1c4e21e38c8c14e09e, 0x1c0ee06702b811c06e02), (0x1ef0c6660e2710f1c6460a7, 0x3825c10e07), (0x1ef0c1c4e21e38c8c14e06f, 0x1c16e0a), (0x1ef0c1c5ca2710f1c6460a7, 0xe0b), (0x1ef0c1c4e21e38c8c14e0a3, 0x1c22e10707b839c1ae0c), (0x1f30f7860e2710f1c6460a7, 0x384dc24e11), (0x1ef0c1c4e21e38c8c14e003, 0x1c2ae14), (0x1ef0e9660e2710f1c6460a7, 0xe15), (0xc1c4e225e8f1c6460a7, 0x1c2cd8a6b735b59e8c3a47ca06070827d), (0x1ef0c1c4e225e8f1c6460a7, 0x1c2ee16), (0x20d0f7860e2710f1c6460a7, 0xe1970c385db18d6d), (0xc1c4e21e38c8c14e038, 0x1c2cd856b7b5b19eac3b), (0x1ef0c1c4e21e38c8c14e038, 0x1c34e16)] : List MemoNode).getD (i - 1408) (0, 0)
def nodes6_1440 (i : Nat) : MemoNode := ([(0x1ef0c1c4e21e38c8c38a0a7, 0xe1c70db869b0ed6c), (0x1ef0c1c5e92710f1c6460a7, 0xe1d), (0x20e0f7860e2710f1c6460a7, 0xe1d), (0x1ef0c1c4e21e38c8c14e050, 0x3881c3ee1e), (0x1ef0c1c4e21e38c8c2c60a7, 0x3889c42e20), (0x1ef0e1260e2710f1c65c323, 0xc5a2e7), (0x1ef0e1260e2710f1c646311, 0x3899c4ae24711b5a4b78212), (0x1ef0e1260e2710f6878e323, 0x38a9c52e28713b5a95b2851), (0x1ef0e1260e2710f1c744323, 0x14b277e), (0x1ef0e1260e271123878e323, 0x1b42d6b), (0x1ef0e12633307138878e323, 0x716b8b1c56cb0), (0x1ef0e1260e2e5138878e323, 0x1c5cc64), (0x1ef0f54709307138878e323, 0x1bd0de46d0b2cd8d42e6), (0x1ef0e1260e2710f1c6460a3, 0xe3371938c5c60e2f), (0x1f30f78709307138878e323, 0x71b38d5c68de7), (0x1ef0e1260e2710f1c646003, 0xe37), (0x1ef0e96709307138878e323, 0x1c70deb), (0xf7860e1e38c8c3740a7, 0x38f9c7ae3c71db8e9c72dbb), (0x1ef0c1c4e21e38c8c3740a7, 0xe44721b909c82e4071fb7099ecc3c), (0x1ef0e1260e1e38c8c3740a7, 0x1b92d6b), (0x1c24c1c4e225e8f1c6460a7, 0x1c86d6e), (0x1c24c1c4e21e38c8c14e038, 0x1c88d6f), (0x1ef0c1c5bd2710f1c6460a7, 0xd16), (0x1ef0f6a60e2710f1c6460a7, 0x722b8b9c14c64), (0x1ef0c1c4e21e38c8c18e0a7, 0x1c90e4772338adc08cb0), (0x1ef0c1c4e21e38c8c2a40a7, 0x3929c92c6f), (0x1ef0dc860e2710f1c6460a7, 0xe37), (0x20f0f7860e2710f1c6460a7, 0x725b8e1c28deb), (0x1ef0c1c4e21e38c8c14e05e, 0x3935c98e33), (0x1ef0c1c4e21e38c8c1b00a7, 0x1ca0e4f72738d9c1cde7), (0x1ef0e1260e2710f1c694323, 0x70a2ec), (0x1ef0e1260e2710f1c6462ef, 0x0)] : List MemoNode).getD (i - 1440) (0, 0)
def nodes6_1472 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710fec78e323, 0x0), (0x1ef0e1260e2710f1c6c2323, 0x103c81d), (0xf78709328938878e323, 0x1ca4e5171fb69c59a2cc), (0x1ef0e126512710f1c6461ba, 0xe54729b8edb4ec70), (0x1ef0e12651307138878e323, 0x0), (0xf7870927111a078e323, 0x1cace5572036a11f481f1c30b3459827e), (0x1ef0e124e22340f1c6461ba, 0xe5872bb8f1b50cb9), (0x1ef0e1260e27111a078e323, 0x0), (0x1ef0e1260e2710f1c6461b9, 0x72d3965b6edac), (0xfee709307138878e323, 0x1c82da967bb0f85f62fa), (0x1fdce1260e2710f1c6461ba, 0xe57729b8f5b58da9), (0x1fdcf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c64600c, 0x72e396db5edab), (0xe1260e281138878e323, 0x1c84daa67c30fd1f68201c38bec5f427f), (0x1c24c1c5022710f1c6461ba, 0xe5872a38f9b56daa), (0x1ef0e1260e281138878e323, 0x0), (0x1c24c1c4e225e8f1c6461ba, 0x1caae51721b775b14c40), (0x1c24c1c4e21e38c8c374038, 0xe567293911bb4d85), (0x1c24c1c4e225e8f1c6462eb, 0x731b989cc2e6072fb979cba664), (0x1c24c1c59127112f478e323, 0x1cd2e68733b999ccae647318a04500218), (0x1c24c1c4e225e8f1c646193, 0x7350a08492218), (0x1c24c1c4e225e8f1c646259, 0x1cd4765), (0x1c24c1c4e225e8f1c6ba323, 0x1cd6b29), (0x1c24c1c5ad27112f478e323, 0x735a3f51cc82f), (0x1c24c1c4e225e8f1c64619d, 0x73839bdcdce6d73623f91f882f), (0x1c24c1c4e225e8f1c6461fc, 0x1ce8e7373939c5ce0bcc), (0xe1260e25e8f1c646038, 0x1cece754730bec5f4249), (0xe1260e2710f1c646038, 0x1ceed856b6b1098282fa), (0x1c24c1c4e225e8f1c646038, 0x70b36119f2c41), (0x1c24c1c4e225e912478e323, 0x1cf2e78), (0x1c24dae60e27112f478e323, 0xe79), (0x1c24c1c4e225e8f1c646125, 0x1cfee7e73eb9f1cf6e7a)] : List MemoNode).getD (i - 1472) (0, 0)
def nodes6_1504 (i : Nat) : MemoNode := ([(0x1c24c1c4e225e8f1c6461ad, 0x3a05d00e7f), (0x1c24c1c4e225e922478e323, 0x1d06e82), (0x1ea4e1260e27112f478e323, 0xe83), (0x1c24c1c4e225e8f1c6460a3, 0x1d12e88743ba19d0ae84), (0x1c24c1c4e225e8f1c6461bb, 0x3a2dd14e89), (0x1c24c1c5bd27112f478e323, 0xe8c), (0x1ed4e1260e27112f478e323, 0x3a39d1ae8c), (0x1c24c1c4e225e8f1c6460c7, 0x3a45d20e8f), (0x1c24c1c4e225e8f1c646152, 0x3a4dd24e91), (0x1ef0e1260e2c8938878e323, 0x1d32e9874bba59d2ae943578c10506244), (0x1ef0e1260e2710f1c646193, 0xede215), (0x1ef0e1260e2d6938878e323, 0x167886c), (0x1ef0e1260e2710f1c64619d, 0x74eba71d36e9a5f8a3fcf2e781), (0x1ef0e1260e25e8f1c646038, 0x3a7dd3c001), (0x1ef0e1260e2710f1c646038, 0x1d3ee77), (0x1ef0e126d7307138878e323, 0x1d40cc0), (0x1ef0e1260e2710f1c6461ad, 0x751ba89d42c67), (0x1ef0f52709307138878e323, 0x1d48de8), (0x1ef0e1260e2710f1c6461bb, 0x753ba99d4adac), (0x1c24c1c4e225e8f1c6461c5, 0x3aadd54ea97543a7dd3c001), (0x1ef0e1260e2710f1c6461c5, 0x1d3edeb6dbb3058f82fa), (0x106870930712f478e323, 0x3ad1d66eb2758bac1d5eeae756bab105a361), (0x20d0e1260e27112f478e323, 0xeb975c3addd6ceb570bb6199f4c43), (0x20d0f7870930712f478e323, 0x1d74e77), (0x1c24c1c5e927112f478e323, 0x75dba81cf0cc0), (0x20e0e1260e27112f478e323, 0xc74), (0x1c24c1c4e225e8f1c646050, 0x3af5d78d1c), (0x1c24c1c4e225e8f1c646163, 0x1d80ebf75f3a8dcf8c67), (0x1c24dc860e27112f478e323, 0x760ba91d04de8), (0x20f0e1260e27112f478e323, 0xdad), (0x1c24c1c4e225e8f1c64605e, 0x3b0dd84e33), (0x1c24c1c4e225e8f1c6460d8, 0x1d8cec57623a9dd0cdac)] : List MemoNode).getD (i - 1504) (0, 0)
def nodes6_1536 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64631f, 0xeac), (0x1ef0e1260e2710f1c646286, 0x0), (0x1ef0e1260e2710f1c782323, 0x0), (0x1ef0e1260e2710f1c646220, 0xead), (0x20d0e1260e2710f1c646038, 0x3b29d92ec8763ba7dd3c001), (0x20d0f787093070f1c6461c5, 0x3a7dd3c001), (0xf78709302138878e323, 0x1d8eeb670c362059a2cc), (0x1ef0e1260e302138878e323, 0x0), (0x20d0f78709302138878e323, 0xecc765bb1dd62cbd), (0xf787092710f1c64616c, 0x1d90eb770cb62459a2cc), (0x1ef0e1260e2710f1c64616c, 0x0), (0x20d0f787092710f1c64616c, 0xece766bb21d64c76), (0xf786ff307138878e323, 0x1d92eb867db1145cc2e5), (0x1ef0e126ff307138878e323, 0x0), (0x20d0f786ff307138878e323, 0xecd765bb25d66de7), (0xf7860e2710f1c6460e1, 0x1d94eb967e31185cc2e5), (0x1ef0e1260e2710f1c6460e1, 0x0), (0x20d0f7860e2710f1c6460e1, 0xece7663b29d68daf), (0x1c24c1c4e21e38c8c07001c, 0x3b3ce7e249), (0x1c24c1c4e21e38c98646038, 0xecf), (0x1c24c1c4e21e38c8c070012, 0x76b3b55da8ed37693b45da0700), (0x1c24c1c4e21e38c8c636038, 0x1db4ed976c3b5ddace75), (0x1c24c1c4e21e38c8c070020, 0x1dbeede76ebb71db6b87), (0x1c24c1c4e21e70f1c646038, 0x1dc6ee2770bb81dbee76), (0x1c24c1c4e21e38c8c07000e, 0x3b916968e6), (0x1c24c1c4e21e38ed8646038, 0xee4), (0xe1260e27112f478e323, 0x1ceed8a6b6311d82682f3c20bec508218), (0x1c24c1c4e21e38c8c070030, 0x1dd4ee97743b9ddccee5), (0x1c24c3c60e2710f1c646038, 0x3bb1dd6eea), (0x1c24c1c4e21e38c8c070007, 0x1ddceed), (0x1c24c1c5f02710f1c646038, 0xeee), (0x1c24c1c4e21e38c8c070034, 0x1de8ef37793bc5de0eef)] : List MemoNode).getD (i - 1536) (0, 0)
def nodes6_1568 (i : Nat) : MemoNode := ([(0x1c64e1260e2710f1c646038, 0x3bd9deaef4), (0x1c24c1c4e21e38c8c070003, 0x1df0ef7), (0x1c24dd660e2710f1c646038, 0xef8), (0x1c24c1c5bd2710f1c646038, 0xef9), (0x1ed4e1260e2710f1c646038, 0xef9), (0x1c24c1c4e21e38c8c18e038, 0x3bf1df6efa), (0x1c24c1c4e21e38c8c2a4038, 0x3bf9dfaefc), (0x1ef0e1260e2710f1c64c323, 0xea02fc), (0x1ef0e1260e2710f1c64631b, 0x3c09e02f0077fb9d4dfe214), (0x1ef0e1260e2710f3878e323, 0x3c19e0af04781b9d977c864), (0x1ef0e1260e2710f1c76c323, 0x1694780), (0x1ef0e1260e27112f478e323, 0x1d3ce77), (0x1ef0e1261e307138878e323, 0x784bc21e0ecbc), (0x1ef0e1260e2f8138878e323, 0x1e14c66), (0x1ef0e32709307138878e323, 0x786bc31e16de4), (0x1ef0e126eb307138878e323, 0x1e1cdab), (0x20d0f78709307138878e323, 0x1d3cde76d7b2f58ec2fb), (0xe1260e1e38c8c38a038, 0x3c51e26f12788bc41e1eeae), (0x1c24c1c4e21e38c8c38a038, 0xf1878bbc59e2aeb570d362d9fac48), (0x1ef0e1260e1e38c8c38a038, 0x1d74e77), (0x1c24c1c5e92710f1c646038, 0xd20), (0x20e0e1260e2710f1c646038, 0x78cbc29ddac66), (0x1c24c1c4e21e38c8c0a0038, 0x1e38f1b78d3c1ddcecbc), (0x1c24c1c4e21e38c8c2c6038, 0x3c79e3ac7b), (0x1c24dc860e2710f1c646038, 0xe37), (0x20f0e1260e2710f1c646038, 0x78fbc39deedab), (0x1c24c1c4e21e38c8c0bc038, 0x1e44f217903c35de2de4), (0x1c24c1c4e21e38c8c1b0038, 0x3c91e46db4), (0x1ef0e1260e2710f1c698323, 0x7142ff), (0x1ef0e1260e2710f1c6462ed, 0x0), (0x1ef0e1260e2710ff478e323, 0x0), (0x1ef0e1260e2710f1c6be323, 0x106c835)] : List MemoNode).getD (i - 1568) (0, 0)
def nodes6_1600 (i : Nat) : MemoNode := ([(0xf7870932c938878e323, 0x1e2aea870db63459a2cc), (0x1ef0e126592710f1c6461c5, 0xf26792bc45d50c7c), (0x1ef0e12659307138878e323, 0x0), (0xf78709271116878e323, 0x1e2cea970e36392008371c58b34598285), (0x1ef0e124e222d0f1c6461c5, 0xf28793bc49d52cc1), (0x1ef0e1260e271116878e323, 0x0), (0xf7874f307138878e323, 0x1e2eeaa67f31285cc2e5), (0x1ef0e9e60e2710f1c6461c5, 0xf27792bc4dd54db7), (0x1ef0e9e709307138878e323, 0x0), (0xf7860e271126c78e323, 0x1e30eab67fb12d2028381c60b985ca286), (0x1ef0c1c4e224d8f1c6461c5, 0xf287933c51d56deb), (0x1ef0e1260e271126c78e323, 0x0), (0x1ef0e126a4307138878e323, 0x3cbde5cf2d7963cade54f292bc92a883c3d7), (0x1ef0e1260e2710f1c646107, 0x0), (0x1ef0e126c3307138878e323, 0x0), (0x1ef0e1260e2710f1c646117, 0xf34799bcc9e62f3058a286124290b), (0x1ef0e126d2307138878e323, 0x79b3cd5b94cb664a31a85cc2cd), (0x1ef0e1260e2710f1c64613e, 0xf376b830645cc2cd), (0x1ef0e125bd2710f1c6460c7, 0x79d3ce5e70001), (0x1ef0e1260e2710f1c6460c7, 0x3cf1e76f3a), (0x1ef0c1c5bd2710f1c646152, 0x79ebce9e70001), (0x1ef0e1260e2710f1c646152, 0x3cfde7cf3a), (0x1ef0e1260e2dd138878e323, 0x3d09e82f40), (0x20dcf78709307138878e323, 0x0), (0x1ef0e1260e2710f1c64604f, 0x1e88f43), (0x1ef0e1260e2710f1c64617e, 0xf497a43d1de8cf45), (0xf787b52de938878e323, 0xf517a83d3de9cf4d7a63d2de94f477a03cdde68f2d77cba31a2cc684a924789f84d5), (0x1ef0f6a60e2de938878e323, 0xf52), (0x1ef0f6a7092de938878e323, 0xf53), (0x20e0f787092de938878e323, 0x7aabd51ea0f41), (0x1ef0e125bd2710f1c646050, 0x7abbd59e90f45), (0x20f0f7860e2de938878e323, 0x7ac3d5dea0f42)] : List MemoNode).getD (i - 1600) (0, 0)
def nodes6_1632 (i : Nat) : MemoNode := ([(0x1ef0c1c5bd2710f1c64605e, 0x7acbd55e92f46), (0x1ef0e1260e2710f1c646317, 0x3d6deb4f4a2f4123c91a3d8), (0x1ef0e1260e2710f1c646283, 0x0), (0x1ef0e1260e2710f1c762323, 0x0), (0x1ef0e1260e2710f1c64621c, 0x3d75eb8f4b56e276d2be91a), (0x1ef0e1260e27112e878e323, 0x1e98e8d70533885ca2cc), (0x1ef0e1260e2710f1c6461c3, 0xf5f7af3a39c8ad3065cb1905ca2cc), (0x1ef0f6a60e2710f1c6460c7, 0x7b03ce9e70001), (0x1ef0f6a7092710f1c646152, 0x7b0bce9e70001), (0x1ef0f6a7092f4938878e323, 0x7b23d8dec4f40), (0x1ef0f6a7092710f1c646163, 0x7b43d9deccf65), (0x1ef0f6a6e4307138878e323, 0x7b53da5ecef40), (0x1ef0f6a60e2710f1c6460d8, 0x7b6bdb1ed6f63), (0x1ef0f64709307138878e323, 0x0), (0x2100f78709307138878e323, 0xf6f7b73da9ec8f50), (0x1ef0e1260e2710f1c64606a, 0xf6d7b63da1eccf51), (0x1ef0e1260e2710f1c646070, 0x1ee2f70), (0x1ef0e1260e2710f1c660323, 0xc5c49f), (0x1ef0e1260e2710f1c646310, 0xa283c3), (0x1ef0e1260e2710f6c78e323, 0x127c924), (0x1ef0e1260e2710f1c742323, 0x14c290a), (0x1ef0e1260e280938878e323, 0x7b9bdc9c8ccb064ab1c05ca2cd), (0x1ef0e1260e271128078e323, 0x3dd1df6e9070230745ca2cd), (0x1ef0e1260e2de938878e323, 0xf38), (0x1ef0f6a709307138878e323, 0xf38), (0x1ef0e1260e2710f1c6460c6, 0x1e8af3c), (0xf9a709307138878e323, 0x1ef0f777bb3dd5e72efb723b72da62c964ee24fca2a492), (0x1f34e1260e2710f1c6460c7, 0x3de5e78f39), (0x1f34f78709307138878e323, 0x3de9ef0f43), (0x1ef0e1260e2710f1c646004, 0x1ed8f3b), (0xe5e709307138878e323, 0x1efcf7d7be3dedec0e907243731a64c9758aa988c5e57b), (0x1cbce1260e2710f1c6460c7, 0x3dfdec0f3b)] : List MemoNode).getD (i - 1632) (0, 0)
def nodes6_1664 (i : Nat) : MemoNode := ([(0x1ef0e5e709307138878e323, 0x3e01efcf71), (0xf784e21e38c8c2a40c7, 0xf857c23e0df04f817bfbde5ee8f4d77e3a45a24c6f), (0x1ef0c1c4e21e38c8c2a40c7, 0x3e19ef8f52), (0x1ef0e124e21e38c8c2a40c7, 0x3e1deecf53), (0x1ef0e125e92710f1c6460c7, 0x7c4be21ef4f43), (0x1ef0e124e21e38c8c2c60c7, 0x7c5be29ef0f54), (0x20f0f7860e2710f1c6460c7, 0x7c63e25f00f71), (0x1ef0c1c4e21e38c8c18e05e, 0x7c6be2defcf69), (0x1ef0e1260e2710f1c678323, 0x9ce4a6), (0x1ef0e1260e2710f1c646302, 0xca83c4), (0x1ef0e1260e2710fb478e323, 0x149a91b), (0x1ef0e1260e2710f1c702323, 0x12a8953), (0x1ef0e1260e290138878e323, 0x7c7be39b9ad33659b1945cc2cc), (0x1ef0e1260e271118078e323, 0x3e0ddfce936ba33705cc2cc), (0x1ef0e1260e2710f1c646151, 0x1e8cf3f), (0xfbe709307138878e323, 0x1f24f917c83e19e7aefe724b739a68c9856ea938caa5ec), (0x1f7ce1260e2710f1c646152, 0x3e11e7ef3d), (0x1f7cf78709307138878e323, 0x3e4df24f44), (0x1ef0e1260e2710f1c646008, 0x1eccf3e), (0xe12634307138878e323, 0x1f2cf957ca3e1dec2e93725373da6ac9950ca5549d0420), (0x1c24c6860e2710f1c646152, 0x3e15ec2f3e), (0x1ef0e12634307138878e323, 0x3e5df2cf70), (0x20e0f787092710f1c646152, 0x7ccbe61f2ef70), (0x1ef0e124e21e38c8c2a4050, 0x7cdbe69f2cf62), (0x1ef0dc860e2710f1c646152, 0x7ce3e61f26f44), (0x1ef0c1c4e21e38c8c2a40d8, 0x7cebe6df24f58), (0x1ef0e126b0307138878e323, 0x3e91f46fa27d0be81f3ef9e35812f88423f5), (0x1ef0e1260e2710f1c646106, 0x0), (0x1ef0e126c6307138878e323, 0x0), (0x1ef0e1260e2710f1c646112, 0xfa97d43e9df4cfa55f9286925690d), (0x1ef0e126d6307138878e323, 0x7d5bea9d76cc064d31d85f62cd), (0x1ef0e1260e2710f1c646132, 0xfac73c308c5f62cd)] : List MemoNode).getD (i - 1664) (0, 0)
def nodes6_1696 (i : Nat) : MemoNode := ([(0x1ef0e125e92710f1c646050, 0x7d7beb9f5a001), (0x1ef0e1260e2710f1c646050, 0x3ebded8f44), (0x1ef0f68709307138878e323, 0x0), (0x1ef0e1260e2710f1c646156, 0xfb17d83e21e86f3f), (0x1c24c1c5e92710f1c646163, 0x7d93ebdf5c001), (0x1ef0e1260e2710f1c646163, 0x3ebdee2f46), (0x10707092f4938878e323, 0xfb97dc3eddf6cfb57da3ecdf60fac7d4be89ec8f4170eb63da40c744ac24a0a0c4db), (0x20e0e1260e2f4938878e323, 0xfba), (0x20e0f787092f4938878e323, 0xfbb), (0x20f0e1260e2f4938878e323, 0x7de3e25ec8f42), (0x1c24c1c5e92710f1c6460d8, 0x7debec5ec6f3f), (0x1ef0e1260e2710f1c646321, 0x3efdf7cfb338f926092a3f8), (0x1ef0e1260e2710f1c646288, 0x0), (0x1ef0e1260e2710f1c786323, 0x0), (0x1ef0e1260e2710f1c646222, 0x3f05f80fb45dfa7752c891c), (0x1ef0e1260e271136c78e323, 0x1f6aeed6c833b05f42cc), (0x1ef0e1260e2710f1c6461ca, 0xfc37e13c65b22d36660b1985f42cc), (0x20e0e1260e2710f1c646050, 0x7e23ebdf5c001), (0x20e0f787092710f1c646163, 0x7e2bebdf5c001), (0x20e0e126e4307138878e323, 0x7e33e61ed4f41), (0x20e0e1260e2710f1c64605e, 0x7e43f1deaaf3b), (0x1ef0e12705307138878e323, 0x0), (0x1ef0e1260e2710f1c6460e4, 0xfc87dcbe65ee0f3b), (0x1ef0e1260e2710f1c650323, 0xea24b5), (0x1ef0e1260e2710f1c64631a, 0xa2c3e3), (0x1ef0e1260e2710f3c78e323, 0x128292e), (0x1ef0e1260e2710f1c76a323, 0x16a490c), (0x1ef0e1260e276938878e323, 0x7e53f25e34cbc64db1f05f42cd), (0x1ef0e1260e271131478e323, 0x3f2ddcee1f6c9b09c5f42cd), (0x1ef0e1260e2f4938878e323, 0xfae), (0xf7871a307138878e323, 0x1f9cfcd7e63eb5f34f1b75e387da6ec9c4ef2508a2e49a), (0x1ef0e3460e2710f1c646050, 0x3f3df5af44)] : List MemoNode).getD (i - 1696) (0, 0)
def nodes6_1728 (i : Nat) : MemoNode := ([(0x1ef0e34709307138878e323, 0x3e69eacf45), (0xf786ea307138878e323, 0x1fa4fd17e83f11f22f1c75eb64da70c9d5f9ad4cea46b2), (0x1ef0dd460e2710f1c646050, 0x3f4df88f6c), (0x1ef0e126ea307138878e323, 0x3f51fa4f3e), (0x20e0f78709307138878e323, 0xfae), (0xe124e21e38c8c2c6050, 0xfd97ec3f5dfacfd57e9bf3df96fb67103651a38c7b), (0x1c24c1c4e21e38c8c2c6050, 0x3f69fa2fba), (0x1ef0e124e21e38c8c2c6050, 0x3f6df9cfbb), (0x20f0e1260e2710f1c646050, 0x7ee3f51eaef3e), (0x1c24c1c4e21e38c8c1b0050, 0x7eebf49f8cf9b), (0x1ef0e1260e2710f1c67e323, 0x9d24ba), (0x1ef0e1260e2710f1c6462ff, 0xee03e6), (0x1ef0e1260e2710fbc78e323, 0x167c91d), (0x1ef0e1260e2710f1c6fa323, 0x12b4959), (0x1ef0e1260e291138878e323, 0x7efbf79d7cd3965eb19c5f62cc), (0x1ef0e1260e271114c78e323, 0x3f5dcf8e226cb33985f62cc), (0xf78733307138878e323, 0x1fc2fe07ed3ec9efaf1d75fb889a74c9e5e02cfcee2722), (0x1ef0e6660e2710f1c646163, 0x3f61f64f46), (0x1ef0e66709307138878e323, 0x3f89fc2f3c), (0xf7860e2e2938878e323, 0x1fc8fe37edbf15f14f1e7603659a76c9f50da56c9d4423), (0x1ef0c1c5c52710f1c646163, 0x3f65f8af71), (0x1ef0e1260e2e2938878e323, 0x3e29eccf65), (0x1c24dc860e2710f1c646163, 0x7f2bf89ecef3c), (0x1c24c1c4e21e38c8c2c605e, 0x7f33f85f78f8b), (0x1ef0f1c709307138878e323, 0x3fb5fd8feb7f53fa5fd0fe73599820af8550), (0x1ef0e1260e2710f1c646089, 0x0), (0x1ef0f3e709307138878e323, 0x0), (0x1ef0e1260e2710f1c646093, 0xff27f8bfc1fdefee5fa2c59478a25), (0x1ef0f50709307138878e323, 0x7fa3fcdd82de86e836bc5f62e6), (0x1ef0e1260e2710f1c6460b0, 0xff574135e85f62e6), (0x1ef0f66709307138878e323, 0x0), (0x1ef0e1260e2710f1c6460cb, 0xff67f2be71e88f3c)] : List MemoNode).getD (i - 1728) (0, 0)
def nodes6_1760 (i : Nat) : MemoNode := ([(0x1ef0dc860e2710f1c64605e, 0x7fcbfe1fee001), (0x1ef0e1260e2710f1c64605e, 0x3fe5eccf43), (0x1c24dc860e2710f1c6460d8, 0x7fd3fe5ff0001), (0x1ef0e1260e2710f1c6460d8, 0x3fe5ee0f45), (0x10786e4307138878e323, 0x10018003ffdffcffd7fe3fedfecff57f93fb5ed4f4271bb6b5a00c4c533a8dcc8c622), (0x20f0e126e4307138878e323, 0x1002), (0x20f0f786e4307138878e323, 0x1003), (0x1ef0e1260e2710f1c646322, 0x4016008ffb39717e4bee553), (0x1ef0e1260e2710f1c646289, 0x0), (0x1ef0e1260e2710f1c78a323, 0x0), (0x1ef0e1260e2710f1c646224, 0x401e00cffc5e0ab794e0a35), (0x1ef0e1260e271137878e323, 0x1ffaef770a31345f42e5), (0x1ef0e1260e2710f1c6461cc, 0x10098043c7dc96deb6d5b1385f42e5), (0x1ef0e1260e305138878e323, 0x0), (0x1ef0e1260e2710f1c64616f, 0xffe7ee3e31ee2f3e), (0x20f0e1260e2710f1c64605e, 0x8053fe5ff0001), (0x20f0f7860e2710f1c6460d8, 0x805bfe5ff0001), (0x1ef0e1260e2710f1c654323, 0xea65ff), (0x1ef0e1260e2710f1c646319, 0xcac540), (0x1ef0e1260e2710f4078e323, 0x14a0a3f), (0x1ef0e1260e2710f1c768323, 0x16b0a24), (0x1ef0e1260e277138878e323, 0x806c031e40de46e8b6dc5f42e6), (0x1ef0e1260e271130478e323, 0x4039de2d7e68131405f42e6), (0xf7870930f938878e323, 0x202100f7fbbf91f1af217613931ba4d0256fa944cae5fa), (0x1ef0e1261f2710f1c64605e, 0x4045feef43), (0x1ef0e1261f307138878e323, 0x3e35eb2f46), (0xf787092f6938878e323, 0x20270128053f99eeef22761b935ba6c505faad64ea86b5), (0x1ef0e125ed2710f1c64605e, 0x4052014f66), (0x1ef0e1260e2f6938878e323, 0x3f99f8ef3b), (0x1ef0e126e4307138878e323, 0xff8), (0x20f0f78709307138878e323, 0xff8), (0xc1c4e21e38c8c1b005e, 0x101980c405e02d01580a404601cfff719b6d1a06c51)] : List MemoNode).getD (i - 1760) (0, 0)
def nodes6_1792 (i : Nat) : MemoNode := ([(0x1c24c1c4e21e38c8c1b005e, 0x406a027002), (0x1ef0c1c4e21e38c8c1b005e, 0x406e021003), (0x1ef0e1260e2710f1c666323, 0xc60606), (0x1ef0e1260e2710f1c64630d, 0xee4541), (0x1ef0e1260e2710f7478e323, 0x1682a36), (0x1ef0e1260e2710f1c738323, 0x14d4a68), (0x1ef0e1260e281938878e323, 0x80ec071d88e4e6f3b6b05f62e5), (0x1ef0e1260e271124878e323, 0x405dd0ce0e682b14c5f62e5), (0xf7870931c138878e323, 0x203d01a7fd3f75f2af23762b93dba8d055e12d08ee6730), (0x1ef0e126382710f1c6460d8, 0x4061ff4f45), (0x1ef0e12638307138878e323, 0x3f75f7af3f), (0xf787092e0938878e323, 0x203f01b805bf35f3af247633941baac5358ba9a4c6257e), (0x1ef0e125c12710f1c6460d8, 0x4066016f70), (0x1ef0e1260e2e0938878e323, 0x3e75ed8f6b)] : List MemoNode).getD (i - 1792) (0, 0)
def nodes6 : Look MemoNode := (cutAt 896 (cutAt 448 (cutAt 224 (cutAt 96 (cutAt 32 nodes6_0 (cutAt 64 nodes6_32 nodes6_64)) (cutAt 160 (cutAt 128 nodes6_96 nodes6_128) (cutAt 192 nodes6_160 nodes6_192))) (cutAt 320 (cutAt 256 nodes6_224 (cutAt 288 nodes6_256 nodes6_288)) (cutAt 384 (cutAt 352 nodes6_320 nodes6_352) (cutAt 416 nodes6_384 nodes6_416)))) (cutAt 672 (cutAt 544 (cutAt 480 nodes6_448 (cutAt 512 nodes6_480 nodes6_512)) (cutAt 608 (cutAt 576 nodes6_544 nodes6_576) (cutAt 640 nodes6_608 nodes6_640))) (cutAt 768 (cutAt 704 nodes6_672 (cutAt 736 nodes6_704 nodes6_736)) (cutAt 832 (cutAt 800 nodes6_768 nodes6_800) (cutAt 864 nodes6_832 nodes6_864))))) (cutAt 1344 (cutAt 1120 (cutAt 992 (cutAt 928 nodes6_896 (cutAt 960 nodes6_928 nodes6_960)) (cutAt 1056 (cutAt 1024 nodes6_992 nodes6_1024) (cutAt 1088 nodes6_1056 nodes6_1088))) (cutAt 1216 (cutAt 1152 nodes6_1120 (cutAt 1184 nodes6_1152 nodes6_1184)) (cutAt 1280 (cutAt 1248 nodes6_1216 nodes6_1248) (cutAt 1312 nodes6_1280 nodes6_1312)))) (cutAt 1568 (cutAt 1440 (cutAt 1376 nodes6_1344 (cutAt 1408 nodes6_1376 nodes6_1408)) (cutAt 1504 (cutAt 1472 nodes6_1440 nodes6_1472) (cutAt 1536 nodes6_1504 nodes6_1536))) (cutAt 1696 (cutAt 1632 (cutAt 1600 nodes6_1568 nodes6_1600) (cutAt 1664 nodes6_1632 nodes6_1664)) (cutAt 1760 (cutAt 1728 nodes6_1696 nodes6_1728) (cutAt 1792 nodes6_1760 nodes6_1792))))))
def checkTier6 (i : Nat) := memoCheck restrictedTarget 6 edgeMask readWire nodes5 4127 (nodes6 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_0 : block checkTier6 0 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_24 : block checkTier6 24 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_48 : block checkTier6 48 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_72 : block checkTier6 72 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_96 : block checkTier6 96 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_120 : block checkTier6 120 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_144 : block checkTier6 144 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_168 : block checkTier6 168 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_192 : block checkTier6 192 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_216 : block checkTier6 216 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_240 : block checkTier6 240 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_264 : block checkTier6 264 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_288 : block checkTier6 288 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_312 : block checkTier6 312 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_336 : block checkTier6 336 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_360 : block checkTier6 360 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_384 : block checkTier6 384 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_408 : block checkTier6 408 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_432 : block checkTier6 432 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_456 : block checkTier6 456 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_480 : block checkTier6 480 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_504 : block checkTier6 504 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_528 : block checkTier6 528 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_552 : block checkTier6 552 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_576 : block checkTier6 576 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_600 : block checkTier6 600 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_624 : block checkTier6 624 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_648 : block checkTier6 648 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_672 : block checkTier6 672 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_696 : block checkTier6 696 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_720 : block checkTier6 720 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_744 : block checkTier6 744 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_768 : block checkTier6 768 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_792 : block checkTier6 792 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_816 : block checkTier6 816 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_840 : block checkTier6 840 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_864 : block checkTier6 864 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_888 : block checkTier6 888 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_912 : block checkTier6 912 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_936 : block checkTier6 936 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_960 : block checkTier6 960 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_984 : block checkTier6 984 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1008 : block checkTier6 1008 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1032 : block checkTier6 1032 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1056 : block checkTier6 1056 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1080 : block checkTier6 1080 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1104 : block checkTier6 1104 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1128 : block checkTier6 1128 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1152 : block checkTier6 1152 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1176 : block checkTier6 1176 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1200 : block checkTier6 1200 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1224 : block checkTier6 1224 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1248 : block checkTier6 1248 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1272 : block checkTier6 1272 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1296 : block checkTier6 1296 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1320 : block checkTier6 1320 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1344 : block checkTier6 1344 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1368 : block checkTier6 1368 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1392 : block checkTier6 1392 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1416 : block checkTier6 1416 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1440 : block checkTier6 1440 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1464 : block checkTier6 1464 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1488 : block checkTier6 1488 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1512 : block checkTier6 1512 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1536 : block checkTier6 1536 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1560 : block checkTier6 1560 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1584 : block checkTier6 1584 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1608 : block checkTier6 1608 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1632 : block checkTier6 1632 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1656 : block checkTier6 1656 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1680 : block checkTier6 1680 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1704 : block checkTier6 1704 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1728 : block checkTier6 1728 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1752 : block checkTier6 1752 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1776 : block checkTier6 1776 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6_1800 : block checkTier6 1800 6 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier6Checked : block checkTier6 0 1806 = true :=
  (@block_join checkTier6 0 912 894 (@block_join checkTier6 0 456 456 (@block_join checkTier6 0 216 240 (@block_join checkTier6 0 96 120 (@block_join checkTier6 0 48 48 (@block_join checkTier6 0 24 24 tier6_0 tier6_24) (@block_join checkTier6 48 24 24 tier6_48 tier6_72)) (@block_join checkTier6 96 48 72 (@block_join checkTier6 96 24 24 tier6_96 tier6_120) (@block_join checkTier6 144 24 48 tier6_144 (@block_join checkTier6 168 24 24 tier6_168 tier6_192)))) (@block_join checkTier6 216 120 120 (@block_join checkTier6 216 48 72 (@block_join checkTier6 216 24 24 tier6_216 tier6_240) (@block_join checkTier6 264 24 48 tier6_264 (@block_join checkTier6 288 24 24 tier6_288 tier6_312))) (@block_join checkTier6 336 48 72 (@block_join checkTier6 336 24 24 tier6_336 tier6_360) (@block_join checkTier6 384 24 48 tier6_384 (@block_join checkTier6 408 24 24 tier6_408 tier6_432))))) (@block_join checkTier6 456 216 240 (@block_join checkTier6 456 96 120 (@block_join checkTier6 456 48 48 (@block_join checkTier6 456 24 24 tier6_456 tier6_480) (@block_join checkTier6 504 24 24 tier6_504 tier6_528)) (@block_join checkTier6 552 48 72 (@block_join checkTier6 552 24 24 tier6_552 tier6_576) (@block_join checkTier6 600 24 48 tier6_600 (@block_join checkTier6 624 24 24 tier6_624 tier6_648)))) (@block_join checkTier6 672 120 120 (@block_join checkTier6 672 48 72 (@block_join checkTier6 672 24 24 tier6_672 tier6_696) (@block_join checkTier6 720 24 48 tier6_720 (@block_join checkTier6 744 24 24 tier6_744 tier6_768))) (@block_join checkTier6 792 48 72 (@block_join checkTier6 792 24 24 tier6_792 tier6_816) (@block_join checkTier6 840 24 48 tier6_840 (@block_join checkTier6 864 24 24 tier6_864 tier6_888)))))) (@block_join checkTier6 912 456 438 (@block_join checkTier6 912 216 240 (@block_join checkTier6 912 96 120 (@block_join checkTier6 912 48 48 (@block_join checkTier6 912 24 24 tier6_912 tier6_936) (@block_join checkTier6 960 24 24 tier6_960 tier6_984)) (@block_join checkTier6 1008 48 72 (@block_join checkTier6 1008 24 24 tier6_1008 tier6_1032) (@block_join checkTier6 1056 24 48 tier6_1056 (@block_join checkTier6 1080 24 24 tier6_1080 tier6_1104)))) (@block_join checkTier6 1128 120 120 (@block_join checkTier6 1128 48 72 (@block_join checkTier6 1128 24 24 tier6_1128 tier6_1152) (@block_join checkTier6 1176 24 48 tier6_1176 (@block_join checkTier6 1200 24 24 tier6_1200 tier6_1224))) (@block_join checkTier6 1248 48 72 (@block_join checkTier6 1248 24 24 tier6_1248 tier6_1272) (@block_join checkTier6 1296 24 48 tier6_1296 (@block_join checkTier6 1320 24 24 tier6_1320 tier6_1344))))) (@block_join checkTier6 1368 216 222 (@block_join checkTier6 1368 96 120 (@block_join checkTier6 1368 48 48 (@block_join checkTier6 1368 24 24 tier6_1368 tier6_1392) (@block_join checkTier6 1416 24 24 tier6_1416 tier6_1440)) (@block_join checkTier6 1464 48 72 (@block_join checkTier6 1464 24 24 tier6_1464 tier6_1488) (@block_join checkTier6 1512 24 48 tier6_1512 (@block_join checkTier6 1536 24 24 tier6_1536 tier6_1560)))) (@block_join checkTier6 1584 120 102 (@block_join checkTier6 1584 48 72 (@block_join checkTier6 1584 24 24 tier6_1584 tier6_1608) (@block_join checkTier6 1632 24 48 tier6_1632 (@block_join checkTier6 1656 24 24 tier6_1656 tier6_1680))) (@block_join checkTier6 1704 48 54 (@block_join checkTier6 1704 24 24 tier6_1704 tier6_1728) (@block_join checkTier6 1752 24 30 tier6_1752 (@block_join checkTier6 1776 24 6 tier6_1776 tier6_1800)))))))
lemma lowerTier6 (i : Nat) (hi : i < 1806) :
    Impossible restrictedTarget 6 ((memoState readWire (nodes6 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier5
    (block_at checkTier6 tier6Checked (Nat.zero_le _) (by simpa using hi))

def nodes7_0 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c6462d9, 0xdc06c03501a00cc06403101800bc05c02d01600ac054029014009c04c025012008c044021010007c03c01d00e006c03401900c005c02c01500a004c024011008003c01c00d006002c014009004001c00c005002000c004001), (0x1ef0e1260e27110e878e323, 0x5f02f01740b805b02d01640b005702b01540a805302901440a004f027013409804b02501240900470230114088043021010408003f01f00f407803b01d00e40700270130094008002), (0x1ef0e1260e2710f1c6461f2, 0x8204082000fe07e03e81f00f607a03c81e00ee07603a81d00e607203881c00de06e03681b00d606a03481a00ce06603281900c60620308180070001), (0x1ef0e1260e2710f1c646246, 0x26813209804b825812a0940498248122090047823811a08c0458228112088043821810a08404181d00e60720308180072003), (0x1ef0e1260e2710f1c6462ec, 0x1800bf05f02f41780bb05d02e41700b705b02d41680b305902c41600af05702b41580ab05502a41500a705302941480a3051028414009f04f027413809b0498188050005), (0x1ef0e1260e2c9938878e323, 0x3a01ce0e607283901c60e207083801be0de06e83701b60da06c83601ae0d606a83501a60d2068834019e0ce06683301960ca064832018e0c606283101860c206082bc15c0ad050027010a03d), (0x1ef0e1260e2710f1c646192, 0x8c045c22c11508a044c224111088043c21c10d086042c214109084041c20c105082040c20410108003fc1fc0fd07e03ec1f40f907c03dc1ec0f507a03cc1e40f107803bc1dc0ed07603ac1d40e9060826c0c8009), (0x1ef0e1260e2710f1c64625a, 0x12e09684b025612a09484a024e1260928490246122090848023e11e08e847023611a08c841c20c10507603a418409f04a020c082029), (0x1ef0e1260e2710f1c6462fe, 0x5542a81530a905442a014f0a7053429814b0a505242901470a305142881430a1050428013f09f04f427813b09d04e427013709b04d426813309904c426012f07682840cc00d), (0x1ef0e126b5307138878e323, 0x5fc2fc17d0be05ec2f41790bc05dc2ec1750ba05cc2e41710b805bc2dc16d0b605ac2d41690b4059c2cc1650b2058c2c41610b0057c2bc15d0ae056c2b41590ac055c2ac1490a4051c26c13008e8350112045), (0x1ef0e1260e2710f1c646105, 0x67033619a0cc866032e1960ca86503261920c8864031e18e0c6863031618a0c4862030e1860c286103061820c086002ac12f078828c0d0011), (0x1ef0e1260e2710f1c646269, 0x6d03661b20d886c035e1ae0d686b03561aa0d486a034e1a60d286903461a20d0868033e19e0ce864031e18e0c286002ae13508d836010e049), (0x1ef0e1260e2710f1c64630c, 0x7643b01d70eb07543a81d30e907443a01cf0e707343981cb0e507243901c70e307143881c30e107043801bf0df06f43781bb0dd06e43701b70db06d430c13707a82940d4015), (0x1ef0f26709307138878e323, 0x8044001ff0ff07f43f81fb0fd07e43f01f70fb07d43e81f30f907c43e01ef0f707b43d81eb0f507a43d01e70f307943c81e30f107843c01df0ef07743b81db0ed07343981cb0e106d8346173090837011a04d), (0x1ef0e1260e2710f1c646088, 0x87043621a10c886042e21610a8850426212108884041e20e106883041620a104882040e20610288104062020ed06d431013b07c829c0d8019), (0x1ef0e1260e2710f1c64627a, 0x8c846223011788b845a22c11588a8452228113889844a224111888844222010f887843a21010788384122020ed870434217708f8380116051), (0x1ef0e1260e2710f1c646318, 0x9544a825312909444a024f127093449824b12509244902471230914488243121090448023f11f08f447823b11d08e447023711b08d4468233105070c31413f07e82a40dc01d), (0x209cf78709307138878e323, 0x9ec4f427913c09dc4ec27513a09cc4e427113809bc4dc26d13609ac4d4269134099c4cc265132098c4c4261130097c4bc25d12e096c4b425912c095c4ac249124091c48c23411287f434e17b0928390122055), (0x1ef0e1260e2710f1c64601f, 0xa505262921488a4051e28e1468a3051628a1448a2050e2861428a105062821408a004fe27e13e89f04ac233106071c31814308082ac0e0021), (0x1ef0e1260e2710f1c646284, 0xaa054e2a61528a905462a21508a8053e29e14e8a7053629a14c8a6052e29614a8a2050e28614289f04ae245111880434a17f09183a011e059), (0x1ef0e1260e2710f1c6bc323, 0x2c31610b045802bf15f0af45782bb15d0ae45702b715b0ad45682b31590ac45602af1570ab45582ab1550aa42100b004181d4054005), (0x1ef0e1260e2d7938878e323, 0x1790bc45e02ef1770bb45d82eb1750ba45d02e71730b945c82e31710b845c02df16f0b745b82db16d0b645b02d716b0b545a82d31690b445a02cf1670b345982cb1650b245902c71630b145882bd15e0aec55c2ac093830c0c803d), (0x1ef0e1260e2710f1c64619c, 0xc5c62c31518a0c4c6243111880c3c61c30d1860c2c6143091840c1c60c3051820c0c6043011800bfc5fc2fd17e0bec5f42f917c0bdc5ec2f517a0bcc5942ab08482c410a009), (0x1ef0e1260e2710f1c6461fd, 0x6683331990cc466032f1970cb465832b1950ca46503271930c946483231910c8464031f18f0c7463831b18d0c646303111880c3c5ec2f51658ab42500c403b018808202b), (0x1ef0e1260e2710f1c6f6323, 0x3511a80d3c69c34d1a60d2c6943491a40d1c68c3451a20d0c6843411a00cfc67c33d19e0cec67433919c0cdc66c33517b8abc32214a04381dc05800d), (0x1ef0e126c8307138878e323, 0xda46d03671b30d946c83631b10d846c035f1af0d746b835b1ad0d646b03571ab0d546a83531a90d1c68c34519e0ce06382de0d485600d0045), (0x1ef0e1260e2710f1c64610f, 0xe4071e38e1c68e3071638a1c48e2070e3861c28e107063821c08e006fe37e1be8df06f637a1bc8de06ee3761ba8dd06e63721b88dc06de36e1b68db06d636a1aa0cdc5f62b10c9052c112011), (0x1ef0e1260e2710f1c64620a, 0x3ae1d68eb07563aa1d48ea074e3a61d28e907463a21d08e8073e39e1ce8e7073639a1cc8e6072e3961ca8e507263921c88e1870a3841b98db06aa33b18d0b8835415903c019809202d), (0x1ef0e1260e2710f1c736323, 0x3c91e40f1c78c3c51e20f0c7843c11e00efc77c3bd1de0eec7743b91dc0edc76c3b51da0ecc7643b11d80ebc6e833d17f8acc4221ce04581e405c015), (0x1ef0f42709307138878e323, 0xf7c7bc3dd1ee0f6c7b43d91ec0f5c7ac3d51ea0f4c7a43d11e80f3c79c3cd1e60f2c7943bf1df0ef47703b21cc8d8c6402e611387700d804d), (0x1ef0e1260e2710f1c646090, 0x101080640220090007fe3fe1fe8ff07f63fa1fc8fe07ee3f61fa8fd07e63f21f88fc07de3ee1f68fb07d63ea1f48fa07ce3e61f28f907c63e21f08f807983b11bc0cfc6062b5109073c11a019), (0x1ef0e1260e2710f1c646215, 0x42020f907883a41c20d906883241820b905882a4142099048822410207903881a40c2059028812408203901880a3fa1fc8fe07de3e21e68edc72a36518f0ba84501dd03d01a80a202f)] : List MemoNode).getD (i - 0) (0, 0)
def nodes7_32 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c766323, 0x43921c10dc86c43521a10cc86443121810bc85c42d21610ac854429214109c84c425212108c8444211f80ee46f83411838adc51224a04781ec06001d), (0x20c0f78709307138878e323, 0x113489844b22511248904472231114888443221110488043f21f10f487843b21d10bc85c42d21610908263dd1d08d9c6482ee14e89600e0055), (0x1ef0e1260e2710f1c646025, 0x11c08de46e23691b08d646a23491a08ce46623291908c646223091808be45e22e91708b645a22c91608ae45622a91508a6452228914089e44e21e108c7e83bb1c00d0c6162b9145092c122021), (0x1ef0e1260e2710f1c64621e, 0x48a244922090e486242921090648224092008fe47e23e91f08f647a23c91e08ee47623a91d08e647223891988ca464231914087a42b2078f7c73a3691910bc853c25903e01b80b2031), (0xf78709271113878e323, 0x12b49584ab25512a49504a725312949484a3251128494049f24f127493849b24d126493049724b1254928493249124492048f247123491848b240919c87c43020b8fec79c3c01938c986242cd1660af853e28b13009304522130f2074025210b085032c1660b204a81f40b4032), (0x1ef0e1260e271113878e323, 0x4cc26593289924c8263931898a4c426193089824c025f92f897a4bc25d92e89724b825b92d896a4b425992c89624b025792b892a4931d28e1c6ac3481940c6859c2af0d5864c2c014c08d84301680a1), (0x1ef0e126d8307138878e323, 0x27313949c84e327113849c04df26f13749b84db26d13649b04d726b13549a84d326913449a04cf26713349804bf25f12d496649417d8b781e20d4), (0xf787092710f1c646129, 0x141ca0c505282140ca0450128013fc9fc4fd27e13ec9f44f927c13dc9ec4f527a13cc9e44f127813bc9dc4ed27613ac9d44e9274139c92a49324111a087e43120c0ff079e3c11948c4c59e2bf1500a304c224d11508503ca1d109504341980b504b01f80b6033), (0x1ef0e1260e2710f1c646129, 0x5242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a1250826892c892a4931d30e206ae34918e0ac43581940b0853423a0a3), (0x1ef0e1260e2710f1c6461ac, 0x29e14eca7453929c14dca6c53529a14cca6453129814bca5c52d29614aca54529294149ca4c52528c145ca2c50d28613bc9a44b41950bdc5c42d008703b41b00b6), (0xf7860e271123878e323, 0x1564ab05572ab1554aa85532a91544aa054f2a71534a9854b2a51524a905472a31514a885432a11504a8053f29f14f4a7251927c134c98249e24191a48804321d38e246b434a1960cac6282d21688b0054228d131093835a1950b4053825611008783341700b704b81fc0b8034), (0x1ef0e1260e271123878e323, 0x5742b995c8ae25702b795b8ada56c2b595a8ad25682b39598aca5642b19588ac25602af9578aba55c2ad9568a8e54528713e496c49f20c8ff47a03c21968c785a62b311588543cc1d208f84441720a5), (0x1ef0f54709307138878e323, 0x2c51624b105872c31614b085832c11604b0057f2bf15f4af857b2bd15e4af05772bb15d4ad45692b4158cabe54629693e89b44a01818b981f20dc), (0xf7860e2710f1c6460a7, 0x1694b485a32d11684b4059f2cf1674b3859b2cd1664b305972cb1654b285932c91644b2058f2c71634b1858b2a39514a7451a27d93509844a124211a88824331d40e286b634b1970c545a82c11510a384c624f0d706582d214f096044819c0ba04c02000ba035), (0x1ef0e1260e2710f1c6460a7, 0x5be2de96f0b765ba2dc96e0b6e5b62da96d0b665b22d896c0b5e5ae2d696b0b565aa2d496a0b4e5a62bc9578a8e54528813f09704a220d0ff87a23c31900ad44582160f3874c2420a7), (0x1ef0e1260e2710f1c6461ba, 0x2e91744ba05cf2e71734b985cb2e51724b905c72e31714b885c32e11704b805bf2da16ccb645ad2d5164caf456229493f49bc4a31978bfc5d42d508983d41c00bb), (0xe1260e27112f478e323, 0x17a4bd05e72f31794bc85e32f11784bc05df2ef1774bb85db2ed1764bb05d72eb1754ba85d32e896d4b3857b2b59540a7651b27f13549864a420d8ffc7a83c41d48e2c6b834c1988cc062c2d716b0b0845a2170f7075035e1970b5054025a11508a033c17a0bc04c82040bc036), (0x1ef0e1260e27112f478e323, 0x6002ff97f8bfa5fc2fd97e8bf25f82fb97d8bea5f42f997c8be25f02f797b8bda5ec2f597a8bba5db2d71674ac855128913fc9744a524291ac8844341990c885b02b71518a3c4c8250091845817c0a9), (0x20d0f78709307138878e323, 0x3091844c2060f3071834c1860b3051824c106073031814c086033011804bf05f72fb17d4bde5dc2e69678b0c55229a94009c44a61858bb82020e4), (0xe1260e2710f1c646038, 0x189cc4c625312188cc44621310187cc3c61d30e186cc3461930c185cc2c61530a184cbba5db2e916d8b3e57c2b6154ca7851c28093589884a720e10007aa3c51d50e306ba34d1998c5c5b22c311708603de1d50d806602d6151097045c1a00bf04d02080be037), (0x1ef0e1260e2710f1c646038, 0x63c31d98e8c7263831b98d8c6a63431998c8c6263031798b8c5a62c31598a8c5262830297b8bba5db2d81680acc55428a14089784a824311b08864351920ae4548290132894424a0ab), (0x1ef0e1260e2710f1c6461c5, 0x326192cc94649324191cc8c645322190cc8464132018fcc7c63d31a18ccc64631316186cc0c5f42e49684b14555298940c9cc4a919a0c1c5e42da08c03f41d00c0), (0x1ef0e1260e2de938878e323, 0x661330197ccbc65d32e196ccb465932c195ccac65532a194cca4651328193cc9c64d3121798b6e56d294947498a4b620e8f587563951af0cf44321d60d086642a4137), (0x1ef0f6a709307138878e323, 0x67133819bccdc66d33619accd4669334199cccc665332198ccc465d32e196ccac654312979cb7056e28f14409b44c62008f1871a3781b18d3845e1f00d886202e616c), (0x1ef0e1260e2710f1c6460c7, 0x6883439a18d0a6843419a08d0268033f99f8cfa67c33d99e8cf267833b99d8cea67433999c8cd065331317a0b7256f296947c98e4b820f0f5c73238e1a78cfc4341d70d9068c2da13b), (0x1ef0e1260e2710f1c646152, 0x69a34c9a60d2e69634a9a50d266923489a40d1e68e3469a30d1668a3449a10d0668233c99e0cd265531397a4b7457029014389bc4c82010f1c7583741b28d7c4601f10cd06182ee153), (0x1ef0e1260e2f4938878e323, 0x6ab3551aa4d506a73531a94d486a33511a84d4069f34f1a74d3869b34299e8cd465731a97e4b4455629894849924ba243911875a39d1b00d045222520d2866c2a813f), (0x20e0f78709307138878e323, 0x6b735b1ad4d686b33591ac4d606af3571ab4d586a93541a9cd4c6a234b9a4ccde65e31b17e8b4655729114509c44ca23690d871e3801b38d4054a26c0d986302f616e), (0x1ef0e1260e2710f1c646050, 0x6ca3649b20d8e6c63629b10d866c23609b00d7e6be35e9af0d766ba35c9ae0d646a134c19f8cbe65931b97ecb4855829a948c9964bc244111c7423901a88d0c5242530da069c2de143), (0x1ef0e1260e2710f1c646163, 0x6d836b9b58daa6d43699b48da26d03679b38d9a6cc3659b20d8e6c63629af8d666a53479a18ce266b31c17f0b4a55929214489cc4cc23710dc75c37c1b48d8454c26d0ce06282fe155), (0x1ef0e126e4307138878e323, 0x6e73731b94dc86e33711b84dc06df36f1b74db86db36d1b64dae6b434c9a3ccd865731c97f4b925bb2b89590a084aa244912883e40f1ed0ee4526254111886c3b01c3), (0x20f0f78709307138878e323, 0x6f13781bbcddc6ed3761bacdd46e93741b9cdcc6e53721b88d926aa34399f8cde66031d17f8b785b02c315c8a0a4ab23790e08063f41ee8f2054e27411888303fa1f8)] : List MemoNode).getD (i - 32) (0, 0)
def nodes7_64 (i : Nat) : MemoNode := ([(0x1ef0e1260e2710f1c64605e, 0x7023809c00dfe6fe37e9bf0df66fa37c9be0dee6f637a9bd0de66f23781b84db06b53499a20cc265931d97fcb9a5bd2b99598a0c4ac245112c8264041e48eec52825511908943f21c7), (0x1ef0e1260e2710f1c6460d8, 0x70e3869c30e1670a3849c20e0e7063829c10e067023809c00dfe6fe3789b8cd946ab34d19e8ce266d31e1800b7c5ae2c515d0a0e4ad23810e48403f01ef8f6c55027510e08284021d9)] : List MemoNode).getD (i - 64) (0, 0)
def nodes7 : Look MemoNode := (cutAt 32 nodes7_0 (cutAt 64 nodes7_32 nodes7_64))
def checkTier7 (i : Nat) := memoCheck restrictedTarget 7 edgeMask readWire nodes6 1806 (nodes7 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier7_0 : block checkTier7 0 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier7_24 : block checkTier7 24 24 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier7_48 : block checkTier7 48 18 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier7Checked : block checkTier7 0 66 = true :=
  (@block_join checkTier7 0 24 42 tier7_0 (@block_join checkTier7 24 24 18 tier7_24 tier7_48))
lemma lowerTier7 (i : Nat) (hi : i < 66) :
    Impossible restrictedTarget 7 ((memoState readWire (nodes7 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier6
    (block_at checkTier7 tier7Checked (Nat.zero_le _) (by simpa using hi))

def nodes8_0 (i : Nat) : MemoNode := ([(0xf78709307138878e323, 0x8404102000fc07c03d01e00ec07403901c00dc06c03501a00cc06403101800bc05c02d01600ac054029014009c04c025012008c044021010007c03c01d00e006c03401900c005c02c01500a004c024011008003c01c00d006002c014009004001c00c005002000c004001)] : List MemoNode).getD (i - 0) (0, 0)
def nodes8 : Look MemoNode := nodes8_0
def checkTier8 (i : Nat) := memoCheck restrictedTarget 8 edgeMask readWire nodes7 66 (nodes8 i)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier8_0 : block checkTier8 0 1 = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma tier8Checked : block checkTier8 0 1 = true :=
  tier8_0
lemma lowerTier8 (i : Nat) (hi : i < 1) :
    Impossible restrictedTarget 8 ((memoState readWire (nodes8 i)).map Prod.fst).toFinset :=
  memoCheck_sound pairsOK maskOK (by decide) wireFaithful lowerTier7
    (block_at checkTier8 tier8Checked (Nat.zero_le _) (by simpa using hi))

lemma reduced_lower : Lower (varsOf 63) restrictedTarget 9 := by
  have rootEq : (memoState readWire (nodes8 0)).map Prod.fst = varsOf 63 := by decide +kernel
  have noRun : Impossible restrictedTarget 8 (varsOf 63).toFinset := rootEq ▸ lowerTier8 0 (by decide)
  have proper := checkProper_sound (w := restrictedTarget) (by decide)
  refine lower_of_impossible proper.1 proper.2.1 proper.2.2 (checkRoots_sound (by decide)) ?_ noRun
  intro a ha
  have tested : (varsOf 63).all (fun a =>
    ([(VAR 0, 3, 2), (VAR 1, 3, 1), (VAR 2, 13, 9), (VAR 3, 13, 5), (VAR 4, 21, 5), (VAR 5, 37, 5)] : List (Nat × Nat × Nat)).any (fun e => a == e.1 && checkEss1 restrictedTarget (varsOf 63) a e.2.1 e.2.2)) = true := by
    decide +kernel
  obtain ⟨⟨v, r, s⟩, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tested a ha)
  exact checkEss1_sound ((Bool.and_eq_true_iff.mp h).2)


-- Fix the essential last input to true.  Both halves of the reduced table
-- repeat its six-input rows, and the eliminated root becomes constant.
def pinLast (r : Row) : Row := ⟨64 + r.val % 64, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma full_lower : Lower (varsOf 127) targetWord 10 := by
  have hT := checkProper_sound (w := targetWord) (by decide)
  have hS := checkProper_sound (w := restrictedTarget) (by decide)
  have roots7 := checkRoots_sound (rs := varsOf 127) (by decide)
  have mappings : (varsOf 127).all (fun a => freeIn (varsOf 63) (renameW pinLast a)) = true := by
    decide +kernel
  have covered : ∀ a ∈ varsOf 127, Avail ((varsOf 63).map obs) (restrictW pinLast (obs a)) :=
    fun a ha => freeIn_sound (List.all_eq_true.mp mappings a ha)
  have necessary : ∀ a ∈ ({VAR 6} : Finset Nat), Essential targetWord (varsOf 127) a := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact checkEss1_sound (r := 62) (s := 126) (by decide)
  have constant : ∀ a ∈ ({VAR 6} : Finset Nat), Constant (restrictW pinLast (obs a)) := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    refine ⟨true, ?_⟩
    have h : ∀ r : Row, (restrictW pinLast (obs (VAR 6))) r = true := by decide +kernel
    exact funext h
  have exactTable : renameW pinLast targetWord = restrictedTarget := by decide +kernel
  have lo := lower_slice hT.1 hT.2.1 hT.2.2 roots7 hS.1 hS.2.1 hS.2.2 pinLast
    exactTable covered ({VAR 6} : Finset Nat) necessary constant 9 reduced_lower
  simpa using lo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma target_rows : ∀ r : Row, target (evalInput r) = targetWord.testBit r.val := by decide +kernel

lemma solve (s : Nat) (h : HasCircuitSize 7 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gs, o⟩, fan, size, spec⟩ := h
  have legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨kind, cap⟩ := fan g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using And.intro kind cap
  by_cases hasNot : ∃ g ∈ gs, g.op = .not
  · have notCost : gs.countP isBin < gs.length := by
      apply Nat.lt_of_le_of_ne List.countP_le_length
      intro eq
      obtain ⟨g, hg, hop⟩ := hasNot
      have bad := List.countP_eq_length.mp eq g hg
      simp [isBin, hop] at bad
    have proper := checkProper_sound (w := targetWord) (by decide)
    obtain ⟨k, S, hk, live, sub⟩ := sw_extract_full targetWord proper.1 proper.2.1 proper.2.2 gs o legal
      (fun r => (spec (evalInput r)).trans (target_rows r))
    have run := live_to_run live S.toList (Finset.nodup_toList S) (by simp)
    have supply : Supply ((varsOf 127).map obs) (S.toList.map obs) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, bank, reach, avail, cost⟩ := contraction (obs_not_const proper.1 proper.2.1 proper.2.2)
      run ((varsOf 127).map obs) (show Reach ((varsOf 127).map obs) 0 ((varsOf 127).map obs) from rfl) supply
    have low := full_lower q bank reach avail
    change gs.length ≤ s at size
    exact ⟨witness, witness_mono, by rw [witness_size]; omega, witness_eval⟩
  · refine ⟨⟨gs, o⟩, ?_, size, spec⟩
    intro g hg
    obtain ⟨kind, cap⟩ := legal g hg
    rcases kind with h | h | h
    · exact ⟨Or.inl h, cap⟩
    · exact ⟨Or.inr h, cap⟩
    · exact (hasNot ⟨g, hg, h⟩).elim

end PEqualNP.Outside.L_meta_114382

theorem PEqualNP.Outside.L_meta_114382 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 309256621701676426498476994630754281608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 309256621701676426498476994630754281608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_114382.solve
