import Mathlib
import PEqualNP.Defs
-- The generic lemmas below come from the merged file PEqualNP/Outside/V_meta_76609__k9.lean.
namespace PEqualNP.Outside.V_meta_109539__k11
open PEqualNP.CircuitLowerBounds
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
lemma lower_count {roots : List Nat} {T : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^128 ∧ a.testBit 0 = false)
    (singles : Finset Nat) (ess : ∀ a ∈ singles, Essential T roots a) :
    Lower roots T (singles.card - 1) := by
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
  have hsub : singles ⊆ S := fun a ha' => raw_required run roots a sub (ess a ha')
  have hle := (Finset.card_le_card hsub).trans (live_size run)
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
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 128, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL128 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
lemma swapRow_invol (i j : Nat) (hi : i < 7) (hj : j < 7) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) (hw : w < 2^128) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 7 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL128 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) : swapWord i j w < 2^128 := by
  have hi : i < 7 := by omega
  have h1 : (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^128 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^128 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^128 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) (hw : w < 2^128) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 7)
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^128) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^128 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^128) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^128) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^128 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^128 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 128
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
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
def subcube (z o : Nat) : Nat :=
  (List.range 128).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 128).foldr (fun r acc =>
    let fr := ((r &&& (127 ^^^ z)) ||| o) % 128
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 128
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma subcube_fixRow (z o : Nat) (hz : z < 128) (ho : o < 128) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 128 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (127 ^^^ z)) ||| o) < 128 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (127 ^^^ z)) < 128 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 7) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (127 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 7
    · have h7 : (127 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 128) && decide (s < 128) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, (h.1.1).1⟩, ⟨s, (h.1.1).2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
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
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
lemma carry_of {swaps roots1 T1 roots2 T2 L} (ok : carryOK swaps roots1 T1 roots2 T2 = true)
    (hL : Lower roots2 T2 L) : Lower roots1 T1 L := by
  simp only [carryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hsv, hT1⟩, hR1⟩, hT2⟩, heq⟩, hcov⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT1
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hT2
  have hR1' := checkRoots_sound hR1
  have heq' : renameW (permRow swaps) T1 = T2 := (permWord_eq_renameW swaps hsv T1 p1b).symm.trans heq
  have hcov' : ∀ a ∈ roots1, Avail (roots2.map obs) (restrictW (permRow swaps) (obs a)) := fun a ha =>
    freeIn_sound (permWord_eq_renameW swaps hsv a (hR1' a ha).1 ▸ hcov a ha)
  simpa using lower_slice p1a p1b p1c hR1' p2a p2b p2c (permRow swaps) heq' hcov' ∅ (by simp) (by simp) L hL
def countCheck (roots : List Nat) (T L : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    decide (essPairs.map Prod.fst).Nodup &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2) &&
    decide (L ≤ essPairs.length - 1)
lemma count_of {roots T L essPairs} (ok : countCheck roots T L essPairs = true) :
    Lower roots T L := by
  simp only [countCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hT, hR⟩, hnd⟩, hess⟩, hle⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hl := lower_count p1 p2 p3 hR' (essPairs.map Prod.fst).toFinset (fun a ha => by
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm))
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard] at hl
  exact fun p bank hr hav => hle.trans (hl p bank hr hav)
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL128))
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL128]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 128 r'.val |> fun e => by simpa [this] using e⟩
def sliceCheck (z o zDrop : Nat) (raw : List Nat) (T : Nat) (freeRoots : List Nat) (qRoots : List Nat) (qGoal : Nat)
    (qL : Nat) (lEss : List (Nat × Nat × Nat)) (sliceL : Nat) : Bool :=
  let G := fixWord z o T
  decide (z < 128) && decide (o < 128) && ((z &&& o) == 0) &&
    checkProper G && checkRoots freeRoots &&
    raw.all (fun a => freeIn freeRoots (fixWord z o a)) &&
    (if qGoal == 0 then
       decide (lEss.map Prod.fst).Nodup &&
       lEss.all (fun e => checkEss1 G freeRoots e.1 e.2.1 e.2.2) &&
       decide (sliceL ≤ lEss.length - 1)
     else
       liftCheck zDrop 0 freeRoots G qRoots qGoal lEss &&
       decide (sliceL ≤ qL + lEss.length))
lemma slice_of {z o zDrop raw T freeRoots qRoots qGoal qL lEss sliceL}
    (ok : sliceCheck z o zDrop raw T freeRoots qRoots qGoal qL lEss sliceL = true)
    (hPrior : qGoal ≠ 0 → Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) sliceL := by
  simp only [sliceCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hz, ho⟩, hzo⟩, hGp⟩, hFR⟩, hcov⟩, htail⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  have hFR' := checkRoots_sound hFR
  refine ⟨fixRow z o, freeRoots, subcube_fixRow z o hz ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW]
  by_cases hq : qGoal = 0
  · simp only [hq, ite_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htail
    have hl := lower_count g0 glt gb0 hFR' (lEss.map Prod.fst).toFinset (fun a ha => by
      obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact checkEss1_sound (htail.1.2 _ hm))
    have hcard : (lEss.map Prod.fst).toFinset.card = lEss.length := by
      rw [List.toFinset_card_of_nodup htail.1.1, List.length_map]
    rw [hcard] at hl
    exact fun p bank hr hav => htail.2.trans (hl p bank hr hav)
  · simp only [hq, ite_false, Bool.and_eq_true, decide_eq_true_eq] at htail
    have hl := lift_of htail.1 (hPrior hq)
    exact fun p bank hr hav => htail.2.trans (hl p bank hr hav)
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^128)
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
def evalInput (r : Row) : Fin 7 → Bool := fun i => r.val.testBit i.val
def packInput (x : Fin 7 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    have h6 := Bool.toNat_le (x 6); omega⟩
lemma evalInput_packInput (x : Fin 7 → Bool) : evalInput (packInput x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (j : Fin 7),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5, b6].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) i
  fin_cases i <;> simpa [evalInput, packInput] using hi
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
lemma replace_of_lower (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 127) T L)
    (wit : List Gate) (wo : Nat) (hwLen : wit.length ≤ L + 1)
    (hwMono : ∀ g ∈ wit, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (edgeFn : (Fin 7 → Bool) → Bool)
    (hEdgeT : ∀ r : Row, edgeFn (evalInput r) = T.testBit r.val)
    (hwEvalR : ∀ r : Row, Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput r)) = T.testBit r.val)
    (gates : List Gate) (o : Nat)
    (legal : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (spec : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = edgeFn x) :
    ∃ (gates' : List Gate) (o' : Nat),
      (∀ g ∈ gates', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = edgeFn x := by
  have hwEval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wit, wo⟩ (List.ofFn x) = edgeFn x := by
    intro x
    have hx := evalInput_packInput x
    rw [← hx]
    exact (hwEvalR (packInput x)).trans (hEdgeT (packInput x)).symm
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have hlt : gates.countP isBin < gates.length := by
      apply Nat.lt_of_le_of_ne List.countP_le_length
      intro eq
      obtain ⟨g, hg, hop⟩ := hn
      have bad := List.countP_eq_length.mp eq g hg
      simp [isBin, hop] at bad
    obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full T hT0 hTlt hTb0 gates o legal (fun r => (spec (evalInput r)).trans (hEdgeT r))
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    have hrun := live_to_run hlive S.toList hnd (by simp)
    have hsup : Supply ((varsOf 127).map obs) (S.toList.map obs) := fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 127).map obs)
        (show Reach ((varsOf 127).map obs) 0 ((varsOf 127).map obs) from rfl) hsup
    have hlo := hLow q next hq hav
    refine ⟨wit, wo, hwMono, by omega, hwEval⟩
  · refine ⟨gates, o, ?_, le_rfl, spec⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn ⟨g, hg, h⟩).elim
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 128) && decide (o < 128) && ((z &&& o) == 0) &&
    decide (zDead < 128) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 128) (hd : zDead < 128) (ho : o < 128)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 7) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
def evalInput6 (r : Row) : Fin 6 → Bool := fun i => r.val.testBit i.val
def packInput6 (x : Fin 6 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    omega⟩
lemma evalInput6_packInput6 (x : Fin 6 → Bool) : evalInput6 (packInput6 x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i
  fin_cases i <;> simpa [evalInput6, packInput6] using hi
lemma sum_eq_packInput6 (x : Fin 6 → Bool) :
    (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = (packInput6 x).val := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two, packInput6]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> decide
lemma testBit_rep64 (T6 : Nat) (hT6 : T6 < 2^64) (r : Row) :
    (T6 ||| (T6 <<< 64)).testBit r.val = T6.testBit (r.val % 64) := by
  have hr := r.isLt
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h64 : r.val < 64
  · have hn : ¬(64 ≤ r.val) := by omega
    rw [Nat.mod_eq_of_lt h64]
    simp [hn]
  · have hge : 64 ≤ r.val := by omega
    have hmod : r.val % 64 = r.val - 64 := by omega
    rw [hmod]
    have hhi : T6.testBit r.val = false → (T6.testBit r.val || (decide (64 ≤ r.val) && T6.testBit (r.val - 64))) = T6.testBit (r.val - 64) := by
      intro hf; simp [hf, hge]
    have hf : T6.testBit r.val = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hT6 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    exact hhi hf
lemma sw_extract_full_6 (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (evalInput6 r)) = T.testBit r.val) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ varsOf 63 := by
  let seeds : List SWire := (varsOf 63).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hall : (varsOf 63).all (fun a => decide (a < 2^128) && !a.testBit 0) = true := by decide +kernel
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
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (evalInput6 r) := by
    apply List.ext_getElem
    · simp only [seeds, List.length_map, List.length_ofFn]; decide
    · intro i hi1 hi2
      have hi6 : i < 6 := by simpa using hi2
      have hv : (varsOf 63)[i]? = some (VAR i) := by interval_cases i <;> decide
      simp only [List.getElem_map, List.getElem_ofFn, seeds, evalInput6, swRead, Bool.false_bne]
      have hget : (varsOf 63)[i]'(by simpa [seeds] using hi1) = VAR i := (List.getElem?_eq_some_iff.mp hv).2
      rw [hget]
      exact var_testBit ⟨i, by omega⟩ r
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
    · have h := hev ⟨r, hr⟩; simpa [swRead, hout0] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]; exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub
lemma table2_of_lower (T6 : Nat) (hT6lt : T6 < 2^64)
    (hT0 : (T6 ||| (T6 <<< 64)) ≠ 0) (hTlt : (T6 ||| (T6 <<< 64)) < 2^128) (hTb0 : (T6 ||| (T6 <<< 64)).testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 63) (T6 ||| (T6 <<< 64)) L)
    (wit : List Gate) (wo : Nat) (hwLen : wit.length ≤ L + 1)
    (hwMono : PEqualNP.MetaComplexity.Monotone2 ⟨wit, wo⟩)
    (hwEvalR : ∀ r : Row, Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput6 r)) = (T6 ||| (T6 <<< 64)).testBit r.val)
    (s : ℕ)
    (hcs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  let T := T6 ||| (T6 <<< 64)
  obtain ⟨C, hfan, hsize, heval⟩ := hcs
  have hlegal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have ⟨hm, hl⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact ⟨hm, hl⟩
  by_cases hn : ∃ g ∈ C.gates, g.op = .not
  · have hlt : C.gates.countP isBin < C.gates.length := by
      apply Nat.lt_of_le_of_ne List.countP_le_length
      intro eq
      obtain ⟨g, hg, hop⟩ := hn
      have bad := List.countP_eq_length.mp eq g hg
      simp [isBin, hop] at bad
    have heR : ∀ r : Row, Circuit.eval ⟨C.gates, C.output⟩ (List.ofFn (evalInput6 r)) = T.testBit r.val := by
      intro r
      have h1 := heval (evalInput6 r)
      have hsum : (∑ i : Fin 6, if evalInput6 r i then 2 ^ (i : ℕ) else 0) = r.val % 64 := by
        rw [sum_eq_packInput6]
        have h : ∀ j : Row, (packInput6 (evalInput6 j)).val = j.val % 64 := by decide +kernel
        exact h r
      dsimp only at h1
      rw [hsum] at h1
      exact h1.trans (testBit_rep64 T6 hT6lt r).symm
    obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full_6 T hT0 hTlt hTb0 C.gates C.output hlegal heR
    have hrun := live_to_run hlive S.toList (Finset.nodup_toList S) (by simp)
    have hsup : Supply ((varsOf 63).map obs) (S.toList.map obs) := fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 63).map obs)
        (show Reach ((varsOf 63).map obs) 0 ((varsOf 63).map obs) from rfl) hsup
    have hlo := hLow q next hq hav
    have hwEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wit, wo⟩ (List.ofFn x) = Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
      intro x
      rw [← evalInput6_packInput6 x, hwEvalR (packInput6 x), testBit_rep64 T6 hT6lt (packInput6 x)]
      rw [evalInput6_packInput6 x, sum_eq_packInput6 x]
      have hlt64 : (packInput6 x).val < 64 := by
        have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
        have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
        simp only [packInput6]; omega
      rw [Nat.mod_eq_of_lt hlt64]
    have hcsz : C.size = C.gates.length := rfl
    refine ⟨⟨wit, wo⟩, hwMono, ?_, hwEval⟩
    change wit.length ≤ s
    omega
  · refine ⟨C, ?_, hsize, heval⟩
    intro g hg
    have ⟨hm, hl⟩ := hlegal g hg
    refine ⟨?_, hl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hm with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn ⟨g, hg, h⟩).elim
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL128 ^^^ VAR i else if o.testBit i then VAR i else ALL128
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 7) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL128.testBit r.val = true := by
    simp only [ALL128]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 128 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 128) (ho : o < 128) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 7) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 7, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 7
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 7
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 128 ≤ r := by omega
      have ha : ALL128 < 2^128 := by decide
      have hv : VAR i < 2^128 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^128; decide
      have hlt_m : fastBitMask z o i < 2^128 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
lemma slice_fast_of {z o zDrop raw T freeRoots qRoots qGoal qL lEss sliceL}
    (ok : sliceCheck z o zDrop raw T freeRoots qRoots qGoal qL lEss sliceL = true)
    (hPrior : qGoal ≠ 0 → Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) sliceL := by
  have ok2 := ok
  simp only [sliceCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ((ok2.1.1).1.1).1.1 ((ok2.1.1).1.1).1.2 ((ok2.1.1).1.1).2]
  exact slice_of ok hPrior
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o (((ok2.1.1).1.1).1.1).1.1 (((ok2.1.1).1.1).1.1).1.2 (((ok2.1.1).1.1).1.1).2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^128)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^128)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^128 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 128
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^128 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^128) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^128)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^128 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^128) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact (ht.1.1).1 | exact ht.1.2 | exact (ht.1.1).2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^128)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^128 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp
lemma lower_weaken {roots : List Nat} {T a b : Nat} (hab : a ≤ b) (h : Lower roots T b) : Lower roots T a :=
  fun p bank hr ha => le_trans hab (h p bank hr ha)
def G_0 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def R_0 : List Nat := varsOf 7
def pos_0 : List Nat := [5,6,3,3,6,5]
def neg_0 : List Nat := [4,4,1,2,2,1]
def fmask_0 : Nat := fullMask 6
def base_0 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2d,0x24),(0xcccccccccccccccccccccccccccccccc,0x1e,0x18),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33,0x3)]
def steps_0 : List (Nat × Nat × Nat) := []
def W_0 : BT Decor := buildWiresBT 2 base_0 steps_0
def autosL_0 : List (List (Nat × Nat)) := []
def autos_0 : BT (List (Nat × Nat)) := btOfList 1 autosL_0
def slicesL_0 : List (Option (Nat × Nat)) := []
def slices_0 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_0
def ps_0 : List PoolSpec := []
def P_0 : BT (Option BoundPool) := buildPoolsBT 1 W_0 R_0 slices_0 ps_0
set_option maxRecDepth 500000 in
lemma gp_0 : goodPairs G_0 pos_0 neg_0 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_0_ok : ∀ x ∈ base_0, faithful pos_0 neg_0 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_0_ok : btAll (fun x => faithful pos_0 neg_0 x ∧ x.1 < 2^128) W_0 := buildWiresBT_faithful base_0_ok
set_option maxRecDepth 500000 in
lemma autos_0_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_0 = G_0) autos_0 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_0_ok : btAll (fun o => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) slices_0 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_0_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_0 G_0 c) P_0 := buildPoolsBT_sound slices_0_ok
def bk_0_init : BT (List (List Nat)) := BT.empty
lemma bk_0_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 (0 - 1) xs.toFinset) bk_0_init := trivial
def nodes_0_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_0_0 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_init 0 nodes_0_0 = true := by decide +kernel
def bk_0_0 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_0
set_option maxRecDepth 500000 in
lemma bk_0_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 0 xs.toFinset) bk_0_0 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_init_ok chk_0_0
def nodes_0_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_0_1 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_0 1 nodes_0_1 = true := by decide +kernel
def bk_0_1 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_1
set_option maxRecDepth 500000 in
lemma bk_0_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 1 xs.toFinset) bk_0_1 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_0_ok chk_0_1
def nodes_0_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_0_2 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_1 2 nodes_0_2 = true := by decide +kernel
def bk_0_2 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_2
set_option maxRecDepth 500000 in
lemma bk_0_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 2 xs.toFinset) bk_0_2 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_1_ok chk_0_2
def nodes_0_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_0_3 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_2 3 nodes_0_3 = true := by decide +kernel
def bk_0_3 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_3
set_option maxRecDepth 500000 in
lemma bk_0_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 3 xs.toFinset) bk_0_3 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_2_ok chk_0_3
set_option maxRecDepth 500000 in
lemma root_0_ok : forestRootCheck R_0 G_0 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_0_in : bucketContainsBT bk_0_3 R_0 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_0 : Lower R_0 G_0 4 := lower_of_forestBT root_0_ok bk_0_3_ok root_0_in
def G_1 : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def R_1 : List Nat := varsOf 15
lemma low_1_ok : liftCheck 0 8 R_1 G_1 R_0 G_0 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_1 : Lower R_1 G_1 5 := lift_of low_1_ok low_0
def G_2 : Nat := 0xe8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8
def R_2 : List Nat := varsOf 23
lemma low_2_ok : carryOK [(3,4),(0,1)] R_2 G_2 R_1 G_1 = true := by decide +kernel
lemma low_2 : Lower R_2 G_2 5 := carry_of low_2_ok low_1
def G_3 : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def R_3 : List Nat := varsOf 31
lemma low_3_ok : liftCheck 8 0 R_3 G_3 R_2 G_2 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_3 : Lower R_3 G_3 6 := lift_of low_3_ok low_2
def G_4 : Nat := 0xfcccfcc0fcccf0c0fcccfcc0fcccf0c0
def R_4 : List Nat := varsOf 62
lemma low_4_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_4 G_4 R_3 G_3 = true := by decide +kernel
lemma low_4 : Lower R_4 G_4 6 := carry_of low_4_ok low_3
def G_5 : Nat := 0xa888a880a888a080a888a880a888a080
def R_5 : List Nat := varsOf 63
lemma low_5_ok : liftCheck 0 1 R_5 G_5 R_4 G_4 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_5 : Lower R_5 G_5 7 := lift_of low_5_ok low_4
def G_6 : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def R_6 : List Nat := varsOf 15
def pos_6 : List Nat := [6,3,3,9,6,3,9,6,9,6]
def neg_6 : List Nat := [4,1,2,12,2,10,0,12,1,10]
def fmask_6 : Nat := fullMask 10
def base_6 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x16e,0x102),(0xcccccccccccccccccccccccccccccccc,0x2b7,0x234),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x291,0x89),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x148,0x2a8)]
def steps_6 : List (Nat × Nat × Nat) := []
def W_6 : BT Decor := buildWiresBT 2 base_6 steps_6
def autosL_6 : List (List (Nat × Nat)) := []
def autos_6 : BT (List (Nat × Nat)) := btOfList 1 autosL_6
def slicesL_6 : List (Option (Nat × Nat)) := []
def slices_6 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_6
def ps_6 : List PoolSpec := []
def P_6 : BT (Option BoundPool) := buildPoolsBT 1 W_6 R_6 slices_6 ps_6
set_option maxRecDepth 500000 in
lemma gp_6 : goodPairs G_6 pos_6 neg_6 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_6_ok : ∀ x ∈ base_6, faithful pos_6 neg_6 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_6_ok : btAll (fun x => faithful pos_6 neg_6 x ∧ x.1 < 2^128) W_6 := buildWiresBT_faithful base_6_ok
set_option maxRecDepth 500000 in
lemma autos_6_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_6 = G_6) autos_6 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_6_ok : btAll (fun o => ∀ p, o = some p → Slice R_6 G_6 p.1 p.2) slices_6 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_6 G_6 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_6_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_6 G_6 c) P_6 := buildPoolsBT_sound slices_6_ok
def bk_6_init : BT (List (List Nat)) := BT.empty
lemma bk_6_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_6 (0 - 1) xs.toFinset) bk_6_init := trivial
def nodes_6_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_6_0 : checkNodesBT W_6 G_6 fmask_6 P_6 autos_6 bk_6_init 0 nodes_6_0 = true := by decide +kernel
def bk_6_0 : BT (List (List Nat)) := buildBucketsBT W_6 nodes_6_0
set_option maxRecDepth 500000 in
lemma bk_6_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_6 0 xs.toFinset) bk_6_0 :=
  buildBucketsBT_sound (by decide) gp_6 W_6_ok P_6_ok autos_6_ok bk_6_init_ok chk_6_0
def nodes_6_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_6_1 : checkNodesBT W_6 G_6 fmask_6 P_6 autos_6 bk_6_0 1 nodes_6_1 = true := by decide +kernel
def bk_6_1 : BT (List (List Nat)) := buildBucketsBT W_6 nodes_6_1
set_option maxRecDepth 500000 in
lemma bk_6_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_6 1 xs.toFinset) bk_6_1 :=
  buildBucketsBT_sound (by decide) gp_6 W_6_ok P_6_ok autos_6_ok bk_6_0_ok chk_6_1
def nodes_6_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_6_2 : checkNodesBT W_6 G_6 fmask_6 P_6 autos_6 bk_6_1 2 nodes_6_2 = true := by decide +kernel
def bk_6_2 : BT (List (List Nat)) := buildBucketsBT W_6 nodes_6_2
set_option maxRecDepth 500000 in
lemma bk_6_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_6 2 xs.toFinset) bk_6_2 :=
  buildBucketsBT_sound (by decide) gp_6 W_6_ok P_6_ok autos_6_ok bk_6_1_ok chk_6_2
def nodes_6_3 : List NodeSpec := [([0,1,2,3],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_6_3 : checkNodesBT W_6 G_6 fmask_6 P_6 autos_6 bk_6_2 3 nodes_6_3 = true := by decide +kernel
def bk_6_3 : BT (List (List Nat)) := buildBucketsBT W_6 nodes_6_3
set_option maxRecDepth 500000 in
lemma bk_6_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_6 3 xs.toFinset) bk_6_3 :=
  buildBucketsBT_sound (by decide) gp_6 W_6_ok P_6_ok autos_6_ok bk_6_2_ok chk_6_3
set_option maxRecDepth 500000 in
lemma root_6_ok : forestRootCheck R_6 G_6 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,2,6),(VAR 3,1,9)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_6_in : bucketContainsBT bk_6_3 R_6 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_6 : Lower R_6 G_6 4 := lower_of_forestBT root_6_ok bk_6_3_ok root_6_in
def G_7 : Nat := 0xeac8eac0eac8eac0eac8eac0eac8eac0
def R_7 : List Nat := varsOf 31
lemma low_7_ok : liftCheck 0 16 R_7 G_7 R_6 G_6 [(VAR 4,3,19)] = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 5 := lift_of low_7_ok low_6
def G_8 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def R_8 : List Nat := varsOf 14
lemma low_8_ok : carryOK [(2,3),(1,2),(0,1)] R_8 G_8 R_0 G_0 = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 4 := carry_of low_8_ok low_0
def G_9 : Nat := 0xa880a880a880a880a880a880a880a880
def R_9 : List Nat := varsOf 15
lemma low_9_ok : liftCheck 0 1 R_9 G_9 R_8 G_8 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 5 := lift_of low_9_ok low_8
def G_10 : Nat := 0xee008800ee008800ee008800ee008800
def R_10 : List Nat := varsOf 27
lemma low_10_ok : carryOK [(3,4),(2,3),(0,3)] R_10 G_10 R_9 G_9 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 5 := carry_of low_10_ok low_9
def G_11 : Nat := 0xeee0e8e0eee0e8e0eee0e8e0eee0e8e0
def R_11 : List Nat := varsOf 31
lemma low_11_ok : liftCheck 4 0 R_11 G_11 R_10 G_10 [(VAR 2,1,5)] = true := by decide +kernel
lemma low_11 : Lower R_11 G_11 6 := lift_of low_11_ok low_10
def G_12 : Nat := 0xeaeae0e0eaeae0e0eaeae0e0eaeae0e0
def R_12 : List Nat := varsOf 23
lemma low_12_ok : carryOK [(3,4),(1,2)] R_12 G_12 R_6 G_6 = true := by decide +kernel
lemma low_12 : Lower R_12 G_12 4 := carry_of low_12_ok low_6
def G_13 : Nat := 0xeeeaece0eeeaece0eeeaece0eeeaece0
def R_13 : List Nat := varsOf 31
lemma low_13_ok : liftCheck 8 0 R_13 G_13 R_12 G_12 [(VAR 3,2,10)] = true := by decide +kernel
lemma low_13 : Lower R_13 G_13 5 := lift_of low_13_ok low_12
def G_14 : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def R_14 : List Nat := varsOf 15
lemma low_14_ok : liftCheck 8 0 R_14 G_14 R_0 G_0 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_14 : Lower R_14 G_14 5 := lift_of low_14_ok low_0
def G_15 : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88
def R_15 : List Nat := varsOf 11
lemma low_15_ok : carryOK [(2,3)] R_15 G_15 R_0 G_0 = true := by decide +kernel
lemma low_15 : Lower R_15 G_15 4 := carry_of low_15_ok low_0
def G_16 : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def R_16 : List Nat := varsOf 15
lemma low_16_ok : liftCheck 4 0 R_16 G_16 R_15 G_15 [(VAR 2,1,5)] = true := by decide +kernel
lemma low_16 : Lower R_16 G_16 5 := lift_of low_16_ok low_15
def G_17 : Nat := 0xfcccf0c0fcccf0c0fcccf0c0fcccf0c0
def R_17 : List Nat := varsOf 30
lemma low_17_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_17 G_17 R_6 G_6 = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 4 := carry_of low_17_ok low_6
def G_18 : Nat := 0xfaaafaa0faaafaa0faaafaa0faaafaa0
def R_18 : List Nat := varsOf 29
lemma low_18_ok : carryOK [(3,4),(2,3),(1,2)] R_18 G_18 R_14 G_14 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 5 := carry_of low_18_ok low_14
def G_19 : Nat := 0xeeeeaa88eeeeaa88eeeeaa88eeeeaa88
def R_19 : List Nat := varsOf 27
lemma low_19_ok : carryOK [(2,4)] R_19 G_19 R_14 G_14 = true := by decide +kernel
lemma low_19 : Lower R_19 G_19 5 := carry_of low_19_ok low_14
def G_20 : Nat := 0xeeeee8e8eeeee8e8eeeee8e8eeeee8e8
def R_20 : List Nat := varsOf 23
lemma low_20_ok : carryOK [(3,4)] R_20 G_20 R_16 G_16 = true := by decide +kernel
lemma low_20 : Lower R_20 G_20 5 := carry_of low_20_ok low_16
def G_21 : Nat := 0xfae8fae8fae8fae8fae8fae8fae8fae8
def R_21 : List Nat := varsOf 15
lemma low_21_ok : carryOK [(1,2)] R_21 G_21 R_16 G_16 = true := by decide +kernel
lemma low_21 : Lower R_21 G_21 5 := carry_of low_21_ok low_16
def G_22 : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def R_22 : List Nat := varsOf 31
def pos_22 : List Nat := [5,6,3,3,6,5,12,3,9,9,18,5,17,17,18,26,12,12,28,12,26,28]
def neg_22 : List Nat := [4,4,1,2,2,1,4,10,1,8,2,20,1,16,24,24,8,24,24,20,10,20]
def fmask_22 : Nat := fullMask 22
def base_22 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3bad,0x1124),(0xcccccccccccccccccccccccccccccccc,0x10c49e,0x100498),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2f0873,0x280843),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x3f8340,0x17c280),(0xffff0000ffff0000ffff0000ffff0000,0x34f400,0x2ee800)]
def steps_22 : List (Nat × Nat × Nat) := []
def W_22 : BT Decor := buildWiresBT 3 base_22 steps_22
def autosL_22 : List (List (Nat × Nat)) := []
def autos_22 : BT (List (Nat × Nat)) := btOfList 1 autosL_22
def slicesL_22 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,5),some (subcubeFast 4 0,5),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5)]
def slices_22 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_22
def ps_22 : List PoolSpec := [(1,[]),(2,[]),(0,[]),(3,[]),(4,[])]
def P_22 : BT (Option BoundPool) := buildPoolsBT 3 W_22 R_22 slices_22 ps_22
set_option maxRecDepth 500000 in
lemma gp_22 : goodPairs G_22 pos_22 neg_22 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_22_ok : ∀ x ∈ base_22, faithful pos_22 neg_22 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_22_ok : btAll (fun x => faithful pos_22 neg_22 x ∧ x.1 < 2^128) W_22 := buildWiresBT_faithful base_22_ok
set_option maxRecDepth 500000 in
lemma autos_22_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_22 = G_22) autos_22 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_22_0_ok : sliceDirectCheck 1 0 0 R_22 G_22 R_17 G_17 = true := by decide +kernel
lemma sl_22_0 : Slice R_22 G_22 (subcubeFast 1 0) 4 := slice_fast_direct sl_22_0_ok low_17
lemma sl_22_1_ok : sliceDirectCheck 2 0 0 R_22 G_22 R_18 G_18 = true := by decide +kernel
lemma sl_22_1 : Slice R_22 G_22 (subcubeFast 2 0) 5 := slice_fast_direct sl_22_1_ok low_18
lemma sl_22_2_ok : sliceDirectCheck 4 0 0 R_22 G_22 R_19 G_19 = true := by decide +kernel
lemma sl_22_2 : Slice R_22 G_22 (subcubeFast 4 0) 5 := slice_fast_direct sl_22_2_ok low_19
lemma sl_22_3_ok : sliceDirectCheck 8 0 0 R_22 G_22 R_20 G_20 = true := by decide +kernel
lemma sl_22_3 : Slice R_22 G_22 (subcubeFast 8 0) 5 := slice_fast_direct sl_22_3_ok low_20
lemma sl_22_4_ok : sliceDirectCheck 16 0 0 R_22 G_22 R_21 G_21 = true := by decide +kernel
lemma sl_22_4 : Slice R_22 G_22 (subcubeFast 16 0) 5 := slice_fast_direct sl_22_4_ok low_21
set_option maxRecDepth 500000 in
lemma slices_22_ok : btAll (fun o => ∀ p, o = some p → Slice R_22 G_22 p.1 p.2) slices_22 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_22 G_22 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_22_0) (forall_cons (fun _ h => by cases h; exact sl_22_1) (forall_cons (fun _ h => by cases h; exact sl_22_2) (forall_cons (fun _ h => by cases h; exact sl_22_3) (forall_cons (fun _ h => by cases h; exact sl_22_4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 500000 in
lemma P_22_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_22 G_22 c) P_22 := buildPoolsBT_sound slices_22_ok
def bk_22_init : BT (List (List Nat)) := BT.empty
lemma bk_22_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 (0 - 1) xs.toFinset) bk_22_init := trivial
def nodes_22_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_0 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_init 0 nodes_22_0 = true := by decide +kernel
def bk_22_0 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_0
set_option maxRecDepth 500000 in
lemma bk_22_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 0 xs.toFinset) bk_22_0 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_init_ok chk_22_0
def nodes_22_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_1 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_0 1 nodes_22_1 = true := by decide +kernel
def bk_22_1 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_1
set_option maxRecDepth 500000 in
lemma bk_22_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 1 xs.toFinset) bk_22_1 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_0_ok chk_22_1
def nodes_22_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_2 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_1 2 nodes_22_2 = true := by decide +kernel
def bk_22_2 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_2
set_option maxRecDepth 500000 in
lemma bk_22_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 2 xs.toFinset) bk_22_2 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_1_ok chk_22_2
def nodes_22_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_3 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_2 3 nodes_22_3 = true := by decide +kernel
def bk_22_3 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_3
set_option maxRecDepth 500000 in
lemma bk_22_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 3 xs.toFinset) bk_22_3 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_2_ok chk_22_3
def nodes_22_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_4 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_3 4 nodes_22_4 = true := by decide +kernel
def bk_22_4 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_4
set_option maxRecDepth 500000 in
lemma bk_22_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 4 xs.toFinset) bk_22_4 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_3_ok chk_22_4
def nodes_22_5 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_5 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_4 5 nodes_22_5 = true := by decide +kernel
def bk_22_5 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_5
set_option maxRecDepth 500000 in
lemma bk_22_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 5 xs.toFinset) bk_22_5 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_4_ok chk_22_5
def nodes_22_6 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_22_6 : checkNodesBT W_22 G_22 fmask_22 P_22 autos_22 bk_22_5 6 nodes_22_6 = true := by decide +kernel
def bk_22_6 : BT (List (List Nat)) := buildBucketsBT W_22 nodes_22_6
set_option maxRecDepth 500000 in
lemma bk_22_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_22 6 xs.toFinset) bk_22_6 :=
  buildBucketsBT_sound (by decide) gp_22 W_22_ok P_22_ok autos_22_ok bk_22_5_ok chk_22_6
set_option maxRecDepth 500000 in
lemma root_22_ok : forestRootCheck R_22 G_22 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_22_in : bucketContainsBT bk_22_6 R_22 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_22 : Lower R_22 G_22 7 := lower_of_forestBT root_22_ok bk_22_6_ok root_22_in
def G_23 : Nat := 0xfcccf0c0fcccf000fcccf0c0fcccf000
def R_23 : List Nat := varsOf 62
lemma low_23_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_23 G_23 R_7 G_7 = true := by decide +kernel
lemma low_23 : Lower R_23 G_23 5 := carry_of low_23_ok low_7
def G_24 : Nat := 0xfaaafaa0faaafa00faaafaa0faaafa00
def R_24 : List Nat := varsOf 61
lemma low_24_ok : carryOK [(4,5),(3,4),(1,3)] R_24 G_24 R_3 G_3 = true := by decide +kernel
lemma low_24 : Lower R_24 G_24 6 := carry_of low_24_ok low_3
def G_25 : Nat := 0xeeeeaa88eeeeaa00eeeeaa88eeeeaa00
def R_25 : List Nat := varsOf 59
lemma low_25_ok : carryOK [(4,5),(2,4),(1,4)] R_25 G_25 R_3 G_3 = true := by decide +kernel
lemma low_25 : Lower R_25 G_25 6 := carry_of low_25_ok low_3
def G_26 : Nat := 0xeeeee8e8eeee0000eeeee8e8eeee0000
def R_26 : List Nat := varsOf 55
lemma low_26_ok : carryOK [(3,5),(2,4)] R_26 G_26 R_11 G_11 = true := by decide +kernel
lemma low_26 : Lower R_26 G_26 6 := carry_of low_26_ok low_11
def G_27 : Nat := 0xeeee8888eeee0000eeee8888eeee0000
def R_27 : List Nat := varsOf 51
lemma low_27_ok : carryOK [(3,5),(2,4),(0,4)] R_27 G_27 R_1 G_1 = true := by decide +kernel
lemma low_27 : Lower R_27 G_27 5 := carry_of low_27_ok low_1
def G_28 : Nat := 0xfae8fae8fa00fa00fae8fae8fa00fa00
def R_28 : List Nat := varsOf 47
lemma low_28_ok : carryOK [(4,5),(3,5),(2,3),(1,2)] R_28 G_28 R_11 G_11 = true := by decide +kernel
lemma low_28 : Lower R_28 G_28 6 := carry_of low_28_ok low_11
def G_29 : Nat := 0xfaa0faa0fa00fa00faa0faa0fa00fa00
def R_29 : List Nat := varsOf 45
lemma low_29_ok : carryOK [(3,5),(2,3),(1,2),(0,3)] R_29 G_29 R_1 G_1 = true := by decide +kernel
lemma low_29 : Lower R_29 G_29 5 := carry_of low_29_ok low_1
def G_30 : Nat := 0xe8e8e8e800000000e8e8e8e800000000
def R_30 : List Nat := varsOf 39
lemma low_30_ok : carryOK [(3,5),(0,5)] R_30 G_30 R_9 G_9 = true := by decide +kernel
lemma low_30 : Lower R_30 G_30 5 := carry_of low_30_ok low_9
def G_31 : Nat := 0xfeeefa00feeefa00feeefa00feeefa00
def R_31 : List Nat := varsOf 31
lemma low_31_ok : carryOK [(3,4),(2,3),(1,4),(0,3)] R_31 G_31 R_13 G_13 = true := by decide +kernel
lemma low_31 : Lower R_31 G_31 5 := carry_of low_31_ok low_13
def G_32 : Nat := 0xfaaafa00faaafa00faaafa00faaafa00
def R_32 : List Nat := varsOf 29
lemma low_32_ok : carryOK [(3,4),(1,3)] R_32 G_32 R_6 G_6 = true := by decide +kernel
lemma low_32 : Lower R_32 G_32 4 := carry_of low_32_ok low_6
def G_33 : Nat := 0xeeee8888eeee8888eeee8888eeee8888
def R_33 : List Nat := varsOf 19
lemma low_33_ok : carryOK [(2,4)] R_33 G_33 R_0 G_0 = true := by decide +kernel
lemma low_33 : Lower R_33 G_33 4 := carry_of low_33_ok low_0
def G_34 : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0
def R_34 : List Nat := varsOf 13
lemma low_34_ok : carryOK [(2,3),(1,2)] R_34 G_34 R_0 G_0 = true := by decide +kernel
lemma low_34 : Lower R_34 G_34 4 := carry_of low_34_ok low_0
def G_35 : Nat := 0xfeeefae8feeefa00feeefae8feeefa00
def R_35 : List Nat := varsOf 63
def pos_35 : List Nat := [9,18,9,35,11,12,14,9,12,17,12,35,9,17,18,35,22,12,12,17,9,17,14,21,21,37,13,37,12,18,35,26,26,12,49,38,11,41,28,28,37,18,12,38,38,12,58,38,11,25,41,13,9,14,44,50,58]
def neg_35 : List Nat := [8,16,10,33,10,8,10,1,4,1,20,3,33,20,2,2,20,16,32,33,3,5,42,20,5,5,1,33,5,10,34,24,10,36,33,6,3,33,24,20,36,34,10,4,36,6,24,34,8,24,40,5,0,6,36,34,56]
def fmask_35 : Nat := fullMask 57
def base_35 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1f01344fb8ba9d,0x800341f381a88),(0xcccccccccccccccccccccccccccccccc,0x1a1da19e041c85a,0xa0a6196050c854),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x68bdca1fc70560,0x68398a13a12500),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x17f64f3945615f5,0x1074441a0400075),(0xffff0000ffff0000ffff0000ffff0000,0x18242c5a1a96202,0x10240c080832402),(0xffffffff00000000ffffffff00000000,0x1c4d92c4a008808,0x1c49326484c1008)]
def steps_35 : List (Nat × Nat × Nat) := [(1,0,1),(1,6,2),(2,7,3),(2,6,2),(1,6,3),(2,10,2),(2,10,4),(2,6,3),(2,6,4),(0,14,5),(3,3,5),(0,6,5),(1,17,3),(1,0,2),(1,1,2),(0,20,5),(2,0,2),(1,1,3),(2,0,1),(1,24,2),(1,24,3),(1,0,3),(2,27,1),(2,0,3),(1,29,1),(2,30,4),(2,20,0),(2,23,0)]
def W_35 : BT Decor := buildWiresBT 6 base_35 steps_35
def autosL_35 : List (List (Nat × Nat)) := [[],[(3,4),(1,2)]]
def autos_35 : BT (List (Nat × Nat)) := btOfList 1 autosL_35
def slicesL_35 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,5),some (subcubeFast 2 0,6),some (subcubeFast 4 0,6),some (subcubeFast 8 0,6),some (subcubeFast 12 0,5),some (subcubeFast 16 0,6),some (subcubeFast 18 0,5),some (subcubeFast 24 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,7),some (subcubeFast 1 32,4),some (subcubeFast 34 0,4),some (subcubeFast 2 32,5),some (subcubeFast 8 32,5),some (subcubeFast 12 32,4),some (subcubeFast 18 32,4)]
def slices_35 : BT (Option (Nat × Nat)) := btOfList 4 slicesL_35
def ps_35 : List PoolSpec := [(3,[]),(5,[]),(8,[]),(9,[]),(2,[]),(15,[]),(1,[]),(0,[]),(6,[]),(12,[]),(13,[]),(7,[]),(10,[]),(4,[]),(14,[]),(11,[])]
def P_35 : BT (Option BoundPool) := buildPoolsBT 4 W_35 R_35 slices_35 ps_35
set_option maxRecDepth 500000 in
lemma gp_35 : goodPairs G_35 pos_35 neg_35 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_35_ok : ∀ x ∈ base_35, faithful pos_35 neg_35 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_35_ok : btAll (fun x => faithful pos_35 neg_35 x ∧ x.1 < 2^128) W_35 := buildWiresBT_faithful base_35_ok
set_option maxRecDepth 500000 in
lemma autos_35_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_35 = G_35) autos_35 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_35_0_ok : sliceDirectCheck 1 0 0 R_35 G_35 R_23 G_23 = true := by decide +kernel
lemma sl_35_0 : Slice R_35 G_35 (subcubeFast 1 0) 5 := slice_fast_direct sl_35_0_ok low_23
lemma sl_35_1_ok : sliceDirectCheck 2 0 0 R_35 G_35 R_24 G_24 = true := by decide +kernel
lemma sl_35_1 : Slice R_35 G_35 (subcubeFast 2 0) 6 := slice_fast_direct sl_35_1_ok low_24
lemma sl_35_2_ok : sliceDirectCheck 4 0 0 R_35 G_35 R_25 G_25 = true := by decide +kernel
lemma sl_35_2 : Slice R_35 G_35 (subcubeFast 4 0) 6 := slice_fast_direct sl_35_2_ok low_25
lemma sl_35_3_ok : sliceDirectCheck 8 0 0 R_35 G_35 R_26 G_26 = true := by decide +kernel
lemma sl_35_3 : Slice R_35 G_35 (subcubeFast 8 0) 6 := slice_fast_direct sl_35_3_ok low_26
lemma sl_35_4_ok : sliceDirectCheck 12 0 0 R_35 G_35 R_27 G_27 = true := by decide +kernel
lemma sl_35_4 : Slice R_35 G_35 (subcubeFast 12 0) 5 := slice_fast_direct sl_35_4_ok low_27
lemma sl_35_5_ok : sliceDirectCheck 16 0 0 R_35 G_35 R_28 G_28 = true := by decide +kernel
lemma sl_35_5 : Slice R_35 G_35 (subcubeFast 16 0) 6 := slice_fast_direct sl_35_5_ok low_28
lemma sl_35_6_ok : sliceDirectCheck 18 0 0 R_35 G_35 R_29 G_29 = true := by decide +kernel
lemma sl_35_6 : Slice R_35 G_35 (subcubeFast 18 0) 5 := slice_fast_direct sl_35_6_ok low_29
lemma sl_35_7_ok : sliceDirectCheck 24 0 0 R_35 G_35 R_30 G_30 = true := by decide +kernel
lemma sl_35_7 : Slice R_35 G_35 (subcubeFast 24 0) 5 := slice_fast_direct sl_35_7_ok low_30
lemma sl_35_8_ok : sliceDirectCheck 32 0 0 R_35 G_35 R_31 G_31 = true := by decide +kernel
lemma sl_35_8 : Slice R_35 G_35 (subcubeFast 32 0) 5 := slice_fast_direct sl_35_8_ok low_31
lemma sl_35_9_ok : sliceDirectCheck 0 32 0 R_35 G_35 R_22 G_22 = true := by decide +kernel
lemma sl_35_9 : Slice R_35 G_35 (subcubeFast 0 32) 7 := slice_fast_direct sl_35_9_ok low_22
lemma sl_35_10_ok : sliceDirectCheck 1 32 0 R_35 G_35 R_17 G_17 = true := by decide +kernel
lemma sl_35_10 : Slice R_35 G_35 (subcubeFast 1 32) 4 := slice_fast_direct sl_35_10_ok low_17
lemma sl_35_11_ok : sliceDirectCheck 34 0 0 R_35 G_35 R_32 G_32 = true := by decide +kernel
lemma sl_35_11 : Slice R_35 G_35 (subcubeFast 34 0) 4 := slice_fast_direct sl_35_11_ok low_32
lemma sl_35_12_ok : sliceDirectCheck 2 32 0 R_35 G_35 R_18 G_18 = true := by decide +kernel
lemma sl_35_12 : Slice R_35 G_35 (subcubeFast 2 32) 5 := slice_fast_direct sl_35_12_ok low_18
lemma sl_35_13_ok : sliceDirectCheck 8 32 0 R_35 G_35 R_20 G_20 = true := by decide +kernel
lemma sl_35_13 : Slice R_35 G_35 (subcubeFast 8 32) 5 := slice_fast_direct sl_35_13_ok low_20
lemma sl_35_14_ok : sliceDirectCheck 12 32 0 R_35 G_35 R_33 G_33 = true := by decide +kernel
lemma sl_35_14 : Slice R_35 G_35 (subcubeFast 12 32) 4 := slice_fast_direct sl_35_14_ok low_33
lemma sl_35_15_ok : sliceDirectCheck 18 32 0 R_35 G_35 R_34 G_34 = true := by decide +kernel
lemma sl_35_15 : Slice R_35 G_35 (subcubeFast 18 32) 4 := slice_fast_direct sl_35_15_ok low_34
set_option maxRecDepth 500000 in
lemma slices_35_ok : btAll (fun o => ∀ p, o = some p → Slice R_35 G_35 p.1 p.2) slices_35 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_35 G_35 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_35_0) (forall_cons (fun _ h => by cases h; exact sl_35_1) (forall_cons (fun _ h => by cases h; exact sl_35_2) (forall_cons (fun _ h => by cases h; exact sl_35_3) (forall_cons (fun _ h => by cases h; exact sl_35_4) (forall_cons (fun _ h => by cases h; exact sl_35_5) (forall_cons (fun _ h => by cases h; exact sl_35_6) (forall_cons (fun _ h => by cases h; exact sl_35_7) (forall_cons (fun _ h => by cases h; exact sl_35_8) (forall_cons (fun _ h => by cases h; exact sl_35_9) (forall_cons (fun _ h => by cases h; exact sl_35_10) (forall_cons (fun _ h => by cases h; exact sl_35_11) (forall_cons (fun _ h => by cases h; exact sl_35_12) (forall_cons (fun _ h => by cases h; exact sl_35_13) (forall_cons (fun _ h => by cases h; exact sl_35_14) (forall_cons (fun _ h => by cases h; exact sl_35_15) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_35_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_35 G_35 c) P_35 := buildPoolsBT_sound slices_35_ok
def bk_35_init : BT (List (List Nat)) := BT.empty
lemma bk_35_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 (0 - 1) xs.toFinset) bk_35_init := trivial
def nodes_35_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_0 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_init 0 nodes_35_0 = true := by decide +kernel
def bk_35_0 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_0
set_option maxRecDepth 500000 in
lemma bk_35_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 0 xs.toFinset) bk_35_0 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_init_ok chk_35_0
def nodes_35_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_1 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_0 1 nodes_35_1 = true := by decide +kernel
def bk_35_1 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_1
set_option maxRecDepth 500000 in
lemma bk_35_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 1 xs.toFinset) bk_35_1 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_0_ok chk_35_1
def nodes_35_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_2 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_1 2 nodes_35_2 = true := by decide +kernel
def bk_35_2 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_2
set_option maxRecDepth 500000 in
lemma bk_35_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 2 xs.toFinset) bk_35_2 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_1_ok chk_35_2
def nodes_35_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_3 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_2 3 nodes_35_3 = true := by decide +kernel
def bk_35_3 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_3
set_option maxRecDepth 500000 in
lemma bk_35_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 3 xs.toFinset) bk_35_3 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_2_ok chk_35_3
def nodes_35_4 : List NodeSpec := [([21,19,6,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_4 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_3 4 nodes_35_4 = true := by decide +kernel
def bk_35_4 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_4
set_option maxRecDepth 500000 in
lemma bk_35_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 4 xs.toFinset) bk_35_4 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_3_ok chk_35_4
def nodes_35_5 : List NodeSpec := [([8,0,1,2,4,5],[],[]),([11,0,1,3,4,5],[],[]),([12,0,1,2,3,5],[],[]),([15,14,0,1,2,3],[],[]),([16,14,0,1,2,3],[],[]),([17,14,0,1,2,3],[],[]),([18,0,1,2,3,4],[],[]),([20,19,6,3,4,5],[],[0]),([21,6,0,2,3,4],[],[0]),([31,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_5 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_4 5 nodes_35_5 = true := by decide +kernel
def bk_35_5 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_5
set_option maxRecDepth 500000 in
lemma bk_35_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 5 xs.toFinset) bk_35_5 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_4_ok chk_35_5
def nodes_35_6 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3],[0,1]),([9,0,1,2,3,4,5],[],[]),([10,0,1,2,3,4,5],[4,1,2,3],[0]),([13,0,1,2,3,4,5],[2,3],[]),([14,0,1,2,3,5],[5],[0]),([14,6,0,1,2,3,5],[1,5],[0]),([17,0,1,2,3,4],[2,5],[0]),([17,6,0,1,2,3,4],[3,5],[0]),([19,6,1,2,3,4,5],[6],[0]),([22,6,1,2,3,4,5],[],[]),([20,6,0,2,3,4,5],[7],[0]),([23,6,0,2,3,4,5],[7,8,9],[]),([16,6,0,1,2,3,4],[2,10,11],[0]),([25,0,1,2,3,4,5],[],[]),([26,0,1,2,3,4,5],[],[]),([16,24,0,1,2,3,4],[],[]),([28,0,1,2,3,4,5],[],[]),([30,0,1,2,3,4,5],[1,2,3],[0]),([32,0,1,2,3,4,5],[],[]),([21,0,1,2,3,4],[14,5],[0,1]),([21,20,0,1,2,3,4],[3],[]),([33,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_6 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_5 6 nodes_35_6 = true := by decide +kernel
def bk_35_6 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_6
set_option maxRecDepth 500000 in
lemma bk_35_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 6 xs.toFinset) bk_35_6 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_5_ok chk_35_6
def nodes_35_7 : List NodeSpec := [([6,0,1,2,3,4,5],[6,8,1,3,9,7,4,0,2],[0]),([24,0,1,2,3,4,5],[7,8,6,4,0,3,2,12],[0,1]),([27,0,1,2,3,4,5],[0,11,13,6,4,7,1,2,3],[0]),([29,0,1,2,3,4,5],[7,13,11,6,3,2],[0]),([20,0,1,2,3,4,5],[4,13,8,6,3,7,0,1,2,9],[0,1]),([23,0,1,2,3,4,5],[0,8,13,6,7,4,1,2,3,9],[0]),([16,0,1,2,3,4],[10,11,2,13,15],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_7 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_6 7 nodes_35_7 = true := by decide +kernel
def bk_35_7 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_7
set_option maxRecDepth 500000 in
lemma bk_35_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 7 xs.toFinset) bk_35_7 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_6_ok chk_35_7
def nodes_35_8 : List NodeSpec := [([0,1,2,3,4,5],[3,6,4,0,1,8,13,11],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_8 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_7 8 nodes_35_8 = true := by decide +kernel
def bk_35_8 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_8
set_option maxRecDepth 500000 in
lemma bk_35_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 8 xs.toFinset) bk_35_8 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_7_ok chk_35_8
set_option maxRecDepth 500000 in
lemma root_35_ok : forestRootCheck R_35 G_35 [(VAR 0,8,9),(VAR 1,16,18),(VAR 2,8,12),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,3,35)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_35_in : bucketContainsBT bk_35_8 R_35 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_35 : Lower R_35 G_35 9 := lower_of_forestBT root_35_ok bk_35_8_ok root_35_in
def G_36 : Nat := 0xeeaacc88eeaacc00eeaacc88eeaacc00
def R_36 : List Nat := varsOf 59
lemma low_36_ok : carryOK [(4,5),(3,4),(2,3)] R_36 G_36 R_7 G_7 = true := by decide +kernel
lemma low_36 : Lower R_36 G_36 5 := carry_of low_36_ok low_7
def G_37 : Nat := 0xeaaac888eaaac000eaaac888eaaac000
def R_37 : List Nat := varsOf 63
lemma low_37_ok : liftCheck 0 4 R_37 G_37 R_36 G_36 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_37 : Lower R_37 G_37 6 := lift_of low_37_ok low_36
def G_38 : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def R_38 : List Nat := varsOf 15
lemma low_38_ok : carryOK [(1,2)] R_38 G_38 R_6 G_6 = true := by decide +kernel
lemma low_38 : Lower R_38 G_38 4 := carry_of low_38_ok low_6
def G_39 : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def R_39 : List Nat := varsOf 31
lemma low_39_ok : liftCheck 16 0 R_39 G_39 R_38 G_38 [(VAR 4,10,26)] = true := by decide +kernel
lemma low_39 : Lower R_39 G_39 5 := lift_of low_39_ok low_38
def G_40 : Nat := 0xeeaaee00eeaaee00eeaaee00eeaaee00
def R_40 : List Nat := varsOf 27
lemma low_40_ok : carryOK [(3,4),(2,3),(1,3)] R_40 G_40 R_6 G_6 = true := by decide +kernel
lemma low_40 : Lower R_40 G_40 4 := carry_of low_40_ok low_6
def G_41 : Nat := 0xeeeaeee0eeeaeee0eeeaeee0eeeaeee0
def R_41 : List Nat := varsOf 31
lemma low_41_ok : liftCheck 4 0 R_41 G_41 R_40 G_40 [(VAR 2,1,5)] = true := by decide +kernel
lemma low_41 : Lower R_41 G_41 5 := lift_of low_41_ok low_40
def G_42 : Nat := 0xeeaaee00eeaacc00eeaaee00eeaacc00
def R_42 : List Nat := varsOf 59
lemma low_42_ok : carryOK [(4,5),(3,4),(2,3),(1,3)] R_42 G_42 R_7 G_7 = true := by decide +kernel
lemma low_42 : Lower R_42 G_42 5 := carry_of low_42_ok low_7
def G_43 : Nat := 0xeee0eee0ece0ece0eee0eee0ece0ece0
def R_43 : List Nat := varsOf 47
lemma low_43_ok : carryOK [(4,5),(0,1)] R_43 G_43 R_39 G_39 = true := by decide +kernel
lemma low_43 : Lower R_43 G_43 5 := carry_of low_43_ok low_39
def G_44 : Nat := 0xeeeaeee0eeeaece0eeeaeee0eeeaece0
def R_44 : List Nat := varsOf 63
def pos_44 : List Nat := [5,6,10,11,19,6,5,10,5,11,13,17,41,17,49,6,5,5,41,37,41,6,19,22,38,13,6,22,37,10,25,26,49]
def neg_44 : List Nat := [4,4,9,9,18,2,1,2,12,3,12,1,9,33,0,36,9,33,1,36,33,20,3,20,36,9,18,18,33,18,9,18,33]
def fmask_44 : Nat := fullMask 33
def base_44 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1525f7f59,0x152573a4c),(0xcccccccccccccccccccccccccccccccc,0xade082be,0xac4002b0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1fab8563,0x1a88503),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xe214168c,0x4201150c),(0xffff0000ffff0000ffff0000ffff0000,0x1c8c06810,0xaca00010),(0xffffffff00000000ffffffff00000000,0x1111c5000,0x1111aa000)]
def steps_44 : List (Nat × Nat × Nat) := [(2,0,4)]
def W_44 : BT Decor := buildWiresBT 3 base_44 steps_44
def autosL_44 : List (List (Nat × Nat)) := [[]]
def autos_44 : BT (List (Nat × Nat)) := btOfList 1 autosL_44
def slicesL_44 : List (Option (Nat × Nat)) := [some (subcubeFast 4 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,5)]
def slices_44 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_44
def ps_44 : List PoolSpec := [(1,[]),(2,[]),(3,[]),(0,[])]
def P_44 : BT (Option BoundPool) := buildPoolsBT 2 W_44 R_44 slices_44 ps_44
set_option maxRecDepth 500000 in
lemma gp_44 : goodPairs G_44 pos_44 neg_44 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_44_ok : ∀ x ∈ base_44, faithful pos_44 neg_44 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_44_ok : btAll (fun x => faithful pos_44 neg_44 x ∧ x.1 < 2^128) W_44 := buildWiresBT_faithful base_44_ok
set_option maxRecDepth 500000 in
lemma autos_44_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_44 = G_44) autos_44 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_44_0_ok : sliceDirectCheck 4 0 0 R_44 G_44 R_42 G_42 = true := by decide +kernel
lemma sl_44_0 : Slice R_44 G_44 (subcubeFast 4 0) 5 := slice_fast_direct sl_44_0_ok low_42
lemma sl_44_1_ok : sliceDirectCheck 16 0 0 R_44 G_44 R_43 G_43 = true := by decide +kernel
lemma sl_44_1 : Slice R_44 G_44 (subcubeFast 16 0) 5 := slice_fast_direct sl_44_1_ok low_43
lemma sl_44_2_ok : sliceDirectCheck 32 0 0 R_44 G_44 R_13 G_13 = true := by decide +kernel
lemma sl_44_2 : Slice R_44 G_44 (subcubeFast 32 0) 5 := slice_fast_direct sl_44_2_ok low_13
lemma sl_44_3_ok : sliceDirectCheck 0 32 0 R_44 G_44 R_41 G_41 = true := by decide +kernel
lemma sl_44_3 : Slice R_44 G_44 (subcubeFast 0 32) 5 := slice_fast_direct sl_44_3_ok low_41
set_option maxRecDepth 500000 in
lemma slices_44_ok : btAll (fun o => ∀ p, o = some p → Slice R_44 G_44 p.1 p.2) slices_44 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_44 G_44 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_44_0) (forall_cons (fun _ h => by cases h; exact sl_44_1) (forall_cons (fun _ h => by cases h; exact sl_44_2) (forall_cons (fun _ h => by cases h; exact sl_44_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_44_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_44 G_44 c) P_44 := buildPoolsBT_sound slices_44_ok
def bk_44_init : BT (List (List Nat)) := BT.empty
lemma bk_44_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 (0 - 1) xs.toFinset) bk_44_init := trivial
def nodes_44_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_0 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_init 0 nodes_44_0 = true := by decide +kernel
def bk_44_0 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_0
set_option maxRecDepth 500000 in
lemma bk_44_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 0 xs.toFinset) bk_44_0 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_init_ok chk_44_0
def nodes_44_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_1 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_0 1 nodes_44_1 = true := by decide +kernel
def bk_44_1 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_1
set_option maxRecDepth 500000 in
lemma bk_44_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 1 xs.toFinset) bk_44_1 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_0_ok chk_44_1
def nodes_44_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_2 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_1 2 nodes_44_2 = true := by decide +kernel
def bk_44_2 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_2
set_option maxRecDepth 500000 in
lemma bk_44_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 2 xs.toFinset) bk_44_2 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_1_ok chk_44_2
def nodes_44_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_3 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_2 3 nodes_44_3 = true := by decide +kernel
def bk_44_3 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_3
set_option maxRecDepth 500000 in
lemma bk_44_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 3 xs.toFinset) bk_44_3 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_2_ok chk_44_3
def nodes_44_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_4 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_3 4 nodes_44_4 = true := by decide +kernel
def bk_44_4 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_4
set_option maxRecDepth 500000 in
lemma bk_44_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 4 xs.toFinset) bk_44_4 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_3_ok chk_44_4
def nodes_44_5 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_5 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_4 5 nodes_44_5 = true := by decide +kernel
def bk_44_5 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_5
set_option maxRecDepth 500000 in
lemma bk_44_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 5 xs.toFinset) bk_44_5 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_4_ok chk_44_5
def nodes_44_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_44_6 : checkNodesBT W_44 G_44 fmask_44 P_44 autos_44 bk_44_5 6 nodes_44_6 = true := by decide +kernel
def bk_44_6 : BT (List (List Nat)) := buildBucketsBT W_44 nodes_44_6
set_option maxRecDepth 500000 in
lemma bk_44_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_44 6 xs.toFinset) bk_44_6 :=
  buildBucketsBT_sound (by decide) gp_44 W_44_ok P_44_ok autos_44_ok bk_44_5_ok chk_44_6
set_option maxRecDepth 500000 in
lemma root_44_ok : forestRootCheck R_44 G_44 [(VAR 0,4,5),(VAR 1,4,6),(VAR 2,1,5),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,9,41)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_44_in : bucketContainsBT bk_44_6 R_44 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_44 : Lower R_44 G_44 7 := lower_of_forestBT root_44_ok bk_44_6_ok root_44_in
def G_45 : Nat := 0xeaeae8e8eaeae0e0eaeae8e8eaeae0e0
def R_45 : List Nat := varsOf 55
lemma low_45_ok : carryOK [(4,5),(3,4),(1,2)] R_45 G_45 R_3 G_3 = true := by decide +kernel
lemma low_45 : Lower R_45 G_45 6 := carry_of low_45_ok low_3
def G_46 : Nat := 0xeac8e8c8eac0e0c0eac8e8c8eac0e0c0
def R_46 : List Nat := varsOf 63
lemma low_46_ok : liftCheck 0 8 R_46 G_46 R_45 G_45 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_46 : Lower R_46 G_46 7 := lift_of low_46_ok low_45
def G_47 : Nat := 0xeeeaeee0eeeaccc0eeeaeee0eeeaccc0
def R_47 : List Nat := varsOf 63
lemma low_47_ok : liftCheck 4 0 R_47 G_47 R_42 G_42 [(VAR 2,2,6)] = true := by decide +kernel
lemma low_47 : Lower R_47 G_47 6 := lift_of low_47_ok low_42
def G_48 : Nat := 0xeeeeee00ee88ee00eeeeee00ee88ee00
def R_48 : List Nat := varsOf 59
lemma low_48_ok : carryOK [(4,5),(3,4),(2,3)] R_48 G_48 R_11 G_11 = true := by decide +kernel
lemma low_48 : Lower R_48 G_48 6 := carry_of low_48_ok low_11
def G_49 : Nat := 0xeaeaea00ea88ea00eaeaea00ea88ea00
def R_49 : List Nat := varsOf 63
lemma low_49_ok : liftCheck 0 4 R_49 G_49 R_48 G_48 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_49 : Lower R_49 G_49 7 := lift_of low_49_ok low_48
def G_50 : Nat := 0xe8a8c888e8a8c888e8a8c888e8a8c888
def R_50 : List Nat := varsOf 31
lemma low_50_ok : liftCheck 0 8 R_50 G_50 R_2 G_2 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_50 : Lower R_50 G_50 6 := lift_of low_50_ok low_2
def G_51 : Nat := 0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0
def R_51 : List Nat := varsOf 30
lemma low_51_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_51 G_51 R_1 G_1 = true := by decide +kernel
lemma low_51 : Lower R_51 G_51 5 := carry_of low_51_ok low_1
def G_52 : Nat := 0xa8808880a8808880a8808880a8808880
def R_52 : List Nat := varsOf 31
lemma low_52_ok : liftCheck 0 1 R_52 G_52 R_51 G_51 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_52 : Lower R_52 G_52 6 := lift_of low_52_ok low_51
def G_53 : Nat := 0xffccffc0ffc00000ffccffc0ffc00000
def R_53 : List Nat := varsOf 62
lemma low_53_ok : carryOK [(4,5),(3,5),(2,3),(1,5),(0,4)] R_53 G_53 R_11 G_11 = true := by decide +kernel
lemma low_53 : Lower R_53 G_53 6 := carry_of low_53_ok low_11
def G_54 : Nat := 0xfafafaf0faf00000fafafaf0faf00000
def R_54 : List Nat := varsOf 61
lemma low_54_ok : carryOK [(3,4),(1,5),(0,4)] R_54 G_54 R_11 G_11 = true := by decide +kernel
lemma low_54 : Lower R_54 G_54 6 := carry_of low_54_ok low_11
def G_55 : Nat := 0xaa88aa00aa000000aa88aa00aa000000
def R_55 : List Nat := varsOf 59
lemma low_55_ok : carryOK [(4,5),(3,5),(2,4),(1,3)] R_55 G_55 R_52 G_52 = true := by decide +kernel
lemma low_55 : Lower R_55 G_55 6 := carry_of low_55_ok low_52
def G_56 : Nat := 0xc8c8c0c0c0c00000c8c8c0c0c0c00000
def R_56 : List Nat := varsOf 55
lemma low_56_ok : carryOK [(3,5),(2,4),(1,2),(0,1)] R_56 G_56 R_52 G_52 = true := by decide +kernel
lemma low_56 : Lower R_56 G_56 6 := carry_of low_56_ok low_52
def G_57 : Nat := 0xeac8eac0eac00000eac8eac0eac00000
def R_57 : List Nat := varsOf 63
def pos_57 : List Nat := [22,25,22,23,27,22,22,23,29,51,25,22,41,23,38,39,51,22,27,30,25,38,41,22,29,30,38,41,51,51]
def neg_57 : List Nat := [20,24,21,21,26,18,19,19,28,50,17,6,40,7,6,7,49,28,19,28,9,36,9,26,21,26,34,33,19,35]
def fmask_57 : Nat := fullMask 30
def base_57 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3955b79a,0x3955a4cc),(0xcccccccccccccccccccccccccccccccc,0x36afeafd,0x3684eaf0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7aae9ed,0x12ae90d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xb5c1512,0x2da1112),(0xffff0000ffff0000ffff0000ffff0000,0x339f2fff,0x138f07ff),(0xffffffff00000000ffffffff00000000,0x3c61d200,0x2c211200)]
def steps_57 : List (Nat × Nat × Nat) := []
def W_57 : BT Decor := buildWiresBT 3 base_57 steps_57
def autosL_57 : List (List (Nat × Nat)) := []
def autos_57 : BT (List (Nat × Nat)) := btOfList 1 autosL_57
def slicesL_57 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,6),some (subcubeFast 0 2,6),some (subcubeFast 4 0,6),some (subcubeFast 8 0,6),some (subcubeFast 0 48,4)]
def slices_57 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_57
def ps_57 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def P_57 : BT (Option BoundPool) := buildPoolsBT 3 W_57 R_57 slices_57 ps_57
set_option maxRecDepth 500000 in
lemma gp_57 : goodPairs G_57 pos_57 neg_57 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_57_ok : ∀ x ∈ base_57, faithful pos_57 neg_57 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_57_ok : btAll (fun x => faithful pos_57 neg_57 x ∧ x.1 < 2^128) W_57 := buildWiresBT_faithful base_57_ok
set_option maxRecDepth 500000 in
lemma autos_57_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_57 = G_57) autos_57 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_57_0_ok : sliceDirectCheck 0 1 0 R_57 G_57 R_53 G_53 = true := by decide +kernel
lemma sl_57_0 : Slice R_57 G_57 (subcubeFast 0 1) 6 := slice_fast_direct sl_57_0_ok low_53
lemma sl_57_1_ok : sliceDirectCheck 0 2 0 R_57 G_57 R_54 G_54 = true := by decide +kernel
lemma sl_57_1 : Slice R_57 G_57 (subcubeFast 0 2) 6 := slice_fast_direct sl_57_1_ok low_54
lemma sl_57_2_ok : sliceDirectCheck 4 0 0 R_57 G_57 R_55 G_55 = true := by decide +kernel
lemma sl_57_2 : Slice R_57 G_57 (subcubeFast 4 0) 6 := slice_fast_direct sl_57_2_ok low_55
lemma sl_57_3_ok : sliceDirectCheck 8 0 0 R_57 G_57 R_56 G_56 = true := by decide +kernel
lemma sl_57_3 : Slice R_57 G_57 (subcubeFast 8 0) 6 := slice_fast_direct sl_57_3_ok low_56
lemma sl_57_4_ok : sliceDirectCheck 0 48 0 R_57 G_57 R_6 G_6 = true := by decide +kernel
lemma sl_57_4 : Slice R_57 G_57 (subcubeFast 0 48) 4 := slice_fast_direct sl_57_4_ok low_6
set_option maxRecDepth 500000 in
lemma slices_57_ok : btAll (fun o => ∀ p, o = some p → Slice R_57 G_57 p.1 p.2) slices_57 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_57 G_57 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_57_0) (forall_cons (fun _ h => by cases h; exact sl_57_1) (forall_cons (fun _ h => by cases h; exact sl_57_2) (forall_cons (fun _ h => by cases h; exact sl_57_3) (forall_cons (fun _ h => by cases h; exact sl_57_4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 500000 in
lemma P_57_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_57 G_57 c) P_57 := buildPoolsBT_sound slices_57_ok
def bk_57_init : BT (List (List Nat)) := BT.empty
lemma bk_57_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 (0 - 1) xs.toFinset) bk_57_init := trivial
def nodes_57_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_0 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_init 0 nodes_57_0 = true := by decide +kernel
def bk_57_0 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_0
set_option maxRecDepth 500000 in
lemma bk_57_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 0 xs.toFinset) bk_57_0 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_init_ok chk_57_0
def nodes_57_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_1 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_0 1 nodes_57_1 = true := by decide +kernel
def bk_57_1 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_1
set_option maxRecDepth 500000 in
lemma bk_57_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 1 xs.toFinset) bk_57_1 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_0_ok chk_57_1
def nodes_57_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_2 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_1 2 nodes_57_2 = true := by decide +kernel
def bk_57_2 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_2
set_option maxRecDepth 500000 in
lemma bk_57_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 2 xs.toFinset) bk_57_2 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_1_ok chk_57_2
def nodes_57_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_3 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_2 3 nodes_57_3 = true := by decide +kernel
def bk_57_3 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_3
set_option maxRecDepth 500000 in
lemma bk_57_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 3 xs.toFinset) bk_57_3 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_2_ok chk_57_3
def nodes_57_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_4 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_3 4 nodes_57_4 = true := by decide +kernel
def bk_57_4 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_4
set_option maxRecDepth 500000 in
lemma bk_57_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 4 xs.toFinset) bk_57_4 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_3_ok chk_57_4
def nodes_57_5 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_5 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_4 5 nodes_57_5 = true := by decide +kernel
def bk_57_5 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_5
set_option maxRecDepth 500000 in
lemma bk_57_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 5 xs.toFinset) bk_57_5 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_4_ok chk_57_5
def nodes_57_6 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_6 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_5 6 nodes_57_6 = true := by decide +kernel
def bk_57_6 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_6
set_option maxRecDepth 500000 in
lemma bk_57_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 6 xs.toFinset) bk_57_6 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_5_ok chk_57_6
def nodes_57_7 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_7 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_6 7 nodes_57_7 = true := by decide +kernel
def bk_57_7 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_7
set_option maxRecDepth 500000 in
lemma bk_57_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 7 xs.toFinset) bk_57_7 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_6_ok chk_57_7
set_option maxRecDepth 500000 in
lemma root_57_ok : forestRootCheck R_57 G_57 [(VAR 0,24,25),(VAR 1,20,22),(VAR 2,18,22),(VAR 3,17,25),(VAR 4,6,22),(VAR 5,6,38)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_57_in : bucketContainsBT bk_57_7 R_57 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_57 : Lower R_57 G_57 8 := lower_of_forestBT root_57_ok bk_57_7_ok root_57_in
def G_58 : Nat := 0xa888a080a888a080a888a080a888a080
def R_58 : List Nat := varsOf 31
lemma low_58_ok : liftCheck 0 1 R_58 G_58 R_17 G_17 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_58 : Lower R_58 G_58 5 := lift_of low_58_ok low_17
def G_59 : Nat := 0xfaaaf0a0faaaf0a0faaaf0a0faaaf0a0
def R_59 : List Nat := varsOf 29
lemma low_59_ok : carryOK [(3,4),(2,3),(1,2)] R_59 G_59 R_6 G_6 = true := by decide +kernel
lemma low_59 : Lower R_59 G_59 4 := carry_of low_59_ok low_6
def G_60 : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def R_60 : List Nat := varsOf 31
lemma low_60_ok : liftCheck 0 2 R_60 G_60 R_59 G_59 [(VAR 1,5,7)] = true := by decide +kernel
lemma low_60 : Lower R_60 G_60 5 := lift_of low_60_ok low_59
def G_61 : Nat := 0xfafafaf0fafaaa00fafafaf0fafaaa00
def R_61 : List Nat := varsOf 61
lemma low_61_ok : carryOK [(4,5),(3,5),(2,4),(1,2)] R_61 G_61 R_13 G_13 = true := by decide +kernel
lemma low_61 : Lower R_61 G_61 5 := carry_of low_61_ok low_13
def G_62 : Nat := 0xc8c8c0c0c8c80000c8c8c0c0c8c80000
def R_62 : List Nat := varsOf 55
lemma low_62_ok : carryOK [(4,5),(3,4),(2,4),(1,2),(0,1)] R_62 G_62 R_58 G_58 = true := by decide +kernel
lemma low_62 : Lower R_62 G_62 5 := carry_of low_62_ok low_58
def G_63 : Nat := 0xeac8aa00eac8aa00eac8aa00eac8aa00
def R_63 : List Nat := varsOf 31
lemma low_63_ok : carryOK [(3,4),(2,4)] R_63 G_63 R_60 G_60 = true := by decide +kernel
lemma low_63 : Lower R_63 G_63 5 := carry_of low_63_ok low_60
def G_64 : Nat := 0xeac8eac0eac8aa00eac8eac0eac8aa00
def R_64 : List Nat := varsOf 63
def pos_64 : List Nat := [9,22,9,19,11,22,9,39,13,19,9,19,9,39,9,22,38,38,19,41,9,11,30,9,13,30,30,25,46,41,51]
def neg_64 : List Nat := [8,20,10,17,10,18,12,35,12,18,1,3,17,7,33,6,6,36,35,40,3,3,28,5,5,26,14,17,14,33,35]
def fmask_64 : Nat := fullMask 31
def base_64 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x69bc7fdd,0x69b47c88),(0xcccccccccccccccccccccccccccccccc,0x5667aaba,0x5635aab4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1743a1a2,0x15c3a142),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x3ff85555,0x16480155),(0xffff0000ffff0000ffff0000ffff0000,0x4e448a2a,0xa40122a),(0xffffffff00000000ffffffff00000000,0x700b2080,0x600e4080)]
def steps_64 : List (Nat × Nat × Nat) := [(2,0,3)]
def W_64 : BT Decor := buildWiresBT 3 base_64 steps_64
def autosL_64 : List (List (Nat × Nat)) := [[]]
def autos_64 : BT (List (Nat × Nat)) := btOfList 1 autosL_64
def slicesL_64 : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 8 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,5)]
def slices_64 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_64
def ps_64 : List PoolSpec := [(0,[]),(2,[]),(3,[]),(1,[])]
def P_64 : BT (Option BoundPool) := buildPoolsBT 2 W_64 R_64 slices_64 ps_64
set_option maxRecDepth 500000 in
lemma gp_64 : goodPairs G_64 pos_64 neg_64 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_64_ok : ∀ x ∈ base_64, faithful pos_64 neg_64 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_64_ok : btAll (fun x => faithful pos_64 neg_64 x ∧ x.1 < 2^128) W_64 := buildWiresBT_faithful base_64_ok
set_option maxRecDepth 500000 in
lemma autos_64_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_64 = G_64) autos_64 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_64_0_ok : sliceDirectCheck 0 2 0 R_64 G_64 R_61 G_61 = true := by decide +kernel
lemma sl_64_0 : Slice R_64 G_64 (subcubeFast 0 2) 5 := slice_fast_direct sl_64_0_ok low_61
lemma sl_64_1_ok : sliceDirectCheck 8 0 0 R_64 G_64 R_62 G_62 = true := by decide +kernel
lemma sl_64_1 : Slice R_64 G_64 (subcubeFast 8 0) 5 := slice_fast_direct sl_64_1_ok low_62
lemma sl_64_2_ok : sliceDirectCheck 32 0 0 R_64 G_64 R_63 G_63 = true := by decide +kernel
lemma sl_64_2 : Slice R_64 G_64 (subcubeFast 32 0) 5 := slice_fast_direct sl_64_2_ok low_63
lemma sl_64_3_ok : sliceDirectCheck 0 32 0 R_64 G_64 R_7 G_7 = true := by decide +kernel
lemma sl_64_3 : Slice R_64 G_64 (subcubeFast 0 32) 5 := slice_fast_direct sl_64_3_ok low_7
set_option maxRecDepth 500000 in
lemma slices_64_ok : btAll (fun o => ∀ p, o = some p → Slice R_64 G_64 p.1 p.2) slices_64 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_64 G_64 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_64_0) (forall_cons (fun _ h => by cases h; exact sl_64_1) (forall_cons (fun _ h => by cases h; exact sl_64_2) (forall_cons (fun _ h => by cases h; exact sl_64_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_64_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_64 G_64 c) P_64 := buildPoolsBT_sound slices_64_ok
def bk_64_init : BT (List (List Nat)) := BT.empty
lemma bk_64_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 (0 - 1) xs.toFinset) bk_64_init := trivial
def nodes_64_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_0 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_init 0 nodes_64_0 = true := by decide +kernel
def bk_64_0 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_0
set_option maxRecDepth 500000 in
lemma bk_64_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 0 xs.toFinset) bk_64_0 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_init_ok chk_64_0
def nodes_64_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_1 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_0 1 nodes_64_1 = true := by decide +kernel
def bk_64_1 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_1
set_option maxRecDepth 500000 in
lemma bk_64_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 1 xs.toFinset) bk_64_1 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_0_ok chk_64_1
def nodes_64_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_2 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_1 2 nodes_64_2 = true := by decide +kernel
def bk_64_2 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_2
set_option maxRecDepth 500000 in
lemma bk_64_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 2 xs.toFinset) bk_64_2 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_1_ok chk_64_2
def nodes_64_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_3 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_2 3 nodes_64_3 = true := by decide +kernel
def bk_64_3 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_3
set_option maxRecDepth 500000 in
lemma bk_64_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 3 xs.toFinset) bk_64_3 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_2_ok chk_64_3
def nodes_64_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_4 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_3 4 nodes_64_4 = true := by decide +kernel
def bk_64_4 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_4
set_option maxRecDepth 500000 in
lemma bk_64_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 4 xs.toFinset) bk_64_4 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_3_ok chk_64_4
def nodes_64_5 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_5 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_4 5 nodes_64_5 = true := by decide +kernel
def bk_64_5 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_5
set_option maxRecDepth 500000 in
lemma bk_64_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 5 xs.toFinset) bk_64_5 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_4_ok chk_64_5
def nodes_64_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_64_6 : checkNodesBT W_64 G_64 fmask_64 P_64 autos_64 bk_64_5 6 nodes_64_6 = true := by decide +kernel
def bk_64_6 : BT (List (List Nat)) := buildBucketsBT W_64 nodes_64_6
set_option maxRecDepth 500000 in
lemma bk_64_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_64 6 xs.toFinset) bk_64_6 :=
  buildBucketsBT_sound (by decide) gp_64 W_64_ok P_64_ok autos_64_ok bk_64_5_ok chk_64_6
set_option maxRecDepth 500000 in
lemma root_64_ok : forestRootCheck R_64 G_64 [(VAR 0,8,9),(VAR 1,17,19),(VAR 2,18,22),(VAR 3,1,9),(VAR 4,3,19),(VAR 5,6,38)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_64_in : bucketContainsBT bk_64_6 R_64 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_64 : Lower R_64 G_64 7 := lower_of_forestBT root_64_ok bk_64_6_ok root_64_in
def G_65 : Nat := 0xfcccfcc0fcccfcc0fcccfcc0fcccfcc0
def R_65 : List Nat := varsOf 30
lemma low_65_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_65 G_65 R_14 G_14 = true := by decide +kernel
lemma low_65 : Lower R_65 G_65 5 := carry_of low_65_ok low_14
def G_66 : Nat := 0xa888a880a888a880a888a880a888a880
def R_66 : List Nat := varsOf 31
lemma low_66_ok : liftCheck 0 1 R_66 G_66 R_65 G_65 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_66 : Lower R_66 G_66 6 := lift_of low_66_ok low_65
def G_67 : Nat := 0xeeaacc88eeaacc88eeaacc88eeaacc88
def R_67 : List Nat := varsOf 27
lemma low_67_ok : carryOK [(3,4),(2,3)] R_67 G_67 R_6 G_6 = true := by decide +kernel
lemma low_67 : Lower R_67 G_67 4 := carry_of low_67_ok low_6
def G_68 : Nat := 0xeaaac888eaaac888eaaac888eaaac888
def R_68 : List Nat := varsOf 31
lemma low_68_ok : liftCheck 0 4 R_68 G_68 R_67 G_67 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_68 : Lower R_68 G_68 5 := lift_of low_68_ok low_67
def G_69 : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8
def R_69 : List Nat := varsOf 23
lemma low_69_ok : carryOK [(3,4)] R_69 G_69 R_14 G_14 = true := by decide +kernel
lemma low_69 : Lower R_69 G_69 5 := carry_of low_69_ok low_14
def G_70 : Nat := 0xeac8e8c8eac8e8c8eac8e8c8eac8e8c8
def R_70 : List Nat := varsOf 31
lemma low_70_ok : liftCheck 0 8 R_70 G_70 R_69 G_69 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_70 : Lower R_70 G_70 6 := lift_of low_70_ok low_69
def G_71 : Nat := 0xeeeeee88eeeeee88eeeeee88eeeeee88
def R_71 : List Nat := varsOf 27
lemma low_71_ok : carryOK [(3,4),(2,3)] R_71 G_71 R_16 G_16 = true := by decide +kernel
lemma low_71 : Lower R_71 G_71 5 := carry_of low_71_ok low_16
def G_72 : Nat := 0xeaeaea88eaeaea88eaeaea88eaeaea88
def R_72 : List Nat := varsOf 31
lemma low_72_ok : liftCheck 0 4 R_72 G_72 R_71 G_71 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_72 : Lower R_72 G_72 6 := lift_of low_72_ok low_71
def G_73 : Nat := 0xccc0c0c0ccc0c000ccc0c0c0ccc0c000
def R_73 : List Nat := varsOf 62
lemma low_73_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_73 G_73 R_66 G_66 = true := by decide +kernel
lemma low_73 : Lower R_73 G_73 6 := carry_of low_73_ok low_66
def G_74 : Nat := 0xfffafafafff0faa0fffafafafff0faa0
def R_74 : List Nat := varsOf 61
lemma low_74_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,2)] R_74 G_74 R_22 G_22 = true := by decide +kernel
lemma low_74 : Lower R_74 G_74 7 := carry_of low_74_ok low_22
def G_75 : Nat := 0xfff0f0f0fff0f000fff0f0f0fff0f000
def R_75 : List Nat := varsOf 60
lemma low_75_ok : carryOK [(3,5),(2,4),(1,3),(0,2)] R_75 G_75 R_14 G_14 = true := by decide +kernel
lemma low_75 : Lower R_75 G_75 5 := carry_of low_75_ok low_14
def G_76 : Nat := 0xeeaaaaaaee00aa00eeaaaaaaee00aa00
def R_76 : List Nat := varsOf 59
lemma low_76_ok : carryOK [(4,5),(3,4),(2,3),(1,3)] R_76 G_76 R_68 G_68 = true := by decide +kernel
lemma low_76 : Lower R_76 G_76 5 := carry_of low_76_ok low_68
def G_77 : Nat := 0xffaaaaaaff00aa00ffaaaaaaff00aa00
def R_77 : List Nat := varsOf 57
lemma low_77_ok : carryOK [(3,5),(2,4),(1,3)] R_77 G_77 R_6 G_6 = true := by decide +kernel
lemma low_77 : Lower R_77 G_77 4 := carry_of low_77_ok low_6
def G_78 : Nat := 0xeaeaeaeae0e0a0a0eaeaeaeae0e0a0a0
def R_78 : List Nat := varsOf 55
lemma low_78_ok : carryOK [(3,5),(2,5),(1,2),(0,2)] R_78 G_78 R_70 G_70 = true := by decide +kernel
lemma low_78 : Lower R_78 G_78 6 := carry_of low_78_ok low_70
def G_79 : Nat := 0xfafafafaf0f0a0a0fafafafaf0f0a0a0
def R_79 : List Nat := varsOf 53
lemma low_79_ok : carryOK [(3,4),(2,5),(1,2),(0,2)] R_79 G_79 R_14 G_14 = true := by decide +kernel
lemma low_79 : Lower R_79 G_79 5 := carry_of low_79_ok low_14
def G_80 : Nat := 0xeaeaeaeaeaa0eaa0eaeaeaeaeaa0eaa0
def R_80 : List Nat := varsOf 47
lemma low_80_ok : carryOK [(4,5),(1,2)] R_80 G_80 R_72 G_72 = true := by decide +kernel
lemma low_80 : Lower R_80 G_80 6 := carry_of low_80_ok low_72
def G_81 : Nat := 0xeeeaeeeaeee0eee0eeeaeeeaeee0eee0
def R_81 : List Nat := varsOf 47
lemma low_81_ok : carryOK [(4,5)] R_81 G_81 R_41 G_41 = true := by decide +kernel
lemma low_81 : Lower R_81 G_81 5 := carry_of low_81_ok low_41
def G_82 : Nat := 0xfafafafafaa0faa0fafafafafaa0faa0
def R_82 : List Nat := varsOf 45
lemma low_82_ok : carryOK [(3,5),(2,3),(1,2)] R_82 G_82 R_16 G_16 = true := by decide +kernel
lemma low_82 : Lower R_82 G_82 5 := carry_of low_82_ok low_16
def G_83 : Nat := 0xeeaaeeaaee00ee00eeaaeeaaee00ee00
def R_83 : List Nat := varsOf 43
lemma low_83_ok : carryOK [(3,5),(2,3),(1,3)] R_83 G_83 R_6 G_6 = true := by decide +kernel
lemma low_83 : Lower R_83 G_83 4 := carry_of low_83_ok low_6
def G_84 : Nat := 0xeaeaeaeaa0a0a0a0eaeaeaeaa0a0a0a0
def R_84 : List Nat := varsOf 39
lemma low_84_ok : carryOK [(3,5),(2,5),(1,2)] R_84 G_84 R_1 G_1 = true := by decide +kernel
lemma low_84 : Lower R_84 G_84 5 := carry_of low_84_ok low_1
def G_85 : Nat := 0xeaeaeaeae0e0e0e0eaeaeaeae0e0e0e0
def R_85 : List Nat := varsOf 39
lemma low_85_ok : carryOK [(3,5),(1,2)] R_85 G_85 R_6 G_6 = true := by decide +kernel
lemma low_85 : Lower R_85 G_85 4 := carry_of low_85_ok low_6
def G_86 : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0
def R_86 : List Nat := varsOf 37
lemma low_86_ok : carryOK [(2,5),(1,2)] R_86 G_86 R_0 G_0 = true := by decide +kernel
lemma low_86 : Lower R_86 G_86 4 := carry_of low_86_ok low_0
def G_87 : Nat := 0xeee0eaa0eee0eaa0eee0eaa0eee0eaa0
def R_87 : List Nat := varsOf 31
lemma low_87_ok : carryOK [(1,3),(0,2)] R_87 G_87 R_11 G_11 = true := by decide +kernel
lemma low_87 : Lower R_87 G_87 6 := carry_of low_87_ok low_11
def G_88 : Nat := 0xccc0c000ccc0c000ccc0c000ccc0c000
def R_88 : List Nat := varsOf 30
lemma low_88_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_88 G_88 R_9 G_9 = true := by decide +kernel
lemma low_88 : Lower R_88 G_88 5 := carry_of low_88_ok low_9
def G_89 : Nat := 0xfff0faa0fff0faa0fff0faa0fff0faa0
def R_89 : List Nat := varsOf 29
lemma low_89_ok : carryOK [(3,4),(1,3),(0,2)] R_89 G_89 R_16 G_16 = true := by decide +kernel
lemma low_89 : Lower R_89 G_89 5 := carry_of low_89_ok low_16
def G_90 : Nat := 0xfff0f000fff0f000fff0f000fff0f000
def R_90 : List Nat := varsOf 28
lemma low_90_ok : carryOK [(2,4),(1,3),(0,2)] R_90 G_90 R_0 G_0 = true := by decide +kernel
lemma low_90 : Lower R_90 G_90 4 := carry_of low_90_ok low_0
def G_91 : Nat := 0xeaa0eaa0eaa0eaa0eaa0eaa0eaa0eaa0
def R_91 : List Nat := varsOf 15
lemma low_91_ok : carryOK [(2,3),(1,2)] R_91 G_91 R_1 G_1 = true := by decide +kernel
lemma low_91 : Lower R_91 G_91 5 := carry_of low_91_ok low_1
def G_92 : Nat := 0xeeeaeaeaeee0eaa0eeeaeaeaeee0eaa0
def R_92 : List Nat := varsOf 63
def pos_92 : List Nat := [5,14,5,7,5,26,14,9,22,14,22,33,14,38,38,9,5,21,33,21,9,26,26,38,26,26,26,13,21,33,5,25,49,38,58,58,26,13,46,9,37,7,22,9,9,11,5,25,5,41,11,26,33,35,49,51,22,46,54,14,22,35,37,5,33]
def neg_92 : List Nat := [4,12,6,6,1,24,10,1,20,6,6,1,44,6,36,8,20,20,32,1,17,42,34,42,10,48,50,1,17,17,17,17,17,34,50,42,18,12,10,12,36,3,19,10,24,10,0,24,12,40,3,19,50,50,50,50,18,42,50,42,50,3,1,36,0]
def fmask_92 : Nat := fullMask 65
def base_92 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1e0f7fba1f81f889d,0x600c0601f8180890),(0xcccccccccccccccccccccccccccccccc,0x3fac265e07e0776a,0x3ffc2e5e05e0264c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xdf014762588b775f,0x800101a00003770f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xa0eb8fc8f7092e2,0xa03b8e801a09062),(0xffff0000ffff0000ffff0000ffff0000,0x15c8841d976a0520,0x15f89415f6130120),(0xffffffff00000000ffffffff00000000,0x166f2014f20846800,0x9ef2010e06e45000)]
def steps_92 : List (Nat × Nat × Nat) := [(3,0,1),(1,2,3),(0,7,6),(1,3,5),(2,7,4),(2,2,3),(1,2,4),(0,12,6),(2,2,4),(1,0,2),(1,15,3),(0,16,1),(2,16,5),(2,15,3),(2,19,5),(2,15,5),(1,21,3),(0,9,15),(3,0,2),(1,24,3),(0,25,1),(1,0,3),(2,27,2),(2,9,0),(1,0,4),(0,7,30),(0,7,1),(1,32,0),(3,0,4),(2,7,0),(2,32,4),(1,10,0),(1,7,5),(2,38,0),(0,38,1),(2,7,5),(0,9,2),(2,9,2),(1,11,0),(2,44,5),(1,11,5),(2,12,0),(0,12,1),(1,48,0),(1,14,0),(2,50,5),(1,2,5),(2,52,3),(2,2,5),(1,54,3),(1,9,0),(3,9,2),(3,3,5)]
def W_92 : BT Decor := buildWiresBT 6 base_92 steps_92
def autosL_92 : List (List (Nat × Nat)) := [[]]
def autos_92 : BT (List (Nat × Nat)) := btOfList 1 autosL_92
def slicesL_92 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,6),some (subcubeFast 0 2,7),some (subcubeFast 1 2,5),some (subcubeFast 4 0,5),some (subcubeFast 4 2,4),some (subcubeFast 8 0,6),some (subcubeFast 8 2,5),some (subcubeFast 16 0,6),some (subcubeFast 0 16,5),some (subcubeFast 16 2,5),some (subcubeFast 4 16,4),some (subcubeFast 24 0,5),some (subcubeFast 8 16,4),some (subcubeFast 24 2,4),some (subcubeFast 32 0,6),some (subcubeFast 33 0,5),some (subcubeFast 32 2,5),some (subcubeFast 33 2,4),some (subcubeFast 48 0,5)]
def slices_92 : BT (Option (Nat × Nat)) := btOfList 5 slicesL_92
def ps_92 : List PoolSpec := [(13,[]),(2,[]),(9,[]),(15,[]),(6,[]),(17,[]),(1,[]),(14,[]),(11,[]),(7,[]),(8,[]),(0,[]),(5,[]),(3,[]),(12,[]),(10,[]),(4,[]),(18,[]),(16,[])]
def P_92 : BT (Option BoundPool) := buildPoolsBT 5 W_92 R_92 slices_92 ps_92
set_option maxRecDepth 500000 in
lemma gp_92 : goodPairs G_92 pos_92 neg_92 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_92_ok : ∀ x ∈ base_92, faithful pos_92 neg_92 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_92_ok : btAll (fun x => faithful pos_92 neg_92 x ∧ x.1 < 2^128) W_92 := buildWiresBT_faithful base_92_ok
set_option maxRecDepth 500000 in
lemma autos_92_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_92 = G_92) autos_92 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_92_0_ok : sliceDirectCheck 1 0 0 R_92 G_92 R_73 G_73 = true := by decide +kernel
lemma sl_92_0 : Slice R_92 G_92 (subcubeFast 1 0) 6 := slice_fast_direct sl_92_0_ok low_73
lemma sl_92_1_ok : sliceDirectCheck 0 2 0 R_92 G_92 R_74 G_74 = true := by decide +kernel
lemma sl_92_1 : Slice R_92 G_92 (subcubeFast 0 2) 7 := slice_fast_direct sl_92_1_ok low_74
lemma sl_92_2_ok : sliceDirectCheck 1 2 0 R_92 G_92 R_75 G_75 = true := by decide +kernel
lemma sl_92_2 : Slice R_92 G_92 (subcubeFast 1 2) 5 := slice_fast_direct sl_92_2_ok low_75
lemma sl_92_3_ok : sliceDirectCheck 4 0 0 R_92 G_92 R_76 G_76 = true := by decide +kernel
lemma sl_92_3 : Slice R_92 G_92 (subcubeFast 4 0) 5 := slice_fast_direct sl_92_3_ok low_76
lemma sl_92_4_ok : sliceDirectCheck 4 2 0 R_92 G_92 R_77 G_77 = true := by decide +kernel
lemma sl_92_4 : Slice R_92 G_92 (subcubeFast 4 2) 4 := slice_fast_direct sl_92_4_ok low_77
lemma sl_92_5_ok : sliceDirectCheck 8 0 0 R_92 G_92 R_78 G_78 = true := by decide +kernel
lemma sl_92_5 : Slice R_92 G_92 (subcubeFast 8 0) 6 := slice_fast_direct sl_92_5_ok low_78
lemma sl_92_6_ok : sliceDirectCheck 8 2 0 R_92 G_92 R_79 G_79 = true := by decide +kernel
lemma sl_92_6 : Slice R_92 G_92 (subcubeFast 8 2) 5 := slice_fast_direct sl_92_6_ok low_79
lemma sl_92_7_ok : sliceDirectCheck 16 0 0 R_92 G_92 R_80 G_80 = true := by decide +kernel
lemma sl_92_7 : Slice R_92 G_92 (subcubeFast 16 0) 6 := slice_fast_direct sl_92_7_ok low_80
lemma sl_92_8_ok : sliceDirectCheck 0 16 0 R_92 G_92 R_81 G_81 = true := by decide +kernel
lemma sl_92_8 : Slice R_92 G_92 (subcubeFast 0 16) 5 := slice_fast_direct sl_92_8_ok low_81
lemma sl_92_9_ok : sliceDirectCheck 16 2 0 R_92 G_92 R_82 G_82 = true := by decide +kernel
lemma sl_92_9 : Slice R_92 G_92 (subcubeFast 16 2) 5 := slice_fast_direct sl_92_9_ok low_82
lemma sl_92_10_ok : sliceDirectCheck 4 16 0 R_92 G_92 R_83 G_83 = true := by decide +kernel
lemma sl_92_10 : Slice R_92 G_92 (subcubeFast 4 16) 4 := slice_fast_direct sl_92_10_ok low_83
lemma sl_92_11_ok : sliceDirectCheck 24 0 0 R_92 G_92 R_84 G_84 = true := by decide +kernel
lemma sl_92_11 : Slice R_92 G_92 (subcubeFast 24 0) 5 := slice_fast_direct sl_92_11_ok low_84
lemma sl_92_12_ok : sliceDirectCheck 8 16 0 R_92 G_92 R_85 G_85 = true := by decide +kernel
lemma sl_92_12 : Slice R_92 G_92 (subcubeFast 8 16) 4 := slice_fast_direct sl_92_12_ok low_85
lemma sl_92_13_ok : sliceDirectCheck 24 2 0 R_92 G_92 R_86 G_86 = true := by decide +kernel
lemma sl_92_13 : Slice R_92 G_92 (subcubeFast 24 2) 4 := slice_fast_direct sl_92_13_ok low_86
lemma sl_92_14_ok : sliceDirectCheck 32 0 0 R_92 G_92 R_87 G_87 = true := by decide +kernel
lemma sl_92_14 : Slice R_92 G_92 (subcubeFast 32 0) 6 := slice_fast_direct sl_92_14_ok low_87
lemma sl_92_15_ok : sliceDirectCheck 33 0 0 R_92 G_92 R_88 G_88 = true := by decide +kernel
lemma sl_92_15 : Slice R_92 G_92 (subcubeFast 33 0) 5 := slice_fast_direct sl_92_15_ok low_88
lemma sl_92_16_ok : sliceDirectCheck 32 2 0 R_92 G_92 R_89 G_89 = true := by decide +kernel
lemma sl_92_16 : Slice R_92 G_92 (subcubeFast 32 2) 5 := slice_fast_direct sl_92_16_ok low_89
lemma sl_92_17_ok : sliceDirectCheck 33 2 0 R_92 G_92 R_90 G_90 = true := by decide +kernel
lemma sl_92_17 : Slice R_92 G_92 (subcubeFast 33 2) 4 := slice_fast_direct sl_92_17_ok low_90
lemma sl_92_18_ok : sliceDirectCheck 48 0 0 R_92 G_92 R_91 G_91 = true := by decide +kernel
lemma sl_92_18 : Slice R_92 G_92 (subcubeFast 48 0) 5 := slice_fast_direct sl_92_18_ok low_91
set_option maxRecDepth 500000 in
lemma slices_92_ok : btAll (fun o => ∀ p, o = some p → Slice R_92 G_92 p.1 p.2) slices_92 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_92 G_92 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_92_0) (forall_cons (fun _ h => by cases h; exact sl_92_1) (forall_cons (fun _ h => by cases h; exact sl_92_2) (forall_cons (fun _ h => by cases h; exact sl_92_3) (forall_cons (fun _ h => by cases h; exact sl_92_4) (forall_cons (fun _ h => by cases h; exact sl_92_5) (forall_cons (fun _ h => by cases h; exact sl_92_6) (forall_cons (fun _ h => by cases h; exact sl_92_7) (forall_cons (fun _ h => by cases h; exact sl_92_8) (forall_cons (fun _ h => by cases h; exact sl_92_9) (forall_cons (fun _ h => by cases h; exact sl_92_10) (forall_cons (fun _ h => by cases h; exact sl_92_11) (forall_cons (fun _ h => by cases h; exact sl_92_12) (forall_cons (fun _ h => by cases h; exact sl_92_13) (forall_cons (fun _ h => by cases h; exact sl_92_14) (forall_cons (fun _ h => by cases h; exact sl_92_15) (forall_cons (fun _ h => by cases h; exact sl_92_16) (forall_cons (fun _ h => by cases h; exact sl_92_17) (forall_cons (fun _ h => by cases h; exact sl_92_18) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_92_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_92 G_92 c) P_92 := buildPoolsBT_sound slices_92_ok
def bk_92_init : BT (List (List Nat)) := BT.empty
lemma bk_92_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 (0 - 1) xs.toFinset) bk_92_init := trivial
def nodes_92_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_0 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_init 0 nodes_92_0 = true := by decide +kernel
def bk_92_0 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_0
set_option maxRecDepth 500000 in
lemma bk_92_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 0 xs.toFinset) bk_92_0 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_init_ok chk_92_0
def nodes_92_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_1 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_0 1 nodes_92_1 = true := by decide +kernel
def bk_92_1 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_1
set_option maxRecDepth 500000 in
lemma bk_92_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 1 xs.toFinset) bk_92_1 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_0_ok chk_92_1
def nodes_92_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_2 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_1 2 nodes_92_2 = true := by decide +kernel
def bk_92_2 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_2
set_option maxRecDepth 500000 in
lemma bk_92_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 2 xs.toFinset) bk_92_2 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_1_ok chk_92_2
def nodes_92_3 : List NodeSpec := [([9,33,30,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_3 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_2 3 nodes_92_3 = true := by decide +kernel
def bk_92_3 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_3
set_option maxRecDepth 500000 in
lemma bk_92_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 3 xs.toFinset) bk_92_3 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_2_ok chk_92_3
def nodes_92_4 : List NodeSpec := [([9,8,0,2,4],[],[]),([9,17,0,2,4],[],[]),([23,7,0,1,4],[],[]),([9,26,0,2,4],[],[]),([9,31,0,1,2],[],[]),([33,30,2,3,5],[],[0]),([9,32,30,0,2],[],[0]),([9,33,0,2,4],[],[0]),([9,36,32,0,2],[],[]),([9,10,32,0,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_4 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_3 4 nodes_92_4 = true := by decide +kernel
def bk_92_4 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_4
set_option maxRecDepth 500000 in
lemma bk_92_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 4 xs.toFinset) bk_92_4 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_3_ok chk_92_4
def nodes_92_5 : List NodeSpec := [([8,0,2,3,4,5],[],[0]),([10,6,0,2,3,5],[],[]),([9,7,6,0,2,4],[0],[0]),([13,0,2,3,4,5],[],[]),([17,0,2,3,4,5],[],[0]),([18,0,1,2,3,4],[],[]),([9,16,0,1,2,4],[7,8],[0]),([20,0,1,2,3,4],[],[]),([22,0,1,2,3,4],[],[]),([9,7,15,0,1,4],[],[0]),([23,0,1,2,3,4],[7],[0]),([26,0,2,3,4,5],[],[0]),([9,25,0,1,2,4],[8],[0]),([9,7,24,0,1,4],[],[]),([9,28,0,1,2,4],[],[]),([29,9,27,1,2,4],[],[]),([31,0,1,2,3,5],[],[0]),([32,30,0,2,3,5],[],[0]),([9,7,30,0,1,2],[],[0]),([9,35,0,1,2,4],[8],[0]),([33,0,2,3,4,5],[],[0]),([36,32,0,2,3,5],[],[0]),([9,32,0,2,4],[0],[0]),([9,32,0,2,4,5],[],[]),([10,32,0,2,3,5],[],[0]),([9,32,7,0,2,4],[0],[0]),([37,0,1,2,3,5],[],[]),([9,10,7,0,1,2],[8],[0]),([39,1,2,3,4,5],[],[]),([40,0,2,3,4,5],[],[]),([42,9,7,0,1,4],[14],[]),([43,9,7,0,1,4],[],[]),([45,0,1,2,3,4],[],[]),([49,0,2,3,4,5],[],[]),([51,0,1,2,3,4],[],[]),([9,53,0,1,2,4],[],[]),([9,55,0,1,2,4],[8],[]),([39,9,1,2,3,4],[],[]),([40,9,0,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_5 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_4 5 nodes_92_5 = true := by decide +kernel
def bk_92_5 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_5
set_option maxRecDepth 500000 in
lemma bk_92_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 5 xs.toFinset) bk_92_5 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_4_ok chk_92_5
def nodes_92_6 : List NodeSpec := [([7,6,0,2,3,4,5],[1,2],[0]),([11,6,0,2,3,4,5],[],[]),([12,6,0,2,3,4,5],[1],[0]),([14,6,0,2,3,4,5],[],[]),([9,6,0,2,3,4],[3,4,5,0],[0]),([16,0,1,2,3,4,5],[6,9,10,7],[0]),([19,0,1,2,3,4,5],[7],[0]),([21,0,1,2,3,4],[3,5],[0]),([21,15,0,1,2,3,4],[7],[]),([7,15,0,1,3,4,5],[11],[0]),([11,15,0,1,3,4,5],[],[]),([9,15,0,1,2,3,4],[12],[0]),([25,0,1,2,3,4,5],[6,9,10],[0]),([7,24,0,1,3,4,5],[],[0]),([9,24,0,1,2,3,4],[12],[0]),([28,0,1,2,3,4,5],[],[0]),([7,27,0,1,2,4,5],[11],[]),([9,27,0,1,2,4],[3,4,7,8,12],[0]),([7,30,0,1,2,3,5],[10,1],[0]),([9,30,0,1,2,3],[3,8,0,14],[0]),([35,0,1,2,3,4,5],[6,9,10],[0]),([32,0,2,3,4,5],[0],[0]),([32,7,0,2,3,4,5],[6,0],[0]),([10,0,1,2,3,5],[0,10],[0]),([10,7,0,1,2,3,5],[9,0],[0]),([38,0,1,2,3,4,5],[11,6,9,10],[0]),([41,0,1,2,3,4,5],[],[]),([9,7,0,1,2,4],[4,8,7],[0]),([9,7,0,1,2,4,5],[13,8,7],[0]),([44,0,1,2,3,4,5],[7],[0]),([46,0,1,2,3,4,5],[],[]),([47,0,1,2,3,4,5],[6,11,10],[0]),([48,0,2,3,4,5],[2,14,10,16],[0]),([50,0,1,2,3,4,5],[11,7,10],[0]),([53,0,1,2,3,4,5],[12],[0]),([9,52,0,1,2,3,4],[13],[0]),([55,0,1,2,3,4,5],[9,10,12],[0]),([9,54,0,1,2,3,4],[12],[0]),([56,9,0,1,2,3,4],[3],[]),([29,9,0,1,2,3,4],[12,7],[0]),([42,9,0,1,2,3,4],[7,12,14,8],[0]),([38,9,0,1,2,3,4],[3,4,8,14],[0]),([43,9,0,1,2,3,4],[12,7],[0]),([57,9,0,1,2,3,4],[],[0]),([43,0,1,2,3,4,5],[12],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_6 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_5 6 nodes_92_6 = true := by decide +kernel
def bk_92_6 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_6
set_option maxRecDepth 500000 in
lemma bk_92_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 6 xs.toFinset) bk_92_6 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_5_ok chk_92_6
def nodes_92_7 : List NodeSpec := [([6,0,2,3,4,5],[1,3,4,2,6,0],[0]),([15,0,1,2,3,4,5],[1,3,13,7,12,9,10],[0]),([24,0,1,2,3,4,5],[13,11,3,1,6,12,10,9],[0]),([27,0,1,2,3,4,5],[1,12,3,13,9,10,7],[0]),([30,0,1,2,3,5],[1,15,3,8,9,14],[0]),([30,0,1,2,3,4,5],[9,10,1,8,13,15,12,7,3],[]),([34,0,1,2,3,5],[9,11,1,8,3],[]),([7,0,1,2,3,4,5],[4,8,9,11,13,7],[0]),([11,0,1,2,3,4,5],[13,16,12,11,15,6,10,9,7,8],[0]),([12,0,1,2,3,4,5],[10,2,8,11,12,7,17],[0]),([14,0,1,2,3,4,5],[13,8,16,11,17,6,10],[0]),([52,0,1,2,3,4,5],[3,18,11,12,9,10,13,15],[0]),([54,0,1,2,3,4,5],[3,13,16,11,6,12,10,9],[0]),([9,0,1,2,3,4],[4,3,8],[0]),([9,0,1,2,3,4,5],[3,4,8,11,13,9,10],[0]),([58,0,1,2,3,4],[7,12,4,3,8],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_7 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_6 7 nodes_92_7 = true := by decide +kernel
def bk_92_7 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_7
set_option maxRecDepth 500000 in
lemma bk_92_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 7 xs.toFinset) bk_92_7 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_6_ok chk_92_7
def nodes_92_8 : List NodeSpec := [([0,1,2,3,4,5],[6,11,12,9,3,8,17],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_92_8 : checkNodesBT W_92 G_92 fmask_92 P_92 autos_92 bk_92_7 8 nodes_92_8 = true := by decide +kernel
def bk_92_8 : BT (List (List Nat)) := buildBucketsBT W_92 nodes_92_8
set_option maxRecDepth 500000 in
lemma bk_92_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_92 8 xs.toFinset) bk_92_8 :=
  buildBucketsBT_sound (by decide) gp_92 W_92_ok P_92_ok autos_92_ok bk_92_7_ok chk_92_8
set_option maxRecDepth 500000 in
lemma root_92_ok : forestRootCheck R_92 G_92 [(VAR 0,4,5),(VAR 1,12,14),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,6,22),(VAR 5,1,33)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_92_in : bucketContainsBT bk_92_8 R_92 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_92 : Lower R_92 G_92 9 := lower_of_forestBT root_92_ok bk_92_8_ok root_92_in
def G_93 : Nat := 0xccc0c0c0ccc0c000ccc0c0c0ccc00000
def R_93 : List Nat := varsOf 126
lemma low_93_ok : carryOK [(5,6),(4,5),(2,4),(1,2),(0,1)] R_93 G_93 R_5 G_5 = true := by decide +kernel
lemma low_93 : Lower R_93 G_93 7 := carry_of low_93_ok low_5
def G_94 : Nat := 0xfffafafafff0faa0fffafafafff00000
def R_94 : List Nat := varsOf 125
lemma low_94_ok : carryOK [(5,6),(4,5),(3,4),(2,3),(1,2),(0,2)] R_94 G_94 R_35 G_35 = true := by decide +kernel
lemma low_94 : Lower R_94 G_94 9 := carry_of low_94_ok low_35
def G_95 : Nat := 0xfff0f0f0fff0f000fff0f0f0fff00000
def R_95 : List Nat := varsOf 124
lemma low_95_ok : carryOK [(4,6),(3,5),(2,3),(1,4),(0,2)] R_95 G_95 R_3 G_3 = true := by decide +kernel
lemma low_95 : Lower R_95 G_95 6 := carry_of low_95_ok low_3
def G_96 : Nat := 0xeeaaaaaaee00aa00eeaaaaaacc000000
def R_96 : List Nat := varsOf 123
lemma low_96_ok : carryOK [(5,6),(4,5),(3,4),(2,3),(1,3)] R_96 G_96 R_37 G_37 = true := by decide +kernel
lemma low_96 : Lower R_96 G_96 6 := carry_of low_96_ok low_37
def G_97 : Nat := 0xeeeeeeeeeeeeeeaaeeeeeeeecccc0000
def R_97 : List Nat := varsOf 123
lemma low_97_ok : carryOK [(5,6),(3,6),(2,5),(0,1)] R_97 G_97 R_44 G_44 = true := by decide +kernel
lemma low_97 : Lower R_97 G_97 7 := carry_of low_97_ok low_44
def G_98 : Nat := 0xffaaaaaaff00aa00ffaaaaaaff000000
def R_98 : List Nat := varsOf 121
lemma low_98_ok : carryOK [(4,6),(3,5),(2,4),(1,3)] R_98 G_98 R_7 G_7 = true := by decide +kernel
lemma low_98 : Lower R_98 G_98 5 := carry_of low_98_ok low_7
def G_99 : Nat := 0xeaeaeaeae0e0a0a0eaeaeaeac0c00000
def R_99 : List Nat := varsOf 119
lemma low_99_ok : carryOK [(5,6),(3,5),(2,5),(1,2),(0,2)] R_99 G_99 R_46 G_46 = true := by decide +kernel
lemma low_99 : Lower R_99 G_99 7 := carry_of low_99_ok low_46
def G_100 : Nat := 0xeeeeeaeaeeeeeaeaeeeeeaeacccc0000
def R_100 : List Nat := varsOf 119
lemma low_100_ok : carryOK [(3,6),(2,5),(0,1)] R_100 G_100 R_47 G_47 = true := by decide +kernel
lemma low_100 : Lower R_100 G_100 6 := carry_of low_100_ok low_47
def G_101 : Nat := 0xfafafafaf0f0a0a0fafafafaf0f00000
def R_101 : List Nat := varsOf 117
lemma low_101_ok : carryOK [(4,6),(3,4),(1,5),(0,2)] R_101 G_101 R_3 G_3 = true := by decide +kernel
lemma low_101 : Lower R_101 G_101 6 := carry_of low_101_ok low_3
def G_102 : Nat := 0xeeeeeeeeeeeeaaaaeeeeeeeecccc0000
def R_102 : List Nat := varsOf 115
lemma low_102_ok : carryOK [(4,6),(3,4),(2,5)] R_102 G_102 R_13 G_13 = true := by decide +kernel
lemma low_102 : Lower R_102 G_102 5 := carry_of low_102_ok low_13
def G_103 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeecccc0000
def R_103 : List Nat := varsOf 115
lemma low_103_ok : carryOK [(3,6),(2,5),(0,1)] R_103 G_103 R_41 G_41 = true := by decide +kernel
lemma low_103 : Lower R_103 G_103 5 := carry_of low_103_ok low_41
def G_104 : Nat := 0xeaeaeaeaeaa0eaa0eaeaeaea00000000
def R_104 : List Nat := varsOf 111
lemma low_104_ok : carryOK [(4,6),(3,5),(1,2)] R_104 G_104 R_49 G_49 = true := by decide +kernel
lemma low_104 : Lower R_104 G_104 7 := carry_of low_104_ok low_49
def G_105 : Nat := 0xeeeaeeeaeee0eee0eeeaeeeaccc0ccc0
def R_105 : List Nat := varsOf 111
lemma low_105_ok : carryOK [(5,6),(4,5)] R_105 G_105 R_47 G_47 = true := by decide +kernel
lemma low_105 : Lower R_105 G_105 6 := carry_of low_105_ok low_47
def G_106 : Nat := 0xfafafafafaa0faa0fafafafa00000000
def R_106 : List Nat := varsOf 109
lemma low_106_ok : carryOK [(4,6),(3,6),(2,5),(1,2)] R_106 G_106 R_11 G_11 = true := by decide +kernel
lemma low_106 : Lower R_106 G_106 6 := carry_of low_106_ok low_11
def G_107 : Nat := 0xeeeeeeeeeeaaeeaaeeeeeeee00000000
def R_107 : List Nat := varsOf 107
lemma low_107_ok : carryOK [(4,6),(3,6),(2,5)] R_107 G_107 R_39 G_39 = true := by decide +kernel
lemma low_107 : Lower R_107 G_107 5 := carry_of low_107_ok low_39
def G_108 : Nat := 0xeeaaeeaaee00ee00eeaaeeaacc00cc00
def R_108 : List Nat := varsOf 107
lemma low_108_ok : carryOK [(4,6),(3,5),(2,3),(1,3)] R_108 G_108 R_7 G_7 = true := by decide +kernel
lemma low_108 : Lower R_108 G_108 5 := carry_of low_108_ok low_7
def G_109 : Nat := 0xeaeaeaeaa0a0a0a0eaeaeaea00000000
def R_109 : List Nat := varsOf 103
lemma low_109_ok : carryOK [(4,6),(3,5),(1,5)] R_109 G_109 R_50 G_50 = true := by decide +kernel
lemma low_109 : Lower R_109 G_109 6 := carry_of low_109_ok low_50
def G_110 : Nat := 0xeaeaeaeae0e0e0e0eaeaeaeac0c0c0c0
def R_110 : List Nat := varsOf 103
lemma low_110_ok : carryOK [(4,6),(3,5),(1,2)] R_110 G_110 R_7 G_7 = true := by decide +kernel
lemma low_110 : Lower R_110 G_110 5 := carry_of low_110_ok low_7
def G_111 : Nat := 0xfafafafaa0a0a0a0fafafafa00000000
def R_111 : List Nat := varsOf 101
lemma low_111_ok : carryOK [(3,6),(2,5),(1,2),(0,5)] R_111 G_111 R_1 G_1 = true := by decide +kernel
lemma low_111 : Lower R_111 G_111 5 := carry_of low_111_ok low_1
def G_112 : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeee00000000
def R_112 : List Nat := varsOf 99
lemma low_112_ok : carryOK [(3,6),(2,5),(1,5)] R_112 G_112 R_6 G_6 = true := by decide +kernel
lemma low_112 : Lower R_112 G_112 4 := carry_of low_112_ok low_6
def G_113 : Nat := 0xeee0eaa0eee0eaa0ccc00000ccc00000
def R_113 : List Nat := varsOf 95
lemma low_113_ok : carryOK [(5,6),(3,4),(2,6),(1,6),(0,1)] R_113 G_113 R_57 G_57 = true := by decide +kernel
lemma low_113 : Lower R_113 G_113 8 := carry_of low_113_ok low_57
def G_114 : Nat := 0xccc0c000ccc0c000ccc00000ccc00000
def R_114 : List Nat := varsOf 94
lemma low_114_ok : carryOK [(4,6),(1,4),(0,1)] R_114 G_114 R_52 G_52 = true := by decide +kernel
lemma low_114 : Lower R_114 G_114 6 := carry_of low_114_ok low_52
def G_115 : Nat := 0xfff0faa0fff0faa0fff00000fff00000
def R_115 : List Nat := varsOf 93
lemma low_115_ok : carryOK [(3,6),(2,4),(1,3),(0,2)] R_115 G_115 R_11 G_11 = true := by decide +kernel
lemma low_115 : Lower R_115 G_115 6 := carry_of low_115_ok low_11
def G_116 : Nat := 0xfff0f000fff0f000fff00000fff00000
def R_116 : List Nat := varsOf 92
lemma low_116_ok : carryOK [(3,6),(2,3),(1,2),(0,4)] R_116 G_116 R_1 G_1 = true := by decide +kernel
lemma low_116 : Lower R_116 G_116 5 := carry_of low_116_ok low_1
def G_117 : Nat := 0xeeeeeeaaeeeeeeaacccc0000cccc0000
def R_117 : List Nat := varsOf 91
lemma low_117_ok : carryOK [(3,4),(2,6),(1,6),(0,1)] R_117 G_117 R_7 G_7 = true := by decide +kernel
lemma low_117 : Lower R_117 G_117 5 := carry_of low_117_ok low_7
def G_118 : Nat := 0xeeeeeaeaeeeeeaeacccc0000cccc0000
def R_118 : List Nat := varsOf 87
lemma low_118_ok : carryOK [(4,6),(3,4),(2,6),(1,6),(0,1)] R_118 G_118 R_7 G_7 = true := by decide +kernel
lemma low_118 : Lower R_118 G_118 5 := carry_of low_118_ok low_7
def G_119 : Nat := 0xeeeeeeeeeeeeeeeecccc0000cccc0000
def R_119 : List Nat := varsOf 83
lemma low_119_ok : carryOK [(3,4),(2,6),(1,6),(0,1)] R_119 G_119 R_6 G_6 = true := by decide +kernel
lemma low_119 : Lower R_119 G_119 4 := carry_of low_119_ok low_6
def G_120 : Nat := 0xeaa0eaa0eaa0eaa00000000000000000
def R_120 : List Nat := varsOf 79
lemma low_120_ok : carryOK [(4,6),(1,6),(0,6)] R_120 G_120 R_52 G_52 = true := by decide +kernel
lemma low_120 : Lower R_120 G_120 6 := carry_of low_120_ok low_52
def G_121 : Nat := 0xfaa0faa0faa0faa00000000000000000
def R_121 : List Nat := varsOf 77
lemma low_121_ok : carryOK [(3,6),(2,3),(1,2),(0,6)] R_121 G_121 R_9 G_9 = true := by decide +kernel
lemma low_121 : Lower R_121 G_121 5 := carry_of low_121_ok low_9
def G_122 : Nat := 0xeeeaeaeaccc00000eeeaeaeaccc00000
def R_122 : List Nat := varsOf 63
lemma low_122_ok : carryOK [(3,5),(2,4),(0,5)] R_122 G_122 R_64 G_64 = true := by decide +kernel
lemma low_122 : Lower R_122 G_122 7 := carry_of low_122_ok low_64
def G_123 : Nat := 0xccc0c0c0ccc00000ccc0c0c0ccc00000
def R_123 : List Nat := varsOf 62
lemma low_123_ok : carryOK [(4,5),(2,4),(1,2),(0,1)] R_123 G_123 R_58 G_58 = true := by decide +kernel
lemma low_123 : Lower R_123 G_123 5 := carry_of low_123_ok low_58
def G_124 : Nat := 0xfffafafafff00000fffafafafff00000
def R_124 : List Nat := varsOf 61
lemma low_124_ok : carryOK [(3,4),(1,5),(0,4)] R_124 G_124 R_13 G_13 = true := by decide +kernel
lemma low_124 : Lower R_124 G_124 5 := carry_of low_124_ok low_13
def G_125 : Nat := 0xfff0f0f0fff00000fff0f0f0fff00000
def R_125 : List Nat := varsOf 60
lemma low_125_ok : carryOK [(3,5),(2,3),(1,4),(0,2)] R_125 G_125 R_6 G_6 = true := by decide +kernel
lemma low_125 : Lower R_125 G_125 4 := carry_of low_125_ok low_6
def G_126 : Nat := 0xeeeeeeeecccc0000eeeeeeeecccc0000
def R_126 : List Nat := varsOf 51
lemma low_126_ok : carryOK [(3,4),(2,5),(1,5),(0,1)] R_126 G_126 R_6 G_6 = true := by decide +kernel
lemma low_126 : Lower R_126 G_126 4 := carry_of low_126_ok low_6
def G_127 : Nat := 0xeaeaeaeac0c00000eaeaeaeac0c00000
def R_127 : List Nat := varsOf 55
lemma low_127_ok : carryOK [(4,5),(3,4),(0,5)] R_127 G_127 R_60 G_60 = true := by decide +kernel
lemma low_127 : Lower R_127 G_127 5 := carry_of low_127_ok low_60
def G_128 : Nat := 0xeeeeeaeacccc0000eeeeeaeacccc0000
def R_128 : List Nat := varsOf 55
lemma low_128_ok : carryOK [(4,5),(3,4),(2,5),(1,5),(0,1)] R_128 G_128 R_7 G_7 = true := by decide +kernel
lemma low_128 : Lower R_128 G_128 5 := carry_of low_128_ok low_7
def G_129 : Nat := 0xfafafafaf0f00000fafafafaf0f00000
def R_129 : List Nat := varsOf 53
lemma low_129_ok : carryOK [(3,4),(1,5),(0,2)] R_129 G_129 R_6 G_6 = true := by decide +kernel
lemma low_129 : Lower R_129 G_129 4 := carry_of low_129_ok low_6
def G_130 : Nat := 0xeeeaeaeaeee0eaa0eeeaeaeaccc00000
def R_130 : List Nat := varsOf 127
def pos_130 : List Nat := [22,33,22,23,35,22,37,23,26,78,23,22,33,38,69,78,23,26,27,41,49,73,26,69,73,38,78,26,73,26,41,58,26,49,58,22,85,86,33,97,46,53,53,22,78,90,22,45,57,53,57,85,89,53,85,31,26,43,90,51,69,54,33,49,22,38,71,102,35,27,27,51,58,90,38,71,38,27,30,69,85,23,46,102,45,27,22,26,38,71,30,102,97,86,38,77,41,73,89,49,35,22,26,122,89,122,22,97,75,86,38,45,26,33,37,37,33,41,113,61,77,61,39,23,22,22,38,73,46,43,30,30,75]
def neg_130 : List Nat := [20,32,21,21,34,18,36,19,18,70,7,6,1,6,5,14,18,19,19,40,48,72,24,65,65,36,76,10,9,50,9,50,42,17,42,70,21,70,65,65,42,60,21,14,74,74,19,44,56,29,25,29,25,52,81,15,2,42,82,50,68,50,17,81,7,70,70,98,3,25,11,19,56,88,42,7,14,18,14,84,84,6,14,70,40,10,28,16,52,67,18,106,96,84,2,68,1,1,88,1,67,2,11,114,81,106,50,81,67,82,7,13,14,0,4,1,9,25,81,60,76,29,7,20,4,52,4,81,34,11,6,10,74]
def fmask_130 : Nat := fullMask 133
def base_130 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x128ffe991f9233a8f4daff86d251bd54da,0x28678d95b020008f1c0de44d25186548c),(0xcccccccccccccccccccccccccccccccc,0x1f7c0176f06fee7fff2f80792dae47afbd,0x1f040176f04e2e7cdf2f80792da807afb0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xd7f8ce420ef5fdc0f30eadf380681eeed,0x47f85c000a14fd80710aa8e380600ee4d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x1f83a193c784b463600795b105fd6e8300,0x1a03b1824408745760029fbb055c688000),(0xffff0000ffff0000ffff0000ffff0000,0xc3ac127ec24e363e1adff6e3fa8570dad,0xaae02d8425c1a3a0ec7f4612a05701ad),(0xffffffff00000000ffffffff00000000,0x346feca99591c159aea2787c6c2183052,0x120800680191005082a218305a2180052),(0xffffffffffffffff0000000000000000,0x1081403b86ba098a0c145830b015a0c200,0x1081403b94ba09820e944030e805a00200)]
def steps_130 : List (Nat × Nat × Nat) := [(0,0,2),(3,7,2),(1,7,3),(0,9,4),(0,9,6),(1,11,5),(2,12,0),(0,3,4),(3,7,3),(1,7,4),(1,14,7),(3,3,4),(1,0,2),(2,19,3),(2,19,4),(3,5,6),(2,19,5),(2,23,0),(2,23,4),(0,23,6),(1,0,4),(1,4,5),(0,19,6),(1,29,5),(2,30,0),(0,27,2),(2,2,3),(2,2,5),(2,0,2),(1,35,3),(1,35,4),(0,8,1),(0,1,4),(1,39,38),(3,39,6),(1,2,3),(3,8,1),(1,8,3),(0,44,1),(3,0,3),(0,1,3),(2,1,4),(2,8,3),(3,8,3),(1,8,4),(3,0,4),(1,52,5),(2,4,5),(2,51,5),(2,8,4),(1,56,5),(1,8,5),(1,0,3),(0,59,6),(3,52,6),(1,47,8),(2,1,3),(1,39,8),(2,42,8),(2,42,5),(1,3,5),(2,67,0),(1,5,6),(2,3,5),(0,3,6),(1,71,5),(3,3,6),(1,33,5),(1,2,5),(2,75,3),(1,34,3),(1,14,8),(2,67,8),(1,71,8),(1,54,8),(0,0,3),(1,82,2),(3,82,2),(0,59,2),(1,59,4),(2,59,4),(1,87,5),(1,59,5),(2,59,5),(1,60,5),(2,2,4),(3,2,3),(2,0,3),(3,94,2),(1,94,4),(3,46,2),(1,46,5),(0,0,4),(3,99,2),(1,32,3),(1,32,5),(2,27,3),(1,27,5),(2,27,5),(0,42,27),(0,42,1),(0,42,6),(0,75,27),(0,67,27),(2,0,4),(3,111,1),(0,42,112),(3,111,2),(1,111,3),(2,42,111),(1,107,111),(3,52,2),(1,0,5),(0,2,3),(2,42,119),(2,42,4),(1,108,5),(1,93,119),(1,2,4),(2,125,119),(0,125,1),(1,3,4),(2,3,4),(1,129,119),(2,0,5),(3,131,2),(1,131,3),(1,131,4),(2,42,131),(1,93,131),(1,93,5),(2,125,131),(2,125,5),(2,92,5),(1,34,4),(1,129,131),(1,120,0),(1,120,5),(2,144,0),(2,42,0),(1,146,5),(0,107,0),(3,148,2),(1,107,0),(2,150,4),(2,150,5),(0,107,4),(2,107,0),(3,107,0),(1,155,4),(3,153,107),(1,107,4),(1,107,5),(2,159,4),(2,107,5),(0,42,4),(0,123,0),(2,123,0),(1,129,0),(1,129,5),(0,67,2),(1,33,0),(2,168,5),(1,33,4),(2,170,0),(2,170,5),(2,33,4),(2,33,5),(1,174,0),(2,125,0),(1,93,0),(2,177,5),(0,2,4),(1,179,0),(1,179,3),(3,179,3),(1,176,5),(0,127,0),(1,127,0),(2,185,5),(2,127,0),(3,127,0),(2,127,4),(1,189,5),(1,127,5),(2,127,5),(3,54,127),(2,125,3),(1,92,0),(2,195,5),(0,196,6),(1,92,3),(1,92,5),(2,199,0),(1,140,0),(3,2,4),(1,202,0),(2,75,0),(2,75,4),(1,34,0),(2,77,0),(2,77,4),(2,141,0),(1,14,0),(1,14,2),(3,14,2),(1,128,5),(2,213,0),(0,213,1),(2,165,5),(0,165,6),(3,129,2),(2,166,0),(1,18,0),(3,18,2),(2,67,4),(1,222,0),(1,70,0),(3,70,2),(1,54,0),(3,54,2)]
def W_130 : BT Decor := buildWiresBT 8 base_130 steps_130
def autosL_130 : List (List (Nat × Nat)) := [[]]
def autos_130 : BT (List (Nat × Nat)) := btOfList 1 autosL_130
def slicesL_130 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,7),some (subcubeFast 0 2,9),some (subcubeFast 1 2,6),some (subcubeFast 4 0,6),some (subcubeFast 0 4,7),some (subcubeFast 4 2,5),some (subcubeFast 8 0,7),some (subcubeFast 0 8,6),some (subcubeFast 8 2,6),some (subcubeFast 8 4,5),some (subcubeFast 0 12,5),some (subcubeFast 16 0,7),some (subcubeFast 0 16,6),some (subcubeFast 16 2,6),some (subcubeFast 16 4,5),some (subcubeFast 4 16,5),some (subcubeFast 24 0,6),some (subcubeFast 8 16,5),some (subcubeFast 24 2,5),some (subcubeFast 24 4,4),some (subcubeFast 32 0,8),some (subcubeFast 33 0,6),some (subcubeFast 32 2,6),some (subcubeFast 33 2,5),some (subcubeFast 32 4,5),some (subcubeFast 32 8,5),some (subcubeFast 32 12,4),some (subcubeFast 48 0,6),some (subcubeFast 48 2,5),some (subcubeFast 64 0,7),some (subcubeFast 0 64,9),some (subcubeFast 65 0,5),some (subcubeFast 1 64,6),some (subcubeFast 64 2,5),some (subcubeFast 0 66,7),some (subcubeFast 65 2,4),some (subcubeFast 1 66,5),some (subcubeFast 64 4,4),some (subcubeFast 4 64,5),some (subcubeFast 4 66,4),some (subcubeFast 72 0,5),some (subcubeFast 64 8,5),some (subcubeFast 8 64,6),some (subcubeFast 72 2,4),some (subcubeFast 8 66,5),some (subcubeFast 72 4,4),some (subcubeFast 16 64,6),some (subcubeFast 0 80,5),some (subcubeFast 4 80,4),some (subcubeFast 24 64,5),some (subcubeFast 32 64,6),some (subcubeFast 33 64,5)]
def slices_130 : BT (Option (Nat × Nat)) := btOfList 6 slicesL_130
def ps_130 : List PoolSpec := [(3,[]),(21,[]),(2,[]),(0,[]),(1,[]),(7,[]),(6,[]),(12,[]),(11,[]),(30,[]),(29,[]),(4,[]),(26,[]),(10,[]),(35,[]),(31,[]),(25,[]),(15,[]),(32,[]),(40,[]),(20,[]),(16,[]),(9,[]),(17,[]),(19,[]),(1,[(1,0,2),(2,19,3)]),(14,[]),(47,[]),(1,[(1,0,2),(2,19,5),(0,23,6)]),(45,[]),(24,[]),(1,[(1,0,2),(2,19,5)]),(30,[(1,0,2),(2,19,5)]),(23,[]),(51,[]),(23,[(0,19,6)]),(33,[]),(1,[(1,0,2),(0,19,6)]),(1,[(2,2,3),(1,0,2)]),(27,[]),(46,[]),(50,[]),(1,[(1,0,2)]),(30,[(1,0,2)]),(5,[]),(36,[]),(41,[]),(22,[]),(38,[]),(8,[]),(13,[]),(34,[]),(42,[]),(48,[]),(18,[]),(23,[(0,59,6)]),(1,[(1,2,3),(1,0,3),(0,59,6)]),(43,[]),(49,[]),(1,[(1,0,3),(0,59,6)]),(1,[(1,2,3),(1,0,3)]),(37,[]),(30,[(1,3,5),(1,0,3)]),(1,[(1,0,3)]),(30,[(1,0,3)]),(1,[(1,0,4)]),(30,[(1,0,4)]),(30,[(1,3,5),(1,2,3),(2,42,0)]),(1,[(1,2,3),(2,42,0)]),(30,[(1,2,3),(2,42,0)]),(44,[]),(49,[(0,42,1)]),(30,[(1,3,5),(1,2,3),(0,42,1)]),(30,[(1,2,3),(0,42,1)]),(1,[(3,5,6),(1,2,3),(2,42,4)]),(1,[(1,2,3),(2,42,4)]),(30,[(1,2,3),(2,42,4)]),(1,[(1,2,3),(2,42,5)]),(1,[(1,2,3),(0,42,6),(1,108,5)]),(1,[(1,2,3),(0,42,6)]),(1,[(1,2,3),(1,3,5)]),(30,[(1,3,5),(1,2,3)]),(1,[(3,5,6),(1,2,3)]),(1,[(1,2,3)]),(30,[(1,2,3)]),(30,[(2,2,3),(1,33,0),(2,168,5)]),(1,[(2,2,3),(1,33,0)]),(30,[(2,2,3),(1,33,0)]),(1,[(2,2,3),(1,33,5)]),(1,[(3,5,6),(2,2,3)]),(1,[(2,2,3)]),(30,[(2,2,3)]),(1,[(1,2,4),(2,125,0)]),(30,[(1,2,4),(2,125,0)]),(1,[(1,2,4),(1,127,0)]),(1,[(1,2,4),(2,127,0)]),(39,[]),(28,[]),(1,[(1,2,4)]),(30,[(1,2,4),(0,125,1)]),(30,[(1,2,4)]),(30,[(2,2,4),(1,92,0),(2,195,5)]),(1,[(2,2,4),(1,92,0),(2,195,5)]),(1,[(2,2,4),(1,92,0)]),(30,[(2,2,4),(1,92,0)]),(1,[(2,2,4)]),(30,[(2,2,4)]),(1,[(1,2,5),(2,75,3)]),(1,[(1,2,5)]),(1,[(2,2,5),(1,34,3),(2,77,4)]),(1,[(2,2,5),(1,34,3)]),(1,[(2,2,5)]),(30,[(2,2,5)]),(30,[(1,3,5),(2,67,0)]),(1,[(1,3,5)]),(30,[(1,3,5)]),(1,[(3,5,6)])]
def P_130 : BT (Option BoundPool) := buildPoolsBT 7 W_130 R_130 slices_130 ps_130
set_option maxRecDepth 500000 in
lemma gp_130 : goodPairs G_130 pos_130 neg_130 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_130_ok : ∀ x ∈ base_130, faithful pos_130 neg_130 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_130_ok : btAll (fun x => faithful pos_130 neg_130 x ∧ x.1 < 2^128) W_130 := buildWiresBT_faithful base_130_ok
set_option maxRecDepth 500000 in
lemma autos_130_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_130 = G_130) autos_130 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_130_0_ok : sliceDirectCheck 1 0 0 R_130 G_130 R_93 G_93 = true := by decide +kernel
lemma sl_130_0 : Slice R_130 G_130 (subcubeFast 1 0) 7 := slice_fast_direct sl_130_0_ok low_93
lemma sl_130_1_ok : sliceDirectCheck 0 2 0 R_130 G_130 R_94 G_94 = true := by decide +kernel
lemma sl_130_1 : Slice R_130 G_130 (subcubeFast 0 2) 9 := slice_fast_direct sl_130_1_ok low_94
lemma sl_130_2_ok : sliceDirectCheck 1 2 0 R_130 G_130 R_95 G_95 = true := by decide +kernel
lemma sl_130_2 : Slice R_130 G_130 (subcubeFast 1 2) 6 := slice_fast_direct sl_130_2_ok low_95
lemma sl_130_3_ok : sliceDirectCheck 4 0 0 R_130 G_130 R_96 G_96 = true := by decide +kernel
lemma sl_130_3 : Slice R_130 G_130 (subcubeFast 4 0) 6 := slice_fast_direct sl_130_3_ok low_96
lemma sl_130_4_ok : sliceDirectCheck 0 4 0 R_130 G_130 R_97 G_97 = true := by decide +kernel
lemma sl_130_4 : Slice R_130 G_130 (subcubeFast 0 4) 7 := slice_fast_direct sl_130_4_ok low_97
lemma sl_130_5_ok : sliceDirectCheck 4 2 0 R_130 G_130 R_98 G_98 = true := by decide +kernel
lemma sl_130_5 : Slice R_130 G_130 (subcubeFast 4 2) 5 := slice_fast_direct sl_130_5_ok low_98
lemma sl_130_6_ok : sliceDirectCheck 8 0 0 R_130 G_130 R_99 G_99 = true := by decide +kernel
lemma sl_130_6 : Slice R_130 G_130 (subcubeFast 8 0) 7 := slice_fast_direct sl_130_6_ok low_99
lemma sl_130_7_ok : sliceDirectCheck 0 8 0 R_130 G_130 R_100 G_100 = true := by decide +kernel
lemma sl_130_7 : Slice R_130 G_130 (subcubeFast 0 8) 6 := slice_fast_direct sl_130_7_ok low_100
lemma sl_130_8_ok : sliceDirectCheck 8 2 0 R_130 G_130 R_101 G_101 = true := by decide +kernel
lemma sl_130_8 : Slice R_130 G_130 (subcubeFast 8 2) 6 := slice_fast_direct sl_130_8_ok low_101
lemma sl_130_9_ok : sliceDirectCheck 8 4 0 R_130 G_130 R_102 G_102 = true := by decide +kernel
lemma sl_130_9 : Slice R_130 G_130 (subcubeFast 8 4) 5 := slice_fast_direct sl_130_9_ok low_102
lemma sl_130_10_ok : sliceDirectCheck 0 12 0 R_130 G_130 R_103 G_103 = true := by decide +kernel
lemma sl_130_10 : Slice R_130 G_130 (subcubeFast 0 12) 5 := slice_fast_direct sl_130_10_ok low_103
lemma sl_130_11_ok : sliceDirectCheck 16 0 0 R_130 G_130 R_104 G_104 = true := by decide +kernel
lemma sl_130_11 : Slice R_130 G_130 (subcubeFast 16 0) 7 := slice_fast_direct sl_130_11_ok low_104
lemma sl_130_12_ok : sliceDirectCheck 0 16 0 R_130 G_130 R_105 G_105 = true := by decide +kernel
lemma sl_130_12 : Slice R_130 G_130 (subcubeFast 0 16) 6 := slice_fast_direct sl_130_12_ok low_105
lemma sl_130_13_ok : sliceDirectCheck 16 2 0 R_130 G_130 R_106 G_106 = true := by decide +kernel
lemma sl_130_13 : Slice R_130 G_130 (subcubeFast 16 2) 6 := slice_fast_direct sl_130_13_ok low_106
lemma sl_130_14_ok : sliceDirectCheck 16 4 0 R_130 G_130 R_107 G_107 = true := by decide +kernel
lemma sl_130_14 : Slice R_130 G_130 (subcubeFast 16 4) 5 := slice_fast_direct sl_130_14_ok low_107
lemma sl_130_15_ok : sliceDirectCheck 4 16 0 R_130 G_130 R_108 G_108 = true := by decide +kernel
lemma sl_130_15 : Slice R_130 G_130 (subcubeFast 4 16) 5 := slice_fast_direct sl_130_15_ok low_108
lemma sl_130_16_ok : sliceDirectCheck 24 0 0 R_130 G_130 R_109 G_109 = true := by decide +kernel
lemma sl_130_16 : Slice R_130 G_130 (subcubeFast 24 0) 6 := slice_fast_direct sl_130_16_ok low_109
lemma sl_130_17_ok : sliceDirectCheck 8 16 0 R_130 G_130 R_110 G_110 = true := by decide +kernel
lemma sl_130_17 : Slice R_130 G_130 (subcubeFast 8 16) 5 := slice_fast_direct sl_130_17_ok low_110
lemma sl_130_18_ok : sliceDirectCheck 24 2 0 R_130 G_130 R_111 G_111 = true := by decide +kernel
lemma sl_130_18 : Slice R_130 G_130 (subcubeFast 24 2) 5 := slice_fast_direct sl_130_18_ok low_111
lemma sl_130_19_ok : sliceDirectCheck 24 4 0 R_130 G_130 R_112 G_112 = true := by decide +kernel
lemma sl_130_19 : Slice R_130 G_130 (subcubeFast 24 4) 4 := slice_fast_direct sl_130_19_ok low_112
lemma sl_130_20_ok : sliceDirectCheck 32 0 0 R_130 G_130 R_113 G_113 = true := by decide +kernel
lemma sl_130_20 : Slice R_130 G_130 (subcubeFast 32 0) 8 := slice_fast_direct sl_130_20_ok low_113
lemma sl_130_21_ok : sliceDirectCheck 33 0 0 R_130 G_130 R_114 G_114 = true := by decide +kernel
lemma sl_130_21 : Slice R_130 G_130 (subcubeFast 33 0) 6 := slice_fast_direct sl_130_21_ok low_114
lemma sl_130_22_ok : sliceDirectCheck 32 2 0 R_130 G_130 R_115 G_115 = true := by decide +kernel
lemma sl_130_22 : Slice R_130 G_130 (subcubeFast 32 2) 6 := slice_fast_direct sl_130_22_ok low_115
lemma sl_130_23_ok : sliceDirectCheck 33 2 0 R_130 G_130 R_116 G_116 = true := by decide +kernel
lemma sl_130_23 : Slice R_130 G_130 (subcubeFast 33 2) 5 := slice_fast_direct sl_130_23_ok low_116
lemma sl_130_24_ok : sliceDirectCheck 32 4 0 R_130 G_130 R_117 G_117 = true := by decide +kernel
lemma sl_130_24 : Slice R_130 G_130 (subcubeFast 32 4) 5 := slice_fast_direct sl_130_24_ok low_117
lemma sl_130_25_ok : sliceDirectCheck 32 8 0 R_130 G_130 R_118 G_118 = true := by decide +kernel
lemma sl_130_25 : Slice R_130 G_130 (subcubeFast 32 8) 5 := slice_fast_direct sl_130_25_ok low_118
lemma sl_130_26_ok : sliceDirectCheck 32 12 0 R_130 G_130 R_119 G_119 = true := by decide +kernel
lemma sl_130_26 : Slice R_130 G_130 (subcubeFast 32 12) 4 := slice_fast_direct sl_130_26_ok low_119
lemma sl_130_27_ok : sliceDirectCheck 48 0 0 R_130 G_130 R_120 G_120 = true := by decide +kernel
lemma sl_130_27 : Slice R_130 G_130 (subcubeFast 48 0) 6 := slice_fast_direct sl_130_27_ok low_120
lemma sl_130_28_ok : sliceDirectCheck 48 2 0 R_130 G_130 R_121 G_121 = true := by decide +kernel
lemma sl_130_28 : Slice R_130 G_130 (subcubeFast 48 2) 5 := slice_fast_direct sl_130_28_ok low_121
lemma sl_130_29_ok : sliceDirectCheck 64 0 0 R_130 G_130 R_122 G_122 = true := by decide +kernel
lemma sl_130_29 : Slice R_130 G_130 (subcubeFast 64 0) 7 := slice_fast_direct sl_130_29_ok low_122
lemma sl_130_30_ok : sliceDirectCheck 0 64 0 R_130 G_130 R_92 G_92 = true := by decide +kernel
lemma sl_130_30 : Slice R_130 G_130 (subcubeFast 0 64) 9 := slice_fast_direct sl_130_30_ok low_92
lemma sl_130_31_ok : sliceDirectCheck 65 0 0 R_130 G_130 R_123 G_123 = true := by decide +kernel
lemma sl_130_31 : Slice R_130 G_130 (subcubeFast 65 0) 5 := slice_fast_direct sl_130_31_ok low_123
lemma sl_130_32_ok : sliceDirectCheck 1 64 0 R_130 G_130 R_73 G_73 = true := by decide +kernel
lemma sl_130_32 : Slice R_130 G_130 (subcubeFast 1 64) 6 := slice_fast_direct sl_130_32_ok low_73
lemma sl_130_33_ok : sliceDirectCheck 64 2 0 R_130 G_130 R_124 G_124 = true := by decide +kernel
lemma sl_130_33 : Slice R_130 G_130 (subcubeFast 64 2) 5 := slice_fast_direct sl_130_33_ok low_124
lemma sl_130_34_ok : sliceDirectCheck 0 66 0 R_130 G_130 R_74 G_74 = true := by decide +kernel
lemma sl_130_34 : Slice R_130 G_130 (subcubeFast 0 66) 7 := slice_fast_direct sl_130_34_ok low_74
lemma sl_130_35_ok : sliceDirectCheck 65 2 0 R_130 G_130 R_125 G_125 = true := by decide +kernel
lemma sl_130_35 : Slice R_130 G_130 (subcubeFast 65 2) 4 := slice_fast_direct sl_130_35_ok low_125
lemma sl_130_36_ok : sliceDirectCheck 1 66 0 R_130 G_130 R_75 G_75 = true := by decide +kernel
lemma sl_130_36 : Slice R_130 G_130 (subcubeFast 1 66) 5 := slice_fast_direct sl_130_36_ok low_75
lemma sl_130_37_ok : sliceDirectCheck 64 4 8 R_130 G_130 R_126 G_126 = true := by decide +kernel
lemma sl_130_37 : Slice R_130 G_130 (subcubeFast 64 4) 4 := slice_fast_direct sl_130_37_ok low_126
lemma sl_130_38_ok : sliceDirectCheck 4 64 0 R_130 G_130 R_76 G_76 = true := by decide +kernel
lemma sl_130_38 : Slice R_130 G_130 (subcubeFast 4 64) 5 := slice_fast_direct sl_130_38_ok low_76
lemma sl_130_39_ok : sliceDirectCheck 4 66 0 R_130 G_130 R_77 G_77 = true := by decide +kernel
lemma sl_130_39 : Slice R_130 G_130 (subcubeFast 4 66) 4 := slice_fast_direct sl_130_39_ok low_77
lemma sl_130_40_ok : sliceDirectCheck 72 0 0 R_130 G_130 R_127 G_127 = true := by decide +kernel
lemma sl_130_40 : Slice R_130 G_130 (subcubeFast 72 0) 5 := slice_fast_direct sl_130_40_ok low_127
lemma sl_130_41_ok : sliceDirectCheck 64 8 0 R_130 G_130 R_128 G_128 = true := by decide +kernel
lemma sl_130_41 : Slice R_130 G_130 (subcubeFast 64 8) 5 := slice_fast_direct sl_130_41_ok low_128
lemma sl_130_42_ok : sliceDirectCheck 8 64 0 R_130 G_130 R_78 G_78 = true := by decide +kernel
lemma sl_130_42 : Slice R_130 G_130 (subcubeFast 8 64) 6 := slice_fast_direct sl_130_42_ok low_78
lemma sl_130_43_ok : sliceDirectCheck 72 2 0 R_130 G_130 R_129 G_129 = true := by decide +kernel
lemma sl_130_43 : Slice R_130 G_130 (subcubeFast 72 2) 4 := slice_fast_direct sl_130_43_ok low_129
lemma sl_130_44_ok : sliceDirectCheck 8 66 0 R_130 G_130 R_79 G_79 = true := by decide +kernel
lemma sl_130_44 : Slice R_130 G_130 (subcubeFast 8 66) 5 := slice_fast_direct sl_130_44_ok low_79
lemma sl_130_45_ok : sliceDirectCheck 72 4 0 R_130 G_130 R_126 G_126 = true := by decide +kernel
lemma sl_130_45 : Slice R_130 G_130 (subcubeFast 72 4) 4 := slice_fast_direct sl_130_45_ok low_126
lemma sl_130_46_ok : sliceDirectCheck 16 64 0 R_130 G_130 R_80 G_80 = true := by decide +kernel
lemma sl_130_46 : Slice R_130 G_130 (subcubeFast 16 64) 6 := slice_fast_direct sl_130_46_ok low_80
lemma sl_130_47_ok : sliceDirectCheck 0 80 0 R_130 G_130 R_81 G_81 = true := by decide +kernel
lemma sl_130_47 : Slice R_130 G_130 (subcubeFast 0 80) 5 := slice_fast_direct sl_130_47_ok low_81
lemma sl_130_48_ok : sliceDirectCheck 4 80 0 R_130 G_130 R_83 G_83 = true := by decide +kernel
lemma sl_130_48 : Slice R_130 G_130 (subcubeFast 4 80) 4 := slice_fast_direct sl_130_48_ok low_83
lemma sl_130_49_ok : sliceDirectCheck 24 64 0 R_130 G_130 R_84 G_84 = true := by decide +kernel
lemma sl_130_49 : Slice R_130 G_130 (subcubeFast 24 64) 5 := slice_fast_direct sl_130_49_ok low_84
lemma sl_130_50_ok : sliceDirectCheck 32 64 0 R_130 G_130 R_87 G_87 = true := by decide +kernel
lemma sl_130_50 : Slice R_130 G_130 (subcubeFast 32 64) 6 := slice_fast_direct sl_130_50_ok low_87
lemma sl_130_51_ok : sliceDirectCheck 33 64 0 R_130 G_130 R_88 G_88 = true := by decide +kernel
lemma sl_130_51 : Slice R_130 G_130 (subcubeFast 33 64) 5 := slice_fast_direct sl_130_51_ok low_88
set_option maxRecDepth 500000 in
lemma slices_130_ok : btAll (fun o => ∀ p, o = some p → Slice R_130 G_130 p.1 p.2) slices_130 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_130 G_130 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_130_0) (forall_cons (fun _ h => by cases h; exact sl_130_1) (forall_cons (fun _ h => by cases h; exact sl_130_2) (forall_cons (fun _ h => by cases h; exact sl_130_3) (forall_cons (fun _ h => by cases h; exact sl_130_4) (forall_cons (fun _ h => by cases h; exact sl_130_5) (forall_cons (fun _ h => by cases h; exact sl_130_6) (forall_cons (fun _ h => by cases h; exact sl_130_7) (forall_cons (fun _ h => by cases h; exact sl_130_8) (forall_cons (fun _ h => by cases h; exact sl_130_9) (forall_cons (fun _ h => by cases h; exact sl_130_10) (forall_cons (fun _ h => by cases h; exact sl_130_11) (forall_cons (fun _ h => by cases h; exact sl_130_12) (forall_cons (fun _ h => by cases h; exact sl_130_13) (forall_cons (fun _ h => by cases h; exact sl_130_14) (forall_cons (fun _ h => by cases h; exact sl_130_15) (forall_cons (fun _ h => by cases h; exact sl_130_16) (forall_cons (fun _ h => by cases h; exact sl_130_17) (forall_cons (fun _ h => by cases h; exact sl_130_18) (forall_cons (fun _ h => by cases h; exact sl_130_19) (forall_cons (fun _ h => by cases h; exact sl_130_20) (forall_cons (fun _ h => by cases h; exact sl_130_21) (forall_cons (fun _ h => by cases h; exact sl_130_22) (forall_cons (fun _ h => by cases h; exact sl_130_23) (forall_cons (fun _ h => by cases h; exact sl_130_24) (forall_cons (fun _ h => by cases h; exact sl_130_25) (forall_cons (fun _ h => by cases h; exact sl_130_26) (forall_cons (fun _ h => by cases h; exact sl_130_27) (forall_cons (fun _ h => by cases h; exact sl_130_28) (forall_cons (fun _ h => by cases h; exact sl_130_29) (forall_cons (fun _ h => by cases h; exact sl_130_30) (forall_cons (fun _ h => by cases h; exact sl_130_31) (forall_cons (fun _ h => by cases h; exact sl_130_32) (forall_cons (fun _ h => by cases h; exact sl_130_33) (forall_cons (fun _ h => by cases h; exact sl_130_34) (forall_cons (fun _ h => by cases h; exact sl_130_35) (forall_cons (fun _ h => by cases h; exact sl_130_36) (forall_cons (fun _ h => by cases h; exact sl_130_37) (forall_cons (fun _ h => by cases h; exact sl_130_38) (forall_cons (fun _ h => by cases h; exact sl_130_39) (forall_cons (fun _ h => by cases h; exact sl_130_40) (forall_cons (fun _ h => by cases h; exact sl_130_41) (forall_cons (fun _ h => by cases h; exact sl_130_42) (forall_cons (fun _ h => by cases h; exact sl_130_43) (forall_cons (fun _ h => by cases h; exact sl_130_44) (forall_cons (fun _ h => by cases h; exact sl_130_45) (forall_cons (fun _ h => by cases h; exact sl_130_46) (forall_cons (fun _ h => by cases h; exact sl_130_47) (forall_cons (fun _ h => by cases h; exact sl_130_48) (forall_cons (fun _ h => by cases h; exact sl_130_49) (forall_cons (fun _ h => by cases h; exact sl_130_50) (forall_cons (fun _ h => by cases h; exact sl_130_51) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_130_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_130 G_130 c) P_130 := buildPoolsBT_sound slices_130_ok
def bk_130_init : BT (List (List Nat)) := BT.empty
lemma bk_130_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 (0 - 1) xs.toFinset) bk_130_init := trivial
def nodes_130_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_0 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_init 0 nodes_130_0 = true := by decide +kernel
def bk_130_0 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_0
set_option maxRecDepth 500000 in
lemma bk_130_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 0 xs.toFinset) bk_130_0 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_init_ok chk_130_0
def nodes_130_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_1 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_0 1 nodes_130_1 = true := by decide +kernel
def bk_130_1 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_1
set_option maxRecDepth 500000 in
lemma bk_130_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 1 xs.toFinset) bk_130_1 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_0_ok chk_130_1
def nodes_130_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_2 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_1 2 nodes_130_2 = true := by decide +kernel
def bk_130_2 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_2
set_option maxRecDepth 500000 in
lemma bk_130_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 2 xs.toFinset) bk_130_2 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_1_ok chk_130_2
def nodes_130_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_3 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_2 3 nodes_130_3 = true := by decide +kernel
def bk_130_3 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_3
set_option maxRecDepth 500000 in
lemma bk_130_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 3 xs.toFinset) bk_130_3 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_2_ok chk_130_3
def nodes_130_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_4 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_3 4 nodes_130_4 = true := by decide +kernel
def bk_130_4 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_4
set_option maxRecDepth 500000 in
lemma bk_130_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 4 xs.toFinset) bk_130_4 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_3_ok chk_130_4
def nodes_130_5 : List NodeSpec := [([12,10,0,1,2,4],[12],[]),([13,12,9,1,2,4],[],[]),([53,40,0,2,3,6],[],[]),([69,67,157,107,0,2],[],[]),([72,157,107,0,2,6],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_5 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_4 5 nodes_130_5 = true := by decide +kernel
def bk_130_5 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_5
set_option maxRecDepth 500000 in
lemma bk_130_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 5 xs.toFinset) bk_130_5 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_4_ok chk_130_5
def nodes_130_6 : List NodeSpec := [([11,10,0,1,2,4,5],[13],[0]),([12,9,0,1,2,4],[14,15,16,12],[0]),([31,30,1,2,3,4,5],[],[]),([40,39,0,2,3,5,6],[],[]),([41,39,38,0,2,3,5],[],[]),([42,39,38,0,3,5,6],[],[]),([39,45,0,2,3,5,6],[],[]),([52,40,0,2,3,5,6],[],[0]),([54,40,0,2,3,5,6],[],[]),([22,40,0,2,3,4,5],[],[]),([53,51,0,1,2,3,6],[],[0]),([42,60,8,0,1,4,5],[],[]),([68,42,8,1,4,5,6],[],[]),([69,67,42,8,0,1,4],[],[]),([72,42,8,0,1,4,6],[],[]),([13,91,1,2,3,4,5],[],[]),([92,42,60,0,1,4,5],[],[]),([113,0,2,3,4,5,6],[],[]),([117,0,2,3,4,5,6],[],[]),([123,119,0,1,2,3,4],[],[]),([28,127,131,0,2,3,6],[],[]),([149,107,0,3,4,5,6],[],[]),([151,107,0,2,3,5,6],[],[]),([152,107,0,2,3,4,6],[],[]),([153,150,0,2,3,5,6],[50],[]),([153,154,0,2,3,5,6],[],[]),([156,107,0,2,3,5,6],[],[]),([157,107,0,2,3,5,6],[],[]),([67,153,107,0,2,5,6],[71],[]),([22,153,107,0,2,3,5],[],[]),([67,157,107,0,2,5,6],[],[0]),([70,157,107,0,2,5,6],[],[]),([71,157,107,0,2,5,6],[],[0]),([73,157,107,0,2,5,6],[],[]),([69,157,107,0,2,3,5],[],[0]),([22,157,107,0,2,3,5],[],[]),([160,107,0,2,3,5,6],[],[]),([163,123,1,2,3,4,5],[],[]),([164,123,1,2,3,4,5],[],[]),([28,123,0,1,2,3,4],[],[]),([186,127,0,2,3,4,6],[],[]),([190,127,0,2,3,5,6],[],[]),([22,189,127,0,2,3,5],[],[]),([193,127,0,2,3,5,6],[],[]),([197,196,0,1,2,3,4],[],[]),([22,196,0,1,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_6 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_5 6 nodes_130_6 = true := by decide +kernel
def bk_130_6 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_6
set_option maxRecDepth 500000 in
lemma bk_130_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 6 xs.toFinset) bk_130_6 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_5_ok chk_130_6
def nodes_130_7 : List NodeSpec := [([10,9,0,1,2,4,5,6],[13,0],[0]),([11,9,0,1,2,4,5],[15,14,5,16,13],[0]),([14,9,0,1,2,4,5,6],[13,0,19],[]),([17,0,1,2,3,4,5,6],[11,3],[]),([22,21,0,1,2,3,4,5],[],[]),([24,23,0,1,2,3,4,6],[1],[]),([25,23,0,1,2,3,4,6],[],[]),([26,23,0,1,2,3,4],[28,29,30],[]),([27,23,0,1,2,3,4,6],[],[]),([28,23,0,1,2,3,4,6],[11],[]),([22,23,0,1,2,3,4],[30,33,9],[]),([30,0,1,2,3,4,5],[34,35,10,12],[0]),([27,29,0,1,2,3,4,5],[],[]),([28,29,0,1,2,3,4,5],[],[]),([32,19,0,1,3,4,5,6],[13],[]),([39,38,0,2,3,5,6],[44,45,33],[0]),([42,38,0,1,3,4,5,6],[],[0]),([42,43,0,1,3,4,5,6],[],[]),([45,0,1,2,3,4,5,6],[],[0]),([46,44,0,1,2,4,5,6],[],[]),([47,44,0,1,2,4,5,6],[],[]),([39,44,0,1,2,3,5,6],[4],[0]),([48,44,0,1,2,3,5,6],[],[]),([40,0,2,3,4,5,6],[44,7,23,27],[0]),([40,0,1,2,3,4,5,6],[4,7],[0]),([55,0,1,2,3,4,5,6],[],[]),([52,51,0,1,2,3,5,6],[],[0]),([39,51,0,1,2,3,5,6],[4],[0]),([54,51,0,1,2,3,5,6],[],[0]),([22,51,0,1,2,3,4,5],[47],[0]),([57,0,1,2,3,4,5,6],[],[]),([22,56,0,1,2,3,4,5],[],[]),([60,8,0,1,2,3,4,5],[5,19],[0]),([42,59,8,0,1,4,5,6],[3],[0]),([42,46,8,0,1,4,5,6],[],[]),([53,8,0,1,2,3,4,6],[8],[0]),([61,8,0,1,2,3,4,5],[],[]),([62,0,1,2,3,4,5,6],[],[]),([42,47,8,0,1,4,5,6],[],[]),([42,63,8,0,1,4,5,6],[],[]),([64,39,0,1,2,3,5,6],[4],[0]),([41,39,8,0,1,2,3,5],[50],[0]),([42,39,8,0,1,3,5,6],[],[0]),([64,0,1,2,3,4,5,6],[7,4],[]),([41,8,0,1,2,3,4,5],[],[]),([42,48,8,0,1,3,5,6],[],[]),([65,8,0,1,3,4,5,6],[3],[]),([66,8,0,1,3,4,5,6],[],[]),([67,42,8,0,1,4,5,6],[0],[0]),([70,42,8,0,1,4,5,6],[],[]),([71,42,8,0,1,4,5,6],[],[0]),([73,42,8,0,1,4,5,6],[],[]),([69,42,8,0,1,3,4,5],[],[0]),([22,42,8,0,1,3,4,5],[],[]),([74,8,0,1,3,4,5,6],[],[]),([22,33,8,0,1,3,4,5],[1],[]),([76,8,0,1,3,4,5,6],[],[]),([77,8,0,1,3,4,5,6],[],[]),([78,0,1,2,3,4,5,6],[11],[]),([79,0,1,2,3,4,5,6],[3],[]),([68,8,1,2,3,4,5,6],[11],[0]),([69,67,8,0,1,2,3,4],[16,52],[0]),([80,0,1,2,3,4,5,6],[],[]),([72,8,0,1,2,3,4,6],[46,6,52],[0]),([81,0,1,2,3,4,5,6],[],[]),([88,0,1,2,3,4,5,6],[],[]),([22,87,0,1,2,3,4,5],[],[]),([60,87,0,1,2,3,4,5],[],[]),([28,90,0,1,2,3,4,6],[5],[]),([91,0,1,2,3,4,5],[34,55,16,12,10],[0]),([27,60,0,1,2,3,4,5],[19,5],[]),([42,60,0,1,2,4,5],[5,13,56,16],[0]),([93,60,0,1,2,4,5],[5,12,57],[]),([92,60,0,1,2,3,4,5],[5,19],[0]),([28,60,0,1,2,3,4,5],[],[]),([92,42,59,0,1,4,5,6],[17],[0]),([42,98,0,1,2,4,5,6],[0,52],[]),([34,98,0,1,2,3,4,6],[11],[]),([66,46,0,1,2,4,5,6],[],[]),([77,46,0,1,2,4,5,6],[],[]),([101,0,1,2,4,5,6],[5,13,0,44,16],[]),([102,0,1,2,3,4,5,6],[48],[]),([22,32,0,1,2,3,4,5],[16,19],[]),([106,0,1,2,3,4,5,6],[11,0],[]),([107,27,0,2,3,4,5,6],[],[]),([108,27,0,1,2,3,4,5],[],[]),([109,0,1,2,3,4,5,6],[],[]),([110,0,1,2,3,4,5,6],[],[]),([42,112,0,2,3,4,5,6],[2,50,7,15,18],[0]),([42,114,0,1,3,4,5,6],[7,15],[]),([116,0,1,2,3,4,5,6],[4,11],[0]),([107,111,0,2,3,4,5,6],[],[0]),([121,0,1,2,3,4,5,6],[],[]),([107,119,0,2,3,4,5,6],[],[]),([122,119,0,1,2,3,5,6],[],[]),([108,119,0,1,2,3,4,5],[],[0]),([124,0,1,2,3,4,5,6],[],[]),([126,0,1,2,3,4,5,6],[],[]),([127,119,0,2,3,4,5,6],[],[]),([130,0,1,2,3,4,5,6],[10,9],[]),([42,132,0,1,3,4,5,6],[],[]),([135,0,1,2,3,4,5,6],[],[]),([107,131,0,2,3,4,5,6],[],[]),([122,131,0,1,2,3,5,6],[],[]),([66,131,0,1,2,3,4,6],[11],[]),([136,0,1,2,3,4,5,6],[],[]),([137,131,0,1,2,3,4,6],[11],[]),([138,0,1,2,3,4,5,6],[],[]),([127,131,0,2,3,4,5,6],[],[0]),([139,131,0,1,2,3,4,6],[11],[]),([28,125,131,0,1,2,3,6],[20],[0]),([140,131,0,1,2,3,4,6],[26],[]),([141,131,0,1,2,3,4,6],[],[]),([142,0,1,2,3,4,5,6],[10,9],[]),([28,129,131,0,1,2,3,6],[],[]),([145,0,1,2,3,4,5,6],[],[]),([147,0,1,2,3,4,5,6],[11],[]),([67,146,0,1,2,4,5,6],[67],[]),([70,146,0,1,2,4,5,6],[],[]),([22,146,0,1,2,3,4,5],[],[]),([148,107,0,2,3,4,5,6],[11,5,49],[0]),([150,107,0,2,3,4,5,6],[49,11,5,26,30,46,70],[0]),([154,107,0,2,3,4,5,6],[],[0]),([155,107,0,2,3,4,5,6],[26],[0]),([153,107,0,2,3,5,6],[26,54,71],[0]),([158,107,0,2,3,4,5,6],[],[0]),([157,107,0,2,3,5,6],[26],[0]),([157,107,0,2,3,4,5,6],[26],[]),([159,107,0,2,3,4,5,6],[26],[0]),([161,107,0,2,3,4,5,6],[],[]),([67,107,0,2,4,5,6],[72,5,49,61,30],[0]),([70,107,0,2,4,5,6],[16,5,49,54],[0]),([28,107,0,2,3,4,5,6],[],[]),([22,107,0,2,3,4,5],[61,46,30],[0]),([22,122,0,1,2,3,5],[74,46,30],[]),([22,122,0,1,2,3,4,5],[],[]),([123,0,1,2,3,4,5],[30,78,10,16],[0]),([28,108,0,1,2,3,4,5],[],[0]),([129,92,42,0,1,5,6],[22,54,53,29],[]),([67,92,42,0,1,4,5,6],[0,17,21,58],[]),([22,92,42,0,1,3,4,5],[39,29],[]),([165,42,0,1,2,4,5,6],[61],[]),([166,42,0,1,2,4,5,6],[0,21,52],[]),([68,42,0,1,2,4,5,6],[0],[0]),([167,42,0,1,4,5,6],[5,0,13,44,30],[]),([169,0,1,2,3,4,5,6],[85],[]),([171,0,1,2,3,4,5,6],[9,10],[]),([172,0,1,2,3,4,5,6],[],[]),([175,0,1,2,3,4,5,6],[],[]),([176,33,0,1,3,4,5,6],[],[]),([127,33,0,3,4,5,6],[54,12,44,11,17],[]),([22,92,33,0,1,3,4,5],[39],[]),([178,0,1,2,3,4,5,6],[],[]),([67,177,0,1,2,4,5,6],[52],[]),([22,177,0,1,2,3,4,5],[],[]),([68,93,0,1,2,4,5,6],[],[]),([183,0,1,2,3,4,5,6],[],[]),([28,176,0,1,2,3,5,6],[20],[]),([54,176,0,1,2,3,5,6],[],[]),([22,176,0,1,2,3,4,5],[],[]),([184,127,0,2,3,4,5,6],[],[]),([185,127,0,2,3,4,5,6],[50,11,22,13,7,30,29,27,94],[0]),([187,127,0,2,3,4,5,6],[95],[]),([188,127,0,2,3,4,5,6],[7,50],[]),([189,127,0,2,3,5,6],[44,50,23,96],[0]),([191,127,0,2,3,4,5,6],[50,7],[]),([192,127,0,2,3,4,5,6],[50,44],[]),([28,127,0,2,3,5,6],[97,44,23],[0]),([54,127,0,2,3,5,6],[50,30,44,7,26,54],[0]),([22,127,0,2,3,4,5],[29,30,97],[0]),([196,0,1,2,3,4,6],[101,26,102],[0]),([196,0,1,2,3,4,5,6],[10,9,101],[0]),([22,195,0,1,2,3,4,5],[41,10],[0]),([200,0,1,2,3,4,5,6],[],[]),([201,0,1,2,3,4,5,6],[26,10,9],[]),([207,0,1,2,3,4,5,6],[],[]),([208,0,1,2,3,5,6],[30,7,109],[]),([209,0,1,2,3,4,5,6],[8],[]),([214,0,1,2,3,4,5,6],[],[]),([215,0,2,3,4,5,6],[54,16,7,5],[]),([216,0,1,2,3,4,5,6],[10,9],[]),([217,165,0,1,2,3,4,5],[9],[]),([28,165,0,1,2,3,5,6],[20],[]),([22,165,0,1,2,3,4,5],[10,41],[]),([219,0,1,2,3,4,5,6],[],[]),([223,0,1,2,3,4,5,6],[8,10,9],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_7 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_6 7 nodes_130_7 = true := by decide +kernel
def bk_130_7 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_7
set_option maxRecDepth 500000 in
lemma bk_130_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 7 xs.toFinset) bk_130_7 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_6_ok chk_130_7
def nodes_130_8 : List NodeSpec := [([8,0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7,8,9,10,11],[]),([9,0,1,2,4,5,6],[3,2,1,0,5,13,17,18,15],[0]),([9,0,1,2,3,4,5,6],[5,3,2,1,0,11,8,10,9,7,20,13,17,15,18],[0]),([15,0,1,2,4,5,6],[3,2,6,0,21,22,1],[]),([16,0,1,2,3,4,5,6],[3,2,7,0,1,11,6,5,20,10,9,18],[]),([14,7,0,1,2,3,4,5,6],[3,6,11,0],[0]),([18,7,0,1,2,3,4,5,6],[3,23,5],[]),([20,0,1,2,3,4,5,6],[22,5,3,16,0,24,25],[]),([21,0,1,2,3,4,5,6],[26,7,3,0,17,27],[0]),([23,0,1,2,3,4,6],[30,31,1,22,13,26,29,32,11],[0]),([23,0,1,2,3,4,5,6],[1,33,3,11,10,30,32,6,5,8,7,9,13,22,26],[0]),([29,0,1,2,3,4,5],[10,11,15,36,13,22,26,34,37,14],[0]),([27,19,0,1,2,3,4,5,6],[8,11,0,7,1,18],[0]),([33,19,0,1,3,4,5,6],[22,38,12,3,13,0,17],[]),([34,19,0,1,3,4,5,6],[1,33,13,11,0],[]),([28,19,0,1,2,3,4,5,6],[39,7,11,40],[0]),([22,19,0,1,2,3,4,5],[30,33,10,41,12,18,1,39],[0]),([36,0,1,2,3,4,5,6],[3,2,22,5,11,0,1],[]),([37,0,1,2,3,4,5,6],[3,26,7,2,11,0,6,5,1],[]),([38,0,1,2,3,4,5,6],[0,2,33,5,6,7,8,9,10,17],[0]),([43,0,1,2,3,4,5,6],[2,44,3,33,0,6,5,8,7,20,10,9],[0]),([44,0,1,2,3,4,5,6],[5,3,11,16,4,8,7,20,10,9,0,17,46],[0]),([44,8,0,1,2,3,4,5,6],[0,6,11,3],[]),([49,0,1,2,3,4,5,6],[0,16,44,9,10,22,4,5,7,8],[]),([50,8,0,1,2,3,4,5,6],[0,5,11,3],[]),([51,0,1,2,3,4,5,6],[7,3,11,4,23,6,5,20,10,9,0,27],[0]),([56,0,1,2,3,4,5,6],[0,44,26,4,5,6,7,20,9,10,23,48],[0]),([58,0,1,2,3,4,5,6],[33,3,11,6,5,8,7,0,10,9,17],[]),([58,8,0,1,2,3,4,5,6],[0,20,11,3],[]),([24,0,1,2,3,4,5,6],[0,1,44,4,5,6,7,8,9,10],[]),([59,8,0,1,2,3,4,5,6],[0,11,18,5,6],[0]),([46,8,0,1,2,3,4,5,6],[0,11,6],[0]),([52,8,0,1,2,3,4,5,6],[0,11,1,18,8],[0]),([47,8,0,1,2,3,4,5,6],[0,6,11],[0]),([63,8,0,1,2,3,4,5,6],[0,49,5],[0]),([39,8,0,1,2,3,5,6],[44,45,33,8,17,49],[0]),([39,8,0,1,2,3,4,5,6],[8,17,0,18,44],[0]),([48,8,0,1,2,3,5,6],[44,33,2,50,7,17,49,51,36],[0]),([42,8,0,1,3,4,5,6],[11,0,6,23,17,3],[0]),([33,8,0,1,3,4,5,6],[0,3,44,11,6,17,48],[0]),([75,8,0,1,3,4,5,6],[1,11,33],[0]),([34,8,0,1,3,4,5,6],[0,3,1,44,11,20],[0]),([14,8,0,1,2,3,4,5,6],[0,6,11],[0]),([18,8,0,1,2,3,4,5,6],[0,23,5],[]),([67,8,0,1,2,3,4,5,6],[0,5,3,11,6],[0]),([70,8,0,1,2,3,4,5,6],[0,16,6,11],[0]),([71,8,0,1,2,3,4,5,6],[0,6,46,11,1,9],[0]),([73,8,0,1,2,3,4,5,6],[0,52,5],[0]),([54,8,0,1,2,3,4,5,6],[0,8],[0]),([69,8,0,1,2,3,4,5],[18,1,33,48,30,16,52,27,39],[0]),([22,8,0,1,2,3,4,5],[33,18,41,30,10,19,16,39],[0]),([83,0,1,3,4,5,6],[3,2,11,6,1,26,21],[]),([84,0,1,3,4,5,6],[3,2,6,0,21,22,1],[]),([84,0,1,2,3,4,5,6],[0,22,3,2,6,1,11],[]),([85,0,1,2,3,4,5,6],[0,13,3,6,44,12,4],[]),([86,0,1,2,3,4,5,6],[5,21,54,16,10,9,0,11,20],[]),([87,0,1,2,3,4,5,6],[7,54,3,6,4,11,0,20,9,10,17,27],[0]),([87,59,0,1,2,3,4,5,6],[5,8,27],[0]),([89,0,1,2,3,4,5,6],[5,1,33,10,9,0,11,8,7,13],[]),([90,0,1,2,3,4,5,6],[33,3,6,16,10,0,11,8,7,5,9,12],[0]),([60,0,1,2,3,4,5],[10,13,15,36,19,58,34,59,14,12],[0]),([60,59,0,1,2,3,4,5],[16,18,59,13,9,19,58],[0]),([27,59,0,1,2,3,4,5,6],[6,5,8,7,18],[0]),([42,59,0,1,2,4,5,6],[5,3,60,16,6,13,0,17,61],[0]),([93,59,0,1,2,4,5,6],[13,6,12,49,3,17,61],[0]),([92,59,0,1,2,3,4,5,6],[0,5,26,6,7,48],[0]),([67,59,0,1,2,4,5,6],[5,33,3,13,6,62,21],[]),([70,59,0,1,2,4,5,6],[1,6,49,22,21,16,13],[]),([28,59,0,1,2,3,4,5,6],[39,7,5,40],[0]),([22,59,0,1,2,3,4,5],[16,33,10,12,41,18,1,39],[0]),([95,0,1,2,3,4,5,6],[0,3,13,2,5,1,11],[]),([59,0,1,2,3,4,5,6],[5,6,2,1,0,11,8,10,9,7,20],[]),([96,0,1,2,3,4,5,6],[3,2,7,5,1,0,11,6,20,10,9,17,21],[]),([92,94,0,1,2,3,4,5,6],[3,26,0,7],[]),([97,0,1,2,3,4,5,6],[22,0,3,44,48,29],[]),([98,0,1,2,3,4,5,6],[1,49,3,5,0,11,8,7,10,9,52,21],[0]),([42,46,0,1,2,4,5,6],[22,49,3,5,17,61,21,52,29],[0]),([34,46,0,1,2,3,4,5,6],[30,0,6],[0]),([67,46,0,1,2,4,5,6],[1,6,22,49,52,13,21],[]),([22,46,0,1,2,3,4,5],[19,1,33,10,29,58,47,30],[]),([100,0,1,2,3,4,5,6],[0,3,2,26,8,1,5,6,11],[]),([32,0,1,2,3,4,5,6],[0,3,8,44,6,4,5,20,9,10,7,48],[0]),([103,0,1,2,3,4,5,6],[5,23,3,8,16,4,21],[]),([104,0,1,2,3,4,5,6],[7,1,33,0,11,6,5,10,9],[]),([105,0,1,2,3,4,5,6],[33,3,8,0,11,6,5,7,10,9,17],[]),([105,27,0,1,2,3,4,5,6],[7,20,8,3],[]),([42,27,0,1,2,3,4,5,6],[11,7,2,8,18,23,5,6],[0]),([75,27,0,1,2,3,4,5,6],[11,7],[0]),([67,27,0,1,2,3,4,5,6],[5,7,6,58],[0]),([28,27,0,1,2,3,5,6],[7,33,3,39,17,21],[]),([54,27,0,1,2,3,5,6],[8,1,50,26,21,18],[]),([22,27,0,1,2,3,4,5],[34,33,41,39,10,30,19,16],[0]),([112,0,2,3,4,5,6],[3,2,17,1,23,18],[0]),([114,0,1,2,3,4,5,6],[0,3,2,1,7,5,6,11,9,10,15],[0]),([115,0,1,2,3,4,5,6],[5,3,23,2,0,11,6,7,1],[]),([27,0,1,2,3,4,5,6],[8,2,7,1,0,11,6,5,20,10,9],[]),([42,111,0,1,2,3,4,5,6],[3,11,49,2,8,7,15,18,5],[0]),([118,0,1,2,3,4,5,6],[26,0,3,39,44],[]),([53,0,1,2,3,4,6],[39,50,1,21,26,40],[0]),([61,0,1,2,3,4,5],[39,10,50,15,21,26],[0]),([120,119,0,1,2,3,4,5,6],[0,13],[]),([42,119,0,1,2,3,4,5,6],[1,11,2,39,18,5,6],[0]),([33,119,0,1,2,3,4,5,6],[0,22],[]),([93,119,0,1,2,3,4,5,6],[11,1,13,6],[0]),([125,119,0,1,2,3,4,5,6],[1,11,2],[0]),([92,119,0,1,2,3,4,5,6],[0,26],[]),([128,119,0,1,2,3,4,5,6],[21,5],[]),([129,119,0,1,2,3,4,5,6],[6,1],[0]),([132,0,1,2,3,4,5,6],[0,3,2,1,5,6,7,8,9,10],[0]),([133,0,1,2,3,4,5,6],[5,3,2,1,0,11,8,10,9,7,6,13],[]),([134,0,1,2,3,4,5,6],[3,2,7,1,0,11,6,5,8,10,9,39],[]),([120,131,0,1,2,3,4,5,6],[3,13,0],[]),([42,131,0,1,2,3,4,5,6],[3,11,39,2,15,18,5,6],[0]),([33,131,0,1,2,3,4,5,6],[3,22,0],[]),([93,131,0,1,2,3,4,5,6],[3,11,20,13,6],[0]),([125,131,0,1,2,3,4,5,6],[3,11,2,20],[0]),([92,131,0,1,2,3,4,5,6],[3,26,0,20],[0]),([34,131,0,1,2,3,4,6],[1,33,11,30],[0]),([128,131,0,1,2,3,4,5,6],[3,5,21],[]),([129,131,0,1,2,3,4,5,6],[3,6],[0]),([28,131,0,1,2,3,4,6],[1,39,8,33],[0]),([143,0,1,2,3,4,5,6],[49,13,0,12,3,8,10,9,7,20],[]),([33,0,1,2,3,4,5,6],[22,0,3,44,16],[]),([144,0,1,2,3,4,5,6],[13,49,52,3,8,7,10,9,12],[0]),([22,120,0,1,2,3,4,5],[12,19,10,57],[]),([146,0,1,2,3,4,5,6],[11,68,5,3,8,7,20,10,9,30,69],[0]),([107,0,2,3,4,5,6],[11,49,5,26,30,46,70,73],[0]),([162,0,1,2,3,5,6],[8,50,11,39,22,5,30,40,46],[]),([122,0,1,2,3,5,6],[26,75,7,11,22,5,30,46,27,76],[0]),([122,0,1,2,3,4,5,6],[26,7,3,27],[0]),([66,0,1,2,3,4,5,6],[30,77,3,10,9,16,6,0,8,7],[0]),([108,0,1,2,3,4,5],[10,11,15,36,79,5,22,26,30,14],[0]),([92,42,0,1,3,4,5,6],[26,23,58,8,54],[0]),([128,42,0,1,2,4,5,6],[5,21,8,17,13,16],[]),([129,42,0,1,2,4,5,6],[22,6,49,17,8,5,61,26,52,29],[0]),([67,42,0,1,2,4,5,6],[5,80,20,81,6,39,13,0,17,61,30],[0]),([70,42,0,1,2,4,5,6],[22,6,16,49,21],[0]),([28,42,0,1,2,3,4,5,6],[39,7,11,5,6,50,40,23,17],[0]),([22,42,0,1,2,3,4,5],[30,82,46,10,41,61,39,29,1],[0]),([168,0,1,2,3,4,5,6],[22,0,86,3,11,8,7,20,10,9,87,29],[0]),([170,0,1,2,3,4,5,6],[22,54,3,20,10,9,7,27,29],[0]),([173,0,1,2,3,4,5,6],[24,0,3,16,44],[]),([74,0,1,2,3,4,5,6],[22,16,88,3],[0]),([174,0,1,2,3,4,5,6],[0,44,3,16,4,5,7,8,22,9,10,13],[0]),([125,33,0,1,3,4,5,6],[11,54,22,12,17],[0]),([92,33,0,1,3,4,5,6],[0,24,6,44,48],[0]),([22,33,0,1,2,3,4,5],[16,29,46,89],[0]),([177,0,1,2,3,4,5,6],[49,11,8,7,20,10,9,52],[0]),([137,0,1,2,3,4,5,6],[30,49,3,52,4,7,8,9,10,12],[0]),([67,93,0,1,2,4,5,6],[13,49,52,17,61,21,20,30],[0]),([22,93,0,1,2,3,4,5],[30,19,57,58,1,47,12],[0]),([180,0,1,2,3,4,5,6],[50,0,39,3,6,5,20,10,9],[]),([92,0,1,2,3,4,5,6],[26,0,3,39,44,22],[]),([181,0,1,2,4,5,6],[21,50,0,13,39,16,46,48],[]),([182,0,1,2,4,5,6],[6,49,8,39,0,22,19,48],[]),([176,0,1,2,3,4,5,6],[11,92,7,6,5,3,20,10,9,93],[0]),([127,0,2,3,4,5,6],[11,22,13,7,30,29,27,98,50,99],[0]),([194,0,1,2,3,4,5,6],[22,5,3,16,21,23],[]),([139,0,1,2,3,4,5,6],[30,97,3,6,5,10,9],[0]),([28,125,0,1,2,3,5,6],[7,39,20,23,97,21],[0]),([54,125,0,1,2,3,5,6],[26,8,50,21,30,7,20],[0]),([22,125,0,1,2,3,4,5],[30,97,29,10,1],[0]),([195,0,1,2,3,4,5,6],[26,0,103,3,20,6,5,11,10,9,24,104],[0]),([198,0,1,2,3,4,5,6],[5,23,3,16,11,26],[]),([199,0,1,2,3,4,5,6],[26,97,3,6,5,10,9,24],[0]),([140,0,1,2,3,4,5,6],[0,39,44,3,7,4,5,6,26,9,10],[0]),([14,92,0,1,2,3,5,6],[22,50,39,13,11,26,23,29],[]),([129,92,0,1,2,3,5,6],[22,11,54,7,24,27,29],[0]),([67,92,0,1,2,3,4,5,6],[0,5,26,7,6,39,58],[0]),([22,92,0,1,2,3,4,5],[97,41,10,48,1,19,16,30,29],[0]),([203,0,1,2,3,4,5,6],[50,11,17,39,6,5,20,10,9],[]),([204,0,1,2,3,4,5,6],[33,11,6,5,8,7,10,9,22,29],[]),([76,0,1,2,3,4,5,6],[22,5,107,3,16],[0]),([205,0,1,2,3,4,5,6],[26,7,3,39],[]),([206,0,1,2,3,4,5,6],[33,0,30,6,5,8,7,10,9,11,34],[]),([77,0,1,2,3,4,5,6],[5,110,30,3,0,11,8,10,9,7,6,13,17,46],[0]),([141,0,1,2,3,4,5,6],[7,97,3,6,5,10,9],[0]),([210,0,1,2,3,4,5,6],[6,49,8,39,0,11,20,10,9],[]),([211,0,1,3,4,5,6],[49,11,8,39,30,52,19],[]),([212,0,1,3,4,5,6],[49,22,0,8,39,19,48],[]),([212,0,1,2,3,4,5,6],[22,0,3,44,39],[]),([213,0,1,2,3,4,5,6],[5,54,3,16,0,11,10,9],[0]),([22,128,0,1,2,3,4,5],[16,58,10,46,1,97],[]),([165,0,1,2,3,4,5,6],[6,49,7,10,9,0,11,3,20,52,5,21],[0]),([218,0,1,2,3,4,5,6],[22,0,3,44,6,48,29],[]),([166,0,1,2,3,4,5,6],[49,52,7,3,0,11,8,10,9,5,21,39],[0]),([28,129,0,1,2,3,5,6],[7,54,17,39,20],[0]),([22,129,0,1,2,3,4,5],[19,39,29,10,97,1,47,30],[0]),([220,0,1,2,3,4,5,6],[50,5,23,39,0,11,3,20,10,9],[]),([221,0,1,2,3,4,5,6],[13,0,3,44,12],[]),([68,0,1,2,3,4,5,6],[33,5,0,11,8,7,10,9,46],[0]),([68,67,0,1,2,3,4,5,6],[5,3,6,113],[]),([167,0,1,2,3,4,5,6],[13,0,3,44,12,20],[0]),([222,0,1,2,3,4,5,6],[7,54,3,39,4,11,0,20,9,10,17],[0]),([222,67,0,1,2,3,4,5,6],[5,8,6,58],[]),([224,0,1,2,3,4,5,6],[6,49,1,16,10,0,11,8,7,3,9,5,19],[]),([225,0,1,2,3,4,5,6],[22,0,3,44,16,6],[]),([226,0,1,2,3,4,5,6],[8,50,1,0,11,6,5,3,10,9,7,40],[]),([227,0,1,2,3,4,5,6],[26,0,3,39,8,44,17],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_8 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_7 8 nodes_130_8 = true := by decide +kernel
def bk_130_8 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_8
set_option maxRecDepth 500000 in
lemma bk_130_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 8 xs.toFinset) bk_130_8 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_7_ok chk_130_8
def nodes_130_9 : List NodeSpec := [([7,0,1,2,3,4,5,6],[3,2,1,11,0,17,15,18,4,6,8,9,10],[0]),([19,0,1,2,3,4,5,6],[11,42,3,13,22,26,1,18,20,9,29,6,8,10,43],[0]),([35,0,1,2,3,4,5,6],[3,2,11,1,22,13,26,18,4,6,8,9,10],[0]),([8,0,1,2,3,4,5,6],[2,0,11,17,1,18,4,6,8,20,10,9,44,48,33,45,53,34],[0]),([82,0,1,2,3,4,5,6],[3,2,6,21,1,15,4,11,9,10,22,18],[0]),([59,0,1,2,3,4,5,6],[63,13,6,3,21,1,46,64,9,11,8,20,10,16,12],[0]),([94,0,1,2,3,4,5,6],[3,2,1,6,5,21,13,15,18,4,11,8,9,10],[0]),([46,0,1,2,3,4,5,6],[6,49,21,3,22,1,18,19,4,11,20,9,10,52],[0]),([99,0,1,2,3,4,5,6],[3,21,2,1,15,4,11,9,10,26,18],[0]),([27,0,1,2,3,4,5,6],[65,17,8,3,21,1,27,18,11,6,20,10,9,66,23,53,58],[0]),([111,0,1,2,3,4,5,6],[3,2,1,17,8,18,21,4,11,6,9,10],[0]),([52,0,1,2,3,4,5,6],[8,50,21,39,3,18,26,9,4,11,20,10,40],[0]),([119,0,1,2,3,4,5,6],[1,20,33,34,39,4,11,6,8,9,10],[0]),([131,0,1,2,3,4,5,6],[3,2,20,39,15,18,4,11,6,8,9,10],[0]),([120,0,1,2,3,4,5,6],[6,0,49,21,11,12,19,48,3,4,20,9,10,52],[0]),([42,0,1,2,3,4,5,6],[11,83,6,5,26,30,46,52,84,3,9,8,20,10],[0]),([33,0,1,2,3,4,5,6],[22,90,0,5,21,17,6,11,16,46,48,3,8,20,10,9,91],[0]),([93,0,1,2,3,4,5,6],[11,49,21,52,30,19,3,4,20,9,10],[0]),([179,0,1,2,3,4,5,6],[8,0,50,21,39,11,40,3,4,9,10],[0]),([125,0,1,2,3,4,5,6],[11,98,22,13,8,7,30,29,40,3,6,20,10,9,100],[0]),([92,0,1,2,3,4,5,6],[26,105,0,106,21,7,39,8,11,3,6,20,10,9],[0]),([202,0,1,2,3,4,5,6],[11,50,21,39,3,29,40,4,9,10],[0]),([75,0,1,2,3,4,5,6],[11,108,20,22,13,26,1,3,41,29,6,8,10,9],[0]),([34,0,1,2,3,4,5,6],[30,111,0,20,1,12,17,39,3,6,8,11,10,9,48,34,112],[0]),([14,0,1,2,3,4,5,6],[6,49,8,39,22,52,19,3,4,11,9,10],[0]),([128,0,1,2,3,4,5,6],[21,54,17,13,16,46,52,3,4,11,20,9,10,58],[0]),([129,0,1,2,3,4,5,6],[6,49,21,17,22,39,52,19,3,4,11,20,9,10],[0]),([18,0,1,2,3,4,5,6],[8,5,50,39,21,13,46,52,3,4,11,9,10,40],[0]),([67,0,1,2,3,4,5,6],[1,114,5,21,13,46,52,20,3,11,8,10,9,39,115],[0]),([70,0,1,2,3,4,5,6],[6,49,21,20,1,52,22,3,4,11,9,10],[0]),([28,0,1,2,3,4,5,6],[39,1,7,97,17,21,40,3,4,11,6,9,10,34,53,58],[0]),([54,0,1,2,3,4,5,6],[8,50,21,20,1,40,26,3,4,11,9,10],[0]),([22,0,1,2,3,4,5],[1,41,10,47,39,116,20,9,33],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_9 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_8 9 nodes_130_9 = true := by decide +kernel
def bk_130_9 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_9
set_option maxRecDepth 500000 in
lemma bk_130_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 9 xs.toFinset) bk_130_9 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_8_ok chk_130_9
def nodes_130_10 : List NodeSpec := [([0,1,2,3,4,5,6],[4,9,20],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_130_10 : checkNodesBT W_130 G_130 fmask_130 P_130 autos_130 bk_130_9 10 nodes_130_10 = true := by decide +kernel
def bk_130_10 : BT (List (List Nat)) := buildBucketsBT W_130 nodes_130_10
set_option maxRecDepth 500000 in
lemma bk_130_10_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_130 10 xs.toFinset) bk_130_10 :=
  buildBucketsBT_sound (by decide) gp_130 W_130_ok P_130_ok autos_130_ok bk_130_9_ok chk_130_10
set_option maxRecDepth 500000 in
lemma root_130_ok : forestRootCheck R_130 G_130 [(VAR 0,32,33),(VAR 1,20,22),(VAR 2,18,22),(VAR 3,18,26),(VAR 4,6,22),(VAR 5,1,33),(VAR 6,5,69)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_130_in : bucketContainsBT bk_130_10 R_130 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_130 : Lower R_130 G_130 11 := lower_of_forestBT root_130_ok bk_130_10_ok root_130_in
def G_131 : Nat := 0xffffeee0ffffaaa0ffc0ecc000000000
def R_131 : List Nat := varsOf 127
lemma low_131_ok : carryOK [(4,5),(2,3),(1,5),(0,6)] R_131 G_131 R_130 G_130 = true := by decide +kernel
lemma low_131 : Lower R_131 G_131 11 := carry_of low_131_ok low_130
lemma low_root : Lower (varsOf 127) 340282019663901760289173449917251715072 11 := by
  have e : G_131 = 340282019663901760289173449917251715072 := by decide +kernel
  have h : Lower (varsOf 127) G_131 11 := low_131
  rw [e] at h; exact h
def wit : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 13]⟩]
def wo : Nat := 17
lemma sum_eq_packInput7 (x : Fin 7 → Bool) :
    (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) = (packInput x).val := by
  simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two, packInput]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> cases x 6 <;> decide
lemma exact_lower7 (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 127) T L) (s : ℕ)
    (hcs : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit T (PEqualNP.MetaComplexity.tableIndex x)) s) : L ≤ s := by
  obtain ⟨C, hfan, hsize, heval⟩ := hcs
  have hlegal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have ⟨hm, hl⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact ⟨hm, hl⟩
  have heR : ∀ r : Row, Circuit.eval ⟨C.gates, C.output⟩ (List.ofFn (evalInput r)) = T.testBit r.val := by
    intro r
    have h1 := heval (evalInput r)
    have hsum : (∑ i : Fin 7, if evalInput r i then 2 ^ (i : ℕ) else 0) = r.val := by
      rw [sum_eq_packInput7]
      have h : ∀ j : Row, (packInput (evalInput j)).val = j.val := by decide +kernel
      exact h r
    change _ = Nat.testBit T (∑ i : Fin 7, if evalInput r i then 2 ^ (i : ℕ) else 0) at h1
    rw [hsum] at h1
    exact h1
  obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full T hT0 hTlt hTb0 C.gates C.output hlegal heR
  have hrun := live_to_run hlive S.toList (Finset.nodup_toList S) (by simp)
  have hsup : Supply ((varsOf 127).map obs) (S.toList.map obs) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 127).map obs)
      (show Reach ((varsOf 127).map obs) 0 ((varsOf 127).map obs) from rfl) hsup
  have hlo := hLow q next hq hav
  have hlen : C.gates.countP isBin ≤ C.gates.length := List.countP_le_length
  have hcsz : C.size = C.gates.length := rfl
  omega
open PEqualNP.MetaComplexity
lemma finish :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901760289173449917251715072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901760289173449917251715072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨⟨wit, wo⟩, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · intro s hs
    exact exact_lower7 340282019663901760289173449917251715072 (by decide) (by decide) (by decide) 11 low_root s hs
end PEqualNP.Outside.V_meta_109539__k11
theorem PEqualNP.Outside.V_meta_109539__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901760289173449917251715072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282019663901760289173449917251715072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := PEqualNP.Outside.V_meta_109539__k11.finish
