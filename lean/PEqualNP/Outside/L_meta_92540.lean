import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92540_aux
namespace GraphWideHeader



open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 256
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_lt (d a b : Nat) (ha : a < 2^256) (hb : b < 2^256) : bin d a b < 2^256 := by
  have h1 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x &&& y) < 2^256 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ||| y) < 2^256 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ^^^ y) < 2^256 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^256 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^256 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^256 ∧ (w.getD i swZero).2.testBit 0 = false := by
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 256 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 256 <;> simp [h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^256) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256 <;> simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false) :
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
  ⟨((r.val &&& (255 ^^^ z)) ||| o) % 256, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^256 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 256
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ r)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^256) (hb : b < 2^256) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 256 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^256) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^256 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^256 := hS a (by simp)
    have hblt : b < 2^256 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^256 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^256 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^256 := by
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^256) (hGb0 : G.testBit 0 = false)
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
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | _ => 0
def ALL256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 256, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL256 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapRow_invol (i j : Nat) (hi : i < 8) (hj : j < 8) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 8 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL256 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) : swapWord i j w < 2^256 := by
  have hi : i < 8 := by omega
  have h1 : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^256 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^256 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^256) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^256 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^256) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^256) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^256 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^256 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 256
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 8).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    let fr := ((r &&& (255 ^^^ z)) ||| o) % 256
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 256
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 256 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (255 ^^^ z)) ||| o) < 256 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (255 ^^^ z)) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 8) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (255 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 8
    · have h7 : (255 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 256) && decide (s < 256) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL256 || other.contains w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL256]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 256 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^256) && !w.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^256 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^256) && !a.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^256 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL256))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL256]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 256 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma var_testBit (i : Fin 8) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 256) && decide (o < 256) && ((z &&& o) == 0) &&
    decide (zDead < 256) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 256) (hd : zDead < 256) (ho : o < 256)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 8) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
  if z.testBit i then ALL256 ^^^ VAR i else if o.testBit i then VAR i else ALL256
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6 &&& fastBitMask z o 7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 8) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL256.testBit r.val = true := by
    simp only [ALL256]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 256 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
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
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 7 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 8) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 8, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 8
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 8
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩,
        (hbit 7 (by decide)).mp (h 7 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 256 ≤ r := by omega
      have ha : ALL256 < 2^256 := by decide
      have hv : VAR i < 2^256 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^256; decide
      have hlt_m : fastBitMask z o i < 2^256 := by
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^256)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^256)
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
    have hinv_w : ∀ x : Nat, x < 2^256 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 256
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^256 := by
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^256) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^256)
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
  have hltc : ∀ x ∈ child, x < 2^256 := by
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^256) (out : T ∉ ws.map Prod.fst)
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
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256)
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^256 :=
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma sw_extract_samples {n : ℕ} (roots : List Nat) (T : Nat) (sign : Bool)
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (samples r)) = (sign != T.testBit r.val)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ roots := by
  let seeds : List SWire := (roots).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have h1 := List.all_eq_true.mp hr v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^256 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (samples r) := by
    simpa [seeds, List.map_map, Function.comp_def, swRead] using inputs r
  have hev (r : Row) : swRead r.val out = (sign != T.testBit r.val) := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = sign := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · have h := hev ⟨r, hr⟩
      cases hs : sign <;> simpa [swRead, hout0, hs] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub

theorem circuit_lower_on_samples {n : Nat} {f : (Fin n → Bool) → Bool} (roots : List Nat)
    (T : Nat) (sign : Bool) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (wanted : ∀ r : Row, f (samples r) = (sign != T.testBit r.val))
    {L : Nat} (lb : Lower roots T L)
    {C : Circuit} (fan : FanInTwo C) (ev : ∀ a, C.eval (List.ofFn a) = f a) :
    L ≤ C.gates.countP isBin := by
  obtain ⟨k, S, hk, live, sub⟩ := sw_extract_samples roots T sign hT0 hTlt hTb0 hr samples inputs
    C.gates C.output (by
      intro g hg
      obtain ⟨ops,len⟩ := fan g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops,len⟩)
    (fun r => (ev (samples r)).trans (wanted r))
  have run := live_to_run live S.toList (Finset.nodup_toList _) (by simp)
  have sup : Supply (roots.map obs) (S.toList.map obs) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, w, reach, av, bound⟩ :=
    contraction (obs_not_const hT0 hTlt hTb0) run (roots.map obs)
      (show Reach (roots.map obs) 0 (roots.map obs) from rfl) sup
  have lo := lb q w reach av
  omega
def v1R : List Nat := varsOf 13
def v1G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0
def v1Pos : List Nat := [9,12,5,5,12,9]
def v1Neg : List Nat := [8,8,1,4,4,1]
def v1Mask : Nat := fullMask 6
def v1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v1Steps : List (Nat × Nat × Nat) := []
def v1W : BT Decor := buildWiresBT 2 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(0,2)],[(0,3)],[(2,3),(0,2)],[(2,3),(0,3)]]
def v1Autos : BT (List (Nat × Nat)) := btOfList 3 v1AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Pairs : goodPairs v1G v1Pos v1Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1BaseOk : ∀ x ∈ v1Base, faithful v1Pos v1Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1WOk : btAll (fun x => faithful v1Pos v1Neg x ∧ x.1 < 2^256) v1W := buildWiresBT_faithful v1BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v1G = v1G) v1Autos := btAll_ofList (autos_of (by decide +kernel))
def v1SliceList : List (Option (Nat × Nat)) := []
def v1Slices : BT (Option (Nat × Nat)) := btOfList 1 v1SliceList
def v1Specs : List PoolSpec := []
def v1Pools : BT (Option BoundPool) := buildPoolsBT 1 v1W v1R v1Slices v1Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v1R v1G p.1 p.2) v1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v1R v1G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v1R v1G c) v1Pools := buildPoolsBT_sound v1SlicesOk
def v1Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G (3 - 1) xs.toFinset) v1Empty := trivial
def v1Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test3_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Block3_0 = true := by decide +kernel
def v1Nodes3 : List NodeSpec := v1Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check3 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Nodes3 = true := v1Test3_0
def v1Bucket3 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 3 xs.toFinset) v1Bucket3 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1EmptyOk v1Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v1Bucket3Ok (by decide +kernel)
def v2R : List Nat := varsOf 14
def v2G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def v2Pos : List Nat := [10,12,6,6,12,10]
def v2Neg : List Nat := [8,8,2,4,4,2]
def v2Mask : Nat := fullMask 6
def v2Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v2Steps : List (Nat × Nat × Nat) := []
def v2W : BT Decor := buildWiresBT 2 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(2,3),(1,2)],[(2,3),(1,3)]]
def v2Autos : BT (List (Nat × Nat)) := btOfList 3 v2AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Pairs : goodPairs v2G v2Pos v2Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2BaseOk : ∀ x ∈ v2Base, faithful v2Pos v2Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2WOk : btAll (fun x => faithful v2Pos v2Neg x ∧ x.1 < 2^256) v2W := buildWiresBT_faithful v2BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v2G = v2G) v2Autos := btAll_ofList (autos_of (by decide +kernel))
def v2SliceList : List (Option (Nat × Nat)) := []
def v2Slices : BT (Option (Nat × Nat)) := btOfList 1 v2SliceList
def v2Specs : List PoolSpec := []
def v2Pools : BT (Option BoundPool) := buildPoolsBT 1 v2W v2R v2Slices v2Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v2R v2G p.1 p.2) v2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v2R v2G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v2R v2G c) v2Pools := buildPoolsBT_sound v2SlicesOk
def v2Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G (3 - 1) xs.toFinset) v2Empty := trivial
def v2Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test3_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Block3_0 = true := by decide +kernel
def v2Nodes3 : List NodeSpec := v2Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check3 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Nodes3 = true := v2Test3_0
def v2Bucket3 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 3 xs.toFinset) v2Bucket3 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2EmptyOk v2Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10)]) (by decide +kernel) v2Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 7
def v4G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v4Pos : List Nat := [5,6,3,3,6,5]
def v4Neg : List Nat := [4,4,1,2,2,1]
def v4Mask : Nat := fullMask 6
def v4Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v4Steps : List (Nat × Nat × Nat) := []
def v4W : BT Decor := buildWiresBT 2 v4Base v4Steps
def v4AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
def v4Autos : BT (List (Nat × Nat)) := btOfList 3 v4AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Pairs : goodPairs v4G v4Pos v4Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4BaseOk : ∀ x ∈ v4Base, faithful v4Pos v4Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4WOk : btAll (fun x => faithful v4Pos v4Neg x ∧ x.1 < 2^256) v4W := buildWiresBT_faithful v4BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v4G = v4G) v4Autos := btAll_ofList (autos_of (by decide +kernel))
def v4SliceList : List (Option (Nat × Nat)) := []
def v4Slices : BT (Option (Nat × Nat)) := btOfList 1 v4SliceList
def v4Specs : List PoolSpec := []
def v4Pools : BT (Option BoundPool) := buildPoolsBT 1 v4W v4R v4Slices v4Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v4R v4G p.1 p.2) v4Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v4R v4G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v4R v4G c) v4Pools := buildPoolsBT_sound v4SlicesOk
def v4Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G (3 - 1) xs.toFinset) v4Empty := trivial
def v4Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Test3_0 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Empty 3 v4Block3_0 = true := by decide +kernel
def v4Nodes3 : List NodeSpec := v4Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Check3 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Empty 3 v4Nodes3 = true := v4Test3_0
def v4Bucket3 : BT (List (List Nat)) := buildBucketsBT v4W v4Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G 3 xs.toFinset) v4Bucket3 := buildBucketsBT_sound (by decide) v4Pairs v4WOk v4PoolsOk v4AutosOk v4EmptyOk v4Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v4Bucket3Ok (by decide +kernel)
def v5R : List Nat := varsOf 11
def v5G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88
def v5Pos : List Nat := [9,10,3,3,10,9]
def v5Neg : List Nat := [8,8,1,2,2,1]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(0,1)],[(0,3)],[(1,3),(0,1)],[(1,3),(0,3)]]
def v5Autos : BT (List (Nat × Nat)) := btOfList 3 v5AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Pairs : goodPairs v5G v5Pos v5Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5BaseOk : ∀ x ∈ v5Base, faithful v5Pos v5Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5WOk : btAll (fun x => faithful v5Pos v5Neg x ∧ x.1 < 2^256) v5W := buildWiresBT_faithful v5BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v5G = v5G) v5Autos := btAll_ofList (autos_of (by decide +kernel))
def v5SliceList : List (Option (Nat × Nat)) := []
def v5Slices : BT (Option (Nat × Nat)) := btOfList 1 v5SliceList
def v5Specs : List PoolSpec := []
def v5Pools : BT (Option BoundPool) := buildPoolsBT 1 v5W v5R v5Slices v5Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v5R v5G p.1 p.2) v5Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v5R v5G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v5R v5G c) v5Pools := buildPoolsBT_sound v5SlicesOk
def v5Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G (3 - 1) xs.toFinset) v5Empty := trivial
def v5Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Test3_0 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Empty 3 v5Block3_0 = true := by decide +kernel
def v5Nodes3 : List NodeSpec := v5Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Check3 : checkNodesBT v5W v5G v5Mask v5Pools v5Autos v5Empty 3 v5Nodes3 = true := v5Test3_0
def v5Bucket3 : BT (List (List Nat)) := buildBucketsBT v5W v5Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v5G 3 xs.toFinset) v5Bucket3 := buildBucketsBT_sound (by decide) v5Pairs v5WOk v5PoolsOk v5AutosOk v5EmptyOk v5Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v3R : List Nat := varsOf 15
def v3G : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def v3Pos : List Nat := [13,14,14,13,11,14,7,7,11,7,13,11]
def v3Neg : List Nat := [12,12,10,5,3,6,6,5,10,3,9,9]
def v3Mask : Nat := fullMask 12
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,3391,3335)]
def v3Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v3W : BT Decor := buildWiresBT 4 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,1)],[(0,2)],[(0,3)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,1)],[(1,2),(0,1)],[(1,3),(0,1)],[(1,2),(0,2)],[(2,3),(0,2)],[(1,3),(0,2)],[(1,3),(0,3)],[(2,3),(0,3)],[(1,2),(0,3)],[(2,3),(1,2),(0,1)],[(2,3),(1,3),(0,1)],[(2,3),(1,2),(0,2)],[(2,3),(1,3),(0,2)],[(2,3),(1,3),(0,3)],[(2,3),(1,2),(0,3)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 5 v3AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Pairs : goodPairs v3G v3Pos v3Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3BaseOk : ∀ x ∈ v3Base, faithful v3Pos v3Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3WOk : btAll (fun x => faithful v3Pos v3Neg x ∧ x.1 < 2^256) v3W := buildWiresBT_faithful v3BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v3G = v3G) v3Autos := btAll_ofList (autos_of (by decide +kernel))
def v3SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4)]
def v3Slices : BT (Option (Nat × Nat)) := btOfList 2 v3SliceList
def v3Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v3Pools : BT (Option BoundPool) := buildPoolsBT 2 v3W v3R v3Slices v3Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice3 : Slice v3R v3G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice2 : Slice v3R v3G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice1 : Slice v3R v3G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Slice0 : Slice v3R v3G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v3R v3G p.1 p.2) v3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v3R v3G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v3Slice0) (forall_cons (fun _ h => by cases h; exact v3Slice1) (forall_cons (fun _ h => by cases h; exact v3Slice2) (forall_cons (fun _ h => by cases h; exact v3Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v3R v3G c) v3Pools := buildPoolsBT_sound v3SlicesOk
def v3Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G (3 - 1) xs.toFinset) v3Empty := trivial
def v3Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test3_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Block3_0 = true := by decide +kernel
def v3Nodes3 : List NodeSpec := v3Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check3 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Nodes3 = true := v3Test3_0
def v3Bucket3 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 3 xs.toFinset) v3Bucket3 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3EmptyOk v3Check3
def v3Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test4_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket3 4 v3Block4_0 = true := by decide +kernel
def v3Nodes4 : List NodeSpec := v3Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check4 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket3 4 v3Nodes4 = true := v3Test4_0
def v3Bucket4 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 4 xs.toFinset) v3Bucket4 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket3Ok v3Check4
def v3Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test5_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket4 5 v3Block5_0 = true := by decide +kernel
def v3Nodes5 : List NodeSpec := v3Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check5 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket4 5 v3Nodes5 = true := v3Test5_0
def v3Bucket5 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 5 xs.toFinset) v3Bucket5 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket4Ok v3Check5
def v3Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test6_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket5 6 v3Block6_0 = true := by decide +kernel
def v3Nodes6 : List NodeSpec := v3Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check6 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Bucket5 6 v3Nodes6 = true := v3Test6_0
def v3Bucket6 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 6 xs.toFinset) v3Bucket6 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3Bucket5Ok v3Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11)]) (by decide +kernel) v3Bucket6Ok (by decide +kernel)
def v6R : List Nat := varsOf 19
def v6G : Nat := 0xeeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888
def v6Pos : List Nat := [17,18,3,3,18,17]
def v6Neg : List Nat := [16,16,1,2,2,1]
def v6Mask : Nat := fullMask 6
def v6Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(1,4)],[(0,1)],[(0,4)],[(1,4),(0,1)],[(1,4),(0,4)]]
def v6Autos : BT (List (Nat × Nat)) := btOfList 3 v6AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Pairs : goodPairs v6G v6Pos v6Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6BaseOk : ∀ x ∈ v6Base, faithful v6Pos v6Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6WOk : btAll (fun x => faithful v6Pos v6Neg x ∧ x.1 < 2^256) v6W := buildWiresBT_faithful v6BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v6G = v6G) v6Autos := btAll_ofList (autos_of (by decide +kernel))
def v6SliceList : List (Option (Nat × Nat)) := []
def v6Slices : BT (Option (Nat × Nat)) := btOfList 1 v6SliceList
def v6Specs : List PoolSpec := []
def v6Pools : BT (Option BoundPool) := buildPoolsBT 1 v6W v6R v6Slices v6Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v6R v6G p.1 p.2) v6Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v6R v6G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v6R v6G c) v6Pools := buildPoolsBT_sound v6SlicesOk
def v6Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v6G (3 - 1) xs.toFinset) v6Empty := trivial
def v6Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Test3_0 : checkNodesBT v6W v6G v6Mask v6Pools v6Autos v6Empty 3 v6Block3_0 = true := by decide +kernel
def v6Nodes3 : List NodeSpec := v6Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Check3 : checkNodesBT v6W v6G v6Mask v6Pools v6Autos v6Empty 3 v6Nodes3 = true := v6Test3_0
def v6Bucket3 : BT (List (List Nat)) := buildBucketsBT v6W v6Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v6G 3 xs.toFinset) v6Bucket3 := buildBucketsBT_sound (by decide) v6Pairs v6WOk v6PoolsOk v6AutosOk v6EmptyOk v6Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 21
def v7G : Nat := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0
def v7Pos : List Nat := [17,20,5,5,20,17]
def v7Neg : List Nat := [16,16,1,4,4,1]
def v7Mask : Nat := fullMask 6
def v7Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v7Steps : List (Nat × Nat × Nat) := []
def v7W : BT Decor := buildWiresBT 2 v7Base v7Steps
def v7AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(0,2)],[(0,4)],[(2,4),(0,2)],[(2,4),(0,4)]]
def v7Autos : BT (List (Nat × Nat)) := btOfList 3 v7AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Pairs : goodPairs v7G v7Pos v7Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7BaseOk : ∀ x ∈ v7Base, faithful v7Pos v7Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7WOk : btAll (fun x => faithful v7Pos v7Neg x ∧ x.1 < 2^256) v7W := buildWiresBT_faithful v7BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v7G = v7G) v7Autos := btAll_ofList (autos_of (by decide +kernel))
def v7SliceList : List (Option (Nat × Nat)) := []
def v7Slices : BT (Option (Nat × Nat)) := btOfList 1 v7SliceList
def v7Specs : List PoolSpec := []
def v7Pools : BT (Option BoundPool) := buildPoolsBT 1 v7W v7R v7Slices v7Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v7R v7G p.1 p.2) v7Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v7R v7G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v7R v7G c) v7Pools := buildPoolsBT_sound v7SlicesOk
def v7Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v7G (3 - 1) xs.toFinset) v7Empty := trivial
def v7Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Test3_0 : checkNodesBT v7W v7G v7Mask v7Pools v7Autos v7Empty 3 v7Block3_0 = true := by decide +kernel
def v7Nodes3 : List NodeSpec := v7Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Check3 : checkNodesBT v7W v7G v7Mask v7Pools v7Autos v7Empty 3 v7Nodes3 = true := v7Test3_0
def v7Bucket3 : BT (List (List Nat)) := buildBucketsBT v7W v7Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v7G 3 xs.toFinset) v7Bucket3 := buildBucketsBT_sound (by decide) v7Pairs v7WOk v7PoolsOk v7AutosOk v7EmptyOk v7Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v7Bucket3Ok (by decide +kernel)
def v8R : List Nat := varsOf 25
def v8G : Nat := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00
def v8Pos : List Nat := [17,24,9,9,24,17]
def v8Neg : List Nat := [16,16,1,8,8,1]
def v8Mask : Nat := fullMask 6
def v8Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v8Steps : List (Nat × Nat × Nat) := []
def v8W : BT Decor := buildWiresBT 2 v8Base v8Steps
def v8AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(0,3)],[(0,4)],[(3,4),(0,3)],[(3,4),(0,4)]]
def v8Autos : BT (List (Nat × Nat)) := btOfList 3 v8AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Pairs : goodPairs v8G v8Pos v8Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8BaseOk : ∀ x ∈ v8Base, faithful v8Pos v8Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8WOk : btAll (fun x => faithful v8Pos v8Neg x ∧ x.1 < 2^256) v8W := buildWiresBT_faithful v8BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v8G = v8G) v8Autos := btAll_ofList (autos_of (by decide +kernel))
def v8SliceList : List (Option (Nat × Nat)) := []
def v8Slices : BT (Option (Nat × Nat)) := btOfList 1 v8SliceList
def v8Specs : List PoolSpec := []
def v8Pools : BT (Option BoundPool) := buildPoolsBT 1 v8W v8R v8Slices v8Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v8R v8G p.1 p.2) v8Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v8R v8G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v8R v8G c) v8Pools := buildPoolsBT_sound v8SlicesOk
def v8Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G (3 - 1) xs.toFinset) v8Empty := trivial
def v8Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test3_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 3 v8Block3_0 = true := by decide +kernel
def v8Nodes3 : List NodeSpec := v8Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check3 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 3 v8Nodes3 = true := v8Test3_0
def v8Bucket3 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 3 xs.toFinset) v8Bucket3 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8EmptyOk v8Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v8Bucket3Ok (by decide +kernel)
def v9R : List Nat := varsOf 29
def v9G : Nat := 0xfaaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,9,13)]) (by decide +kernel) v8Bound
def v11R : List Nat := varsOf 22
def v11G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def v11Pos : List Nat := [18,20,6,6,20,18]
def v11Neg : List Nat := [16,16,2,4,4,2]
def v11Mask : Nat := fullMask 6
def v11Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v11Steps : List (Nat × Nat × Nat) := []
def v11W : BT Decor := buildWiresBT 2 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
def v11Autos : BT (List (Nat × Nat)) := btOfList 3 v11AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Pairs : goodPairs v11G v11Pos v11Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11BaseOk : ∀ x ∈ v11Base, faithful v11Pos v11Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11WOk : btAll (fun x => faithful v11Pos v11Neg x ∧ x.1 < 2^256) v11W := buildWiresBT_faithful v11BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v11G = v11G) v11Autos := btAll_ofList (autos_of (by decide +kernel))
def v11SliceList : List (Option (Nat × Nat)) := []
def v11Slices : BT (Option (Nat × Nat)) := btOfList 1 v11SliceList
def v11Specs : List PoolSpec := []
def v11Pools : BT (Option BoundPool) := buildPoolsBT 1 v11W v11R v11Slices v11Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v11R v11G p.1 p.2) v11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v11R v11G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v11R v11G c) v11Pools := buildPoolsBT_sound v11SlicesOk
def v11Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G (3 - 1) xs.toFinset) v11Empty := trivial
def v11Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test3_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 3 v11Block3_0 = true := by decide +kernel
def v11Nodes3 : List NodeSpec := v11Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check3 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 3 v11Nodes3 = true := v11Test3_0
def v11Bucket3 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 3 xs.toFinset) v11Bucket3 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11EmptyOk v11Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18)]) (by decide +kernel) v11Bucket3Ok (by decide +kernel)
def v12R : List Nat := varsOf 26
def v12G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
def v12Pos : List Nat := [18,24,10,10,24,18]
def v12Neg : List Nat := [16,16,2,8,8,2]
def v12Mask : Nat := fullMask 6
def v12Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v12Steps : List (Nat × Nat × Nat) := []
def v12W : BT Decor := buildWiresBT 2 v12Base v12Steps
def v12AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(3,4),(1,3)],[(3,4),(1,4)]]
def v12Autos : BT (List (Nat × Nat)) := btOfList 3 v12AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Pairs : goodPairs v12G v12Pos v12Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12BaseOk : ∀ x ∈ v12Base, faithful v12Pos v12Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12WOk : btAll (fun x => faithful v12Pos v12Neg x ∧ x.1 < 2^256) v12W := buildWiresBT_faithful v12BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v12G = v12G) v12Autos := btAll_ofList (autos_of (by decide +kernel))
def v12SliceList : List (Option (Nat × Nat)) := []
def v12Slices : BT (Option (Nat × Nat)) := btOfList 1 v12SliceList
def v12Specs : List PoolSpec := []
def v12Pools : BT (Option BoundPool) := buildPoolsBT 1 v12W v12R v12Slices v12Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v12R v12G p.1 p.2) v12Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v12R v12G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v12R v12G c) v12Pools := buildPoolsBT_sound v12SlicesOk
def v12Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G (3 - 1) xs.toFinset) v12Empty := trivial
def v12Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test3_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Empty 3 v12Block3_0 = true := by decide +kernel
def v12Nodes3 : List NodeSpec := v12Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check3 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Empty 3 v12Nodes3 = true := v12Test3_0
def v12Bucket3 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 3 xs.toFinset) v12Bucket3 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12EmptyOk v12Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v12Bucket3Ok (by decide +kernel)
def v13R : List Nat := varsOf 28
def v13G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v13Pos : List Nat := [20,24,12,12,24,20]
def v13Neg : List Nat := [16,16,4,8,8,4]
def v13Mask : Nat := fullMask 6
def v13Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v13Steps : List (Nat × Nat × Nat) := []
def v13W : BT Decor := buildWiresBT 2 v13Base v13Steps
def v13AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
def v13Autos : BT (List (Nat × Nat)) := btOfList 3 v13AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Pairs : goodPairs v13G v13Pos v13Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13BaseOk : ∀ x ∈ v13Base, faithful v13Pos v13Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13WOk : btAll (fun x => faithful v13Pos v13Neg x ∧ x.1 < 2^256) v13W := buildWiresBT_faithful v13BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v13G = v13G) v13Autos := btAll_ofList (autos_of (by decide +kernel))
def v13SliceList : List (Option (Nat × Nat)) := []
def v13Slices : BT (Option (Nat × Nat)) := btOfList 1 v13SliceList
def v13Specs : List PoolSpec := []
def v13Pools : BT (Option BoundPool) := buildPoolsBT 1 v13W v13R v13Slices v13Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v13R v13G p.1 p.2) v13Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v13R v13G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v13R v13G c) v13Pools := buildPoolsBT_sound v13SlicesOk
def v13Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v13G (3 - 1) xs.toFinset) v13Empty := trivial
def v13Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Test3_0 : checkNodesBT v13W v13G v13Mask v13Pools v13Autos v13Empty 3 v13Block3_0 = true := by decide +kernel
def v13Nodes3 : List NodeSpec := v13Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Check3 : checkNodesBT v13W v13G v13Mask v13Pools v13Autos v13Empty 3 v13Nodes3 = true := v13Test3_0
def v13Bucket3 : BT (List (List Nat)) := buildBucketsBT v13W v13Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v13G 3 xs.toFinset) v13Bucket3 := buildBucketsBT_sound (by decide) v13Pairs v13WOk v13PoolsOk v13AutosOk v13EmptyOk v13Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v13Bucket3Ok (by decide +kernel)
def v10R : List Nat := varsOf 30
def v10G : Nat := 0xfcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000
def v10Pos : List Nat := [26,28,28,26,22,28,14,14,22,14,26,22]
def v10Neg : List Nat := [24,24,20,10,6,12,12,10,20,6,18,18]
def v10Mask : Nat := fullMask 12
def v10Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v10Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v10W : BT Decor := buildWiresBT 4 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v10Autos : BT (List (Nat × Nat)) := btOfList 5 v10AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Pairs : goodPairs v10G v10Pos v10Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10BaseOk : ∀ x ∈ v10Base, faithful v10Pos v10Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10WOk : btAll (fun x => faithful v10Pos v10Neg x ∧ x.1 < 2^256) v10W := buildWiresBT_faithful v10BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v10G = v10G) v10Autos := btAll_ofList (autos_of (by decide +kernel))
def v10SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def v10Slices : BT (Option (Nat × Nat)) := btOfList 2 v10SliceList
def v10Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v10Pools : BT (Option BoundPool) := buildPoolsBT 2 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice3 : Slice v10R v10G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice2 : Slice v10R v10G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice1 : Slice v10R v10G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice0 : Slice v10R v10G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v10Slice0) (forall_cons (fun _ h => by cases h; exact v10Slice1) (forall_cons (fun _ h => by cases h; exact v10Slice2) (forall_cons (fun _ h => by cases h; exact v10Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (3 - 1) xs.toFinset) v10Empty := trivial
def v10Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test3_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 3 v10Block3_0 = true := by decide +kernel
def v10Nodes3 : List NodeSpec := v10Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check3 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 3 v10Nodes3 = true := v10Test3_0
def v10Bucket3 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 3 xs.toFinset) v10Bucket3 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10EmptyOk v10Check3
def v10Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test4_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket3 4 v10Block4_0 = true := by decide +kernel
def v10Nodes4 : List NodeSpec := v10Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check4 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket3 4 v10Nodes4 = true := v10Test4_0
def v10Bucket4 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 4 xs.toFinset) v10Bucket4 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10Bucket3Ok v10Check4
def v10Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test5_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket4 5 v10Block5_0 = true := by decide +kernel
def v10Nodes5 : List NodeSpec := v10Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check5 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket4 5 v10Nodes5 = true := v10Test5_0
def v10Bucket5 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 5 xs.toFinset) v10Bucket5 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10Bucket4Ok v10Check5
def v10Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test6_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket5 6 v10Block6_0 = true := by decide +kernel
def v10Nodes6 : List NodeSpec := v10Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check6 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket5 6 v10Nodes6 = true := v10Test6_0
def v10Bucket6 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 6 xs.toFinset) v10Bucket6 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10Bucket5Ok v10Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 7 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22)]) (by decide +kernel) v10Bucket6Ok (by decide +kernel)
def v14R : List Nat := varsOf 15
def v14G : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v2Bound
def v15R : List Nat := varsOf 23
def v15G : Nat := 0xfefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8
def v15Pos : List Nat := [5,6,3,3,6,5,17,20,18,20,17,18]
def v15Neg : List Nat := [4,4,1,2,2,1,1,4,2,16,16,16]
def v15Mask : Nat := fullMask 12
def v15Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2334,280),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v15Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v15W : BT Decor := buildWiresBT 4 v15Base v15Steps
def v15AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(0,1)],[(0,2)],[(0,4)],[(2,4),(1,2)],[(2,4),(1,4)],[(2,4),(0,1)],[(1,2),(0,1)],[(1,4),(0,1)],[(1,2),(0,2)],[(2,4),(0,2)],[(1,4),(0,2)],[(1,4),(0,4)],[(2,4),(0,4)],[(1,2),(0,4)],[(2,4),(1,2),(0,1)],[(2,4),(1,4),(0,1)],[(2,4),(1,2),(0,2)],[(2,4),(1,4),(0,2)],[(2,4),(1,4),(0,4)],[(2,4),(1,2),(0,4)]]
def v15Autos : BT (List (Nat × Nat)) := btOfList 5 v15AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Pairs : goodPairs v15G v15Pos v15Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15BaseOk : ∀ x ∈ v15Base, faithful v15Pos v15Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15WOk : btAll (fun x => faithful v15Pos v15Neg x ∧ x.1 < 2^256) v15W := buildWiresBT_faithful v15BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v15G = v15G) v15Autos := btAll_ofList (autos_of (by decide +kernel))
def v15SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 16 0,4)]
def v15Slices : BT (Option (Nat × Nat)) := btOfList 2 v15SliceList
def v15Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v15Pools : BT (Option BoundPool) := buildPoolsBT 2 v15W v15R v15Slices v15Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Slice3 : Slice v15R v15G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Slice2 : Slice v15R v15G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Slice1 : Slice v15R v15G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Slice0 : Slice v15R v15G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v15R v15G p.1 p.2) v15Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v15R v15G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v15Slice0) (forall_cons (fun _ h => by cases h; exact v15Slice1) (forall_cons (fun _ h => by cases h; exact v15Slice2) (forall_cons (fun _ h => by cases h; exact v15Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v15R v15G c) v15Pools := buildPoolsBT_sound v15SlicesOk
def v15Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G (3 - 1) xs.toFinset) v15Empty := trivial
def v15Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Test3_0 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Empty 3 v15Block3_0 = true := by decide +kernel
def v15Nodes3 : List NodeSpec := v15Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Check3 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Empty 3 v15Nodes3 = true := v15Test3_0
def v15Bucket3 : BT (List (List Nat)) := buildBucketsBT v15W v15Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G 3 xs.toFinset) v15Bucket3 := buildBucketsBT_sound (by decide) v15Pairs v15WOk v15PoolsOk v15AutosOk v15EmptyOk v15Check3
def v15Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Test4_0 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket3 4 v15Block4_0 = true := by decide +kernel
def v15Nodes4 : List NodeSpec := v15Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Check4 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket3 4 v15Nodes4 = true := v15Test4_0
def v15Bucket4 : BT (List (List Nat)) := buildBucketsBT v15W v15Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G 4 xs.toFinset) v15Bucket4 := buildBucketsBT_sound (by decide) v15Pairs v15WOk v15PoolsOk v15AutosOk v15Bucket3Ok v15Check4
def v15Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Test5_0 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket4 5 v15Block5_0 = true := by decide +kernel
def v15Nodes5 : List NodeSpec := v15Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Check5 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket4 5 v15Nodes5 = true := v15Test5_0
def v15Bucket5 : BT (List (List Nat)) := buildBucketsBT v15W v15Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G 5 xs.toFinset) v15Bucket5 := buildBucketsBT_sound (by decide) v15Pairs v15WOk v15PoolsOk v15AutosOk v15Bucket4Ok v15Check5
def v15Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Test6_0 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket5 6 v15Block6_0 = true := by decide +kernel
def v15Nodes6 : List NodeSpec := v15Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Check6 : checkNodesBT v15W v15G v15Mask v15Pools v15Autos v15Bucket5 6 v15Nodes6 = true := v15Test6_0
def v15Bucket6 : BT (List (List Nat)) := buildBucketsBT v15W v15Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G 6 xs.toFinset) v15Bucket6 := buildBucketsBT_sound (by decide) v15Pairs v15WOk v15PoolsOk v15AutosOk v15Bucket5Ok v15Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v15Bucket6Ok (by decide +kernel)
def v16R : List Nat := varsOf 27
def v16G : Nat := 0xffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88
def v16Pos : List Nat := [9,10,3,3,10,9,17,24,18,24,17,18]
def v16Neg : List Nat := [8,8,1,2,2,1,1,8,2,16,16,16]
def v16Mask : Nat := fullMask 12
def v16Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v16Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v16W : BT Decor := buildWiresBT 4 v16Base v16Steps
def v16AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(0,1)],[(0,3)],[(0,4)],[(3,4),(1,3)],[(3,4),(1,4)],[(3,4),(0,1)],[(1,3),(0,1)],[(1,4),(0,1)],[(1,3),(0,3)],[(3,4),(0,3)],[(1,4),(0,3)],[(1,4),(0,4)],[(3,4),(0,4)],[(1,3),(0,4)],[(3,4),(1,3),(0,1)],[(3,4),(1,4),(0,1)],[(3,4),(1,3),(0,3)],[(3,4),(1,4),(0,3)],[(3,4),(1,4),(0,4)],[(3,4),(1,3),(0,4)]]
def v16Autos : BT (List (Nat × Nat)) := btOfList 5 v16AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Pairs : goodPairs v16G v16Pos v16Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16BaseOk : ∀ x ∈ v16Base, faithful v16Pos v16Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16WOk : btAll (fun x => faithful v16Pos v16Neg x ∧ x.1 < 2^256) v16W := buildWiresBT_faithful v16BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v16G = v16G) v16Autos := btAll_ofList (autos_of (by decide +kernel))
def v16SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def v16Slices : BT (Option (Nat × Nat)) := btOfList 2 v16SliceList
def v16Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v16Pools : BT (Option BoundPool) := buildPoolsBT 2 v16W v16R v16Slices v16Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice3 : Slice v16R v16G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice2 : Slice v16R v16G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice1 : Slice v16R v16G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice0 : Slice v16R v16G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v16R v16G p.1 p.2) v16Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v16R v16G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v16Slice0) (forall_cons (fun _ h => by cases h; exact v16Slice1) (forall_cons (fun _ h => by cases h; exact v16Slice2) (forall_cons (fun _ h => by cases h; exact v16Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v16R v16G c) v16Pools := buildPoolsBT_sound v16SlicesOk
def v16Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G (3 - 1) xs.toFinset) v16Empty := trivial
def v16Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Test3_0 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Empty 3 v16Block3_0 = true := by decide +kernel
def v16Nodes3 : List NodeSpec := v16Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Check3 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Empty 3 v16Nodes3 = true := v16Test3_0
def v16Bucket3 : BT (List (List Nat)) := buildBucketsBT v16W v16Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G 3 xs.toFinset) v16Bucket3 := buildBucketsBT_sound (by decide) v16Pairs v16WOk v16PoolsOk v16AutosOk v16EmptyOk v16Check3
def v16Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Test4_0 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket3 4 v16Block4_0 = true := by decide +kernel
def v16Nodes4 : List NodeSpec := v16Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Check4 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket3 4 v16Nodes4 = true := v16Test4_0
def v16Bucket4 : BT (List (List Nat)) := buildBucketsBT v16W v16Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G 4 xs.toFinset) v16Bucket4 := buildBucketsBT_sound (by decide) v16Pairs v16WOk v16PoolsOk v16AutosOk v16Bucket3Ok v16Check4
def v16Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Test5_0 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket4 5 v16Block5_0 = true := by decide +kernel
def v16Nodes5 : List NodeSpec := v16Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Check5 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket4 5 v16Nodes5 = true := v16Test5_0
def v16Bucket5 : BT (List (List Nat)) := buildBucketsBT v16W v16Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G 5 xs.toFinset) v16Bucket5 := buildBucketsBT_sound (by decide) v16Pairs v16WOk v16PoolsOk v16AutosOk v16Bucket4Ok v16Check5
def v16Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Test6_0 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket5 6 v16Block6_0 = true := by decide +kernel
def v16Nodes6 : List NodeSpec := v16Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Check6 : checkNodesBT v16W v16G v16Mask v16Pools v16Autos v16Bucket5 6 v16Nodes6 = true := v16Test6_0
def v16Bucket6 : BT (List (List Nat)) := buildBucketsBT v16W v16Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G 6 xs.toFinset) v16Bucket6 := buildBucketsBT_sound (by decide) v16Pairs v16WOk v16PoolsOk v16AutosOk v16Bucket5Ok v16Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v16Bucket6Ok (by decide +kernel)
def v17R : List Nat := varsOf 29
def v17G : Nat := 0xfffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0
def v17Pos : List Nat := [9,12,5,5,12,9,17,24,20,24,17,20]
def v17Neg : List Nat := [8,8,1,4,4,1,1,8,4,16,16,16]
def v17Mask : Nat := fullMask 12
def v17Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v17Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v17W : BT Decor := buildWiresBT 4 v17Base v17Steps
def v17AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(0,2)],[(0,3)],[(0,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(0,2)],[(2,3),(0,2)],[(2,4),(0,2)],[(2,3),(0,3)],[(3,4),(0,3)],[(2,4),(0,3)],[(2,4),(0,4)],[(3,4),(0,4)],[(2,3),(0,4)],[(3,4),(2,3),(0,2)],[(3,4),(2,4),(0,2)],[(3,4),(2,3),(0,3)],[(3,4),(2,4),(0,3)],[(3,4),(2,4),(0,4)],[(3,4),(2,3),(0,4)]]
def v17Autos : BT (List (Nat × Nat)) := btOfList 5 v17AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Pairs : goodPairs v17G v17Pos v17Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17BaseOk : ∀ x ∈ v17Base, faithful v17Pos v17Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17WOk : btAll (fun x => faithful v17Pos v17Neg x ∧ x.1 < 2^256) v17W := buildWiresBT_faithful v17BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v17G = v17G) v17Autos := btAll_ofList (autos_of (by decide +kernel))
def v17SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def v17Slices : BT (Option (Nat × Nat)) := btOfList 2 v17SliceList
def v17Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v17Pools : BT (Option BoundPool) := buildPoolsBT 2 v17W v17R v17Slices v17Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice3 : Slice v17R v17G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice2 : Slice v17R v17G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice1 : Slice v17R v17G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice0 : Slice v17R v17G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v17R v17G p.1 p.2) v17Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v17R v17G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v17Slice0) (forall_cons (fun _ h => by cases h; exact v17Slice1) (forall_cons (fun _ h => by cases h; exact v17Slice2) (forall_cons (fun _ h => by cases h; exact v17Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v17R v17G c) v17Pools := buildPoolsBT_sound v17SlicesOk
def v17Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G (3 - 1) xs.toFinset) v17Empty := trivial
def v17Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test3_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 3 v17Block3_0 = true := by decide +kernel
def v17Nodes3 : List NodeSpec := v17Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check3 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 3 v17Nodes3 = true := v17Test3_0
def v17Bucket3 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 3 xs.toFinset) v17Bucket3 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17EmptyOk v17Check3
def v17Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test4_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket3 4 v17Block4_0 = true := by decide +kernel
def v17Nodes4 : List NodeSpec := v17Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check4 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket3 4 v17Nodes4 = true := v17Test4_0
def v17Bucket4 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 4 xs.toFinset) v17Bucket4 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17Bucket3Ok v17Check4
def v17Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test5_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket4 5 v17Block5_0 = true := by decide +kernel
def v17Nodes5 : List NodeSpec := v17Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check5 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket4 5 v17Nodes5 = true := v17Test5_0
def v17Bucket5 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 5 xs.toFinset) v17Bucket5 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17Bucket4Ok v17Check5
def v17Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test6_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket5 6 v17Block6_0 = true := by decide +kernel
def v17Nodes6 : List NodeSpec := v17Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check6 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Bucket5 6 v17Nodes6 = true := v17Test6_0
def v17Bucket6 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 6 xs.toFinset) v17Bucket6 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17Bucket5Ok v17Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v17Bucket6Ok (by decide +kernel)
def v18R : List Nat := varsOf 30
def v18G : Nat := 0xfffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) v2Bound
def v19R : List Nat := varsOf 31
def v19G : Nat := 0xfeeae880feeae880feeae880feeae880feeae880feeae880feeae880feeae880
def v19Pos : List Nat := [13,14,7,7,11,14,7,14,11,22,17,17,11,13,13,22,22,25,26]
def v19Neg : List Nat := [12,12,5,6,10,10,3,6,3,6,1,16,9,9,5,20,18,9,18]
def v19Mask : Nat := fullMask 19
def v19Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x27d5d,0x27544),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x593fe,0x503f8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1e2ef,0xc28f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x671b3,0x23033),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x78e00,0x58800)]
def v19Steps : List (Nat × Nat × Nat) := []
def v19W : BT Decor := buildWiresBT 3 v19Base v19Steps
def v19AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,4)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,4)],[(1,2),(0,4)],[(1,3),(0,4)],[(2,3),(1,2),(0,4)],[(2,3),(1,3),(0,4)]]
def v19Autos : BT (List (Nat × Nat)) := btOfList 4 v19AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Pairs : goodPairs v19G v19Pos v19Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19BaseOk : ∀ x ∈ v19Base, faithful v19Pos v19Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19WOk : btAll (fun x => faithful v19Pos v19Neg x ∧ x.1 < 2^256) v19W := buildWiresBT_faithful v19BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v19G = v19G) v19Autos := btAll_ofList (autos_of (by decide +kernel))
def v19SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,7),some (subcubeFast 0 4,7),some (subcubeFast 0 8,7),some (subcubeFast 1 0,7)]
def v19Slices : BT (Option (Nat × Nat)) := btOfList 2 v19SliceList
def v19Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v19Pools : BT (Option BoundPool) := buildPoolsBT 2 v19W v19R v19Slices v19Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice3 : Slice v19R v19G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice2 : Slice v19R v19G (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice1 : Slice v19R v19G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Slice0 : Slice v19R v19G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v19R v19G p.1 p.2) v19Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v19R v19G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v19Slice0) (forall_cons (fun _ h => by cases h; exact v19Slice1) (forall_cons (fun _ h => by cases h; exact v19Slice2) (forall_cons (fun _ h => by cases h; exact v19Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v19R v19G c) v19Pools := buildPoolsBT_sound v19SlicesOk
def v19Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G (8 - 1) xs.toFinset) v19Empty := trivial
def v19Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test8_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 8 v19Block8_0 = true := by decide +kernel
def v19Nodes8 : List NodeSpec := v19Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check8 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 8 v19Nodes8 = true := v19Test8_0
def v19Bucket8 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 8 xs.toFinset) v19Bucket8 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19EmptyOk v19Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 9 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,1,17)]) (by decide +kernel) v19Bucket8Ok (by decide +kernel)
def v20R : List Nat := varsOf 41
def v20G : Nat := 0xffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00
def v20Pos : List Nat := [33,40,9,9,40,33]
def v20Neg : List Nat := [32,32,1,8,8,1]
def v20Mask : Nat := fullMask 6
def v20Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v20Steps : List (Nat × Nat × Nat) := []
def v20W : BT Decor := buildWiresBT 2 v20Base v20Steps
def v20AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(0,3)],[(0,5)],[(3,5),(0,3)],[(3,5),(0,5)]]
def v20Autos : BT (List (Nat × Nat)) := btOfList 3 v20AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Pairs : goodPairs v20G v20Pos v20Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20BaseOk : ∀ x ∈ v20Base, faithful v20Pos v20Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20WOk : btAll (fun x => faithful v20Pos v20Neg x ∧ x.1 < 2^256) v20W := buildWiresBT_faithful v20BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v20G = v20G) v20Autos := btAll_ofList (autos_of (by decide +kernel))
def v20SliceList : List (Option (Nat × Nat)) := []
def v20Slices : BT (Option (Nat × Nat)) := btOfList 1 v20SliceList
def v20Specs : List PoolSpec := []
def v20Pools : BT (Option BoundPool) := buildPoolsBT 1 v20W v20R v20Slices v20Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v20R v20G p.1 p.2) v20Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v20R v20G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v20R v20G c) v20Pools := buildPoolsBT_sound v20SlicesOk
def v20Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v20G (3 - 1) xs.toFinset) v20Empty := trivial
def v20Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Test3_0 : checkNodesBT v20W v20G v20Mask v20Pools v20Autos v20Empty 3 v20Block3_0 = true := by decide +kernel
def v20Nodes3 : List NodeSpec := v20Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Check3 : checkNodesBT v20W v20G v20Mask v20Pools v20Autos v20Empty 3 v20Nodes3 = true := v20Test3_0
def v20Bucket3 : BT (List (List Nat)) := buildBucketsBT v20W v20Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v20G 3 xs.toFinset) v20Bucket3 := buildBucketsBT_sound (by decide) v20Pairs v20WOk v20PoolsOk v20AutosOk v20EmptyOk v20Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v20Bucket3Ok (by decide +kernel)
def v21R : List Nat := varsOf 43
def v21G : Nat := 0xeeaaeeaa88008800eeaaeeaa88008800eeaaeeaa88008800eeaaeeaa88008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,9,11)]) (by decide +kernel) v20Bound
def v22R : List Nat := varsOf 45
def v22G : Nat := 0xfaaafaaaa000a000faaafaaaa000a000faaafaaaa000a000faaafaaaa000a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,9,13)]) (by decide +kernel) v20Bound
def v23R : List Nat := varsOf 44
def v23G : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def v23Pos : List Nat := [36,40,12,12,40,36]
def v23Neg : List Nat := [32,32,4,8,8,4]
def v23Mask : Nat := fullMask 6
def v23Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v23Steps : List (Nat × Nat × Nat) := []
def v23W : BT Decor := buildWiresBT 2 v23Base v23Steps
def v23AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(3,5),(2,3)],[(3,5),(2,5)]]
def v23Autos : BT (List (Nat × Nat)) := btOfList 3 v23AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Pairs : goodPairs v23G v23Pos v23Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23BaseOk : ∀ x ∈ v23Base, faithful v23Pos v23Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23WOk : btAll (fun x => faithful v23Pos v23Neg x ∧ x.1 < 2^256) v23W := buildWiresBT_faithful v23BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v23G = v23G) v23Autos := btAll_ofList (autos_of (by decide +kernel))
def v23SliceList : List (Option (Nat × Nat)) := []
def v23Slices : BT (Option (Nat × Nat)) := btOfList 1 v23SliceList
def v23Specs : List PoolSpec := []
def v23Pools : BT (Option BoundPool) := buildPoolsBT 1 v23W v23R v23Slices v23Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v23R v23G p.1 p.2) v23Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v23R v23G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v23R v23G c) v23Pools := buildPoolsBT_sound v23SlicesOk
def v23Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G (3 - 1) xs.toFinset) v23Empty := trivial
def v23Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test3_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 3 v23Block3_0 = true := by decide +kernel
def v23Nodes3 : List NodeSpec := v23Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check3 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 3 v23Nodes3 = true := v23Test3_0
def v23Bucket3 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 3 xs.toFinset) v23Bucket3 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23EmptyOk v23Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36)]) (by decide +kernel) v23Bucket3Ok (by decide +kernel)
def v25R : List Nat := varsOf 38
def v25G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v25Pos : List Nat := [34,36,6,6,36,34]
def v25Neg : List Nat := [32,32,2,4,4,2]
def v25Mask : Nat := fullMask 6
def v25Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v25Steps : List (Nat × Nat × Nat) := []
def v25W : BT Decor := buildWiresBT 2 v25Base v25Steps
def v25AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
def v25Autos : BT (List (Nat × Nat)) := btOfList 3 v25AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Pairs : goodPairs v25G v25Pos v25Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25BaseOk : ∀ x ∈ v25Base, faithful v25Pos v25Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25WOk : btAll (fun x => faithful v25Pos v25Neg x ∧ x.1 < 2^256) v25W := buildWiresBT_faithful v25BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v25G = v25G) v25Autos := btAll_ofList (autos_of (by decide +kernel))
def v25SliceList : List (Option (Nat × Nat)) := []
def v25Slices : BT (Option (Nat × Nat)) := btOfList 1 v25SliceList
def v25Specs : List PoolSpec := []
def v25Pools : BT (Option BoundPool) := buildPoolsBT 1 v25W v25R v25Slices v25Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v25R v25G p.1 p.2) v25Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v25R v25G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v25R v25G c) v25Pools := buildPoolsBT_sound v25SlicesOk
def v25Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v25G (3 - 1) xs.toFinset) v25Empty := trivial
def v25Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Test3_0 : checkNodesBT v25W v25G v25Mask v25Pools v25Autos v25Empty 3 v25Block3_0 = true := by decide +kernel
def v25Nodes3 : List NodeSpec := v25Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Check3 : checkNodesBT v25W v25G v25Mask v25Pools v25Autos v25Empty 3 v25Nodes3 = true := v25Test3_0
def v25Bucket3 : BT (List (List Nat)) := buildBucketsBT v25W v25Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v25G 3 xs.toFinset) v25Bucket3 := buildBucketsBT_sound (by decide) v25Pairs v25WOk v25PoolsOk v25AutosOk v25EmptyOk v25Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v25Bucket3Ok (by decide +kernel)
def v26R : List Nat := varsOf 42
def v26G : Nat := 0xffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00
def v26Pos : List Nat := [34,40,10,10,40,34]
def v26Neg : List Nat := [32,32,2,8,8,2]
def v26Mask : Nat := fullMask 6
def v26Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v26Steps : List (Nat × Nat × Nat) := []
def v26W : BT Decor := buildWiresBT 2 v26Base v26Steps
def v26AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(3,5),(1,3)],[(3,5),(1,5)]]
def v26Autos : BT (List (Nat × Nat)) := btOfList 3 v26AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Pairs : goodPairs v26G v26Pos v26Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26BaseOk : ∀ x ∈ v26Base, faithful v26Pos v26Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26WOk : btAll (fun x => faithful v26Pos v26Neg x ∧ x.1 < 2^256) v26W := buildWiresBT_faithful v26BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v26G = v26G) v26Autos := btAll_ofList (autos_of (by decide +kernel))
def v26SliceList : List (Option (Nat × Nat)) := []
def v26Slices : BT (Option (Nat × Nat)) := btOfList 1 v26SliceList
def v26Specs : List PoolSpec := []
def v26Pools : BT (Option BoundPool) := buildPoolsBT 1 v26W v26R v26Slices v26Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v26R v26G p.1 p.2) v26Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v26R v26G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v26R v26G c) v26Pools := buildPoolsBT_sound v26SlicesOk
def v26Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G (3 - 1) xs.toFinset) v26Empty := trivial
def v26Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Test3_0 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Empty 3 v26Block3_0 = true := by decide +kernel
def v26Nodes3 : List NodeSpec := v26Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Check3 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Empty 3 v26Nodes3 = true := v26Test3_0
def v26Bucket3 : BT (List (List Nat)) := buildBucketsBT v26W v26Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G 3 xs.toFinset) v26Bucket3 := buildBucketsBT_sound (by decide) v26Pairs v26WOk v26PoolsOk v26AutosOk v26EmptyOk v26Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) v26Bucket3Ok (by decide +kernel)
def v24R : List Nat := varsOf 46
def v24G : Nat := 0xfcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000
def v24Pos : List Nat := [42,44,44,42,38,44,14,14,38,14,42,38]
def v24Neg : List Nat := [40,40,36,10,6,12,12,10,36,6,34,34]
def v24Mask : Nat := fullMask 12
def v24Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v24Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v24W : BT Decor := buildWiresBT 4 v24Base v24Steps
def v24AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(1,2)],[(1,3)],[(1,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(1,2)],[(2,3),(1,2)],[(2,5),(1,2)],[(2,3),(1,3)],[(3,5),(1,3)],[(2,5),(1,3)],[(2,5),(1,5)],[(3,5),(1,5)],[(2,3),(1,5)],[(3,5),(2,3),(1,2)],[(3,5),(2,5),(1,2)],[(3,5),(2,3),(1,3)],[(3,5),(2,5),(1,3)],[(3,5),(2,5),(1,5)],[(3,5),(2,3),(1,5)]]
def v24Autos : BT (List (Nat × Nat)) := btOfList 5 v24AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Pairs : goodPairs v24G v24Pos v24Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24BaseOk : ∀ x ∈ v24Base, faithful v24Pos v24Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24WOk : btAll (fun x => faithful v24Pos v24Neg x ∧ x.1 < 2^256) v24W := buildWiresBT_faithful v24BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v24G = v24G) v24Autos := btAll_ofList (autos_of (by decide +kernel))
def v24SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 32,4)]
def v24Slices : BT (Option (Nat × Nat)) := btOfList 2 v24SliceList
def v24Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v24Pools : BT (Option BoundPool) := buildPoolsBT 2 v24W v24R v24Slices v24Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice3 : Slice v24R v24G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice2 : Slice v24R v24G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice1 : Slice v24R v24G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Slice0 : Slice v24R v24G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v24R v24G p.1 p.2) v24Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v24R v24G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v24Slice0) (forall_cons (fun _ h => by cases h; exact v24Slice1) (forall_cons (fun _ h => by cases h; exact v24Slice2) (forall_cons (fun _ h => by cases h; exact v24Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v24R v24G c) v24Pools := buildPoolsBT_sound v24SlicesOk
def v24Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G (3 - 1) xs.toFinset) v24Empty := trivial
def v24Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test3_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 3 v24Block3_0 = true := by decide +kernel
def v24Nodes3 : List NodeSpec := v24Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check3 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Empty 3 v24Nodes3 = true := v24Test3_0
def v24Bucket3 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 3 xs.toFinset) v24Bucket3 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24EmptyOk v24Check3
def v24Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test4_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket3 4 v24Block4_0 = true := by decide +kernel
def v24Nodes4 : List NodeSpec := v24Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check4 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket3 4 v24Nodes4 = true := v24Test4_0
def v24Bucket4 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 4 xs.toFinset) v24Bucket4 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket3Ok v24Check4
def v24Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test5_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket4 5 v24Block5_0 = true := by decide +kernel
def v24Nodes5 : List NodeSpec := v24Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check5 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket4 5 v24Nodes5 = true := v24Test5_0
def v24Bucket5 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 5 xs.toFinset) v24Bucket5 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket4Ok v24Check5
def v24Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Test6_0 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket5 6 v24Block6_0 = true := by decide +kernel
def v24Nodes6 : List NodeSpec := v24Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Check6 : checkNodesBT v24W v24G v24Mask v24Pools v24Autos v24Bucket5 6 v24Nodes6 = true := v24Test6_0
def v24Bucket6 : BT (List (List Nat)) := buildBucketsBT v24W v24Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v24G 6 xs.toFinset) v24Bucket6 := buildBucketsBT_sound (by decide) v24Pairs v24WOk v24PoolsOk v24AutosOk v24Bucket5Ok v24Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 7 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 5,6,38)]) (by decide +kernel) v24Bucket6Ok (by decide +kernel)
def v28R : List Nat := varsOf 35
def v28G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
def v28Pos : List Nat := [33,34,3,3,34,33]
def v28Neg : List Nat := [32,32,1,2,2,1]
def v28Mask : Nat := fullMask 6
def v28Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v28Steps : List (Nat × Nat × Nat) := []
def v28W : BT Decor := buildWiresBT 2 v28Base v28Steps
def v28AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
def v28Autos : BT (List (Nat × Nat)) := btOfList 3 v28AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Pairs : goodPairs v28G v28Pos v28Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28BaseOk : ∀ x ∈ v28Base, faithful v28Pos v28Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28WOk : btAll (fun x => faithful v28Pos v28Neg x ∧ x.1 < 2^256) v28W := buildWiresBT_faithful v28BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v28G = v28G) v28Autos := btAll_ofList (autos_of (by decide +kernel))
def v28SliceList : List (Option (Nat × Nat)) := []
def v28Slices : BT (Option (Nat × Nat)) := btOfList 1 v28SliceList
def v28Specs : List PoolSpec := []
def v28Pools : BT (Option BoundPool) := buildPoolsBT 1 v28W v28R v28Slices v28Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v28R v28G p.1 p.2) v28Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v28R v28G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v28R v28G c) v28Pools := buildPoolsBT_sound v28SlicesOk
def v28Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G (3 - 1) xs.toFinset) v28Empty := trivial
def v28Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test3_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Empty 3 v28Block3_0 = true := by decide +kernel
def v28Nodes3 : List NodeSpec := v28Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check3 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Empty 3 v28Nodes3 = true := v28Test3_0
def v28Bucket3 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 3 xs.toFinset) v28Bucket3 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28EmptyOk v28Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33)]) (by decide +kernel) v28Bucket3Ok (by decide +kernel)
def v29R : List Nat := varsOf 37
def v29G : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0
def v29Pos : List Nat := [33,36,5,5,36,33]
def v29Neg : List Nat := [32,32,1,4,4,1]
def v29Mask : Nat := fullMask 6
def v29Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v29Steps : List (Nat × Nat × Nat) := []
def v29W : BT Decor := buildWiresBT 2 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(0,2)],[(0,5)],[(2,5),(0,2)],[(2,5),(0,5)]]
def v29Autos : BT (List (Nat × Nat)) := btOfList 3 v29AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Pairs : goodPairs v29G v29Pos v29Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29BaseOk : ∀ x ∈ v29Base, faithful v29Pos v29Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29WOk : btAll (fun x => faithful v29Pos v29Neg x ∧ x.1 < 2^256) v29W := buildWiresBT_faithful v29BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v29G = v29G) v29Autos := btAll_ofList (autos_of (by decide +kernel))
def v29SliceList : List (Option (Nat × Nat)) := []
def v29Slices : BT (Option (Nat × Nat)) := btOfList 1 v29SliceList
def v29Specs : List PoolSpec := []
def v29Pools : BT (Option BoundPool) := buildPoolsBT 1 v29W v29R v29Slices v29Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v29R v29G p.1 p.2) v29Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v29R v29G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v29R v29G c) v29Pools := buildPoolsBT_sound v29SlicesOk
def v29Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G (3 - 1) xs.toFinset) v29Empty := trivial
def v29Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test3_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 3 v29Block3_0 = true := by decide +kernel
def v29Nodes3 : List NodeSpec := v29Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check3 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 3 v29Nodes3 = true := v29Test3_0
def v29Bucket3 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 3 xs.toFinset) v29Bucket3 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29EmptyOk v29Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v29Bucket3Ok (by decide +kernel)
def v27R : List Nat := varsOf 39
def v27G : Nat := 0xfefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8
def v27Pos : List Nat := [5,6,3,3,6,5,33,36,34,36,33,34]
def v27Neg : List Nat := [4,4,1,2,2,1,1,4,2,32,32,32]
def v27Mask : Nat := fullMask 12
def v27Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2334,280),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v27Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v27W : BT Decor := buildWiresBT 4 v27Base v27Steps
def v27AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(0,1)],[(0,2)],[(0,5)],[(2,5),(1,2)],[(2,5),(1,5)],[(2,5),(0,1)],[(1,2),(0,1)],[(1,5),(0,1)],[(1,2),(0,2)],[(2,5),(0,2)],[(1,5),(0,2)],[(1,5),(0,5)],[(2,5),(0,5)],[(1,2),(0,5)],[(2,5),(1,2),(0,1)],[(2,5),(1,5),(0,1)],[(2,5),(1,2),(0,2)],[(2,5),(1,5),(0,2)],[(2,5),(1,5),(0,5)],[(2,5),(1,2),(0,5)]]
def v27Autos : BT (List (Nat × Nat)) := btOfList 5 v27AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Pairs : goodPairs v27G v27Pos v27Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27BaseOk : ∀ x ∈ v27Base, faithful v27Pos v27Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27WOk : btAll (fun x => faithful v27Pos v27Neg x ∧ x.1 < 2^256) v27W := buildWiresBT_faithful v27BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v27G = v27G) v27Autos := btAll_ofList (autos_of (by decide +kernel))
def v27SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 32 0,4)]
def v27Slices : BT (Option (Nat × Nat)) := btOfList 2 v27SliceList
def v27Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v27Pools : BT (Option BoundPool) := buildPoolsBT 2 v27W v27R v27Slices v27Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice3 : Slice v27R v27G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice2 : Slice v27R v27G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice1 : Slice v27R v27G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice0 : Slice v27R v27G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v27R v27G p.1 p.2) v27Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v27R v27G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v27Slice0) (forall_cons (fun _ h => by cases h; exact v27Slice1) (forall_cons (fun _ h => by cases h; exact v27Slice2) (forall_cons (fun _ h => by cases h; exact v27Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v27R v27G c) v27Pools := buildPoolsBT_sound v27SlicesOk
def v27Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G (3 - 1) xs.toFinset) v27Empty := trivial
def v27Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test3_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 3 v27Block3_0 = true := by decide +kernel
def v27Nodes3 : List NodeSpec := v27Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check3 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 3 v27Nodes3 = true := v27Test3_0
def v27Bucket3 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 3 xs.toFinset) v27Bucket3 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27EmptyOk v27Check3
def v27Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test4_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket3 4 v27Block4_0 = true := by decide +kernel
def v27Nodes4 : List NodeSpec := v27Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check4 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket3 4 v27Nodes4 = true := v27Test4_0
def v27Bucket4 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 4 xs.toFinset) v27Bucket4 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27Bucket3Ok v27Check4
def v27Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test5_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket4 5 v27Block5_0 = true := by decide +kernel
def v27Nodes5 : List NodeSpec := v27Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check5 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket4 5 v27Nodes5 = true := v27Test5_0
def v27Bucket5 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 5 xs.toFinset) v27Bucket5 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27Bucket4Ok v27Check5
def v27Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test6_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket5 6 v27Block6_0 = true := by decide +kernel
def v27Nodes6 : List NodeSpec := v27Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check6 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket5 6 v27Nodes6 = true := v27Test6_0
def v27Bucket6 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 6 xs.toFinset) v27Bucket6 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27Bucket5Ok v27Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v27Bucket6Ok (by decide +kernel)
def v30R : List Nat := varsOf 43
def v30G : Nat := 0xffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88
def v30Pos : List Nat := [9,10,3,3,10,9,33,40,34,40,33,34]
def v30Neg : List Nat := [8,8,1,2,2,1,1,8,2,32,32,32]
def v30Mask : Nat := fullMask 12
def v30Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v30Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v30W : BT Decor := buildWiresBT 4 v30Base v30Steps
def v30AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(0,1)],[(0,3)],[(0,5)],[(3,5),(1,3)],[(3,5),(1,5)],[(3,5),(0,1)],[(1,3),(0,1)],[(1,5),(0,1)],[(1,3),(0,3)],[(3,5),(0,3)],[(1,5),(0,3)],[(1,5),(0,5)],[(3,5),(0,5)],[(1,3),(0,5)],[(3,5),(1,3),(0,1)],[(3,5),(1,5),(0,1)],[(3,5),(1,3),(0,3)],[(3,5),(1,5),(0,3)],[(3,5),(1,5),(0,5)],[(3,5),(1,3),(0,5)]]
def v30Autos : BT (List (Nat × Nat)) := btOfList 5 v30AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Pairs : goodPairs v30G v30Pos v30Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30BaseOk : ∀ x ∈ v30Base, faithful v30Pos v30Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30WOk : btAll (fun x => faithful v30Pos v30Neg x ∧ x.1 < 2^256) v30W := buildWiresBT_faithful v30BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v30G = v30G) v30Autos := btAll_ofList (autos_of (by decide +kernel))
def v30SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 8 0,4),some (subcubeFast 32 0,4)]
def v30Slices : BT (Option (Nat × Nat)) := btOfList 2 v30SliceList
def v30Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v30Pools : BT (Option BoundPool) := buildPoolsBT 2 v30W v30R v30Slices v30Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice3 : Slice v30R v30G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice2 : Slice v30R v30G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice1 : Slice v30R v30G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice0 : Slice v30R v30G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v30R v30G p.1 p.2) v30Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v30R v30G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v30Slice0) (forall_cons (fun _ h => by cases h; exact v30Slice1) (forall_cons (fun _ h => by cases h; exact v30Slice2) (forall_cons (fun _ h => by cases h; exact v30Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v30R v30G c) v30Pools := buildPoolsBT_sound v30SlicesOk
def v30Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G (3 - 1) xs.toFinset) v30Empty := trivial
def v30Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test3_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 3 v30Block3_0 = true := by decide +kernel
def v30Nodes3 : List NodeSpec := v30Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check3 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 3 v30Nodes3 = true := v30Test3_0
def v30Bucket3 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 3 xs.toFinset) v30Bucket3 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30EmptyOk v30Check3
def v30Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test4_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket3 4 v30Block4_0 = true := by decide +kernel
def v30Nodes4 : List NodeSpec := v30Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check4 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket3 4 v30Nodes4 = true := v30Test4_0
def v30Bucket4 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 4 xs.toFinset) v30Bucket4 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket3Ok v30Check4
def v30Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test5_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Block5_0 = true := by decide +kernel
def v30Nodes5 : List NodeSpec := v30Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check5 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Nodes5 = true := v30Test5_0
def v30Bucket5 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 5 xs.toFinset) v30Bucket5 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket4Ok v30Check5
def v30Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test6_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket5 6 v30Block6_0 = true := by decide +kernel
def v30Nodes6 : List NodeSpec := v30Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check6 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket5 6 v30Nodes6 = true := v30Test6_0
def v30Bucket6 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 6 xs.toFinset) v30Bucket6 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket5Ok v30Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v30Bucket6Ok (by decide +kernel)
def v31R : List Nat := varsOf 45
def v31G : Nat := 0xfffafffafaa0faa0fffafffafaa0faa0fffafffafaa0faa0fffafffafaa0faa0
def v31Pos : List Nat := [9,12,5,5,12,9,33,40,36,40,33,36]
def v31Neg : List Nat := [8,8,1,4,4,1,1,8,4,32,32,32]
def v31Mask : Nat := fullMask 12
def v31Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v31Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v31W : BT Decor := buildWiresBT 4 v31Base v31Steps
def v31AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(0,2)],[(0,3)],[(0,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(0,2)],[(2,3),(0,2)],[(2,5),(0,2)],[(2,3),(0,3)],[(3,5),(0,3)],[(2,5),(0,3)],[(2,5),(0,5)],[(3,5),(0,5)],[(2,3),(0,5)],[(3,5),(2,3),(0,2)],[(3,5),(2,5),(0,2)],[(3,5),(2,3),(0,3)],[(3,5),(2,5),(0,3)],[(3,5),(2,5),(0,5)],[(3,5),(2,3),(0,5)]]
def v31Autos : BT (List (Nat × Nat)) := btOfList 5 v31AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Pairs : goodPairs v31G v31Pos v31Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31BaseOk : ∀ x ∈ v31Base, faithful v31Pos v31Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31WOk : btAll (fun x => faithful v31Pos v31Neg x ∧ x.1 < 2^256) v31W := buildWiresBT_faithful v31BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v31G = v31G) v31Autos := btAll_ofList (autos_of (by decide +kernel))
def v31SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 32 0,4)]
def v31Slices : BT (Option (Nat × Nat)) := btOfList 2 v31SliceList
def v31Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v31Pools : BT (Option BoundPool) := buildPoolsBT 2 v31W v31R v31Slices v31Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Slice3 : Slice v31R v31G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Slice2 : Slice v31R v31G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Slice1 : Slice v31R v31G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Slice0 : Slice v31R v31G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v31R v31G p.1 p.2) v31Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v31R v31G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v31Slice0) (forall_cons (fun _ h => by cases h; exact v31Slice1) (forall_cons (fun _ h => by cases h; exact v31Slice2) (forall_cons (fun _ h => by cases h; exact v31Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v31R v31G c) v31Pools := buildPoolsBT_sound v31SlicesOk
def v31Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v31G (3 - 1) xs.toFinset) v31Empty := trivial
def v31Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Test3_0 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Empty 3 v31Block3_0 = true := by decide +kernel
def v31Nodes3 : List NodeSpec := v31Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Check3 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Empty 3 v31Nodes3 = true := v31Test3_0
def v31Bucket3 : BT (List (List Nat)) := buildBucketsBT v31W v31Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v31G 3 xs.toFinset) v31Bucket3 := buildBucketsBT_sound (by decide) v31Pairs v31WOk v31PoolsOk v31AutosOk v31EmptyOk v31Check3
def v31Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Test4_0 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket3 4 v31Block4_0 = true := by decide +kernel
def v31Nodes4 : List NodeSpec := v31Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Check4 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket3 4 v31Nodes4 = true := v31Test4_0
def v31Bucket4 : BT (List (List Nat)) := buildBucketsBT v31W v31Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v31G 4 xs.toFinset) v31Bucket4 := buildBucketsBT_sound (by decide) v31Pairs v31WOk v31PoolsOk v31AutosOk v31Bucket3Ok v31Check4
def v31Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Test5_0 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket4 5 v31Block5_0 = true := by decide +kernel
def v31Nodes5 : List NodeSpec := v31Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Check5 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket4 5 v31Nodes5 = true := v31Test5_0
def v31Bucket5 : BT (List (List Nat)) := buildBucketsBT v31W v31Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v31G 5 xs.toFinset) v31Bucket5 := buildBucketsBT_sound (by decide) v31Pairs v31WOk v31PoolsOk v31AutosOk v31Bucket4Ok v31Check5
def v31Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Test6_0 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket5 6 v31Block6_0 = true := by decide +kernel
def v31Nodes6 : List NodeSpec := v31Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Check6 : checkNodesBT v31W v31G v31Mask v31Pools v31Autos v31Bucket5 6 v31Nodes6 = true := v31Test6_0
def v31Bucket6 : BT (List (List Nat)) := buildBucketsBT v31W v31Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v31G 6 xs.toFinset) v31Bucket6 := buildBucketsBT_sound (by decide) v31Pairs v31WOk v31PoolsOk v31AutosOk v31Bucket5Ok v31Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v31Bucket6Ok (by decide +kernel)
def v32R : List Nat := varsOf 46
def v32G : Nat := 0xfffffffffcc0fcc0fffffffffcc0fcc0fffffffffcc0fcc0fffffffffcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) v2Bound
def v33R : List Nat := varsOf 47
def v33G : Nat := 0xfeeafeeae880e880feeafeeae880e880feeafeeae880e880feeafeeae880e880
def v33Pos : List Nat := [13,14,7,7,11,14,7,14,11,38,33,33,11,13,13,38,38,41,42]
def v33Neg : List Nat := [12,12,5,6,10,10,3,6,3,6,1,32,9,9,5,36,34,9,34]
def v33Mask : Nat := fullMask 19
def v33Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x27d5d,0x27544),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x593fe,0x503f8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1e2ef,0xc28f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x671b3,0x23033),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x78e00,0x58800)]
def v33Steps : List (Nat × Nat × Nat) := []
def v33W : BT Decor := buildWiresBT 3 v33Base v33Steps
def v33AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,5)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,5)],[(1,2),(0,5)],[(1,3),(0,5)],[(2,3),(1,2),(0,5)],[(2,3),(1,3),(0,5)]]
def v33Autos : BT (List (Nat × Nat)) := btOfList 4 v33AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Pairs : goodPairs v33G v33Pos v33Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33BaseOk : ∀ x ∈ v33Base, faithful v33Pos v33Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33WOk : btAll (fun x => faithful v33Pos v33Neg x ∧ x.1 < 2^256) v33W := buildWiresBT_faithful v33BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v33G = v33G) v33Autos := btAll_ofList (autos_of (by decide +kernel))
def v33SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,7),some (subcubeFast 0 4,7),some (subcubeFast 0 8,7),some (subcubeFast 1 0,7)]
def v33Slices : BT (Option (Nat × Nat)) := btOfList 2 v33SliceList
def v33Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v33Pools : BT (Option BoundPool) := buildPoolsBT 2 v33W v33R v33Slices v33Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice3 : Slice v33R v33G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice2 : Slice v33R v33G (subcubeFast 0 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice1 : Slice v33R v33G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice0 : Slice v33R v33G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v33R v33G p.1 p.2) v33Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v33R v33G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v33Slice0) (forall_cons (fun _ h => by cases h; exact v33Slice1) (forall_cons (fun _ h => by cases h; exact v33Slice2) (forall_cons (fun _ h => by cases h; exact v33Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v33R v33G c) v33Pools := buildPoolsBT_sound v33SlicesOk
def v33Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G (8 - 1) xs.toFinset) v33Empty := trivial
def v33Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test8_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 8 v33Block8_0 = true := by decide +kernel
def v33Nodes8 : List NodeSpec := v33Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check8 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 8 v33Nodes8 = true := v33Test8_0
def v33Bucket8 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 8 xs.toFinset) v33Bucket8 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33EmptyOk v33Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 9 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 5,1,33)]) (by decide +kernel) v33Bucket8Ok (by decide +kernel)
def v35R : List Nat := varsOf 49
def v35G : Nat := 0xffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000
def v35Pos : List Nat := [33,48,17,17,48,33]
def v35Neg : List Nat := [32,32,1,16,16,1]
def v35Mask : Nat := fullMask 6
def v35Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v35Steps : List (Nat × Nat × Nat) := []
def v35W : BT Decor := buildWiresBT 2 v35Base v35Steps
def v35AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(0,4)],[(0,5)],[(4,5),(0,4)],[(4,5),(0,5)]]
def v35Autos : BT (List (Nat × Nat)) := btOfList 3 v35AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Pairs : goodPairs v35G v35Pos v35Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35BaseOk : ∀ x ∈ v35Base, faithful v35Pos v35Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35WOk : btAll (fun x => faithful v35Pos v35Neg x ∧ x.1 < 2^256) v35W := buildWiresBT_faithful v35BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v35G = v35G) v35Autos := btAll_ofList (autos_of (by decide +kernel))
def v35SliceList : List (Option (Nat × Nat)) := []
def v35Slices : BT (Option (Nat × Nat)) := btOfList 1 v35SliceList
def v35Specs : List PoolSpec := []
def v35Pools : BT (Option BoundPool) := buildPoolsBT 1 v35W v35R v35Slices v35Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v35R v35G p.1 p.2) v35Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v35R v35G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v35R v35G c) v35Pools := buildPoolsBT_sound v35SlicesOk
def v35Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G (3 - 1) xs.toFinset) v35Empty := trivial
def v35Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test3_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 3 v35Block3_0 = true := by decide +kernel
def v35Nodes3 : List NodeSpec := v35Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check3 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 3 v35Nodes3 = true := v35Test3_0
def v35Bucket3 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 3 xs.toFinset) v35Bucket3 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35EmptyOk v35Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v35Bucket3Ok (by decide +kernel)
def v34R : List Nat := varsOf 51
def v34G : Nat := 0xeeeeaaaaaaaa0000eeeeaaaaaaaa0000eeeeaaaaaaaa0000eeeeaaaaaaaa0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,48,50)]) (by decide +kernel) v35Bound
def v37R : List Nat := varsOf 52
def v37G : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def v37Pos : List Nat := [36,48,20,20,48,36]
def v37Neg : List Nat := [32,32,4,16,16,4]
def v37Mask : Nat := fullMask 6
def v37Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v37Steps : List (Nat × Nat × Nat) := []
def v37W : BT Decor := buildWiresBT 2 v37Base v37Steps
def v37AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(4,5),(2,4)],[(4,5),(2,5)]]
def v37Autos : BT (List (Nat × Nat)) := btOfList 3 v37AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Pairs : goodPairs v37G v37Pos v37Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37BaseOk : ∀ x ∈ v37Base, faithful v37Pos v37Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37WOk : btAll (fun x => faithful v37Pos v37Neg x ∧ x.1 < 2^256) v37W := buildWiresBT_faithful v37BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v37G = v37G) v37Autos := btAll_ofList (autos_of (by decide +kernel))
def v37SliceList : List (Option (Nat × Nat)) := []
def v37Slices : BT (Option (Nat × Nat)) := btOfList 1 v37SliceList
def v37Specs : List PoolSpec := []
def v37Pools : BT (Option BoundPool) := buildPoolsBT 1 v37W v37R v37Slices v37Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v37R v37G p.1 p.2) v37Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v37R v37G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v37R v37G c) v37Pools := buildPoolsBT_sound v37SlicesOk
def v37Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G (3 - 1) xs.toFinset) v37Empty := trivial
def v37Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Test3_0 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Empty 3 v37Block3_0 = true := by decide +kernel
def v37Nodes3 : List NodeSpec := v37Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Check3 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Empty 3 v37Nodes3 = true := v37Test3_0
def v37Bucket3 : BT (List (List Nat)) := buildBucketsBT v37W v37Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G 3 xs.toFinset) v37Bucket3 := buildBucketsBT_sound (by decide) v37Pairs v37WOk v37PoolsOk v37AutosOk v37EmptyOk v37Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) v37Bucket3Ok (by decide +kernel)
def v36R : List Nat := varsOf 53
def v36G : Nat := 0xfffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0
def v36Pos : List Nat := [17,20,5,5,20,17,33,48,36,48,33,36]
def v36Neg : List Nat := [16,16,1,4,4,1,1,16,4,32,32,32]
def v36Mask : Nat := fullMask 12
def v36Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v36Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v36W : BT Decor := buildWiresBT 4 v36Base v36Steps
def v36AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(0,2)],[(0,4)],[(0,5)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(0,2)],[(2,4),(0,2)],[(2,5),(0,2)],[(2,4),(0,4)],[(4,5),(0,4)],[(2,5),(0,4)],[(2,5),(0,5)],[(4,5),(0,5)],[(2,4),(0,5)],[(4,5),(2,4),(0,2)],[(4,5),(2,5),(0,2)],[(4,5),(2,4),(0,4)],[(4,5),(2,5),(0,4)],[(4,5),(2,5),(0,5)],[(4,5),(2,4),(0,5)]]
def v36Autos : BT (List (Nat × Nat)) := btOfList 5 v36AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Pairs : goodPairs v36G v36Pos v36Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36BaseOk : ∀ x ∈ v36Base, faithful v36Pos v36Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36WOk : btAll (fun x => faithful v36Pos v36Neg x ∧ x.1 < 2^256) v36W := buildWiresBT_faithful v36BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v36G = v36G) v36Autos := btAll_ofList (autos_of (by decide +kernel))
def v36SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 4 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v36Slices : BT (Option (Nat × Nat)) := btOfList 2 v36SliceList
def v36Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v36Pools : BT (Option BoundPool) := buildPoolsBT 2 v36W v36R v36Slices v36Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice3 : Slice v36R v36G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice2 : Slice v36R v36G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice1 : Slice v36R v36G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice0 : Slice v36R v36G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v36R v36G p.1 p.2) v36Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v36R v36G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v36Slice0) (forall_cons (fun _ h => by cases h; exact v36Slice1) (forall_cons (fun _ h => by cases h; exact v36Slice2) (forall_cons (fun _ h => by cases h; exact v36Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v36R v36G c) v36Pools := buildPoolsBT_sound v36SlicesOk
def v36Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G (3 - 1) xs.toFinset) v36Empty := trivial
def v36Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test3_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Empty 3 v36Block3_0 = true := by decide +kernel
def v36Nodes3 : List NodeSpec := v36Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check3 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Empty 3 v36Nodes3 = true := v36Test3_0
def v36Bucket3 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 3 xs.toFinset) v36Bucket3 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36EmptyOk v36Check3
def v36Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_0 = true := by decide +kernel
def v36Nodes4 : List NodeSpec := v36Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check4 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Nodes4 = true := v36Test4_0
def v36Bucket4 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 4 xs.toFinset) v36Bucket4 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket3Ok v36Check4
def v36Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_0 = true := by decide +kernel
def v36Nodes5 : List NodeSpec := v36Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check5 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Nodes5 = true := v36Test5_0
def v36Bucket5 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 5 xs.toFinset) v36Bucket5 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket4Ok v36Check5
def v36Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_0 = true := by decide +kernel
def v36Nodes6 : List NodeSpec := v36Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check6 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Nodes6 = true := v36Test6_0
def v36Bucket6 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 6 xs.toFinset) v36Bucket6 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket5Ok v36Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v36Bucket6Ok (by decide +kernel)
def v38R : List Nat := varsOf 55
def v38G : Nat := 0xeeeeeaeaeaea8080eeeeeaeaeaea8080eeeeeaeaeaea8080eeeeeaeaeaea8080
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 8 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,5,7)]) (by decide +kernel) v36Bound
def v39R : List Nat := varsOf 56
def v39G : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def v39Pos : List Nat := [40,48,24,24,48,40]
def v39Neg : List Nat := [32,32,8,16,16,8]
def v39Mask : Nat := fullMask 6
def v39Base : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v39Steps : List (Nat × Nat × Nat) := []
def v39W : BT Decor := buildWiresBT 2 v39Base v39Steps
def v39AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(4,5),(3,4)],[(4,5),(3,5)]]
def v39Autos : BT (List (Nat × Nat)) := btOfList 3 v39AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Pairs : goodPairs v39G v39Pos v39Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39BaseOk : ∀ x ∈ v39Base, faithful v39Pos v39Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39WOk : btAll (fun x => faithful v39Pos v39Neg x ∧ x.1 < 2^256) v39W := buildWiresBT_faithful v39BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v39G = v39G) v39Autos := btAll_ofList (autos_of (by decide +kernel))
def v39SliceList : List (Option (Nat × Nat)) := []
def v39Slices : BT (Option (Nat × Nat)) := btOfList 1 v39SliceList
def v39Specs : List PoolSpec := []
def v39Pools : BT (Option BoundPool) := buildPoolsBT 1 v39W v39R v39Slices v39Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v39R v39G p.1 p.2) v39Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v39R v39G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v39R v39G c) v39Pools := buildPoolsBT_sound v39SlicesOk
def v39Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G (3 - 1) xs.toFinset) v39Empty := trivial
def v39Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test3_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Empty 3 v39Block3_0 = true := by decide +kernel
def v39Nodes3 : List NodeSpec := v39Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check3 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Empty 3 v39Nodes3 = true := v39Test3_0
def v39Bucket3 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 3 xs.toFinset) v39Bucket3 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39EmptyOk v39Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40)]) (by decide +kernel) v39Bucket3Ok (by decide +kernel)
def v40R : List Nat := varsOf 58
def v40G : Nat := 0xcccccc00cc000000cccccc00cc000000cccccc00cc000000cccccc00cc000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,24,26)]) (by decide +kernel) v39Bound
def v41R : List Nat := varsOf 51
def v41G : Nat := 0xeeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v41Bound : Lower v41R v41G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v28Bound
def v42R : List Nat := varsOf 57
def v42G : Nat := 0xffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00
def v42Pos : List Nat := [17,24,9,9,24,17,33,48,40,48,33,40]
def v42Neg : List Nat := [16,16,1,8,8,1,1,16,8,32,32,32]
def v42Mask : Nat := fullMask 12
def v42Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v42Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v42W : BT Decor := buildWiresBT 4 v42Base v42Steps
def v42AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(0,3)],[(0,4)],[(0,5)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(0,3)],[(3,4),(0,3)],[(3,5),(0,3)],[(3,4),(0,4)],[(4,5),(0,4)],[(3,5),(0,4)],[(3,5),(0,5)],[(4,5),(0,5)],[(3,4),(0,5)],[(4,5),(3,4),(0,3)],[(4,5),(3,5),(0,3)],[(4,5),(3,4),(0,4)],[(4,5),(3,5),(0,4)],[(4,5),(3,5),(0,5)],[(4,5),(3,4),(0,5)]]
def v42Autos : BT (List (Nat × Nat)) := btOfList 5 v42AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Pairs : goodPairs v42G v42Pos v42Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42BaseOk : ∀ x ∈ v42Base, faithful v42Pos v42Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42WOk : btAll (fun x => faithful v42Pos v42Neg x ∧ x.1 < 2^256) v42W := buildWiresBT_faithful v42BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v42G = v42G) v42Autos := btAll_ofList (autos_of (by decide +kernel))
def v42SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v42Slices : BT (Option (Nat × Nat)) := btOfList 2 v42SliceList
def v42Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v42Pools : BT (Option BoundPool) := buildPoolsBT 2 v42W v42R v42Slices v42Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Slice3 : Slice v42R v42G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Slice2 : Slice v42R v42G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Slice1 : Slice v42R v42G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Slice0 : Slice v42R v42G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v42R v42G p.1 p.2) v42Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v42R v42G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v42Slice0) (forall_cons (fun _ h => by cases h; exact v42Slice1) (forall_cons (fun _ h => by cases h; exact v42Slice2) (forall_cons (fun _ h => by cases h; exact v42Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v42R v42G c) v42Pools := buildPoolsBT_sound v42SlicesOk
def v42Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v42G (3 - 1) xs.toFinset) v42Empty := trivial
def v42Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Test3_0 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Empty 3 v42Block3_0 = true := by decide +kernel
def v42Nodes3 : List NodeSpec := v42Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Check3 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Empty 3 v42Nodes3 = true := v42Test3_0
def v42Bucket3 : BT (List (List Nat)) := buildBucketsBT v42W v42Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v42G 3 xs.toFinset) v42Bucket3 := buildBucketsBT_sound (by decide) v42Pairs v42WOk v42PoolsOk v42AutosOk v42EmptyOk v42Check3
def v42Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Test4_0 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket3 4 v42Block4_0 = true := by decide +kernel
def v42Nodes4 : List NodeSpec := v42Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Check4 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket3 4 v42Nodes4 = true := v42Test4_0
def v42Bucket4 : BT (List (List Nat)) := buildBucketsBT v42W v42Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v42G 4 xs.toFinset) v42Bucket4 := buildBucketsBT_sound (by decide) v42Pairs v42WOk v42PoolsOk v42AutosOk v42Bucket3Ok v42Check4
def v42Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Test5_0 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket4 5 v42Block5_0 = true := by decide +kernel
def v42Nodes5 : List NodeSpec := v42Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Check5 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket4 5 v42Nodes5 = true := v42Test5_0
def v42Bucket5 : BT (List (List Nat)) := buildBucketsBT v42W v42Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v42G 5 xs.toFinset) v42Bucket5 := buildBucketsBT_sound (by decide) v42Pairs v42WOk v42PoolsOk v42AutosOk v42Bucket4Ok v42Check5
def v42Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Test6_0 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket5 6 v42Block6_0 = true := by decide +kernel
def v42Nodes6 : List NodeSpec := v42Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Check6 : checkNodesBT v42W v42G v42Mask v42Pools v42Autos v42Bucket5 6 v42Nodes6 = true := v42Test6_0
def v42Bucket6 : BT (List (List Nat)) := buildBucketsBT v42W v42Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v42G 6 xs.toFinset) v42Bucket6 := buildBucketsBT_sound (by decide) v42Pairs v42WOk v42PoolsOk v42AutosOk v42Bucket5Ok v42Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bound : Lower v42R v42G 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v42Bucket6Ok (by decide +kernel)
def v43R : List Nat := varsOf 59
def v43G : Nat := 0xeeeeeeaaeeaa8800eeeeeeaaeeaa8800eeeeeeaaeeaa8800eeeeeeaaeeaa8800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bound : Lower v43R v43G 8 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,9,11)]) (by decide +kernel) v42Bound
def v44R : List Nat := varsOf 53
def v44G : Nat := 0xfafafafafafaa0a0fafafafafafaa0a0fafafafafafaa0a0fafafafafafaa0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bound : Lower v44R v44G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v29Bound
def v45R : List Nat := varsOf 57
def v45G : Nat := 0xffaaffaaffaaaa00ffaaffaaffaaaa00ffaaffaaffaaaa00ffaaffaaffaaaa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bound : Lower v45R v45G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v20Bound
def v46R : List Nat := varsOf 61
def v46G : Nat := 0xfaaafaaafaaaa000faaafaaafaaaa000faaafaaafaaaa000faaafaaafaaaa000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v46Bound : Lower v46R v46G 6 := lift_of (z := 16) (o := 4) (essPairs := [(VAR 2,9,13),(VAR 4,1,17)]) (by decide +kernel) v20Bound
def v47R : List Nat := varsOf 30
def v47G : Nat := 0xfcccfcc0fcccfcc0fcccfcc0fcccfcc0fcccfcc0fcccfcc0fcccfcc0fcccfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v47Bound : Lower v47R v47G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v2Bound
def v48R : List Nat := varsOf 46
def v48G : Nat := 0xfcccfcccfcc0fcc0fcccfcccfcc0fcc0fcccfcccfcc0fcc0fcccfcccfcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bound : Lower v48R v48G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,2,34)]) (by decide +kernel) v2Bound
def v49R : List Nat := varsOf 54
def v49G : Nat := 0xfcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bound : Lower v49R v49G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v25Bound
def v50R : List Nat := varsOf 58
def v50G : Nat := 0xffccffccffcccc00ffccffccffcccc00ffccffccffcccc00ffccffccffcccc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bound : Lower v50R v50G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v26Bound
def v51R : List Nat := varsOf 60
def v51G : Nat := 0xfffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000
def v51Pos : List Nat := [20,24,12,12,24,20,36,48,40,48,36,40]
def v51Neg : List Nat := [16,16,4,8,8,4,4,16,8,32,32,32]
def v51Mask : Nat := fullMask 12
def v51Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1133,100),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v51Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v51W : BT Decor := buildWiresBT 4 v51Base v51Steps
def v51AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(2,3)],[(2,4)],[(2,5)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(2,3)],[(3,4),(2,3)],[(3,5),(2,3)],[(3,4),(2,4)],[(4,5),(2,4)],[(3,5),(2,4)],[(3,5),(2,5)],[(4,5),(2,5)],[(3,4),(2,5)],[(4,5),(3,4),(2,3)],[(4,5),(3,5),(2,3)],[(4,5),(3,4),(2,4)],[(4,5),(3,5),(2,4)],[(4,5),(3,5),(2,5)],[(4,5),(3,4),(2,5)]]
def v51Autos : BT (List (Nat × Nat)) := btOfList 5 v51AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Pairs : goodPairs v51G v51Pos v51Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51BaseOk : ∀ x ∈ v51Base, faithful v51Pos v51Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51WOk : btAll (fun x => faithful v51Pos v51Neg x ∧ x.1 < 2^256) v51W := buildWiresBT_faithful v51BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v51G = v51G) v51Autos := btAll_ofList (autos_of (by decide +kernel))
def v51SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v51Slices : BT (Option (Nat × Nat)) := btOfList 2 v51SliceList
def v51Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v51Pools : BT (Option BoundPool) := buildPoolsBT 2 v51W v51R v51Slices v51Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice3 : Slice v51R v51G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice2 : Slice v51R v51G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice1 : Slice v51R v51G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice0 : Slice v51R v51G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v51R v51G p.1 p.2) v51Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v51R v51G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v51Slice0) (forall_cons (fun _ h => by cases h; exact v51Slice1) (forall_cons (fun _ h => by cases h; exact v51Slice2) (forall_cons (fun _ h => by cases h; exact v51Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v51R v51G c) v51Pools := buildPoolsBT_sound v51SlicesOk
def v51Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G (3 - 1) xs.toFinset) v51Empty := trivial
def v51Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Test3_0 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Empty 3 v51Block3_0 = true := by decide +kernel
def v51Nodes3 : List NodeSpec := v51Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Check3 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Empty 3 v51Nodes3 = true := v51Test3_0
def v51Bucket3 : BT (List (List Nat)) := buildBucketsBT v51W v51Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G 3 xs.toFinset) v51Bucket3 := buildBucketsBT_sound (by decide) v51Pairs v51WOk v51PoolsOk v51AutosOk v51EmptyOk v51Check3
def v51Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Test4_0 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket3 4 v51Block4_0 = true := by decide +kernel
def v51Nodes4 : List NodeSpec := v51Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Check4 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket3 4 v51Nodes4 = true := v51Test4_0
def v51Bucket4 : BT (List (List Nat)) := buildBucketsBT v51W v51Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G 4 xs.toFinset) v51Bucket4 := buildBucketsBT_sound (by decide) v51Pairs v51WOk v51PoolsOk v51AutosOk v51Bucket3Ok v51Check4
def v51Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Test5_0 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket4 5 v51Block5_0 = true := by decide +kernel
def v51Nodes5 : List NodeSpec := v51Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Check5 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket4 5 v51Nodes5 = true := v51Test5_0
def v51Bucket5 : BT (List (List Nat)) := buildBucketsBT v51W v51Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G 5 xs.toFinset) v51Bucket5 := buildBucketsBT_sound (by decide) v51Pairs v51WOk v51PoolsOk v51AutosOk v51Bucket4Ok v51Check5
def v51Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Test6_0 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket5 6 v51Block6_0 = true := by decide +kernel
def v51Nodes6 : List NodeSpec := v51Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Check6 : checkNodesBT v51W v51G v51Mask v51Pools v51Autos v51Bucket5 6 v51Nodes6 = true := v51Test6_0
def v51Bucket6 : BT (List (List Nat)) := buildBucketsBT v51W v51Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v51G 6 xs.toFinset) v51Bucket6 := buildBucketsBT_sound (by decide) v51Pairs v51WOk v51PoolsOk v51AutosOk v51Bucket5Ok v51Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bound : Lower v51R v51G 7 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) v51Bucket6Ok (by decide +kernel)
def v52R : List Nat := varsOf 62
def v52G : Nat := 0xfcccfcc0fcc0c000fcccfcc0fcc0c000fcccfcc0fcc0c000fcccfcc0fcc0c000
def v52Pos : List Nat := [26,28,14,14,22,28,14,28,22,44,38,38,22,26,50,50,50,38,44,14,42,44]
def v52Neg : List Nat := [24,24,10,12,20,20,6,12,6,12,6,36,18,18,48,18,34,34,36,2,34,40]
def v52Mask : Nat := fullMask 22
def v52Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1bfd5d,0x1bb544),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2e1ffe,0x40ff8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c22ef,0x20028f),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1f1b3,0xf033),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x37ce00,0x374800)]
def v52Steps : List (Nat × Nat × Nat) := [(0,1,2),(1,1,2),(0,0,6),(2,1,2)]
def v52W : BT Decor := buildWiresBT 4 v52Base v52Steps
def v52AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,3)],[(4,5),(2,3)]]
def v52Autos : BT (List (Nat × Nat)) := btOfList 2 v52AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Pairs : goodPairs v52G v52Pos v52Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52BaseOk : ∀ x ∈ v52Base, faithful v52Pos v52Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52WOk : btAll (fun x => faithful v52Pos v52Neg x ∧ x.1 < 2^256) v52W := buildWiresBT_faithful v52BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v52G = v52G) v52Autos := btAll_ofList (autos_of (by decide +kernel))
def v52SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,7),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5),some (subcubeFast 4 0,5),some (subcubeFast 4 2,4),some (subcubeFast 16 0,7),some (subcubeFast 32 0,7)]
def v52Slices : BT (Option (Nat × Nat)) := btOfList 4 v52SliceList
def v52Specs : List PoolSpec := [(0,[]),(0,[(0,1,2)]),(5,[]),(6,[]),(0,[(0,1,2),(1,1,2)]),(1,[]),(7,[(0,1,2),(1,1,2)]),(8,[(0,1,2),(1,1,2)]),(2,[]),(7,[(0,1,2)]),(8,[(0,1,2)]),(7,[]),(3,[]),(8,[]),(4,[]),(0,[(1,1,2)]),(7,[(1,1,2)]),(8,[(1,1,2)]),(0,[(2,1,2)]),(7,[(2,1,2)]),(8,[(2,1,2)])]
def v52Pools : BT (Option BoundPool) := buildPoolsBT 5 v52W v52R v52Slices v52Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice8 : Slice v52R v52G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice7 : Slice v52R v52G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice6 : Slice v52R v52G (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice5 : Slice v52R v52G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice4 : Slice v52R v52G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice3 : Slice v52R v52G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice2 : Slice v52R v52G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice1 : Slice v52R v52G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice0 : Slice v52R v52G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v52R v52G p.1 p.2) v52Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v52R v52G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v52Slice0) (forall_cons (fun _ h => by cases h; exact v52Slice1) (forall_cons (fun _ h => by cases h; exact v52Slice2) (forall_cons (fun _ h => by cases h; exact v52Slice3) (forall_cons (fun _ h => by cases h; exact v52Slice4) (forall_cons (fun _ h => by cases h; exact v52Slice5) (forall_cons (fun _ h => by cases h; exact v52Slice6) (forall_cons (fun _ h => by cases h; exact v52Slice7) (forall_cons (fun _ h => by cases h; exact v52Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v52R v52G c) v52Pools := buildPoolsBT_sound v52SlicesOk
def v52Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G (6 - 1) xs.toFinset) v52Empty := trivial
def v52Block6_0 : List NodeSpec := [([0,3,4,5,6],[2,3,4,5,6,7],[0]),([0,1,2,3,4,7],[0,5,8,11,12,13,14,15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test6_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 6 v52Block6_0 = true := by decide +kernel
def v52Nodes6 : List NodeSpec := v52Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check6 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 6 v52Nodes6 = true := v52Test6_0
def v52Bucket6 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 6 xs.toFinset) v52Bucket6 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52EmptyOk v52Check6
def v52Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,5,8,9,10,11,12,13,14],[0]),([0,1,2,3,4,6],[0,5,8,11,12,13,14,15,16,17],[0]),([0,1,2,3,4,8],[0,2,3,5,8,11,12,13,14,18,19,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test7_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket6 7 v52Block7_0 = true := by decide +kernel
def v52Nodes7 : List NodeSpec := v52Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check7 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket6 7 v52Nodes7 = true := v52Test7_0
def v52Bucket7 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 7 xs.toFinset) v52Bucket7 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket6Ok v52Check7
def v52Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,11,13],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test8_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket7 8 v52Block8_0 = true := by decide +kernel
def v52Nodes8 : List NodeSpec := v52Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check8 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket7 8 v52Nodes8 = true := v52Test8_0
def v52Bucket8 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 8 xs.toFinset) v52Bucket8 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket7Ok v52Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bound : Lower v52R v52G 9 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22),(VAR 5,6,38)]) (by decide +kernel) v52Bucket8Ok (by decide +kernel)
def v53R : List Nat := varsOf 31
def v53G : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeeafeeefeeafeeefeeafeeefeeafeeefeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v53Bound : Lower v53R v53G 6 := lift_of (z := 17) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 4,2,18)]) (by decide +kernel) v2Bound
def v54R : List Nat := varsOf 47
def v54G : Nat := 0xfeeefeeefeeafeeafeeefeeefeeafeeafeeefeeefeeafeeafeeefeeefeeafeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Bound : Lower v54R v54G 6 := lift_of (z := 33) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 5,2,34)]) (by decide +kernel) v2Bound
def v55R : List Nat := varsOf 55
def v55G : Nat := 0xfefefefefefee8e8fefefefefefee8e8fefefefefefee8e8fefefefefefee8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bound : Lower v55R v55G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v27Bound
def v56R : List Nat := varsOf 59
def v56G : Nat := 0xffeeffeeffeeee88ffeeffeeffeeee88ffeeffeeffeeee88ffeeffeeffeeee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v56Bound : Lower v56R v56G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v30Bound
def v57R : List Nat := varsOf 61
def v57G : Nat := 0xfffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0
def v57Pos : List Nat := [9,12,5,5,12,9,20,17,17,36,33,33,20,36,24,24,40,40,48,48]
def v57Neg : List Nat := [8,8,1,4,4,1,4,1,16,4,1,32,16,32,8,16,8,32,16,32]
def v57Mask : Nat := fullMask 20
def v57Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3501,1188),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x325e,600),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3c033,0x14003),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcd1c0,0x49100),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf2e00,0xa2800)]
def v57Steps : List (Nat × Nat × Nat) := []
def v57W : BT Decor := buildWiresBT 3 v57Base v57Steps
def v57AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(2,3)],[(2,4)],[(2,5)],[(0,2)],[(0,3)],[(0,4)],[(0,5)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(2,3)],[(3,4),(2,3)],[(3,5),(2,3)],[(3,4),(2,4)],[(4,5),(2,4)],[(3,5),(2,4)],[(3,5),(2,5)],[(4,5),(2,5)],[(3,4),(2,5)],[(4,5),(0,2)],[(3,4),(0,2)],[(3,5),(0,2)],[(2,3),(0,2)],[(2,4),(0,2)],[(2,5),(0,2)],[(2,3),(0,3)],[(4,5),(0,3)],[(3,4),(0,3)],[(3,5),(0,3)],[(2,4),(0,3)]]
def v57Autos : BT (List (Nat × Nat)) := btOfList 6 v57AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Pairs : goodPairs v57G v57Pos v57Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57BaseOk : ∀ x ∈ v57Base, faithful v57Pos v57Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57WOk : btAll (fun x => faithful v57Pos v57Neg x ∧ x.1 < 2^256) v57W := buildWiresBT_faithful v57BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v57G = v57G) v57Autos := btAll_ofList (autos_of (by decide +kernel))
def v57SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,7),some (subcubeFast 4 0,7),some (subcubeFast 8 0,7),some (subcubeFast 16 0,7)]
def v57Slices : BT (Option (Nat × Nat)) := btOfList 2 v57SliceList
def v57Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v57Pools : BT (Option BoundPool) := buildPoolsBT 2 v57W v57R v57Slices v57Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Slice3 : Slice v57R v57G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Slice2 : Slice v57R v57G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Slice1 : Slice v57R v57G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Slice0 : Slice v57R v57G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v57R v57G p.1 p.2) v57Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v57R v57G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v57Slice0) (forall_cons (fun _ h => by cases h; exact v57Slice1) (forall_cons (fun _ h => by cases h; exact v57Slice2) (forall_cons (fun _ h => by cases h; exact v57Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v57R v57G c) v57Pools := buildPoolsBT_sound v57SlicesOk
def v57Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v57G (8 - 1) xs.toFinset) v57Empty := trivial
def v57Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Test8_0 : checkNodesBT v57W v57G v57Mask v57Pools v57Autos v57Empty 8 v57Block8_0 = true := by decide +kernel
def v57Nodes8 : List NodeSpec := v57Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Check8 : checkNodesBT v57W v57G v57Mask v57Pools v57Autos v57Empty 8 v57Nodes8 = true := v57Test8_0
def v57Bucket8 : BT (List (List Nat)) := buildBucketsBT v57W v57Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v57G 8 xs.toFinset) v57Bucket8 := buildBucketsBT_sound (by decide) v57Pairs v57WOk v57PoolsOk v57AutosOk v57EmptyOk v57Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Bound : Lower v57R v57G 9 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v57Bucket8Ok (by decide +kernel)
def v58R : List Nat := varsOf 62
def v58G : Nat := 0xfffffffffffffcc0fffffffffffffcc0fffffffffffffcc0fffffffffffffcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v58Bound : Lower v58R v58G 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,0,16),(VAR 5,0,32)]) (by decide +kernel) v2Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfeeefeeafeeae880feeefeeafeeae880feeefeeafeeae880feeefeeafeeae880
def v0Pos : List Nat := [13,14,7,7,7,14,17,7,14,11,22,17,38,33,33,11,13,13,28,22,38,26,22,26,41,42,50,50,50,22,37,38,28,44,28,44,19,21,17,60,42,11,19,42,17,21,37,50,26,11,7,25,17,60,25,44,25,33,49,50,35,37,38,7,13,21,41]
def v0Neg : List Nat := [12,12,5,6,4,10,16,3,6,3,6,1,6,1,32,9,9,5,12,18,34,24,20,18,9,34,18,34,48,4,5,36,24,40,20,36,18,5,5,56,40,10,3,10,20,20,36,56,10,1,2,9,9,52,1,12,24,48,48,52,1,1,52,1,1,1,1]
def v0Mask : Nat := fullMask 67
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7b75e76704103eadd,0x7b05a04604103aa84),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xd8078f10bef897be,0x50e100e9817a8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3e0a460afe05f15bf,0x48a0706ce046151f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x501eb0b8f03a78323,0x1998b8301258023),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x20d79b4f53cec0c40,0x4f20b09514e80040),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x47ea0c98adf107000,0x4e20c18a9a104000)]
def v0Steps : List (Nat × Nat × Nat) := [(3,0,1),(1,0,2),(3,0,2),(1,0,4),(0,1,2),(2,1,2),(0,1,3),(2,1,3),(2,1,4),(3,0,14),(0,2,3),(1,2,3),(2,2,3),(1,2,4),(2,2,4),(2,2,5),(1,3,4),(2,3,4),(2,3,5),(1,4,5),(1,0,25),(3,5,14),(2,6,25),(1,0,27),(2,1,5),(3,0,17),(0,1,17),(1,0,32),(3,0,32),(2,1,34),(3,0,19),(0,1,19),(0,6,19),(1,0,38),(2,1,38),(1,5,15),(2,1,28),(1,0,12),(0,1,7),(2,7,12),(1,0,44),(1,4,8),(1,5,8),(3,0,22),(0,1,22),(3,8,22),(1,4,48),(3,5,47),(1,4,46),(3,4,46),(3,0,54),(1,5,54),(3,5,54),(1,10,25),(3,0,59),(3,5,59),(1,4,10),(0,2,26),(3,10,26),(1,0,16),(1,4,65),(3,4,65),(1,4,16),(3,0,66),(1,5,66),(3,5,66),(1,16,25),(3,0,72),(3,5,72),(3,16,70),(3,10,22),(1,0,18)]
def v0W : BT Decor := buildWiresBT 7 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,3)],[(4,5),(2,3)]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 2 v0AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Pairs : goodPairs v0G v0Pos v0Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0BaseOk : ∀ x ∈ v0Base, faithful v0Pos v0Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0WOk : btAll (fun x => faithful v0Pos v0Neg x ∧ x.1 < 2^256) v0W := buildWiresBT_faithful v0BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v0G = v0G) v0Autos := btAll_ofList (autos_of (by decide +kernel))
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,6),some (subcubeFast 0 2,9),some (subcubeFast 0 4,8),some (subcubeFast 0 8,8),some (subcubeFast 0 16,6),some (subcubeFast 0 32,6),some (subcubeFast 1 0,9),some (subcubeFast 1 2,7),some (subcubeFast 1 4,5),some (subcubeFast 1 8,5),some (subcubeFast 1 16,5),some (subcubeFast 1 32,5),some (subcubeFast 2 0,6),some (subcubeFast 2 4,5),some (subcubeFast 2 8,5),some (subcubeFast 4 0,8),some (subcubeFast 4 2,7),some (subcubeFast 4 8,5),some (subcubeFast 5 0,5),some (subcubeFast 5 2,4),some (subcubeFast 8 0,8),some (subcubeFast 8 2,7),some (subcubeFast 12 0,5),some (subcubeFast 16 0,9),some (subcubeFast 16 1,5),some (subcubeFast 16 2,7),some (subcubeFast 16 4,7),some (subcubeFast 16 8,7),some (subcubeFast 16 32,5),some (subcubeFast 17 0,7),some (subcubeFast 17 2,4),some (subcubeFast 17 32,4),some (subcubeFast 18 0,5),some (subcubeFast 18 4,4),some (subcubeFast 20 0,5),some (subcubeFast 20 2,4),some (subcubeFast 32 0,9),some (subcubeFast 32 1,5),some (subcubeFast 32 2,7),some (subcubeFast 32 4,7),some (subcubeFast 32 8,7),some (subcubeFast 32 16,5),some (subcubeFast 33 0,7),some (subcubeFast 33 16,4),some (subcubeFast 34 0,5),some (subcubeFast 34 4,4),some (subcubeFast 34 8,4),some (subcubeFast 36 8,4),some (subcubeFast 48 0,7),some (subcubeFast 48 1,4),some (subcubeFast 48 2,4)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(6,[]),(1,[]),(6,[(2,1,4)]),(25,[]),(16,[]),(26,[(3,0,1)]),(21,[]),(23,[(3,0,1)]),(36,[(3,0,1),(2,1,4)]),(7,[]),(27,[(3,0,1)]),(6,[(2,1,4),(1,4,5)]),(1,[(1,4,5)]),(16,[(1,4,5)]),(21,[(1,4,5)]),(7,[(1,4,5)]),(23,[]),(48,[]),(6,[(2,1,4),(3,5,14)]),(1,[(3,5,14)]),(12,[]),(16,[(3,5,14)]),(26,[(3,0,1),(3,5,14)]),(21,[(3,5,14)]),(23,[(3,0,1),(3,5,14)]),(7,[(3,5,14)]),(27,[(3,0,1),(3,5,14)]),(38,[]),(6,[(1,2,3)]),(1,[(1,2,3)]),(2,[(3,0,1)]),(0,[]),(39,[(3,0,1)]),(6,[(1,2,3),(0,1,17)]),(3,[(3,0,1)]),(23,[(3,0,1),(1,2,3),(0,1,17)]),(36,[(3,0,1),(1,2,3),(0,1,17)]),(2,[]),(3,[]),(23,[(1,2,3),(0,1,17)]),(7,[(1,2,3)]),(36,[(1,2,3),(0,1,17)]),(23,[(3,0,1),(1,2,3)]),(36,[(3,0,1),(1,2,3)]),(15,[]),(20,[]),(23,[(1,2,3)]),(13,[]),(36,[(1,2,3)]),(36,[(3,0,1)]),(1,[(1,2,3),(3,0,32)]),(2,[(3,0,32)]),(23,[(1,2,3),(0,1,17),(3,0,32)]),(36,[(1,2,3),(0,1,17),(3,0,32)]),(3,[(3,0,32)]),(26,[(3,0,32)]),(4,[]),(36,[]),(5,[]),(39,[(3,0,32)]),(6,[(1,2,4)]),(1,[(1,2,4)]),(29,[]),(36,[(3,0,1),(1,2,4)]),(21,[(1,2,4)]),(20,[(1,2,4)]),(7,[(1,2,4)]),(3,[(1,2,4)]),(20,[(3,0,1)]),(36,[(1,2,4)]),(1,[(1,2,4),(0,6,19)]),(6,[(1,2,4),(0,6,19)]),(23,[(3,0,1),(0,6,19)]),(36,[(3,0,1),(1,2,4),(0,6,19)]),(27,[(3,0,1),(0,6,19)]),(21,[(1,2,4),(0,6,19)]),(6,[(1,4,5)]),(48,[(3,0,1)]),(15,[(1,4,5)]),(2,[(1,4,5)]),(15,[(3,0,1)]),(40,[(3,0,1)]),(20,[(1,4,5)]),(3,[(1,4,5)]),(1,[(3,0,14),(1,4,5)]),(16,[(3,0,14),(1,4,5)]),(26,[(3,0,14)]),(21,[(3,0,14),(1,4,5)]),(36,[(2,1,4),(3,0,14)]),(27,[(3,0,14)]),(23,[(3,0,14)]),(1,[(1,4,5),(2,6,25)]),(6,[(1,4,5),(2,6,25)]),(16,[(1,4,5),(2,6,25)]),(26,[(3,0,1),(2,6,25)]),(21,[(1,4,5),(2,6,25)]),(23,[(3,0,1),(2,6,25)]),(36,[(3,0,1),(2,6,25)]),(27,[(3,0,1),(2,6,25)]),(1,[(3,0,14)]),(16,[(3,0,14)]),(21,[(3,0,14)]),(1,[(3,0,14),(1,5,15)]),(6,[(2,1,4),(1,5,15)]),(16,[(3,0,14),(1,5,15)]),(26,[(3,0,14),(1,5,15)]),(21,[(3,0,14),(1,5,15)]),(23,[(3,0,14),(1,5,15)]),(27,[(3,0,14),(1,5,15)]),(37,[]),(1,[(1,0,2)]),(6,[(0,1,3)]),(2,[(0,1,3)]),(1,[(1,0,2),(1,0,12)]),(2,[(0,1,3),(1,0,12)]),(23,[(1,0,2),(0,1,3),(1,0,12)]),(16,[(1,0,12)]),(36,[(1,0,2),(0,1,3),(1,0,12)]),(3,[(1,0,2),(1,0,12)]),(20,[(1,0,2)]),(26,[(0,1,3),(1,0,12)]),(39,[(0,1,3),(1,0,12)]),(3,[(1,0,2)]),(23,[(1,0,2),(0,1,3)]),(36,[(1,0,2),(0,1,3)]),(26,[(0,1,3)]),(23,[(0,1,3)]),(23,[(1,0,2)]),(33,[]),(36,[(0,1,3)]),(39,[(0,1,3)]),(36,[(1,0,2)]),(45,[]),(1,[(1,0,2),(2,7,12)]),(6,[(0,1,3),(2,7,12)]),(23,[(1,0,2),(0,1,3),(2,7,12)]),(16,[(2,7,12)]),(36,[(1,0,2),(0,1,3),(2,7,12)]),(3,[(1,0,2),(2,7,12)]),(6,[(2,1,3)]),(2,[(2,1,3)]),(23,[(1,0,2),(2,1,3)]),(36,[(1,0,2),(2,1,3)]),(26,[(2,1,3)]),(23,[(2,1,3)]),(21,[(1,0,2)]),(36,[(2,1,3)]),(39,[(2,1,3)]),(26,[]),(39,[]),(6,[(0,1,7)]),(23,[(1,0,2),(0,1,7)]),(36,[(1,0,2),(0,1,7)]),(14,[]),(1,[(3,0,2)]),(23,[(3,0,2)]),(36,[(3,0,2)]),(1,[(3,0,2),(1,2,4)]),(36,[(3,0,2),(1,2,4)]),(27,[(3,0,2)]),(6,[(1,3,4)]),(1,[(3,0,2),(1,3,4)]),(2,[(1,3,4)]),(3,[(3,0,2)]),(15,[(1,3,4)]),(36,[(3,0,2),(1,3,4)]),(16,[(1,3,4)]),(1,[(1,3,4)]),(6,[(1,3,4),(0,1,22)]),(2,[(1,3,4),(0,1,22)]),(15,[(1,3,4),(0,1,22)]),(23,[(3,0,2),(0,1,22)]),(7,[(1,3,4)]),(20,[(0,1,22)]),(23,[(0,1,22)]),(20,[(3,0,2)]),(36,[(1,3,4),(0,1,22)]),(40,[(3,0,2)]),(8,[]),(36,[(1,3,4)]),(47,[]),(6,[(1,3,4),(3,8,22)]),(1,[(3,0,2),(1,3,4),(3,8,22)]),(2,[(1,3,4),(3,8,22)]),(23,[(3,0,2),(3,8,22)]),(36,[(3,0,2),(1,3,4),(3,8,22)]),(17,[]),(6,[(2,3,4)]),(1,[(3,0,2),(2,3,4)]),(2,[(2,3,4)]),(15,[(2,3,4)]),(36,[(3,0,2),(2,3,4)]),(16,[(2,3,4)]),(1,[(2,3,4)]),(21,[(3,0,2)]),(36,[(2,3,4)]),(6,[(2,3,4),(1,5,8)]),(6,[(1,5,8)]),(27,[(3,0,2),(1,5,8)]),(20,[(3,0,2),(1,5,8)]),(1,[(3,0,2),(1,5,8)]),(21,[(3,0,2),(1,5,8)]),(36,[(2,3,4),(3,0,2)]),(2,[(1,5,8)]),(23,[(3,0,2),(1,5,8)]),(3,[(3,0,2),(1,5,8)]),(27,[]),(1,[(3,0,2),(1,4,5)]),(48,[(3,0,2)]),(1,[(3,0,2),(3,5,14)]),(2,[(2,1,4),(3,5,14)]),(15,[(2,1,4),(3,5,14)]),(25,[(3,0,2)]),(23,[(3,0,2),(3,5,14)]),(36,[(3,0,2),(2,1,4)]),(3,[(2,1,4),(3,5,14)]),(20,[(2,1,4),(3,5,14)]),(23,[(3,5,14)]),(36,[(2,1,4)]),(6,[(1,4,5),(1,4,8)]),(1,[(1,4,5),(3,0,2),(1,4,8)]),(2,[(1,4,5),(1,4,8)]),(36,[(3,0,2),(1,4,8)]),(6,[(1,5,8),(1,4,48)]),(1,[(3,0,2),(1,5,8),(1,4,48)]),(15,[(1,4,48)]),(2,[(1,5,8),(1,4,48)]),(16,[(1,4,48)]),(36,[(3,0,2),(1,4,48)]),(6,[(1,4,8)]),(1,[(3,0,2),(1,4,8)]),(2,[(1,4,8)]),(24,[]),(6,[(1,4,8),(3,5,47)]),(1,[(3,0,2),(1,4,8),(3,5,47)]),(15,[(3,5,47)]),(2,[(1,4,8),(3,5,47)]),(16,[(3,5,47)]),(23,[(3,0,2),(3,5,47)]),(27,[(3,0,2),(3,5,47)]),(1,[(1,0,4)]),(6,[(0,1,2)]),(23,[(0,1,2)]),(1,[(1,0,4),(1,0,2)]),(15,[(1,0,4)]),(2,[(1,0,4),(1,0,44)]),(23,[(1,0,2),(0,1,7),(1,0,44)]),(25,[(1,0,2)]),(21,[(1,0,4),(1,0,2)]),(38,[(1,0,4),(1,0,2)]),(29,[(0,1,7)]),(2,[(1,0,4)]),(21,[(1,0,4)]),(36,[(1,0,4),(0,1,2)]),(27,[(0,1,2)]),(20,[(0,1,2)]),(3,[(0,1,2)]),(3,[(1,0,4)]),(20,[(1,0,4)]),(6,[(0,1,2),(1,4,5)]),(15,[(1,0,4),(1,4,5)]),(48,[(0,1,2)]),(1,[(1,0,4),(1,4,5)]),(2,[(1,0,4),(1,4,5)]),(21,[(1,0,4),(1,4,5)]),(3,[(0,1,2),(1,4,5)]),(3,[(1,0,4),(1,4,5)]),(20,[(1,0,4),(1,4,5)]),(36,[(0,1,2)]),(29,[(0,1,2)]),(36,[(1,0,4)]),(11,[]),(38,[(1,0,4)]),(0,[(1,4,5)]),(15,[(1,4,5),(1,4,46)]),(6,[(0,1,2),(1,4,5),(1,10,25)]),(1,[(1,0,4),(1,4,10)]),(6,[(0,1,2),(1,4,10)]),(7,[(1,4,10)]),(2,[(1,0,4),(1,4,10)]),(36,[(1,0,4),(0,1,2),(1,4,10)]),(21,[(1,0,4),(1,4,10)]),(3,[(0,1,2),(1,4,10)]),(15,[(1,4,5),(1,0,25)]),(1,[(1,4,5),(1,0,25)]),(2,[(1,4,5),(1,0,25)]),(21,[(1,4,5),(1,0,25)]),(26,[(1,0,25)]),(3,[(1,4,5),(1,0,25)]),(20,[(1,4,5),(1,0,25)]),(23,[(1,0,25)]),(25,[(1,0,25)]),(23,[(0,1,2),(1,0,25)]),(42,[(0,1,2)]),(36,[(1,0,25)]),(38,[(1,0,25)]),(36,[(0,1,2),(1,0,25)]),(21,[(1,4,5),(1,0,25),(3,10,26)]),(42,[]),(31,[]),(1,[(1,0,2),(1,4,46)]),(6,[(0,1,7),(1,4,46)]),(15,[(1,4,46)]),(2,[(1,0,44),(1,4,46)]),(21,[(1,0,2),(1,4,46)]),(38,[(1,0,2),(1,4,46)]),(15,[(1,4,46),(3,5,54)]),(6,[(2,1,5)]),(23,[(2,1,5)]),(16,[(1,0,4)]),(26,[(2,1,5)]),(15,[(2,1,5)]),(2,[(2,1,5)]),(20,[(2,1,5)]),(3,[(2,1,5)]),(27,[(2,1,5)]),(6,[(1,4,5),(2,1,5)]),(16,[(1,0,4),(1,4,5)]),(2,[(1,4,5),(2,1,5)]),(3,[(1,4,5),(2,1,5)]),(29,[(2,1,5)]),(6,[(0,2,3)]),(1,[(1,0,4),(0,2,3)]),(23,[(0,2,3)]),(1,[(1,0,4),(0,2,3),(1,0,16)]),(2,[(1,0,4),(1,0,16)]),(3,[(1,0,4),(1,0,16)]),(23,[(0,2,3),(1,0,16)]),(36,[(1,0,4),(0,2,3),(1,0,16)]),(1,[(0,2,3),(1,0,16)]),(29,[(0,2,3)]),(36,[(1,0,4),(0,2,3)]),(1,[(0,2,3)]),(7,[(0,2,3)]),(15,[(2,1,4),(3,0,14)]),(1,[(3,0,14),(0,2,3)]),(2,[(2,1,4),(3,0,14)]),(3,[(2,1,4),(3,0,14)]),(23,[(3,0,14),(0,2,3)]),(36,[(0,2,3)]),(30,[]),(19,[]),(6,[(0,2,3),(1,4,5)]),(48,[(0,2,3)]),(39,[(1,0,4)]),(15,[(1,4,5),(1,4,65)]),(36,[(0,2,3),(1,0,16),(1,4,65)]),(6,[(0,2,3),(1,4,5),(1,16,25)]),(6,[(0,2,3),(1,4,16)]),(1,[(1,0,4),(0,2,3),(1,4,16)]),(2,[(1,0,4),(1,4,16)]),(3,[(1,0,4),(1,4,16)]),(36,[(1,0,4),(0,2,3),(1,4,16)]),(1,[(0,2,3),(1,4,16)]),(16,[(1,4,5),(1,0,25)]),(27,[(1,0,25)]),(23,[(0,2,3),(1,0,25)]),(42,[(0,2,3)]),(39,[(1,0,25)]),(36,[(0,2,3),(1,0,25)]),(15,[(1,4,65),(1,5,66)]),(16,[(1,4,65),(1,5,66)]),(20,[(1,4,65),(1,5,66)]),(6,[(0,2,3),(1,4,65)]),(1,[(0,2,3),(1,0,16),(1,4,65)]),(15,[(1,4,65)]),(2,[(1,0,16),(1,4,65)]),(20,[(1,4,65)]),(3,[(1,0,16),(1,4,65)]),(16,[(1,4,65)]),(15,[(1,4,65),(3,5,66)]),(6,[(2,2,5)]),(1,[(1,0,4),(2,2,5)]),(23,[(2,2,5)]),(29,[(2,2,5)]),(1,[(2,2,5)]),(20,[(2,2,5)]),(3,[(2,2,5)]),(27,[(2,2,5)]),(6,[(1,4,5),(2,6,25),(2,1,28)]),(23,[(3,0,1),(2,6,25),(2,1,28)]),(36,[(3,0,1),(2,6,25),(2,1,28)]),(25,[(2,6,25)]),(38,[(2,6,25)]),(29,[(2,6,25),(2,1,28)]),(48,[(3,0,1),(2,1,28)]),(42,[(2,6,25),(2,1,28)]),(6,[(1,4,5),(0,2,26)]),(48,[(0,2,26)]),(1,[(1,4,5),(1,0,25),(0,2,26)]),(23,[(1,0,25),(0,2,26)]),(36,[(1,0,25),(0,2,26)]),(22,[]),(27,[(1,0,25),(0,2,26)]),(42,[(0,2,26)]),(29,[(0,2,26)]),(2,[(1,0,44)]),(1,[(1,3,4),(1,0,2)]),(6,[(1,3,4),(0,1,7)]),(3,[(1,0,2),(0,1,7),(1,0,44)]),(0,[(1,3,4)]),(46,[]),(36,[(1,0,2),(0,1,7),(1,0,44)]),(28,[]),(18,[]),(38,[(1,0,2)]),(49,[]),(1,[(1,0,2),(3,4,46)]),(6,[(0,1,7),(3,4,46)]),(15,[(3,4,46)]),(2,[(1,0,44),(3,4,46)]),(21,[(1,0,2),(3,4,46)]),(41,[]),(38,[(1,0,2),(3,4,46)]),(6,[(0,1,2),(1,3,4)]),(40,[(0,1,2)]),(36,[(0,1,2),(1,3,4)]),(23,[(0,1,2),(3,0,22)]),(15,[(1,3,4),(3,0,22)]),(1,[(1,3,4),(3,0,22)]),(2,[(1,3,4),(3,0,22)]),(20,[(3,0,22)]),(23,[(3,0,22)]),(10,[]),(25,[(3,0,22)]),(36,[(1,3,4),(3,0,22)]),(9,[]),(6,[(0,1,2),(1,3,4),(0,1,22)]),(23,[(0,1,2),(0,1,22)]),(36,[(0,1,2),(1,3,4),(0,1,22)]),(26,[(0,1,22)]),(1,[(1,3,4),(1,4,10)]),(6,[(1,3,4),(0,1,2),(1,4,10)]),(2,[(1,3,4),(1,4,10)]),(21,[(1,4,10)]),(40,[(0,1,2),(1,4,10)]),(36,[(1,3,4),(0,1,2),(1,4,10)]),(1,[(1,3,4),(3,10,22)]),(6,[(0,1,2),(1,3,4),(3,10,22)]),(2,[(1,3,4),(3,10,22)]),(21,[(3,10,22)]),(23,[(0,1,2),(3,10,22)]),(36,[(0,1,2),(1,3,4),(3,10,22)]),(1,[(1,4,5),(1,4,10)]),(6,[(1,4,5),(0,1,2),(1,4,10)]),(2,[(1,4,5),(1,4,10)]),(21,[(1,4,5),(1,4,10)]),(36,[(0,1,2),(1,4,10)]),(1,[(1,4,5),(1,10,25)]),(2,[(1,4,5),(1,10,25)]),(27,[(0,1,2),(1,10,25)]),(21,[(1,4,5),(1,10,25)]),(23,[(0,1,2),(1,10,25)]),(36,[(0,1,2),(1,10,25)]),(40,[(0,1,2),(1,10,25)]),(15,[(1,4,5),(3,0,59)]),(1,[(1,4,10)]),(2,[(1,4,10)]),(43,[]),(1,[(1,0,2),(1,4,46),(3,0,54)]),(7,[(1,4,46)]),(15,[(1,4,46),(3,0,54)]),(26,[(1,0,44),(3,0,54)]),(25,[(1,0,2),(3,0,54)]),(42,[(0,1,7),(1,4,46)]),(38,[(1,10,25)]),(1,[(1,4,5),(1,10,25),(3,5,59)]),(15,[(1,4,5),(3,5,59)]),(26,[(1,10,25),(3,5,59)]),(42,[(0,1,2),(1,10,25)]),(23,[(0,1,2),(1,10,25),(3,5,59)]),(16,[(1,4,5),(3,5,59)]),(25,[(1,10,25),(3,5,59)]),(32,[]),(6,[(2,1,2)]),(23,[(2,1,2)]),(36,[(2,1,2)]),(26,[(3,5,14)]),(27,[(3,5,14)]),(1,[(3,5,14),(1,0,27)]),(23,[(3,5,14),(1,0,27)]),(36,[(2,1,4),(1,0,27)]),(16,[(3,5,14),(1,0,27)]),(26,[(3,5,14),(1,0,27)]),(21,[(3,5,14),(1,0,27)]),(27,[(3,5,14),(1,0,27)]),(2,[(1,0,16)]),(3,[(1,0,16)]),(36,[(0,2,3),(1,0,16)]),(6,[(0,2,3),(3,4,65)]),(1,[(0,2,3),(1,0,16),(3,4,65)]),(15,[(3,4,65)]),(2,[(1,0,16),(3,4,65)]),(20,[(3,4,65)]),(3,[(1,0,16),(3,4,65)]),(16,[(3,4,65)]),(36,[(0,2,3),(1,0,16),(3,4,65)]),(6,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(23,[(0,2,3),(1,2,3)]),(36,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,4,5)]),(1,[(0,2,3),(3,5,14)]),(25,[(0,2,3)]),(50,[]),(35,[]),(6,[(1,4,5),(0,2,3),(1,4,16)]),(1,[(1,4,5),(0,2,3),(1,4,16)]),(2,[(1,4,5),(1,4,16)]),(3,[(1,4,5),(1,4,16)]),(36,[(0,2,3),(1,4,16)]),(1,[(0,2,3),(1,4,5),(1,16,25)]),(2,[(1,4,5),(1,16,25)]),(3,[(1,4,5),(1,16,25)]),(23,[(0,2,3),(1,16,25)]),(36,[(0,2,3),(1,16,25)]),(15,[(1,4,5),(3,0,72)]),(2,[(1,4,16)]),(3,[(1,4,16)]),(15,[(1,4,65),(3,0,66)]),(7,[(0,2,3),(1,4,65)]),(16,[(1,4,65),(3,0,66)]),(20,[(1,4,65),(3,0,66)]),(21,[(1,4,65),(3,0,66)]),(23,[(0,2,3),(1,0,16),(3,0,66)]),(42,[(0,2,3),(1,4,65)]),(26,[(1,0,16),(3,0,66)]),(27,[(1,0,16),(3,0,66)]),(42,[(0,2,3),(1,16,25)]),(16,[(1,4,5),(3,5,72)]),(15,[(1,4,5),(3,5,72)]),(26,[(1,16,25),(3,5,72)]),(20,[(1,4,5),(3,5,72)]),(27,[(1,16,25),(3,5,72)]),(23,[(0,2,3),(1,16,25),(3,5,72)]),(21,[(1,4,5),(3,5,72)]),(34,[]),(1,[(1,2,3),(3,0,17)]),(23,[(1,2,3),(3,0,17)]),(36,[(1,2,3),(3,0,17)]),(6,[(1,2,3),(0,1,17),(2,1,34)]),(2,[(3,0,32),(2,1,34)]),(3,[(3,0,32),(2,1,34)]),(16,[(3,0,32)]),(21,[(3,0,32)]),(25,[(1,2,3),(3,0,32)]),(38,[(1,2,3),(3,0,32)]),(1,[(1,2,3),(1,0,32)]),(26,[(1,0,32)]),(39,[(1,0,32)]),(2,[(1,0,32)]),(23,[(1,2,3),(0,1,17),(1,0,32)]),(36,[(1,2,3),(0,1,17),(1,0,32)]),(3,[(1,0,32)]),(16,[(1,0,32)]),(44,[]),(6,[(2,2,3)]),(1,[(2,2,3)]),(23,[(2,2,3)]),(40,[]),(36,[(2,2,3)]),(1,[(2,2,3),(1,0,18)]),(2,[(1,0,18)]),(23,[(2,2,3),(1,0,18)]),(36,[(2,2,3),(1,0,18)]),(1,[(1,2,4),(3,0,19)]),(23,[(3,0,19)]),(27,[(3,0,19)]),(36,[(1,2,4),(3,0,19)]),(6,[(1,2,4),(0,6,19),(2,1,38)]),(2,[(3,0,1),(2,1,38)]),(23,[(3,0,1),(0,6,19),(2,1,38)]),(16,[(0,6,19)]),(25,[(0,6,19)]),(38,[(1,2,4),(0,6,19)]),(6,[(1,2,4),(0,1,19)]),(27,[(0,1,19)]),(23,[(0,1,19)]),(36,[(1,2,4),(0,1,19)]),(1,[(1,2,4),(0,6,19),(1,0,38)]),(2,[(3,0,1),(1,0,38)]),(23,[(3,0,1),(0,6,19),(1,0,38)]),(29,[(0,6,19)]),(16,[(0,6,19),(1,0,38)]),(39,[(3,0,1),(1,0,38)]),(29,[(0,1,19)]),(20,[(1,2,4),(0,1,19)]),(3,[(1,2,4),(0,1,19)]),(6,[(2,2,4)]),(1,[(2,2,4)]),(36,[(2,2,4)]),(6,[(2,2,4),(2,3,5)]),(1,[(2,2,4),(2,3,5)]),(16,[(2,3,5)]),(26,[(2,3,5)]),(2,[(2,3,5)]),(15,[(2,3,5)]),(3,[(2,2,4)]),(20,[(2,2,4)]),(23,[(2,3,5)]),(6,[(2,3,5)]),(40,[(2,2,4)]),(1,[(2,3,5)]),(21,[(2,2,4)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 10 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice50 : Slice v0R v0G (subcubeFast 48 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice49 : Slice v0R v0G (subcubeFast 48 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice48 : Slice v0R v0G (subcubeFast 48 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice47 : Slice v0R v0G (subcubeFast 36 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice46 : Slice v0R v0G (subcubeFast 34 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice45 : Slice v0R v0G (subcubeFast 34 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice44 : Slice v0R v0G (subcubeFast 34 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice43 : Slice v0R v0G (subcubeFast 33 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice42 : Slice v0R v0G (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice41 : Slice v0R v0G (subcubeFast 32 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice40 : Slice v0R v0G (subcubeFast 32 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice39 : Slice v0R v0G (subcubeFast 32 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 32 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 32 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 32 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 20 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 20 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 18 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 18 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 17 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 17 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 17 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 16 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 16 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 16 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 16 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 16 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 16 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 8 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 5 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 4 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 2 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 2 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 1 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 1 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 1 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v52R) (qGoal := v52G) (by decide +kernel) v52Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 32) 6 := slice_fast_direct (zDead := 0) (qRoots := v53R) (qGoal := v53G) (by decide +kernel) v53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v54R) (qGoal := v54G) (by decide +kernel) v54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 8) 8 := slice_fast_direct (zDead := 0) (qRoots := v55R) (qGoal := v55G) (by decide +kernel) v55Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 8 := slice_fast_direct (zDead := 0) (qRoots := v56R) (qGoal := v56G) (by decide +kernel) v56Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 9 := slice_fast_direct (zDead := 0) (qRoots := v57R) (qGoal := v57G) (by decide +kernel) v57Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v58R) (qGoal := v58G) (by decide +kernel) v58Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (forall_cons (fun _ h => by cases h; exact v0Slice39) (forall_cons (fun _ h => by cases h; exact v0Slice40) (forall_cons (fun _ h => by cases h; exact v0Slice41) (forall_cons (fun _ h => by cases h; exact v0Slice42) (forall_cons (fun _ h => by cases h; exact v0Slice43) (forall_cons (fun _ h => by cases h; exact v0Slice44) (forall_cons (fun _ h => by cases h; exact v0Slice45) (forall_cons (fun _ h => by cases h; exact v0Slice46) (forall_cons (fun _ h => by cases h; exact v0Slice47) (forall_cons (fun _ h => by cases h; exact v0Slice48) (forall_cons (fun _ h => by cases h; exact v0Slice49) (forall_cons (fun _ h => by cases h; exact v0Slice50) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (6 - 1) xs.toFinset) v0Empty := trivial
def v0Block6_0 : List NodeSpec := [([0,1,2,3,4,5,64],[],[0]),([0,1,2,3,4,5,75],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 6 v0Block6_0 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 6 v0Nodes6 = true := v0Test6_0
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check6
def v0Block7_0 : List NodeSpec := [([0,1,2,3,5,10,25,54],[62,268,274],[0]),([0,1,2,3,5,9,10,59],[17,241,260,275],[0]),([0,2,3,4,5,10,26,42],[1,31,47,56,58,93,285],[0]),([0,1,2,3,4,5,10,57],[1,37,255,256],[0]),([0,1,2,3,4,5,64],[0,1,16,17,37,38,45,57,62,283,297,298],[0]),([0,1,2,3,4,5,10,64],[1,31,37],[0]),([0,1,2,3,4,5,26,64],[17,44,62,76,290,294,298],[0]),([0,1,2,3,4,5,10,58],[44,57,62,109,306],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,3,5,16,25,66],[62,339,345,346],[0]),([0,1,2,3,5,9,16,72],[17,260,321,347],[0]),([0,1,2,3,4,5,16,70],[37,38,47,332,360],[0]),([0,1,2,3,4,5,75],[0,1,16,17,20,37,38,57,62,298,360,361,362],[0]),([0,1,2,3,4,5,16,75],[31,37,38,360],[0]),([0,1,2,3,4,5,26,75],[17,44,62,76,290,294,298],[0]),([0,1,2,3,4,5,16,71],[44,57,62,109,346,370],[0]),([0,1,2,3,4,5,42,63],[1,37,44,91,93,285,340],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,10,60],[0,17,44,275,423,455],[0]),([0,1,2,3,4,5,16,29],[18,31,44,423,479,482],[0]),([0,1,2,3,4,5,16,73],[0,17,44,347,423,516],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,2,3,5,6,14,25],[1,3,5,7,8,9,10,11,12,13,14,15,16,17],[0]),([0,2,3,4,5,6,27],[0,3,8,17,18,19,20,21,22,23,24,25,26,27],[0]),([0,2,3,4,5,6,32],[0,4,5,20,29,30,32,33,34,35,36,37,38,39,40,41],[0]),([0,1,2,3,4,5,34],[16,20,31,33,37,38,44,45,50,51,52,53,54,55,56,57,58,59],[0]),([0,1,2,3,4,5,38],[16,20,30,31,32,38,44,45,57,58,70,71,72,73,74,75],[0]),([0,1,2,3,5,15,25],[3,9,11,15,56,57,62,79,83,84,85,86,87,88,89,90],[0]),([0,1,2,3,4,5,28],[20,31,37,38,44,45,56,58,91,92,93,94,95,96,97,98],[0]),([0,1,2,3,4,5,41],[0,1,3,9,16,31,37,38,44,45,62,88,102,103,104,105,106,107,108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([1,2,3,4,5,7,43],[9,44,45,111,113,114,115,116,117,118,119,120,121],[0]),([0,1,2,3,4,5,45],[0,1,16,37,38,44,56,57,58,112,119,125,130,133,134,135,136,137,138],[0]),([0,1,2,3,4,5,8,50],[0,20,31,37,38,44,154,155,156,161,163,166,167,168,169,170,171,172,173,174,175,176,177,178],[0]),([0,1,2,3,4,5,51],[0,1,16,20,37,44,45,57,58,163,164,166,177,181,182,183,184,185],[0]),([0,1,2,3,4,5,23,48],[16,38,44,45,56,156,187,189,190,192,193,195,196,197,198,199,200,201,202,203,204,205,206],[0]),([0,1,2,3,4,5,8,27],[0,18,19,21,25,31,37,44,56,163,175,178,209,210,211,212,213,214,215,216,217,218],[0]),([0,1,2,3,5,25,47],[13,16,44,56,57,62,78,79,83,155,159,208,219,220,221,222],[0]),([0,1,2,3,4,5,52],[0,1,20,37,38,45,56,58,198,204,223,224,225,226,227,228],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,53],[0,1,16,20,38,44,45,56,58,149,222,233,234,235,236,237,238,239],[0]),([1,2,3,4,5,9,46],[9,16,31,44,109,150,243,244,245,246,247,248,249,250],[0]),([0,1,2,3,5,9,10,25],[15,17,56,62,76,79,109,241,242,253,254,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273],[0]),([0,1,2,3,5,9,62],[0,44,56,242,244,254,269,271,276,277,278,279,280,281,282],[0]),([0,1,2,3,4,5,10,26],[1,15,20,31,37,44,56,58,76,255,256,259,261,269,283,284,285,286,287,288,289,290,291,292,293,294,295,296],[0]),([0,1,2,3,4,5,54],[1,31,37,38,45,56,57,58,109,246,247,300,301,302,303,304,305],[0]),([0,1,2,3,4,5,10,54],[1,37,62,246,255,256,268,269,300,301,302,303],[0]),([0,1,2,3,9,25,30],[15,16,17,27,57,62,262,263,264,266,270,308,310,315,316,317,318,319,320],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([1,2,3,4,5,9,65],[16,31,44,45,109,244,258,309,321,324,325,326,327,328,329,330],[0]),([0,1,2,3,4,5,15,16],[2,31,37,38,44,45,47,88,90,99,100,132,333,334,335,336,337,338,339,340,341],[0]),([0,1,2,3,5,9,16,25],[17,56,62,76,79,83,109,132,148,260,262,263,266,267,270,271,273,317,321,323,330,331,339,342,343,344],[0]),([0,1,2,3,5,9,68],[0,44,45,56,244,258,271,309,323,330,348,349,350,351,352,353],[0]),([0,1,2,3,4,5,16,26],[31,37,38,44,45,47,56,58,76,283,284,285,287,288,289,290,294,330,332,342,343,354,355,356,357,358,359],[0]),([0,1,2,3,4,5,66],[1,20,31,37,38,56,57,58,327,346,363,364,365,366,367,368,369],[0]),([0,1,2,3,4,5,16,66],[37,38,47,62,327,330,332,339,346,363,364,365,366,368],[0]),([0,1,2,3,4,5,42],[1,15,17,20,31,37,38,44,45,47,62,91,93,95,298,379,380,381,382,383,384],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,26,42],[1,15,31,47,62,91,93,95,153,283,284,285,288,289,291,295,382,384,385,386],[0,2]),([0,1,2,3,4,5,26,63],[31,37,44,76,283,284,285,287,288,289,290,294,354,387,388,389,390,391,392,393,394,395],[0]),([0,1,2,3,4,5,22,46],[16,31,38,44,45,56,110,145,150,153,160,162,164,167,179,232,246,247,250,396,397,398,399,400,401,402,403,404],[0]),([0,1,2,3,4,5,55],[0,1,31,38,44,45,56,57,58,148,246,247,407,408,409,410,411,412,413],[0]),([0,1,2,3,4,5,10,49],[1,20,31,37,38,44,153,160,172,241,242,255,256,268,299,414,415,417,418,419,420,421,422,423,424,425,426],[0]),([0,2,3,4,5,10,50],[3,20,37,38,167,169,170,256,415,427,428,429,430],[0]),([0,1,2,3,5,22,62],[44,45,56,164,242,282,412,423,431,432,433,434,435,436],[0]),([0,1,2,3,4,5,76],[0,1,16,31,37,44,45,57,58,153,164,256,415,437,438,439,440,441,442],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,5,25,62],[3,16,44,56,57,78,79,83,242,254,261,282,423,443,444,445,446,447],[0]),([0,1,2,3,4,5,59],[0,1,31,37,38,45,56,58,78,275,448,449,450,451,452,453,454],[0]),([0,1,2,3,4,5,10,59],[1,17,37,78,241,255,256,261,275,448,449,452,453],[0]),([0,1,2,3,4,5,56],[0,1,16,20,31,38,44,45,57,58,109,250,301,423,459,460,461,462,463,464],[0]),([0,1,2,3,4,5,61],[0,1,16,31,38,44,45,56,58,149,261,271,453,454,465,466,467,468,469,470,471,472],[0]),([0,1,2,3,4,5,29],[0,1,3,17,18,27,31,37,38,44,45,479,480,481,482,483,484,485],[0]),([0,1,2,3,4,5,67],[0,1,20,31,44,45,56,57,58,327,489,490,491,492,493,494,495,496],[0]),([0,1,2,3,4,5,16,27],[18,19,21,37,38,44,45,47,56,210,211,215,217,218,321,502,503,504,505],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,5,25,68],[13,16,44,45,56,57,78,82,323,343,353,423,506,507,508,509,510],[0]),([0,1,2,3,4,5,72],[0,1,13,20,31,37,38,56,58,78,82,347,511,512,513,514,515],[0]),([0,1,2,3,4,5,16,72],[17,37,38,47,78,321,332,343,347,511,512,513,514,515],[0]),([0,1,2,3,4,5,69],[0,1,16,20,31,44,45,57,58,109,330,363,423,519,520,521,522,523,524,525,526,527],[0]),([0,1,2,3,4,5,74],[0,1,16,20,31,44,45,56,58,271,343,515,528,529,530,531,532,533,534,535],[0]),([0,1,2,3,4,5,35],[0,1,16,20,31,37,38,40,50,56,57,58,473,540,541,542,543,544,545,546],[0]),([0,1,2,3,4,5,33],[1,16,31,33,37,38,56,57,58,547,548,549,550,551,552,553],[0]),([0,1,2,3,4,5,32,33],[0,20,29,31,33,37,38,39,41,473,547,548,549,550,551,552,553,554,555],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,40],[0,1,4,20,31,37,38,45,57,58,66,70,75,153,423,569,570,571,572,573,574],[0]),([0,1,2,3,4,5,39],[1,31,37,38,45,56,57,58,66,71,109,153,579,580,581,582,583,584],[0]),([0,1,2,3,4,5,37,39],[0,20,31,37,61,66,71,153,555,575,578,579,580,581,583,584,585,586,587],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,2,3,4,5,6,14],[0,1,2,3,4,5,6,7,8,9,10,16],[0]),([0,1,2,3,4,5,6,17],[0,1,4,5,7,9,28,29,30,31,32,34,37,38,40,42,43,44,45,46,47,48,49],[0]),([0,1,2,3,4,5,6,19],[0,1,3,4,7,9,10,16,30,31,32,34,37,44,47,49,60,61,62,63,64,65,66,67,68,69],[0]),([0,1,2,3,4,5,6,25],[0,1,3,5,7,9,10,12,13,14,15,16,17,27,30,31,32,34,49,56,57,62,68,76,77,78,79,80,81,82,83],[0,1]),([0,1,2,3,4,5,15],[2,3,9,31,37,38,44,45,57,62,86,88,89,90,99,100,101,109],[0]),([0,1,2,3,4,5,7,12],[0,1,4,9,37,38,44,45,47,110,111,112,119,122,123,124,125,126,127,128,129,130,131,132],[0]),([0,1,2,3,4,5,7,13],[0,1,4,6,9,37,38,44,45,110,122,127,131,139,140,141,142,143,144,145,146,147],[0]),([0,1,2,3,4,5,44],[0,1,16,20,37,38,44,45,57,110,145,148,149,150,151,152,153],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,3,4,5,8,19],[0,4,16,37,44,60,149,155,157,158,159],[0]),([0,1,2,3,4,5,8,22],[0,16,37,38,44,45,62,148,154,155,156,160,161,162,163,164,165,166,167,177,178,179,180,186],[0]),([0,1,2,3,4,5,8,23],[0,16,37,38,44,45,148,154,155,156,159,163,175,187,188,189,190,191,192,193,194,195,206],[0]),([0,1,2,3,4,5,8,25],[0,12,13,16,17,37,44,56,57,62,76,78,79,82,83,148,149,154,155,156,159,163,175,177,178,207,208],[0,1]),([0,1,2,3,4,5,47],[0,1,4,16,37,38,44,45,56,57,155,159,222,229,230,231,232],[0,1]),([0,1,2,3,4,5,9,10],[0,1,3,9,16,31,37,44,62,240,241,242,244,251,252,253,254,255,256,257,258,268,269,270,299],[0]),([0,1,2,3,4,5,9,30],[0,1,3,9,16,27,31,57,58,62,240,244,251,252,257,258,270,272,298,307,308,309,310,311,312,313,314,315,320],[0]),([0,1,2,3,4,5,9,16],[0,16,31,37,38,44,45,62,148,240,244,251,257,258,270,299,309,321,322,323,330,331,332,339],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,9,21],[0,16,37,44,57,62,132,148,149,240,244,251,257,258,270,298,309,344,371,372,373,374,375,376,377,378],[0]),([0,1,2,3,5,9,25],[0,16,17,57,62,76,79,83,148,206,262,270],[0,2]),([0,1,2,3,4,5,26],[1,17,31,37,38,44,45,62,76,284,287,290,294,298,355],[0,2]),([0,1,2,3,4,5,46],[0,1,16,31,37,38,44,45,57,110,145,150,247,396,404,405,406],[0,1,2]),([0,1,2,3,4,5,10,22],[1,3,6,16,37,38,44,45,153,160,162,164,167,179,241,242,256,268,401,414,415,416],[0]),([0,1,2,3,4,5,10,25],[1,3,12,14,16,17,27,37,44,56,57,76,78,79,82,83,241,242,254,255,256,259,261,268,406,415],[0,1]),([0,1,2,3,4,5,62],[0,1,16,37,38,44,45,56,57,242,254,277,423,434,447,456,457,458,473],[0]),([0,1,2,3,5,14,25],[1,3,11,12,13,14,16,17,57,79,83,148,206,218],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,5,27],[0,3,17,18,19,21,23,27,37,38,44,45,56,217,218,423,477,478],[0]),([0,1,2,3,4,5,65],[0,1,4,16,31,37,38,44,45,57,321,327,329,404,406,486,487,488],[0,1]),([0,1,4,5,16,17],[4,37,44,148,149,497,498,499,500],[0]),([0,1,2,3,4,5,16,25],[12,13,16,17,37,38,44,45,56,57,76,78,79,82,83,148,149,321,323,332,339,342,343,406,501],[0,1]),([0,1,2,3,4,5,68],[0,1,4,16,37,38,44,45,56,57,323,348,353,423,458,510,517,518,536],[0]),([0,1,2,3,4,5,31],[0,1,16,28,31,37,38,57,148,149,178,537,538,539],[0]),([0,1,2,3,4,5,32],[0,1,4,16,20,29,33,37,38,39,41,57,148,149],[0]),([0,1,2,3,4,5,77],[0,1,4,16,37,38,44,57,206,556,559,561,562,563,564],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_3 = true := by decide +kernel
def v0Block9_4 : List NodeSpec := [([0,1,2,3,4,5,36],[0,1,16,31,37,38,44,45,57,60,149,178,565,566,567,568],[0,2]),([0,1,2,3,4,5,37],[0,1,16,20,37,38,44,45,57,61,64,149,575,576,577,578],[0,2]),([0,1,2,3,4,5,20,24],[16,37,38,44,45,57,148,206,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_4 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2 ++ v0Block9_3 ++ v0Block9_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩,v0Test9_3⟩,v0Test9_4⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,4,6,7,9,16,37,38,44,45,49,57],[0,1,2,3]),([0,1,2,3,4,5,7],[0,1,16,37,38,45,57,110,127,131,148,149],[0]),([0,1,2,3,4,5,8],[0,1,4,16,37,38,44,45,57,154,155,156],[0,1]),([0,1,2,3,4,5,9],[0,1,16,37,38,44,45,57,62,148,206,240,270],[0,2]),([0,1,2,3,4,5,10],[0,1,6,16,37,38,44,45,57,241,242,268],[0,1,2]),([0,1,2,3,4,5,11],[0,1,4,6,16,37,38,45,57,148,149,474,475,476],[0,2]),([0,1,2,3,4,5,14],[0,1,2,3,4,6,16,37,38,44,45,57,148,206,218],[0,1]),([0,1,2,3,4,5,16],[0,1,4,16,37,38,44,45,57,321,323,332,339],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_0 = true := by decide +kernel
def v0Block10_1 : List NodeSpec := [([0,1,2,3,4,5,17],[0,1,16,28,29,37,38,46,48,57,148,149],[0]),([0,1,2,3,4,5,18],[0,1,4,16,37,38,44,57,206,556,557,558,559,560],[0]),([0,1,2,3,4,5,19],[0,1,16,37,38,45,57,60,61,69,149,206],[0,2]),([0,1,2,3,4,5,20],[0,1,4,16,37,38,44,45,57,148,206,588,589,590],[0,1,2]),([0,1,2,3,4,5,25],[0,1,12,16,17,37,38,44,45,57,76,148,149,206,559],[0,1,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_1 = true := by decide +kernel
def v0Nodes10 : List NodeSpec := v0Block10_0 ++ v0Block10_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Nodes10 = true := by
  unfold v0Nodes10 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v0Test10_0,v0Test10_1⟩
def v0Bucket10 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 10 xs.toFinset) v0Bucket10 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket9Ok v0Check10
def v0Block11_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,16,57],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test11_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket10 11 v0Block11_0 = true := by decide +kernel
def v0Nodes11 : List NodeSpec := v0Block11_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket10 11 v0Nodes11 = true := v0Test11_0
def v0Bucket11 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 11 xs.toFinset) v0Bucket11 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket10Ok v0Check11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 12 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v0Bucket11Ok (by decide +kernel)

def fn (x : Fin 6 → Bool) := Nat.testBit (4277075690 * 2 ^ 32 + 4276807808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [2,3]⟩, ⟨.or, [3,2]⟩, ⟨.and, [1,7]⟩, ⟨.or, [6,8]⟩, ⟨.and, [0,9]⟩, ⟨.and, [4,5]⟩, ⟨.or, [4,5]⟩, ⟨.or, [0,9]⟩, ⟨.or, [6,11]⟩, ⟨.and, [12,13]⟩, ⟨.and, [1,14]⟩, ⟨.or, [10,15]⟩, ⟨.or, [16,17]⟩], 18⟩
theorem answer (s : Nat) (has : HasCircuitSize 6 fn s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x, D.eval (List.ofFn x) = fn x := by
  obtain ⟨C,fan,sz,ev⟩ := has
  by_cases size : 13 ≤ s
  · exact ⟨witness, by simp [witness,Monotone2], size, by decide +kernel⟩
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 12 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  have le := List.countP_le_length (l:=C.gates) (p:=isBin)
  have all := List.countP_eq_length.mp (show C.gates.countP isBin = C.gates.length by omega)
  refine ⟨C, ?_, sz, ev⟩
  intro gate hg
  obtain ⟨allowed,arity⟩ := fan gate hg
  have op := all gate hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at allowed
  rcases allowed with a|a|a
  · exact ⟨Or.inl a,arity⟩
  · exact ⟨Or.inr a,arity⟩
  · simp [isBin,a] at op
end GraphWideHeader
end PEqualNP.Outside.L_meta_92540_aux

theorem PEqualNP.Outside.L_meta_92540 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277075690 * 2 ^ 32 + 4276807808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277075690 * 2 ^ 32 + 4276807808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := PEqualNP.Outside.L_meta_92540_aux.GraphWideHeader.answer
