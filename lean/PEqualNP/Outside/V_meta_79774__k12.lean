import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79774__k12_aux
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_count {roots : List Nat} {T : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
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
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodesBT_mem {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k nodes}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := by
  intro ns hns
  unfold nodeValsBT; rw [sortNats_toFinset]
  exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_append {α : Type} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact h1 x h; exact h2 x h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_of_mem {W : BT Decor} {T k nodes}
    (hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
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
def buildPoolsSubBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : BT (Option PoolSpec)) (used : List Nat) : BT (Option BoundPool) :=
  used.foldl (fun acc pIdx =>
    match btGet none pspecs pIdx with
    | none => acc
    | some (slIdx, chIdxs) =>
      match btGet none slices slIdx with
      | none => acc
      | some (dom, lb) =>
        let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
        btSet pdepth acc pIdx (materialize raw cs dom lb)) BT.empty
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildPoolsSubBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))}
    {pspecs : BT (Option PoolSpec)} {used : List Nat}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsSubBT pdepth W raw slices pspecs used) := by
  unfold buildPoolsSubBT
  have hinit : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (BT.empty : BT (Option BoundPool)) := trivial
  generalize (BT.empty : BT (Option BoundPool)) = acc at hinit ⊢
  induction used generalizing acc with
  | nil => exact hinit
  | cons pIdx rest ih =>
    apply ih
    dsimp only
    cases hps : btGet none pspecs pIdx with
    | none => simp only [hps]; exact hinit
    | some spec =>
      cases hsl : btGet none slices spec.1 with
      | none => simp only [hps, hsl]; exact hinit
      | some sl =>
        simp only [hps, hsl]
        apply btAll_set hinit
        intro c hc
        exact materialize_sound (btAll_get (d := none) hSlices (fun _ h => by simp at h) spec.1 sl hsl) hc

def dualRow (r : Row) : Row := ⟨(r.val ^^^ 255) % 256, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma map_available (f : Row → Row) {b c : List Wire}
    (cover : ∀ w ∈ b, Avail c (restrictW f w)) {w : Wire} (hw : Avail b w) :
    Avail c (restrictW f w) := by
  rcases hw with hb | ⟨bit,rfl⟩ | hi
  · exact cover _ hb
  · exact Or.inr (Or.inl ⟨bit,rfl⟩)
  · have h : Avail c (invW (restrictW f w)) := cover _ hi
    simpa only [invW_inv] using avail_inv h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma map_reach (f : Row → Row) {R S : List Wire}
    (cover : ∀ w ∈ R, Avail S (restrictW f w)) {p b} (hr : Reach R p b) :
    ∃ c, Reach S p c ∧ ∀ w ∈ b, Avail c (restrictW f w) := by
  induction p generalizing b with
  | zero =>
    have hb : b = R := hr
    exact ⟨S,rfl,hb.symm ▸ cover⟩
  | succ p ih =>
    obtain ⟨op,b,a,d,prev,ha,hd,rfl⟩ := hr
    obtain ⟨c,hc,hmap⟩ := ih prev
    let w := comb2 op (restrictW f a) (restrictW f d)
    have eq : restrictW f (comb2 op a d) = w := by cases op <;> rfl
    refine ⟨w :: c,⟨op,c,_,_,hc,map_available f hmap ha,map_available f hmap hd,rfl⟩,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hold
    · rw [eq]
      exact Or.inl List.mem_cons_self
    · exact avail_cons w (hmap t hold)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma dualLower {roots : List Nat} {T G L : Nat}
    (hvars : ∀ r : Row, roots.all (fun a => decide (obs a (dualRow r) = !(obs a r))) = true)
    (hgoal : ∀ r : Row, (!(obs T (dualRow r))) = obs G r)
    (prior : Lower roots G L) : Lower roots T L := by
  intro p bank hr hav
  have maps (w : Wire) (hw : w ∈ roots.map obs) : Avail (roots.map obs) (restrictW dualRow w) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have eq : restrictW dualRow (obs a) = invW (obs a) :=
      funext fun r => of_decide_eq_true (List.all_eq_true.mp (hvars r) a ha)
    rw [eq]
    exact avail_inv (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
  obtain ⟨c,hc,hmap⟩ := map_reach dualRow maps hr
  have eq : invW (restrictW dualRow (obs T)) = obs G := funext hgoal
  exact prior p c hc (eq ▸ avail_inv (map_available dualRow hmap hav))

def identifyRow (z o i j : Nat) (r : Row) : Row :=
  let mask := if r.val.testBit i then 1 <<< j else 0
  ⟨((fixRow z o r).val &&& (255 ^^^ (1 <<< j)) ||| mask) % 256, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma mappedSlice {f : Row → Row} {raw R : List Nat} {T G D L : Nat}
    (proper : checkProper G = true) (inDomain : ∀ r : Row, D.testBit (f r).val = true)
    (covered : raw.all (fun v => freeIn R (renameW f v)) = true)
    (mapped : renameW f T = G) (bound : Lower R G L) : Slice raw T D L := by
  have ⟨g0,glt,gb0⟩ := checkProper_sound proper
  refine ⟨f, R, inDomain, fun a ha => freeIn_sound (List.all_eq_true.mp covered a ha), ?_, ?_⟩
  · rw [← obs_renameW, mapped]
    exact obs_not_const g0 glt gb0
  · rw [← obs_renameW, mapped]
    exact bound

def evalInput (r : Row) : Fin 8 → Bool := fun i => r.val.testBit i.val
def packInput (x : Fin 8 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    have h6 := Bool.toNat_le (x 6); have h7 := Bool.toNat_le (x 7); omega⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalInput_packInput (x : Fin 8 → Bool) : evalInput (packInput x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Fin 8),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5, b6, b7].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) i
  fin_cases i <;> simpa [evalInput, packInput] using hi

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
def v1R : List Nat := varsOf 15
def v1G : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v2Bound
def v3R : List Nat := varsOf 19
def v3G : Nat := 0xeeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888
def v3Pos : List Nat := [17,18,3,3,18,17]
def v3Neg : List Nat := [16,16,1,2,2,1]
def v3Mask : Nat := fullMask 6
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v3Steps : List (Nat × Nat × Nat) := []
def v3W : BT Decor := buildWiresBT 2 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(1,4)],[(0,1)],[(0,4)],[(1,4),(0,1)],[(1,4),(0,4)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 3 v3AutoList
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
def v3SliceList : List (Option (Nat × Nat)) := []
def v3Slices : BT (Option (Nat × Nat)) := btOfList 1 v3SliceList
def v3Specs : List PoolSpec := []
def v3Pools : BT (Option BoundPool) := buildPoolsBT 1 v3W v3R v3Slices v3Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v3R v3G p.1 p.2) v3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v3R v3G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v3R v3G c) v3Pools := buildPoolsBT_sound v3SlicesOk
def v3Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G (3 - 1) xs.toFinset) v3Empty := trivial
def v3Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17)]) (by decide +kernel) v3Bucket3Ok (by decide +kernel)
def v5R : List Nat := varsOf 7
def v5G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v5Pos : List Nat := [5,6,3,3,6,5]
def v5Neg : List Nat := [4,4,1,2,2,1]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v6R : List Nat := varsOf 21
def v6G : Nat := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0
def v6Pos : List Nat := [17,20,5,5,20,17]
def v6Neg : List Nat := [16,16,1,4,4,1]
def v6Mask : Nat := fullMask 6
def v6Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(0,2)],[(0,4)],[(2,4),(0,2)],[(2,4),(0,4)]]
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
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 22
def v7G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def v7Pos : List Nat := [18,20,6,6,20,18]
def v7Neg : List Nat := [16,16,2,4,4,2]
def v7Mask : Nat := fullMask 6
def v7Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v7Steps : List (Nat × Nat × Nat) := []
def v7W : BT Decor := buildWiresBT 2 v7Base v7Steps
def v7AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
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
lemma v7Bound : Lower v7R v7G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18)]) (by decide +kernel) v7Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 23
def v4G : Nat := 0xe8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080
def v4Pos : List Nat := [21,22,22,21,19,22,7,7,19,7,21,19]
def v4Neg : List Nat := [20,20,18,5,3,6,6,5,18,3,17,17]
def v4Mask : Nat := fullMask 12
def v4Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v4Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v4W : BT Decor := buildWiresBT 4 v4Base v4Steps
def v4AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(0,1)],[(0,2)],[(0,4)],[(2,4),(1,2)],[(2,4),(1,4)],[(2,4),(0,1)],[(1,2),(0,1)],[(1,4),(0,1)],[(1,2),(0,2)],[(2,4),(0,2)],[(1,4),(0,2)],[(1,4),(0,4)],[(2,4),(0,4)],[(1,2),(0,4)],[(2,4),(1,2),(0,1)],[(2,4),(1,4),(0,1)],[(2,4),(1,2),(0,2)],[(2,4),(1,4),(0,2)],[(2,4),(1,4),(0,4)],[(2,4),(1,2),(0,4)]]
def v4Autos : BT (List (Nat × Nat)) := btOfList 5 v4AutoList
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
def v4SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 16,4)]
def v4Slices : BT (Option (Nat × Nat)) := btOfList 2 v4SliceList
def v4Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v4Pools : BT (Option BoundPool) := buildPoolsBT 2 v4W v4R v4Slices v4Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice3 : Slice v4R v4G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice2 : Slice v4R v4G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice1 : Slice v4R v4G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice0 : Slice v4R v4G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v4R v4G p.1 p.2) v4Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v4R v4G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v4Slice0) (forall_cons (fun _ h => by cases h; exact v4Slice1) (forall_cons (fun _ h => by cases h; exact v4Slice2) (forall_cons (fun _ h => by cases h; exact v4Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v4R v4G c) v4Pools := buildPoolsBT_sound v4SlicesOk
def v4Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G (3 - 1) xs.toFinset) v4Empty := trivial
def v4Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v4Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Test4_0 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket3 4 v4Block4_0 = true := by decide +kernel
def v4Nodes4 : List NodeSpec := v4Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Check4 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket3 4 v4Nodes4 = true := v4Test4_0
def v4Bucket4 : BT (List (List Nat)) := buildBucketsBT v4W v4Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G 4 xs.toFinset) v4Bucket4 := buildBucketsBT_sound (by decide) v4Pairs v4WOk v4PoolsOk v4AutosOk v4Bucket3Ok v4Check4
def v4Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Test5_0 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket4 5 v4Block5_0 = true := by decide +kernel
def v4Nodes5 : List NodeSpec := v4Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Check5 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket4 5 v4Nodes5 = true := v4Test5_0
def v4Bucket5 : BT (List (List Nat)) := buildBucketsBT v4W v4Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G 5 xs.toFinset) v4Bucket5 := buildBucketsBT_sound (by decide) v4Pairs v4WOk v4PoolsOk v4AutosOk v4Bucket4Ok v4Check5
def v4Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Test6_0 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket5 6 v4Block6_0 = true := by decide +kernel
def v4Nodes6 : List NodeSpec := v4Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Check6 : checkNodesBT v4W v4G v4Mask v4Pools v4Autos v4Bucket5 6 v4Nodes6 = true := v4Test6_0
def v4Bucket6 : BT (List (List Nat)) := buildBucketsBT v4W v4Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v4G 6 xs.toFinset) v4Bucket6 := buildBucketsBT_sound (by decide) v4Pairs v4WOk v4PoolsOk v4AutosOk v4Bucket5Ok v4Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,3,19)]) (by decide +kernel) v4Bucket6Ok (by decide +kernel)
def v8R : List Nat := varsOf 26
def v8G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
def v8Pos : List Nat := [18,24,10,10,24,18]
def v8Neg : List Nat := [16,16,2,8,8,2]
def v8Mask : Nat := fullMask 6
def v8Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v8Steps : List (Nat × Nat × Nat) := []
def v8W : BT Decor := buildWiresBT 2 v8Base v8Steps
def v8AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(3,4),(1,3)],[(3,4),(1,4)]]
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
lemma v8Bound : Lower v8R v8G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v8Bucket3Ok (by decide +kernel)
def v9R : List Nat := varsOf 27
def v9G : Nat := 0xeecc8800eecc8800eecc8800eecc8800eecc8800eecc8800eecc8800eecc8800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v8Bound
def v10R : List Nat := varsOf 28
def v10G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v10Pos : List Nat := [20,24,12,12,24,20]
def v10Neg : List Nat := [16,16,4,8,8,4]
def v10Mask : Nat := fullMask 6
def v10Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v10Steps : List (Nat × Nat × Nat) := []
def v10W : BT Decor := buildWiresBT 2 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
def v10Autos : BT (List (Nat × Nat)) := btOfList 3 v10AutoList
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
def v10SliceList : List (Option (Nat × Nat)) := []
def v10Slices : BT (Option (Nat × Nat)) := btOfList 1 v10SliceList
def v10Specs : List PoolSpec := []
def v10Pools : BT (Option BoundPool) := buildPoolsBT 1 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (3 - 1) xs.toFinset) v10Empty := trivial
def v10Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v10Bucket3Ok (by decide +kernel)
def v11R : List Nat := varsOf 29
def v11G : Nat := 0xfaf0a000faf0a000faf0a000faf0a000faf0a000faf0a000faf0a000faf0a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,12,13)]) (by decide +kernel) v10Bound
def v12R : List Nat := varsOf 30
def v12G : Nat := 0xfcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000
def v12Pos : List Nat := [26,28,28,26,22,28,14,14,22,14,26,22]
def v12Neg : List Nat := [24,24,20,10,6,12,12,10,20,6,18,18]
def v12Mask : Nat := fullMask 12
def v12Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v12Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v12W : BT Decor := buildWiresBT 4 v12Base v12Steps
def v12AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v12Autos : BT (List (Nat × Nat)) := btOfList 5 v12AutoList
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
def v12SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def v12Slices : BT (Option (Nat × Nat)) := btOfList 2 v12SliceList
def v12Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v12Pools : BT (Option BoundPool) := buildPoolsBT 2 v12W v12R v12Slices v12Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice3 : Slice v12R v12G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice2 : Slice v12R v12G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice1 : Slice v12R v12G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Slice0 : Slice v12R v12G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v12R v12G p.1 p.2) v12Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v12R v12G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v12Slice0) (forall_cons (fun _ h => by cases h; exact v12Slice1) (forall_cons (fun _ h => by cases h; exact v12Slice2) (forall_cons (fun _ h => by cases h; exact v12Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v12R v12G c) v12Pools := buildPoolsBT_sound v12SlicesOk
def v12Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G (3 - 1) xs.toFinset) v12Empty := trivial
def v12Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v12Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test4_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket3 4 v12Block4_0 = true := by decide +kernel
def v12Nodes4 : List NodeSpec := v12Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check4 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket3 4 v12Nodes4 = true := v12Test4_0
def v12Bucket4 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 4 xs.toFinset) v12Bucket4 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket3Ok v12Check4
def v12Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test5_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket4 5 v12Block5_0 = true := by decide +kernel
def v12Nodes5 : List NodeSpec := v12Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check5 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket4 5 v12Nodes5 = true := v12Test5_0
def v12Bucket5 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 5 xs.toFinset) v12Bucket5 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket4Ok v12Check5
def v12Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Test6_0 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket5 6 v12Block6_0 = true := by decide +kernel
def v12Nodes6 : List NodeSpec := v12Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Check6 : checkNodesBT v12W v12G v12Mask v12Pools v12Autos v12Bucket5 6 v12Nodes6 = true := v12Test6_0
def v12Bucket6 : BT (List (List Nat)) := buildBucketsBT v12W v12Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v12G 6 xs.toFinset) v12Bucket6 := buildBucketsBT_sound (by decide) v12Pairs v12WOk v12PoolsOk v12AutosOk v12Bucket5Ok v12Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 7 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22)]) (by decide +kernel) v12Bucket6Ok (by decide +kernel)
def v13R : List Nat := varsOf 31
def v13G : Nat := 0xe8c08000e8c08000e8c08000e8c08000e8c08000e8c08000e8c08000e8c08000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 8 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,14,15)]) (by decide +kernel) v12Bound
def v14R : List Nat := varsOf 35
def v14G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
def v14Pos : List Nat := [33,34,3,3,34,33]
def v14Neg : List Nat := [32,32,1,2,2,1]
def v14Mask : Nat := fullMask 6
def v14Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v14Steps : List (Nat × Nat × Nat) := []
def v14W : BT Decor := buildWiresBT 2 v14Base v14Steps
def v14AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
def v14Autos : BT (List (Nat × Nat)) := btOfList 3 v14AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Pairs : goodPairs v14G v14Pos v14Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14BaseOk : ∀ x ∈ v14Base, faithful v14Pos v14Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14WOk : btAll (fun x => faithful v14Pos v14Neg x ∧ x.1 < 2^256) v14W := buildWiresBT_faithful v14BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v14G = v14G) v14Autos := btAll_ofList (autos_of (by decide +kernel))
def v14SliceList : List (Option (Nat × Nat)) := []
def v14Slices : BT (Option (Nat × Nat)) := btOfList 1 v14SliceList
def v14Specs : List PoolSpec := []
def v14Pools : BT (Option BoundPool) := buildPoolsBT 1 v14W v14R v14Slices v14Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v14R v14G p.1 p.2) v14Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v14R v14G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v14R v14G c) v14Pools := buildPoolsBT_sound v14SlicesOk
def v14Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G (3 - 1) xs.toFinset) v14Empty := trivial
def v14Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Test3_0 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Empty 3 v14Block3_0 = true := by decide +kernel
def v14Nodes3 : List NodeSpec := v14Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Check3 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Empty 3 v14Nodes3 = true := v14Test3_0
def v14Bucket3 : BT (List (List Nat)) := buildBucketsBT v14W v14Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G 3 xs.toFinset) v14Bucket3 := buildBucketsBT_sound (by decide) v14Pairs v14WOk v14PoolsOk v14AutosOk v14EmptyOk v14Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33)]) (by decide +kernel) v14Bucket3Ok (by decide +kernel)
def v15R : List Nat := varsOf 38
def v15G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v15Pos : List Nat := [34,36,6,6,36,34]
def v15Neg : List Nat := [32,32,2,4,4,2]
def v15Mask : Nat := fullMask 6
def v15Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v15Steps : List (Nat × Nat × Nat) := []
def v15W : BT Decor := buildWiresBT 2 v15Base v15Steps
def v15AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
def v15Autos : BT (List (Nat × Nat)) := btOfList 3 v15AutoList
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
def v15SliceList : List (Option (Nat × Nat)) := []
def v15Slices : BT (Option (Nat × Nat)) := btOfList 1 v15SliceList
def v15Specs : List PoolSpec := []
def v15Pools : BT (Option BoundPool) := buildPoolsBT 1 v15W v15R v15Slices v15Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v15R v15G p.1 p.2) v15Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v15R v15G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v15R v15G c) v15Pools := buildPoolsBT_sound v15SlicesOk
def v15Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v15G (3 - 1) xs.toFinset) v15Empty := trivial
def v15Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v15Bucket3Ok (by decide +kernel)
def v17R : List Nat := varsOf 37
def v17G : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0
def v17Pos : List Nat := [33,36,5,5,36,33]
def v17Neg : List Nat := [32,32,1,4,4,1]
def v17Mask : Nat := fullMask 6
def v17Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v17Steps : List (Nat × Nat × Nat) := []
def v17W : BT Decor := buildWiresBT 2 v17Base v17Steps
def v17AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(0,2)],[(0,5)],[(2,5),(0,2)],[(2,5),(0,5)]]
def v17Autos : BT (List (Nat × Nat)) := btOfList 3 v17AutoList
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
def v17SliceList : List (Option (Nat × Nat)) := []
def v17Slices : BT (Option (Nat × Nat)) := btOfList 1 v17SliceList
def v17Specs : List PoolSpec := []
def v17Pools : BT (Option BoundPool) := buildPoolsBT 1 v17W v17R v17Slices v17Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v17R v17G p.1 p.2) v17Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v17R v17G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v17R v17G c) v17Pools := buildPoolsBT_sound v17SlicesOk
def v17Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G (3 - 1) xs.toFinset) v17Empty := trivial
def v17Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v17Bucket3Ok (by decide +kernel)
def v16R : List Nat := varsOf 39
def v16G : Nat := 0xe8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080
def v16Pos : List Nat := [37,38,38,37,35,38,7,7,35,7,37,35]
def v16Neg : List Nat := [36,36,34,5,3,6,6,5,34,3,33,33]
def v16Mask : Nat := fullMask 12
def v16Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v16Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v16W : BT Decor := buildWiresBT 4 v16Base v16Steps
def v16AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(0,1)],[(0,2)],[(0,5)],[(2,5),(1,2)],[(2,5),(1,5)],[(2,5),(0,1)],[(1,2),(0,1)],[(1,5),(0,1)],[(1,2),(0,2)],[(2,5),(0,2)],[(1,5),(0,2)],[(1,5),(0,5)],[(2,5),(0,5)],[(1,2),(0,5)],[(2,5),(1,2),(0,1)],[(2,5),(1,5),(0,1)],[(2,5),(1,2),(0,2)],[(2,5),(1,5),(0,2)],[(2,5),(1,5),(0,5)],[(2,5),(1,2),(0,5)]]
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
def v16SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def v16Slices : BT (Option (Nat × Nat)) := btOfList 2 v16SliceList
def v16Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v16Pools : BT (Option BoundPool) := buildPoolsBT 2 v16W v16R v16Slices v16Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice3 : Slice v16R v16G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice2 : Slice v16R v16G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice1 : Slice v16R v16G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Slice0 : Slice v16R v16G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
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
lemma v16Bound : Lower v16R v16G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 5,3,35)]) (by decide +kernel) v16Bucket6Ok (by decide +kernel)
def v18R : List Nat := varsOf 41
def v18G : Nat := 0xffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00
def v18Pos : List Nat := [33,40,9,9,40,33]
def v18Neg : List Nat := [32,32,1,8,8,1]
def v18Mask : Nat := fullMask 6
def v18Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v18Steps : List (Nat × Nat × Nat) := []
def v18W : BT Decor := buildWiresBT 2 v18Base v18Steps
def v18AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(0,3)],[(0,5)],[(3,5),(0,3)],[(3,5),(0,5)]]
def v18Autos : BT (List (Nat × Nat)) := btOfList 3 v18AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Pairs : goodPairs v18G v18Pos v18Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18BaseOk : ∀ x ∈ v18Base, faithful v18Pos v18Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18WOk : btAll (fun x => faithful v18Pos v18Neg x ∧ x.1 < 2^256) v18W := buildWiresBT_faithful v18BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v18G = v18G) v18Autos := btAll_ofList (autos_of (by decide +kernel))
def v18SliceList : List (Option (Nat × Nat)) := []
def v18Slices : BT (Option (Nat × Nat)) := btOfList 1 v18SliceList
def v18Specs : List PoolSpec := []
def v18Pools : BT (Option BoundPool) := buildPoolsBT 1 v18W v18R v18Slices v18Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v18R v18G p.1 p.2) v18Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v18R v18G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v18R v18G c) v18Pools := buildPoolsBT_sound v18SlicesOk
def v18Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G (3 - 1) xs.toFinset) v18Empty := trivial
def v18Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test3_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Empty 3 v18Block3_0 = true := by decide +kernel
def v18Nodes3 : List NodeSpec := v18Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check3 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Empty 3 v18Nodes3 = true := v18Test3_0
def v18Bucket3 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 3 xs.toFinset) v18Bucket3 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18EmptyOk v18Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v18Bucket3Ok (by decide +kernel)
def v19R : List Nat := varsOf 43
def v19G : Nat := 0xeeaaeeaa88008800eeaaeeaa88008800eeaaeeaa88008800eeaaeeaa88008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,9,11)]) (by decide +kernel) v18Bound
def v20R : List Nat := varsOf 44
def v20G : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def v20Pos : List Nat := [36,40,12,12,40,36]
def v20Neg : List Nat := [32,32,4,8,8,4]
def v20Mask : Nat := fullMask 6
def v20Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v20Steps : List (Nat × Nat × Nat) := []
def v20W : BT Decor := buildWiresBT 2 v20Base v20Steps
def v20AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(3,5),(2,3)],[(3,5),(2,5)]]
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
lemma v20Bound : Lower v20R v20G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36)]) (by decide +kernel) v20Bucket3Ok (by decide +kernel)
def v22R : List Nat := varsOf 13
def v22G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0
def v22Pos : List Nat := [9,12,5,5,12,9]
def v22Neg : List Nat := [8,8,1,4,4,1]
def v22Mask : Nat := fullMask 6
def v22Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v22Steps : List (Nat × Nat × Nat) := []
def v22W : BT Decor := buildWiresBT 2 v22Base v22Steps
def v22AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(0,2)],[(0,3)],[(2,3),(0,2)],[(2,3),(0,3)]]
def v22Autos : BT (List (Nat × Nat)) := btOfList 3 v22AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Pairs : goodPairs v22G v22Pos v22Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22BaseOk : ∀ x ∈ v22Base, faithful v22Pos v22Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22WOk : btAll (fun x => faithful v22Pos v22Neg x ∧ x.1 < 2^256) v22W := buildWiresBT_faithful v22BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v22G = v22G) v22Autos := btAll_ofList (autos_of (by decide +kernel))
def v22SliceList : List (Option (Nat × Nat)) := []
def v22Slices : BT (Option (Nat × Nat)) := btOfList 1 v22SliceList
def v22Specs : List PoolSpec := []
def v22Pools : BT (Option BoundPool) := buildPoolsBT 1 v22W v22R v22Slices v22Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v22R v22G p.1 p.2) v22Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v22R v22G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v22R v22G c) v22Pools := buildPoolsBT_sound v22SlicesOk
def v22Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G (3 - 1) xs.toFinset) v22Empty := trivial
def v22Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test3_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Block3_0 = true := by decide +kernel
def v22Nodes3 : List NodeSpec := v22Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check3 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Nodes3 = true := v22Test3_0
def v22Bucket3 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 3 xs.toFinset) v22Bucket3 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22EmptyOk v22Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v22Bucket3Ok (by decide +kernel)
def v21R : List Nat := varsOf 45
def v21G : Nat := 0xfaa0faa0a000a000faa0faa0a000a000faa0faa0a000a000faa0faa0a000a000
def v21Pos : List Nat := [41,44,44,41,37,44,13,13,37,13,41,37]
def v21Neg : List Nat := [40,40,36,9,5,12,12,9,36,5,33,33]
def v21Mask : Nat := fullMask 12
def v21Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v21Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v21W : BT Decor := buildWiresBT 4 v21Base v21Steps
def v21AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(0,2)],[(0,3)],[(0,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(0,2)],[(2,3),(0,2)],[(2,5),(0,2)],[(2,3),(0,3)],[(3,5),(0,3)],[(2,5),(0,3)],[(2,5),(0,5)],[(3,5),(0,5)],[(2,3),(0,5)],[(3,5),(2,3),(0,2)],[(3,5),(2,5),(0,2)],[(3,5),(2,3),(0,3)],[(3,5),(2,5),(0,3)],[(3,5),(2,5),(0,5)],[(3,5),(2,3),(0,5)]]
def v21Autos : BT (List (Nat × Nat)) := btOfList 5 v21AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Pairs : goodPairs v21G v21Pos v21Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21BaseOk : ∀ x ∈ v21Base, faithful v21Pos v21Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21WOk : btAll (fun x => faithful v21Pos v21Neg x ∧ x.1 < 2^256) v21W := buildWiresBT_faithful v21BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v21G = v21G) v21Autos := btAll_ofList (autos_of (by decide +kernel))
def v21SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 32,4)]
def v21Slices : BT (Option (Nat × Nat)) := btOfList 2 v21SliceList
def v21Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v21Pools : BT (Option BoundPool) := buildPoolsBT 2 v21W v21R v21Slices v21Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice3 : Slice v21R v21G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice2 : Slice v21R v21G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice1 : Slice v21R v21G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice0 : Slice v21R v21G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v21R v21G p.1 p.2) v21Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v21R v21G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v21Slice0) (forall_cons (fun _ h => by cases h; exact v21Slice1) (forall_cons (fun _ h => by cases h; exact v21Slice2) (forall_cons (fun _ h => by cases h; exact v21Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v21R v21G c) v21Pools := buildPoolsBT_sound v21SlicesOk
def v21Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G (3 - 1) xs.toFinset) v21Empty := trivial
def v21Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test3_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 3 v21Block3_0 = true := by decide +kernel
def v21Nodes3 : List NodeSpec := v21Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check3 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 3 v21Nodes3 = true := v21Test3_0
def v21Bucket3 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 3 xs.toFinset) v21Bucket3 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21EmptyOk v21Check3
def v21Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test4_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket3 4 v21Block4_0 = true := by decide +kernel
def v21Nodes4 : List NodeSpec := v21Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check4 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket3 4 v21Nodes4 = true := v21Test4_0
def v21Bucket4 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 4 xs.toFinset) v21Bucket4 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket3Ok v21Check4
def v21Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test5_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket4 5 v21Block5_0 = true := by decide +kernel
def v21Nodes5 : List NodeSpec := v21Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check5 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket4 5 v21Nodes5 = true := v21Test5_0
def v21Bucket5 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 5 xs.toFinset) v21Bucket5 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket4Ok v21Check5
def v21Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test6_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket5 6 v21Block6_0 = true := by decide +kernel
def v21Nodes6 : List NodeSpec := v21Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check6 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Bucket5 6 v21Nodes6 = true := v21Test6_0
def v21Bucket6 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 6 xs.toFinset) v21Bucket6 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21Bucket5Ok v21Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 7 := lower_of_forestBT (essPairs := [(VAR 0,12,13),(VAR 2,9,13),(VAR 3,5,13),(VAR 5,5,37)]) (by decide +kernel) v21Bucket6Ok (by decide +kernel)
def v23R : List Nat := varsOf 46
def v23G : Nat := 0xfcf0fcf0c000c000fcf0fcf0c000c000fcf0fcf0c000c000fcf0fcf0c000c000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,12,14)]) (by decide +kernel) v20Bound
def v24R : List Nat := varsOf 47
def v24G : Nat := 0xe8a0e8a080008000e8a0e8a080008000e8a0e8a080008000e8a0e8a080008000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 8 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,13,15)]) (by decide +kernel) v21Bound
def v25R : List Nat := varsOf 27
def v25G : Nat := 0xee008800ee008800ee008800ee008800ee008800ee008800ee008800ee008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,3,11)]) (by decide +kernel) v3Bound
def v26R : List Nat := varsOf 43
def v26G : Nat := 0xee00ee0088008800ee00ee0088008800ee00ee0088008800ee00ee0088008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,3,11)]) (by decide +kernel) v14Bound
def v27R : List Nat := varsOf 49
def v27G : Nat := 0xffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000
def v27Pos : List Nat := [33,48,17,17,48,33]
def v27Neg : List Nat := [32,32,1,16,16,1]
def v27Mask : Nat := fullMask 6
def v27Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v27Steps : List (Nat × Nat × Nat) := []
def v27W : BT Decor := buildWiresBT 2 v27Base v27Steps
def v27AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(0,4)],[(0,5)],[(4,5),(0,4)],[(4,5),(0,5)]]
def v27Autos : BT (List (Nat × Nat)) := btOfList 3 v27AutoList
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
def v27SliceList : List (Option (Nat × Nat)) := []
def v27Slices : BT (Option (Nat × Nat)) := btOfList 1 v27SliceList
def v27Specs : List PoolSpec := []
def v27Pools : BT (Option BoundPool) := buildPoolsBT 1 v27W v27R v27Slices v27Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v27R v27G p.1 p.2) v27Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v27R v27G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v27R v27G c) v27Pools := buildPoolsBT_sound v27SlicesOk
def v27Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G (3 - 1) xs.toFinset) v27Empty := trivial
def v27Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v27Bucket3Ok (by decide +kernel)
def v28R : List Nat := varsOf 50
def v28G : Nat := 0xffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000
def v28Pos : List Nat := [34,48,18,18,48,34]
def v28Neg : List Nat := [32,32,2,16,16,2]
def v28Mask : Nat := fullMask 6
def v28Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v28Steps : List (Nat × Nat × Nat) := []
def v28W : BT Decor := buildWiresBT 2 v28Base v28Steps
def v28AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(1,4)],[(1,5)],[(4,5),(1,4)],[(4,5),(1,5)]]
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
lemma v28Bound : Lower v28R v28G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v28Bucket3Ok (by decide +kernel)
def v29R : List Nat := varsOf 51
def v29G : Nat := 0xeeee888888880000eeee888888880000eeee888888880000eeee888888880000
def v29Pos : List Nat := [49,50,50,49,35,50,19,19,35,19,49,35]
def v29Neg : List Nat := [48,48,34,17,3,18,18,17,34,3,33,33]
def v29Mask : Nat := fullMask 12
def v29Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v29Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v29W : BT Decor := buildWiresBT 4 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(1,4)],[(1,5)],[(0,1)],[(0,4)],[(0,5)],[(4,5),(1,4)],[(4,5),(1,5)],[(4,5),(0,1)],[(1,4),(0,1)],[(1,5),(0,1)],[(1,4),(0,4)],[(4,5),(0,4)],[(1,5),(0,4)],[(1,5),(0,5)],[(4,5),(0,5)],[(1,4),(0,5)],[(4,5),(1,4),(0,1)],[(4,5),(1,5),(0,1)],[(4,5),(1,4),(0,4)],[(4,5),(1,5),(0,4)],[(4,5),(1,5),(0,5)],[(4,5),(1,4),(0,5)]]
def v29Autos : BT (List (Nat × Nat)) := btOfList 5 v29AutoList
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
def v29SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 16,4),some (subcubeFast 0 32,4)]
def v29Slices : BT (Option (Nat × Nat)) := btOfList 2 v29SliceList
def v29Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v29Pools : BT (Option BoundPool) := buildPoolsBT 2 v29W v29R v29Slices v29Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice3 : Slice v29R v29G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice2 : Slice v29R v29G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice1 : Slice v29R v29G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice0 : Slice v29R v29G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v29R v29G p.1 p.2) v29Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v29R v29G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v29Slice0) (forall_cons (fun _ h => by cases h; exact v29Slice1) (forall_cons (fun _ h => by cases h; exact v29Slice2) (forall_cons (fun _ h => by cases h; exact v29Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v29R v29G c) v29Pools := buildPoolsBT_sound v29SlicesOk
def v29Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G (3 - 1) xs.toFinset) v29Empty := trivial
def v29Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v29Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test4_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket3 4 v29Block4_0 = true := by decide +kernel
def v29Nodes4 : List NodeSpec := v29Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check4 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket3 4 v29Nodes4 = true := v29Test4_0
def v29Bucket4 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 4 xs.toFinset) v29Bucket4 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29Bucket3Ok v29Check4
def v29Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test5_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket4 5 v29Block5_0 = true := by decide +kernel
def v29Nodes5 : List NodeSpec := v29Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check5 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket4 5 v29Nodes5 = true := v29Test5_0
def v29Bucket5 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 5 xs.toFinset) v29Bucket5 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29Bucket4Ok v29Check5
def v29Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test6_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket5 6 v29Block6_0 = true := by decide +kernel
def v29Nodes6 : List NodeSpec := v29Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check6 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Bucket5 6 v29Nodes6 = true := v29Test6_0
def v29Bucket6 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 6 xs.toFinset) v29Bucket6 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29Bucket5Ok v29Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 7 := lower_of_forestBT (essPairs := [(VAR 0,18,19),(VAR 1,17,19),(VAR 4,3,19),(VAR 5,3,35)]) (by decide +kernel) v29Bucket6Ok (by decide +kernel)
def v30R : List Nat := varsOf 57
def v30G : Nat := 0xff00aa00aa000000ff00aa00aa000000ff00aa00aa000000ff00aa00aa000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,17,25)]) (by decide +kernel) v27Bound
def v31R : List Nat := varsOf 58
def v31G : Nat := 0xff00cc00cc000000ff00cc00cc000000ff00cc00cc000000ff00cc00cc000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,18,26)]) (by decide +kernel) v28Bound
def v32R : List Nat := varsOf 59
def v32G : Nat := 0xee00880088000000ee00880088000000ee00880088000000ee00880088000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 8 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,19,27)]) (by decide +kernel) v29Bound
def v33R : List Nat := varsOf 45
def v33G : Nat := 0xaaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000aaa0aaa0a000a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,12,13)]) (by decide +kernel) v20Bound
def v34R : List Nat := varsOf 52
def v34G : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def v34Pos : List Nat := [36,48,20,20,48,36]
def v34Neg : List Nat := [32,32,4,16,16,4]
def v34Mask : Nat := fullMask 6
def v34Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v34Steps : List (Nat × Nat × Nat) := []
def v34W : BT Decor := buildWiresBT 2 v34Base v34Steps
def v34AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(4,5),(2,4)],[(4,5),(2,5)]]
def v34Autos : BT (List (Nat × Nat)) := btOfList 3 v34AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Pairs : goodPairs v34G v34Pos v34Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34BaseOk : ∀ x ∈ v34Base, faithful v34Pos v34Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34WOk : btAll (fun x => faithful v34Pos v34Neg x ∧ x.1 < 2^256) v34W := buildWiresBT_faithful v34BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v34G = v34G) v34Autos := btAll_ofList (autos_of (by decide +kernel))
def v34SliceList : List (Option (Nat × Nat)) := []
def v34Slices : BT (Option (Nat × Nat)) := btOfList 1 v34SliceList
def v34Specs : List PoolSpec := []
def v34Pools : BT (Option BoundPool) := buildPoolsBT 1 v34W v34R v34Slices v34Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v34R v34G p.1 p.2) v34Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v34R v34G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v34R v34G c) v34Pools := buildPoolsBT_sound v34SlicesOk
def v34Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G (3 - 1) xs.toFinset) v34Empty := trivial
def v34Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Test3_0 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Empty 3 v34Block3_0 = true := by decide +kernel
def v34Nodes3 : List NodeSpec := v34Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Check3 : checkNodesBT v34W v34G v34Mask v34Pools v34Autos v34Empty 3 v34Nodes3 = true := v34Test3_0
def v34Bucket3 : BT (List (List Nat)) := buildBucketsBT v34W v34Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v34G 3 xs.toFinset) v34Bucket3 := buildBucketsBT_sound (by decide) v34Pairs v34WOk v34PoolsOk v34AutosOk v34EmptyOk v34Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) v34Bucket3Ok (by decide +kernel)
def v35R : List Nat := varsOf 53
def v35G : Nat := 0xaaaaa0a0a0a00000aaaaa0a0a0a00000aaaaa0a0a0a00000aaaaa0a0a0a00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,20,21)]) (by decide +kernel) v34Bound
def v36R : List Nat := varsOf 60
def v36G : Nat := 0xfff0f0f0f0000000fff0f0f0f0000000fff0f0f0f0000000fff0f0f0f0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,20,28)]) (by decide +kernel) v34Bound
def v37R : List Nat := varsOf 61
def v37G : Nat := 0xaaa0a0a0a0000000aaa0a0a0a0000000aaa0a0a0a0000000aaa0a0a0a0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 6 := lift_of (z := 0) (o := 9) (essPairs := [(VAR 0,28,29),(VAR 3,21,29)]) (by decide +kernel) v34Bound
def v38R : List Nat := varsOf 30
def v38G : Nat := 0xccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,12,14)]) (by decide +kernel) v10Bound
def v39R : List Nat := varsOf 54
def v39G : Nat := 0xccccc0c0c0c00000ccccc0c0c0c00000ccccc0c0c0c00000ccccc0c0c0c00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,20,22)]) (by decide +kernel) v34Bound
def v40R : List Nat := varsOf 60
def v40G : Nat := 0xfff0f000f0f00000fff0f000f0f00000fff0f000f0f00000fff0f000f0f00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,36,44)]) (by decide +kernel) v34Bound
def v41R : List Nat := varsOf 62
def v41G : Nat := 0xccc0c000c0c00000ccc0c000c0c00000ccc0c000c0c00000ccc0c000c0c00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v41Bound : Lower v41R v41G 6 := lift_of (z := 0) (o := 10) (essPairs := [(VAR 1,20,22),(VAR 3,38,46)]) (by decide +kernel) v34Bound
def v42R : List Nat := varsOf 23
def v42G : Nat := 0xeeeee8e8eeeee8e8eeeee8e8eeeee8e8eeeee8e8eeeee8e8eeeee8e8eeeee8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bound : Lower v42R v42G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v3Bound
def v43R : List Nat := varsOf 29
def v43G : Nat := 0xfff0faa0fff0faa0fff0faa0fff0faa0fff0faa0fff0faa0fff0faa0fff0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bound : Lower v43R v43G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,4,5)]) (by decide +kernel) v10Bound
def v45R : List Nat := varsOf 15
def v45G : Nat := 0xe8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0e8a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bound : Lower v45R v45G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,9,11)]) (by decide +kernel) v22Bound
def v44R : List Nat := varsOf 31
def v44G : Nat := 0xeee0e8a0eee0e8a0eee0e8a0eee0e8a0eee0e8a0eee0e8a0eee0e8a0eee0e8a0
def v44Pos : List Nat := [5,14,7,11,11,14,5,22,14,11,13,22,21,25,7,22,25,26,13,21,26,26,11,25,5,22]
def v44Neg : List Nat := [4,12,6,9,10,10,1,19,6,3,12,6,20,9,3,20,17,24,9,17,18,10,2,24,20,28]
def v44Mask : Nat := fullMask 26
def v44Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1cd765d,0xd62c8),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x272cbbe,0x704bb4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x30cdde7,0x3009d07),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xf7273a,0x2a6243a),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2bbb880,0x39b9080)]
def v44Steps : List (Nat × Nat × Nat) := [(1,0,2),(3,0,3),(1,0,4),(0,1,3),(1,2,4),(1,4,5),(0,1,10),(3,2,10),(3,4,10)]
def v44W : BT Decor := buildWiresBT 4 v44Base v44Steps
def v44AutoList : List (List (Nat × Nat)) := [[],[(1,3),(0,2)]]
def v44Autos : BT (List (Nat × Nat)) := btOfList 1 v44AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Pairs : goodPairs v44G v44Pos v44Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44BaseOk : ∀ x ∈ v44Base, faithful v44Pos v44Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44WOk : btAll (fun x => faithful v44Pos v44Neg x ∧ x.1 < 2^256) v44W := buildWiresBT_faithful v44BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v44G = v44G) v44Autos := btAll_ofList (autos_of (by decide +kernel))
def v44SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 8,5),some (subcubeFast 1 0,5),some (subcubeFast 1 2,4),some (subcubeFast 4 0,5),some (subcubeFast 4 8,4),some (subcubeFast 16 0,5),some (subcubeFast 16 2,4),some (subcubeFast 16 8,4)]
def v44Slices : BT (Option (Nat × Nat)) := btOfList 4 v44SliceList
def v44Specs : List PoolSpec := [(2,[]),(0,[]),(3,[]),(4,[]),(5,[]),(1,[]),(6,[]),(4,[(3,0,3)]),(8,[]),(0,[(1,0,4)]),(2,[(0,1,3)]),(4,[(0,1,3)]),(6,[(0,1,3)]),(7,[])]
def v44Pools : BT (Option BoundPool) := buildPoolsBT 4 v44W v44R v44Slices v44Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice8 : Slice v44R v44G (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice7 : Slice v44R v44G (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice6 : Slice v44R v44G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice5 : Slice v44R v44G (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice4 : Slice v44R v44G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice3 : Slice v44R v44G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice2 : Slice v44R v44G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice1 : Slice v44R v44G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice0 : Slice v44R v44G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v44R v44G p.1 p.2) v44Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v44R v44G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v44Slice0) (forall_cons (fun _ h => by cases h; exact v44Slice1) (forall_cons (fun _ h => by cases h; exact v44Slice2) (forall_cons (fun _ h => by cases h; exact v44Slice3) (forall_cons (fun _ h => by cases h; exact v44Slice4) (forall_cons (fun _ h => by cases h; exact v44Slice5) (forall_cons (fun _ h => by cases h; exact v44Slice6) (forall_cons (fun _ h => by cases h; exact v44Slice7) (forall_cons (fun _ h => by cases h; exact v44Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v44R v44G c) v44Pools := buildPoolsBT_sound v44SlicesOk
def v44Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G (4 - 1) xs.toFinset) v44Empty := trivial
def v44Block4_0 : List NodeSpec := [([0,2,3,4,11],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test4_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Empty 4 v44Block4_0 = true := by decide +kernel
def v44Nodes4 : List NodeSpec := v44Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check4 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Empty 4 v44Nodes4 = true := v44Test4_0
def v44Bucket4 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 4 xs.toFinset) v44Bucket4 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44EmptyOk v44Check4
def v44Block5_0 : List NodeSpec := [([0,1,2,3,4,10],[1,5],[0,1]),([0,1,2,3,4,13],[],[0]),([0,1,2,3,7,9],[0,3],[0]),([0,1,2,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test5_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket4 5 v44Block5_0 = true := by decide +kernel
def v44Nodes5 : List NodeSpec := v44Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check5 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket4 5 v44Nodes5 = true := v44Test5_0
def v44Bucket5 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 5 xs.toFinset) v44Bucket5 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44Bucket4Ok v44Check5
def v44Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,6],[0,1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,7],[0,1,2,3,5,6,8,9],[0]),([0,1,2,3,4,8],[0,1,2,3,4,5,6,10,11,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test6_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket5 6 v44Block6_0 = true := by decide +kernel
def v44Nodes6 : List NodeSpec := v44Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check6 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket5 6 v44Nodes6 = true := v44Test6_0
def v44Bucket6 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 6 xs.toFinset) v44Bucket6 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44Bucket5Ok v44Check6
def v44Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4,5,6,8,13],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test7_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket6 7 v44Block7_0 = true := by decide +kernel
def v44Nodes7 : List NodeSpec := v44Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check7 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket6 7 v44Nodes7 = true := v44Test7_0
def v44Bucket7 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 7 xs.toFinset) v44Bucket7 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44Bucket6Ok v44Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bound : Lower v44R v44G 8 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,9,11),(VAR 2,1,5),(VAR 3,3,11),(VAR 4,6,22)]) (by decide +kernel) v44Bucket7Ok (by decide +kernel)
def v46R : List Nat := varsOf 39
def v46G : Nat := 0xeeeeeeeee8e8e8e8eeeeeeeee8e8e8e8eeeeeeeee8e8e8e8eeeeeeeee8e8e8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v46Bound : Lower v46R v46G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,1,5)]) (by decide +kernel) v14Bound
def v47R : List Nat := varsOf 46
def v47G : Nat := 0xfff0fff0fcc0fcc0fff0fff0fcc0fcc0fff0fff0fcc0fcc0fff0fff0fcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v47Bound : Lower v47R v47G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,4,6)]) (by decide +kernel) v20Bound
def v48R : List Nat := varsOf 47
def v48G : Nat := 0xeee0eee0e8c0e8c0eee0eee0e8c0e8c0eee0eee0e8c0e8c0eee0eee0e8c0e8c0
def v48Pos : List Nat := [6,13,7,11,6,7,7,37,42,11,42,37,11,13,38,14,38,41,37,13,41,37,14,41,42,6]
def v48Neg : List Nat := [4,12,5,10,2,3,2,36,34,3,10,5,9,5,36,10,34,9,44,9,40,35,12,33,40,36]
def v48Mask : Nat := fullMask 26
def v48Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xbe3aee,0xaa3a24),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x341d77d,0x218778),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x26de8f7,0x2446887),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1dab70a,0x15e940a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1b74d80,0x3b54180)]
def v48Steps : List (Nat × Nat × Nat) := [(2,0,2),(0,0,3),(1,1,2),(1,1,4),(1,2,4),(1,4,7),(0,0,10),(3,2,10),(3,4,10)]
def v48W : BT Decor := buildWiresBT 4 v48Base v48Steps
def v48AutoList : List (List (Nat × Nat)) := [[],[(1,2),(0,3)]]
def v48Autos : BT (List (Nat × Nat)) := btOfList 1 v48AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Pairs : goodPairs v48G v48Pos v48Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48BaseOk : ∀ x ∈ v48Base, faithful v48Pos v48Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48WOk : btAll (fun x => faithful v48Pos v48Neg x ∧ x.1 < 2^256) v48W := buildWiresBT_faithful v48BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v48G = v48G) v48Autos := btAll_ofList (autos_of (by decide +kernel))
def v48SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 8,5),some (subcubeFast 2 0,5),some (subcubeFast 2 1,4),some (subcubeFast 4 0,5),some (subcubeFast 4 8,4),some (subcubeFast 32 0,5),some (subcubeFast 32 1,4),some (subcubeFast 32 8,4)]
def v48Slices : BT (Option (Nat × Nat)) := btOfList 4 v48SliceList
def v48Specs : List PoolSpec := [(2,[]),(0,[]),(3,[]),(4,[]),(2,[(2,0,2)]),(5,[]),(1,[]),(6,[]),(7,[]),(4,[(0,0,3)]),(6,[(0,0,3)]),(2,[(0,0,3)]),(0,[(1,1,4)]),(8,[])]
def v48Pools : BT (Option BoundPool) := buildPoolsBT 4 v48W v48R v48Slices v48Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice8 : Slice v48R v48G (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice7 : Slice v48R v48G (subcubeFast 32 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice6 : Slice v48R v48G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice5 : Slice v48R v48G (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice4 : Slice v48R v48G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice3 : Slice v48R v48G (subcubeFast 2 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice2 : Slice v48R v48G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice1 : Slice v48R v48G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Slice0 : Slice v48R v48G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v48R v48G p.1 p.2) v48Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v48R v48G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v48Slice0) (forall_cons (fun _ h => by cases h; exact v48Slice1) (forall_cons (fun _ h => by cases h; exact v48Slice2) (forall_cons (fun _ h => by cases h; exact v48Slice3) (forall_cons (fun _ h => by cases h; exact v48Slice4) (forall_cons (fun _ h => by cases h; exact v48Slice5) (forall_cons (fun _ h => by cases h; exact v48Slice6) (forall_cons (fun _ h => by cases h; exact v48Slice7) (forall_cons (fun _ h => by cases h; exact v48Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v48R v48G c) v48Pools := buildPoolsBT_sound v48SlicesOk
def v48Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v48G (4 - 1) xs.toFinset) v48Empty := trivial
def v48Block4_0 : List NodeSpec := [([1,2,3,4,11],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Test4_0 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Empty 4 v48Block4_0 = true := by decide +kernel
def v48Nodes4 : List NodeSpec := v48Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Check4 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Empty 4 v48Nodes4 = true := v48Test4_0
def v48Bucket4 : BT (List (List Nat)) := buildBucketsBT v48W v48Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v48G 4 xs.toFinset) v48Bucket4 := buildBucketsBT_sound (by decide) v48Pairs v48WOk v48PoolsOk v48AutosOk v48EmptyOk v48Check4
def v48Block5_0 : List NodeSpec := [([0,1,2,3,4,10],[1,6],[0,1]),([0,1,2,3,4,13],[],[0]),([0,1,2,3,8,9],[0,3],[0]),([0,1,2,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Test5_0 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket4 5 v48Block5_0 = true := by decide +kernel
def v48Nodes5 : List NodeSpec := v48Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Check5 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket4 5 v48Nodes5 = true := v48Test5_0
def v48Bucket5 : BT (List (List Nat)) := buildBucketsBT v48W v48Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v48G 5 xs.toFinset) v48Bucket5 := buildBucketsBT_sound (by decide) v48Pairs v48WOk v48PoolsOk v48AutosOk v48Bucket4Ok v48Check5
def v48Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,6],[0,1,2,3,5,6,7,8,9,10,11],[0]),([0,1,2,3,4,7],[0,1,2,3,5,6,7],[0]),([0,1,2,3,4,8],[0,1,2,3,6,7,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Test6_0 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket5 6 v48Block6_0 = true := by decide +kernel
def v48Nodes6 : List NodeSpec := v48Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Check6 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket5 6 v48Nodes6 = true := v48Test6_0
def v48Bucket6 : BT (List (List Nat)) := buildBucketsBT v48W v48Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v48G 6 xs.toFinset) v48Bucket6 := buildBucketsBT_sound (by decide) v48Pairs v48WOk v48PoolsOk v48AutosOk v48Bucket5Ok v48Check6
def v48Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,5,6,7,8,13],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Test7_0 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket6 7 v48Block7_0 = true := by decide +kernel
def v48Nodes7 : List NodeSpec := v48Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Check7 : checkNodesBT v48W v48G v48Mask v48Pools v48Autos v48Bucket6 7 v48Nodes7 = true := v48Test7_0
def v48Bucket7 : BT (List (List Nat)) := buildBucketsBT v48W v48Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v48G 7 xs.toFinset) v48Bucket7 := buildBucketsBT_sound (by decide) v48Pairs v48WOk v48PoolsOk v48AutosOk v48Bucket6Ok v48Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bound : Lower v48R v48G 8 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,3,11),(VAR 5,5,37)]) (by decide +kernel) v48Bucket7Ok (by decide +kernel)
def v49R : List Nat := varsOf 51
def v49G : Nat := 0xeeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee8888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bound : Lower v49R v49G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v14Bound
def v50R : List Nat := varsOf 53
def v50G : Nat := 0xfffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0
def v50Pos : List Nat := [17,20,5,5,20,17,33,48,36,48,33,36]
def v50Neg : List Nat := [16,16,1,4,4,1,1,16,4,32,32,32]
def v50Mask : Nat := fullMask 12
def v50Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v50Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v50W : BT Decor := buildWiresBT 4 v50Base v50Steps
def v50AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(0,2)],[(0,4)],[(0,5)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(0,2)],[(2,4),(0,2)],[(2,5),(0,2)],[(2,4),(0,4)],[(4,5),(0,4)],[(2,5),(0,4)],[(2,5),(0,5)],[(4,5),(0,5)],[(2,4),(0,5)],[(4,5),(2,4),(0,2)],[(4,5),(2,5),(0,2)],[(4,5),(2,4),(0,4)],[(4,5),(2,5),(0,4)],[(4,5),(2,5),(0,5)],[(4,5),(2,4),(0,5)]]
def v50Autos : BT (List (Nat × Nat)) := btOfList 5 v50AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Pairs : goodPairs v50G v50Pos v50Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50BaseOk : ∀ x ∈ v50Base, faithful v50Pos v50Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50WOk : btAll (fun x => faithful v50Pos v50Neg x ∧ x.1 < 2^256) v50W := buildWiresBT_faithful v50BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v50G = v50G) v50Autos := btAll_ofList (autos_of (by decide +kernel))
def v50SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 4 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v50Slices : BT (Option (Nat × Nat)) := btOfList 2 v50SliceList
def v50Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v50Pools : BT (Option BoundPool) := buildPoolsBT 2 v50W v50R v50Slices v50Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Slice3 : Slice v50R v50G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Slice2 : Slice v50R v50G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Slice1 : Slice v50R v50G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Slice0 : Slice v50R v50G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v50R v50G p.1 p.2) v50Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v50R v50G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v50Slice0) (forall_cons (fun _ h => by cases h; exact v50Slice1) (forall_cons (fun _ h => by cases h; exact v50Slice2) (forall_cons (fun _ h => by cases h; exact v50Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v50R v50G c) v50Pools := buildPoolsBT_sound v50SlicesOk
def v50Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G (3 - 1) xs.toFinset) v50Empty := trivial
def v50Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Test3_0 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Empty 3 v50Block3_0 = true := by decide +kernel
def v50Nodes3 : List NodeSpec := v50Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Check3 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Empty 3 v50Nodes3 = true := v50Test3_0
def v50Bucket3 : BT (List (List Nat)) := buildBucketsBT v50W v50Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G 3 xs.toFinset) v50Bucket3 := buildBucketsBT_sound (by decide) v50Pairs v50WOk v50PoolsOk v50AutosOk v50EmptyOk v50Check3
def v50Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Test4_0 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket3 4 v50Block4_0 = true := by decide +kernel
def v50Nodes4 : List NodeSpec := v50Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Check4 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket3 4 v50Nodes4 = true := v50Test4_0
def v50Bucket4 : BT (List (List Nat)) := buildBucketsBT v50W v50Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G 4 xs.toFinset) v50Bucket4 := buildBucketsBT_sound (by decide) v50Pairs v50WOk v50PoolsOk v50AutosOk v50Bucket3Ok v50Check4
def v50Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Test5_0 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket4 5 v50Block5_0 = true := by decide +kernel
def v50Nodes5 : List NodeSpec := v50Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Check5 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket4 5 v50Nodes5 = true := v50Test5_0
def v50Bucket5 : BT (List (List Nat)) := buildBucketsBT v50W v50Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G 5 xs.toFinset) v50Bucket5 := buildBucketsBT_sound (by decide) v50Pairs v50WOk v50PoolsOk v50AutosOk v50Bucket4Ok v50Check5
def v50Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Test6_0 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket5 6 v50Block6_0 = true := by decide +kernel
def v50Nodes6 : List NodeSpec := v50Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Check6 : checkNodesBT v50W v50G v50Mask v50Pools v50Autos v50Bucket5 6 v50Nodes6 = true := v50Test6_0
def v50Bucket6 : BT (List (List Nat)) := buildBucketsBT v50W v50Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v50G 6 xs.toFinset) v50Bucket6 := buildBucketsBT_sound (by decide) v50Pairs v50WOk v50PoolsOk v50AutosOk v50Bucket5Ok v50Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bound : Lower v50R v50G 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v50Bucket6Ok (by decide +kernel)
def v51R : List Nat := varsOf 54
def v51G : Nat := 0xfffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0
def v51Pos : List Nat := [18,20,6,6,20,18,34,48,36,48,34,36]
def v51Neg : List Nat := [16,16,2,4,4,2,2,16,4,32,32,32]
def v51Mask : Nat := fullMask 12
def v51Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v51Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v51W : BT Decor := buildWiresBT 4 v51Base v51Steps
def v51AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(1,2)],[(1,4)],[(1,5)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(1,2)],[(2,4),(1,2)],[(2,5),(1,2)],[(2,4),(1,4)],[(4,5),(1,4)],[(2,5),(1,4)],[(2,5),(1,5)],[(4,5),(1,5)],[(2,4),(1,5)],[(4,5),(2,4),(1,2)],[(4,5),(2,5),(1,2)],[(4,5),(2,4),(1,4)],[(4,5),(2,5),(1,4)],[(4,5),(2,5),(1,5)],[(4,5),(2,4),(1,5)]]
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
def v51SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v51Slices : BT (Option (Nat × Nat)) := btOfList 2 v51SliceList
def v51Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v51Pools : BT (Option BoundPool) := buildPoolsBT 2 v51W v51R v51Slices v51Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice3 : Slice v51R v51G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice2 : Slice v51R v51G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice1 : Slice v51R v51G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Slice0 : Slice v51R v51G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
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
lemma v51Bound : Lower v51R v51G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v51Bucket6Ok (by decide +kernel)
def v52R : List Nat := varsOf 55
def v52G : Nat := 0xeeeee8e8e8e88080eeeee8e8e8e88080eeeee8e8e8e88080eeeee8e8e8e88080
def v52Pos : List Nat := [21,22,7,7,19,22,7,22,19,38,35,35,19,21,21,37,35,37,49,49]
def v52Neg : List Nat := [20,20,5,6,18,18,3,6,3,6,3,34,17,17,5,5,33,33,17,33]
def v52Mask : Nat := fullMask 20
def v52Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffd5d,0xff544),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x11ffe,4088),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2e2ef,0xc28f),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc71b3,0x43033),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf8e00,0xb0800)]
def v52Steps : List (Nat × Nat × Nat) := []
def v52W : BT Decor := buildWiresBT 3 v52Base v52Steps
def v52AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(0,1)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(0,1)],[(2,4),(0,1)],[(2,5),(0,1)],[(4,5),(2,4),(0,1)],[(4,5),(2,5),(0,1)]]
def v52Autos : BT (List (Nat × Nat)) := btOfList 4 v52AutoList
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
def v52SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 2,7),some (subcubeFast 4 0,7),some (subcubeFast 16 0,7)]
def v52Slices : BT (Option (Nat × Nat)) := btOfList 2 v52SliceList
def v52Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v52Pools : BT (Option BoundPool) := buildPoolsBT 2 v52W v52R v52Slices v52Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice3 : Slice v52R v52G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice2 : Slice v52R v52G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice1 : Slice v52R v52G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice0 : Slice v52R v52G (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v52R v52G p.1 p.2) v52Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v52R v52G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v52Slice0) (forall_cons (fun _ h => by cases h; exact v52Slice1) (forall_cons (fun _ h => by cases h; exact v52Slice2) (forall_cons (fun _ h => by cases h; exact v52Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v52R v52G c) v52Pools := buildPoolsBT_sound v52SlicesOk
def v52Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G (8 - 1) xs.toFinset) v52Empty := trivial
def v52Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test8_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 8 v52Block8_0 = true := by decide +kernel
def v52Nodes8 : List NodeSpec := v52Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check8 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 8 v52Nodes8 = true := v52Test8_0
def v52Bucket8 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 8 xs.toFinset) v52Bucket8 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52EmptyOk v52Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bound : Lower v52R v52G 9 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,3,19),(VAR 5,3,35)]) (by decide +kernel) v52Bucket8Ok (by decide +kernel)
def v53R : List Nat := varsOf 57
def v53G : Nat := 0xffffffaaffffaa00ffffffaaffffaa00ffffffaaffffaa00ffffffaaffffaa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v53Bound : Lower v53R v53G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) v18Bound
def v54R : List Nat := varsOf 58
def v54G : Nat := 0xffffffffffcccc00ffffffffffcccc00ffffffffffcccc00ffffffffffcccc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Bound : Lower v54R v54G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,0,32)]) (by decide +kernel) v8Bound
def v55R : List Nat := varsOf 59
def v55G : Nat := 0xeeeeeeaaeecc8800eeeeeeaaeecc8800eeeeeeaaeecc8800eeeeeeaaeecc8800
def v55Pos : List Nat := [18,25,18,33,42,11,18,19,42,33,11,25,26,25,42,11,49,50,35,35,33,49,26,41,19,18]
def v55Neg : List Nat := [16,24,17,32,34,3,2,3,10,1,10,17,24,9,40,9,17,34,3,34,40,48,10,9,2,34]
def v55Mask : Nat := fullMask 26
def v55Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1bdaeaa,0x85aaa4),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x34ed5f5,0x34e05f0),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xc0fd32,0xd0f502),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x36338c7,0x211807),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xbf4318,0x23a4018)]
def v55Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(2,0,3),(0,1,2),(0,2,5),(2,1,9),(2,2,9),(1,3,4),(1,3,9)]
def v55W : BT Decor := buildWiresBT 4 v55Base v55Steps
def v55AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,1)]]
def v55Autos : BT (List (Nat × Nat)) := btOfList 1 v55AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Pairs : goodPairs v55G v55Pos v55Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55BaseOk : ∀ x ∈ v55Base, faithful v55Pos v55Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55WOk : btAll (fun x => faithful v55Pos v55Neg x ∧ x.1 < 2^256) v55W := buildWiresBT_faithful v55BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v55G = v55G) v55Autos := btAll_ofList (autos_of (by decide +kernel))
def v55SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 2,5),some (subcubeFast 0 8,5),some (subcubeFast 16 0,5),some (subcubeFast 16 2,4),some (subcubeFast 16 8,4),some (subcubeFast 32 0,5),some (subcubeFast 32 1,4),some (subcubeFast 32 8,4)]
def v55Slices : BT (Option (Nat × Nat)) := btOfList 4 v55SliceList
def v55Specs : List PoolSpec := [(0,[]),(1,[]),(3,[]),(6,[]),(2,[]),(4,[]),(7,[]),(6,[(0,0,2)]),(5,[]),(1,[(2,0,3)]),(8,[]),(0,[(1,3,4)]),(1,[(1,3,4)]),(2,[(1,3,4)])]
def v55Pools : BT (Option BoundPool) := buildPoolsBT 4 v55W v55R v55Slices v55Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice8 : Slice v55R v55G (subcubeFast 32 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice7 : Slice v55R v55G (subcubeFast 32 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice6 : Slice v55R v55G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice5 : Slice v55R v55G (subcubeFast 16 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice4 : Slice v55R v55G (subcubeFast 16 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice3 : Slice v55R v55G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice2 : Slice v55R v55G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice1 : Slice v55R v55G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v53R) (qGoal := v53G) (by decide +kernel) v53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Slice0 : Slice v55R v55G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v54R) (qGoal := v54G) (by decide +kernel) v54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v55R v55G p.1 p.2) v55Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v55R v55G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v55Slice0) (forall_cons (fun _ h => by cases h; exact v55Slice1) (forall_cons (fun _ h => by cases h; exact v55Slice2) (forall_cons (fun _ h => by cases h; exact v55Slice3) (forall_cons (fun _ h => by cases h; exact v55Slice4) (forall_cons (fun _ h => by cases h; exact v55Slice5) (forall_cons (fun _ h => by cases h; exact v55Slice6) (forall_cons (fun _ h => by cases h; exact v55Slice7) (forall_cons (fun _ h => by cases h; exact v55Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v55R v55G c) v55Pools := buildPoolsBT_sound v55SlicesOk
def v55Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G (4 - 1) xs.toFinset) v55Empty := trivial
def v55Block4_0 : List NodeSpec := [([0,1,2,4,13],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Test4_0 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Empty 4 v55Block4_0 = true := by decide +kernel
def v55Nodes4 : List NodeSpec := v55Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Check4 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Empty 4 v55Nodes4 = true := v55Test4_0
def v55Bucket4 : BT (List (List Nat)) := buildBucketsBT v55W v55Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G 4 xs.toFinset) v55Bucket4 := buildBucketsBT_sound (by decide) v55Pairs v55WOk v55PoolsOk v55AutosOk v55EmptyOk v55Check4
def v55Block5_0 : List NodeSpec := [([0,1,2,3,4,9],[2,3],[0,1]),([0,1,2,3,4,11],[],[0]),([0,1,3,4,6,8],[0,1],[0]),([0,1,2,3,4,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Test5_0 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket4 5 v55Block5_0 = true := by decide +kernel
def v55Nodes5 : List NodeSpec := v55Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Check5 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket4 5 v55Nodes5 = true := v55Test5_0
def v55Bucket5 : BT (List (List Nat)) := buildBucketsBT v55W v55Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G 5 xs.toFinset) v55Bucket5 := buildBucketsBT_sound (by decide) v55Pairs v55WOk v55PoolsOk v55AutosOk v55Bucket4Ok v55Check5
def v55Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6],[0]),([0,1,2,3,4,6],[0,1,2,3,4,6,7,8],[0]),([0,1,2,3,4,7],[0,1,2,3,4,5,6,8,9],[0]),([0,1,2,3,4,12],[0,1,2,3,4,5,6,8,11,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Test6_0 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket5 6 v55Block6_0 = true := by decide +kernel
def v55Nodes6 : List NodeSpec := v55Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Check6 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket5 6 v55Nodes6 = true := v55Test6_0
def v55Bucket6 : BT (List (List Nat)) := buildBucketsBT v55W v55Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G 6 xs.toFinset) v55Bucket6 := buildBucketsBT_sound (by decide) v55Pairs v55WOk v55PoolsOk v55AutosOk v55Bucket5Ok v55Check6
def v55Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4,5,6,8,10],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Test7_0 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket6 7 v55Block7_0 = true := by decide +kernel
def v55Nodes7 : List NodeSpec := v55Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Check7 : checkNodesBT v55W v55G v55Mask v55Pools v55Autos v55Bucket6 7 v55Nodes7 = true := v55Test7_0
def v55Bucket7 : BT (List (List Nat)) := buildBucketsBT v55W v55Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v55G 7 xs.toFinset) v55Bucket7 := buildBucketsBT_sound (by decide) v55Pairs v55WOk v55PoolsOk v55AutosOk v55Bucket6Ok v55Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bound : Lower v55R v55G 8 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,9,11),(VAR 3,3,11),(VAR 4,2,18),(VAR 5,1,33)]) (by decide +kernel) v55Bucket7Ok (by decide +kernel)
def v56R : List Nat := varsOf 60
def v56G : Nat := 0xfff0fff0fff0f000fff0fff0fff0f000fff0fff0fff0f000fff0fff0fff0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v56Bound : Lower v56R v56G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,4,20)]) (by decide +kernel) v20Bound
def v57R : List Nat := varsOf 61
def v57G : Nat := 0xfff0faa0faf0a000fff0faa0faf0a000fff0faa0faf0a000fff0faa0faf0a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Bound : Lower v57R v57G 8 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,5,13)]) (by decide +kernel) v50Bound
def v58R : List Nat := varsOf 62
def v58G : Nat := 0xfff0fcf0fcc0c000fff0fcf0fcc0c000fff0fcf0fcc0c000fff0fcf0fcc0c000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v58Bound : Lower v58R v58G 8 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,6,14)]) (by decide +kernel) v51Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xeee0e8a0e8c08000eee0e8a0e8c08000eee0e8a0e8c08000eee0e8a0e8c08000
def v0Pos : List Nat := [22,29,22,22,57,57,46,15,22,23,46,37,27,58,29,29,46,15,29,37,27,27,37,43,15,23,53,54,30,46,29,15,27,37,43,53,29,57,15,58,58,57,22,23,43,22,39,37,22,15,57,43,37,53,30,43,39,22,22,39,15,45,27,15,15,58,22,15,27,23,22,37,27,46,22,54,22,39,43,53,22,45,37,58,57,45,30,29,37,37,61,62,37,54,37,43]
def v0Neg : List Nat := [20,28,21,18,56,60,38,7,6,7,14,5,26,56,21,13,44,13,25,36,19,11,33,11,9,21,21,38,26,42,24,14,25,35,41,52,12,41,11,42,50,49,26,19,35,14,7,13,38,3,25,42,49,49,28,3,38,2,19,35,10,44,3,6,5,26,7,12,24,20,50,1,10,60,4,52,52,5,9,5,28,13,44,51,51,41,14,60,38,52,60,60,4,50,41,51]
def v0Mask : Nat := fullMask 96
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xd7b6e1b9f9beda7fc7fedab2,0xc03ae0854cb6da6707f6ca84),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xa8497f7fdfcb7dc5bbb337cd,0xa1580146df8b7dc2b8b017c8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7fe7beedbf73ec5aff4fcfcf,0x1fc7be2da141e0188e0bcfe7),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8cfa431bf0ce13f5f1b7f4f2,0x4ce7431a304ca4f5f1a7b432),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2cd99d7646652fb95e34f33f,0xae991a7204740f095614703f),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xff3eea8229bcd3ae2cc92c70,0xefbc1a40293913ae28492070)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(0,0,2),(1,0,2),(2,0,2),(3,0,2),(0,0,3),(3,0,3),(0,0,4),(1,0,4),(2,0,4),(3,0,4),(0,0,5),(1,0,5),(2,0,5),(3,0,5),(2,1,2),(0,1,3),(3,1,3),(0,1,4),(1,1,4),(2,1,4),(3,1,4),(1,1,5),(2,1,5),(0,1,9),(2,1,9),(0,0,33),(0,2,3),(3,2,3),(0,2,4),(1,2,4),(2,2,4),(3,2,4),(1,2,5),(2,2,5),(1,2,6),(2,2,6),(0,3,4),(2,3,4),(0,3,5),(2,3,5),(0,3,6),(2,3,6),(0,4,5),(1,4,5),(2,4,5),(1,4,6),(3,4,6),(2,1,11),(0,3,56),(2,3,56),(2,3,11),(2,1,17),(2,0,60),(2,3,60),(2,3,17),(2,0,35),(2,1,35),(0,0,52),(0,3,52),(0,0,67),(2,0,67),(1,6,35),(2,6,35),(3,6,67),(0,6,52),(3,6,52),(3,35,52),(0,0,54),(0,1,54),(0,3,54),(3,35,54),(0,3,70),(2,1,71),(0,0,38),(0,1,82),(2,1,82),(0,3,82),(2,3,82),(0,1,38),(2,0,87),(0,3,87),(2,3,87),(0,3,38),(3,6,38),(2,1,50),(0,38,50),(2,0,91),(2,1,91),(2,0,39),(2,1,39),(1,6,39),(2,6,39),(2,0,100),(2,1,100),(0,1,43),(3,32,43),(1,2,49),(2,1,44),(2,1,66),(2,3,66),(0,2,7),(3,2,7),(0,3,7),(0,4,7),(3,4,7),(0,0,41),(0,1,41),(0,3,41),(0,0,116),(3,8,41),(1,8,42),(1,9,17),(1,9,26),(0,3,121),(0,3,27),(3,9,27),(1,9,29),(0,0,30),(3,9,30),(2,0,31),(2,3,31),(1,9,31),(3,9,52),(2,0,53),(1,9,53),(2,10,26),(0,10,123),(0,10,27),(2,10,29),(1,11,17),(2,1,57),(1,11,25),(1,11,26),(3,11,27),(1,11,29),(3,11,30),(0,0,129),(1,11,31),(2,0,45),(1,11,45),(3,11,52),(1,11,53),(1,12,26),(3,12,27),(1,12,29),(2,1,128),(3,14,38),(3,15,41),(1,15,42),(1,17,31),(1,17,35),(2,1,63),(3,17,41),(1,17,42),(1,19,26),(0,2,163),(1,2,163),(2,3,164),(0,3,165),(3,164,165),(2,2,163),(3,2,163),(0,3,163),(2,3,163),(3,19,27),(1,19,29),(1,19,37),(0,3,175),(2,3,176),(3,19,38),(1,19,39),(1,19,40),(0,1,20),(0,3,20),(0,27,182),(0,2,183),(1,2,183),(2,2,183),(3,2,183),(0,20,27),(2,20,29),(2,20,37),(0,38,182),(0,20,38),(2,20,39),(2,20,40),(2,1,22),(1,22,29),(1,22,37),(3,22,38),(1,22,39),(1,22,40),(2,38,47)]
def v0W : BT Decor := buildWiresBT 8 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,1)]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 1 v0AutoList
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,8),some (subcubeFast 0 2,8),some (subcubeFast 0 3,5),some (subcubeFast 0 4,8),some (subcubeFast 0 5,5),some (subcubeFast 0 6,5),some (subcubeFast 0 8,9),some (subcubeFast 0 9,7),some (subcubeFast 0 10,7),some (subcubeFast 0 12,5),some (subcubeFast 0 16,8),some (subcubeFast 0 17,5),some (subcubeFast 0 24,5),some (subcubeFast 0 32,8),some (subcubeFast 0 34,5),some (subcubeFast 0 40,5),some (subcubeFast 1 0,6),some (subcubeFast 1 2,5),some (subcubeFast 1 8,5),some (subcubeFast 1 10,4),some (subcubeFast 1 32,5),some (subcubeFast 1 34,4),some (subcubeFast 2 0,6),some (subcubeFast 2 1,5),some (subcubeFast 2 8,5),some (subcubeFast 2 9,4),some (subcubeFast 2 16,5),some (subcubeFast 2 17,4),some (subcubeFast 4 0,8),some (subcubeFast 4 1,5),some (subcubeFast 4 2,5),some (subcubeFast 4 8,7),some (subcubeFast 4 9,4),some (subcubeFast 4 10,4),some (subcubeFast 4 16,5),some (subcubeFast 4 24,4),some (subcubeFast 4 32,5),some (subcubeFast 4 40,4),some (subcubeFast 16 0,8),some (subcubeFast 16 1,5),some (subcubeFast 16 2,7),some (subcubeFast 16 3,4),some (subcubeFast 16 4,5),some (subcubeFast 16 6,4),some (subcubeFast 16 8,7),some (subcubeFast 16 9,4),some (subcubeFast 16 12,4),some (subcubeFast 32 0,8),some (subcubeFast 32 1,7),some (subcubeFast 32 2,5),some (subcubeFast 32 3,4),some (subcubeFast 32 4,5),some (subcubeFast 32 5,4),some (subcubeFast 32 8,7),some (subcubeFast 32 12,4),some (subcubeFast 32 16,5)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(0,[]),(1,[]),(1,[(0,0,2)]),(3,[(0,0,1)]),(7,[]),(6,[(0,0,1),(0,0,2)]),(40,[(0,0,2)]),(48,[]),(28,[(0,0,1)]),(17,[]),(0,[(2,1,9)]),(6,[(0,0,1),(0,0,2),(2,1,9)]),(16,[]),(3,[(0,0,1),(2,1,9)]),(28,[]),(7,[(2,1,9)]),(48,[(2,1,9)]),(22,[]),(13,[(0,0,2),(2,1,9)]),(6,[]),(6,[(0,0,1)]),(6,[(0,0,2),(2,1,9)]),(3,[]),(6,[(0,0,2)]),(38,[(0,0,2)]),(10,[(0,0,2)]),(10,[(0,0,1)]),(38,[(0,0,1)]),(47,[(0,0,2)]),(13,[(0,0,2)]),(13,[(0,0,1)]),(47,[(0,0,1)]),(1,[(2,0,2)]),(6,[(0,0,1),(2,0,2)]),(40,[(2,0,2)]),(0,[(2,1,11)]),(6,[(0,0,1),(2,0,2),(2,1,11)]),(7,[(2,1,11)]),(48,[(2,1,11)]),(6,[(2,0,2),(2,1,11)]),(6,[(2,0,2)]),(38,[(2,0,2)]),(10,[(2,0,2)]),(47,[(2,0,2)]),(13,[(2,0,2)]),(40,[]),(1,[(2,0,4)]),(6,[(0,0,1),(2,0,4)]),(0,[(2,1,17)]),(6,[(0,0,1),(2,0,4),(2,1,17)]),(7,[(2,1,17)]),(48,[(2,1,17)]),(10,[]),(6,[(2,0,4),(2,1,17)]),(28,[(2,0,4)]),(3,[(2,0,4)]),(6,[(2,0,4)]),(38,[]),(47,[(2,0,4)]),(13,[(2,0,4)]),(8,[]),(0,[(0,2,3)]),(1,[(0,2,3)]),(40,[(0,2,3)]),(18,[]),(24,[]),(28,[(1,4,5),(0,3,52)]),(20,[]),(10,[(0,2,3)]),(38,[(0,2,3)]),(13,[(0,2,3)]),(47,[(0,2,3)]),(28,[(1,4,5)]),(41,[]),(38,[(0,0,1),(3,6,52)]),(47,[(0,0,1),(3,6,52)]),(9,[]),(2,[]),(38,[(0,2,3),(3,35,52)]),(47,[(0,2,3),(3,35,52)]),(48,[(0,2,3)]),(28,[(0,0,1),(1,4,6),(0,3,54)]),(28,[(0,0,1),(1,4,6)]),(6,[(0,0,1),(1,6,35)]),(0,[(0,2,3),(1,6,35)]),(1,[(0,2,3),(1,6,35)]),(3,[(0,0,1),(1,6,35)]),(7,[(1,6,35)]),(8,[(1,6,35)]),(40,[(0,2,3),(1,6,35)]),(48,[(0,2,3),(1,6,35)]),(47,[]),(13,[]),(6,[(0,0,1),(2,6,35)]),(0,[(0,2,3),(2,6,35)]),(1,[(0,2,3),(2,6,35)]),(3,[(0,0,1),(2,6,35)]),(7,[(2,6,35)]),(8,[(2,6,35)]),(40,[(0,2,3),(2,6,35)]),(48,[(0,2,3),(2,6,35)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(40,[(3,2,3)]),(10,[(3,2,3)]),(38,[(3,2,3)]),(13,[(3,2,3)]),(47,[(3,2,3)]),(3,[(1,4,5)]),(31,[(1,4,5)]),(31,[]),(31,[(0,0,1)]),(48,[(3,2,3)]),(3,[(0,0,1),(1,4,6)]),(31,[(0,0,1),(1,4,6)]),(0,[(1,2,4)]),(1,[(1,2,4)]),(7,[(1,2,4)]),(6,[(0,0,1),(1,2,4)]),(48,[(1,2,4)]),(1,[(1,2,4),(0,0,38)]),(8,[(1,2,4),(0,0,38)]),(6,[(0,0,1),(1,2,4),(0,0,38)]),(40,[(0,0,38)]),(47,[(1,2,4),(0,0,38)]),(8,[(1,2,4)]),(0,[(1,2,4),(0,1,38)]),(7,[(1,2,4),(0,1,38)]),(6,[(0,0,1),(1,2,4),(0,1,38)]),(48,[(1,2,4),(0,1,38)]),(47,[(1,2,4),(0,1,38)]),(0,[(2,3,5)]),(1,[(2,3,5)]),(3,[(2,3,5)]),(50,[]),(13,[(1,2,4)]),(53,[(1,2,4)]),(53,[(0,0,1)]),(26,[]),(6,[(1,2,4)]),(6,[(1,2,4),(0,0,1)]),(3,[(0,0,1),(2,3,6)]),(0,[(2,3,6)]),(40,[(2,3,6)]),(1,[(2,3,6)]),(10,[(0,0,1),(2,3,6)]),(47,[(0,0,1),(2,3,6)]),(13,[(0,0,1),(2,3,6)]),(47,[(1,2,4)]),(0,[(1,2,4),(0,3,38)]),(1,[(1,2,4),(0,3,38)]),(28,[(0,3,38)]),(48,[(1,2,4),(0,3,38)]),(38,[(0,3,38)]),(47,[(1,2,4),(0,3,38)]),(13,[(1,2,4),(0,3,38)]),(3,[(0,1,82)]),(0,[(1,2,4),(0,1,82)]),(7,[(1,2,4),(0,1,82)]),(6,[(1,2,4),(0,0,38),(0,1,82)]),(10,[(0,1,82)]),(48,[(1,2,4),(0,1,82)]),(0,[(1,2,4),(3,6,38)]),(1,[(1,2,4),(3,6,38)]),(7,[(1,2,4),(3,6,38)]),(6,[(0,0,1),(1,2,4),(3,6,38)]),(48,[(1,2,4),(3,6,38)]),(8,[(1,2,4),(3,6,38)]),(40,[(3,6,38)]),(0,[(2,2,4)]),(1,[(2,2,4)]),(7,[(2,2,4)]),(6,[(0,0,1),(2,2,4)]),(48,[(2,2,4)]),(8,[(2,2,4)]),(6,[(2,2,4)]),(6,[(2,2,4),(0,0,1)]),(28,[(0,0,1),(2,3,6)]),(47,[(2,2,4)]),(13,[(2,2,4)]),(0,[(2,2,4),(1,6,39)]),(1,[(2,2,4),(1,6,39)]),(3,[(0,0,1),(1,6,39)]),(7,[(2,2,4),(1,6,39)]),(6,[(0,0,1),(2,2,4),(1,6,39)]),(48,[(2,2,4),(1,6,39)]),(8,[(2,2,4),(1,6,39)]),(40,[(1,6,39)]),(0,[(2,2,4),(2,6,39)]),(1,[(2,2,4),(2,6,39)]),(3,[(0,0,1),(2,6,39)]),(7,[(2,2,4),(2,6,39)]),(6,[(0,0,1),(2,2,4),(2,6,39)]),(48,[(2,2,4),(2,6,39)]),(8,[(2,2,4),(2,6,39)]),(40,[(2,6,39)]),(0,[(0,1,9)]),(7,[(0,1,9)]),(48,[(0,1,9)]),(8,[(0,0,2)]),(3,[(0,1,9)]),(0,[(0,1,9),(1,2,6)]),(1,[(0,0,2),(1,2,6)]),(7,[(0,1,9),(1,2,6)]),(40,[(0,0,2),(1,2,6)]),(48,[(0,1,9),(1,2,6)]),(8,[(0,0,2),(1,2,6)]),(0,[(0,1,9),(1,2,6),(3,32,43)]),(1,[(0,0,2),(1,2,6),(3,32,43)]),(7,[(0,1,9),(1,2,6),(3,32,43)]),(40,[(0,0,2),(1,2,6),(3,32,43)]),(48,[(0,1,9),(1,2,6),(3,32,43)]),(8,[(0,0,2),(1,2,6),(3,32,43)]),(6,[(0,0,2),(0,1,9)]),(0,[(1,2,6)]),(1,[(1,2,6)]),(7,[(1,2,6)]),(6,[(0,0,1),(1,2,6)]),(40,[(1,2,6)]),(48,[(1,2,6)]),(8,[(1,2,6)]),(3,[(0,0,1),(0,3,6)]),(1,[(0,3,6)]),(0,[(0,3,6)]),(38,[(0,0,1),(0,3,6)]),(10,[(0,0,1),(0,3,6)]),(38,[(0,0,1),(1,2,6)]),(10,[(0,0,1),(1,2,6)]),(47,[(0,0,1),(0,3,6)]),(13,[(0,0,1),(0,3,6)]),(47,[(0,0,1),(1,2,6)]),(13,[(0,0,1),(1,2,6)]),(28,[(0,0,1),(0,3,70)]),(44,[(0,0,1),(1,6,35)]),(53,[(0,0,1),(1,6,35)]),(0,[(2,2,6)]),(1,[(2,2,6)]),(7,[(2,2,6)]),(6,[(0,0,1),(2,2,6)]),(40,[(2,2,6)]),(48,[(2,2,6)]),(8,[(2,2,6)]),(0,[(2,1,9),(2,2,6)]),(7,[(2,1,9),(2,2,6)]),(48,[(2,1,9),(2,2,6)]),(28,[(0,0,33)]),(31,[(0,0,33)]),(0,[(2,2,6),(0,3,6)]),(1,[(2,2,6),(0,3,6)]),(28,[(0,0,1),(0,3,6)]),(38,[(0,0,1),(2,2,6)]),(10,[(0,0,1),(2,2,6)]),(47,[(0,0,1),(2,2,6)]),(13,[(0,0,1),(2,2,6)]),(34,[]),(36,[]),(0,[(2,3,4)]),(1,[(2,3,4)]),(48,[(2,3,4)]),(28,[(2,3,4)]),(3,[(2,3,4)]),(47,[(2,3,4)]),(13,[(2,3,4)]),(44,[]),(44,[(0,0,1)]),(40,[(0,3,6)]),(48,[(0,3,6)]),(7,[(1,2,49)]),(8,[(1,2,49)]),(6,[(0,0,1),(1,2,49)]),(40,[(0,3,6),(1,2,49)]),(48,[(0,3,6),(1,2,49)]),(0,[(0,3,6),(2,3,6)]),(1,[(0,3,6),(2,3,6)]),(40,[(0,3,6),(2,3,6)]),(48,[(0,3,6),(2,3,6)]),(48,[(2,3,6)]),(7,[(1,4,5)]),(6,[(0,0,1),(1,4,5)]),(1,[(1,4,5)]),(6,[(1,4,5)]),(8,[(1,4,5)]),(0,[(1,4,5)]),(40,[(0,0,52)]),(1,[(1,4,5),(0,0,52)]),(8,[(1,4,5),(0,0,52)]),(6,[(0,0,1),(1,4,5),(0,0,52)]),(28,[(1,4,5),(0,0,52)]),(0,[(1,4,5),(0,3,52)]),(1,[(1,4,5),(0,3,52)]),(3,[(1,4,5),(0,3,52)]),(38,[(0,3,52)]),(47,[(0,3,52)]),(12,[]),(0,[(1,4,5),(0,6,52)]),(1,[(1,4,5),(0,6,52)]),(48,[(0,6,52)]),(7,[(1,4,5),(0,6,52)]),(6,[(0,0,1),(1,4,5),(0,6,52)]),(40,[(0,6,52)]),(8,[(1,4,5),(0,6,52)]),(0,[(1,4,5),(3,6,52)]),(1,[(1,4,5),(3,6,52)]),(48,[(3,6,52)]),(7,[(1,4,5),(3,6,52)]),(6,[(0,0,1),(1,4,5),(3,6,52)]),(40,[(3,6,52)]),(8,[(1,4,5),(3,6,52)]),(0,[(1,4,6)]),(1,[(1,4,6)]),(7,[(1,4,6)]),(6,[(0,0,1),(1,4,6)]),(48,[(1,4,6)]),(8,[(1,4,6)]),(0,[(1,4,6),(0,3,54)]),(1,[(1,4,6),(0,3,54)]),(48,[(1,4,6),(0,3,54)]),(38,[(0,0,1),(0,3,54)]),(0,[(3,4,6)]),(1,[(3,4,6)]),(7,[(3,4,6)]),(6,[(0,0,1),(3,4,6)]),(48,[(3,4,6)]),(8,[(3,4,6)]),(6,[(1,0,1)]),(6,[(1,0,1),(0,2,7)]),(6,[(1,0,1),(3,2,7)]),(6,[(1,0,1),(0,4,7)]),(6,[(1,0,1),(3,4,7)]),(3,[(2,0,1)]),(6,[(2,0,1),(0,0,2)]),(28,[(2,0,1)]),(6,[(2,0,1),(0,0,2),(2,1,9)]),(3,[(2,0,1),(2,1,9)]),(4,[]),(6,[(2,0,1)]),(10,[(2,0,1)]),(38,[(2,0,1)]),(13,[(2,0,1)]),(47,[(2,0,1)]),(6,[(2,0,1),(2,0,2)]),(6,[(2,0,1),(2,0,2),(2,1,11)]),(5,[]),(1,[(1,2,5)]),(0,[(1,2,5)]),(7,[(1,2,5)]),(6,[(2,0,1),(1,2,5)]),(40,[(1,2,5)]),(0,[(1,2,5),(0,1,41)]),(7,[(1,2,5),(0,1,41)]),(6,[(2,0,1),(1,2,5),(0,1,41)]),(48,[(0,1,41)]),(8,[(1,2,5)]),(38,[(1,2,5),(0,1,41)]),(6,[(1,2,5)]),(1,[(1,2,5),(0,3,41)]),(0,[(1,2,5),(0,3,41)]),(28,[(0,3,41)]),(10,[(1,2,5),(0,3,41)]),(38,[(1,2,5),(0,3,41)]),(47,[(0,3,41)]),(23,[]),(10,[(1,2,5)]),(38,[(1,2,5)]),(0,[(1,2,5),(3,8,41)]),(7,[(1,2,5),(3,8,41)]),(6,[(2,0,1),(1,2,5),(3,8,41)]),(48,[(3,8,41)]),(1,[(2,2,5)]),(0,[(2,2,5)]),(7,[(2,2,5)]),(6,[(2,0,1),(2,2,5)]),(40,[(2,2,5)]),(14,[]),(8,[(2,2,5)]),(6,[(2,2,5)]),(31,[(2,0,1)]),(10,[(2,2,5)]),(38,[(2,2,5)]),(0,[(2,2,5),(1,8,42)]),(3,[(2,0,1),(1,8,42)]),(7,[(2,2,5),(1,8,42)]),(6,[(2,0,1),(2,2,5),(1,8,42)]),(48,[(1,8,42)]),(3,[(0,0,4)]),(6,[(0,0,2),(0,0,4)]),(28,[(0,0,4)]),(1,[(0,0,4)]),(6,[(0,0,4)]),(13,[(0,0,4)]),(47,[(0,0,4)]),(6,[(0,0,2),(2,0,4)]),(0,[(2,1,2)]),(7,[(2,1,2)]),(6,[(0,0,2),(2,1,2)]),(48,[(2,1,2)]),(21,[]),(0,[(0,1,4)]),(3,[(0,1,4)]),(31,[(0,1,4)]),(7,[(0,1,4)]),(6,[(0,0,2),(0,1,4)]),(48,[(0,1,4)]),(28,[(0,1,4)]),(6,[(0,1,4)]),(44,[(0,0,2)]),(13,[(0,1,4)]),(47,[(0,1,4)]),(0,[(0,1,4),(1,9,26)]),(1,[(0,0,2),(1,9,26)]),(3,[(0,1,4),(1,9,26)]),(7,[(0,1,4),(1,9,26)]),(6,[(0,0,2),(0,1,4),(1,9,26)]),(10,[(0,0,2),(1,9,26)]),(48,[(0,1,4),(1,9,26)]),(8,[(0,0,2),(1,9,26)]),(0,[(1,1,4)]),(3,[(1,1,4)]),(7,[(1,1,4)]),(6,[(0,0,2),(1,1,4)]),(48,[(1,1,4)]),(28,[(0,0,1),(1,4,6),(0,0,54)]),(28,[(1,1,4)]),(6,[(1,1,4)]),(31,[(1,1,4)]),(0,[(1,1,4),(0,3,27)]),(3,[(1,1,4),(0,3,27)]),(48,[(1,1,4),(0,3,27)]),(28,[(1,1,4),(0,3,27)]),(38,[(0,3,27)]),(13,[(1,1,4),(0,3,27)]),(47,[(1,1,4),(0,3,27)]),(19,[]),(13,[(1,1,4)]),(47,[(1,1,4)]),(0,[(1,1,4),(3,9,27)]),(3,[(1,1,4),(3,9,27)]),(7,[(1,1,4),(3,9,27)]),(6,[(0,0,2),(1,1,4),(3,9,27)]),(48,[(1,1,4),(3,9,27)]),(0,[(2,1,4)]),(3,[(2,1,4)]),(31,[(2,1,4)]),(7,[(2,1,4)]),(6,[(0,0,2),(2,1,4)]),(48,[(2,1,4)]),(28,[(2,1,4)]),(6,[(2,1,4)]),(13,[(2,1,4)]),(47,[(2,1,4)]),(0,[(3,1,4)]),(3,[(3,1,4)]),(7,[(3,1,4)]),(6,[(0,0,2),(3,1,4)]),(48,[(3,1,4)]),(28,[(3,1,4)]),(6,[(3,1,4)]),(31,[(3,1,4)]),(13,[(3,1,4)]),(47,[(3,1,4)]),(0,[(3,1,4),(1,9,29)]),(3,[(3,1,4),(1,9,29)]),(7,[(3,1,4),(1,9,29)]),(6,[(0,0,2),(3,1,4),(1,9,29)]),(10,[(0,0,2),(1,9,29)]),(48,[(3,1,4),(1,9,29)]),(0,[(1,1,5)]),(3,[(1,1,5)]),(7,[(1,1,5)]),(6,[(0,0,2),(1,1,5)]),(6,[(0,0,2),(1,1,5),(0,0,30)]),(28,[(1,1,5),(0,0,30)]),(3,[(1,1,5),(0,0,30)]),(31,[(1,1,5),(0,0,30)]),(38,[(1,1,5),(0,0,30)]),(28,[(1,1,5)]),(0,[(1,1,5),(2,1,9)]),(3,[(1,1,5),(2,1,9)]),(7,[(1,1,5),(2,1,9)]),(6,[(1,1,5),(0,0,2),(2,1,9)]),(6,[(1,1,5)]),(31,[(1,1,5)]),(10,[(1,1,5)]),(38,[(1,1,5)]),(0,[(1,1,5),(3,9,30)]),(3,[(1,1,5),(3,9,30)]),(7,[(1,1,5),(3,9,30)]),(6,[(0,0,2),(1,1,5),(3,9,30)]),(0,[(2,1,5)]),(3,[(2,1,5)]),(31,[(2,1,5)]),(7,[(2,1,5)]),(6,[(0,0,2),(2,1,5)]),(28,[(2,1,5)]),(0,[(2,1,5),(2,1,9)]),(3,[(2,1,5),(2,1,9)]),(7,[(2,1,5),(2,1,9)]),(6,[(2,1,5),(0,0,2),(2,1,9)]),(6,[(2,1,5)]),(37,[]),(10,[(2,1,5)]),(38,[(2,1,5)]),(48,[(1,9,31)]),(0,[(2,1,5),(1,9,31)]),(1,[(0,0,2),(1,9,31)]),(3,[(2,1,5),(1,9,31)]),(7,[(2,1,5),(1,9,31)]),(6,[(0,0,2),(2,1,5),(1,9,31)]),(40,[(0,0,2),(1,9,31)]),(8,[(0,0,2),(1,9,31)]),(47,[(0,0,2),(1,9,31)]),(3,[(2,1,9)]),(6,[(0,0,2),(1,4,5)]),(3,[(1,4,5),(0,0,52)]),(31,[(1,4,5),(0,0,52)]),(6,[(0,0,2),(1,4,5),(0,0,52)]),(40,[(0,0,2),(0,0,52)]),(35,[]),(48,[(3,9,52)]),(0,[(1,4,5),(3,9,52)]),(40,[(0,0,2),(3,9,52)]),(3,[(1,4,5),(3,9,52)]),(7,[(1,4,5),(3,9,52)]),(6,[(0,0,2),(1,4,5),(3,9,52)]),(0,[(2,4,5)]),(3,[(2,4,5)]),(31,[(2,4,5)]),(7,[(2,4,5)]),(6,[(0,0,2),(2,4,5)]),(28,[(2,4,5)]),(1,[(2,4,5)]),(6,[(2,4,5)]),(0,[(2,4,5),(1,9,53)]),(3,[(2,4,5),(1,9,53)]),(7,[(2,4,5),(1,9,53)]),(6,[(0,0,2),(2,4,5),(1,9,53)]),(10,[(0,0,2),(1,9,53)]),(6,[(1,0,2)]),(6,[(1,0,2),(0,1,4)]),(38,[(1,0,2)]),(40,[(1,0,2)]),(1,[(1,0,2),(2,0,4)]),(3,[(2,0,4),(2,1,17),(2,0,60)]),(10,[(1,0,2),(2,0,60)]),(1,[(1,0,2)]),(10,[(1,0,2)]),(38,[(0,0,1),(1,2,6),(0,1,43)]),(44,[(1,0,2)]),(13,[(1,0,2)]),(47,[(1,0,2)]),(6,[(1,0,2),(0,1,4),(2,10,26)]),(1,[(1,0,2),(2,10,26)]),(10,[(1,0,2),(2,10,26)]),(25,[]),(6,[(1,0,2),(1,1,4)]),(8,[(1,0,2)]),(1,[(1,0,2),(0,10,123)]),(10,[(1,0,2),(0,10,123)]),(6,[(1,0,2),(1,1,4),(0,10,123)]),(6,[(1,0,2),(1,1,4),(0,10,27)]),(6,[(1,0,2),(2,1,4)]),(6,[(1,0,2),(3,1,4)]),(6,[(1,0,2),(3,1,4),(2,10,29)]),(10,[(1,0,2),(2,10,29)]),(6,[(2,0,2),(0,0,4)]),(6,[(2,0,2),(2,0,4)]),(0,[(0,1,3)]),(3,[(0,1,3)]),(28,[(0,1,3)]),(8,[(2,0,2)]),(44,[(2,0,2)]),(0,[(0,1,3),(2,1,11)]),(28,[(0,1,3),(2,1,11)]),(48,[(0,1,3),(2,1,11)]),(38,[(0,1,3)]),(48,[(0,1,3)]),(10,[(0,1,3)]),(13,[(0,1,3)]),(47,[(0,1,3)]),(0,[(2,1,11),(0,3,56)]),(1,[(2,0,2),(0,3,56)]),(3,[(0,3,56)]),(28,[(2,1,11),(0,3,56)]),(40,[(2,0,2),(0,3,56)]),(48,[(2,1,11),(0,3,56)]),(29,[]),(0,[(3,1,3)]),(3,[(3,1,3)]),(28,[(3,1,3)]),(0,[(3,1,3),(2,1,11)]),(28,[(3,1,3),(2,1,11)]),(38,[(3,1,3)]),(48,[(3,1,3),(2,1,11)]),(10,[(3,1,3)]),(13,[(3,1,3)]),(47,[(3,1,3)]),(0,[(3,1,3),(1,11,25)]),(6,[(2,0,2),(1,11,25)]),(7,[(1,11,25)]),(28,[(3,1,3),(1,11,25)]),(48,[(3,1,3),(1,11,25)]),(6,[(2,0,2),(0,1,4)]),(1,[(2,0,2),(2,0,4)]),(8,[(2,0,2),(2,0,4)]),(10,[(2,0,2),(2,0,60)]),(46,[]),(0,[(0,1,4),(1,11,26)]),(1,[(2,0,2),(1,11,26)]),(7,[(0,1,4),(1,11,26)]),(6,[(2,0,2),(0,1,4),(1,11,26)]),(10,[(2,0,2),(1,11,26)]),(48,[(0,1,4),(1,11,26)]),(28,[(0,1,4),(1,11,26)]),(8,[(2,0,2),(1,11,26)]),(42,[]),(6,[(2,0,2),(1,1,4)]),(0,[(1,1,4),(3,11,27)]),(7,[(1,1,4),(3,11,27)]),(6,[(2,0,2),(1,1,4),(3,11,27)]),(48,[(1,1,4),(3,11,27)]),(28,[(1,1,4),(3,11,27)]),(6,[(2,0,2),(2,1,4)]),(6,[(2,1,4),(2,0,2)]),(10,[(2,0,2),(2,3,11)]),(0,[(2,3,11)]),(40,[(2,0,2),(2,3,11)]),(1,[(2,0,2),(2,3,11)]),(38,[(2,0,2),(2,3,11)]),(28,[(2,3,11)]),(13,[(2,0,2),(2,3,11)]),(47,[(2,0,2),(2,3,11)]),(6,[(2,0,2),(3,1,4)]),(0,[(3,1,4),(1,11,29)]),(7,[(3,1,4),(1,11,29)]),(6,[(2,0,2),(3,1,4),(1,11,29)]),(10,[(2,0,2),(1,11,29)]),(48,[(3,1,4),(1,11,29)]),(28,[(3,1,4),(1,11,29)]),(6,[(2,0,2),(1,1,5)]),(0,[(1,1,5),(3,11,30)]),(7,[(1,1,5),(3,11,30)]),(6,[(2,0,2),(1,1,5),(3,11,30)]),(28,[(1,1,5),(3,11,30)]),(6,[(2,0,2),(2,1,5)]),(27,[]),(6,[(2,1,5),(2,0,2)]),(48,[(2,3,11)]),(3,[(2,1,5),(2,3,31)]),(0,[(2,1,5),(2,3,31)]),(28,[(2,1,5),(2,3,31)]),(1,[(2,3,31)]),(10,[(2,1,5),(2,3,31)]),(38,[(2,1,5),(2,3,31)]),(47,[(2,3,31)]),(15,[]),(49,[]),(48,[(1,11,31)]),(0,[(2,1,5),(1,11,31)]),(1,[(2,0,2),(1,11,31)]),(7,[(2,1,5),(1,11,31)]),(6,[(2,0,2),(2,1,5),(1,11,31)]),(40,[(2,0,2),(1,11,31)]),(28,[(2,1,5),(1,11,31)]),(8,[(2,0,2),(1,11,31)]),(47,[(2,0,2),(1,11,31)]),(28,[(2,1,11)]),(0,[(2,1,11),(2,3,56)]),(1,[(2,0,2),(2,3,56)]),(3,[(2,3,56)]),(40,[(2,0,2),(2,3,56)]),(48,[(2,1,11),(2,3,56)]),(0,[(0,3,4)]),(3,[(0,3,4)]),(28,[(0,3,4)]),(1,[(0,3,4)]),(43,[]),(13,[(0,3,4)]),(47,[(0,3,4)]),(7,[(1,11,45)]),(0,[(0,3,4),(1,11,45)]),(6,[(2,0,2),(1,11,45)]),(10,[(2,0,2),(1,11,45)]),(28,[(0,3,4),(1,11,45)]),(8,[(2,0,2),(1,11,45)]),(48,[(0,3,4),(1,11,45)]),(28,[(2,3,5)]),(53,[(2,0,2)]),(10,[(2,3,5)]),(38,[(2,3,5)]),(53,[]),(7,[(2,1,11),(2,1,57)]),(31,[(2,1,11),(2,1,57)]),(3,[(0,3,56),(2,1,57)]),(6,[(2,0,2),(2,1,11),(2,1,57)]),(6,[(1,4,5),(2,0,2)]),(6,[(2,0,2),(1,4,5)]),(48,[(3,11,52)]),(0,[(1,4,5),(3,11,52)]),(40,[(2,0,2),(3,11,52)]),(7,[(1,4,5),(3,11,52)]),(6,[(2,0,2),(1,4,5),(3,11,52)]),(28,[(1,4,5),(3,11,52)]),(6,[(2,0,2),(2,4,5)]),(0,[(2,4,5),(1,11,53)]),(7,[(2,4,5),(1,11,53)]),(6,[(2,0,2),(2,4,5),(1,11,53)]),(10,[(2,0,2),(1,11,53)]),(28,[(2,4,5),(1,11,53)]),(6,[(3,0,2)]),(6,[(3,0,2),(0,1,4)]),(38,[(3,0,2)]),(1,[(3,0,2)]),(10,[(3,0,2)]),(40,[(3,0,2)]),(44,[(3,0,2)]),(13,[(3,0,2)]),(47,[(3,0,2)]),(3,[(0,1,4),(1,12,26)]),(6,[(3,0,2),(0,1,4),(1,12,26)]),(1,[(3,0,2),(1,12,26)]),(10,[(3,0,2),(1,12,26)]),(6,[(3,0,2),(1,1,4)]),(8,[(3,0,2)]),(33,[]),(6,[(3,0,2),(1,1,4),(3,12,27)]),(3,[(1,1,4),(3,12,27)]),(6,[(3,0,2),(2,1,4)]),(6,[(3,0,2),(3,1,4)]),(6,[(3,0,2),(3,1,4),(1,12,29)]),(3,[(3,1,4),(1,12,29)]),(10,[(3,0,2),(1,12,29)]),(1,[(0,0,3)]),(40,[(0,0,3)]),(47,[(0,0,3)]),(10,[(0,0,3)]),(53,[(2,1,4)]),(38,[(0,0,3)]),(3,[(0,0,3)]),(28,[(0,0,3)]),(13,[(0,0,3)]),(8,[(2,0,31)]),(1,[(0,0,3),(2,0,31)]),(6,[(2,1,5),(2,0,31)]),(47,[(0,0,3),(2,0,31)]),(31,[(2,1,5),(2,0,31)]),(40,[(0,0,3),(2,0,31)]),(1,[(0,0,3),(2,3,31)]),(47,[(0,0,3),(2,3,31)]),(40,[(0,0,3),(2,3,31)]),(49,[(0,0,3)]),(1,[(2,3,31),(0,0,129)]),(6,[(2,1,5),(0,0,129)]),(13,[(0,0,129)]),(8,[(0,0,129)]),(47,[(2,3,31),(0,0,129)]),(31,[(2,1,5),(0,0,129)]),(40,[(2,3,31),(0,0,129)]),(6,[(1,2,4),(0,0,38)]),(54,[]),(0,[(1,2,4),(0,3,82)]),(3,[(0,3,82)]),(10,[(0,3,82)]),(53,[(1,2,4),(0,0,38)]),(48,[(1,2,4),(0,3,82)]),(6,[(1,2,5),(0,0,41)]),(44,[(1,2,5),(0,0,41)]),(8,[(1,2,5),(0,0,41)]),(38,[(1,2,5),(0,0,41)]),(44,[(1,2,5)]),(3,[(0,0,116)]),(6,[(1,2,5),(0,0,116)]),(13,[(0,0,116)]),(44,[(1,2,5),(0,0,116)]),(8,[(1,2,5),(0,0,116)]),(6,[(1,4,5),(0,0,52)]),(31,[(1,4,5),(0,0,67)]),(6,[(1,4,5),(0,0,67)]),(10,[(0,0,67)]),(13,[(0,0,67)]),(8,[(1,4,5),(0,0,67)]),(11,[]),(10,[(3,0,3)]),(40,[(3,0,3)]),(1,[(3,0,3)]),(38,[(3,0,3)]),(3,[(3,0,3)]),(28,[(3,0,3)]),(13,[(3,0,3)]),(47,[(3,0,3)]),(6,[(1,2,4),(3,14,38)]),(8,[(1,2,4),(3,14,38)]),(6,[(0,0,4),(1,2,5)]),(40,[(1,2,5),(0,0,41)]),(6,[(0,0,4),(1,2,5),(0,0,41)]),(10,[(1,2,5),(0,0,41)]),(0,[(1,2,5),(3,15,41)]),(7,[(1,2,5),(3,15,41)]),(6,[(0,0,4),(1,2,5),(3,15,41)]),(10,[(1,2,5),(3,15,41)]),(6,[(0,0,4),(2,2,5)]),(31,[(0,0,4)]),(44,[(2,2,5)]),(0,[(2,2,5),(1,15,42)]),(3,[(0,0,4),(1,15,42)]),(7,[(2,2,5),(1,15,42)]),(6,[(0,0,4),(2,2,5),(1,15,42)]),(10,[(2,2,5),(1,15,42)]),(6,[(1,0,4)]),(6,[(2,0,4),(0,1,4)]),(8,[(2,0,4)]),(6,[(2,0,4),(2,1,5)]),(45,[]),(31,[(2,0,4)]),(6,[(2,1,5),(2,0,4)]),(13,[(2,0,4),(2,3,17)]),(0,[(2,3,17)]),(48,[(2,3,17)]),(1,[(2,0,4),(2,3,17)]),(47,[(2,0,4),(2,3,17)]),(3,[(2,0,4),(2,3,17)]),(28,[(2,0,4),(2,3,17)]),(38,[(2,3,17)]),(39,[]),(40,[(1,17,31)]),(0,[(2,1,5),(1,17,31)]),(1,[(2,0,4),(1,17,31)]),(48,[(1,17,31)]),(7,[(2,1,5),(1,17,31)]),(6,[(2,0,4),(2,1,5),(1,17,31)]),(38,[(2,1,5),(1,17,31)]),(8,[(2,0,4),(1,17,31)]),(47,[(2,0,4),(1,17,31)]),(38,[(2,1,17)]),(28,[(2,0,4),(2,1,17)]),(3,[(2,0,4),(2,1,17)]),(13,[(2,0,4),(2,1,17)]),(47,[(2,0,4),(2,1,17)]),(31,[(2,0,4),(2,1,17)]),(0,[(2,1,17),(2,3,60)]),(1,[(2,0,4),(2,3,60)]),(10,[(2,3,60)]),(48,[(2,1,17),(2,3,60)]),(7,[(1,17,35)]),(0,[(0,2,3),(1,17,35)]),(3,[(2,0,4),(1,17,35)]),(6,[(2,0,4),(1,17,35)]),(38,[(0,2,3),(1,17,35)]),(48,[(0,2,3),(1,17,35)]),(8,[(2,0,4),(1,17,35)]),(6,[(2,0,4),(1,2,5)]),(6,[(1,2,5),(2,0,4)]),(23,[(2,3,17)]),(48,[(3,17,41)]),(0,[(1,2,5),(3,17,41)]),(40,[(1,2,5),(3,17,41)]),(7,[(1,2,5),(3,17,41)]),(6,[(2,0,4),(1,2,5),(3,17,41)]),(38,[(1,2,5),(3,17,41)]),(6,[(2,0,4),(2,2,5)]),(48,[(1,17,42)]),(0,[(2,2,5),(1,17,42)]),(40,[(2,2,5),(1,17,42)]),(3,[(2,0,4),(1,17,42)]),(7,[(2,2,5),(1,17,42)]),(6,[(2,0,4),(2,2,5),(1,17,42)]),(38,[(2,2,5),(1,17,42)]),(53,[(2,0,4)]),(7,[(2,1,63)]),(0,[(2,3,17),(2,1,63)]),(6,[(2,0,4),(2,1,63)]),(10,[(2,1,63)]),(31,[(2,0,4),(2,1,63)]),(48,[(2,3,17),(2,1,63)]),(6,[(3,0,4)]),(6,[(0,0,5)]),(40,[(0,0,5)]),(1,[(0,0,5)]),(44,[(0,0,5)]),(6,[(0,0,5),(0,1,4)]),(38,[(0,0,5)]),(10,[(0,0,5)]),(8,[(0,0,5)]),(28,[(0,0,5)]),(3,[(0,0,5)]),(53,[(0,1,4)]),(0,[(0,1,4),(1,19,26)]),(1,[(0,0,5),(1,19,26)]),(7,[(0,1,4),(1,19,26)]),(6,[(0,0,5),(0,1,4),(1,19,26)]),(10,[(0,0,5),(1,19,26)]),(13,[(0,1,4),(1,19,26)]),(8,[(0,0,5),(1,19,26)]),(6,[(0,0,5),(1,1,4)]),(47,[(0,0,1),(1,4,6),(0,0,54)]),(30,[]),(0,[(1,1,4),(2,1,5)]),(7,[(1,1,4),(2,1,5)]),(40,[(2,0,31)]),(10,[(2,1,5),(2,0,31),(2,1,128)]),(1,[(2,0,31)]),(13,[(1,1,4),(2,1,128)]),(51,[]),(0,[(1,1,4),(0,3,27),(2,1,5)]),(13,[(1,1,4),(0,3,27),(2,1,128)]),(22,[(0,3,27)]),(53,[(1,1,4)]),(0,[(1,1,4),(3,19,27)]),(7,[(1,1,4),(3,19,27)]),(6,[(0,0,5),(1,1,4),(3,19,27)]),(13,[(1,1,4),(3,19,27)]),(6,[(0,0,5),(2,1,4)]),(0,[(2,1,4),(2,1,5)]),(7,[(2,1,4),(2,1,5)]),(13,[(2,1,4),(2,1,128)]),(6,[(0,0,5),(3,1,4)]),(53,[(3,1,4)]),(0,[(3,1,4),(1,19,29)]),(7,[(3,1,4),(1,19,29)]),(6,[(0,0,5),(3,1,4),(1,19,29)]),(10,[(0,0,5),(1,19,29)]),(13,[(3,1,4),(1,19,29)]),(13,[(2,1,128)]),(0,[(0,2,4)]),(31,[(0,0,5)]),(7,[(0,2,4)]),(6,[(0,0,5),(0,2,4)]),(13,[(0,2,4)]),(47,[(0,2,4)]),(1,[(0,2,4)]),(6,[(2,1,5),(2,0,31),(2,1,128)]),(53,[(0,2,4)]),(6,[(0,2,4)]),(0,[(0,2,4),(1,19,37)]),(3,[(0,0,5),(1,19,37)]),(7,[(0,2,4),(1,19,37)]),(6,[(0,0,5),(0,2,4),(1,19,37)]),(10,[(0,0,5),(1,19,37)]),(13,[(0,2,4),(1,19,37)]),(32,[]),(28,[(0,0,5),(0,3,175)]),(47,[(0,2,4),(0,3,175)]),(6,[(0,0,5),(1,2,4)]),(6,[(0,0,5),(1,2,4),(0,0,38)]),(40,[(0,0,5),(0,0,38)]),(13,[(1,2,4),(0,0,38)]),(53,[(1,2,4),(0,1,38)]),(13,[(1,2,4),(0,1,38)]),(28,[(0,1,38)]),(6,[(1,2,4),(0,1,38)]),(38,[(0,1,38)]),(22,[(0,0,5)]),(0,[(1,2,4),(3,19,38)]),(40,[(0,0,5),(3,19,38)]),(7,[(1,2,4),(3,19,38)]),(6,[(0,0,5),(1,2,4),(3,19,38)]),(13,[(1,2,4),(3,19,38)]),(6,[(0,0,5),(2,2,4)]),(0,[(2,2,4),(2,1,39)]),(13,[(2,2,4),(2,1,39)]),(47,[(2,2,4),(2,1,39)]),(3,[(2,1,39)]),(6,[(2,2,4),(2,1,39)]),(53,[(2,2,4),(2,1,39)]),(38,[(2,1,39)]),(55,[]),(53,[(2,2,4)]),(0,[(2,2,4),(1,19,39)]),(40,[(0,0,5),(1,19,39)]),(3,[(0,0,5),(1,19,39)]),(7,[(2,2,4),(1,19,39)]),(6,[(0,0,5),(2,2,4),(1,19,39)]),(13,[(2,2,4),(1,19,39)]),(0,[(3,2,4)]),(7,[(3,2,4)]),(6,[(0,0,5),(3,2,4)]),(13,[(3,2,4)]),(47,[(3,2,4)]),(1,[(3,2,4)]),(3,[(2,1,5),(2,0,31),(2,1,128)]),(53,[(3,2,4)]),(6,[(3,2,4)]),(0,[(3,2,4),(1,19,40)]),(7,[(3,2,4),(1,19,40)]),(6,[(0,0,5),(3,2,4),(1,19,40)]),(10,[(0,0,5),(1,19,40)]),(13,[(3,2,4),(1,19,40)]),(28,[(0,0,5),(1,19,40)]),(6,[(1,0,5)]),(6,[(1,0,5),(1,1,4)]),(1,[(1,0,5)]),(10,[(1,0,5)]),(28,[(1,0,5)]),(3,[(1,0,5)]),(1,[(1,0,5),(0,3,20)]),(6,[(1,1,4),(1,0,5)]),(10,[(1,0,5),(0,3,20)]),(28,[(1,0,5),(0,3,20)]),(3,[(1,0,5),(0,3,20)]),(47,[(0,3,20)]),(0,[(1,1,4),(0,27,182)]),(13,[(1,1,4),(0,27,182)]),(38,[(1,0,5),(0,3,20),(0,27,182)]),(47,[(1,1,4),(0,3,20),(0,27,182)]),(8,[(1,0,5)]),(6,[(1,1,4),(1,0,5),(0,27,182)]),(6,[(1,0,5),(1,1,4),(0,20,27)]),(6,[(1,0,5),(2,1,4)]),(40,[(1,0,5)]),(38,[(1,0,5)]),(40,[(1,0,5),(0,3,20)]),(6,[(2,1,4),(1,0,5)]),(38,[(1,0,5),(0,3,20)]),(6,[(1,0,5),(3,1,4)]),(6,[(3,1,4),(1,0,5),(0,1,20)]),(38,[(1,0,5),(0,1,20)]),(10,[(1,0,5),(0,1,20)]),(28,[(1,0,5),(0,1,20)]),(6,[(3,1,4),(1,0,5)]),(6,[(1,0,5),(3,1,4),(2,20,29)]),(10,[(1,0,5),(2,20,29)]),(6,[(1,0,5),(0,1,20)]),(6,[(1,0,5),(0,2,4)]),(6,[(0,2,4),(1,0,5)]),(31,[(1,0,5)]),(6,[(1,0,5),(0,2,4),(2,20,37)]),(3,[(1,0,5),(2,20,37)]),(10,[(1,0,5),(2,20,37)]),(6,[(1,0,5),(1,2,4)]),(6,[(1,2,4),(1,0,5)]),(0,[(1,2,4),(0,38,182)]),(13,[(1,2,4),(0,38,182)]),(6,[(1,2,4),(1,0,5),(0,38,182)]),(16,[(0,3,20)]),(6,[(1,0,5),(1,2,4),(0,20,38)]),(40,[(1,0,5),(0,20,38)]),(6,[(1,0,5),(2,2,4)]),(6,[(2,2,4),(1,0,5)]),(6,[(1,0,5),(2,2,4),(2,20,39)]),(3,[(1,0,5),(2,20,39)]),(40,[(1,0,5),(2,20,39)]),(6,[(1,0,5),(3,2,4)]),(6,[(3,2,4),(1,0,5)]),(44,[(1,0,5)]),(6,[(1,0,5),(3,2,4),(2,20,40)]),(10,[(1,0,5),(2,20,40)]),(28,[(1,0,5),(2,20,40)]),(6,[(2,0,5)]),(40,[(2,0,5)]),(1,[(2,0,5)]),(6,[(2,0,5),(2,1,4)]),(10,[(2,0,5)]),(8,[(2,0,5)]),(38,[(2,0,5)]),(28,[(2,0,5)]),(3,[(2,0,5)]),(31,[(2,0,5)]),(6,[(2,0,5),(3,1,4)]),(44,[(2,0,5)]),(13,[(0,2,3),(2,1,35)]),(0,[(0,2,3),(2,1,35)]),(47,[(0,2,3),(2,1,35)]),(6,[(2,0,5),(2,1,35)]),(48,[(0,2,3),(2,1,35)]),(3,[(2,1,35)]),(6,[(2,1,35)]),(7,[(2,1,35)]),(10,[(0,2,3),(2,1,35)]),(38,[(0,2,3),(2,1,35)]),(6,[(2,0,5),(0,2,4)]),(48,[(0,2,4)]),(6,[(2,0,5),(1,2,4)]),(6,[(2,0,5),(2,2,4)]),(48,[(2,2,4),(2,1,39)]),(6,[(2,0,5),(3,2,4)]),(48,[(3,2,4)]),(48,[(0,3,4)]),(6,[(3,0,5)]),(6,[(3,0,5),(3,1,4)]),(1,[(3,0,5)]),(10,[(3,0,5)]),(38,[(3,0,5)]),(3,[(3,0,5)]),(28,[(3,0,5)]),(8,[(3,0,5)]),(6,[(3,0,5),(3,1,4),(1,22,29)]),(10,[(3,0,5),(1,22,29)]),(13,[(3,1,4),(1,22,29)]),(6,[(3,0,5),(2,1,22)]),(40,[(3,0,5)]),(13,[(2,1,22)]),(6,[(3,0,5),(0,2,4)]),(31,[(3,0,5)]),(6,[(3,0,5),(0,2,4),(1,22,37)]),(3,[(3,0,5),(1,22,37)]),(10,[(3,0,5),(1,22,37)]),(13,[(0,2,4),(1,22,37)]),(6,[(3,0,5),(1,2,4)]),(6,[(3,0,5),(1,2,4),(0,0,38)]),(40,[(3,0,5),(0,0,38)]),(6,[(3,0,5),(1,2,4),(3,22,38)]),(13,[(1,2,4),(3,22,38)]),(40,[(3,0,5),(3,22,38)]),(6,[(3,0,5),(2,2,4)]),(6,[(3,0,5),(2,2,4),(1,22,39)]),(3,[(3,0,5),(1,22,39)]),(13,[(2,2,4),(1,22,39)]),(40,[(3,0,5),(1,22,39)]),(6,[(3,0,5),(3,2,4)]),(44,[(3,0,5)]),(6,[(3,0,5),(3,2,4),(1,22,40)]),(10,[(3,0,5),(1,22,40)]),(13,[(3,2,4),(1,22,40)]),(28,[(3,0,5),(1,22,40)]),(6,[(2,0,35)]),(3,[(2,0,35)]),(44,[(2,0,35)]),(8,[(2,0,35)]),(7,[(2,6,35),(2,1,71)]),(28,[(0,0,1),(2,1,71)]),(6,[(0,0,1),(2,6,35),(2,1,71)]),(38,[(0,0,52)]),(47,[(0,0,52)]),(7,[(1,4,5),(3,35,52)]),(8,[(1,4,5),(3,35,52)]),(3,[(1,4,5),(3,35,52)]),(6,[(1,4,5),(3,35,52)]),(0,[(1,11,17)]),(7,[(1,11,17)]),(48,[(1,11,17)]),(0,[(1,2,4),(2,1,82)]),(3,[(2,1,82)]),(7,[(1,2,4),(2,1,82)]),(6,[(1,2,4),(0,0,38),(2,1,82)]),(10,[(2,1,82)]),(48,[(1,2,4),(2,1,82)]),(0,[(1,2,4),(2,3,82)]),(3,[(2,3,82)]),(10,[(2,3,82)]),(48,[(1,2,4),(2,3,82)]),(40,[(2,0,87)]),(1,[(1,2,4),(2,0,87)]),(3,[(2,0,87)]),(6,[(1,2,4),(0,1,38),(2,0,87)]),(10,[(2,0,87)]),(8,[(1,2,4),(2,0,87)]),(0,[(0,3,5)]),(3,[(0,3,5)]),(10,[(0,3,5)]),(1,[(0,3,5)]),(1,[(1,2,4),(2,3,87)]),(3,[(2,3,87)]),(10,[(2,3,87)]),(52,[]),(7,[(1,2,4),(2,38,47)]),(8,[(1,2,4),(2,38,47)]),(6,[(1,2,4),(2,38,47)]),(13,[(1,2,4),(2,38,47)]),(3,[(2,0,91)]),(6,[(1,2,4),(2,0,91)]),(10,[(2,0,91)]),(8,[(1,2,4),(2,0,91)]),(3,[(0,3,87)]),(1,[(1,2,4),(0,3,87)]),(10,[(0,3,87)]),(7,[(1,2,4),(2,1,91)]),(3,[(2,1,91)]),(6,[(1,2,4),(2,1,91)]),(10,[(2,1,91)]),(53,[(1,2,4),(2,1,91)]),(40,[(2,0,39)]),(3,[(2,0,39)]),(6,[(2,2,4),(2,0,39)]),(28,[(0,0,1),(2,1,100)]),(10,[(0,0,1),(2,1,100)]),(31,[(0,0,1),(2,1,100)]),(40,[(2,6,39),(2,0,100)]),(28,[(0,0,1),(2,0,100)]),(10,[(0,0,1),(2,0,100)]),(31,[(0,0,1),(2,0,100)]),(0,[(1,9,17)]),(7,[(1,9,17)]),(48,[(1,9,17)]),(6,[(2,0,45)]),(31,[(2,0,45)]),(8,[(2,0,45)]),(10,[(2,0,45)]),(6,[(0,4,5)]),(48,[(2,1,66)]),(0,[(1,4,5),(2,1,66)]),(7,[(1,4,5),(2,1,66)]),(6,[(1,4,5),(0,0,52),(2,1,66)]),(10,[(2,1,66)]),(13,[(2,1,66)]),(0,[(1,4,5),(2,3,66)]),(10,[(2,3,66)]),(13,[(2,3,66)]),(6,[(1,4,5),(2,0,67)]),(10,[(2,0,67)]),(13,[(2,0,67)]),(31,[(1,4,5),(2,0,67)]),(8,[(1,4,5),(2,0,67)]),(6,[(2,4,5),(2,0,53)]),(10,[(2,0,53)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 11 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice55 : Slice v0R v0G (subcubeFast 32 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice54 : Slice v0R v0G (subcubeFast 32 12) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice53 : Slice v0R v0G (subcubeFast 32 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice52 : Slice v0R v0G (subcubeFast 32 5) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice51 : Slice v0R v0G (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice50 : Slice v0R v0G (subcubeFast 32 3) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice49 : Slice v0R v0G (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice48 : Slice v0R v0G (subcubeFast 32 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice47 : Slice v0R v0G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice46 : Slice v0R v0G (subcubeFast 16 12) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice45 : Slice v0R v0G (subcubeFast 16 9) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice44 : Slice v0R v0G (subcubeFast 16 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice43 : Slice v0R v0G (subcubeFast 16 6) 4 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice42 : Slice v0R v0G (subcubeFast 16 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice41 : Slice v0R v0G (subcubeFast 16 3) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice40 : Slice v0R v0G (subcubeFast 16 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice39 : Slice v0R v0G (subcubeFast 16 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 4 40) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 4 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 4 24) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 4 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 4 10) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 4 9) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 4 8) 7 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 4 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 2 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 2 9) 4 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 2 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 1 34) 4 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 1 10) 4 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 1 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 1 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 0 40) 5 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 0 34) 5 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 0 24) 5 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 0 17) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 0 16) 8 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 0 12) 5 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 0 10) 7 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 0 9) 7 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 0 8) 9 := slice_fast_direct (zDead := 0) (qRoots := v52R) (qGoal := v52G) (by decide +kernel) v52Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 6) 5 := slice_fast_direct (zDead := 0) (qRoots := v53R) (qGoal := v53G) (by decide +kernel) v53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 5) 5 := slice_fast_direct (zDead := 0) (qRoots := v54R) (qGoal := v54G) (by decide +kernel) v54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 4) 8 := slice_fast_direct (zDead := 0) (qRoots := v55R) (qGoal := v55G) (by decide +kernel) v55Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 3) 5 := slice_fast_direct (zDead := 0) (qRoots := v56R) (qGoal := v56G) (by decide +kernel) v56Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 8 := slice_fast_direct (zDead := 0) (qRoots := v57R) (qGoal := v57G) (by decide +kernel) v57Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 8 := slice_fast_direct (zDead := 0) (qRoots := v58R) (qGoal := v58G) (by decide +kernel) v58Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (forall_cons (fun _ h => by cases h; exact v0Slice39) (forall_cons (fun _ h => by cases h; exact v0Slice40) (forall_cons (fun _ h => by cases h; exact v0Slice41) (forall_cons (fun _ h => by cases h; exact v0Slice42) (forall_cons (fun _ h => by cases h; exact v0Slice43) (forall_cons (fun _ h => by cases h; exact v0Slice44) (forall_cons (fun _ h => by cases h; exact v0Slice45) (forall_cons (fun _ h => by cases h; exact v0Slice46) (forall_cons (fun _ h => by cases h; exact v0Slice47) (forall_cons (fun _ h => by cases h; exact v0Slice48) (forall_cons (fun _ h => by cases h; exact v0Slice49) (forall_cons (fun _ h => by cases h; exact v0Slice50) (forall_cons (fun _ h => by cases h; exact v0Slice51) (forall_cons (fun _ h => by cases h; exact v0Slice52) (forall_cons (fun _ h => by cases h; exact v0Slice53) (forall_cons (fun _ h => by cases h; exact v0Slice54) (forall_cons (fun _ h => by cases h; exact v0Slice55) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (5 - 1) xs.toFinset) v0Empty := trivial
def v0Block5_0 : List NodeSpec := [([0,1,4,5,164,167],[],[0]),([0,1,3,4,5,168],[],[0]),([0,1,4,5,184,185],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Block5_0 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 5 v0Nodes5 = true := v0Test5_0
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check5
def v0Block6_0 : List NodeSpec := [([0,1,3,4,5,164,165],[],[0]),([0,1,2,4,5,163,166],[],[0]),([0,1,2,4,5,163,167],[22],[0]),([0,1,3,4,5,169,170],[],[0]),([0,1,2,4,5,183,184],[995,1000,1001,1002],[0]),([0,1,2,4,5,183,185],[418,993,995,999,1000,1001,1002,1003],[0]),([0,1,2,4,5,183,186],[],[0]),([0,1,2,4,5,183,187],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := v0Test6_0
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([0,1,2,4,5,6,35,67],[3,66,67],[0]),([0,1,2,3,4,5,35,74],[14,26,30,74,75,76,77],[0]),([0,1,2,3,4,5,6,75],[12,68,70,77,78,79],[0]),([0,1,2,4,5,6,35,78],[3,77,81],[0]),([0,1,2,3,4,5,6,79],[12,14,45,57],[0]),([0,1,2,3,4,5,36,74],[22,110],[0]),([0,1,2,3,4,5,91,94],[12,138],[0]),([0,1,3,4,5,104],[8,12,17,67,111,138,200,207,208,209,210,211,212],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,3,4,5,67,72],[12,67],[0]),([0,1,2,3,4,5,122],[0,1,12,14,17,22,52,57,91,92,334,399,412],[0]),([0,1,2,4,5,123,135],[1,52,418,425,426,429,430,431,555,556,557,558],[0]),([0,1,2,3,4,5,135],[0,1,4,14,22,52,57,60,77,91,92,418,425,426,556,557,558],[0]),([0,1,2,4,5,59,67],[12,22,52,66,92,138,280,290],[0]),([0,1,2,4,5,63,116],[12,22,52,92,354,358,359,396,768,819,851],[0]),([0,1,2,3,4,5,163,164],[9,14,22,361,407,879,885,886,888,889,890],[0]),([0,1,2,3,4,5,163,165],[14,22,885,886,888,889,890],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,163,169],[14,22],[0]),([0,1,2,3,4,5,163,170],[14,22],[0]),([0,1,2,3,4,5,171],[0,1,12,14,17,22,52,57,91,92,432,877,888],[0]),([0,1,2,3,4,5,172],[0,1,14,22,52,92,432,877,888],[0]),([0,2,4,5,123,154],[9,427,429,431,740,896,897,898,899,902,903,904],[0]),([0,1,2,3,4,5,176],[0,1,12,14,17,22,52,57,91,92,923,935,938,939,940],[0]),([0,1,2,3,4,5,177],[0,1,17,22,52,92,923,934,935,938],[0]),([0,1,2,4,5,183],[993,995,999,1000],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,4,5,182,183],[0,92,418,993,995,996,997,998,999,1000,1003,1004],[0]),([0,1,2,3,4,5,183],[0,1,4,14,22,52,57,60,77,91,92,418,993,995,999,1000,1004],[0]),([0,1,2,4,5,182,191],[0,92,117,361,993,995,997,998,1029,1030,1031,1032],[0]),([0,1,2,3,4,5,191],[0,1,12,14,17,22,52,57,91,92,117,334,995,997,1029,1030,1031],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,2,3,4,5,6,33],[0,2,6,8,10,11,12,13,14,15,16,17,18,19,20,21],[0]),([0,2,3,4,5,6,56],[0,3,12,17,19,20,22,32,34,35,36,37,38,39],[0]),([0,2,3,4,5,6,60],[0,12,17,19,20,26,45,46,48,49,50,51,52,53],[0]),([0,1,2,3,4,5,6,35,52],[3,8,20,26,27,30,31,61,62,64,65,67,68,69,70,71,72,73],[0]),([0,1,2,3,4,5,6,35,54],[8,12,20,26,27,63,68,69,77,82],[0]),([0,1,2,3,4,5,70],[0,1,8,19,22,52,57,73,77,83,84,85,86,87,88,89,90,91,92],[0]),([0,1,2,3,4,5,71],[8,12,17,19,22,52,57,67,91,92,93,94,95,96,97,98,99,100],[0]),([0,1,2,3,4,5,6,36,52],[3,8,26,64,65,101,102,104,105,106,107,108,109,111],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,1,2,3,4,5,6,36,54],[3,26,103,104,105,111,113,114],[0]),([1,2,3,4,5,6,82],[1,3,12,22,26,52,64,115,119,120,121,122,123,124],[0]),([0,2,3,4,5,6,87],[0,3,17,22,26,52,65,116,126,127,128,129,130],[0]),([0,1,2,3,4,5,6,38,48],[3,30,31,64,65,131,132,133,134,135,136,137],[0]),([0,1,2,3,4,5,38,50],[12,14,20,22,52,57,64,65,77,111,115,116,117,125,135,138,139,140,141,142,143,144,145,146,147,148],[0]),([0,1,2,3,4,5,6,91],[0,1,3,12,17,20,22,26,30,31,52,76,77,117,118,125,138,139,149,150,151,152,153,154,155],[0]),([0,1,2,3,4,5,83],[12,14,17,19,22,52,57,64,91,92,120,121,123,156,157,158,159,160,161],[0]),([0,1,2,3,4,5,92],[0,1,3,14,19,22,26,52,57,77,91,92,134,138,162,163,164,165,166,167,168],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,39,50],[14,20,22,52,57,64,77,111,138,141,142,144,145,146,147,169,170,171,174,175,176,177,178,179],[0]),([0,1,2,3,4,5,99],[0,1,8,14,19,22,26,57,77,91,92,111,138,180,181,182,183,184,185,186,187],[0]),([0,1,2,3,4,5,100],[8,12,14,17,19,22,26,57,64,91,92,111,188,189,190,191,192,193,194,195],[0]),([0,1,3,4,5,32,43],[8,12,17,67,77,111,200,201,202,203,204,205,206],[0]),([0,1,2,3,4,5,43,49],[8,12,20,22,110,111,216,217,220,221,222,223,224,225,226,227,228,229,230,231],[0]),([0,1,2,3,4,5,6,80],[0,1,3,4,8,14,19,20,22,26,27,30,31,60,64,73,77,83,87,88,134,232,233,234],[0]),([0,1,3,4,5,34,44],[3,12,17,67,77,242,243,244,245,246],[0]),([0,1,2,3,4,5,44,49],[3,14,20,76,77,111,222,223,224,225,228,229,237,238,241,247,248,249,250,251,252,253],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,2,3,4,5,49,105],[4,12,14,20,22,60,67,111,138,221,222,223,224,225,228,229,249,267,268,269,270,271],[0]),([0,1,2,4,5,49,50],[4,12,19,20,60,67,77,111,138,272,273,274,275],[0]),([0,1,2,3,4,5,50,52],[20,52,57,64,65,67,72,77,91,92,108,141,142,143,144,145,147,177,264,276,277,278,279,280,281,282],[0]),([1,2,3,4,5,6,66],[1,7,12,26,30,52,64,92,282,283,284,285,286,287],[0]),([0,1,2,3,4,5,6,67],[0,1,3,8,12,17,20,26,30,52,66,67,77,92,277,278,280,281,288,289,290,291,292,293],[0]),([0,1,2,3,4,5,73],[12,14,17,19,22,26,30,52,57,64,91,92,294,295,296,297,298,299,300],[0]),([0,1,2,3,4,5,74],[0,1,14,19,22,26,30,52,57,67,77,91,92,301,302,303,304,305,306,307],[0]),([0,1,2,3,4,5,6,78],[0,1,3,4,8,19,20,26,27,30,31,45,52,57,60,64,77,114,311,313,314,315,316,317],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,2,3,4,5,8,33],[0,2,6,10,12,14,15,16,18,331,332,333,334],[0]),([0,2,3,4,5,8,56],[0,12,22,32,34,35,37,38,329,334,341],[0]),([0,2,3,4,5,8,115],[0,22,92,329,334,338,343,347,348,349,350,351,352,353],[0]),([0,1,2,3,4,5,8,116],[0,1,12,17,22,76,92,329,335,336,337,338,342,345,346,352,354,355,356,357,358,359,360,361],[0]),([0,1,2,3,4,5,118],[0,1,12,19,22,52,57,92,329,338,342,343,347,352,361,364,365,366,367],[0]),([0,1,2,3,4,5,119],[0,1,12,14,19,22,52,57,92,331,338,361,368,372,373,374,379,380,381,382,383],[0]),([0,1,2,3,4,5,121],[0,1,6,19,22,24,52,91,92,334,399,403,408,409,410,411,412,413,414,415],[0]),([0,1,2,3,4,5,26,121],[1,14,24,52,397,398,399,403,404,406,407,408,409,410,412,413],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([1,2,3,4,5,9,76],[1,2,12,22,25,52,199,308,310,312,342,421],[0]),([0,1,2,4,5,9,123],[1,2,9,25,52,60,199,419,425,426,427,428,429,430,431,432],[0]),([0,1,2,3,4,5,124],[0,1,2,9,14,19,22,25,52,91,92,199,334,422,435,436,437,438,439],[0]),([0,1,2,3,4,5,125],[0,1,2,9,14,19,22,24,52,57,91,92,199,334,455,460,461,462,463,464,465],[0]),([1,2,3,4,5,9,126],[1,2,6,12,22,29,92,199,466,470,471,472,473,474],[0]),([0,2,3,4,5,30,33],[2,6,9,14,16,18,91,199,475,476,477,478,479],[0]),([0,1,2,3,4,5,127],[0,1,2,6,9,14,19,22,29,52,57,92,199,334,475,484,485,486,487],[0]),([0,2,3,4,5,31,33],[2,6,14,16,17,18,91,490,493,494,495,496,497],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,130],[0,1,14,19,22,29,52,57,67,91,334,490,493,502,503,504,505,506,507,508,509,510],[0]),([1,2,3,4,5,9,66],[9,12,22,25,29,52,64,92,282,287,513,514,515,516],[0]),([0,1,2,3,4,5,131],[0,1,14,17,19,22,25,29,52,67,72,92,109,334,518,519,520,521,522,523],[0]),([0,1,2,3,4,5,133],[0,1,6,14,17,19,22,24,29,52,57,67,334,526,529,532,533,534,535,536],[0]),([1,2,3,4,5,10,61],[12,14,17,48,50,51,57,361,539,540,541,542,543],[0]),([0,2,3,4,5,26,103],[0,7,17,22,52,65,215,218,397,398,400,402,546],[0]),([0,1,2,3,4,5,134],[0,1,14,19,22,52,57,91,92,361,397,398,400,402,539,540,550,551,552,553],[0]),([0,1,2,4,5,10,123],[1,52,60,77,425,426,429,430,431,544,545,554,555],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,136],[0,1,19,22,52,77,91,92,416,417,418,420,544,545,559],[0]),([0,2,3,4,5,29,103],[0,7,22,52,77,215,218,220,450,451,452,454,546],[0]),([0,1,2,3,4,5,137],[0,1,19,22,57,77,91,92,138,450,451,452,454,539,544,562,563],[0]),([0,2,3,4,5,24,56],[1,17,19,22,32,34,37,39,138,567,569,571,572,573,574],[0]),([0,1,2,3,4,5,57],[0,14,17,37,39,52,57,91,92,138,342,569,579,580,581,582,583,584],[0]),([0,2,3,4,5,25,56],[1,17,19,22,32,34,37,39,342,587,589,590,591,592],[0]),([0,1,2,3,4,5,140],[0,1,14,17,19,22,32,34,52,57,91,92,342,587,596,597,598,599,600],[0]),([1,2,3,4,5,11,61],[12,14,17,34,41,48,50,51,57,64,67,542,570,602,603,604],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,2,3,4,5,141],[0,1,9,14,19,22,34,41,52,91,92,398,570,585,606,607,608,609,610,611,612,613,614],[0]),([0,1,2,4,5,11,123],[1,32,42,52,60,342,425,426,427,428,429,430,431,432,569,615],[0]),([0,1,2,3,4,5,142],[0,1,14,19,22,32,42,52,91,92,342,417,569,585,616,617,618,619,620],[0]),([0,1,2,3,4,5,28,59],[1,17,22,40,45,52,57,440,441,443,446,447,448,449,569,622,623,624,625,626,627,628,629,630],[0]),([0,1,2,3,4,5,143],[0,1,14,19,22,32,41,57,91,92,138,342,451,569,632,633,634,635,636,637],[0]),([0,1,2,3,4,5,144],[0,1,14,19,22,32,34,44,52,57,92,342,467,569,585,639,640,641,642],[0]),([0,1,2,3,4,5,31,59],[1,17,22,40,67,76,91,92,488,489,491,493,498,500,501,569,585,623,624,626,627,628,629,630,645,646],[0]),([0,1,2,3,4,5,11,129],[0,12,14,17,22,32,40,41,42,43,44,67,92,491,498,569,585,643,647,648,649,650,651,652,653,654,655],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,2,3,4,5,146],[0,1,14,19,22,44,52,57,67,91,92,361,489,585,644,656,657,658,659,660,661,662,663,664],[0]),([0,1,2,3,4,5,58],[0,1,17,19,22,37,39,52,57,91,92,110,138,342,569,666,667,668,669,670],[0]),([0,1,2,3,4,5,148],[0,1,14,17,19,22,34,41,52,91,92,293,672,678,679,680,681,682,683,684],[0]),([0,1,2,3,4,5,139],[9,12,17,19,22,52,57,91,92,138,569,580,583,690,691,692,693],[0]),([0,1,2,3,4,5,52,59],[22,40,52,57,67,72,76,91,92,108,138,277,279,280,282,396,570,585,623,624,626,628,629,646,694],[0]),([0,1,2,3,4,5,11,67],[0,12,14,22,32,40,42,44,52,66,67,92,109,138,277,280,288,289,290,291,292,293,361,396,517,585,695],[0]),([0,1,2,3,4,5,149],[0,1,14,17,19,22,42,44,52,67,92,108,396,585,696,697,698,699,700,701],[0]),([0,1,2,3,4,5,150],[0,1,14,17,19,22,34,41,44,52,57,67,92,525,570,585,703,704,705,706,707],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,3,4,5,151],[0,1,14,19,22,52,57,91,92,361,397,400,402,403,553,710,713,717,718,719,720],[0]),([1,2,3,4,5,12,76],[1,12,22,52,77,308,310,312,421,711,712,722],[0]),([0,1,2,4,5,12,123],[1,52,60,77,425,426,428,429,430,431,711,712,721,722,723],[0]),([0,1,2,3,4,5,152],[0,1,14,19,52,77,91,92,416,418,420,422,711,712,723,724,725],[0]),([0,1,2,3,4,5,153],[0,1,14,19,57,77,91,92,138,450,452,454,455,710,711,728,729,730],[0]),([1,2,3,4,5,13,128],[0,12,19,92,488,491,644,738,739,740,741,742,743,744,745],[0]),([0,1,2,4,5,13,129],[0,19,60,92,490,491,498,644,648,654,689,733,739,746,747,748,749],[0]),([0,1,2,3,4,5,145],[1,12,14,22,52,57,64,91,491,644,648,750,751,752,753,754,755,756],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([1,2,3,4,5,13,82],[0,9,12,19,22,52,115,117,119,121,124,733,734,737,757],[0]),([0,1,2,4,5,13,91],[0,22,52,76,117,125,136,138,139,149,152,154,361,644,733,734,737,758],[0]),([0,1,2,3,4,5,85],[1,9,12,14,17,22,52,57,91,92,117,121,334,757,759,760,761,762,763],[0]),([0,1,2,3,4,5,38,85],[4,14,22,52,57,116,117,135,138,148,757,759,760],[0]),([1,2,3,4,5,13,114],[0,9,12,19,22,92,344,345,737,739,764,765,766,767],[0]),([0,1,2,4,5,13,116],[0,19,22,67,76,92,345,352,354,356,359,361,396,605,737,739,768],[0]),([0,1,2,3,4,5,117],[1,9,12,14,17,22,52,57,91,92,334,345,356,769,770,771,772,773],[0]),([1,2,3,4,5,13,66],[0,9,12,19,52,92,277,282,285,287,514,734,738,739,774],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,4,5,13,67],[0,19,52,66,67,92,109,277,280,281,288,293,361,396,517,734,739],[0]),([0,1,2,3,4,5,68],[1,9,12,14,17,22,52,57,91,92,277,288,775,776,777,778,779,780],[0]),([1,2,3,4,5,14,82],[0,12,19,22,52,64,115,119,121,124,334,757,781,785,788],[0]),([0,1,2,3,4,5,155],[0,1,12,17,19,22,52,91,92,115,119,334,781,785,789,790],[0]),([1,2,3,4,5,15,114],[12,22,52,92,344,384,389,765,767,792,793,794],[0]),([0,1,2,3,4,5,156],[0,1,14,17,19,22,52,57,67,92,347,363,384,389,768,780,795,796,797,798],[0]),([0,1,2,3,4,5,157],[0,1,14,17,19,22,52,57,67,372,378,386,389,780,800,802,803,804,805,806],[0]),([0,1,2,3,4,5,17,31,35],[54,59,68,70,73,493,500,605,811],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,4,5,17,31,36],[55,59,104,106,489,490,500,811,812],[0]),([0,1,2,3,4,5,31,63],[1,17,52,56,67,91,92,293,488,489,491,493,498,500,501,809,813,814,815,816,817,818,819,820,821,822],[0]),([0,1,2,3,4,5,158],[0,1,14,19,22,52,57,59,67,91,92,500,811,822,823,824,825,826,827,828,829,830,831],[0]),([0,1,2,3,4,5,35,60],[9,14,17,19,22,46,48,50,52,53,61,62,65,68,69,70,71,76,809,832,833,834,835,836],[0]),([0,1,2,3,4,5,36,60],[14,19,22,46,48,50,52,53,65,101,102,104,105,106,107,110,809,832,834,835,836,837],[0]),([0,1,2,3,4,5,62],[0,1,9,14,17,19,22,50,52,53,91,92,263,396,809,837,838,839,840,841],[0]),([0,1,2,3,4,5,159],[0,1,14,17,19,22,54,57,68,73,76,91,92,842,843,844,845,846,847,848],[0]),([0,1,2,3,4,5,41,63],[14,22,52,56,67,91,92,138,293,343,344,345,354,362,363,396,768,812,814,815,816,817,819,821,822,850],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Block8_14 : List NodeSpec := [([0,1,2,3,4,5,17,116],[0,12,22,46,52,55,56,57,59,67,76,92,345,354,355,356,357,358,359,360,361,396,605,768,822,849],[0]),([0,1,2,3,4,5,161],[0,1,17,19,22,52,55,57,59,67,92,362,396,822,852,853,854,855,856,857],[0]),([0,1,2,3,4,5,162],[0,1,14,17,19,22,52,54,57,59,67,92,377,812,822,859,860,861,862,863,864,865],[0]),([0,1,2,3,4,5,160],[14,17,19,22,45,52,91,92,396,809,817,867,868,869,870,871,872],[0]),([0,1,2,3,4,5,163],[0,1,14,19,22,52,92,402,407,875,877,879,885,886,887,888,889,890,891],[0]),([0,1,2,3,4,5,19,163],[0,57,92,407,874,876,877,879,880,882,883,885,886,888,889,890],[0]),([1,2,3,4,5,19,76],[1,12,52,92,308,310,312,875,876,880,881,893,894],[0]),([0,2,3,4,5,27,154],[9,12,17,57,91,420,434,740,895,896,897,898,899,900,901],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_14 = true := by decide +kernel
def v0Block8_15 : List NodeSpec := [([0,1,2,4,5,19,123],[1,9,52,60,425,426,427,428,429,430,431,432,876,880,881,892],[0]),([0,1,2,3,4,5,173],[0,1,9,14,19,22,52,57,91,92,420,432,434,876,880,881,906,907,908,909],[0]),([0,2,3,4,5,28,154],[12,17,57,91,445,449,735,897,898,899,911,912,913],[0]),([0,1,2,3,4,5,174],[0,1,9,14,19,22,52,57,91,92,138,454,459,876,879,881,916,917,918,919,920],[0]),([0,1,2,3,4,5,37,154],[9,14,17,22,52,57,73,91,138,488,897,899,921,922,926,927,928,929,930,931],[0]),([0,1,2,3,4,5,175],[0,1,17,19,22,52,92,875,879,882,923,927,932,933,934,935,936,937],[0]),([0,1,2,3,4,5,19,175],[0,14,92,874,875,876,879,880,882,883,923,927,932,933,935,936,937],[0]),([0,1,2,3,4,5,37,175],[22,52,91,138,882,922,926,927,928,930,931,932,933,935,936,937],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_15 = true := by decide +kernel
def v0Block8_16 : List NodeSpec := [([1,2,3,4,5,19,82],[9,12,22,52,64,92,115,124,762,880,883,942,943,944],[0]),([0,1,2,3,4,5,19,87],[0,12,17,22,52,91,92,116,126,129,130,342,361,553,874,875,876,880,883,901,945,946,947,948,949,950],[0]),([0,1,2,3,4,5,178],[0,1,14,17,19,22,52,57,92,119,136,148,644,758,880,883,901,951,952,953,954,955],[0]),([0,1,2,3,4,5,19,98],[0,12,14,17,52,91,92,170,361,874,875,876,880,882,883,894,923,957,958,959,960,961,962,963,964],[0]),([0,1,2,3,4,5,179],[0,1,14,17,19,22,52,57,92,173,178,614,880,882,923,964,966,967,968,969,970,971],[0]),([0,1,2,3,4,5,40,154],[9,14,17,22,52,57,91,138,254,488,897,899,921,929,972,975,976,977,978,979,980],[0]),([0,1,2,3,4,5,180],[0,1,14,17,19,22,52,92,254,875,877,879,883,901,976,981,982,983,984,985,986],[0]),([0,1,2,4,5,27,182],[0,4,77,92,416,418,433,993,994,995,996,997,998],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_16 = true := by decide +kernel
def v0Block8_17 : List NodeSpec := [([0,1,2,3,4,5,188],[0,1,14,19,22,52,77,92,416,418,433,989,990,1005],[0]),([0,1,2,4,5,28,182],[0,4,92,440,443,448,993,995,996,997,998,1009,1010,1011],[0]),([0,2,3,4,5,29,181],[0,17,52,77,92,450,452,458,989,1013,1014,1015,1016],[0]),([0,1,2,4,5,29,182],[0,4,77,92,450,452,458,644,993,995,996,997,998,1011,1017],[0]),([0,1,2,3,4,5,189],[0,1,14,19,22,57,77,92,138,450,452,458,989,1008,1018,1019],[0]),([0,1,2,4,5,37,182],[0,4,67,92,922,924,926,938,993,995,996,997,998,1009,1011,1022],[0]),([0,1,2,3,4,5,190],[0,1,14,17,19,22,52,92,585,922,924,926,938,991,1007,1008,1024,1025,1026],[0]),([0,1,2,4,5,38,182],[0,4,92,115,117,135,334,361,993,995,997,998,1028],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_17 = true := by decide +kernel
def v0Block8_18 : List NodeSpec := [([0,1,2,3,4,5,20,91],[0,12,22,52,76,91,92,117,139,149,150,151,153,155,334,361,987,989,990,992,1027],[0]),([0,1,2,3,4,5,192],[0,1,17,19,22,52,92,115,117,135,334,990,992,1033,1034],[0]),([0,1,2,4,5,39,182],[0,4,92,169,171,179,361,780,938,993,995,996,997,998,1036],[0]),([0,1,2,3,4,5,193],[0,1,14,17,19,22,52,92,169,171,179,614,780,990,991,1037,1038,1039],[0]),([0,1,2,4,5,40,182],[0,4,92,334,811,972,973,975,993,995,996,997,998,1009,1011,1041],[0]),([0,1,2,3,4,5,194],[0,1,14,17,19,22,92,254,334,972,973,975,992,1007,1008,1043,1044,1045],[0]),([0,1,2,3,4,5,21,28,35],[63,68,70,445,446,448,1047,1050,1053],[0]),([0,1,2,3,4,5,21,28,36],[103,104,106,441,442,448,1050,1054,1055],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_18 = true := by decide +kernel
def v0Block8_19 : List NodeSpec := [([0,1,2,3,4,5,21,65],[0,7,12,14,62,91,92,1046,1048,1050,1051,1052,1053,1054,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067],[0]),([0,1,2,3,4,5,21,87],[0,7,12,22,52,91,92,116,126,129,130,361,553,946,947,948,949,1046,1047,1048,1050,1054],[0]),([0,1,2,3,4,5,21,91],[0,7,12,22,52,91,92,117,139,149,150,151,152,153,154,155,361,644,1046,1048,1050,1054,1070],[0]),([0,1,2,3,4,5,21,98],[0,7,12,14,52,91,92,170,957,958,959,960,961,963,1046,1047,1048,1050,1053,1054,1055,1072],[0]),([0,1,2,3,4,5,196],[0,1,14,19,22,57,67,77,91,450,452,459,1078,1080,1084,1085,1086],[0]),([0,1,2,3,4,5,197],[0,1,14,17,19,22,52,67,91,92,585,922,924,927,1080,1082,1088,1092,1093,1094,1095],[0]),([1,2,3,4,5,22,82],[12,22,52,67,92,115,117,124,334,944,1079,1081,1097,1098],[0]),([0,1,2,3,4,5,198],[0,1,17,19,22,52,67,91,115,117,148,334,1079,1081,1099,1100,1101],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_19 = true := by decide +kernel
def v0Block8_20 : List NodeSpec := [([0,1,2,3,4,5,199],[0,1,14,17,19,22,52,67,91,169,171,178,780,1079,1082,1103,1104,1105,1106],[0]),([0,1,2,3,4,5,200],[0,1,14,17,19,22,67,91,334,972,973,976,1080,1081,1088,1109,1110,1111,1112],[0]),([0,1,2,3,4,5,81],[0,12,14,17,19,52,57,67,76,91,92,95,98,99,138,342,1117,1118,1119],[0]),([0,1,2,3,4,5,35,66],[12,14,19,22,52,61,62,64,65,68,70,76,92,138,277,282,284,287,513,774,780,1120,1121],[0]),([0,1,2,4,5,35,67],[22,52,66,67,68,70,92,138,277,280,281,290,293,517],[0]),([0,1,2,3,4,5,75],[0,1,12,14,17,19,22,52,68,70,72,76,92,1122,1123,1124,1125],[0]),([0,1,2,3,4,5,36,66],[14,19,22,52,64,65,92,101,102,104,106,110,277,282,284,513,514,774,1120,1121],[0]),([0,1,2,3,4,5,84],[0,9,12,17,19,22,52,67,91,92,120,121,123,1129,1130,1131,1132,1133,1134],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_20 = true := by decide +kernel
def v0Block8_21 : List NodeSpec := [([0,1,2,3,4,5,86],[0,1,12,17,19,22,52,67,91,92,117,121,334,757,762,1135,1136,1137,1138],[0]),([0,1,2,3,4,5,88],[0,1,12,19,22,52,64,91,92,126,127,129,1139,1140,1141,1142,1143,1144],[0]),([0,1,2,3,4,5,47,87],[17,19,22,52,64,65,91,92,116,125,126,129,130,342,654,946,947,948,949,1145,1146,1147,1148],[0]),([0,1,2,3,4,5,48,87],[19,22,52,64,65,91,92,116,125,126,131,132,133,687,689,945,946,947,948,949],[0]),([0,1,2,3,4,5,90],[0,1,12,17,19,22,52,91,92,125,127,342,553,945,948,1149,1150,1151],[0]),([0,1,2,4,5,47,91],[22,52,67,76,92,117,125,138,139,152,154,155,758,1146,1147],[0]),([0,1,2,3,4,5,201],[0,1,12,14,17,19,22,52,57,92,119,148,654,1146,1147,1153,1154,1155,1156],[0]),([0,1,2,3,4,5,85,91],[0,12,22,52,67,76,117,121,138,149,150,151,153,154,155,334,644,757,759,760,761,762,763],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_21 = true := by decide +kernel
def v0Block8_22 : List NodeSpec := [([0,1,2,3,4,5,95],[1,9,12,17,19,22,52,91,92,117,149,152,1157,1158,1159,1160],[0]),([0,1,2,3,4,5,89,91],[1,17,22,52,76,125,127,138,149,150,151,153,154,155,342,644,758,945,948,1161,1162,1163],[0]),([0,1,2,3,4,5,96],[0,12,17,19,22,52,91,92,125,150,361,1164,1165,1166,1167,1168],[0]),([0,1,2,3,4,5,102],[0,9,12,14,17,19,52,65,67,91,92,189,194,195,585,780,1172,1173,1174],[0]),([0,1,2,3,4,5,101],[0,1,12,14,17,19,52,64,67,91,92,188,191,193,361,1175,1176,1177,1178],[0]),([0,1,2,3,4,5,107],[0,9,12,14,17,19,22,52,65,92,283,284,285,1187,1188,1189,1190,1191,1192],[0]),([0,1,2,3,4,5,108],[0,1,12,14,17,19,22,52,92,277,285,432,514,774,780,1193,1194,1195],[0]),([0,1,2,3,4,5,67,68],[0,12,52,66,67,92,138,277,288,289,290,291,292,293,396,517,775,776,777,778,779,780],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_22 = true := by decide +kernel
def v0Block8_23 : List NodeSpec := [([0,1,2,3,4,5,69],[1,9,12,14,17,19,22,52,92,277,288,1196,1197,1198,1199,1200],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_23 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13 ++ v0Block8_14 ++ v0Block8_15 ++ v0Block8_16 ++ v0Block8_17 ++ v0Block8_18 ++ v0Block8_19 ++ v0Block8_20 ++ v0Block8_21 ++ v0Block8_22 ++ v0Block8_23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩,v0Test8_14⟩,v0Test8_15⟩,v0Test8_16⟩,v0Test8_17⟩,v0Test8_18⟩,v0Test8_19⟩,v0Test8_20⟩,v0Test8_21⟩,v0Test8_22⟩,v0Test8_23⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6,9],[0,1,2,3,4,5,6,7,8,9,12,14,17,20,22,23,24,25,26,27,28,29,30,31],[0]),([0,1,2,3,4,5,6,11],[0,1,3,4,7,8,9,12,14,17,20,22,26,27,30,31,32,33,34,40,41,42,43,44],[0]),([0,1,2,3,4,5,6,17],[0,1,3,4,7,8,12,20,26,27,30,31,45,46,47,52,54,55,56,57,58,59],[0]),([0,1,2,3,4,5,6,35],[0,1,3,4,8,12,14,19,20,22,26,27,30,31,60,61,62,63,64,68,69,70,71,76,77,80],[0,1]),([0,1,2,3,4,5,6,36],[0,1,3,4,14,19,20,22,26,27,30,31,60,64,101,102,103,104,105,106,107,110,111,112],[0,1]),([0,1,2,3,4,5,6,38],[0,1,3,12,14,20,22,26,30,31,45,52,57,77,115,116,117,118,119,125,135,138,139,148],[0]),([0,1,2,3,4,5,6,39],[0,1,3,8,12,14,20,22,26,30,31,45,52,57,77,111,138,169,170,171,172,173,174,175,178,179],[0]),([0,1,2,3,4,5,6,32],[2,3,6,8,12,14,17,20,22,26,27,30,31,64,67,111,138,196,197,198,199,200,213],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,6,43],[0,1,3,8,12,14,17,20,22,26,27,30,31,67,73,77,134,138,214,215,216,217,218,219,220],[0]),([0,1,2,3,4,5,6,44],[0,1,3,8,12,14,17,20,22,26,27,30,31,67,77,111,235,236,237,238,239,240,241,254,255],[0]),([0,1,2,3,4,5,6,34],[3,8,10,12,14,15,16,17,20,22,26,27,30,31,64,67,138,245],[0,1]),([0,1,2,3,4,5,6,46],[0,1,3,4,8,19,20,26,30,31,52,57,60,64,111,138,256,257,258,259,260,261,262,263,264],[0,1]),([0,1,2,3,4,5,49],[4,12,14,20,22,52,57,60,67,91,92,111,138,222,223,265,266],[0]),([0,1,2,3,4,5,6,49],[3,4,8,12,19,20,26,27,30,31,60,67,111,138,222,223,265,266],[0]),([0,1,2,3,4,5,50],[0,1,4,14,19,20,22,52,57,60,64,77,91,92,111,142,143,144,276],[0,1]),([0,1,2,3,4,5,6,50],[0,1,3,4,8,12,19,20,26,27,30,31,60,64,67,77,111,138,142,143,144,276],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,6,52],[0,1,3,7,8,12,20,26,30,45,52,57,67,72,77,91,92,108,277,278,279,280,281,282],[0,1]),([0,1,2,3,4,5,6,54],[0,1,3,8,12,20,26,27,30,31,45,52,57,67,77,138,308,309,310,311,312,313],[0]),([0,1,2,3,4,5,6,55],[3,8,12,20,26,27,30,31,45,52,57,64,67,73,254,318,319,320,321,322,323],[0]),([0,1,3,4,5,109],[0,1,4,14,45,325],[0]),([0,1,3,4,5,110],[0,1,4,22,45,326],[0]),([0,1,2,4,5,111],[0,1,4,7,45,324],[0]),([0,1,2,3,5,112],[0,1,4,7,57,327],[0]),([0,1,2,3,5,113],[0,1,4,7,52,328],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,5,8,9],[0,1,2,4,6,9,12,14,22,23,24,25,28,29,329,330,331,335,336,337,338,339],[0]),([0,1,2,3,4,5,8,11],[0,1,4,12,14,22,32,34,40,41,42,43,44,329,335,336,337,338,339,340,342],[0]),([0,1,2,3,4,5,6],[0,1,3,4,8,14,19,20,22,26,27,30,31,52,57,91,92],[0]),([0,1,2,3,4,5,8,41],[0,1,7,14,22,91,92,329,335,336,337,338,342,343,344,345,346,347,352,354,362,363],[0]),([0,1,2,3,4,5,8,42],[0,1,7,14,22,91,92,329,331,335,336,337,338,368,369,370,371,372,373,374,375,376,377,378],[0]),([0,1,2,3,4,5,9,15],[0,2,4,6,7,9,14,22,23,24,25,28,29,52,57,384,385,386,387,388,389,390],[0]),([0,1,2,3,4,5,9,17],[0,2,4,6,7,9,14,22,23,25,28,29,46,52,54,55,56,57,58,59,391],[0]),([0,1,3,4,5,9,23],[0,1,2,6,9,14,22,110,199,361,392,393,394,395,396],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_3 = true := by decide +kernel
def v0Block9_4 : List NodeSpec := [([0,1,2,3,4,5,9,26],[0,1,2,6,9,12,14,17,22,23,24,25,28,29,52,57,199,334,397,398,399,400,401,402,403,404,405,406,407],[0]),([0,1,2,3,4,5,9,27],[0,1,2,9,12,14,22,23,25,28,29,52,57,199,334,416,417,418,419,420,422,423,424,433,434],[0]),([0,1,2,3,4,5,9,28],[0,1,2,6,14,17,22,23,24,25,28,29,45,52,57,199,440,441,442,443,444,445,446,447,448,449],[0]),([0,1,2,3,4,5,9,29],[0,1,2,9,12,14,22,23,24,25,28,29,52,57,199,334,450,451,452,453,454,455,456,457,458,459],[0]),([0,1,2,3,4,5,9,30],[0,1,2,6,7,9,14,22,23,24,25,29,91,92,199,334,466,467,468,469,475,480,481,482,483],[0]),([0,1,2,3,4,5,9,31],[0,1,2,6,7,14,17,22,23,24,25,28,29,67,91,92,199,334,361,488,489,490,491,492,493,498,499,500,501],[0]),([0,1,2,3,4,5,33],[0,1,2,6,9,10,14,15,16,17,19,21,22,52,57,91,92,110,138,199,334,511],[0]),([0,1,2,3,4,5,9,52],[0,2,6,7,14,22,23,25,29,52,57,67,72,91,92,108,109,138,277,279,280,282,334,396,512,517],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_4 = true := by decide +kernel
def v0Block9_5 : List NodeSpec := [([0,1,2,3,4,5,9,53],[0,2,6,7,14,22,23,24,25,29,52,57,67,91,92,334,396,405,524,525,526,527,528,529,530,531],[0]),([0,1,2,3,4,5,10,26],[0,1,14,17,22,52,57,361,397,398,400,404,406,407,537,538,539,540,544,545,547,548,549],[0]),([0,1,2,3,4,5,10,27],[0,1,14,22,52,57,77,416,417,418,423,433,434,537,544,545,548,549,554,555],[0]),([0,1,2,3,4,5,10,28],[0,1,14,17,22,45,52,57,440,441,443,447,448,449,537,539,540,544,545,548,549,560],[0]),([0,1,2,3,4,5,10,29],[0,1,14,22,52,57,77,450,451,452,456,458,459,537,539,544,545,548,549,555,561],[0]),([0,1,2,3,4,5,103],[0,1,4,7,17,19,22,52,57,77,91,92,215,218],[0]),([0,1,2,3,4,5,11,15],[0,4,9,14,22,32,34,40,41,42,43,44,52,57,384,386,387,388,389,390,564],[0]),([0,1,2,3,4,5,11,17],[0,4,7,9,14,22,32,34,40,42,43,44,46,52,55,56,57,58,59,565],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_5 = true := by decide +kernel
def v0Block9_6 : List NodeSpec := [([0,1,2,3,4,5,11,24],[0,1,4,14,17,19,22,32,34,40,41,42,43,44,60,110,396,566,567,568,569,570,574,575,576,577,578,585],[0]),([0,1,2,3,4,5,11,25],[0,1,4,14,19,22,32,34,40,41,42,43,44,110,342,586,587,588,591,593,594,595],[0]),([0,1,2,3,4,5,11,26],[0,1,9,12,14,17,22,32,34,40,41,42,43,44,52,57,397,398,400,402,403,404,406,407,569,570,585,601,605,614],[0]),([0,1,2,3,4,5,11,27],[0,1,12,14,22,32,40,42,43,44,52,57,342,416,417,418,420,422,423,432,433,434,569,615],[0]),([0,1,2,3,4,5,11,28],[0,1,14,17,22,32,34,40,41,42,43,44,45,52,57,396,440,441,443,445,446,447,448,449,569,621],[0]),([0,1,2,3,4,5,11,29],[0,1,12,14,22,32,40,41,42,43,44,52,57,342,432,450,451,452,454,455,456,458,459,569,631],[0]),([0,1,2,3,4,5,11,30],[0,1,7,14,22,32,34,40,41,42,44,91,92,342,432,466,467,468,475,480,482,483,569,638],[0]),([0,1,2,3,4,5,11,31],[0,1,7,14,17,22,32,34,40,41,42,43,44,67,91,92,361,488,489,491,493,498,500,501,569,643,644],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_6 = true := by decide +kernel
def v0Block9_7 : List NodeSpec := [([0,1,2,3,4,5,56],[0,1,9,14,17,19,22,32,34,35,37,38,39,52,57,91,92,138,342,396,569,665],[0]),([0,1,2,3,4,5,11,45],[0,4,14,19,22,32,34,40,41,42,43,44,52,57,110,293,569,585,671,672,673,674,675,676,677],[0]),([0,1,2,3,4,5,11,46],[0,4,14,19,22,32,40,42,43,44,52,57,110,138,256,257,258,259,260,261,262,263,569,570,644],[0]),([0,1,2,3,4,5,11,48],[0,4,14,19,22,32,40,41,42,44,91,92,110,131,132,133,396,569,570,685,686,687,688,689],[0]),([0,1,2,3,4,5,59],[0,1,4,14,19,22,40,52,57,76,91,92,569,570,585,624,628,646],[0]),([0,1,2,3,4,5,11,52],[0,7,14,22,32,34,40,42,44,52,57,67,72,91,92,108,138,277,279,280,282,396,695],[0]),([0,1,2,3,4,5,11,53],[0,7,14,22,32,34,40,41,42,44,52,57,67,91,92,396,524,525,527,529,530,531,570,605,702],[0]),([0,1,2,3,4,5,12,26],[0,1,14,17,22,52,57,361,397,398,400,403,404,406,407,708,709,710,711,712,713,714,715,716],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_7 = true := by decide +kernel
def v0Block9_8 : List NodeSpec := [([0,1,2,3,4,5,12,27],[0,1,14,22,52,57,77,416,417,418,422,423,433,434,708,711,712,715,716,721,722],[0]),([0,1,2,3,4,5,12,28],[0,1,14,17,22,45,52,57,440,441,443,446,447,448,449,708,710,711,712,713,715,716,726],[0]),([0,1,2,3,4,5,12,29],[0,1,14,22,52,57,77,450,451,452,455,456,458,459,708,710,711,712,715,716,722,727],[0]),([0,1,2,3,4,5,106],[0,1,3,4,7,14,17,19,52,57,77,91,92,236,239],[0]),([0,1,2,4,5,13,24],[0,1,4,19,60,110,263,396,566,574,575,644,689,731,732,733],[0]),([0,1,2,3,4,5,13,28],[0,1,4,19,45,52,57,60,396,440,441,442,443,445,446,447,448,449,731,732,733,734,735,736,737,738,739],[0]),([0,1,2,3,4,5,13,31],[0,1,4,7,12,19,60,67,91,92,488,489,490,491,493,498,500,501,644,689,731,732,733,734,736,737,738,739],[0]),([0,1,2,3,4,5,13,38],[0,4,12,14,19,22,52,57,110,115,116,117,119,125,135,136,138,139,148,553,644,731,733,734,737,739],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_8 = true := by decide +kernel
def v0Block9_9 : List NodeSpec := [([0,1,2,3,4,5,13,41],[0,4,7,12,14,19,22,67,91,92,110,343,344,345,352,354,362,363,396,731,734,736,737,739,768],[0]),([0,1,2,3,4,5,13,52],[0,4,7,12,19,52,57,67,72,91,92,108,109,263,277,279,280,281,282,396,731,734,737,738,739],[0]),([0,1,2,3,4,5,14,28],[0,1,19,45,52,57,60,440,441,442,445,446,447,448,449,781,782,783,784,785,786,787,788],[0]),([0,1,2,3,4,5,93],[0,4,7,14,17,19,20,22,52,57,60,77,91,92,111,138,143,144],[0]),([0,1,2,3,4,5,14,38],[0,14,19,22,52,57,110,115,116,119,125,135,138,139,148,334,361,781,783,785,787,788],[0]),([0,1,2,3,4,5,15,41],[0,7,14,22,52,57,67,91,92,343,344,345,347,354,362,363,384,387,388,389,396,605,768,780,791],[0]),([0,1,2,3,4,5,15,42],[0,7,14,22,52,57,67,91,92,368,369,370,372,375,377,378,384,386,387,388,389,396,780,799,800,801],[0]),([0,1,2,3,4,5,77],[0,1,4,7,14,17,19,22,45,52,77,91,92,309],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_9 = true := by decide +kernel
def v0Block9_10 : List NodeSpec := [([0,1,2,3,5,17,26],[0,1,9,45,46,52,57,263,396,397,400,402,808,809],[0]),([0,1,2,3,4,5,17,31],[0,1,7,45,46,52,54,55,56,57,58,59,67,91,92,488,489,491,493,498,500,501,809,810],[0,1]),([0,1,2,3,4,5,60],[0,1,9,14,17,19,22,45,46,48,50,51,52,53,57,91,92,396,809,832],[0,1]),([0,1,2,3,4,5,17,35],[0,4,14,19,22,46,52,54,55,56,57,58,59,61,62,68,69,70,71,76,80,138,254,263,809],[0]),([0,1,2,3,4,5,17,36],[0,4,14,19,22,46,52,55,56,57,58,59,101,102,104,105,106,107,110,112,263,809,812],[0]),([0,1,2,3,4,5,17,41],[0,7,14,22,46,52,55,56,57,59,67,91,92,138,343,344,345,347,354,362,363,396,849],[0]),([0,1,2,3,4,5,17,42],[0,7,14,22,46,52,54,55,56,57,59,67,91,92,138,368,369,370,372,375,377,378,396,517,812,858],[0]),([0,1,2,3,4,5,17,48],[0,4,19,46,52,54,55,56,57,59,91,92,131,132,133,263,396,685,687,688,689,809,812,866],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_10 = true := by decide +kernel
def v0Block9_11 : List NodeSpec := [([0,1,2,3,4,5,63],[0,1,4,14,19,22,52,56,57,91,92,263,293,809,812,815,816,821,822],[0,1]),([0,1,2,3,4,5,19,26],[0,1,12,17,52,57,91,92,397,398,400,402,403,404,406,407,874,875,876,877,878,879,880,881,882,883,884],[0,1]),([0,1,2,3,4,5,19,27],[0,1,9,12,52,57,91,92,416,417,418,420,422,423,433,434,874,876,880,881,882,883,892,905],[0]),([0,1,2,3,4,5,19,28],[0,1,17,45,52,57,91,92,440,441,443,445,446,447,448,449,735,874,875,876,879,880,881,882,883,910],[0]),([0,1,2,3,4,5,19,29],[0,1,9,12,52,57,91,92,450,451,452,454,455,456,458,459,874,876,879,880,881,882,883,914,915],[0]),([0,1,2,3,4,5,154],[0,1,7,9,14,17,19,22,52,57,91,92,138,488,491,689,740,897,899,921],[0,1]),([0,1,2,3,4,5,19,37],[0,12,14,22,52,57,91,92,874,875,876,879,880,882,883,922,923,924,925,926,927,928,930,931],[0]),([0,1,2,3,4,5,19,38],[0,12,14,22,52,57,91,92,115,116,117,119,135,136,138,139,148,644,758,874,875,876,880,883,901,941],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_11 = true := by decide +kernel
def v0Block9_12 : List NodeSpec := [([0,1,2,3,4,5,19,39],[0,12,14,22,52,57,91,92,138,169,170,171,173,175,178,179,614,644,874,875,876,880,882,883,923,956,964,965],[0]),([0,1,2,3,4,5,19,40],[0,12,14,22,52,57,91,92,254,874,875,876,877,879,880,882,883,901,972,973,974,975,976,977,979,980],[0]),([0,1,2,3,4,5,20,27],[0,1,52,57,77,91,92,416,417,418,422,423,433,987,988,989,990,991,992,1003],[0,1]),([0,1,2,3,4,5,20,28],[0,1,17,45,52,57,91,92,440,441,443,446,447,448,987,989,990,991,992,1006,1007,1008],[0]),([0,1,2,3,4,5,20,29],[0,1,52,57,77,91,92,450,451,452,455,456,458,987,989,990,991,992,1003,1008,1012],[0]),([0,1,2,3,4,5,181],[0,1,4,14,17,19,22,52,57,77,92,138,989,1007,1020],[0,1]),([0,1,2,3,4,5,20,37],[0,14,22,52,57,67,73,91,92,585,922,924,926,928,931,987,989,990,991,992,1007,1008,1021,1023],[0]),([0,1,2,3,4,5,20,38],[0,14,22,52,57,91,92,115,116,117,135,138,139,334,361,987,989,990,992,1027],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_12 = true := by decide +kernel
def v0Block9_13 : List NodeSpec := [([0,1,2,3,4,5,20,39],[0,14,22,52,57,91,92,138,169,170,171,175,179,361,780,987,989,990,991,992,1023,1035],[0]),([0,1,2,3,4,5,20,40],[0,14,22,52,57,73,91,92,334,972,973,975,977,980,987,989,990,991,992,1007,1008,1040,1042],[0]),([0,1,2,4,5,182],[0,4,92,987],[0,1]),([0,1,2,3,4,5,21,28],[0,1,45,52,57,91,92,440,441,443,445,446,447,448,449,1046,1047,1048,1049,1050,1051,1052,1053,1054],[0]),([0,1,2,3,4,5,21,29],[0,1,7,12,52,57,91,92,450,451,452,454,455,456,458,459,1046,1048,1050,1051,1052,1053,1054,1056],[0]),([0,1,2,3,4,5,21,35],[0,4,7,14,19,22,61,62,68,69,70,71,80,91,92,1046,1048,1050,1051,1052,1053,1054,1057],[0]),([0,1,2,3,4,5,21,36],[0,4,14,19,22,91,92,101,102,104,105,106,107,110,112,1046,1048,1050,1051,1052,1054,1055,1057],[0]),([0,1,2,3,4,5,21,37],[0,7,12,14,22,52,57,91,92,922,924,926,927,928,931,1046,1047,1048,1050,1052,1053,1054,1055,1068,1069],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_13 = true := by decide +kernel
def v0Block9_14 : List NodeSpec := [([0,1,2,3,4,5,21,38],[0,7,12,14,22,52,57,91,92,115,116,117,119,135,139,148,644,1046,1047,1048,1050,1054,1070],[0]),([0,1,2,3,4,5,21,39],[0,7,12,14,22,52,57,91,92,169,170,171,173,175,178,179,1046,1047,1048,1050,1053,1054,1055,1071],[0]),([0,1,2,3,4,5,21,40],[0,7,12,14,22,52,57,91,92,972,973,975,976,977,980,1046,1047,1048,1050,1052,1053,1054,1057,1073,1074],[0]),([0,1,2,3,4,5,21,45],[0,4,7,19,52,57,91,92,671,672,673,674,676,677,1046,1047,1048,1050,1051,1052,1053,1054,1055,1075],[0]),([0,1,2,3,4,5,21,46],[0,4,19,52,57,91,92,256,257,258,259,260,261,262,263,644,1046,1048,1050,1051,1053,1054,1055,1057],[0]),([0,1,2,3,4,5,22,29],[0,1,52,57,77,91,92,450,451,452,455,456,458,459,1076,1077,1078,1079,1080,1081,1082,1083],[0]),([0,1,2,3,4,5,195],[0,1,4,14,17,19,22,52,57,77,91,138,1078,1087,1088,1089],[0]),([0,1,2,3,4,5,22,37],[0,14,22,52,57,67,73,91,92,585,922,924,926,927,928,931,1076,1078,1079,1080,1081,1082,1088,1090,1091],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_14 = true := by decide +kernel
def v0Block9_15 : List NodeSpec := [([0,1,2,3,4,5,22,38],[0,14,22,52,57,91,92,115,116,117,135,138,139,148,334,361,758,1076,1078,1079,1081,1096],[0]),([0,1,2,3,4,5,22,39],[0,14,22,52,57,91,92,138,169,170,171,175,178,179,361,780,1076,1078,1079,1081,1082,1091,1102],[0]),([0,1,2,3,4,5,22,40],[0,14,22,52,57,73,91,92,334,972,973,975,976,977,980,1076,1078,1079,1080,1081,1082,1088,1107,1108],[0]),([0,1,2,3,4,5,64],[0,1,4,9,12,14,19,22,52,57,61,67,80,91,92,585,1113,1114,1115,1116],[0,1]),([0,1,2,3,4,5,35,52],[14,19,22,52,57,61,62,67,68,70,72,76,91,92,108,138,254,263,277,279,280,281,282],[0,1]),([0,1,2,3,4,5,36,52],[14,19,22,52,57,91,92,101,102,104,106,108,109,110,263,277,279,280,281,282],[0,1]),([0,1,2,3,4,5,138],[0,1,12,14,19,22,42,45,52,55,57,67,91,92,110,1126,1127,1128],[0]),([0,1,2,3,4,5,82],[0,1,12,19,22,52,67,91,92,115,117,119,123,334,432,757],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_15 = true := by decide +kernel
def v0Block9_16 : List NodeSpec := [([0,1,2,3,4,5,87],[0,1,17,19,22,45,52,91,92,116,125,342,361,553,948],[0,1]),([0,1,2,3,4,5,38,47],[14,19,22,52,57,91,92,110,115,116,117,119,125,135,138,139,148,654,901,1145,1146,1147,1148,1152],[0]),([0,1,2,3,4,5,38,48],[14,19,22,52,57,67,91,92,110,115,116,117,125,131,132,133,135,136,139,687,689],[0]),([0,1,2,3,4,5,91],[0,1,19,22,52,76,91,92,117,125,136,139,758],[0,1]),([0,1,2,3,4,5,97],[0,1,12,14,19,22,52,67,91,92,110,169,171,173,780,1169,1170,1171],[0]),([0,1,2,3,4,5,98],[0,1,14,17,19,22,45,52,91,92,110,170,174,361,894,960,961],[0]),([0,1,2,3,4,5,120],[0,1,12,14,19,22,25,45,54,57,91,92,263,334,1179,1180,1181],[0]),([0,1,2,3,4,5,147],[0,1,4,12,14,19,22,45,52,57,67,91,92,671,822,1075,1182,1183,1184,1185],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_16 = true := by decide +kernel
def v0Block9_17 : List NodeSpec := [([0,1,2,3,4,5,66],[0,1,7,12,14,19,22,52,92,277,282,283,432,644,774,780],[0]),([0,1,2,3,4,5,67],[0,1,14,19,22,52,92,109,277,280,281,293,517],[0,1]),([0,1,2,3,4,5,132],[0,1,7,12,14,19,22,45,52,57,92,263,524,527,822,1201,1202],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_17 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2 ++ v0Block9_3 ++ v0Block9_4 ++ v0Block9_5 ++ v0Block9_6 ++ v0Block9_7 ++ v0Block9_8 ++ v0Block9_9 ++ v0Block9_10 ++ v0Block9_11 ++ v0Block9_12 ++ v0Block9_13 ++ v0Block9_14 ++ v0Block9_15 ++ v0Block9_16 ++ v0Block9_17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩,v0Test9_3⟩,v0Test9_4⟩,v0Test9_5⟩,v0Test9_6⟩,v0Test9_7⟩,v0Test9_8⟩,v0Test9_9⟩,v0Test9_10⟩,v0Test9_11⟩,v0Test9_12⟩,v0Test9_13⟩,v0Test9_14⟩,v0Test9_15⟩,v0Test9_16⟩,v0Test9_17⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,4,7,14,19,20,22,45,52,57,60,91,92],[0,1]),([0,1,2,3,4,5,7],[0,1,4,7,14,19,22,45,52,57,91,92,324],[0,1]),([0,1,2,3,4,5,8],[0,1,4,7,14,19,22,45,52,57,60,91,92,335],[0]),([0,1,2,3,4,5,9],[0,1,4,7,14,19,22,23,52,57,91,92,110],[0]),([0,1,2,3,4,5,10],[0,1,4,7,19,22,52,57,91,92,537],[0]),([0,1,2,3,4,5,11],[0,1,4,7,14,19,22,40,52,57,91,92],[0,1]),([0,1,2,3,4,5,12],[0,1,4,7,14,19,22,52,57,91,92,708],[0]),([0,1,2,3,4,5,13],[0,1,4,7,14,19,22,52,57,60,91,92,110,263,689],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_0 = true := by decide +kernel
def v0Block10_1 : List NodeSpec := [([0,1,2,3,4,5,14],[0,1,7,14,19,22,52,57,60,91,92,110,263],[0,1]),([0,1,2,3,4,5,15],[0,1,4,7,14,19,22,45,52,57,91,92,263,388],[0]),([0,1,2,3,4,5,16],[0,1,4,7,14,19,22,45,52,91,92,807],[0,1]),([0,1,2,3,4,5,17],[0,1,4,7,14,19,22,45,52,56,57,91,92],[0,1]),([0,1,2,3,4,5,18],[0,1,4,7,14,19,22,45,52,57,91,92,873],[0]),([0,1,2,3,4,5,19],[0,1,4,7,14,19,22,52,57,91,92,689,874],[0,1]),([0,1,2,3,4,5,20],[0,1,4,14,19,22,52,57,92,987],[0,1]),([0,1,2,3,4,5,21],[0,1,4,7,14,19,22,52,57,91,92,1046],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_1 = true := by decide +kernel
def v0Block10_2 : List NodeSpec := [([0,1,2,3,4,5,22],[0,1,4,14,19,22,52,57,91,92,1076],[0,1]),([0,1,2,3,4,5,35],[0,1,4,14,19,22,52,57,60,91,92,263,689],[0,1]),([0,1,2,3,4,5,36],[0,1,4,19,22,52,57,60,91,92,110,263,689],[0,1]),([0,1,2,3,4,5,37],[0,1,14,19,22,45,52,57,91,92,110,931],[0]),([0,1,2,3,4,5,38],[0,1,19,22,45,52,91,92,139],[0,1]),([0,1,2,3,4,5,39],[0,1,14,19,22,45,52,91,92,110,175],[0,1]),([0,1,2,3,4,5,40],[0,1,14,19,22,45,52,57,91,92,263,980],[0]),([0,1,2,3,4,5,45],[0,1,4,14,19,22,45,52,57,60,91,92,110,689],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_2 = true := by decide +kernel
def v0Block10_3 : List NodeSpec := [([0,1,2,3,4,5,46],[0,1,4,14,19,22,52,60,91,92,110,263,689],[0,1]),([0,1,2,3,4,5,51],[0,1,7,14,19,22,45,52,57,91,92,263,1186],[0]),([0,1,2,3,4,5,52],[0,1,7,14,19,22,45,52,92,280],[0,1]),([0,1,2,3,4,5,53],[0,1,7,14,19,22,45,52,57,92,263,531],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_3 = true := by decide +kernel
def v0Nodes10 : List NodeSpec := v0Block10_0 ++ v0Block10_1 ++ v0Block10_2 ++ v0Block10_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Nodes10 = true := by
  unfold v0Nodes10 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test10_0,v0Test10_1⟩,v0Test10_2⟩,v0Test10_3⟩
def v0Bucket10 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 10 xs.toFinset) v0Bucket10 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket9Ok v0Check10
def v0Block11_0 : List NodeSpec := [([0,1,2,3,4,5],[19],[0,1])]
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
lemma v0Bound : Lower v0R v0G 12 := lower_of_forestBT (essPairs := [(VAR 0,14,15),(VAR 1,13,15),(VAR 2,11,15),(VAR 3,7,15),(VAR 4,6,22),(VAR 5,5,37)]) (by decide +kernel) v0Bucket11Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (17213013553607376896 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [1,4]⟩, ⟨.and, [0,5]⟩, ⟨.or, [6,7]⟩, ⟨.and, [1,5]⟩, ⟨.or, [1,4]⟩, ⟨.and, [2,8]⟩, ⟨.and, [0,10]⟩, ⟨.or, [9,12]⟩, ⟨.and, [3,13]⟩, ⟨.or, [11,14]⟩, ⟨.or, [2,8]⟩, ⟨.and, [15,16]⟩], 17⟩
theorem upper : HasCircuitSize 6 fn 12 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 12 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 12 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  exact cnt.trans (List.countP_le_length.trans sz)
end GraphWideHeader
end PEqualNP.Outside.V_meta_79774__k12_aux
theorem PEqualNP.Outside.V_meta_79774__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553607376896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553607376896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := ⟨PEqualNP.Outside.V_meta_79774__k12_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_79774__k12_aux.GraphWideHeader.lower⟩
