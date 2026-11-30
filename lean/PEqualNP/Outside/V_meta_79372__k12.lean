import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79372__k12_aux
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
def v2R : List Nat := varsOf 15
def v2G : Nat := 0xc880c880c880c880c880c880c880c880c880c880c880c880c880c880c880c880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,5,7)]) (by decide +kernel) v1Bound
def v3R : List Nat := varsOf 29
def v3G : Nat := 0xfaf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0faf0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,4,20)]) (by decide +kernel) v1Bound
def v4R : List Nat := varsOf 31
def v4G : Nat := 0xc8c0c880c8c0c880c8c0c880c8c0c880c8c0c880c8c0c880c8c0c880c8c0c880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 6 := lift_of (z := 16) (o := 2) (essPairs := [(VAR 1,5,7),(VAR 4,6,22)]) (by decide +kernel) v1Bound
def v5R : List Nat := varsOf 42
def v5G : Nat := 0xffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00
def v5Pos : List Nat := [34,40,10,10,40,34]
def v5Neg : List Nat := [32,32,2,8,8,2]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(3,5),(1,3)],[(3,5),(1,5)]]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v6R : List Nat := varsOf 43
def v6G : Nat := 0xaa88aa8888008800aa88aa8888008800aa88aa8888008800aa88aa8888008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v5Bound
def v7R : List Nat := varsOf 43
def v7G : Nat := 0xff88ff88cc88cc88ff88ff88cc88cc88ff88ff88cc88cc88ff88ff88cc88cc88
def v7Pos : List Nat := [10,3,3,41,10,35,35]
def v7Neg : List Nat := [8,1,2,33,2,34,33]
def v7Mask : Nat := fullMask 7
def v7Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,110,74),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,119,52),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,25,1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,104,104)]
def v7Steps : List (Nat × Nat × Nat) := []
def v7W : BT Decor := buildWiresBT 2 v7Base v7Steps
def v7AutoList : List (List (Nat × Nat)) := [[],[(1,3),(0,5)]]
def v7Autos : BT (List (Nat × Nat)) := btOfList 1 v7AutoList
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
def v7Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v7Bound : Lower v7R v7G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,2,10),(VAR 5,8,40)]) (by decide +kernel) v7Bucket3Ok (by decide +kernel)
def v8R : List Nat := varsOf 45
def v8G : Nat := 0xfaaafaaafaa0faa0faaafaaafaa0faa0faaafaaafaa0faa0faaafaaafaa0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) v1Bound
def v9R : List Nat := varsOf 46
def v9G : Nat := 0xffccffccccc0ccc0ffccffccccc0ccc0ffccffccccc0ccc0ffccffccccc0ccc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,2,6)]) (by decide +kernel) v5Bound
def v11R : List Nat := varsOf 15
def v11G : Nat := 0xfa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88
def v11Pos : List Nat := [9,3,3,7,7,14,9]
def v11Neg : List Nat := [8,1,2,6,5,6,1]
def v11Mask : Nat := fullMask 7
def v11Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,95,82),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,62,44),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,56,56),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,97,1)]
def v11Steps : List (Nat × Nat × Nat) := []
def v11W : BT Decor := buildWiresBT 2 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[],[(1,2),(0,3)]]
def v11Autos : BT (List (Nat × Nat)) := btOfList 1 v11AutoList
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
def v11Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v11Bound : Lower v11R v11G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,8,12),(VAR 3,1,9)]) (by decide +kernel) v11Bucket3Ok (by decide +kernel)
def v10R : List Nat := varsOf 47
def v10G : Nat := 0xfa88fa88c880c880fa88fa88c880c880fa88fa88c880c880fa88fa88c880c880
def v10Pos : List Nat := [14,41,14,14,7,14,44,44,35,41,7,35,7,11,44,11,11,7,41,35,11,35,45,39,35,41,41,14,45,46,14]
def v10Neg : List Nat := [12,40,13,10,3,6,40,36,3,9,5,42,6,3,12,10,9,13,33,34,2,33,37,38,2,1,37,2,13,42,42]
def v10Mask : Nat := fullMask 31
def v10Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x17ffbf12,0x16672714),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x69bbbd3d,0x6998b938),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x78c254fd,0x14c254a5),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7e55e2ef,0x7003ca4f),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x37ec4bc2,0x64ec08c2)]
def v10Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,3),(0,1,6),(2,1,6),(1,2,3),(3,2,3),(1,2,4),(1,2,6),(1,3,5),(2,3,5),(3,3,5),(2,0,3),(2,0,4),(2,1,15),(1,3,17),(2,3,17),(0,1,9),(2,1,10),(0,3,11),(3,3,11)]
def v10W : BT Decor := buildWiresBT 5 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(2,5),(0,1)]]
def v10Autos : BT (List (Nat × Nat)) := btOfList 1 v10AutoList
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
def v10SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 2,5),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4),some (subcubeFast 4 0,5),some (subcubeFast 4 1,4),some (subcubeFast 32 0,5),some (subcubeFast 32 2,4)]
def v10Slices : BT (Option (Nat × Nat)) := btOfList 3 v10SliceList
def v10Specs : List PoolSpec := [(0,[]),(1,[]),(5,[]),(6,[(0,0,1)]),(4,[(0,0,1)]),(7,[]),(4,[]),(2,[]),(3,[]),(6,[]),(4,[(0,0,3)]),(0,[(1,2,6)]),(4,[(2,0,3)]),(1,[(2,0,4)]),(4,[(2,0,4)]),(0,[(1,2,3)]),(0,[(1,2,4)]),(1,[(1,2,4)])]
def v10Pools : BT (Option BoundPool) := buildPoolsBT 5 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice7 : Slice v10R v10G (subcubeFast 32 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice6 : Slice v10R v10G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice5 : Slice v10R v10G (subcubeFast 4 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice4 : Slice v10R v10G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice3 : Slice v10R v10G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice2 : Slice v10R v10G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice1 : Slice v10R v10G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice0 : Slice v10R v10G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v10Slice0) (forall_cons (fun _ h => by cases h; exact v10Slice1) (forall_cons (fun _ h => by cases h; exact v10Slice2) (forall_cons (fun _ h => by cases h; exact v10Slice3) (forall_cons (fun _ h => by cases h; exact v10Slice4) (forall_cons (fun _ h => by cases h; exact v10Slice5) (forall_cons (fun _ h => by cases h; exact v10Slice6) (forall_cons (fun _ h => by cases h; exact v10Slice7) (fun _ h => (List.not_mem_nil h).elim)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (4 - 1) xs.toFinset) v10Empty := trivial
def v10Block4_0 : List NodeSpec := [([1,3,4,5,12],[],[0]),([1,3,4,12,16],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test4_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 4 v10Block4_0 = true := by decide +kernel
def v10Nodes4 : List NodeSpec := v10Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check4 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 4 v10Nodes4 = true := v10Test4_0
def v10Bucket4 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 4 xs.toFinset) v10Bucket4 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10EmptyOk v10Check4
def v10Block5_0 : List NodeSpec := [([1,2,3,4,5,6],[1],[0]),([0,1,2,3,4,7],[6,7,8,9],[0]),([0,1,2,3,4,13],[0,1,6,7,8,9],[0]),([0,1,2,3,4,14],[],[0]),([0,1,2,3,4,15],[],[0]),([1,2,3,4,6,16],[0],[0]),([0,1,2,3,4,8],[],[0]),([0,1,3,4,12],[10,11],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test5_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket4 5 v10Block5_0 = true := by decide +kernel
def v10Block5_1 : List NodeSpec := [([0,1,3,4,6,12],[6],[0]),([0,1,2,3,4,18],[8,9],[0]),([0,1,2,3,4,19],[0,6,7],[0]),([0,1,2,3,4,20],[],[0]),([0,1,2,3,4,21],[8,9],[0]),([0,1,2,3,4,22],[],[0]),([0,1,2,3,4,23],[],[0]),([0,1,2,3,4,24],[6,9],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test5_1 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket4 5 v10Block5_1 = true := by decide +kernel
def v10Nodes5 : List NodeSpec := v10Block5_0 ++ v10Block5_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check5 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket4 5 v10Nodes5 = true := by
  unfold v10Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v10Test5_0,v10Test5_1⟩
def v10Bucket5 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 5 xs.toFinset) v10Bucket5 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10Bucket4Ok v10Check5
def v10Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9],[0,1]),([0,1,2,3,4,6],[0,1,2,6,7,8,9,10],[0]),([0,1,2,3,4,16],[0,1,2,6,7,8,9,12],[0]),([0,1,2,3,4,17],[0,1,5,6,7,8,9,13,14],[0]),([0,1,2,3,4,9],[0,1,2,6,7,8,9,15],[0]),([0,1,2,3,4,10],[0,1,2,6,7,8,9],[0]),([0,1,2,3,4,11],[0,1,2,5,6,7,8,9,16,17],[0])]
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
def v10Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,5,6,9],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test7_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket6 7 v10Block7_0 = true := by decide +kernel
def v10Nodes7 : List NodeSpec := v10Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check7 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Bucket6 7 v10Nodes7 = true := v10Test7_0
def v10Bucket7 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 7 xs.toFinset) v10Bucket7 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10Bucket6Ok v10Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 8 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 5,3,35)]) (by decide +kernel) v10Bucket7Ok (by decide +kernel)
def v12R : List Nat := varsOf 38
def v12G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v12Pos : List Nat := [34,36,6,6,36,34]
def v12Neg : List Nat := [32,32,2,4,4,2]
def v12Mask : Nat := fullMask 6
def v12Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v12Steps : List (Nat × Nat × Nat) := []
def v12W : BT Decor := buildWiresBT 2 v12Base v12Steps
def v12AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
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
lemma v12Bound : Lower v12R v12G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v12Bucket3Ok (by decide +kernel)
def v13R : List Nat := varsOf 54
def v13G : Nat := 0xfcfc0000c0c00000fcfc0000c0c00000fcfc0000c0c00000fcfc0000c0c00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,6,22)]) (by decide +kernel) v12Bound
def v14R : List Nat := varsOf 23
def v14G : Nat := 0xfcfc8888fcfc8888fcfc8888fcfc8888fcfc8888fcfc8888fcfc8888fcfc8888
def v14Pos : List Nat := [18,3,3,7,21,18,7]
def v14Neg : List Nat := [16,1,2,6,5,2,5]
def v14Mask : Nat := fullMask 7
def v14Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,94,82),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,111,44),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,88,88),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,49,1)]
def v14Steps : List (Nat × Nat × Nat) := []
def v14W : BT Decor := buildWiresBT 2 v14Base v14Steps
def v14AutoList : List (List (Nat × Nat)) := [[],[(1,4),(0,2)]]
def v14Autos : BT (List (Nat × Nat)) := btOfList 1 v14AutoList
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
def v14Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v14Bound : Lower v14R v14G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,16,20),(VAR 4,2,18)]) (by decide +kernel) v14Bucket3Ok (by decide +kernel)
def v15R : List Nat := varsOf 51
def v15G : Nat := 0xffff8888cccc8888ffff8888cccc8888ffff8888cccc8888ffff8888cccc8888
def v15Pos : List Nat := [18,3,3,49,18,35,35]
def v15Neg : List Nat := [16,1,2,33,2,34,33]
def v15Mask : Nat := fullMask 7
def v15Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,110,74),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,119,52),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,25,1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,104,104)]
def v15Steps : List (Nat × Nat × Nat) := []
def v15W : BT Decor := buildWiresBT 2 v15Base v15Steps
def v15AutoList : List (List (Nat × Nat)) := [[],[(1,4),(0,5)]]
def v15Autos : BT (List (Nat × Nat)) := btOfList 1 v15AutoList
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
def v15Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v15Bound : Lower v15R v15G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,2,18),(VAR 5,16,48)]) (by decide +kernel) v15Bucket3Ok (by decide +kernel)
def v16R : List Nat := varsOf 54
def v16G : Nat := 0xfcfcccccc0c0c0c0fcfcccccc0c0c0c0fcfcccccc0c0c0c0fcfcccccc0c0c0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,36,52)]) (by decide +kernel) v12Bound
def v17R : List Nat := varsOf 55
def v17G : Nat := 0xfcfc8888c0c08080fcfc8888c0c08080fcfc8888c0c08080fcfc8888c0c08080
def v17Pos : List Nat := [22,7,7,22,35,7,22,53,50,35,35,52,50,35,52,50,7,39,39]
def v17Neg : List Nat := [20,5,6,18,34,3,6,37,18,3,33,48,48,37,20,34,1,38,37]
def v17Mask : Nat := fullMask 19
def v17Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x726b6,0x526a2),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7b77f,0x2837c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x748ef,0x660c7),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xd9c9,0x5909),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x6ff90,0x6bc90)]
def v17Steps : List (Nat × Nat × Nat) := [(0,1,2),(3,1,2),(0,2,4),(2,4,5)]
def v17W : BT Decor := buildWiresBT 4 v17Base v17Steps
def v17AutoList : List (List (Nat × Nat)) := [[],[(2,5)]]
def v17Autos : BT (List (Nat × Nat)) := btOfList 1 v17AutoList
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
def v17SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 4,4),some (subcubeFast 0 17,4),some (subcubeFast 0 32,4),some (subcubeFast 1 0,5)]
def v17Slices : BT (Option (Nat × Nat)) := btOfList 3 v17SliceList
def v17Specs : List PoolSpec := [(4,[]),(0,[]),(3,[]),(1,[]),(2,[])]
def v17Pools : BT (Option BoundPool) := buildPoolsBT 3 v17W v17R v17Slices v17Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice4 : Slice v17R v17G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice3 : Slice v17R v17G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice2 : Slice v17R v17G (subcubeFast 0 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice1 : Slice v17R v17G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Slice0 : Slice v17R v17G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v17R v17G p.1 p.2) v17Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v17R v17G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v17Slice0) (forall_cons (fun _ h => by cases h; exact v17Slice1) (forall_cons (fun _ h => by cases h; exact v17Slice2) (forall_cons (fun _ h => by cases h; exact v17Slice3) (forall_cons (fun _ h => by cases h; exact v17Slice4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v17R v17G c) v17Pools := buildPoolsBT_sound v17SlicesOk
def v17Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G (4 - 1) xs.toFinset) v17Empty := trivial
def v17Block4_0 : List NodeSpec := [([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Test4_0 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 4 v17Block4_0 = true := by decide +kernel
def v17Nodes4 : List NodeSpec := v17Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Check4 : checkNodesBT v17W v17G v17Mask v17Pools v17Autos v17Empty 4 v17Nodes4 = true := v17Test4_0
def v17Bucket4 : BT (List (List Nat)) := buildBucketsBT v17W v17Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v17G 4 xs.toFinset) v17Bucket4 := buildBucketsBT_sound (by decide) v17Pairs v17WOk v17PoolsOk v17AutosOk v17EmptyOk v17Check4
def v17Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[2],[0]),([0,1,2,3,4,6],[0,1],[0]),([0,1,2,3,4,7],[3],[0])]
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
def v17Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,1])]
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
lemma v17Bound : Lower v17R v17G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,6,22),(VAR 5,3,35)]) (by decide +kernel) v17Bucket6Ok (by decide +kernel)
def v18R : List Nat := varsOf 43
def v18G : Nat := 0xffccffcc88008800ffccffcc88008800ffccffcc88008800ffccffcc88008800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v5Bound
def v19R : List Nat := varsOf 51
def v19G : Nat := 0xffffaaaa88888888ffffaaaa88888888ffffaaaa88888888ffffaaaa88888888
def v19Pos : List Nat := [33,3,3,19,19,50,33]
def v19Neg : List Nat := [32,1,2,18,17,18,1]
def v19Mask : Nat := fullMask 7
def v19Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,95,82),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,62,44),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,56,56),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,97,1)]
def v19Steps : List (Nat × Nat × Nat) := []
def v19W : BT Decor := buildWiresBT 2 v19Base v19Steps
def v19AutoList : List (List (Nat × Nat)) := [[],[(1,4),(0,5)]]
def v19Autos : BT (List (Nat × Nat)) := btOfList 1 v19AutoList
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
def v19SliceList : List (Option (Nat × Nat)) := []
def v19Slices : BT (Option (Nat × Nat)) := btOfList 1 v19SliceList
def v19Specs : List PoolSpec := []
def v19Pools : BT (Option BoundPool) := buildPoolsBT 1 v19W v19R v19Slices v19Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v19R v19G p.1 p.2) v19Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v19R v19G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v19R v19G c) v19Pools := buildPoolsBT_sound v19SlicesOk
def v19Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G (3 - 1) xs.toFinset) v19Empty := trivial
def v19Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Test3_0 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 3 v19Block3_0 = true := by decide +kernel
def v19Nodes3 : List NodeSpec := v19Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Check3 : checkNodesBT v19W v19G v19Mask v19Pools v19Autos v19Empty 3 v19Nodes3 = true := v19Test3_0
def v19Bucket3 : BT (List (List Nat)) := buildBucketsBT v19W v19Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v19G 3 xs.toFinset) v19Bucket3 := buildBucketsBT_sound (by decide) v19Pairs v19WOk v19PoolsOk v19AutosOk v19EmptyOk v19Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,32,48),(VAR 5,1,33)]) (by decide +kernel) v19Bucket3Ok (by decide +kernel)
def v20R : List Nat := varsOf 57
def v20G : Nat := 0xffffaaaaaa00aa00ffffaaaaaa00aa00ffffaaaaaa00aa00ffffaaaaaa00aa00
def v20Pos : List Nat := [33,9,9,25,25,56,33]
def v20Neg : List Nat := [32,1,8,24,17,24,1]
def v20Mask : Nat := fullMask 7
def v20Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,95,82),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,62,44),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,56,56),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,97,1)]
def v20Steps : List (Nat × Nat × Nat) := []
def v20W : BT Decor := buildWiresBT 2 v20Base v20Steps
def v20AutoList : List (List (Nat × Nat)) := [[],[(3,4),(0,5)]]
def v20Autos : BT (List (Nat × Nat)) := btOfList 1 v20AutoList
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
def v20Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v20Bound : Lower v20R v20G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,32,48),(VAR 5,1,33)]) (by decide +kernel) v20Bucket3Ok (by decide +kernel)
def v21R : List Nat := varsOf 59
def v21G : Nat := 0xffccaa8888008800ffccaa8888008800ffccaa8888008800ffccaa8888008800
def v21Pos : List Nat := [41,50,11,11,35,56,11,50,27,50,35,35,41,41,58,58,56,56,56,35]
def v21Neg : List Nat := [40,48,9,10,34,48,3,34,26,18,3,33,9,33,42,26,40,26,24,1]
def v21Mask : Nat := fullMask 20
def v21Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x83d5d,0x83c44),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8cfde,0x2c7d8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7f16d,0x7d10d),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7c3a2,0x68322),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffeb3,0x168b3)]
def v21Steps : List (Nat × Nat × Nat) := [(0,1,2),(0,1,4),(2,1,4),(2,2,6)]
def v21W : BT Decor := buildWiresBT 4 v21Base v21Steps
def v21AutoList : List (List (Nat × Nat)) := [[],[(1,3)]]
def v21Autos : BT (List (Nat × Nat)) := btOfList 1 v21AutoList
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
def v21SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,5),some (subcubeFast 0 17,4),some (subcubeFast 16 0,5)]
def v21Slices : BT (Option (Nat × Nat)) := btOfList 3 v21SliceList
def v21Specs : List PoolSpec := [(3,[]),(0,[]),(1,[]),(2,[]),(4,[])]
def v21Pools : BT (Option BoundPool) := buildPoolsBT 3 v21W v21R v21Slices v21Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice4 : Slice v21R v21G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice3 : Slice v21R v21G (subcubeFast 0 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice2 : Slice v21R v21G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice1 : Slice v21R v21G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Slice0 : Slice v21R v21G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v21R v21G p.1 p.2) v21Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v21R v21G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v21Slice0) (forall_cons (fun _ h => by cases h; exact v21Slice1) (forall_cons (fun _ h => by cases h; exact v21Slice2) (forall_cons (fun _ h => by cases h; exact v21Slice3) (forall_cons (fun _ h => by cases h; exact v21Slice4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v21R v21G c) v21Pools := buildPoolsBT_sound v21SlicesOk
def v21Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G (4 - 1) xs.toFinset) v21Empty := trivial
def v21Block4_0 : List NodeSpec := [([0,1,3,4,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Test4_0 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 4 v21Block4_0 = true := by decide +kernel
def v21Nodes4 : List NodeSpec := v21Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Check4 : checkNodesBT v21W v21G v21Mask v21Pools v21Autos v21Empty 4 v21Nodes4 = true := v21Test4_0
def v21Bucket4 : BT (List (List Nat)) := buildBucketsBT v21W v21Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G 4 xs.toFinset) v21Bucket4 := buildBucketsBT_sound (by decide) v21Pairs v21WOk v21PoolsOk v21AutosOk v21EmptyOk v21Check4
def v21Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[1],[0]),([0,1,2,3,4,6],[2],[0]),([0,1,2,3,4,7],[3,4],[0])]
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
def v21Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,1])]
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
lemma v21Bound : Lower v21R v21G 7 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,9,11),(VAR 3,3,11),(VAR 4,34,50),(VAR 5,3,35)]) (by decide +kernel) v21Bucket6Ok (by decide +kernel)
def v22R : List Nat := varsOf 28
def v22G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v22Pos : List Nat := [20,24,12,12,24,20]
def v22Neg : List Nat := [16,16,4,8,8,4]
def v22Mask : Nat := fullMask 6
def v22Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v22Steps : List (Nat × Nat × Nat) := []
def v22W : BT Decor := buildWiresBT 2 v22Base v22Steps
def v22AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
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
lemma v22Bound : Lower v22R v22G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v22Bucket3Ok (by decide +kernel)
def v23R : List Nat := varsOf 60
def v23G : Nat := 0xfff0f00000000000fff0f00000000000fff0f00000000000fff0f00000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,12,44)]) (by decide +kernel) v22Bound
def v24R : List Nat := varsOf 29
def v24G : Nat := 0xfff0fa00fff0fa00fff0fa00fff0fa00fff0fa00fff0fa00fff0fa00fff0fa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,8,9)]) (by decide +kernel) v22Bound
def v25R : List Nat := varsOf 61
def v25G : Nat := 0xfff0fa0000000000fff0fa0000000000fff0fa0000000000fff0fa0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 6 := lift_of (z := 1) (o := 32) (essPairs := [(VAR 0,40,41),(VAR 5,9,41)]) (by decide +kernel) v22Bound
def v26R : List Nat := varsOf 30
def v26G : Nat := 0xfffcf000fffcf000fffcf000fffcf000fffcf000fffcf000fffcf000fffcf000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) v22Bound
def v27R : List Nat := varsOf 46
def v27G : Nat := 0xfffcfffcc0c0c0c0fffcfffcc0c0c0c0fffcfffcc0c0c0c0fffcfffcc0c0c0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,32,40)]) (by decide +kernel) v12Bound
def v28R : List Nat := varsOf 54
def v28G : Nat := 0xfffff0f0c0c0c0c0fffff0f0c0c0c0c0fffff0f0c0c0c0c0fffff0f0c0c0c0c0
def v28Pos : List Nat := [36,6,6,22,50,36,22]
def v28Neg : List Nat := [32,2,4,20,18,4,18]
def v28Mask : Nat := fullMask 7
def v28Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,94,82),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,111,44),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,88,88),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,49,1)]
def v28Steps : List (Nat × Nat × Nat) := []
def v28W : BT Decor := buildWiresBT 2 v28Base v28Steps
def v28AutoList : List (List (Nat × Nat)) := [[],[(2,5),(1,4)]]
def v28Autos : BT (List (Nat × Nat)) := btOfList 1 v28AutoList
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
def v28Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v28Bound : Lower v28R v28G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,32,48),(VAR 5,4,36)]) (by decide +kernel) v28Bucket3Ok (by decide +kernel)
def v29R : List Nat := varsOf 60
def v29G : Nat := 0xfffff000f0f0f000fffff000f0f0f000fffff000f0f0f000fffff000f0f0f000
def v29Pos : List Nat := [20,12,12,44,56,20,44]
def v29Neg : List Nat := [16,4,8,40,40,4,36]
def v29Mask : Nat := fullMask 7
def v29Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,111,98),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,94,28),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,49,1),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,88,88)]
def v29Steps : List (Nat × Nat × Nat) := []
def v29W : BT Decor := buildWiresBT 2 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[],[(3,5),(2,4)]]
def v29Autos : BT (List (Nat × Nat)) := btOfList 1 v29AutoList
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
def v29Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v29Bound : Lower v29R v29G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,16,48)]) (by decide +kernel) v29Bucket3Ok (by decide +kernel)
def v30R : List Nat := varsOf 62
def v30G : Nat := 0xfffcf000c0c0c000fffcf000c0c0c000fffcf000c0c0c000fffcf000c0c0c000
def v30Pos : List Nat := [44,50,14,14,44,22,44,14,52,22,44,50,22,56,50,46,56,56,14,22,30,52,22,44,46,52,22,58,14,22,30,50,22,56]
def v30Neg : List Nat := [40,48,10,12,42,20,36,6,36,6,12,18,18,48,34,42,40,24,8,28,28,48,16,32,38,20,4,42,26,2,26,38,38,28]
def v30Mask : Nat := fullMask 34
def v30Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1fd5cdaae,0x1f900da94),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x177fc97fd,0x3871807e8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x25997a4dd,0x2581f841d),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3ee7b7b22,0x2527a3822),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x28ba3ed53,0x189a1e153)]
def v30Steps : List (Nat × Nat × Nat) := [(1,0,1),(3,0,1),(1,0,2),(3,0,3),(0,1,3),(3,1,3),(0,3,4),(0,3,5),(2,3,6),(0,1,7),(3,1,7),(1,1,8),(2,1,8),(1,2,9),(0,4,10),(2,4,10),(0,4,9),(2,4,9),(1,1,11),(2,1,11)]
def v30W : BT Decor := buildWiresBT 5 v30Base v30Steps
def v30AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,3)]]
def v30Autos : BT (List (Nat × Nat)) := btOfList 1 v30AutoList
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
def v30SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5),some (subcubeFast 2 0,5),some (subcubeFast 2 32,4),some (subcubeFast 8 0,5),some (subcubeFast 8 16,4)]
def v30Slices : BT (Option (Nat × Nat)) := btOfList 3 v30SliceList
def v30Specs : List PoolSpec := [(4,[]),(0,[]),(3,[(1,0,1)]),(6,[]),(1,[]),(2,[]),(5,[]),(3,[]),(3,[(1,0,2)]),(2,[(1,0,2)]),(7,[]),(6,[(3,0,3)]),(3,[(3,0,3)]),(6,[(0,1,3)]),(2,[(1,2,9)]),(6,[(3,1,3)]),(4,[(0,3,4)]),(6,[(0,3,4)])]
def v30Pools : BT (Option BoundPool) := buildPoolsBT 5 v30W v30R v30Slices v30Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice7 : Slice v30R v30G (subcubeFast 8 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice6 : Slice v30R v30G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice5 : Slice v30R v30G (subcubeFast 2 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice4 : Slice v30R v30G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice3 : Slice v30R v30G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice2 : Slice v30R v30G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice1 : Slice v30R v30G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Slice0 : Slice v30R v30G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v30R v30G p.1 p.2) v30Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v30R v30G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v30Slice0) (forall_cons (fun _ h => by cases h; exact v30Slice1) (forall_cons (fun _ h => by cases h; exact v30Slice2) (forall_cons (fun _ h => by cases h; exact v30Slice3) (forall_cons (fun _ h => by cases h; exact v30Slice4) (forall_cons (fun _ h => by cases h; exact v30Slice5) (forall_cons (fun _ h => by cases h; exact v30Slice6) (forall_cons (fun _ h => by cases h; exact v30Slice7) (fun _ h => (List.not_mem_nil h).elim)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v30R v30G c) v30Pools := buildPoolsBT_sound v30SlicesOk
def v30Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G (4 - 1) xs.toFinset) v30Empty := trivial
def v30Block4_0 : List NodeSpec := [([0,1,4,10,18],[],[0]),([0,1,4,11,18],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test4_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 4 v30Block4_0 = true := by decide +kernel
def v30Nodes4 : List NodeSpec := v30Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check4 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Empty 4 v30Nodes4 = true := v30Test4_0
def v30Bucket4 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 4 xs.toFinset) v30Bucket4 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30EmptyOk v30Check4
def v30Block5_0 : List NodeSpec := [([0,1,2,3,4,12],[3,4],[0]),([0,1,2,3,4,13],[],[0]),([0,1,2,3,4,14],[],[0]),([0,1,2,3,4,15],[0,3],[0]),([0,1,2,3,4,16],[3,4,5],[0]),([0,1,2,3,4,17],[],[0]),([0,1,2,4,9,10],[5],[0]),([0,1,3,4,18],[13,14],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test5_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Block5_0 = true := by decide +kernel
def v30Block5_1 : List NodeSpec := [([0,1,3,4,9,18],[3],[0]),([0,1,2,4,9,11],[7],[0]),([0,1,2,3,4,21],[0,1,3,4],[0]),([0,1,2,3,4,22],[],[0]),([0,1,2,3,4,19],[],[0]),([0,1,2,3,4,20],[0,1],[0]),([0,1,2,3,4,23],[0,1,3,4,5,7],[0]),([0,1,2,3,4,24],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test5_1 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Block5_1 = true := by decide +kernel
def v30Nodes5 : List NodeSpec := v30Block5_0 ++ v30Block5_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check5 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket4 5 v30Nodes5 = true := by
  unfold v30Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v30Test5_0,v30Test5_1⟩
def v30Bucket5 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 5 xs.toFinset) v30Bucket5 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket4Ok v30Check5
def v30Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7],[0]),([0,1,2,3,4,6],[0,1,3,4,5,6,7],[0]),([0,1,2,3,4,7],[0,1,3,4,5,6,7,8,9,10],[0]),([0,1,2,3,4,8],[0,1,3,4,5,6,7,11,12],[0]),([0,1,2,3,4,9],[0,1,3,4,5,7,10,13],[0]),([0,1,2,3,4,10],[0,1,3,4,5,7,10,15],[0]),([0,1,2,3,4,11],[0,1,3,4,5,6,7,10,16,17],[0,1])]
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
def v30Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,3,5,6,7,10],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Test7_0 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket6 7 v30Block7_0 = true := by decide +kernel
def v30Nodes7 : List NodeSpec := v30Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Check7 : checkNodesBT v30W v30G v30Mask v30Pools v30Autos v30Bucket6 7 v30Nodes7 = true := v30Test7_0
def v30Bucket7 : BT (List (List Nat)) := buildBucketsBT v30W v30Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v30G 7 xs.toFinset) v30Bucket7 := buildBucketsBT_sound (by decide) v30Pairs v30WOk v30PoolsOk v30AutosOk v30Bucket6Ok v30Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 8 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22),(VAR 5,12,44)]) (by decide +kernel) v30Bucket7Ok (by decide +kernel)
def v31R : List Nat := varsOf 31
def v31G : Nat := 0xfffcfa88fffcfa88fffcfa88fffcfa88fffcfa88fffcfa88fffcfa88fffcfa88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 6 := lift_of (z := 3) (o := 0) (essPairs := [(VAR 0,2,3),(VAR 1,1,3)]) (by decide +kernel) v22Bound
def v32R : List Nat := varsOf 46
def v32G : Nat := 0xfffcfffcccc0ccc0fffcfffcccc0ccc0fffcfffcccc0ccc0fffcfffcccc0ccc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,2,6)]) (by decide +kernel) v5Bound
def v33R : List Nat := varsOf 47
def v33G : Nat := 0xfffcfffcc8c0c8c0fffcfffcc8c0c8c0fffcfffcc8c0c8c0fffcfffcc8c0c8c0
def v33Pos : List Nat := [6,7,11,6,7,40,11,34,35,11,36,36,37,40,34,14,35,34,40]
def v33Neg : List Nat := [4,5,10,2,3,32,3,2,3,9,32,4,5,10,32,10,33,0,8]
def v33Mask : Nat := fullMask 19
def v33Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x11356,0x11352),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3c3df,0xa1dc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9c1b,6147),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4a264,0x4a204),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x77da0,0x14420)]
def v33Steps : List (Nat × Nat × Nat) := [(0,1,4),(1,1,4),(2,1,4),(3,1,4),(1,2,5),(1,3,5),(3,2,6),(3,3,6)]
def v33W : BT Decor := buildWiresBT 4 v33Base v33Steps
def v33AutoList : List (List (Nat × Nat)) := [[]]
def v33Autos : BT (List (Nat × Nat)) := btOfList 1 v33AutoList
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
def v33SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 1 0,5),some (subcubeFast 4 0,5),some (subcubeFast 8 1,4)]
def v33Slices : BT (Option (Nat × Nat)) := btOfList 2 v33SliceList
def v33Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[])]
def v33Pools : BT (Option BoundPool) := buildPoolsBT 2 v33W v33R v33Slices v33Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice3 : Slice v33R v33G (subcubeFast 8 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice2 : Slice v33R v33G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice1 : Slice v33R v33G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Slice0 : Slice v33R v33G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v33R v33G p.1 p.2) v33Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v33R v33G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v33Slice0) (forall_cons (fun _ h => by cases h; exact v33Slice1) (forall_cons (fun _ h => by cases h; exact v33Slice2) (forall_cons (fun _ h => by cases h; exact v33Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v33R v33G c) v33Pools := buildPoolsBT_sound v33SlicesOk
def v33Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G (4 - 1) xs.toFinset) v33Empty := trivial
def v33Block4_0 : List NodeSpec := [([0,1,3,4,9],[],[0]),([0,1,2,4,10],[],[0]),([0,1,3,4,11],[],[0]),([0,1,2,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test4_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 4 v33Block4_0 = true := by decide +kernel
def v33Nodes4 : List NodeSpec := v33Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check4 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 4 v33Nodes4 = true := v33Test4_0
def v33Bucket4 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 4 xs.toFinset) v33Bucket4 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33EmptyOk v33Check4
def v33Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[0,1],[0]),([0,1,2,3,4,8],[0,1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test5_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket4 5 v33Block5_0 = true := by decide +kernel
def v33Nodes5 : List NodeSpec := v33Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check5 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket4 5 v33Nodes5 = true := v33Test5_0
def v33Bucket5 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 5 xs.toFinset) v33Bucket5 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33Bucket4Ok v33Check5
def v33Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test6_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket5 6 v33Block6_0 = true := by decide +kernel
def v33Nodes6 : List NodeSpec := v33Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check6 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket5 6 v33Nodes6 = true := v33Test6_0
def v33Bucket6 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 6 xs.toFinset) v33Bucket6 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33Bucket5Ok v33Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 7 := lower_of_forestBT (essPairs := [(VAR 0,10,11),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,3,11),(VAR 5,2,34)]) (by decide +kernel) v33Bucket6Ok (by decide +kernel)
def v34R : List Nat := varsOf 55
def v34G : Nat := 0xfffffafac8c8c8c8fffffafac8c8c8c8fffffafac8c8c8c8fffffafac8c8c8c8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,2,3)]) (by decide +kernel) v28Bound
def v35R : List Nat := varsOf 59
def v35G : Nat := 0xffffff88cccccc88ffffff88cccccc88ffffff88cccccc88ffffff88cccccc88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v15Bound
def v36R : List Nat := varsOf 61
def v36G : Nat := 0xfffffaaafaf0faa0fffffaaafaf0faa0fffffaaafaf0faa0fffffaaafaf0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,4,20),(VAR 5,1,33)]) (by decide +kernel) v1Bound
def v37R : List Nat := varsOf 62
def v37G : Nat := 0xfffcffccccc0ccc0fffcffccccc0ccc0fffcffccccc0ccc0fffcffccccc0ccc0
def v37Pos : List Nat := [10,52,6,6,40,10,52,22,40,6,34,44,26,52,34,50,50,34]
def v37Neg : List Nat := [8,48,2,4,32,2,36,20,8,36,32,36,18,20,2,48,18,0]
def v37Mask : Nat := fullMask 18
def v37Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3d6ad,0x15024),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2ace,0x2ac8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6449,257),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1b0c2,0x1b082),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3ed52,0x8e52)]
def v37Steps : List (Nat × Nat × Nat) := [(0,0,4),(1,0,4),(2,0,4),(3,0,4),(1,1,5),(1,2,5),(3,1,6),(3,2,6)]
def v37W : BT Decor := buildWiresBT 4 v37Base v37Steps
def v37AutoList : List (List (Nat × Nat)) := [[]]
def v37Autos : BT (List (Nat × Nat)) := btOfList 1 v37AutoList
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
def v37SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,5),some (subcubeFast 4 16,4),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5)]
def v37Slices : BT (Option (Nat × Nat)) := btOfList 2 v37SliceList
def v37Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(3,[])]
def v37Pools : BT (Option BoundPool) := buildPoolsBT 2 v37W v37R v37Slices v37Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Slice3 : Slice v37R v37G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Slice2 : Slice v37R v37G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Slice1 : Slice v37R v37G (subcubeFast 4 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Slice0 : Slice v37R v37G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v37R v37G p.1 p.2) v37Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v37R v37G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v37Slice0) (forall_cons (fun _ h => by cases h; exact v37Slice1) (forall_cons (fun _ h => by cases h; exact v37Slice2) (forall_cons (fun _ h => by cases h; exact v37Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v37R v37G c) v37Pools := buildPoolsBT_sound v37SlicesOk
def v37Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G (4 - 1) xs.toFinset) v37Empty := trivial
def v37Block4_0 : List NodeSpec := [([0,2,3,4,9],[],[0]),([0,1,3,4,10],[],[0]),([0,2,3,4,11],[],[0]),([0,1,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Test4_0 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Empty 4 v37Block4_0 = true := by decide +kernel
def v37Nodes4 : List NodeSpec := v37Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Check4 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Empty 4 v37Nodes4 = true := v37Test4_0
def v37Bucket4 : BT (List (List Nat)) := buildBucketsBT v37W v37Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G 4 xs.toFinset) v37Bucket4 := buildBucketsBT_sound (by decide) v37Pairs v37WOk v37PoolsOk v37AutosOk v37EmptyOk v37Check4
def v37Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[2,3],[0]),([0,1,2,3,4,8],[2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Test5_0 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Bucket4 5 v37Block5_0 = true := by decide +kernel
def v37Nodes5 : List NodeSpec := v37Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Check5 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Bucket4 5 v37Nodes5 = true := v37Test5_0
def v37Bucket5 : BT (List (List Nat)) := buildBucketsBT v37W v37Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G 5 xs.toFinset) v37Bucket5 := buildBucketsBT_sound (by decide) v37Pairs v37WOk v37PoolsOk v37AutosOk v37Bucket4Ok v37Check5
def v37Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Test6_0 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Bucket5 6 v37Block6_0 = true := by decide +kernel
def v37Nodes6 : List NodeSpec := v37Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Check6 : checkNodesBT v37W v37G v37Mask v37Pools v37Autos v37Bucket5 6 v37Nodes6 = true := v37Test6_0
def v37Bucket6 : BT (List (List Nat)) := buildBucketsBT v37W v37Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v37G 6 xs.toFinset) v37Bucket6 := buildBucketsBT_sound (by decide) v37Pairs v37WOk v37PoolsOk v37AutosOk v37Bucket5Ok v37Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10),(VAR 4,36,52),(VAR 5,2,34)]) (by decide +kernel) v37Bucket6Ok (by decide +kernel)
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfffcfa88c8c0c880fffcfa88c8c0c880fffcfa88c8c0c880fffcfa88c8c0c880
def v0Pos : List Nat := [14,41,7,7,14,11,14,7,14,11,22,27,53,44,35,35,11,44,41,23,35,45,22,50,30,56,44,50,46,52,56,41,56,53,45,52,46,58,57,50,7,11,15,39,11,7,27,27,39,35,22,22,39,11,41,23,44,41,52,7,14,7,41,11,56,54,43,35,45,41,35,14,44,39,14,43,7,53,22,39,35,53,58,44,30,11,22,52,14,35,50,7,11,57,35,27,44,14,14,44,56,22,46,46,54,54,23,22,22,27,46,43,56,44,7,46,50,43]
def v0Neg : List Nat := [12,40,5,6,13,10,10,3,6,3,6,26,37,12,3,34,9,40,33,21,33,37,26,34,26,40,36,18,42,48,48,9,24,49,13,20,38,26,49,48,4,13,13,37,8,13,25,19,38,2,18,19,3,2,1,19,42,13,49,1,8,37,32,1,49,38,42,1,9,37,37,42,8,33,38,33,2,21,20,34,42,29,42,37,28,26,2,36,28,38,42,38,42,25,32,29,38,4,2,32,28,16,10,40,48,18,6,38,28,17,6,3,26,4,19,12,16,9]
def v0Mask : Nat := fullMask 118
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x24a400fa23ba7ceaf3ff46803ddaae,0x24a000a00a2a79aed8ee46803d5294),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3cffe6df75deceb8bfffb019d9cffd,0x5ce451e65948601bf803019c0cfe8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe5fef09daf7923d9d2d1e356a35dd,0xa5c138b9a646222012f1c0428351d),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2be0dfb13c0db5d360d675d7272b73,0x2910d0b53701941300762593432873),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x113f30a4d66003048cc0eb6bc81c00,0x153330a1326001048cc0eb69480800),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x3bc3d9668fab7f475308fffeb6f002,0x9895e8d8ee7650108d276b69002)]
def v0Steps : List (Nat × Nat × Nat) := [(1,0,1),(3,0,1),(1,0,2),(3,0,2),(1,0,3),(2,0,3),(3,0,3),(1,0,4),(3,0,4),(1,0,5),(3,0,5),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(0,1,3),(1,1,3),(2,1,3),(3,1,3),(0,1,5),(1,1,5),(2,1,5),(3,1,5),(0,2,3),(1,2,3),(0,0,30),(1,0,30),(3,0,30),(0,1,30),(1,1,30),(2,1,30),(3,1,30),(2,2,3),(3,2,3),(0,2,5),(1,2,5),(2,2,5),(3,2,5),(3,2,6),(0,3,5),(1,3,5),(2,3,5),(3,3,5),(3,3,6),(0,4,5),(0,5,6),(1,2,51),(1,3,51),(0,5,30),(2,5,30),(3,5,30),(2,30,51),(0,1,57),(2,1,57),(3,5,6),(0,6,30),(3,0,52),(0,1,52),(2,1,52),(3,0,18),(1,2,7),(1,3,7),(0,3,18),(3,3,18),(1,1,69),(1,2,69),(1,5,7),(2,5,7),(0,5,18),(1,5,18),(2,5,18),(3,5,18),(3,7,18),(1,0,78),(0,0,22),(3,0,22),(0,2,22),(3,2,22),(1,1,83),(1,3,83),(0,5,22),(2,5,22),(3,5,22),(3,0,72),(3,2,72),(3,3,72),(0,30,72),(1,1,92),(1,7,30),(3,0,94),(3,7,30),(0,1,43),(1,1,43),(1,3,43),(0,5,99),(1,7,43),(1,1,48),(1,2,48),(1,7,48),(1,0,90),(3,0,90),(0,1,8),(1,3,107),(3,1,8),(3,3,8),(0,5,8),(3,5,8),(1,2,74),(1,3,74),(2,3,19),(1,3,109),(1,4,19),(1,5,19),(2,5,19),(0,5,109),(0,0,26),(0,2,26),(3,2,26),(0,4,26),(3,4,26),(0,22,26),(0,3,26),(3,3,26),(0,8,22),(0,8,26),(1,2,27),(1,3,27),(2,8,27),(1,2,86),(1,3,86),(2,8,86),(2,8,87),(2,2,23),(1,4,23),(1,5,23),(2,5,23),(2,8,23),(1,0,142),(2,3,25),(2,8,25),(0,25,30),(1,25,30),(3,25,30),(1,3,148),(2,5,148),(2,1,38),(1,4,38),(1,5,38),(1,25,38),(3,3,113),(2,2,25),(0,8,135),(0,26,30),(1,3,158),(1,5,158),(2,26,30),(3,26,30),(2,26,38),(0,3,123),(1,3,123),(2,3,123),(1,4,123),(3,4,123),(3,27,30),(3,2,132),(1,28,43),(2,30,107),(1,3,172),(0,1,108),(2,30,109),(1,3,175),(3,1,116),(2,5,34),(1,5,37),(1,2,37),(1,2,54),(1,3,111),(1,3,112),(2,30,112),(3,4,41),(0,5,98),(0,8,46),(0,5,102),(0,8,102),(2,8,48),(0,5,182),(3,5,183),(1,3,9),(1,4,9),(1,5,9),(2,5,9),(3,9,22),(1,3,197),(1,9,27),(1,1,9),(2,1,9),(0,5,134),(1,9,86),(1,9,23),(3,3,204),(1,9,25),(3,9,26),(3,3,131),(3,9,46),(1,3,209),(1,9,48),(3,3,211),(0,1,10),(3,1,10),(3,2,10),(3,4,10),(0,5,10),(3,5,10),(1,3,76),(0,10,18),(1,2,220),(2,10,43),(1,2,214),(1,2,222),(1,2,217),(1,1,12),(2,1,12),(1,2,12),(1,5,12),(2,5,12),(3,12,18),(1,2,231),(1,12,19),(3,2,233),(0,1,13),(3,1,13),(3,2,13),(1,12,25),(3,12,26),(1,12,43),(3,12,41),(1,2,241),(3,2,240),(3,3,13),(3,2,244),(0,13,18),(1,2,246),(2,13,19),(1,2,248),(0,13,22),(1,3,250),(0,1,71),(2,13,23),(1,3,253),(0,13,113),(2,13,25),(0,13,26),(2,30,235),(2,30,236),(0,13,30),(0,1,15),(3,1,15),(3,2,15),(3,3,15),(3,2,264),(0,15,18),(1,2,266),(0,15,22),(1,3,268),(2,30,261),(0,15,30),(2,15,43),(1,1,16),(3,2,273),(3,3,273),(0,30,273),(2,1,16),(1,2,16),(1,3,16),(3,16,30),(1,5,17),(3,17,18),(0,3,282),(1,1,283),(3,3,282),(0,3,281),(3,3,281),(0,4,281),(3,4,281),(3,17,22),(1,5,24),(0,5,176),(1,17,24),(1,17,45),(1,17,48),(1,2,21),(1,5,21),(2,5,21),(2,18,21),(2,18,23),(0,30,74),(0,18,46),(1,2,47),(1,4,47),(2,18,47),(3,4,35),(3,5,35),(3,3,75),(1,5,20),(3,3,118),(0,30,118),(1,2,311),(1,19,48),(1,0,50),(2,1,115),(1,5,36),(2,5,36),(1,3,97),(1,3,64),(3,5,173),(1,20,47),(1,3,186),(3,21,22),(1,2,323),(3,2,323),(1,21,40),(3,2,297),(1,21,43),(0,22,41),(2,30,86),(2,22,42),(1,23,43),(3,2,140),(0,30,140),(3,2,139),(1,24,42),(1,2,188),(3,25,26),(1,0,29),(0,113,135),(2,0,29),(1,4,29),(2,25,29),(1,2,148),(2,26,29),(3,3,105),(1,0,166),(1,4,166),(2,32,56),(3,34,35),(1,34,55)]
def v0W : BT Decor := buildWiresBT 9 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(2,3),(1,5),(0,4)]]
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 2,6),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 0 16,7),some (subcubeFast 0 17,5),some (subcubeFast 0 32,6),some (subcubeFast 1 0,8),some (subcubeFast 1 2,4),some (subcubeFast 1 8,4),some (subcubeFast 1 16,5),some (subcubeFast 1 32,5),some (subcubeFast 2 0,6),some (subcubeFast 2 32,5),some (subcubeFast 3 0,5),some (subcubeFast 3 32,4),some (subcubeFast 4 0,7),some (subcubeFast 4 2,4),some (subcubeFast 4 8,4),some (subcubeFast 4 16,5),some (subcubeFast 4 17,4),some (subcubeFast 8 0,7),some (subcubeFast 8 1,5),some (subcubeFast 8 4,4),some (subcubeFast 8 17,4),some (subcubeFast 8 32,4),some (subcubeFast 9 0,5),some (subcubeFast 9 16,4),some (subcubeFast 16 0,8),some (subcubeFast 16 1,5),some (subcubeFast 16 2,5),some (subcubeFast 16 4,4),some (subcubeFast 20 0,5),some (subcubeFast 20 1,4),some (subcubeFast 32 0,6),some (subcubeFast 32 2,5),some (subcubeFast 48 0,5),some (subcubeFast 48 2,4)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(7,[]),(0,[]),(14,[]),(1,[]),(28,[(1,0,1)]),(5,[]),(22,[]),(7,[(1,2,3)]),(0,[(1,2,3)]),(12,[]),(16,[(1,0,1)]),(21,[(1,0,1)]),(16,[]),(2,[]),(5,[(1,2,3)]),(21,[]),(3,[]),(28,[(1,2,3)]),(4,[(1,2,3)]),(4,[(1,0,1)]),(34,[]),(11,[]),(35,[]),(6,[]),(20,[]),(15,[]),(7,[(3,2,6)]),(28,[(1,0,1),(3,2,6)]),(28,[]),(4,[]),(7,[(3,3,6)]),(28,[(1,0,1),(3,3,6)]),(7,[(0,5,6)]),(13,[]),(28,[(1,0,1),(0,5,6)]),(7,[(0,5,6),(1,2,51)]),(0,[(1,2,51)]),(1,[(1,2,51)]),(7,[(3,5,6)]),(28,[(1,0,1),(3,5,6)]),(7,[(1,1,2)]),(0,[(1,1,2)]),(16,[(3,0,1)]),(8,[]),(21,[(1,1,2)]),(21,[(3,0,1)]),(28,[(1,1,2)]),(4,[(1,1,2)]),(28,[(3,0,1)]),(4,[(3,0,1)]),(7,[(1,1,2),(3,7,18)]),(7,[(1,1,3)]),(0,[(1,1,3)]),(16,[(1,1,3)]),(26,[]),(28,[(1,1,3)]),(4,[(1,1,3)]),(7,[(2,5,7)]),(7,[(1,2,3),(1,7,30)]),(16,[(3,0,1),(1,7,30)]),(7,[(1,2,3),(3,7,30)]),(16,[(3,0,1),(3,7,30)]),(7,[(3,2,5)]),(0,[(3,2,5)]),(12,[(3,2,5)]),(21,[(3,2,5)]),(28,[(3,2,5)]),(4,[(3,2,5)]),(7,[(3,2,5),(1,5,7)]),(1,[(3,2,5)]),(28,[(3,0,1),(1,5,7)]),(7,[(3,2,5),(1,7,43)]),(7,[(1,2,7)]),(28,[(3,0,1),(1,2,7)]),(7,[(3,3,5)]),(0,[(3,3,5)]),(12,[(3,3,5)]),(16,[(3,3,5)]),(28,[(3,3,5)]),(4,[(3,3,5)]),(7,[(3,3,5),(1,7,48)]),(7,[(1,3,7)]),(28,[(3,0,1),(1,3,7)]),(18,[]),(7,[(1,5,7)]),(7,[(1,5,7),(3,2,72)]),(0,[(3,2,72)]),(12,[(3,2,72)]),(7,[(1,5,7),(3,3,72)]),(12,[(3,3,72)]),(28,[(3,0,1),(2,5,7)]),(7,[(1,1,2),(0,1,8)]),(16,[(0,1,8)]),(23,[]),(28,[(1,0,2),(0,1,8)]),(21,[(1,0,2)]),(28,[(1,0,2)]),(4,[(1,0,2)]),(7,[(2,1,2)]),(0,[(2,1,2)]),(7,[(2,1,2),(3,1,8)]),(16,[(3,1,8)]),(17,[]),(28,[(1,0,2),(3,1,8)]),(28,[(1,0,2),(2,1,2)]),(21,[(2,1,2)]),(28,[(2,1,2)]),(4,[(2,1,2)]),(21,[(1,1,5)]),(21,[(2,1,5)]),(6,[(1,1,3)]),(7,[(1,1,3),(0,1,8)]),(7,[(1,1,3),(3,3,8)]),(28,[(1,0,2),(3,3,8)]),(21,[(0,5,22)]),(21,[(2,5,22)]),(7,[(1,1,3),(0,8,22)]),(7,[(2,1,3)]),(0,[(2,1,3)]),(7,[(2,1,3),(3,1,8)]),(6,[(2,1,3)]),(28,[(2,1,3)]),(4,[(2,1,3)]),(7,[(2,1,3),(2,8,23)]),(7,[(0,1,5)]),(0,[(0,1,5)]),(9,[]),(12,[(1,0,2)]),(31,[]),(16,[(0,5,18)]),(21,[(0,1,5)]),(28,[(0,1,5)]),(4,[(0,1,5)]),(7,[(0,1,5),(2,8,25)]),(7,[(1,1,5)]),(0,[(1,1,5)]),(28,[(1,0,2),(1,2,3)]),(7,[(2,2,3)]),(0,[(2,2,3)]),(28,[(1,0,2),(2,2,3)]),(5,[(2,2,3)]),(7,[(1,1,5),(3,2,26)]),(0,[(1,1,5),(3,2,26)]),(12,[(3,2,26)]),(21,[(1,1,5),(3,2,26)]),(28,[(1,1,5),(3,2,26)]),(4,[(1,1,5),(3,2,26)]),(34,[(3,2,26)]),(7,[(3,3,8)]),(16,[(3,3,8)]),(7,[(1,1,5),(3,3,26)]),(0,[(1,1,5),(3,3,26)]),(12,[(3,3,26)]),(28,[(1,1,5),(3,3,26)]),(4,[(1,1,5),(3,3,26)]),(34,[(3,3,26)]),(25,[]),(28,[(1,1,5)]),(4,[(1,1,5)]),(7,[(1,1,5),(0,8,26)]),(7,[(2,1,5)]),(0,[(2,1,5)]),(28,[(2,1,5)]),(4,[(2,1,5)]),(7,[(3,1,5)]),(0,[(3,1,5)]),(21,[(3,1,5)]),(28,[(3,1,5)]),(4,[(3,1,5)]),(7,[(0,1,8)]),(7,[(0,1,8),(1,3,107)]),(0,[(1,3,107)]),(7,[(3,1,8)]),(7,[(1,2,3),(0,1,30)]),(7,[(1,2,3),(3,1,30)]),(7,[(1,2,3),(0,5,30)]),(7,[(1,2,3),(3,5,30)]),(21,[(3,1,30)]),(7,[(1,2,3),(3,3,8)]),(7,[(0,5,8)]),(21,[(0,5,30)]),(7,[(1,2,5)]),(0,[(1,2,5)]),(28,[(1,0,2),(1,2,5)]),(21,[(1,2,5)]),(28,[(1,2,5)]),(4,[(1,2,5)]),(7,[(1,2,5),(0,5,8)]),(1,[(1,2,5)]),(16,[(0,5,8)]),(28,[(1,0,2),(0,5,8)]),(7,[(3,2,5),(3,5,8)]),(16,[(3,5,8)]),(28,[(1,0,2),(3,5,8)]),(7,[(1,3,5)]),(0,[(1,3,5)]),(28,[(1,3,5)]),(4,[(1,3,5)]),(7,[(1,3,5),(0,8,46)]),(21,[(1,1,48)]),(7,[(3,3,5),(2,8,48)]),(7,[(3,5,8)]),(21,[(3,0,2)]),(28,[(3,0,2)]),(4,[(3,0,2)]),(7,[(1,1,3),(3,9,22)]),(16,[(2,1,3)]),(16,[(0,1,5)]),(11,[(1,9,25)]),(28,[(3,0,2),(1,2,3)]),(16,[(1,1,5)]),(7,[(1,3,9)]),(28,[(3,0,2),(1,3,9)]),(16,[(1,1,5),(3,3,26)]),(7,[(1,1,5),(3,9,26)]),(16,[(2,1,5)]),(16,[(3,1,5)]),(7,[(1,1,9)]),(28,[(3,0,2),(1,1,9)]),(7,[(2,1,9)]),(28,[(3,0,2),(2,1,9)]),(7,[(1,1,3),(3,9,22),(1,3,197)]),(16,[(1,3,5)]),(7,[(1,5,9)]),(28,[(3,0,2),(1,5,9)]),(7,[(3,3,5),(1,9,48),(3,3,211)]),(7,[(2,5,9)]),(28,[(3,0,2),(2,5,9)]),(16,[(1,0,3)]),(28,[(1,0,3)]),(4,[(1,0,3)]),(11,[(1,1,3)]),(7,[(3,2,10)]),(21,[(3,2,10)]),(28,[(1,0,3),(3,2,10)]),(7,[(0,1,10)]),(21,[(0,1,10)]),(28,[(1,0,3),(0,1,10)]),(7,[(3,1,10)]),(21,[(3,1,10)]),(28,[(1,0,3),(3,1,10)]),(7,[(0,5,10)]),(21,[(0,5,10)]),(28,[(1,0,3),(0,5,10)]),(7,[(3,5,10)]),(21,[(3,5,10)]),(28,[(1,0,3),(3,5,10)]),(16,[(3,0,3)]),(28,[(3,0,3)]),(4,[(3,0,3)]),(7,[(1,1,2),(3,12,18)]),(16,[(3,0,3),(3,12,18)]),(7,[(2,1,2),(1,12,19)]),(16,[(3,0,3),(1,12,19)]),(12,[(3,0,3)]),(7,[(0,1,5),(1,12,25)]),(11,[(1,12,25)]),(7,[(1,2,12)]),(28,[(3,0,3),(1,2,12)]),(7,[(1,1,5),(3,12,26)]),(7,[(1,1,12)]),(28,[(3,0,3),(1,1,12)]),(29,[(2,1,2)]),(7,[(2,1,12)]),(28,[(3,0,3),(2,1,12)]),(7,[(1,2,5),(3,12,41)]),(7,[(3,2,5),(1,12,43)]),(7,[(1,5,12)]),(28,[(3,0,3),(1,5,12)]),(7,[(2,5,12)]),(28,[(3,0,3),(2,5,12)]),(29,[(1,2,5)]),(19,[]),(16,[(1,0,4)]),(21,[(1,0,4)]),(30,[]),(36,[]),(7,[(1,1,2),(0,13,18)]),(16,[(1,0,4),(0,13,18)]),(28,[(1,1,2),(0,13,18)]),(21,[(3,2,22)]),(7,[(2,1,2),(2,13,19)]),(28,[(2,1,2),(2,13,19)]),(16,[(1,0,4),(2,13,19)]),(37,[]),(7,[(3,2,13)]),(28,[(1,1,3),(3,2,22)]),(7,[(1,1,3),(0,13,22)]),(28,[(1,1,3),(0,13,22)]),(21,[(1,0,4),(0,13,22)]),(16,[(3,3,18)]),(7,[(2,1,3),(2,13,23)]),(21,[(1,0,4),(2,13,23)]),(28,[(2,1,3),(2,13,23)]),(7,[(0,1,5),(2,13,25)]),(11,[(2,13,25)]),(28,[(0,1,5),(2,13,25)]),(28,[(3,2,13)]),(7,[(1,1,5),(0,13,26)]),(28,[(1,1,5),(0,13,26)]),(28,[(3,3,13)]),(7,[(0,1,13)]),(28,[(0,1,13)]),(7,[(1,1,3),(0,13,22),(1,3,250)]),(7,[(3,1,13)]),(28,[(3,1,13)]),(28,[(2,1,2),(2,13,19),(1,2,248)]),(7,[(1,2,3),(0,13,30)]),(16,[(1,0,4),(0,13,30)]),(21,[(1,0,4),(0,13,30)]),(28,[(1,2,3),(0,13,30)]),(7,[(3,3,13),(3,2,244)]),(28,[(3,3,13),(3,2,244)]),(16,[(1,0,4),(3,3,13)]),(21,[(1,0,4),(3,2,244)]),(16,[(1,0,5)]),(21,[(1,0,5)]),(28,[(1,0,5)]),(4,[(1,0,5)]),(7,[(1,1,2),(0,15,18)]),(16,[(1,0,5),(0,15,18)]),(7,[(3,2,15)]),(7,[(1,1,3),(0,15,22)]),(7,[(0,1,15)]),(28,[(1,0,5),(0,1,15)]),(7,[(3,1,15)]),(28,[(1,0,5),(3,1,15)]),(7,[(1,2,3),(0,15,30)]),(16,[(1,0,5),(0,15,30)]),(7,[(3,3,15),(3,2,264)]),(16,[(1,0,5),(3,3,15)]),(5,[(3,2,264)]),(7,[(3,2,5),(2,15,43)]),(28,[(1,0,5),(3,2,15)]),(7,[(3,3,15)]),(28,[(1,0,5),(3,3,15)]),(28,[(3,0,5)]),(7,[(1,1,16)]),(28,[(3,0,5),(1,1,16)]),(7,[(1,1,16),(3,2,273)]),(0,[(3,2,273)]),(28,[(3,0,5),(1,1,16),(3,2,273)]),(34,[(3,2,273)]),(7,[(1,1,16),(3,3,273)]),(34,[(3,3,273)]),(7,[(2,1,16)]),(28,[(3,0,5),(2,1,16)]),(16,[(3,0,5)]),(21,[(3,0,5)]),(4,[(3,0,5)]),(7,[(1,2,16)]),(28,[(3,0,5),(1,2,16)]),(7,[(1,3,16)]),(28,[(3,0,5),(1,3,16)]),(7,[(0,1,2)]),(28,[(0,1,2)]),(7,[(0,1,2),(1,1,2)]),(28,[(0,1,2),(1,1,2)]),(7,[(0,1,2),(1,1,2),(3,17,18)]),(28,[(0,1,2),(1,1,2),(3,17,18)]),(7,[(0,1,2),(1,1,3)]),(0,[(0,1,2)]),(21,[(0,1,2)]),(4,[(0,1,2)]),(7,[(1,1,3),(0,1,2),(1,5,17)]),(7,[(0,1,2),(1,5,17)]),(1,[(1,5,17)]),(0,[(0,1,2),(1,5,17)]),(21,[(0,1,2),(1,5,17)]),(28,[(0,1,2),(1,5,17)]),(4,[(0,1,2),(1,5,17)]),(7,[(3,1,3)]),(0,[(3,1,3)]),(16,[(3,1,3)]),(28,[(3,1,3)]),(4,[(3,1,3)]),(7,[(1,1,3),(3,2,22),(1,3,83)]),(7,[(0,1,2),(3,2,5)]),(28,[(0,1,2),(3,2,5)]),(34,[(0,1,2)]),(7,[(3,2,5),(0,1,2),(1,5,17)]),(28,[(3,2,5),(0,1,2),(1,5,17)]),(7,[(0,3,5)]),(0,[(0,3,5)]),(16,[(0,3,5)]),(12,[(0,3,5)]),(7,[(1,1,3),(1,1,5),(0,22,26)]),(28,[(1,1,3),(1,1,5),(0,22,26)]),(16,[(0,5,30)]),(28,[(0,3,5)]),(4,[(0,3,5)]),(21,[(0,1,2),(1,17,48)]),(32,[]),(7,[(0,1,2),(1,5,17),(0,3,281)]),(12,[(0,3,281)]),(16,[(0,3,281)]),(7,[(0,1,2),(1,5,17),(3,3,281)]),(12,[(3,3,281)]),(16,[(3,3,281)]),(7,[(0,1,2),(1,5,17),(0,4,281)]),(12,[(0,4,281)]),(16,[(0,4,281)]),(7,[(0,1,2),(1,5,17),(3,4,281)]),(12,[(3,4,281)]),(16,[(3,4,281)]),(16,[(3,0,18)]),(28,[(1,1,2),(3,0,18)]),(7,[(1,1,2),(2,1,2)]),(28,[(1,1,2),(2,1,2)]),(7,[(0,1,3)]),(0,[(0,1,3)]),(16,[(0,1,3)]),(28,[(0,1,3)]),(4,[(0,1,3)]),(16,[(0,1,30)]),(7,[(1,1,2),(3,3,18)]),(7,[(3,2,3)]),(0,[(3,2,3)]),(4,[(3,2,3)]),(28,[(3,2,3)]),(21,[(1,1,2),(0,5,18)]),(7,[(0,5,6),(1,2,51),(0,1,52)]),(7,[(1,2,5),(3,4,41)]),(0,[(1,2,5),(3,4,41)]),(16,[(3,4,41)]),(21,[(1,2,5),(3,4,41)]),(34,[(3,4,41)]),(1,[(1,2,74)]),(16,[(1,3,5),(0,18,46)]),(21,[(1,1,2),(0,18,46)]),(7,[(2,3,5)]),(0,[(2,3,5)]),(16,[(2,3,5)]),(28,[(2,3,5)]),(4,[(2,3,5)]),(7,[(2,3,5),(1,4,47)]),(0,[(2,3,5),(1,4,47)]),(16,[(2,3,5),(1,4,47)]),(35,[(1,4,47)]),(34,[(1,4,47)]),(7,[(1,1,2),(0,3,18)]),(16,[(0,3,18)]),(28,[(1,1,2),(0,3,18)]),(7,[(1,2,3),(1,1,30)]),(16,[(1,1,30)]),(21,[(1,1,30)]),(28,[(1,2,3),(1,1,30)]),(16,[(1,1,3),(0,5,22)]),(7,[(1,2,3),(1,1,30),(3,5,35)]),(16,[(1,1,30),(3,5,35)]),(21,[(1,1,30),(3,5,35)]),(28,[(1,2,3),(1,1,30),(3,5,35)]),(28,[(1,1,2),(3,3,18)]),(7,[(1,1,2),(0,5,18)]),(28,[(1,1,2),(0,5,18)]),(16,[(0,5,18),(1,3,74)]),(7,[(1,1,2),(1,5,18)]),(16,[(1,5,18)]),(28,[(1,1,2),(1,5,18)]),(7,[(1,1,2),(1,5,18),(3,3,75)]),(16,[(1,5,18),(3,3,75)]),(28,[(1,1,2),(1,5,18),(3,3,75)]),(7,[(1,1,2),(2,5,18)]),(16,[(2,5,18)]),(28,[(1,1,2),(2,5,18)]),(7,[(1,1,2),(3,5,18)]),(16,[(3,5,18)]),(28,[(1,1,2),(3,5,18)]),(7,[(2,1,2),(3,1,2)]),(28,[(2,1,2),(3,1,2)]),(16,[(1,1,3),(3,0,22)]),(13,[(3,0,22)]),(21,[(3,0,22)]),(12,[(3,0,22)]),(28,[(1,1,3),(3,0,22)]),(4,[(1,1,3),(3,0,22)]),(16,[(3,1,30)]),(7,[(1,1,3),(3,2,22),(1,1,83)]),(28,[(2,1,2),(3,2,3)]),(7,[(2,1,2),(0,2,5)]),(12,[(0,2,5)]),(28,[(2,1,2),(0,2,5)]),(34,[(2,1,2)]),(7,[(2,1,2),(3,2,5)]),(28,[(2,1,2),(3,2,5)]),(16,[(1,1,43)]),(16,[(1,5,19)]),(10,[]),(4,[(1,0,50)]),(7,[(2,1,2),(2,3,19)]),(16,[(2,3,19)]),(28,[(2,1,2),(2,3,19)]),(7,[(1,2,3),(2,1,30)]),(16,[(2,1,30)]),(21,[(2,1,30)]),(28,[(1,2,3),(2,1,30)]),(7,[(2,1,2),(1,4,19)]),(16,[(1,4,19)]),(7,[(3,2,5),(0,1,43)]),(16,[(0,1,43)]),(28,[(3,2,5),(0,1,43)]),(7,[(3,2,5),(0,1,43),(1,3,97)]),(16,[(0,1,43),(1,3,97)]),(28,[(3,2,5),(0,1,43),(1,3,97)]),(7,[(2,1,2),(1,5,19)]),(28,[(2,1,2),(1,5,19)]),(12,[(3,3,118)]),(16,[(1,5,19),(3,3,118)]),(7,[(2,1,2),(2,5,19)]),(16,[(2,5,19)]),(28,[(2,1,2),(2,5,19)]),(7,[(3,1,2)]),(28,[(3,1,2)]),(12,[(1,0,78)]),(13,[(1,0,78)]),(29,[]),(0,[(3,1,2)]),(21,[(3,1,2)]),(7,[(0,1,3),(1,2,21)]),(4,[(3,1,2)]),(7,[(3,1,2),(2,1,3)]),(7,[(2,3,5),(1,2,47)]),(7,[(3,1,2),(1,5,20)]),(28,[(3,1,2),(1,5,20)]),(7,[(0,1,3),(1,1,3)]),(28,[(0,1,3),(1,1,3)]),(7,[(0,1,3),(1,1,3),(3,21,22)]),(28,[(0,1,3),(1,1,3),(3,21,22)]),(24,[]),(7,[(0,2,5)]),(0,[(0,2,5)]),(21,[(0,2,5)]),(34,[(0,1,3)]),(28,[(0,2,5)]),(4,[(0,2,5)]),(0,[(0,1,3),(1,5,21)]),(28,[(0,1,3),(1,5,21)]),(28,[(0,1,3),(1,2,21)]),(7,[(0,1,3),(1,5,21)]),(12,[(3,2,297)]),(21,[(3,2,297)]),(7,[(0,1,3),(2,5,21)]),(28,[(0,1,3),(2,5,21)]),(21,[(0,0,22)]),(28,[(1,1,3),(0,0,22)]),(16,[(1,1,3),(0,0,22)]),(28,[(1,1,3),(0,0,22),(0,2,22)]),(7,[(1,1,3),(0,2,22)]),(4,[(1,1,3),(0,0,22)]),(28,[(1,1,3),(0,0,22),(3,2,22)]),(7,[(1,1,3),(3,2,22)]),(12,[(0,0,22)]),(7,[(2,1,3),(1,1,3)]),(28,[(1,1,3),(3,0,22),(3,2,22)]),(7,[(1,1,3),(2,1,3)]),(28,[(1,1,3),(2,1,3)]),(7,[(1,1,3),(1,1,5)]),(28,[(1,1,3),(1,1,5)]),(7,[(1,1,3),(2,1,5)]),(28,[(1,1,3),(2,1,5)]),(21,[(0,1,30)]),(16,[(1,1,3),(0,1,30)]),(7,[(1,1,3),(2,2,3)]),(21,[(2,1,38)]),(28,[(2,2,3)]),(4,[(2,2,3)]),(16,[(1,1,3),(3,5,22)]),(21,[(1,2,5),(0,22,41)]),(16,[(1,1,3),(0,22,41)]),(7,[(2,2,5)]),(0,[(2,2,5)]),(21,[(2,2,5)]),(28,[(2,2,5)]),(4,[(2,2,5)]),(28,[(1,1,3),(0,5,22)]),(21,[(0,2,22)]),(28,[(1,1,3),(0,2,22)]),(7,[(1,1,3),(0,5,22)]),(1,[(1,2,86)]),(21,[(0,5,22),(1,2,86)]),(7,[(1,1,3),(3,5,22)]),(21,[(3,5,22)]),(28,[(1,1,3),(3,5,22)]),(7,[(2,1,3),(3,1,3)]),(28,[(2,1,3),(3,1,3)]),(7,[(2,1,3),(1,1,5)]),(28,[(2,1,3),(1,1,5)]),(11,[(2,1,3)]),(7,[(2,1,3),(2,1,5)]),(28,[(2,1,3),(2,1,5)]),(34,[(2,1,3)]),(7,[(2,1,3),(2,2,23)]),(13,[(1,0,2)]),(3,[(1,0,2)]),(21,[(2,2,23)]),(28,[(2,1,3),(2,2,23)]),(7,[(2,1,3),(1,4,23)]),(21,[(1,4,23)]),(7,[(2,1,3),(1,5,23)]),(21,[(1,5,23)]),(28,[(2,1,3),(1,5,23)]),(12,[(3,2,140)]),(21,[(1,5,23),(3,2,140)]),(7,[(2,1,3),(2,5,23)]),(21,[(2,5,23)]),(28,[(2,1,3),(2,5,23)]),(7,[(3,1,3),(1,5,24)]),(28,[(3,1,3),(1,5,24)]),(1,[(1,2,188)]),(7,[(0,1,5),(1,1,5)]),(28,[(0,1,5),(1,1,5)]),(30,[(1,2,74)]),(7,[(0,1,5),(1,1,5),(3,25,26)]),(28,[(0,1,5),(1,1,5),(3,25,26)]),(7,[(0,1,5),(2,1,5)]),(28,[(0,1,5),(2,1,5)]),(7,[(0,2,3)]),(0,[(0,2,3)]),(3,[(1,0,29)]),(28,[(0,2,3),(1,0,29)]),(4,[(0,2,3),(1,0,29)]),(28,[(0,2,3)]),(4,[(0,2,3)]),(16,[(0,1,5),(1,25,30)]),(21,[(0,1,5),(1,25,30)]),(16,[(0,1,5),(3,25,30)]),(21,[(0,1,5),(3,25,30)]),(16,[(0,1,5),(2,3,25)]),(21,[(0,1,5),(1,25,38)]),(7,[(0,1,5),(2,2,25)]),(21,[(0,1,5),(2,2,25)]),(28,[(0,1,5),(2,2,25)]),(28,[(1,1,5),(0,0,26)]),(21,[(1,1,5),(0,0,26)]),(27,[]),(16,[(1,1,5),(0,0,26)]),(28,[(1,1,5),(0,0,26),(0,2,26)]),(7,[(1,1,5),(0,2,26)]),(4,[(1,1,5),(0,0,26)]),(28,[(1,1,5),(0,0,26),(3,2,26)]),(28,[(1,1,5),(0,0,26),(0,3,26)]),(7,[(1,1,5),(0,3,26)]),(28,[(1,1,5),(0,0,26),(3,3,26)]),(7,[(1,1,5),(0,4,26)]),(7,[(1,1,5),(3,4,26)]),(12,[(3,0,72)]),(28,[(3,0,1),(1,5,7),(3,0,72)]),(34,[(3,0,1)]),(33,[]),(0,[(1,1,5),(0,2,26)]),(7,[(1,5,7),(0,2,26)]),(7,[(1,5,7),(3,2,26)]),(0,[(1,1,5),(0,3,26)]),(7,[(1,5,7),(0,3,26)]),(7,[(1,5,7),(3,3,26)]),(0,[(1,1,5),(3,4,26)]),(7,[(1,5,7),(3,4,26)]),(7,[(1,1,5),(2,1,5)]),(28,[(1,1,5),(2,1,5)]),(21,[(1,1,5),(0,2,26)]),(16,[(1,1,5),(0,26,30)]),(21,[(1,1,5),(0,26,30)]),(16,[(1,1,5),(2,26,30)]),(21,[(1,1,5),(2,26,30)]),(21,[(1,1,5),(2,26,38)]),(28,[(1,1,5),(0,2,26)]),(7,[(1,1,5),(0,2,26),(0,3,26)]),(28,[(1,1,5),(0,2,26),(0,3,26)]),(16,[(1,1,5),(0,3,26)]),(4,[(1,1,5),(0,2,26)]),(7,[(1,1,5),(0,2,26),(3,3,26)]),(28,[(1,1,5),(0,2,26),(3,3,26)]),(2,[(1,4,166)]),(7,[(1,1,5),(3,2,26),(3,3,26)]),(28,[(1,1,5),(3,2,26),(3,3,26)]),(7,[(2,1,5),(3,1,5)]),(28,[(2,1,5),(3,1,5)]),(7,[(0,2,3),(1,4,29)]),(0,[(0,2,3),(1,4,29)]),(7,[(2,1,5),(1,2,27)]),(28,[(2,1,5),(1,2,27)]),(7,[(2,1,5),(1,3,27)]),(28,[(2,1,5),(1,3,27)]),(28,[(2,1,5),(1,3,27),(3,2,132)]),(16,[(1,0,30)]),(21,[(1,0,30)]),(28,[(1,2,3),(1,0,30)]),(16,[(3,0,30)]),(21,[(3,0,30)]),(28,[(1,2,3),(3,0,30)]),(28,[(1,2,3),(0,1,30)]),(16,[(0,1,30),(1,1,30)]),(16,[(0,1,30),(1,1,3),(0,5,22)]),(7,[(1,2,3),(1,1,30),(3,4,35)]),(16,[(1,1,30),(3,4,35)]),(21,[(1,1,30),(3,4,35)]),(28,[(1,2,3),(3,5,30)]),(28,[(1,2,3),(3,1,30)]),(7,[(2,2,3),(2,1,38)]),(28,[(2,2,3),(2,1,38)]),(7,[(2,2,3),(1,5,38)]),(21,[(1,5,38)]),(28,[(2,2,3),(1,5,38)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 10 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 48 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 48 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 32 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 32 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 20 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 20 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 16 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 9 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 8 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 8 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 4 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 4 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 4 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 4 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 3 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 3 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 1 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 1 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 1 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 0 32) 6 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 17) 5 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (5 - 1) xs.toFinset) v0Empty := trivial
def v0Block5_0 : List NodeSpec := [([1,4,5,113,135,339],[],[0])]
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
def v0Block6_0 : List NodeSpec := [([0,1,2,3,4,5,57],[],[0]),([0,1,2,3,4,5,92],[],[0]),([0,2,4,5,22,26,110],[95],[0]),([0,2,3,4,5,22,130],[],[0]),([0,2,4,5,22,27,110],[],[0]),([0,1,2,4,5,86,110],[95],[0]),([0,1,2,3,4,5,136],[],[0]),([0,1,2,3,4,5,137],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([0,1,3,4,5,8,148],[],[0]),([0,1,2,3,4,5,157],[0],[0]),([0,1,3,4,5,30,130],[21],[0]),([0,1,3,4,5,8,158],[21],[0]),([0,1,3,4,5,38,130],[],[0]),([0,1,2,3,4,43,130],[12],[0]),([0,1,2,3,4,5,172],[1],[0]),([0,1,2,3,4,5,175],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([0,1,2,4,5,37,110],[],[0]),([0,1,2,4,5,54,110],[],[0]),([0,1,2,3,4,5,184],[],[0]),([0,1,2,4,5,102,110],[],[0]),([0,1,2,3,4,5,189],[],[0]),([0,2,3,4,5,27,197],[],[0]),([0,1,3,4,5,9,134],[],[0]),([0,1,2,3,4,5,203],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,1,3,4,5,9,148],[],[0]),([0,1,3,4,5,113,194],[],[0]),([0,1,3,4,5,30,207],[],[0]),([0,1,3,4,5,9,158],[],[0]),([0,1,3,4,5,123,193],[],[0]),([0,1,2,4,5,135,216],[],[0]),([1,2,4,5,12,13,135],[],[0]),([0,1,2,3,4,5,255],[9,28,128],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([0,1,2,4,5,128,237],[150],[0]),([0,1,2,3,4,5,258],[],[0]),([0,1,2,3,4,5,259],[],[0]),([0,1,2,3,4,5,270],[],[0]),([0,1,2,3,4,5,276],[1],[0]),([0,1,3,4,5,282,283],[],[0]),([0,1,3,4,5,282,285],[],[0]),([0,2,3,4,5,126,176],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,2,3,4,126,281],[110,366,368],[0]),([0,1,2,3,4,5,311],[],[0]),([1,2,3,4,5,85,314],[28,488],[0]),([0,1,2,4,5,323,324],[],[0]),([0,1,2,4,5,323,325],[9,15],[0]),([1,2,3,4,5,80,129],[116],[0]),([0,2,3,4,5,22,158],[],[0]),([0,2,3,4,26,329],[33,188],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [([0,1,2,3,4,5,330],[],[0]),([0,2,3,4,5,23,158],[15],[0]),([0,1,2,3,4,5,334],[12],[0]),([0,1,2,3,4,30,338],[],[0]),([0,1,2,3,4,25,158],[],[0]),([0,1,3,4,26,39,113],[],[0]),([0,1,2,3,4,39,338],[],[0]),([0,2,4,5,27,38,135],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [([1,3,4,5,113,339],[102,618],[0]),([1,3,4,5,25,113,339],[12,93,102],[0]),([1,2,4,5,135,339],[156,618],[0]),([1,2,4,5,25,135,339],[15,83,156],[0]),([0,1,3,4,5,113,339],[],[0]),([0,1,3,4,5,113,342],[],[0]),([0,1,4,5,29,113,135],[],[0,1]),([1,2,3,4,5,339,340],[12,83,93],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [([1,2,3,4,5,340,341],[],[0]),([0,1,2,3,4,5,340],[],[0]),([0,2,3,4,25,34,54],[13],[0]),([0,2,3,4,25,37,56],[],[0]),([0,1,2,3,4,5,148],[],[0]),([0,1,2,4,5,135,152],[],[0]),([0,1,3,4,5,156,344],[630],[0]),([1,3,4,5,30,121,122],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [([1,3,4,5,30,121,123],[633],[0]),([1,2,3,5,30,121,124],[],[0]),([1,2,3,4,5,121,158],[633,635],[0]),([1,3,4,5,121,122,159],[],[0]),([1,3,4,5,121,123,161],[],[0]),([1,3,4,5,30,89,123],[3],[0]),([1,2,4,5,30,89,128],[3],[0]),([1,2,3,4,5,89,158],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Block6_10 : List NodeSpec := [([1,2,3,4,5,89,161],[],[0]),([1,3,4,5,89,123,161],[],[0]),([1,2,4,5,89,128,161],[],[0]),([0,1,2,3,4,27,158],[],[0]),([1,3,4,5,123,339],[618],[0]),([1,2,4,5,128,339],[213,618],[0]),([0,1,4,5,30,122,127],[],[0]),([0,1,3,4,5,122,158],[659],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_10 = true := by decide +kernel
def v0Block6_11 : List NodeSpec := [([0,1,4,5,30,123,128],[108,210],[0]),([0,1,3,4,5,123,158],[12,144],[0]),([0,1,2,3,4,5,158],[12,15],[0]),([0,1,4,5,122,127,158],[],[0]),([0,1,4,5,122,127,159],[],[0]),([0,1,3,4,5,123,159],[3],[0]),([0,1,3,4,5,122,312],[659],[0]),([0,1,3,4,5,123,346],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_11 = true := by decide +kernel
def v0Block6_12 : List NodeSpec := [([0,1,3,4,5,105,161],[],[0]),([1,3,4,5,123,347],[93,102],[0]),([0,1,3,5,123,348],[144,672],[0]),([0,1,4,5,123,128,161],[],[0]),([1,2,3,4,5,25,339],[12,15,83,93],[0]),([0,1,2,3,4,5,349],[],[0]),([1,2,3,4,5,31,191],[],[0]),([0,2,3,4,34,202],[16,93,692],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_12 = true := by decide +kernel
def v0Block6_13 : List NodeSpec := [([0,2,3,4,5,34,202],[],[0]),([0,2,3,4,5,350],[],[0]),([0,2,3,4,5,34,350],[],[0]),([1,2,3,4,5,34,95],[],[0]),([0,1,2,3,5,34,306],[],[0]),([0,1,2,3,4,34,202],[],[0]),([0,1,2,3,4,5,350],[],[0]),([0,2,3,4,5,34,93],[13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_13 = true := by decide +kernel
def v0Block6_14 : List NodeSpec := [([0,1,2,3,4,5,351],[23],[0]),([1,2,3,4,5,56,95],[],[0]),([0,1,2,3,5,56,306],[],[0]),([0,1,2,3,4,56,202],[],[0]),([0,2,3,4,5,37,350],[],[0]),([0,2,3,4,5,37,59],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_14 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9 ++ v0Block6_10 ++ v0Block6_11 ++ v0Block6_12 ++ v0Block6_13 ++ v0Block6_14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩,v0Test6_10⟩,v0Test6_11⟩,v0Test6_12⟩,v0Test6_13⟩,v0Test6_14⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([0,1,2,3,4,5,30,51],[13,20,21],[0]),([0,1,2,3,4,5,30,60],[13,22,23],[0]),([0,1,2,3,4,5,30,61],[1],[0]),([0,1,2,3,4,5,52],[0,1,3,12,13,15,16,20,23,28,29,35,36,37],[0]),([0,1,2,3,4,5,53],[0,1,3,12,13,15,20,23,28,29],[0]),([0,1,2,3,4,5,7,69],[0,1,16,43,44],[0]),([0,1,2,3,4,5,78],[0,1,3,12,15,16,20,23,28,29,41,50],[0]),([0,1,2,3,4,5,7,83],[0,1,13,53,54],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,3,4,5,30,72],[8,12,13,15,16,17,18,23],[0]),([0,1,2,3,4,5,30,73],[1,13,20,33,57],[0]),([0,1,2,3,4,5,94],[0,1,3,8,13,14,16,20,23,28,29,58,59],[0]),([0,1,2,3,4,5,96],[0,1,3,8,12,14,15,20,23,28,29,60,61],[0]),([0,1,2,3,4,5,30,96],[1,8,61],[0]),([0,1,2,3,4,5,43,67],[6,16,20,45,63],[0]),([0,1,2,3,4,5,7,99],[0,1,16,43,65],[0]),([0,1,2,3,4,43,72],[1,9,12,22,23,63,64,68,69,70],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,101],[0,1,3,12,15,16,23,28,29,63,64,71],[0]),([0,1,2,3,4,5,48,66],[13,20,24,42],[0]),([0,1,2,3,4,5,7,103],[0,1,13,43,77],[0]),([0,1,2,3,4,5,104],[0,1,3,12,13,15,23,28,29,75,76,80],[0]),([0,1,2,3,4,5,90],[0,1,3,9,12,13,15,16,23,24,28,29,85,86,87],[0]),([0,1,2,3,4,5,91],[0,1,3,6,9,12,13,15,16,23,28,29,88,89],[0]),([0,2,3,4,5,18,107],[1,9,12,13,33,41,91,92,93,94],[0]),([0,1,2,3,4,5,8,74],[1,3,13,20,21,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,2,3,4,5,19,109],[1,3,12,13,22,99,100,101,102,103],[0]),([0,2,3,4,5,8,22,26],[3,95,108],[0]),([0,2,3,4,5,8,22,27],[22,109,110],[0]),([0,2,3,4,5,22,107],[1,6,9,13,15,33,52,94,110,111],[0]),([0,1,2,4,5,22,110],[1,9,13,16,52,95,112,113],[0]),([0,1,2,3,4,5,8,86],[1,3,12,13,20,33,95,114],[0]),([0,1,2,3,4,5,8,87],[0,1,3,16,33,115],[0]),([0,1,2,3,4,5,129],[0,1,6,9,12,15,20,23,28,29,52,116],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,5,22,129],[1,9,15,51,52,116],[0]),([0,2,3,4,5,23,109],[1,2,3,6,13,15,22,103,118,119,120],[0]),([0,1,2,3,4,5,142],[0,1,2,3,6,12,15,20,23,25,28,29,118,123],[0]),([0,1,3,4,5,8,25,30],[13,124],[0]),([0,1,3,4,5,8,25,38],[12,93,95,126],[0]),([0,1,3,4,5,8,113],[0,2,9,13,20,93,126,127,128,129],[0]),([0,1,2,3,4,5,25,110],[6,9,16,95],[0]),([0,1,2,3,4,5,8,135],[1,9,12,13,16,22,83,114,126],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,3,4,5,145],[0,1,3,12,15,16,23,28,29,125,133],[0]),([0,1,2,3,4,5,8,145],[0,9,12],[0]),([0,1,3,4,5,8,26,30],[7,8,13,14,95,126,134,136],[0]),([0,1,3,4,5,8,26,38],[12,93,95,126,137,138,139,140],[0]),([0,1,2,3,4,8,26,43],[12,69],[0]),([0,1,3,4,5,8,123],[0,3,13,23,93,126,141,142,143,144,145,146,147],[0]),([0,1,2,3,4,5,26,110],[1,3,5,6,16,93,95,113,148,149],[0]),([0,1,2,4,5,8,128],[3,16,23,126,150,151,152,153,154,155,156],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,2,3,4,5,8,128],[0,1,12,13,16,108,126,150,151,156],[0]),([0,1,2,3,4,5,130],[0,1,3,12,15,16,21,23,25,28,29,135,159],[0]),([0,1,2,3,4,5,8,130],[0,1,3,12,135,159],[0]),([0,1,3,4,5,8,27,30],[160],[0]),([0,1,3,4,5,8,27,38],[],[0]),([0,1,2,3,4,5,27,110],[6,16,23,95],[0]),([0,1,2,3,4,5,8,132],[1,16,109,156],[0]),([0,1,2,3,4,5,8,133],[23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,1,3,4,5,8,28,30],[7,8,164],[0]),([0,1,3,4,5,8,28,38],[137,138],[0]),([0,1,2,3,4,8,28,43],[12,33,69],[0]),([0,1,2,3,4,5,28,110],[3,16,33,95],[0]),([0,1,2,3,4,5,8,120],[0,1,33],[0]),([0,1,2,3,4,5,30,107],[0,1,7,9,13,169],[0]),([0,1,2,3,4,5,108],[0,1,9,12,13,15,20,23,28,29,170,171],[0]),([0,1,2,3,4,5,30,109],[0,3,7,8,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([0,1,2,3,4,5,116],[0,1,3,6,12,13,15,16,20,23,28,29],[0]),([0,1,3,4,5,8,30,34],[7,8,173],[0]),([0,1,3,4,5,8,30,37],[7,8,174],[0]),([0,1,3,4,5,8,30,54],[13,175],[0]),([0,1,3,4,5,8,30,56],[176],[0]),([0,1,2,3,4,5,8,37],[0,1,2,3,95,177],[0]),([0,1,2,4,5,30,110],[0,1,7,8,12,13,18,95,113,148,149,178],[0]),([0,1,2,3,4,5,30,111],[0,1,7,13,20,156,179],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([0,1,2,3,4,5,30,112],[0,7,13,23],[0]),([0,1,2,3,4,5,8,54],[1,13,20,21,95,180],[0]),([0,1,2,3,4,41,111],[1,12,13,20,182,187,188,189,190],[0]),([0,1,2,3,4,5,8,98],[0,1,2,3,13],[0]),([0,1,2,3,4,43,112],[1,12,13,23,63,69,191,192,193],[0]),([0,1,2,3,4,5,187],[0,1,3,6,9,12,15,20,21,28,29,195,198],[0]),([0,1,2,3,4,5,8,102],[0,1,3,12,13,21,199],[0]),([0,1,2,4,5,48,110],[1,13,16,23,75,76,95,113],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([0,1,2,3,4,5,190],[0,1,3,6,9,12,15,23,28,29,75,200],[0]),([0,1,2,3,4,5,182],[0,1,3,9,12,13,15,20,28,29],[0]),([0,1,2,3,4,5,183],[0,1,3,9,12,13,15,16,23,28,29,33],[0]),([0,2,3,4,5,9,22,27],[3],[0]),([0,1,2,3,4,5,9,86],[1,12,20,202],[0]),([0,1,2,3,4,5,197],[0,1,3,6,9,15,20,23,28,29,52,53,102,205],[0]),([0,1,2,3,4,5,204],[0,1,2,3,6,9,15,20,23,25,28,29,206],[0]),([0,1,3,4,5,9,25,30],[126],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([0,1,3,4,5,9,113],[0,2,9,13,20,93,126,129],[0]),([0,1,2,3,4,5,9,113],[2,129],[0]),([0,1,2,3,4,5,25,193],[6,9,16],[0]),([0,1,2,3,4,5,206],[0,1,2,3,9,15,16,23,28,29,208],[0]),([0,1,2,3,4,5,9,206],[0,2,9],[0]),([0,1,3,4,5,9,26,30],[7,8,14,126,202,209],[0]),([0,1,3,4,5,9,123],[0,3,21,23,126,141,142,143,144,145,146,147],[0]),([0,1,2,3,4,5,26,193],[1,3,5,6,9,12,16,202,211,212],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([0,1,2,4,5,9,128],[3,16,23,83,126,150,151,152,153,154,155,213],[0]),([0,1,2,3,4,5,207],[0,1,3,15,16,23,28,29,135,210,214],[0]),([0,1,3,4,5,9,27,30],[],[0]),([0,1,2,3,4,5,9,131],[21],[0]),([0,1,2,3,4,5,27,193],[3,6,9,16,23],[0]),([0,1,2,3,4,5,9,199],[23],[0]),([0,1,3,4,5,9,28,30],[],[0]),([0,1,2,3,4,5,28,193],[3,16,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([0,1,2,3,4,5,205],[0,1,3,6,9,12,15,16,20,22,23,28,29],[0]),([0,1,2,3,4,5,198],[0,1,3,9,12,15,16,20,23,28,29,33,52,53,221],[0]),([0,1,3,4,5,9,30,34],[],[0]),([0,1,3,4,5,9,30,37],[],[0]),([0,1,3,4,5,9,30,54],[126],[0]),([0,1,3,4,5,9,30,56],[],[0]),([0,1,2,3,4,5,209],[0,1,3,6,9,15,20,23,28,29,222],[0]),([0,1,2,3,4,5,211],[0,1,3,6,9,15,20,23,28,29,77],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([0,1,2,3,4,5,212],[0,1,3,9,12,15,16,20,23,28,29,33,77,225],[0]),([0,1,2,3,4,5,210],[0,1,3,6,9,12,15,16,20,23,28,29],[0]),([0,1,2,3,4,5,10,74],[1,20,33,54],[0]),([0,1,2,3,4,5,10,76],[1,3,54],[0]),([0,1,2,3,4,5,18,220],[1],[0]),([0,2,3,4,5,10,22,26],[3,15,54],[0]),([0,2,3,4,5,10,22,27],[54,110],[0]),([0,1,2,3,4,5,10,86],[1,15,16,20,21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Block7_15 : List NodeSpec := [([0,1,2,3,4,5,25,215],[9,13,83,228],[0]),([0,1,2,3,4,5,10,113],[1,13,54,93,129],[0]),([0,1,2,4,5,10,135],[0,2,9,16,20,83,114,231],[0]),([0,1,2,3,4,10,26,43],[228],[0]),([0,1,2,3,4,5,26,215],[1,3,5,13,83,228,232,233,234],[0]),([0,1,3,4,5,10,123],[3,13,23,102,141,142,143,145,146,147],[0]),([0,1,2,3,4,5,10,123],[0,1,13,54,141,142,210],[0]),([0,1,2,4,5,10,128],[0,3,23,83,150,151,152,153,154,155,213],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_15 = true := by decide +kernel
def v0Block7_16 : List NodeSpec := [([0,1,2,3,4,5,27,215],[13,22,23],[0]),([0,1,2,3,4,5,10,131],[1,13,54],[0]),([0,1,2,3,4,10,28,43],[228],[0]),([0,1,2,3,4,5,28,215],[3,13,33],[0]),([0,1,2,3,4,5,221],[0,1,9,12,13,15,16,20,23,28,29],[0]),([0,1,2,3,4,5,223],[0,1,3,12,13,15,16,20,22,23,28,29],[0]),([0,1,2,3,4,5,10,37],[1,2,3],[0]),([0,1,2,3,4,5,10,54],[1,20,21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_16 = true := by decide +kernel
def v0Block7_17 : List NodeSpec := [([0,1,2,3,4,5,10,98],[0,1,3,21,54],[0]),([0,1,2,3,4,5,43,222],[1],[0]),([0,1,2,3,4,5,10,102],[1,2,3,16],[0]),([0,1,2,3,4,5,225],[0,1,3,9,12,13,15,16,20,28,29],[0]),([0,1,2,3,4,5,224],[0,1,3,9,12,13,15,16,23,28,29,33],[0]),([0,1,2,3,4,5,12,74],[1,20,126],[0]),([0,1,2,3,4,5,231],[0,1,3,9,12,20,23,28,29,41,250,251],[0]),([0,1,2,3,4,5,233],[0,1,3,9,12,20,23,28,29,99,252,253],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_17 = true := by decide +kernel
def v0Block7_18 : List NodeSpec := [([0,1,2,3,4,5,25,228],[9,13,24],[0]),([0,1,2,4,5,12,135],[0,2,9,16,20,114,126,231,254],[0]),([0,1,2,3,4,5,238],[0,1,3,9,12,13,23,28,29,125,255,256],[0]),([0,1,2,3,4,12,26,43],[33,69,247],[0]),([0,1,2,3,4,5,26,228],[1,3,5,13,15,24,126,247,257,258],[0]),([0,1,3,4,5,12,123],[3,13,23,102,141,142,143,145,146,147],[0]),([0,1,2,4,5,12,128],[0,3,21,23,126,150,151,152,153,154,155,213],[0]),([0,1,2,3,4,5,239],[0,1,3,12,13,23,28,29,135,259],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_18 = true := by decide +kernel
def v0Block7_19 : List NodeSpec := [([0,1,2,3,4,5,27,228],[13,22,23],[0]),([0,1,2,3,4,12,28,43],[247],[0]),([0,1,2,3,4,5,28,228],[1,3,13,33,257],[0]),([0,1,2,3,4,5,234],[0,1,3,9,12,13,15,20,22,23,28,29,99,105,253,262],[0]),([0,1,2,3,4,5,232],[0,1,2,3,9,12,13,15,20,23,28,29,33,41,44,251],[0]),([0,1,2,3,4,5,241],[0,1,3,9,12,20,23,28,29,182,265],[0]),([0,1,2,3,4,5,12,98],[0,1,3,21,33,126],[0]),([0,1,2,3,4,5,240],[0,1,3,9,12,20,23,28,29,63,266],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_19 = true := by decide +kernel
def v0Block7_20 : List NodeSpec := [([0,1,2,3,4,5,243],[0,1,3,9,12,13,15,20,21,23,28,29,33,63,65],[0]),([0,1,2,3,4,5,242],[0,1,3,9,12,13,15,20,22,23,28,29,182,184,271],[0]),([0,1,2,3,4,5,18,244],[3,6,16,46,274],[0]),([0,1,2,3,4,5,13,69],[0,1,16,28,29,44,93],[0]),([0,1,2,3,4,5,246],[0,1,9,12,15,16,20,23,28,41,47,277,278,279],[0]),([0,1,2,3,4,5,19,244],[6,9,16,106,274],[0]),([0,1,2,3,4,5,13,85],[0,1,2,16,28,29,93,280],[0]),([0,1,2,3,4,5,248],[0,1,3,12,15,16,20,23,28,99,107,281,282,283],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_20 = true := by decide +kernel
def v0Block7_21 : List NodeSpec := [([0,1,2,3,4,5,22,237],[1,3,13,51,272,273,285],[0]),([0,1,2,3,4,5,13,83],[0,1,13,28,29,53,102,286],[0]),([0,1,2,3,4,5,250],[0,1,9,12,13,15,20,23,28,52,56,275,284,287,288,289],[0]),([0,1,2,3,4,5,23,237],[9,13,117,272,273],[0]),([0,1,2,3,4,5,13,71],[0,1,13,28,29,83,290],[0]),([0,1,2,3,4,5,253],[0,1,2,3,12,13,15,20,23,25,28,118,122,291,292,293],[0]),([0,1,2,3,4,5,25,237],[9,13,124,272],[0]),([0,1,2,3,4,5,13,113],[0,1,13,28,29,128,129],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_21 = true := by decide +kernel
def v0Block7_22 : List NodeSpec := [([0,1,2,3,4,5,256],[0,1,2,3,12,13,15,16,23,28,125,132,294,295,296],[0]),([0,1,2,3,4,5,13,256],[0,9,28],[0]),([0,1,2,3,4,5,26,237],[1,3,6,13,20,23,29,134,272,273,285,297],[0]),([0,1,3,4,5,13,123],[3,13,23,102,141,142,143,144,145,146,147],[0,1]),([0,1,2,3,4,5,13,123],[0,1,13,28,29,102,141,142,145,146,210],[0]),([0,1,2,3,4,5,257],[0,1,3,12,13,15,16,23,28,135,158,298,299],[0]),([0,1,2,3,4,5,13,257],[0,3,28,298,299],[0]),([0,1,2,3,4,5,27,237],[13,23,160,272],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_22 = true := by decide +kernel
def v0Block7_23 : List NodeSpec := [([0,1,2,3,4,5,27,244],[3,6,9,16,23,29,162,300],[0]),([0,1,2,3,4,5,30,235],[1,7,8,9,13,15,16,29,275,301,302],[0]),([0,1,2,3,4,5,247],[0,1,9,12,13,15,16,20,23,28,29,33,41,278],[0]),([0,1,2,3,4,5,251],[0,1,2,6,9,12,13,15,16,20,23,28,29,33,52,56,289,303],[0]),([0,1,2,3,4,5,30,236],[2,3,12,13,17],[0]),([0,1,2,3,4,5,249],[0,1,3,12,13,15,16,20,23,28,29,99,272,283,306],[0]),([0,1,2,3,4,5,254],[0,1,3,6,12,13,15,16,20,22,23,28,29,118,292],[0]),([0,1,2,3,4,5,260],[0,1,3,8,9,12,15,18,20,23,28,307,308,309,310],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_23 = true := by decide +kernel
def v0Block7_24 : List NodeSpec := [([0,1,2,3,4,5,30,260],[1,8,18,308,309],[0]),([0,1,2,3,4,5,245],[0,3,9,13,16,20,23,28,311,312,313,314],[0]),([0,1,2,3,4,5,18,264],[3,6,16,316],[0]),([0,1,2,3,4,5,15,69],[1,16,44,93],[0]),([0,1,2,3,4,5,266],[0,1,3,9,12,15,16,28,29,33,41,319,320],[0]),([0,1,2,3,4,5,22,263],[1,3,13,24,315,321],[0]),([0,1,2,3,4,5,15,83],[1,13,53,102],[0]),([0,1,2,3,4,5,268],[0,1,3,9,12,13,15,28,29,33,52,110,322],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_24 = true := by decide +kernel
def v0Block7_25 : List NodeSpec := [([0,1,2,3,4,5,30,261],[9,13,22],[0]),([0,1,2,3,4,5,267],[0,1,2,3,9,12,13,15,16,23,28,29,41,320],[0]),([0,1,2,3,4,5,269],[0,1,3,9,12,13,15,16,23,28,29,52,110],[0]),([0,1,2,3,4,5,30,262],[3,13,33],[0]),([0,1,2,3,4,5,271],[0,1,3,8,9,12,14,15,20,28,29,327,328],[0]),([0,1,2,3,4,5,30,271],[1,328],[0]),([0,1,2,3,4,5,265],[0,1,3,9,13,16,20,28,29,329,330,331],[0]),([0,1,2,3,4,5,43,264],[6,15,16,20,316],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_25 = true := by decide +kernel
def v0Block7_26 : List NodeSpec := [([0,1,2,3,4,5,15,99],[1,16,65,93],[0]),([0,1,2,3,4,5,272],[0,1,3,9,12,15,16,23,28,29,33,63,332],[0]),([0,1,2,3,4,5,48,263],[12,13,20,54,315],[0]),([0,1,2,3,4,5,30,273],[3,8,12,13,33],[0]),([0,1,2,3,4,5,274],[0,1,3,12,13,15,16,20,23,28,29,102,339,340,341,342],[0]),([0,1,2,3,4,5,275],[0,1,3,12,13,15,20,23,28,29,343,344],[0]),([0,1,2,3,4,5,30,277],[1,9,13,22,345],[0]),([0,1,2,3,4,5,30,280],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_26 = true := by decide +kernel
def v0Block7_27 : List NodeSpec := [([0,1,3,4,5,282],[2,3,12,33,102,272,358,359],[0]),([0,1,2,3,4,22,281],[9,12,23,24,33,53,102,110,364,365,366,367,368,369,370],[0]),([0,1,2,3,4,5,290],[0,1,3,9,12,15,20,23,28,29,33,53],[0]),([0,1,2,3,4,5,24,176],[9,15],[0]),([0,1,2,3,4,24,281],[9,12,23,33,102,365,366,367,368,369,370,373],[0]),([0,1,2,3,4,5,293],[0,1,3,12,15,20,23,28,29,33,362,373],[0]),([0,1,2,3,4,5,85],[0,1,3,9,12,15,16,20,23,28,29,53,280,376],[0]),([0,1,3,4,43,281],[12,21,22,23,33,64,272,379,380,381],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_27 = true := by decide +kernel
def v0Block7_28 : List NodeSpec := [([0,2,3,4,5,17,126],[3,6,13,15,20,33,110,275,362,379,386,387],[0]),([0,1,2,3,4,5,17,181],[3,9,22,388],[0]),([0,1,2,3,4,5,294],[0,1,9,12,15,20,22,28,29,33,362,379,384,385],[0]),([0,1,2,3,4,48,281],[9,12,15,22,23,76,77,83,365,366,367,369,370],[0]),([0,1,2,3,4,5,295],[0,1,3,9,12,15,20,23,28,29,33,76,77,379,391],[0]),([0,1,2,3,4,5,176,292],[9,16,20,23],[0]),([0,1,2,3,4,281,286],[9,12,23,83,365,366,367,368,369,370,393,394,395],[0,1]),([0,1,2,3,4,281,287],[9,12,22,23,83,365,366,367,368,369,370,396,397,398],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_28 = true := by decide +kernel
def v0Block7_29 : List NodeSpec := [([0,1,2,3,281,288],[21,23,33,272,369,399,400,401],[0]),([0,1,2,3,281,289],[21,23,33,272,369,370,402,403,404],[0]),([0,1,2,3,4,5,287],[0,1,3,9,12,15,20,23,28,29,368,396,397,398],[0]),([0,1,2,3,4,5,65,69],[0,1,2,16,40,44],[0]),([0,1,2,3,4,5,299],[0,1,3,9,12,15,20,23,28,29,33,44],[0]),([0,1,2,3,4,5,300],[0,1,3,12,15,20,23,28,29,33],[0]),([0,2,3,4,5,18,34],[9,12,13,16,33,414],[0]),([0,1,2,4,5,30,69],[0,3,7,12,13,18,22,44,290,415],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_29 = true := by decide +kernel
def v0Block7_30 : List NodeSpec := [([0,1,2,3,4,5,30,74],[3,9,13,20,33,156],[0]),([0,1,2,3,4,5,30,77],[13,22,23],[0]),([0,2,3,4,5,18,252],[2,9,12,13,15,33,290],[0]),([0,1,2,4,5,39,69],[3,12,13,22,44,102,290,418],[0]),([0,1,2,3,4,5,39,74],[13,15,20,83,420],[0]),([0,1,2,3,4,5,71],[0,1,3,9,12,13,15,20,23,28,29,44,290],[0]),([0,2,3,4,5,18,63],[9,12,13,23,37,93,421],[0]),([0,1,2,3,5,18,185],[13,23,29,93,272,422,423,424,425,426],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_30 = true := by decide +kernel
def v0Block7_31 : List NodeSpec := [([0,1,2,3,4,41,74],[3,12,13,20,129,420],[0]),([0,1,2,3,4,5,113],[0,1,3,9,12,13,15,16,20,23,28,29,129,427],[0]),([0,1,2,3,4,5,302],[0,1,3,9,12,15,20,23,28,29,33,428,429],[0]),([0,1,2,3,5,18,304],[15,23,29,33,93,272,435,436,437,438,439],[0]),([0,1,2,3,4,47,74],[3,13,16,20,33,420],[0]),([0,1,2,3,4,5,305],[0,1,3,9,12,15,23,28,29,33,44],[0]),([0,1,2,3,4,5,69],[0,1,3,9,12,15,16,20,23,28,29,44,290],[0]),([0,1,2,3,4,5,83],[0,1,3,9,12,13,15,20,23,28,29,53,280,286],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_31 = true := by decide +kernel
def v0Block7_32 : List NodeSpec := [([0,1,2,3,4,202],[3,13,16,20,43,126,275,447],[0]),([0,1,2,3,4,307],[3,13,16,21,23,448,449,450,451],[0]),([0,1,2,3,4,5,114],[0,1,3,12,13,15,16,20,23,28,29,276,420,455],[0]),([0,1,3,4,5,123],[3,13,23,102,141,144,145,210],[0]),([0,1,2,3,4,5,123],[0,1,3,12,13,15,16,23,28,29,141,144,145,210],[0]),([0,1,2,4,5,308],[3,13,16,21,23,275,459,460,461],[0]),([0,1,2,3,4,5,308],[0,1,3,12,13,15,16,21,23,28,29,275,459,460,461],[0]),([0,1,2,3,4,5,219],[0,1,3,12,13,15,20,28,29],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_32 = true := by decide +kernel
def v0Block7_33 : List NodeSpec := [([1,2,3,4,5,19,81],[1,3,16,51,470,471,472,473,474,475],[0]),([0,2,3,4,5,19,37],[3,12,13,16,22,476],[0]),([0,1,2,4,5,30,85],[0,7,9,12,13,18,33,53,280,376],[0]),([0,1,2,3,4,5,30,118],[3,13,23],[0]),([0,1,2,3,4,5,30,119],[3,9,13,20,22,33],[0]),([0,2,3,4,5,19,84],[3,12,13,15,22,53,477],[0]),([0,1,2,4,5,39,85],[9,12,13,33,53,102,280,376,418],[0]),([0,1,2,3,4,5,39,119],[15,20,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_33 = true := by decide +kernel
def v0Block7_34 : List NodeSpec := [([0,2,3,4,5,19,98],[3,12,13,20,102,482,485],[0]),([0,1,2,3,4,43,118],[9,12,13,23,64,69,486],[0]),([0,1,2,3,4,5,313],[0,1,3,12,15,23,28,29,33,76,482],[0]),([0,1,2,3,4,5,14,85],[16,28,29,280,487],[0]),([0,1,2,3,4,5,50,85],[2,9,16,20,23,28,29,93,102,280],[0]),([0,1,2,4,5,318],[2,9,13,16,20,276,501,502,503],[0]),([0,1,2,3,4,5,318],[0,1,2,9,12,13,15,16,20,28,29,276,501,502,503],[0]),([0,1,2,3,4,5,310],[0,1,3,9,12,13,15,16,21,23,28,29,156,506,507],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_34 = true := by decide +kernel
def v0Block7_35 : List NodeSpec := [([0,1,2,3,4,5,319],[0,1,9,12,13,15,16,21,23,28,29],[0]),([1,2,3,4,5,23,79],[1,3,5,6,12,50,83,118,513,514,515],[0]),([0,1,2,3,4,5,20,296],[9,12,411,518],[0]),([0,1,2,3,4,5,21,173],[3,15],[0]),([0,1,2,3,4,5,20,303],[33,432,521],[0]),([0,1,2,3,4,5,321],[0,1,3,12,15,23,28,29,33,432,517],[0]),([0,1,2,3,4,5,173,320],[12,16,20,22,23,272,275],[0]),([0,1,2,3,4,5,322],[0,1,3,12,15,20,23,28,29],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_35 = true := by decide +kernel
def v0Block7_36 : List NodeSpec := [([0,1,2,4,5,323],[2,3,15,33,102,275,526,527],[0]),([0,1,2,3,4,5,40,296],[33],[0]),([0,1,2,3,4,5,326],[0,1,9,12,15,20,28,29,411,480,531,532],[0]),([0,1,2,3,4,43,297],[9,12,15,22,23,64,65,69,535,536],[0]),([0,1,2,3,4,5,328],[0,1,3,9,12,15,20,23,28,29,33,64,65,532],[0]),([0,1,2,3,4,5,296,301],[13,20,23],[0]),([0,1,2,3,4,5,327],[0,1,3,9,12,15,20,23,28,29,539,540],[0]),([1,2,3,4,5,80,82],[0,3,16,21,22,52,543,544,545,546,547,548],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_36 = true := by decide +kernel
def v0Block7_37 : List NodeSpec := [([1,2,3,4,5,80,83],[0,3,16,21,22,52,102,543,544,545,548,549,550,551],[0]),([1,2,3,4,5,80,81],[0,16,21,22,43,51,52,543,544,545,548],[0]),([1,2,3,4,5,23,81],[1,3,16,51,83,118,470,471,472,473,474,475,552],[0]),([1,2,3,4,5,30,81],[1,3,6,8,16,22,470,471,472,473,474,475],[0]),([1,2,3,4,5,41,81],[1,3,5,16,22,43,188,470,471,472,473,474,475],[0]),([1,2,3,4,5,81,83],[1,3,16,22,43,51,470,471,472,473,474,475,553],[0]),([0,1,2,3,4,5,81,83],[0,1,2,13,51,53],[0]),([0,2,3,4,5,22,26,30],[3,15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_37 = true := by decide +kernel
def v0Block7_38 : List NodeSpec := [([0,2,3,4,22,26,41],[22,33,110,188],[0]),([0,2,3,4,5,22,27,30],[22,110],[0]),([0,2,3,4,5,22,27,38],[15,22,110],[0]),([0,2,3,4,5,22,34],[9,13,15,16,33,110,560,561],[0]),([0,1,3,4,5,30,83],[0,3,7,8,12,13,16,22,53,280,286,550],[0]),([0,1,2,3,4,5,30,86],[3,9,13,15,20,33],[0]),([0,1,2,3,4,5,30,88],[13,22,23],[0]),([0,2,3,4,5,22,151],[9,12,15,16,110,563],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_38 = true := by decide +kernel
def v0Block7_39 : List NodeSpec := [([0,1,3,4,5,38,83],[3,12,16,22,53,102,138,280,286],[0]),([0,1,2,3,4,5,38,86],[12,15,16,20,93,447],[0]),([0,1,2,3,4,5,38,88],[12,22,23,566],[0]),([0,1,2,3,4,5,329],[0,1,3,9,12,15,20,23,28,29,33,110,188,567,568],[0]),([0,1,2,3,4,42,86],[3,13,16,20,33,110,447,574],[0]),([0,1,2,3,4,5,331],[0,1,3,9,12,15,23,28,29,33,53,110],[0]),([0,1,2,3,4,5,134],[0,1,3,12,13,15,16,20,23,28,29,276,447,578,579],[0]),([0,2,3,4,5,23,26,30],[3,15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_39 = true := by decide +kernel
def v0Block7_40 : List NodeSpec := [([0,2,3,4,5,23,26,38],[3,15,22,93,120],[0]),([0,2,3,4,23,26,43],[22,33,69,120],[0]),([0,2,3,4,5,23,27,30],[15,22,120],[0]),([0,2,3,4,5,23,27,38],[15,22,120],[0]),([0,2,3,4,5,23,37],[3,13,15,16,22,120,177],[0]),([0,1,3,4,5,30,71],[0,7,8,9,12,13,16,33,44,290],[0]),([0,1,2,3,4,5,30,140],[3,13,16,17,18,23],[0]),([0,1,2,3,4,5,30,141],[3,9,13,15,16,20,22,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_40 = true := by decide +kernel
def v0Block7_41 : List NodeSpec := [([0,2,3,4,5,23,70],[3,12,15,16,44,120],[0]),([0,1,3,4,5,38,71],[9,12,16,33,44,83,138,290],[0]),([0,1,2,3,4,5,38,140],[12,16,22,23,93,564,565],[0]),([0,1,2,3,4,5,38,141],[12,15,20,33],[0]),([0,2,3,4,5,23,98],[3,13,15,20,33,120,590],[0]),([0,1,2,3,4,5,332],[0,1,3,12,15,23,28,29,33,64,590],[0]),([0,1,2,3,4,5,71,139],[13,28,29,121,275,290],[0]),([1,2,3,4,5,23,143],[1,5,6,12,83,118,123,127,206,515,592,593],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_41 = true := by decide +kernel
def v0Block7_42 : List NodeSpec := [([0,1,2,3,4,5,23,335],[9,12,13,28,272],[0]),([0,1,2,3,4,5,333],[0,1,3,9,12,13,15,16,21,23,28,29,601,602],[0]),([0,1,2,3,4,5,336],[0,1,3,12,15,23,28,29,33,373,571],[0]),([0,1,2,3,4,5,337],[0,1,3,12,15,20,23,28,29,608],[0]),([0,1,2,3,4,25,26,30],[3,9],[0]),([0,1,2,3,4,25,26,39],[],[0]),([0,1,2,3,4,26,113],[2,9,23,33,102,427,611],[0]),([0,1,2,3,4,338],[2,3,33,102,275,612,613],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_42 = true := by decide +kernel
def v0Block7_43 : List NodeSpec := [([0,2,3,4,5,25,27,30],[7,20,22,23],[0]),([0,2,3,4,5,25,27,38],[137],[0]),([0,2,3,4,5,27,135],[3,9,20,109,110,156,231,276],[0]),([0,1,2,3,4,5,27,30],[13,20,22,23],[0]),([1,2,3,4,5,25,339],[1,12,15,54,83,93,102,130,156,207,619,620],[0]),([0,1,3,4,5,29,113],[9,13,16,20,93,102,129],[0,1]),([0,1,3,4,5,25,29,113],[9,12,93,102,129],[0,1]),([0,1,2,3,4,5,340],[0,1,3,9,12,15,23,28,29,102,156],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_43 = true := by decide +kernel
def v0Block7_44 : List NodeSpec := [([0,1,2,3,4,5,25,340],[12,102,156],[0]),([0,1,2,3,4,5,29,340],[9,12,15,83,93],[0,1]),([0,1,2,3,4,5,29,343],[12,15,83,93,207],[0]),([0,2,3,4,5,25,30,34],[3,9,13,33],[0]),([0,2,3,4,5,25,30,37],[9,13,22],[0]),([0,1,2,3,4,5,30,146],[],[0]),([0,1,2,3,4,5,147],[0,1,3,13,16,23,28,29,93,126,623,624],[0]),([0,1,2,3,4,5,25,147],[3,23,124,125,131,132],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_44 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_44 = true := by decide +kernel
def v0Block7_45 : List NodeSpec := [([0,1,2,3,4,5,148],[0,1,3,12,15,23,28,29,625,626],[0,1]),([0,1,2,3,4,5,25,148],[3,13,23],[0]),([0,1,2,3,4,5,30,148],[9,625,626],[0]),([0,1,2,3,4,5,27,38],[12,22,23],[0]),([0,1,2,4,5,38,135],[9,13,16,20,114,126],[0,1]),([0,1,2,4,5,25,38,135],[9,15],[0]),([0,1,2,4,5,25,38,144],[9,16,627],[0]),([0,1,2,3,4,5,25,30],[3,9,13,20,23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_45 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_45 = true := by decide +kernel
def v0Block7_46 : List NodeSpec := [([0,1,2,3,4,5,154],[0,1,3,9,12,13,15,16,23,28,29,93,102,207,628],[0]),([0,1,2,3,4,5,25,154],[12,102],[0]),([0,1,2,3,4,5,62,113],[0,1,9,13,35,129],[0]),([0,1,2,3,4,5,155],[0,1,9,12,13,16,20,28,29,126],[0]),([0,1,2,3,4,5,113,135],[12,13,15,16,114,129],[0]),([0,1,2,3,4,5,25,155],[9,12,15,16,93],[0]),([0,1,2,3,4,5,113,156],[3,9,129],[0]),([0,1,2,3,4,5,144,156],[12,15,627],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_46 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_46 = true := by decide +kernel
def v0Block7_47 : List NodeSpec := [([0,1,2,3,4,5,25,149],[3,9,13,15,16,20,23,207],[0,1]),([1,2,3,4,5,26,30,121],[3,8,54,126,634],[0]),([1,3,4,5,121,122],[3,22,23,33,156,275,635,636,637],[0]),([1,2,3,4,5,121,122],[0,3,21,22,23,33,126,135,156,275,632,633,635,636,637,638],[0]),([1,3,4,5,121,123],[3,23,102,141,156,275,639],[0]),([1,2,3,4,5,121,123],[0,3,21,23,102,126,135,141,156,275,632,633,635,638,639],[0]),([1,2,4,5,121,127],[3,23,33,54,275,633,640,641],[0]),([1,2,4,5,121,128],[3,23,102,126,150,156,275,642],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_47 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_47 = true := by decide +kernel
def v0Block7_48 : List NodeSpec := [([1,2,3,4,5,121,128],[0,3,21,23,102,126,135,150,156,275,632,633,635,638,642],[0]),([1,2,3,5,121,124],[3,23,102,156,632,643],[0]),([1,2,3,5,121,125],[3,23,102,156,487,632,634,638,644],[0]),([1,2,3,4,5,30,89],[1,3,5,6,8,14,21,23,102,645,646,647],[0]),([1,2,3,4,5,26,30,89],[3,6,7,24,648],[0]),([1,3,4,5,89,122],[3,21,22,23,24,102,275,649,650],[0]),([1,3,4,5,89,123],[3,21,23,102,142,156,275,651],[0]),([1,2,3,4,5,89,123],[1,3,5,6,21,23,84,102,142,156,275,646],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_48 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_48 = true := by decide +kernel
def v0Block7_49 : List NodeSpec := [([1,2,4,5,89,127],[3,6,21,23,33,275,652,653],[0]),([1,2,4,5,89,128],[3,21,23,102,151,156,275,654],[0]),([1,2,3,4,5,89,128],[1,3,5,21,23,84,102,151,156,275,646],[0]),([1,2,3,5,89,125],[3,5,23,24,102,655,656],[0]),([0,1,2,3,4,26,27,30],[3,7],[0]),([1,2,3,4,5,26,339],[1,5,12,15,54,83,102,108,135,156,210,619,620],[0]),([0,1,3,4,5,29,123],[3,13,16,23,102,141,142,143,144,145,146,147,210],[0,1]),([0,1,2,3,4,5,345],[0,1,3,12,15,23,28,29,102,108,210],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_49 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_49 = true := by decide +kernel
def v0Block7_50 : List NodeSpec := [([0,1,3,4,5,26,30,122],[3,13,24,83,272,392],[0]),([0,1,3,4,5,30,123],[3,8,13,15,23,93,128,141,142,143,144,145,146,147,210],[0]),([0,1,3,4,5,26,30,123],[3,12,13,93,108,128],[0,1]),([0,1,2,3,4,5,158],[0,1,3,9,12,15,20,23,28,29,660,661],[0,1]),([0,1,2,3,4,5,26,158],[13,108,210],[0,1]),([0,1,2,3,4,5,30,158],[3,12,15,660,661],[0]),([0,1,2,3,4,5,161],[0,1,3,9,13,16,20,23,28,29,93,126,662,663],[0]),([0,1,2,3,4,5,26,161],[13,16,83,93,126,128],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_50 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_50 = true := by decide +kernel
def v0Block7_51 : List NodeSpec := [([0,1,2,3,4,5,30,162],[7,8,12,15,17,18],[0]),([0,1,3,4,5,38,123],[3,13,15,23,102,138,141,142,143,145,146,147,210],[0]),([0,1,2,4,5,38,128],[3,13,16,22,23,126,150,151,152,153,154,155,213],[0]),([0,1,2,3,4,5,26,30],[3,7,8,12,13,15,16,17,18],[0]),([0,1,2,3,4,5,163],[0,1,3,12,13,15,16,23,28,29,93,102,210,664],[0]),([0,1,4,5,122,127],[3,21,22,23,33,275,659,666,667,668],[0]),([0,1,3,4,5,122,127],[3,12,21,22,23,33,275,637,649,659,665,666,667,668,669],[0]),([0,1,4,5,122,128],[3,21,22,23,83,213,275,670,671],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_51 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_51 = true := by decide +kernel
def v0Block7_52 : List NodeSpec := [([0,1,3,4,5,122,128],[3,12,21,22,23,83,213,275,637,649,659,665,669,670,671],[0]),([0,1,3,4,5,26,122,159],[3,24,83,272,392,659],[0]),([0,1,3,4,5,122,123],[3,12,23,33,83,102,141,142,144,145,146,210,637,649,659,665,669],[0]),([0,1,2,3,4,5,122,127],[3,12,15,22,23,33,659,668],[0,1]),([0,1,2,4,5,122,128],[3,16,21,22,23,83,150,151,153,154,213,275,670,671],[0]),([0,1,2,3,4,5,26,159],[3,12,13,15,16,24,126,210,272,392],[0,1]),([0,1,3,4,5,105,123],[3,23,85,102,141,142,143,144,145,146,147],[0]),([0,1,3,4,5,106,123],[3,13,23,85,93,141,142,143,144,145,146,147],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_52 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_52 = true := by decide +kernel
def v0Block7_53 : List NodeSpec := [([0,1,3,4,5,123,164],[3,13,23,33,93,128,141,142,143,144,145,146,147],[0]),([0,1,3,4,5,123,165],[3,13,23,93,102,141,142,143,144,145,146,147,210],[0]),([0,1,3,4,5,123,166],[3,13,23,93,102,141,142,143,144,145,146,147,210],[0]),([0,1,3,4,5,123,161],[3,13,23,93,102,128,141,142,143,144,145,146,147,663],[0]),([0,1,3,4,5,123,167],[3,23,128,141,142,143,144,145,146,147],[0]),([0,1,3,4,5,123,168],[3,23,93,141,142,143,144,145,146,147],[0]),([0,1,2,3,4,5,165],[0,1,3,12,13,16,23,28,29,126,144],[0]),([0,1,4,5,123,128],[3,21,23,102,156,275,673,674],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_53 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_53 = true := by decide +kernel
def v0Block7_54 : List NodeSpec := [([0,1,3,4,5,123,128],[3,13,21,23,102,141,142,144,145,146,156,210,275,673,674],[0]),([0,1,3,4,5,26,123,161],[83,93,128],[0,1]),([0,1,2,3,4,5,123,128],[12,13,15,16,102,108,156,210],[0]),([0,1,2,3,4,27,28,30],[3,33],[0]),([0,1,2,3,4,27,28,39],[],[0]),([1,2,3,4,5,27,339],[1,12,15,54,83,93,102,109,156,215,619,620],[0]),([0,1,2,3,4,5,25,29],[9,12,15,83,93,124,125,131,132],[0]),([0,1,2,3,5,27,342],[12,15,29,83,93,102,109,156,215,392,677,678],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_54 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_54 = true := by decide +kernel
def v0Block7_55 : List NodeSpec := [([0,1,2,3,4,27,30,54],[13,23],[0]),([0,1,2,3,4,27,30,56],[13,20,23],[0]),([0,1,2,3,4,5,30,58],[22],[0]),([0,1,2,3,4,5,30,169],[23],[0]),([0,1,2,3,4,5,25,38],[9,12,15,16,93],[0]),([0,1,2,3,4,5,208],[0,1,9,12,13,16,22,23,28,29],[0]),([0,1,2,3,4,5,170],[0,1,9,12,13,15,16,22,23,28,29,683],[0]),([0,1,2,3,4,5,32,34],[43],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_55 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_55 = true := by decide +kernel
def v0Block7_56 : List NodeSpec := [([0,1,2,3,4,5,32,37],[2],[0]),([0,1,2,3,4,5,30,174],[0,1,2,3,9,13],[0]),([0,1,2,3,4,5,30,177],[0,3,9,13],[0]),([0,1,2,3,4,5,32,54],[21],[0]),([0,1,2,3,4,5,32,56],[],[0]),([0,1,2,3,4,5,30,191],[0,1,13,20,23],[0]),([0,1,2,3,4,5,30,192],[0,13,20,23],[0]),([0,1,2,3,4,5,33,34],[0,1,7,9,54,126],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_56 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_56 = true := by decide +kernel
def v0Block7_57 : List NodeSpec := [([0,1,2,3,4,5,33,37],[0,1,3,7,54,126],[0]),([0,1,2,3,4,5,33,54],[0,1,7,20,54,126],[0]),([0,1,2,3,4,5,33,56],[0,1,7,23,54,126],[0]),([0,1,2,3,4,5,30,34],[3,9,13],[0]),([0,2,3,4,5,34,35],[13,16,93,691],[0]),([0,1,2,3,4,5,34,35],[33,173,690],[0]),([0,1,2,3,4,5,34,37],[12,13],[0]),([0,1,2,3,4,5,34,54],[3,9,20,23],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_57 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_57 = true := by decide +kernel
def v0Block7_58 : List NodeSpec := [([0,1,2,3,4,5,34,55],[9,13],[0]),([0,1,2,3,4,5,30,160],[3,7,8,12,13,15,16,17,18,20,23],[0,1]),([0,1,2,3,4,5,30,178],[3,20,23,33],[0]),([0,1,2,3,4,5,30,37],[3,9,13],[0]),([1,2,3,4,5,30,95],[1,3,5,8,13,14,16,22,58,515],[0]),([0,1,2,3,5,30,306],[3,5,13,14,18,22,29,446,693,694,695],[0]),([0,1,2,3,4,5,35,56],[23,176,696],[0,1]),([0,1,2,3,4,30,202],[3,13,16,20,43,93,126,128,275,447],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_58 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_58 = true := by decide +kernel
def v0Block7_59 : List NodeSpec := [([0,1,2,3,4,5,30,202],[3,9,13,20,23],[0]),([0,1,2,3,4,30,307],[3,13,16,22,23,33,93,126,128,448,449,450,451],[0]),([0,1,2,3,4,5,30,307],[13,20,22,23],[0]),([0,2,3,4,5,36,37],[13,16,22],[0]),([0,1,2,3,4,5,36,37],[],[0]),([0,1,2,3,4,5,30,316],[3,13,20,23],[0]),([0,1,2,3,4,5,30,317],[3,9,13,20,22,23],[0]),([0,1,2,3,4,5,37,56],[3,23],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_59 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_59 = true := by decide +kernel
def v0Block7_60 : List NodeSpec := [([0,1,2,3,4,5,30,179],[13,20,22,23],[0]),([0,1,2,3,4,5,30,150],[9,20,23],[0,1]),([0,1,2,3,4,5,11,100],[0,6,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_60 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_60 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14 ++ v0Block7_15 ++ v0Block7_16 ++ v0Block7_17 ++ v0Block7_18 ++ v0Block7_19 ++ v0Block7_20 ++ v0Block7_21 ++ v0Block7_22 ++ v0Block7_23 ++ v0Block7_24 ++ v0Block7_25 ++ v0Block7_26 ++ v0Block7_27 ++ v0Block7_28 ++ v0Block7_29 ++ v0Block7_30 ++ v0Block7_31 ++ v0Block7_32 ++ v0Block7_33 ++ v0Block7_34 ++ v0Block7_35 ++ v0Block7_36 ++ v0Block7_37 ++ v0Block7_38 ++ v0Block7_39 ++ v0Block7_40 ++ v0Block7_41 ++ v0Block7_42 ++ v0Block7_43 ++ v0Block7_44 ++ v0Block7_45 ++ v0Block7_46 ++ v0Block7_47 ++ v0Block7_48 ++ v0Block7_49 ++ v0Block7_50 ++ v0Block7_51 ++ v0Block7_52 ++ v0Block7_53 ++ v0Block7_54 ++ v0Block7_55 ++ v0Block7_56 ++ v0Block7_57 ++ v0Block7_58 ++ v0Block7_59 ++ v0Block7_60
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩,v0Test7_15⟩,v0Test7_16⟩,v0Test7_17⟩,v0Test7_18⟩,v0Test7_19⟩,v0Test7_20⟩,v0Test7_21⟩,v0Test7_22⟩,v0Test7_23⟩,v0Test7_24⟩,v0Test7_25⟩,v0Test7_26⟩,v0Test7_27⟩,v0Test7_28⟩,v0Test7_29⟩,v0Test7_30⟩,v0Test7_31⟩,v0Test7_32⟩,v0Test7_33⟩,v0Test7_34⟩,v0Test7_35⟩,v0Test7_36⟩,v0Test7_37⟩,v0Test7_38⟩,v0Test7_39⟩,v0Test7_40⟩,v0Test7_41⟩,v0Test7_42⟩,v0Test7_43⟩,v0Test7_44⟩,v0Test7_45⟩,v0Test7_46⟩,v0Test7_47⟩,v0Test7_48⟩,v0Test7_49⟩,v0Test7_50⟩,v0Test7_51⟩,v0Test7_52⟩,v0Test7_53⟩,v0Test7_54⟩,v0Test7_55⟩,v0Test7_56⟩,v0Test7_57⟩,v0Test7_58⟩,v0Test7_59⟩,v0Test7_60⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,2,3,4,5,6,30],[0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22],[0]),([0,1,2,3,4,5,44],[0,1,2,3,5,6,10,12,13,15,20,22,23,24,25,26,27,28,29],[0]),([0,1,2,3,4,5,49],[0,1,2,3,5,6,11,12,15,16,20,22,23,25,28,29,30,31],[0]),([0,1,2,3,4,5,51],[0,1,3,5,6,9,12,15,20,23,24,28,29,32,33,34],[0]),([0,1,2,3,4,5,60],[0,1,3,5,6,9,12,15,22,23,24,28,29,33,38,39],[0]),([0,1,2,3,4,5,7,18],[0,1,3,9,12,21,33,40,41,42,43,44,45,46,47,48,49],[0]),([0,1,2,3,4,5,7,22],[0,1,3,9,15,21,33,42,43,45,48,49,51,52,53,54,55,56],[0]),([0,1,2,3,4,5,7,30],[0,1,3,6,7,8,9,12,13,14,15,16,17,18,21,22,42,45,48,49],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,1,2,3,4,5,7,43],[0,1,3,9,12,13,20,21,22,23,33,42,45,48,49,62,63,64,65,66,67],[0]),([0,1,2,3,4,5,66],[0,1,5,6,9,12,13,15,20,23,24,28,29,33,42,43,72,73],[0]),([0,1,2,3,4,5,7,48],[0,1,3,9,15,16,20,21,22,23,33,42,45,48,49,74,75,76,77,78,79],[0]),([0,1,2,3,4,5,67],[0,1,5,6,9,12,15,16,20,23,24,28,29,33,43,45,81,82,83],[0]),([0,1,2,3,4,5,72],[0,1,3,5,6,9,12,15,23,24,28,29,33,70,84],[0]),([0,1,2,3,4,5,73],[0,1,3,5,6,9,12,15,20,24,28,29,33,57,90],[0]),([0,1,2,3,4,5,8,18],[0,1,3,9,12,13,21,22,33,40,41,44,46,47,93,95,96,97],[0]),([0,1,2,3,4,5,8,19],[0,1,3,9,12,13,21,22,25,33,93,95,96,97,98,99,104,105,106,107],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,8,22],[0,1,2,3,6,9,12,13,15,16,21,22,33,51,52,55,56,95,96,97],[0]),([0,1,2,3,4,5,8,23],[0,1,2,3,6,9,12,13,15,16,21,22,25,33,95,96,97,117,118,121,122],[0]),([0,1,2,3,4,5,8,25],[0,1,2,3,9,12,13,20,21,22,23,25,95,96,97,124,125,130,131,132],[0]),([0,1,2,3,4,5,8,26],[0,1,2,3,5,6,9,12,13,20,21,23,25,95,96,97,108,134,135,157,158],[0]),([0,1,2,3,4,5,8,27],[0,1,2,3,9,12,13,20,21,22,23,95,96,97,109,160,161,162,163],[0]),([0,1,2,3,4,5,8,28],[0,1,2,3,9,12,13,20,21,23,25,33,95,96,97,164,165,166,167,168],[0]),([0,1,2,3,4,5,107],[0,1,5,6,9,12,15,20,23,28,29,33,92,94,169],[0]),([0,1,2,3,4,5,109],[0,1,3,5,6,12,15,20,22,23,28,29,101,103,172],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,3,4,5,8,30],[0,6,7,8,12,13,14,15,95,136],[0]),([0,1,2,3,4,5,8,30],[0,1,2,7,8,12,13,14,15,16,17,18,21,95,96,97,136],[0]),([0,1,3,4,5,8,38],[0,6,12,15,95,137,138,139,140],[0]),([0,1,2,3,4,5,8,41],[0,1,2,5,12,13,20,21,22,23,25,33,93,95,96,97,181,182,183,184,185,186],[0]),([0,1,2,3,4,5,8,43],[0,1,2,12,13,20,22,23,33,62,63,65,66,67,93,95,96,97],[0]),([0,1,2,3,4,5,8,46],[0,1,2,6,12,13,15,16,20,21,22,23,25,33,95,96,97,194,195,196,197],[0]),([0,1,2,3,4,5,8,48],[0,1,2,6,12,13,15,16,20,21,22,23,25,33,74,75,78,79,95,96,97,156],[0]),([0,1,2,3,4,5,110],[0,1,3,5,6,9,12,16,20,23,28,29,93,95,113,148,149],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,111],[0,1,3,5,6,9,12,15,20,22,28,29,179,189,190],[0]),([0,1,2,3,4,5,112],[0,1,3,5,6,9,12,15,23,28,29,33,192,193,201],[0]),([0,1,2,3,4,5,9,22],[0,1,2,3,6,9,12,15,16,21,22,33,51,52,53,55,56,102,202,203,204],[0]),([0,1,2,3,4,5,9,23],[0,1,2,3,6,9,12,15,16,21,22,25,33,83,117,118,121,122,202,203,204,206],[0]),([0,1,2,3,4,5,9,25],[0,1,2,3,9,12,20,21,23,25,83,124,125,130,131,132,202,203,204,207],[0]),([0,1,2,3,4,5,9,26],[0,1,2,3,5,6,9,12,20,21,22,23,25,33,83,102,108,134,135,157,158,202,203,204,210],[0]),([0,1,2,3,4,5,9,27],[0,1,2,3,9,12,20,21,22,23,83,109,160,161,162,163,202,203,204,215],[0]),([0,1,2,3,4,5,9,28],[0,1,2,3,9,12,20,21,23,25,33,102,164,165,166,167,168,202,203,204,216],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,200],[0,1,3,5,6,12,15,20,22,23,28,29,217,218],[0]),([0,1,2,3,4,5,201],[0,1,5,9,12,15,20,23,28,29,33,219,220],[0]),([0,1,3,4,5,9,30],[0,6,7,8,12,14,15,54,126,202,209],[0]),([0,1,2,3,4,5,9,46],[0,1,2,6,12,15,16,20,21,22,23,25,33,83,194,195,196,197,202,203,204,222],[0]),([0,1,2,3,4,5,9,48],[0,1,2,6,12,15,16,20,21,22,23,25,33,74,75,77,78,79,83,102,202,203,204],[0]),([0,1,2,3,4,5,193],[0,1,3,5,6,9,12,16,20,23,28,29,202,211,212],[0]),([0,1,2,3,4,5,195],[0,1,3,5,9,12,15,23,28,29,33,223,224],[0]),([0,1,2,3,4,5,196],[0,1,3,5,6,9,12,15,20,22,28,29,226,227],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,10,18],[0,1,2,3,9,12,13,15,16,21,22,33,40,41,46,47,54,228,229,230],[0]),([0,1,2,3,4,5,10,19],[0,1,2,3,9,12,13,15,16,21,22,24,25,33,54,98,99,106,107,228,229,230],[0]),([0,1,2,3,4,5,10,22],[0,1,3,9,15,16,21,33,51,52,53,54,55,56,83,228,229,230],[0]),([0,1,2,3,4,5,10,23],[0,1,2,3,9,15,16,21,25,33,54,83,117,118,121,122,206,228,229,230],[0]),([0,1,2,3,4,5,10,25],[0,1,2,3,9,15,16,20,21,23,25,54,124,125,131,132,207,228,229,230],[0]),([0,1,2,3,4,5,10,26],[0,1,2,3,5,9,15,16,20,21,23,24,25,54,134,135,157,158,210,228,229,230],[0]),([0,1,2,3,4,5,10,27],[0,1,2,3,9,15,16,20,21,23,54,160,161,162,163,215,228,229,230],[0]),([0,1,2,3,4,5,10,28],[0,1,2,3,9,15,16,20,21,23,25,33,54,164,165,167,168,216,228,229,230],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,213],[0,1,5,9,12,15,20,23,28,29,33,54,235,236,237],[0]),([0,1,2,3,4,5,214],[0,1,3,5,12,15,20,22,23,28,29,54,238,239,240],[0]),([0,1,2,3,4,5,10,30],[0,1,2,7,8,12,13,15,16,17,18,21,54,228,229,230],[0]),([0,1,2,3,4,5,10,41],[0,1,2,5,12,13,15,16,20,21,22,23,24,25,33,54,181,182,185,186,228,229,230],[0]),([0,1,2,3,4,5,10,43],[0,1,2,12,13,15,16,20,21,22,23,25,33,54,62,63,66,67,228,229,230],[0]),([0,1,2,3,4,5,215],[0,1,3,5,9,12,13,20,23,28,29,54,228,232,233,234],[0]),([0,1,2,3,4,5,10,46],[0,1,2,15,16,20,23,25,33,54,83,194,195,196,197,222,228,229,230],[0]),([0,1,2,3,4,5,10,48],[0,1,2,15,16,20,23,33,54,74,75,77,78,79,83,228,229,230],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,2,3,4,5,217],[0,1,3,5,9,12,15,20,22,28,29,54,241,242,243],[0]),([0,1,2,3,4,5,218],[0,1,3,5,9,12,15,23,28,29,33,54,244,245,246],[0]),([0,1,2,3,4,5,12,18],[0,1,2,3,9,12,13,15,21,22,33,40,41,46,47,93,126,247,248,249],[0]),([0,1,2,3,4,5,12,19],[0,1,2,3,9,12,13,15,21,22,24,25,33,98,99,106,107,126,247,248,249],[0]),([0,1,2,3,4,5,12,25],[0,1,2,3,9,15,20,21,23,25,93,124,125,126,130,131,132,207,247,248,249],[0]),([0,1,2,3,4,5,12,26],[0,1,2,3,5,9,15,20,21,23,24,25,33,93,108,126,134,135,157,158,210,247,248,249],[0]),([0,1,2,3,4,5,12,27],[0,1,2,3,9,15,20,21,22,23,93,109,126,160,161,162,163,215,247,248,249],[0]),([0,1,2,3,4,5,12,28],[0,1,2,3,9,15,20,21,23,25,33,93,126,164,165,167,168,216,247,248,249],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,2,3,4,5,226],[0,1,3,5,12,15,20,22,23,24,28,29,260,261],[0]),([0,1,2,3,4,5,227],[0,1,5,9,12,15,20,23,24,28,29,33,263,264],[0]),([0,1,2,3,4,5,12,41],[0,1,2,5,12,13,15,20,21,22,23,24,25,33,126,181,182,185,186,247,248,249],[0]),([0,1,2,3,4,5,12,43],[0,1,2,12,13,15,20,21,22,23,25,33,62,63,66,67,93,126,247,248,249],[0]),([0,1,2,3,4,5,228],[0,1,3,5,9,12,13,15,20,23,24,28,29,247,257,258],[0]),([0,1,2,3,4,5,229],[0,1,3,5,9,12,15,23,28,29,33,267,268],[0]),([0,1,2,3,4,5,230],[0,1,3,5,9,12,15,20,22,28,29,269,270],[0]),([0,1,2,3,4,5,13,18],[0,1,2,3,9,12,13,21,22,28,29,33,40,41,44,46,47,272,273,274,275,276],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,3,4,5,13,19],[0,1,2,3,9,12,13,21,22,25,28,29,33,98,99,105,106,107,272,273,274,276],[0]),([0,1,2,3,4,5,13,22],[0,1,2,3,6,9,15,16,21,22,28,29,33,51,52,53,55,56,273,274,275,276,284],[0]),([0,1,2,3,4,5,13,23],[0,1,2,3,6,9,15,16,21,22,25,28,29,33,117,118,121,122,206,273,274,276],[0]),([0,1,2,3,4,5,13,25],[0,1,2,3,9,20,21,23,28,29,124,125,130,131,132,207,273,274,275],[0,1]),([0,1,2,3,4,5,13,26],[0,1,2,3,6,9,20,21,22,23,25,28,29,33,108,134,135,157,158,210,272,273,274,275,284],[0,1]),([0,1,2,3,4,5,13,27],[0,1,2,3,9,20,21,22,23,28,29,109,160,161,162,163,215,273,274,284],[0]),([0,1,2,3,4,5,235],[0,1,6,9,12,15,20,23,28,29,33,272,301,302],[0]),([0,1,2,3,4,5,236],[0,1,3,6,12,15,20,22,23,28,272,304,305],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,1,2,3,4,5,13,30],[0,1,2,7,8,12,13,15,16,17,18,21,28,29,272,273,274,275,276],[0,1]),([0,1,2,3,4,5,237],[0,1,3,6,9,13,15,20,23,28,29,272,273,285,297],[0,1]),([0,1,2,3,4,5,15,18],[0,1,3,9,12,13,20,22,23,33,40,41,44,46,47,315,316,317,318],[0]),([0,1,2,3,4,5,15,22],[0,1,3,9,15,16,20,22,23,33,51,52,53,55,56,110,315,316,317,318],[0]),([0,1,2,3,4,5,261],[0,1,3,5,6,9,12,15,23,24,28,29,33,323,324],[0]),([0,1,2,3,4,5,262],[0,1,3,5,6,9,12,15,23,28,29,33,102,325,326],[0]),([0,1,2,3,4,5,15,30],[0,1,6,7,8,12,13,14,15,16,17,18,20,22,23,33,315,316,317,318],[0]),([0,1,2,3,4,5,15,43],[0,1,12,20,23,33,62,63,65,66,67,315,316,317,318],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,3,4,5,263],[0,1,3,5,6,9,12,13,15,23,24,28,29,33,315,321,333],[0]),([0,1,2,3,4,5,15,48],[0,1,15,20,23,33,54,74,75,77,78,79,156,315,316,317,318],[0]),([0,1,2,3,4,5,264],[0,1,3,5,6,9,12,15,16,23,24,28,29,33,83,316,334,335],[0]),([0,1,2,3,4,5,273],[0,1,3,5,6,12,15,20,21,23,25,28,29,102,337,338],[0]),([0,1,2,3,4,5,277],[0,1,3,5,6,9,12,15,20,21,22,23,24,28,29,345,346],[0]),([0,1,2,3,4,5,16,30],[0,1,7,8,12,13,14,15,16,17,18,20,21,22,23,33,336,347,348,349],[0]),([0,1,2,3,4,5,278],[0,1,3,5,6,9,12,13,15,20,21,22,24,25,28,29,347,350,351],[0]),([0,1,2,3,4,5,279],[0,1,3,5,6,9,12,15,16,20,21,22,25,28,29,348,352,353],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,3,4,5,17,18],[2,3,12,33,272,356,357],[0]),([0,1,2,3,4,5,17,22],[3,9,12,15,16,22,24,33,51,52,53,55,56,102,354,355,360,361,362,363],[0]),([0,1,2,3,4,5,17,24],[3,9,12,15,22,33,102,354,355,361,362,363,371,372,373,374,375],[0]),([0,1,2,3,4,5,19],[0,1,3,9,12,15,20,23,28,29,33,98,105,106],[0]),([0,1,3,4,5,17,43],[3,12,22,23,25,33,64,272,377,378,379],[0]),([0,1,2,3,4,5,17,45],[3,9,12,15,20,22,23,33,354,355,361,362,363,379,382,383,384,385,389,390],[0,1]),([0,1,2,3,4,5,17,48],[3,9,12,15,16,20,22,23,33,74,75,76,77,78,79,83,354,355,361,362,363,379],[0]),([0,1,2,3,4,5,176],[0,1,2,9,12,15,16,20,23,24,25,28,29,33,126,272,392],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Block8_14 : List NodeSpec := [([0,1,2,3,4,281],[2,9,12,21,23,24,33,272,365,369],[0]),([0,1,2,3,4,5,281],[0,1,3,9,12,15,21,23,28,29,33,272,365,369],[0,1]),([0,1,2,3,4,171],[2,9,12,20,22,24,33,272,392],[0]),([0,1,2,3,4,5,171],[0,1,2,3,9,12,15,20,25,28,29,33,272,392],[0]),([0,1,2,3,4,5,18,65],[0,1,2,3,5,6,22,33,40,41,43,44,46,47,405,406],[0]),([0,1,3,4,5,18,19],[0,2,3,9,12,33,40,98,275,407,408],[0]),([0,1,2,3,4,5,18,19],[3,9,12,13,33,40,41,44,46,47,93,98,99,102,105,106,107,407,408],[0]),([0,1,2,3,4,5,18,21],[3,9,12,13,15,33,40,41,44,46,47,93,409,410,411,412,413],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_14 = true := by decide +kernel
def v0Block8_15 : List NodeSpec := [([0,1,2,3,4,5,18,23],[3,9,12,13,15,16,33,40,41,44,46,47,117,118,121,122,206],[0]),([0,1,2,3,4,5,18,30],[3,7,8,9,12,13,15,16,17,18,22,33,40,41,44,46,47,272],[0]),([0,1,2,3,4,5,18,39],[3,9,12,13,15,22,33,40,41,44,46,47,83,156,272,416,417,418,419],[0]),([0,1,2,3,4,5,18,41],[3,9,12,13,20,23,40,41,44,46,47,93,181,182,184,185,186,188],[0]),([0,1,2,3,4,5,18,46],[3,9,12,13,15,16,20,22,23,33,40,41,44,46,47,194,195,196,197,222],[0]),([0,1,2,3,4,5,18,47],[3,9,12,13,15,20,22,23,33,40,41,44,46,47,93,430,431,432,433,434],[0]),([0,1,2,3,4,5,18,68],[3,6,12,13,15,22,33,40,41,44,46,47,93,275,440,441,442],[0]),([0,1,2,3,4,5,35],[0,1,3,13,16,20,22,23,28,29,275,443,444,445,446],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_15 = true := by decide +kernel
def v0Block8_16 : List NodeSpec := [([0,1,2,3,4,5,69],[0,1,3,9,12,15,16,20,22,23,28,29,44,83,93,126,275,284,290,415,452],[0]),([0,1,2,3,4,5,18,69],[3,9,12,13,15,22,33,40,41,44,46,47,93,275,290,415,452],[0]),([0,1,2,3,4,5,74],[0,1,3,9,12,15,20,23,28,29,33,129,276,453,454],[0]),([0,1,2,3,4,5,75],[0,1,3,13,15,21,23,28,29,275,456,457,458],[0]),([0,1,2,3,4,5,76],[0,1,3,13,15,20,28,29,33,93,275,462,463,464],[0]),([0,1,2,3,4,5,77],[0,1,3,9,12,15,21,22,23,28,29,33,156,284,465,466,467],[0]),([0,1,3,4,5,19,20],[2,3,9,12,33,272,468,469],[0]),([0,1,2,3,4,5,19,22],[3,9,12,13,15,16,33,51,52,53,55,56,98,99,105,106,107],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_16 = true := by decide +kernel
def v0Block8_17 : List NodeSpec := [([0,1,2,3,4,5,19,24],[3,9,12,13,15,33,98,99,102,105,106,107,371,372,373,374,375],[0]),([0,1,2,3,4,5,19,30],[3,7,8,9,12,13,15,16,17,18,22,33,98,99,105,106,107,272],[0]),([0,1,2,3,4,5,19,39],[3,9,12,13,15,22,33,83,98,99,105,106,107,156,272,416,417,418,419,478],[0]),([0,1,3,4,5,19,40],[3,12,23,25,33,272,479,480,481,482],[0]),([0,1,3,4,5,19,43],[3,12,13,22,23,25,33,64,93,284,482,483,484],[0]),([0,1,2,3,4,5,19,43],[3,9,12,13,20,23,33,62,63,65,66,67,93,98,99,105,106,107,483,484],[0]),([0,1,2,3,4,5,18],[0,1,3,12,15,20,22,23,28,29,33,40,44,46],[0]),([0,1,2,3,4,5,19,48],[3,9,12,13,15,16,20,22,23,33,74,75,76,77,78,79,98,99,105,106,107,482],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_17 = true := by decide +kernel
def v0Block8_18 : List NodeSpec := [([0,1,2,3,4,5,85],[0,1,2,3,9,12,15,16,20,23,25,28,29,33,53,93,102,126,280],[0,1]),([0,1,2,3,4,5,19,85],[2,3,9,12,13,15,33,53,98,99,102,105,106,107,280],[0]),([0,1,2,3,4,5,19,115],[2,3,9,12,13,15,33,98,99,102,105,106,107,489,490,491],[0]),([0,1,2,3,4,5,36],[0,1,2,9,13,16,20,23,28,29,33,492,493,494,495],[0]),([0,1,2,3,4,5,19,117],[5,9,28,29,33,98,99,102,105,106,107,128,272,496,497],[0]),([0,1,2,3,4,5,97],[0,1,2,9,13,15,20,28,29,276,498,499,500],[0]),([0,1,2,3,4,5,118],[0,1,3,9,12,15,21,23,28,29,33,156,486,504,505],[0,1]),([0,1,2,3,4,5,119],[0,1,3,9,12,15,20,25,28,29,33,276,508,509,510],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_18 = true := by decide +kernel
def v0Block8_19 : List NodeSpec := [([0,1,2,3,4,5,64],[0,1,9,13,15,21,22,23,28,29,93,128],[0,1]),([1,2,3,4,5,79],[1,3,5,6,12,22,515],[0,1]),([0,1,2,3,4,5,20,21],[3,6,9,12,15,33,409,410,411,412,413,511,512,516,517,519],[0]),([0,1,2,3,4,5,20,23],[3,9,12,15,16,33,83,117,118,121,122,206,511,512,516,517,519,520],[0]),([0,1,2,3,4,5,20,47],[3,6,9,12,15,20,22,23,33,272,430,431,432,433,434,511,512,516,517,519],[0,1]),([0,1,2,3,4,5,173],[0,1,3,12,15,16,20,22,23,24,28,29,126,272,275],[0,1]),([0,1,2,3,4,5,309],[0,1,3,9,12,15,21,22,23,28,29,33,272,522,523],[0]),([0,1,2,3,4,5,186],[0,1,3,9,12,15,20,23,24,25,28,29,33,272,275],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_19 = true := by decide +kernel
def v0Block8_20 : List NodeSpec := [([0,1,2,4,5,21,22],[2,3,9,15,33,275,524,525],[0]),([0,1,2,3,4,5,23],[0,1,3,9,12,15,20,23,28,29,33,117,121,206],[0]),([0,1,2,3,4,5,21,40],[3,9,12,15,20,22,23,33,409,410,411,412,413,480,529,530,531,532,533,534],[0,1]),([0,1,2,3,4,5,21,43],[3,9,12,13,15,20,22,23,33,62,63,64,65,66,67,93,409,410,411,412,413,532],[0]),([0,1,2,3,4,5,296],[0,1,2,6,9,12,13,15,20,23,28,29,33,411,518,528,537],[0]),([0,1,2,3,4,5,297],[0,1,3,9,12,15,21,23,28,29,33,528,536,538],[0]),([0,1,2,3,4,5,298],[0,1,3,6,9,12,15,20,28,29,33,276,541,542],[0]),([1,2,3,4,5,22,80],[1,2,3,16,21,22,51,275,487,543,544],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_20 = true := by decide +kernel
def v0Block8_21 : List NodeSpec := [([1,2,3,4,5,81],[1,3,5,22,24,51,472,474],[0,1]),([1,2,3,4,5,22,81],[0,3,5,16,22,24,43,51,52,275,472,474],[0]),([0,1,2,3,4,5,22,81],[0,1,2,3,5,22,24,33,43,51,52,53,55,56,472,474],[0]),([0,1,2,4,5,22,23],[0,2,3,9,15,33,51,117,275,554,555],[0]),([0,1,2,3,4,5,22,23],[3,9,15,16,33,51,52,53,55,56,83,117,118,121,122,206,554,555],[0]),([0,2,3,4,5,22,26],[3,15,20,22,33,102,108,110,231,275,556,557],[0]),([0,2,3,4,5,22,27],[3,9,15,20,22,109,110,231,275,284,558,559],[0]),([0,1,2,3,4,5,22,30],[3,6,7,8,9,12,13,15,16,17,18,22,33,51,52,53,55,56],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_21 = true := by decide +kernel
def v0Block8_22 : List NodeSpec := [([0,1,2,3,4,5,22,38],[3,6,9,12,15,16,22,24,33,51,52,53,55,56,102,137,138,562,564,565],[0]),([0,1,2,3,4,5,22,41],[3,9,12,13,15,16,20,22,23,33,51,52,53,55,56,110,181,182,184,185,186,188],[0,1]),([0,1,2,3,4,5,22,42],[3,9,12,15,16,20,22,23,24,33,51,52,53,55,56,102,110,569,570,571,572,573],[0]),([0,1,2,3,4,5,22,82],[3,12,15,16,22,24,33,51,52,53,55,56,83,102,272,547,575,576],[0]),([0,1,2,3,4,5,83],[0,1,3,9,12,13,15,20,22,23,28,29,53,83,102,275,280,284,286,550],[0]),([0,1,2,3,4,5,22,83],[3,9,12,15,16,22,33,51,52,53,55,56,83,275,280,286,550],[0]),([0,1,2,3,4,5,86],[0,1,3,9,12,15,20,23,28,29,33,114,276,574,577],[0,1]),([0,1,2,3,4,5,88],[0,1,3,9,12,15,21,22,23,28,29,33,284,580,581,582],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_22 = true := by decide +kernel
def v0Block8_23 : List NodeSpec := [([0,1,2,4,5,23,24],[2,3,9,15,33,275,583,584],[0]),([0,2,3,4,5,23,26],[3,9,15,20,25,33,108,120,585,586,587],[0,1]),([0,2,3,4,5,23,27],[2,9,15,20,22,33,109,120,587,588,589],[0,1]),([0,1,2,3,4,5,23,30],[3,6,7,8,9,12,13,15,16,17,18,22,33,117,118,121,122,206],[0]),([0,1,2,3,4,5,23,38],[3,6,9,12,15,16,22,33,83,117,118,121,122,137,138,206,564,565],[0]),([0,1,2,3,4,5,23,43],[3,9,12,13,15,16,20,22,23,33,62,63,64,65,66,67,117,118,121,122,206,590],[0,1]),([0,1,2,3,4,5,71],[0,1,2,3,9,12,13,15,20,23,25,28,29,33,44,83,128,290],[0,1]),([0,1,2,3,4,5,23,71],[2,3,9,12,15,16,33,44,83,117,118,121,122,128,206,290],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_23 = true := by decide +kernel
def v0Block8_24 : List NodeSpec := [([0,1,2,3,4,5,23,138],[2,3,9,12,15,16,33,83,102,117,118,121,122,206,272,591,594,595],[0]),([0,1,2,3,4,5,22],[0,1,3,12,15,20,22,23,28,29,33,51,53,55],[0]),([0,1,2,3,4,5,23,139],[5,9,28,29,33,117,118,121,122,206,272,275,596,597],[0]),([0,1,2,3,4,5,140],[0,1,3,9,12,15,21,23,28,29,33,598,599,600],[0,1]),([0,1,2,3,4,5,141],[0,1,3,9,12,15,20,25,28,29,33,276,603,604,605],[0]),([0,1,2,3,4,5,24,42],[3,9,12,15,20,22,23,33,102,156,371,372,373,374,375,569,570,571,572,573],[0]),([0,1,2,3,4,5,180],[0,1,3,6,12,13,15,20,22,23,28,29,54,102,275,476,528],[0]),([0,1,2,3,4,5,291],[0,1,3,9,12,15,21,22,23,28,29,33,528,606,607],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_24 = true := by decide +kernel
def v0Block8_25 : List NodeSpec := [([0,1,2,3,4,5,188],[0,1,3,6,9,12,15,20,23,28,29,33,54,275,276],[0]),([0,1,2,3,4,25,26],[2,3,9,23,102,275,609,610],[0]),([0,2,3,4,5,25,27],[0,9,21,23,124,156,160,276,614,615],[0]),([0,1,2,3,4,5,27],[0,1,3,9,12,15,22,23,28,29,109,160,162,215],[0]),([0,1,2,3,4,5,25,29],[3,9,12,15,20,23,83,93,102,124,125,130,131,132,156,207,616,617,621,622],[0,1]),([0,1,2,3,4,5,25,30],[3,7,8,9,12,13,15,16,17,18,20,22,23,33,124,125,130,131,132,207],[0,1]),([0,1,2,3,4,5,25,38],[3,9,12,15,16,20,23,93,102,124,125,130,131,132,137,138,207,564,565],[0,1]),([0,1,2,3,4,5,113],[0,1,2,3,9,12,13,15,20,22,23,28,29,33,93,128,129,276],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_25 = true := by decide +kernel
def v0Block8_26 : List NodeSpec := [([0,1,2,3,4,5,25,113],[2,3,9,12,20,23,93,124,125,129,130,131,132,207,276],[0,1]),([0,1,2,3,4,5,25,156],[2,3,9,12,20,23,83,124,125,130,131,132,207,272,276,629,631],[0,1]),([1,2,3,4,5,26,121],[1,3,21,22,23,33,54,102,134,156,275,487,632],[0]),([1,2,3,4,5,89],[1,3,5,6,22,23,24,33,84,515],[0]),([1,2,3,4,5,26,89],[0,3,5,6,21,22,23,24,33,84,102,134,135,156,275,515],[0,1]),([0,1,2,3,4,26,27],[0,3,9,21,22,23,102,134,156,160,275,657,658],[0]),([0,1,2,3,4,5,26,29],[3,6,9,12,15,20,22,23,33,83,102,108,134,135,156,157,158,210,272,616,617,621,622],[0,1]),([0,1,2,3,4,5,26,30],[3,7,8,9,12,13,15,16,17,18,20,23,108,134,135,157,158,210],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_26 = true := by decide +kernel
def v0Block8_27 : List NodeSpec := [([0,1,2,3,4,5,26,38],[3,9,12,15,16,20,22,23,24,102,108,134,135,137,138,157,158,210,272,564,565],[0,1]),([0,1,3,4,5,122],[3,12,21,22,23,24,33,272,637,665],[0]),([0,1,3,4,5,26,122],[3,21,22,23,33,156,210,272,275,637,665],[0,1]),([0,1,2,3,4,5,26,122],[3,12,21,22,23,24,33,83,102,108,134,135,156,157,158,210,272,275,392,637,665],[0,1]),([0,1,3,4,5,123],[3,21,22,23,33,141,145],[0,1]),([0,1,2,3,4,5,123],[0,1,3,12,13,15,21,22,23,28,29,33,93,102,141,145,210],[0,1]),([0,1,3,4,5,26,123],[3,12,21,22,23,33,102,141,145,156,275],[0,1]),([0,1,2,3,4,5,26,123],[3,12,21,22,23,33,93,102,108,134,135,141,145,156,157,158,210,275],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_27 = true := by decide +kernel
def v0Block8_28 : List NodeSpec := [([0,1,2,3,4,27,28],[2,3,9,22,23,102,275,675,676],[0]),([0,1,2,3,4,5,25],[0,1,3,9,12,15,20,23,28,29,124,130,131,207],[0,1]),([0,1,2,3,4,5,27,29],[3,9,12,15,20,22,23,83,93,102,109,156,160,161,162,163,215,616,617,621,622],[0]),([0,1,2,3,4,5,27,30],[3,7,8,9,12,13,15,16,17,18,20,22,23,109,160,161,162,163,215],[0,1]),([0,1,2,3,4,5,27,38],[3,9,12,15,16,20,22,23,93,102,109,137,138,160,161,162,163,215,564,565],[0,1]),([0,1,2,3,4,5,27,39],[3,9,12,13,15,20,22,23,83,109,156,160,161,162,163,215,416,417,418,419],[0,1]),([0,1,2,3,4,5,131],[0,1,2,3,9,12,13,15,21,22,23,28,29,33,93,215,284,679,680],[0]),([0,1,2,3,4,5,132],[0,1,2,3,9,12,15,16,21,22,23,28,29,33,83,109,284,681,682],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_28 = true := by decide +kernel
def v0Block8_29 : List NodeSpec := [([0,1,2,3,4,5,26],[0,1,3,12,15,22,23,28,29,33,108,134,157,210],[0,1]),([1,2,3,4,5,339],[1,5,12,15,616,619],[0,1]),([0,1,2,3,4,5,284],[0,1,3,6,12,15,20,22,23,28,29,54,272,275],[0]),([0,1,2,3,4,5,315],[0,1,2,9,12,15,20,23,28,29,33],[0]),([0,1,2,3,4,5,30,32],[0,1,5,7,8,13,14,16,17,18,54,684,685,686],[0]),([0,1,2,3,4,5,30,33],[0,1,5,7,8,14,17,18,126,687,688,689],[0]),([0,1,2,3,4,5,34],[0,1,2,9,12,15,20,23,28,29,33,173,414,560,690],[0,1]),([0,1,2,3,4,5,30,34],[3,7,8,9,12,13,15,16,17,18,33,173,414,560,690],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_29 = true := by decide +kernel
def v0Block8_30 : List NodeSpec := [([0,1,2,3,4,5,30,35],[3,7,8,9,13,16,17,18,22,93,126,128,443,444,445,446],[0]),([0,1,2,3,4,5,30,36],[3,7,8,9,13,16,17,18,33,93,126,128,492,493,494,495],[0,1]),([0,1,2,3,4,5,37],[0,1,3,12,15,20,22,23,28,29,174,177,275,476,697],[0]),([0,1,2,3,4,5,30,37],[3,7,8,9,12,13,15,16,17,18,22,174,177,476,697],[0,1]),([0,1,2,3,4,5,70],[0,1,3,12,15,20,22,23,24,28,29,43,44,272,275],[0]),([0,1,2,3,4,5,151],[0,1,2,9,12,15,20,23,28,29,33,272,563,698,699],[0]),([0,1,2,3,4,5,30],[0,1,3,7,9,12,13,15,17,20,23,28,29],[0,1]),([0,1,2,3,4,5,153],[0,1,3,9,12,15,21,23,28,29,33,272,700,701,702],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_30 = true := by decide +kernel
def v0Block8_31 : List NodeSpec := [([0,1,2,3,4,5,100],[0,1,3,9,12,15,20,22,24,28,29,65,272,392],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_31 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13 ++ v0Block8_14 ++ v0Block8_15 ++ v0Block8_16 ++ v0Block8_17 ++ v0Block8_18 ++ v0Block8_19 ++ v0Block8_20 ++ v0Block8_21 ++ v0Block8_22 ++ v0Block8_23 ++ v0Block8_24 ++ v0Block8_25 ++ v0Block8_26 ++ v0Block8_27 ++ v0Block8_28 ++ v0Block8_29 ++ v0Block8_30 ++ v0Block8_31
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩,v0Test8_14⟩,v0Test8_15⟩,v0Test8_16⟩,v0Test8_17⟩,v0Test8_18⟩,v0Test8_19⟩,v0Test8_20⟩,v0Test8_21⟩,v0Test8_22⟩,v0Test8_23⟩,v0Test8_24⟩,v0Test8_25⟩,v0Test8_26⟩,v0Test8_27⟩,v0Test8_28⟩,v0Test8_29⟩,v0Test8_30⟩,v0Test8_31⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6,12,15,22,24,25,28,29],[0]),([0,1,2,3,4,5,7],[0,1,5,6,9,12,15,24,28,29,33,48],[0]),([0,1,2,3,4,5,8],[0,1,5,6,12,15,28,29,96],[0]),([0,1,2,3,4,5,9],[0,1,5,6,12,15,28,29,203],[0]),([0,1,2,3,4,5,10],[0,1,5,12,15,24,28,29,229],[0]),([0,1,2,3,4,5,12],[0,1,5,12,15,24,28,29,248],[0]),([0,1,2,3,4,5,13],[0,1,6,12,15,28,29,272],[0,1]),([0,1,2,3,4,5,15],[0,1,5,6,12,15,23,24,28,29,33,317],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,16],[0,1,5,6,12,15,20,21,22,24,25,28,29,336],[0]),([0,1,2,3,4,5,17],[0,1,2,9,12,15,24,25,28,29,33,272,354,355],[0]),([0,1,2,3,4,5,18],[0,1,3,12,15,22,28,29,40,46,275,284],[0,1]),([0,1,2,3,4,5,19],[0,1,2,9,12,15,25,28,29,33,98,106],[0,1]),([0,1,2,3,4,5,20],[0,1,3,12,15,22,24,28,29,272,511,512],[0,1]),([0,1,2,3,4,5,21],[0,1,2,6,9,12,15,28,29,33,409,412,528],[0,1]),([0,1,2,3,4,5,22],[0,1,3,12,15,22,28,29,51,55,275,284],[0,1]),([0,1,2,3,4,5,23],[0,1,2,9,12,15,25,28,29,33,117,121],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,24],[0,1,3,6,12,15,22,28,29,275,371,374,528],[0,1]),([0,1,2,3,4,5,25],[0,1,2,9,12,15,20,22,28,29,33,124,131,276],[0,1]),([0,1,2,3,4,5,26],[0,1,3,12,15,21,22,23,28,29,33,134,157,275],[0,1]),([0,1,2,3,4,5,27],[0,1,2,9,12,15,21,22,23,28,29,33,160,162],[0,1]),([0,1,2,3,4,5,29],[0,1,6,12,15,28,29,272,616,621],[0,1]),([0,1,2,3,4,5,30],[0,1,7,12,15,17,28,29],[0,1]),([0,1,2,3,4,5,38],[0,1,12,15,24,28,29,137,272,564],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5],[0,28],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test10_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Block10_0 = true := by decide +kernel
def v0Nodes10 : List NodeSpec := v0Block10_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket9 10 v0Nodes10 = true := v0Test10_0
def v0Bucket10 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 10 xs.toFinset) v0Bucket10 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket9Ok v0Check10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 11 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,6,22),(VAR 5,3,35)]) (by decide +kernel) v0Bucket10Ok (by decide +kernel)
namespace OneInvert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def AO (g : Gate) := g.op = .and ∨ g.op = .or

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Below (w z : List Bool) := ∀ i, w.getD i false = true → z.getD i false = true

lemma append_below {w z : List Bool} {x y : Bool} (len : w.length = z.length)
    (ord : Below w z) (xy : x = true → y = true) : Below (w ++ [x]) (z ++ [y]) := by
  intro i yes
  by_cases small : i < w.length
  · rw [List.getD_append _ _ _ _ small] at yes
    rw [List.getD_append _ _ _ _ (len ▸ small)]
    exact ord _ yes
  · rw [List.getD_append_right _ _ _ _ (by omega)] at yes ⊢
    rw [← len]
    by_cases e : i = w.length
    · simpa [e] using xy (by simpa [e] using yes)
    · have h : 1 ≤ i-w.length := by omega
      rw [List.getD_eq_default _ _ (by simpa using h)] at yes
      contradiction

lemma scan_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma scan_below (gs : List Gate) (ao : ∀ g ∈ gs, AO g) {w z : List Bool}
    (len : w.length = z.length) (ord : Below w z) : Below (gs.foldl step w) (gs.foldl step z) := by
  induction gs generalizing w z with
  | nil => exact ord
  | cons g tail ih =>
    apply ih (fun h hh => ao h (List.mem_cons_of_mem g hh))
    · simp [step,len]
    apply append_below len ord
    rcases ao g List.mem_cons_self with op|op
    · simp only [op,GateOp.eval,List.all_eq_true,List.mem_map]
      intro h _ ⟨i,hi,ei⟩
      exact ei ▸ ord i (h _ ⟨i,hi,rfl⟩)
    · simp only [op,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,ord i h⟩

lemma ofFn_below {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i = true → y i = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hn : i<n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using
      h ⟨i,hn⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using hi)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hn)] at hi
    contradiction

theorem reversed_prefix {n : ℕ} (pre post : List Gate) (g : Gate) (out : ℕ)
    (op : g.op = .not) (pAO : ∀ h ∈ pre, AO h) (sAO : ∀ h ∈ post, AO h)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false)
    (eval : ∀ x, (Circuit.mk (pre ++ g :: post) out).eval (List.ofFn x) = f x) :
    ∃ i : ℕ, ∀ x, (Circuit.mk pre i).eval (List.ofFn x) = !(f x) := by
  let W (x : Fin n → Bool) := pre.foldl step (List.ofFn x)
  let Z (x : Fin n → Bool) := !((g.inputs.map fun j => (W x).getD j false).headD false)
  let F (x : Fin n → Bool) (z : Bool) := (post.foldl step (W x ++ [z])).getD out false
  have orig (x) : F x (Z x) = f x := by
    have e := eval x
    change ((pre ++ g :: post).foldl step (List.ofFn x)).getD out false = f x at e
    simpa only [F,Z,W,List.foldl_append,List.foldl_cons,step,op,GateOp.eval] using e
  have comp {x y : Fin n → Bool} {u v : Bool} (xy : ∀ j, x j = true → y j = true)
      (uv : u=true → v=true) : F x u = true → F y v = true := by
    have len : (W x).length = (W y).length := by simp [W,scan_len]
    apply scan_below post sAO (by simp [len]) (append_below len
      (scan_below pre pAO (by simp) (ofFn_below xy)) uv) out
  have atLo : F (fun _ => false) true = true := comp (fun _ h => h) (fun _ => rfl) ((orig _).trans low)
  have atHi : F (fun _ => true) false = false := by
    cases hh : F (fun _ => true) false
    · rfl
    · have bad := comp (x:=fun _ => true) (y:=fun _ => true) (u:=false) (v:=Z (fun _ => true))
          (fun _ h => h) (fun h => Bool.noConfusion h) hh
      rw [orig,high] at bad
      contradiction
  have same (x : Fin n → Bool) (z : Bool) : F x z = z := by
    cases z with
    | true => exact comp (fun _ h => Bool.noConfusion h) (fun h => h) atLo
    | false =>
      cases he : F x false
      · rfl
      · have bad := comp (y:=fun _ => true) (v:=false) (fun _ _ => rfl) (fun h => h) he
        rw [atHi] at bad
        contradiction
  have eq (x) : Z x = f x := (same x _).symm.trans (orig x)
  cases gi : g.inputs with
  | nil =>
    have bad := eq (fun _ => true)
    simp [Z,gi,high] at bad
  | cons i rest =>
    refine ⟨i,fun x => ?_⟩
    have h := congrArg Bool.not (eq x)
    change (W x).getD i false = !(f x)
    simpa [Z,gi] using h
def isNeg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
lemma isNeg_iff (g : Gate) : isNeg g = true ↔ g.op = .not := by
  cases g with | mk op ins => cases op <;> simp [isNeg]
lemma split_one (gs : List Gate) (cnt : gs.countP isNeg = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ g.op = .not ∧
      (∀ h ∈ pre, h.op ≠ .not) ∧ ∀ h ∈ post, h.op ≠ .not := by
  induction gs with
  | nil => simp at cnt
  | cons h tail ih =>
    have hh := cnt
    rw [List.countP_cons] at hh
    by_cases hn : h.op = .not
    · have z : tail.countP isNeg = 0 := by simpa [isNeg_iff,hn] using hh
      refine ⟨[],h,tail,rfl,hn,by simp,?_⟩
      intro x hx hxop
      have lt : 0 < tail.countP isNeg := List.countP_pos_iff.mpr ⟨x,hx,(isNeg_iff x).mpr hxop⟩
      omega
    · obtain ⟨pre,g,post,rfl,op,before,after⟩ := ih (by simpa [isNeg_iff,hn] using hh)
      exact ⟨h::pre,g,post,rfl,op,List.forall_mem_cons.mpr ⟨hn,before⟩,after⟩

theorem one_not_reduce {n : ℕ} (D : Circuit) (fan : FanInTwo D) (cnt : D.gates.countP isNeg = 1)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (ev : ∀ x, D.eval (List.ofFn x) = f x) :
    ∃ Q : Circuit, Q.size + 1 ≤ D.size ∧ (∀ g ∈ Q.gates, AO g ∧ g.inputs.length ≤ 2) ∧
      ∀ x, Q.eval (List.ofFn x) = !(f x) := by
  obtain ⟨gs,out⟩ := D
  obtain ⟨pre,g,post,rfl,op,before,after⟩ := split_one gs cnt
  have legal (h : Gate) (hm : h ∈ pre ++ g :: post) (hn : h.op ≠ .not) : AO h ∧ h.inputs.length ≤ 2 := by
    obtain ⟨ops,arity⟩ := fan h hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
    exact ⟨ops.elim Or.inl (fun hh => hh.elim Or.inr (fun e => (hn e).elim)),arity⟩
  have lp (h : Gate) (m : h ∈ pre) := legal h (List.mem_append_left _ m) (before _ m)
  have lr (h : Gate) (m : h ∈ post) := legal h (List.mem_append_right _ (List.mem_cons_of_mem g m)) (after _ m)
  obtain ⟨i,hi⟩ := reversed_prefix pre post g out op (fun h m => (lp h m).1)
    (fun h m => (lr h m).1) f low high ev
  refine ⟨⟨pre,i⟩,?_,lp,hi⟩
  simp [Circuit.size]
end OneInvert

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (850434516268927 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [0,2]⟩, ⟨.or, [1,3]⟩, ⟨.or, [1,5]⟩, ⟨.and, [3,7]⟩, ⟨.or, [4,6]⟩, ⟨.and, [5,8]⟩, ⟨.or, [2,12]⟩, ⟨.and, [11,13]⟩, ⟨.or, [10,14]⟩, ⟨.and, [9,15]⟩, ⟨.not, [16]⟩], 17⟩
theorem upper : HasCircuitSize 6 fn 12 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 12 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G true (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 11 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz

  by_contra! small
  have no : ∀ g ∈ C.gates, isBin g = true := List.countP_eq_length.mp (by
    have h := List.countP_le_length (l:=C.gates) (p:=isBin)
    omega)
  have ao (g : Gate) (hg : g ∈ C.gates) : OneInvert.AO g := by
    obtain ⟨op,_⟩ := fan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
    rcases op with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · have b := no g hg
      simp [isBin,e] at b
  have hh := OneInvert.scan_below C.gates ao (by simp)
    (OneInvert.ofFn_below (x:=fun _ : Fin 6 => false) (y:=fun _ => true) (fun _ _ => rfl)) C.output
  change C.eval (List.ofFn (fun _ : Fin 6 => false)) = true → C.eval (List.ofFn (fun _ => true)) = true at hh
  have bad := hh ((ev _).trans (by decide : fn (fun _ => false) = true))
  rw [ev,(by decide : fn (fun _ => true) = false)] at bad
  contradiction
end GraphWideHeader
end PEqualNP.Outside.V_meta_79372__k12_aux
theorem PEqualNP.Outside.V_meta_79372__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (850434516268927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (850434516268927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := ⟨PEqualNP.Outside.V_meta_79372__k12_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_79372__k12_aux.GraphWideHeader.lower⟩
