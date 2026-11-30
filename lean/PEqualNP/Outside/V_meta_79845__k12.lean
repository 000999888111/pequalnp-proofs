import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79845__k12_aux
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
def v1R : List Nat := varsOf 15
def v1G : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def v1Pos : List Nat := [5,14,5,9,3,5,14,9,14,3,3,7,7]
def v1Neg : List Nat := [4,12,6,8,2,1,10,1,6,1,0,6,1]
def v1Mask : Nat := fullMask 13
def v1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6503,2311),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,458,74)]
def v1Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v1W : BT Decor := buildWiresBT 5 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(2,3),(1,2)],[(2,3),(1,3)]]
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
def v1Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v1Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_0 = true := by decide +kernel
def v1Nodes4 : List NodeSpec := v1Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check4 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Nodes4 = true := v1Test4_0
def v1Bucket4 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 4 xs.toFinset) v1Bucket4 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket3Ok v1Check4
def v1Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_0 = true := by decide +kernel
def v1Nodes5 : List NodeSpec := v1Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check5 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Nodes5 = true := v1Test5_0
def v1Bucket5 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 5 xs.toFinset) v1Bucket5 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket4Ok v1Check5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) v1Bucket5Ok (by decide +kernel)
def v2R : List Nat := varsOf 23
def v2G : Nat := 0xeaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8eaeaa8a8
def v2Pos : List Nat := [5,22,5,17,3,5,22,17,22,3,3,7,7]
def v2Neg : List Nat := [4,20,6,16,2,1,18,1,6,1,0,6,1]
def v2Mask : Nat := fullMask 13
def v2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6503,2311),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,458,74)]
def v2Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v2W : BT Decor := buildWiresBT 5 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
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
def v2Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v2Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test4_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket3 4 v2Block4_0 = true := by decide +kernel
def v2Nodes4 : List NodeSpec := v2Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check4 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket3 4 v2Nodes4 = true := v2Test4_0
def v2Bucket4 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 4 xs.toFinset) v2Bucket4 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2Bucket3Ok v2Check4
def v2Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test5_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket4 5 v2Block5_0 = true := by decide +kernel
def v2Nodes5 : List NodeSpec := v2Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check5 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket4 5 v2Nodes5 = true := v2Test5_0
def v2Bucket5 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 5 xs.toFinset) v2Bucket5 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2Bucket4Ok v2Check5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v2Bucket5Ok (by decide +kernel)
def v3R : List Nat := varsOf 29
def v3G : Nat := 0xfaaaaaa0faaaaaa0faaaaaa0faaaaaa0faaaaaa0faaaaaa0faaaaaa0faaaaaa0
def v3Pos : List Nat := [9,28,9,17,5,9,28,17,28,5,5,13,13]
def v3Neg : List Nat := [8,24,12,16,4,1,20,1,12,1,0,12,1]
def v3Mask : Nat := fullMask 13
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8018,2388),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6503,2311),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,458,74)]
def v3Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v3W : BT Decor := buildWiresBT 5 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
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
def v3Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v3Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
def v3Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 6 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v3Bucket5Ok (by decide +kernel)
def v5R : List Nat := varsOf 14
def v5G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def v5Pos : List Nat := [10,12,6,6,12,10]
def v5Neg : List Nat := [8,8,2,4,4,2]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(2,3),(1,2)],[(2,3),(1,3)]]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v6R : List Nat := varsOf 22
def v6G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def v6Pos : List Nat := [18,20,6,6,20,18]
def v6Neg : List Nat := [16,16,2,4,4,2]
def v6Mask : Nat := fullMask 6
def v6Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(1,2)],[(1,4)],[(2,4),(1,2)],[(2,4),(1,4)]]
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
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 26
def v7G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
def v7Pos : List Nat := [18,24,10,10,24,18]
def v7Neg : List Nat := [16,16,2,8,8,2]
def v7Mask : Nat := fullMask 6
def v7Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v7Steps : List (Nat × Nat × Nat) := []
def v7W : BT Decor := buildWiresBT 2 v7Base v7Steps
def v7AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(1,3)],[(1,4)],[(3,4),(1,3)],[(3,4),(1,4)]]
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
lemma v7Bound : Lower v7R v7G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v7Bucket3Ok (by decide +kernel)
def v8R : List Nat := varsOf 28
def v8G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def v8Pos : List Nat := [20,24,12,12,24,20]
def v8Neg : List Nat := [16,16,4,8,8,4]
def v8Mask : Nat := fullMask 6
def v8Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v8Steps : List (Nat × Nat × Nat) := []
def v8W : BT Decor := buildWiresBT 2 v8Base v8Steps
def v8AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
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
lemma v8Bound : Lower v8R v8G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) v8Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 30
def v4G : Nat := 0xfcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000
def v4Pos : List Nat := [26,28,28,26,22,28,14,14,22,14,26,22]
def v4Neg : List Nat := [24,24,20,10,6,12,12,10,20,6,18,18]
def v4Mask : Nat := fullMask 12
def v4Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3391,3335)]
def v4Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v4W : BT Decor := buildWiresBT 4 v4Base v4Steps
def v4AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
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
def v4SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def v4Slices : BT (Option (Nat × Nat)) := btOfList 2 v4SliceList
def v4Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v4Pools : BT (Option BoundPool) := buildPoolsBT 2 v4W v4R v4Slices v4Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice3 : Slice v4R v4G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice2 : Slice v4R v4G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice1 : Slice v4R v4G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Slice0 : Slice v4R v4G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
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
lemma v4Bound : Lower v4R v4G 7 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22)]) (by decide +kernel) v4Bucket6Ok (by decide +kernel)
def v9R : List Nat := varsOf 15
def v9G : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v5Bound
def v10R : List Nat := varsOf 23
def v10G : Nat := 0xfefeeaeafefeeaeafefeeaeafefeeaeafefeeaeafefeeaeafefeeaeafefeeaea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v6Bound
def v12R : List Nat := varsOf 27
def v12G : Nat := 0xeeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88
def v12Pos : List Nat := [9,26,9,17,3,9,26,17,26,3,3,11,11]
def v12Neg : List Nat := [8,24,10,16,2,1,18,1,10,1,0,10,1]
def v12Mask : Nat := fullMask 13
def v12Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6503,2311),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,458,74)]
def v12Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v12W : BT Decor := buildWiresBT 5 v12Base v12Steps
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
def v12Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v12Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
def v12Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v12Bucket5Ok (by decide +kernel)
def v13R : List Nat := varsOf 27
def v13G : Nat := 0xffeeeeaaffeeeeaaffeeeeaaffeeeeaaffeeeeaaffeeeeaaffeeeeaaffeeeeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v7Bound
def v14R : List Nat := varsOf 29
def v14G : Nat := 0xfffafaaafffafaaafffafaaafffafaaafffafaaafffafaaafffafaaafffafaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v8Bound
def v11R : List Nat := varsOf 31
def v11G : Nat := 0xfeeaeaa8feeaeaa8feeaeaa8feeaeaa8feeaeaa8feeaeaa8feeaeaa8feeaeaa8
def v11Pos : List Nat := [5,14,3,3,14,5,14,9,9,22,17,17,22,22,26,26,11]
def v11Neg : List Nat := [4,12,1,2,10,1,6,1,8,6,1,16,20,18,10,18,10]
def v11Mask : Nat := fullMask 17
def v11Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10dad,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1f25e,0x1e258),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3273,4675),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1c1d2,0x14112),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xfe00,0xb800)]
def v11Steps : List (Nat × Nat × Nat) := [(1,1,2),(1,3,4),(0,5,6)]
def v11W : BT Decor := buildWiresBT 3 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v11Autos : BT (List (Nat × Nat)) := btOfList 5 v11AutoList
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
def v11SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 0 16,5),some (subcubeFast 1 0,7),some (subcubeFast 1 2,4),some (subcubeFast 2 0,6),some (subcubeFast 4 0,6),some (subcubeFast 8 0,6),some (subcubeFast 16 0,6)]
def v11Slices : BT (Option (Nat × Nat)) := btOfList 4 v11SliceList
def v11Specs : List PoolSpec := [(4,[]),(6,[]),(4,[(1,1,2)]),(0,[]),(5,[]),(7,[]),(8,[(1,1,2)]),(6,[(1,3,4)]),(1,[]),(8,[]),(2,[]),(9,[]),(3,[]),(9,[(1,1,2)])]
def v11Pools : BT (Option BoundPool) := buildPoolsBT 4 v11W v11R v11Slices v11Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice9 : Slice v11R v11G (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice8 : Slice v11R v11G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice7 : Slice v11R v11G (subcubeFast 4 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice6 : Slice v11R v11G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice5 : Slice v11R v11G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice4 : Slice v11R v11G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice3 : Slice v11R v11G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice2 : Slice v11R v11G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice1 : Slice v11R v11G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice0 : Slice v11R v11G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v11R v11G p.1 p.2) v11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v11R v11G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v11Slice0) (forall_cons (fun _ h => by cases h; exact v11Slice1) (forall_cons (fun _ h => by cases h; exact v11Slice2) (forall_cons (fun _ h => by cases h; exact v11Slice3) (forall_cons (fun _ h => by cases h; exact v11Slice4) (forall_cons (fun _ h => by cases h; exact v11Slice5) (forall_cons (fun _ h => by cases h; exact v11Slice6) (forall_cons (fun _ h => by cases h; exact v11Slice7) (forall_cons (fun _ h => by cases h; exact v11Slice8) (forall_cons (fun _ h => by cases h; exact v11Slice9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v11R v11G c) v11Pools := buildPoolsBT_sound v11SlicesOk
def v11Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G (5 - 1) xs.toFinset) v11Empty := trivial
def v11Block5_0 : List NodeSpec := [([0,1,2,3,4,7],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test5_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 5 v11Block5_0 = true := by decide +kernel
def v11Nodes5 : List NodeSpec := v11Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check5 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 5 v11Nodes5 = true := v11Test5_0
def v11Bucket5 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 5 xs.toFinset) v11Bucket5 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11EmptyOk v11Check5
def v11Block6_0 : List NodeSpec := [([0,1,2,3,4,5,6],[1,3,5,6,7,8,9,10,11,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test6_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket5 6 v11Block6_0 = true := by decide +kernel
def v11Nodes6 : List NodeSpec := v11Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check6 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket5 6 v11Nodes6 = true := v11Test6_0
def v11Bucket6 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 6 xs.toFinset) v11Bucket6 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11Bucket5Ok v11Check6
def v11Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,9,10,11,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test7_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket6 7 v11Block7_0 = true := by decide +kernel
def v11Nodes7 : List NodeSpec := v11Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check7 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket6 7 v11Nodes7 = true := v11Test7_0
def v11Bucket7 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 7 xs.toFinset) v11Bucket7 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11Bucket6Ok v11Check7
def v11Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,5,9,11],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test8_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket7 8 v11Block8_0 = true := by decide +kernel
def v11Nodes8 : List NodeSpec := v11Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check8 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket7 8 v11Nodes8 = true := v11Test8_0
def v11Bucket8 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 8 xs.toFinset) v11Bucket8 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11Bucket7Ok v11Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 9 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v11Bucket8Ok (by decide +kernel)
def v15R : List Nat := varsOf 39
def v15G : Nat := 0xeaeaeaeaa8a8a8a8eaeaeaeaa8a8a8a8eaeaeaeaa8a8a8a8eaeaeaeaa8a8a8a8
def v15Pos : List Nat := [5,38,5,33,3,5,38,33,38,3,3,7,7]
def v15Neg : List Nat := [4,36,6,32,2,1,34,1,6,1,0,6,1]
def v15Mask : Nat := fullMask 13
def v15Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6503,2311),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,458,74)]
def v15Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v15W : BT Decor := buildWiresBT 5 v15Base v15Steps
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
def v15Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v15Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
def v15Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v15Bucket5Ok (by decide +kernel)
def v16R : List Nat := varsOf 43
def v16G : Nat := 0xeeaaeeaaaa88aa88eeaaeeaaaa88aa88eeaaeeaaaa88aa88eeaaeeaaaa88aa88
def v16Pos : List Nat := [9,42,9,33,3,9,42,33,42,3,3,11,11]
def v16Neg : List Nat := [8,40,10,32,2,1,34,1,10,1,0,10,1]
def v16Mask : Nat := fullMask 13
def v16Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6503,2311),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,458,74)]
def v16Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v16W : BT Decor := buildWiresBT 5 v16Base v16Steps
def v16AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(3,5),(1,3)],[(3,5),(1,5)]]
def v16Autos : BT (List (Nat × Nat)) := btOfList 3 v16AutoList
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
def v16SliceList : List (Option (Nat × Nat)) := []
def v16Slices : BT (Option (Nat × Nat)) := btOfList 1 v16SliceList
def v16Specs : List PoolSpec := []
def v16Pools : BT (Option BoundPool) := buildPoolsBT 1 v16W v16R v16Slices v16Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v16R v16G p.1 p.2) v16Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v16R v16G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v16R v16G c) v16Pools := buildPoolsBT_sound v16SlicesOk
def v16Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v16G (3 - 1) xs.toFinset) v16Empty := trivial
def v16Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v16Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
def v16Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v16Bucket5Ok (by decide +kernel)
def v17R : List Nat := varsOf 45
def v17G : Nat := 0xfaaafaaaaaa0aaa0faaafaaaaaa0aaa0faaafaaaaaa0aaa0faaafaaaaaa0aaa0
def v17Pos : List Nat := [9,44,9,33,5,9,44,33,44,5,5,13,13]
def v17Neg : List Nat := [8,40,12,32,4,1,36,1,12,1,0,12,1]
def v17Mask : Nat := fullMask 13
def v17Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8018,2388),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6503,2311),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,458,74)]
def v17Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v17W : BT Decor := buildWiresBT 5 v17Base v17Steps
def v17AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(3,5),(2,3)],[(3,5),(2,5)]]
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
def v17Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v17Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
def v17Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 6 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v17Bucket5Ok (by decide +kernel)
def v19R : List Nat := varsOf 38
def v19G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v19Pos : List Nat := [34,36,6,6,36,34]
def v19Neg : List Nat := [32,32,2,4,4,2]
def v19Mask : Nat := fullMask 6
def v19Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v19Steps : List (Nat × Nat × Nat) := []
def v19W : BT Decor := buildWiresBT 2 v19Base v19Steps
def v19AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
def v19Autos : BT (List (Nat × Nat)) := btOfList 3 v19AutoList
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
def v19Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
lemma v19Bound : Lower v19R v19G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v19Bucket3Ok (by decide +kernel)
def v20R : List Nat := varsOf 42
def v20G : Nat := 0xffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00
def v20Pos : List Nat := [34,40,10,10,40,34]
def v20Neg : List Nat := [32,32,2,8,8,2]
def v20Mask : Nat := fullMask 6
def v20Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v20Steps : List (Nat × Nat × Nat) := []
def v20W : BT Decor := buildWiresBT 2 v20Base v20Steps
def v20AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(1,3)],[(1,5)],[(3,5),(1,3)],[(3,5),(1,5)]]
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
lemma v20Bound : Lower v20R v20G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) v20Bucket3Ok (by decide +kernel)
def v21R : List Nat := varsOf 44
def v21G : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def v21Pos : List Nat := [36,40,12,12,40,36]
def v21Neg : List Nat := [32,32,4,8,8,4]
def v21Mask : Nat := fullMask 6
def v21Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v21Steps : List (Nat × Nat × Nat) := []
def v21W : BT Decor := buildWiresBT 2 v21Base v21Steps
def v21AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(3,5),(2,3)],[(3,5),(2,5)]]
def v21Autos : BT (List (Nat × Nat)) := btOfList 3 v21AutoList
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
def v21SliceList : List (Option (Nat × Nat)) := []
def v21Slices : BT (Option (Nat × Nat)) := btOfList 1 v21SliceList
def v21Specs : List PoolSpec := []
def v21Pools : BT (Option BoundPool) := buildPoolsBT 1 v21W v21R v21Slices v21Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v21R v21G p.1 p.2) v21Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v21R v21G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v21R v21G c) v21Pools := buildPoolsBT_sound v21SlicesOk
def v21Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v21G (3 - 1) xs.toFinset) v21Empty := trivial
def v21Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 5,4,36)]) (by decide +kernel) v21Bucket3Ok (by decide +kernel)
def v18R : List Nat := varsOf 46
def v18G : Nat := 0xfcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000
def v18Pos : List Nat := [42,44,44,42,38,44,14,14,38,14,42,38]
def v18Neg : List Nat := [40,40,36,10,6,12,12,10,36,6,34,34]
def v18Mask : Nat := fullMask 12
def v18Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v18Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v18W : BT Decor := buildWiresBT 4 v18Base v18Steps
def v18AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(1,2)],[(1,3)],[(1,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(1,2)],[(2,3),(1,2)],[(2,5),(1,2)],[(2,3),(1,3)],[(3,5),(1,3)],[(2,5),(1,3)],[(2,5),(1,5)],[(3,5),(1,5)],[(2,3),(1,5)],[(3,5),(2,3),(1,2)],[(3,5),(2,5),(1,2)],[(3,5),(2,3),(1,3)],[(3,5),(2,5),(1,3)],[(3,5),(2,5),(1,5)],[(3,5),(2,3),(1,5)]]
def v18Autos : BT (List (Nat × Nat)) := btOfList 5 v18AutoList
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
def v18SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 32,4)]
def v18Slices : BT (Option (Nat × Nat)) := btOfList 2 v18SliceList
def v18Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v18Pools : BT (Option BoundPool) := buildPoolsBT 2 v18W v18R v18Slices v18Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice3 : Slice v18R v18G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice2 : Slice v18R v18G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice1 : Slice v18R v18G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice0 : Slice v18R v18G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v18R v18G p.1 p.2) v18Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v18R v18G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v18Slice0) (forall_cons (fun _ h => by cases h; exact v18Slice1) (forall_cons (fun _ h => by cases h; exact v18Slice2) (forall_cons (fun _ h => by cases h; exact v18Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v18R v18G c) v18Pools := buildPoolsBT_sound v18SlicesOk
def v18Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G (3 - 1) xs.toFinset) v18Empty := trivial
def v18Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v18Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_0 = true := by decide +kernel
def v18Nodes4 : List NodeSpec := v18Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check4 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Nodes4 = true := v18Test4_0
def v18Bucket4 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 4 xs.toFinset) v18Bucket4 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket3Ok v18Check4
def v18Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_0 = true := by decide +kernel
def v18Nodes5 : List NodeSpec := v18Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check5 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Nodes5 = true := v18Test5_0
def v18Bucket5 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 5 xs.toFinset) v18Bucket5 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket4Ok v18Check5
def v18Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test6_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket5 6 v18Block6_0 = true := by decide +kernel
def v18Nodes6 : List NodeSpec := v18Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check6 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket5 6 v18Nodes6 = true := v18Test6_0
def v18Bucket6 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 6 xs.toFinset) v18Bucket6 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket5Ok v18Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 7 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 5,6,38)]) (by decide +kernel) v18Bucket6Ok (by decide +kernel)
def v22R : List Nat := varsOf 39
def v22G : Nat := 0xfefefefeeaeaeaeafefefefeeaeaeaeafefefefeeaeaeaeafefefefeeaeaeaea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v19Bound
def v24R : List Nat := varsOf 43
def v24G : Nat := 0xffeeffeeeeaaeeaaffeeffeeeeaaeeaaffeeffeeeeaaeeaaffeeffeeeeaaeeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v20Bound
def v25R : List Nat := varsOf 45
def v25G : Nat := 0xfffafffafaaafaaafffafffafaaafaaafffafffafaaafaaafffafffafaaafaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v21Bound
def v23R : List Nat := varsOf 47
def v23G : Nat := 0xfeeafeeaeaa8eaa8feeafeeaeaa8eaa8feeafeeaeaa8eaa8feeafeeaeaa8eaa8
def v23Pos : List Nat := [5,14,3,3,14,5,14,9,9,38,33,33,38,38,42,42,11]
def v23Neg : List Nat := [4,12,1,2,10,1,6,1,8,6,1,32,36,34,10,34,10]
def v23Mask : Nat := fullMask 17
def v23Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10dad,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1f25e,0x1e258),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3273,4675),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1c1d2,0x14112),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfe00,0xb800)]
def v23Steps : List (Nat × Nat × Nat) := [(1,1,2),(1,3,4),(0,5,6)]
def v23W : BT Decor := buildWiresBT 3 v23Base v23Steps
def v23AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,3)],[(2,5)],[(1,2)],[(1,3)],[(1,5)],[(3,5),(2,3)],[(3,5),(2,5)],[(3,5),(1,2)],[(2,3),(1,2)],[(2,5),(1,2)],[(2,3),(1,3)],[(3,5),(1,3)],[(2,5),(1,3)],[(2,5),(1,5)],[(3,5),(1,5)],[(2,3),(1,5)],[(3,5),(2,3),(1,2)],[(3,5),(2,5),(1,2)],[(3,5),(2,3),(1,3)],[(3,5),(2,5),(1,3)],[(3,5),(2,5),(1,5)],[(3,5),(2,3),(1,5)]]
def v23Autos : BT (List (Nat × Nat)) := btOfList 5 v23AutoList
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
def v23SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 0 32,5),some (subcubeFast 1 0,7),some (subcubeFast 1 2,4),some (subcubeFast 2 0,6),some (subcubeFast 4 0,6),some (subcubeFast 8 0,6),some (subcubeFast 32 0,6)]
def v23Slices : BT (Option (Nat × Nat)) := btOfList 4 v23SliceList
def v23Specs : List PoolSpec := [(4,[]),(6,[]),(4,[(1,1,2)]),(0,[]),(5,[]),(7,[]),(8,[(1,1,2)]),(6,[(1,3,4)]),(1,[]),(8,[]),(2,[]),(9,[]),(3,[]),(9,[(1,1,2)])]
def v23Pools : BT (Option BoundPool) := buildPoolsBT 4 v23W v23R v23Slices v23Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice9 : Slice v23R v23G (subcubeFast 32 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice8 : Slice v23R v23G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice7 : Slice v23R v23G (subcubeFast 4 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice6 : Slice v23R v23G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice5 : Slice v23R v23G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice4 : Slice v23R v23G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice3 : Slice v23R v23G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice2 : Slice v23R v23G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice1 : Slice v23R v23G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice0 : Slice v23R v23G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v23R v23G p.1 p.2) v23Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v23R v23G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v23Slice0) (forall_cons (fun _ h => by cases h; exact v23Slice1) (forall_cons (fun _ h => by cases h; exact v23Slice2) (forall_cons (fun _ h => by cases h; exact v23Slice3) (forall_cons (fun _ h => by cases h; exact v23Slice4) (forall_cons (fun _ h => by cases h; exact v23Slice5) (forall_cons (fun _ h => by cases h; exact v23Slice6) (forall_cons (fun _ h => by cases h; exact v23Slice7) (forall_cons (fun _ h => by cases h; exact v23Slice8) (forall_cons (fun _ h => by cases h; exact v23Slice9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v23R v23G c) v23Pools := buildPoolsBT_sound v23SlicesOk
def v23Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G (5 - 1) xs.toFinset) v23Empty := trivial
def v23Block5_0 : List NodeSpec := [([0,1,2,3,4,7],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test5_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 5 v23Block5_0 = true := by decide +kernel
def v23Nodes5 : List NodeSpec := v23Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check5 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 5 v23Nodes5 = true := v23Test5_0
def v23Bucket5 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 5 xs.toFinset) v23Bucket5 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23EmptyOk v23Check5
def v23Block6_0 : List NodeSpec := [([0,1,2,3,4,5,6],[1,3,5,6,7,8,9,10,11,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test6_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket5 6 v23Block6_0 = true := by decide +kernel
def v23Nodes6 : List NodeSpec := v23Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check6 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket5 6 v23Nodes6 = true := v23Test6_0
def v23Bucket6 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 6 xs.toFinset) v23Bucket6 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23Bucket5Ok v23Check6
def v23Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,9,10,11,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test7_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket6 7 v23Block7_0 = true := by decide +kernel
def v23Nodes7 : List NodeSpec := v23Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check7 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket6 7 v23Nodes7 = true := v23Test7_0
def v23Bucket7 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 7 xs.toFinset) v23Bucket7 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23Bucket6Ok v23Check7
def v23Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,5,9,11],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test8_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket7 8 v23Block8_0 = true := by decide +kernel
def v23Nodes8 : List NodeSpec := v23Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check8 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket7 8 v23Nodes8 = true := v23Test8_0
def v23Bucket8 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 8 xs.toFinset) v23Bucket8 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23Bucket7Ok v23Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 9 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9),(VAR 5,1,33)]) (by decide +kernel) v23Bucket8Ok (by decide +kernel)
def v26R : List Nat := varsOf 53
def v26G : Nat := 0xfafaaaaaaaaaa0a0fafaaaaaaaaaa0a0fafaaaaaaaaaa0a0fafaaaaaaaaaa0a0
def v26Pos : List Nat := [17,52,17,33,5,17,52,33,52,5,5,21,21]
def v26Neg : List Nat := [16,48,20,32,4,1,36,1,20,1,0,20,1]
def v26Mask : Nat := fullMask 13
def v26Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8018,2388),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,6503,2311),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,458,74)]
def v26Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v26W : BT Decor := buildWiresBT 5 v26Base v26Steps
def v26AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(4,5),(2,4)],[(4,5),(2,5)]]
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
def v26Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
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
def v26Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Test4_0 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Bucket3 4 v26Block4_0 = true := by decide +kernel
def v26Nodes4 : List NodeSpec := v26Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Check4 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Bucket3 4 v26Nodes4 = true := v26Test4_0
def v26Bucket4 : BT (List (List Nat)) := buildBucketsBT v26W v26Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G 4 xs.toFinset) v26Bucket4 := buildBucketsBT_sound (by decide) v26Pairs v26WOk v26PoolsOk v26AutosOk v26Bucket3Ok v26Check4
def v26Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Test5_0 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Bucket4 5 v26Block5_0 = true := by decide +kernel
def v26Nodes5 : List NodeSpec := v26Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Check5 : checkNodesBT v26W v26G v26Mask v26Pools v26Autos v26Bucket4 5 v26Nodes5 = true := v26Test5_0
def v26Bucket5 : BT (List (List Nat)) := buildBucketsBT v26W v26Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v26G 5 xs.toFinset) v26Bucket5 := buildBucketsBT_sound (by decide) v26Pairs v26WOk v26PoolsOk v26AutosOk v26Bucket4Ok v26Check5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 6 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v26Bucket5Ok (by decide +kernel)
def v27R : List Nat := varsOf 52
def v27G : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def v27Pos : List Nat := [36,48,20,20,48,36]
def v27Neg : List Nat := [32,32,4,16,16,4]
def v27Mask : Nat := fullMask 6
def v27Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v27Steps : List (Nat × Nat × Nat) := []
def v27W : BT Decor := buildWiresBT 2 v27Base v27Steps
def v27AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(4,5),(2,4)],[(4,5),(2,5)]]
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
lemma v27Bound : Lower v27R v27G 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) v27Bucket3Ok (by decide +kernel)
def v29R : List Nat := varsOf 50
def v29G : Nat := 0xffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000
def v29Pos : List Nat := [34,48,18,18,48,34]
def v29Neg : List Nat := [32,32,2,16,16,2]
def v29Mask : Nat := fullMask 6
def v29Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v29Steps : List (Nat × Nat × Nat) := []
def v29W : BT Decor := buildWiresBT 2 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(1,4)],[(1,5)],[(4,5),(1,4)],[(4,5),(1,5)]]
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
lemma v29Bound : Lower v29R v29G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v29Bucket3Ok (by decide +kernel)
def v28R : List Nat := varsOf 54
def v28G : Nat := 0xfcfcc0c0c0c00000fcfcc0c0c0c00000fcfcc0c0c0c00000fcfcc0c0c0c00000
def v28Pos : List Nat := [50,52,52,50,38,52,22,22,38,22,50,38]
def v28Neg : List Nat := [48,48,36,18,6,20,20,18,36,6,34,34]
def v28Mask : Nat := fullMask 12
def v28Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,4057,3736),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3062,884),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v28Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v28W : BT Decor := buildWiresBT 4 v28Base v28Steps
def v28AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(1,2)],[(1,4)],[(1,5)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(1,2)],[(2,4),(1,2)],[(2,5),(1,2)],[(2,4),(1,4)],[(4,5),(1,4)],[(2,5),(1,4)],[(2,5),(1,5)],[(4,5),(1,5)],[(2,4),(1,5)],[(4,5),(2,4),(1,2)],[(4,5),(2,5),(1,2)],[(4,5),(2,4),(1,4)],[(4,5),(2,5),(1,4)],[(4,5),(2,5),(1,5)],[(4,5),(2,4),(1,5)]]
def v28Autos : BT (List (Nat × Nat)) := btOfList 5 v28AutoList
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
def v28SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 16,4),some (subcubeFast 0 32,4)]
def v28Slices : BT (Option (Nat × Nat)) := btOfList 2 v28SliceList
def v28Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v28Pools : BT (Option BoundPool) := buildPoolsBT 2 v28W v28R v28Slices v28Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice3 : Slice v28R v28G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice2 : Slice v28R v28G (subcubeFast 0 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice1 : Slice v28R v28G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Slice0 : Slice v28R v28G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v28R v28G p.1 p.2) v28Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v28R v28G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v28Slice0) (forall_cons (fun _ h => by cases h; exact v28Slice1) (forall_cons (fun _ h => by cases h; exact v28Slice2) (forall_cons (fun _ h => by cases h; exact v28Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v28R v28G c) v28Pools := buildPoolsBT_sound v28SlicesOk
def v28Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G (3 - 1) xs.toFinset) v28Empty := trivial
def v28Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v28Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test4_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket3 4 v28Block4_0 = true := by decide +kernel
def v28Nodes4 : List NodeSpec := v28Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check4 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket3 4 v28Nodes4 = true := v28Test4_0
def v28Bucket4 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 4 xs.toFinset) v28Bucket4 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket3Ok v28Check4
def v28Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test5_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket4 5 v28Block5_0 = true := by decide +kernel
def v28Nodes5 : List NodeSpec := v28Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check5 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket4 5 v28Nodes5 = true := v28Test5_0
def v28Bucket5 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 5 xs.toFinset) v28Bucket5 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket4Ok v28Check5
def v28Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Test6_0 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket5 6 v28Block6_0 = true := by decide +kernel
def v28Nodes6 : List NodeSpec := v28Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Check6 : checkNodesBT v28W v28G v28Mask v28Pools v28Autos v28Bucket5 6 v28Nodes6 = true := v28Test6_0
def v28Bucket6 : BT (List (List Nat)) := buildBucketsBT v28W v28Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v28G 6 xs.toFinset) v28Bucket6 := buildBucketsBT_sound (by decide) v28Pairs v28WOk v28PoolsOk v28AutosOk v28Bucket5Ok v28Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 7 := lower_of_forestBT (essPairs := [(VAR 1,20,22),(VAR 2,18,22),(VAR 4,6,22),(VAR 5,6,38)]) (by decide +kernel) v28Bucket6Ok (by decide +kernel)
def v30R : List Nat := varsOf 51
def v30G : Nat := 0xffffeeeeeeeeaaaaffffeeeeeeeeaaaaffffeeeeeeeeaaaaffffeeeeeeeeaaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v29Bound
def v31R : List Nat := varsOf 53
def v31G : Nat := 0xfffffafafafaaaaafffffafafafaaaaafffffafafafaaaaafffffafafafaaaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v27Bound
def v33R : List Nat := varsOf 51
def v33G : Nat := 0xeeeeaaaaaaaa8888eeeeaaaaaaaa8888eeeeaaaaaaaa8888eeeeaaaaaaaa8888
def v33Pos : List Nat := [17,50,17,33,3,17,50,33,50,3,3,19,19]
def v33Neg : List Nat := [16,48,18,32,2,1,34,1,18,1,0,18,1]
def v33Mask : Nat := fullMask 13
def v33Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7869,4768),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,8018,2388),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,6503,2311),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,458,74)]
def v33Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(1,3,10),(2,3,10)]
def v33W : BT Decor := buildWiresBT 5 v33Base v33Steps
def v33AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(1,4)],[(1,5)],[(4,5),(1,4)],[(4,5),(1,5)]]
def v33Autos : BT (List (Nat × Nat)) := btOfList 3 v33AutoList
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
def v33SliceList : List (Option (Nat × Nat)) := []
def v33Slices : BT (Option (Nat × Nat)) := btOfList 1 v33SliceList
def v33Specs : List PoolSpec := []
def v33Pools : BT (Option BoundPool) := buildPoolsBT 1 v33W v33R v33Slices v33Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v33R v33G p.1 p.2) v33Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v33R v33G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v33R v33G c) v33Pools := buildPoolsBT_sound v33SlicesOk
def v33Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G (3 - 1) xs.toFinset) v33Empty := trivial
def v33Block3_0 : List NodeSpec := [([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,1,3,13],[],[0]),([0,1,3,14],[],[0]),([0,3,8,9],[],[0]),([0,1,2,15],[],[0]),([0,1,2,16],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test3_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 3 v33Block3_0 = true := by decide +kernel
def v33Nodes3 : List NodeSpec := v33Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check3 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Empty 3 v33Nodes3 = true := v33Test3_0
def v33Bucket3 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 3 xs.toFinset) v33Bucket3 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33EmptyOk v33Check3
def v33Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0,1]),([0,1,2,3,5],[],[0,1]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Test4_0 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket3 4 v33Block4_0 = true := by decide +kernel
def v33Nodes4 : List NodeSpec := v33Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Check4 : checkNodesBT v33W v33G v33Mask v33Pools v33Autos v33Bucket3 4 v33Nodes4 = true := v33Test4_0
def v33Bucket4 : BT (List (List Nat)) := buildBucketsBT v33W v33Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v33G 4 xs.toFinset) v33Bucket4 := buildBucketsBT_sound (by decide) v33Pairs v33WOk v33PoolsOk v33AutosOk v33Bucket3Ok v33Check4
def v33Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v33Bucket5Ok (by decide +kernel)
def v32R : List Nat := varsOf 55
def v32G : Nat := 0xfefeeaeaeaeaa8a8fefeeaeaeaeaa8a8fefeeaeaeaeaa8a8fefeeaeaeaeaa8a8
def v32Pos : List Nat := [5,22,3,3,22,5,22,17,17,38,33,33,38,38,50,50,19]
def v32Neg : List Nat := [4,20,1,2,18,1,6,1,16,6,1,32,36,34,18,34,18]
def v32Mask : Nat := fullMask 17
def v32Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10dad,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1f25e,0x1e258),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3273,4675),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1c1d2,0x14112),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xfe00,0xb800)]
def v32Steps : List (Nat × Nat × Nat) := [(1,1,2),(1,3,4),(0,5,6)]
def v32W : BT Decor := buildWiresBT 3 v32Base v32Steps
def v32AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,5)],[(1,2)],[(1,4)],[(1,5)],[(4,5),(2,4)],[(4,5),(2,5)],[(4,5),(1,2)],[(2,4),(1,2)],[(2,5),(1,2)],[(2,4),(1,4)],[(4,5),(1,4)],[(2,5),(1,4)],[(2,5),(1,5)],[(4,5),(1,5)],[(2,4),(1,5)],[(4,5),(2,4),(1,2)],[(4,5),(2,5),(1,2)],[(4,5),(2,4),(1,4)],[(4,5),(2,5),(1,4)],[(4,5),(2,5),(1,5)],[(4,5),(2,4),(1,5)]]
def v32Autos : BT (List (Nat × Nat)) := btOfList 5 v32AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Pairs : goodPairs v32G v32Pos v32Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32BaseOk : ∀ x ∈ v32Base, faithful v32Pos v32Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32WOk : btAll (fun x => faithful v32Pos v32Neg x ∧ x.1 < 2^256) v32W := buildWiresBT_faithful v32BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v32G = v32G) v32Autos := btAll_ofList (autos_of (by decide +kernel))
def v32SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5),some (subcubeFast 1 0,7),some (subcubeFast 1 2,4),some (subcubeFast 2 0,6),some (subcubeFast 4 0,6),some (subcubeFast 16 0,6),some (subcubeFast 32 0,6)]
def v32Slices : BT (Option (Nat × Nat)) := btOfList 4 v32SliceList
def v32Specs : List PoolSpec := [(4,[]),(6,[]),(4,[(1,1,2)]),(0,[]),(5,[]),(7,[]),(8,[(1,1,2)]),(6,[(1,3,4)]),(1,[]),(8,[]),(2,[]),(9,[]),(3,[]),(9,[(1,1,2)])]
def v32Pools : BT (Option BoundPool) := buildPoolsBT 4 v32W v32R v32Slices v32Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice9 : Slice v32R v32G (subcubeFast 32 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice8 : Slice v32R v32G (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice7 : Slice v32R v32G (subcubeFast 4 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice6 : Slice v32R v32G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice5 : Slice v32R v32G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice4 : Slice v32R v32G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice3 : Slice v32R v32G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice2 : Slice v32R v32G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice1 : Slice v32R v32G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Slice0 : Slice v32R v32G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v32R v32G p.1 p.2) v32Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v32R v32G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v32Slice0) (forall_cons (fun _ h => by cases h; exact v32Slice1) (forall_cons (fun _ h => by cases h; exact v32Slice2) (forall_cons (fun _ h => by cases h; exact v32Slice3) (forall_cons (fun _ h => by cases h; exact v32Slice4) (forall_cons (fun _ h => by cases h; exact v32Slice5) (forall_cons (fun _ h => by cases h; exact v32Slice6) (forall_cons (fun _ h => by cases h; exact v32Slice7) (forall_cons (fun _ h => by cases h; exact v32Slice8) (forall_cons (fun _ h => by cases h; exact v32Slice9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v32R v32G c) v32Pools := buildPoolsBT_sound v32SlicesOk
def v32Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G (5 - 1) xs.toFinset) v32Empty := trivial
def v32Block5_0 : List NodeSpec := [([0,1,2,3,4,7],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Test5_0 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Empty 5 v32Block5_0 = true := by decide +kernel
def v32Nodes5 : List NodeSpec := v32Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Check5 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Empty 5 v32Nodes5 = true := v32Test5_0
def v32Bucket5 : BT (List (List Nat)) := buildBucketsBT v32W v32Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G 5 xs.toFinset) v32Bucket5 := buildBucketsBT_sound (by decide) v32Pairs v32WOk v32PoolsOk v32AutosOk v32EmptyOk v32Check5
def v32Block6_0 : List NodeSpec := [([0,1,2,3,4,5,6],[1,3,5,6,7,8,9,10,11,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Test6_0 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket5 6 v32Block6_0 = true := by decide +kernel
def v32Nodes6 : List NodeSpec := v32Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Check6 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket5 6 v32Nodes6 = true := v32Test6_0
def v32Bucket6 : BT (List (List Nat)) := buildBucketsBT v32W v32Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G 6 xs.toFinset) v32Bucket6 := buildBucketsBT_sound (by decide) v32Pairs v32WOk v32PoolsOk v32AutosOk v32Bucket5Ok v32Check6
def v32Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,9,10,11,12,13],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Test7_0 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket6 7 v32Block7_0 = true := by decide +kernel
def v32Nodes7 : List NodeSpec := v32Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Check7 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket6 7 v32Nodes7 = true := v32Test7_0
def v32Bucket7 : BT (List (List Nat)) := buildBucketsBT v32W v32Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G 7 xs.toFinset) v32Bucket7 := buildBucketsBT_sound (by decide) v32Pairs v32WOk v32PoolsOk v32AutosOk v32Bucket6Ok v32Check7
def v32Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,5,9,11],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Test8_0 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket7 8 v32Block8_0 = true := by decide +kernel
def v32Nodes8 : List NodeSpec := v32Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Check8 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Bucket7 8 v32Nodes8 = true := v32Test8_0
def v32Bucket8 : BT (List (List Nat)) := buildBucketsBT v32W v32Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G 8 xs.toFinset) v32Bucket8 := buildBucketsBT_sound (by decide) v32Pairs v32WOk v32PoolsOk v32AutosOk v32Bucket7Ok v32Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 9 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v32Bucket8Ok (by decide +kernel)
def v35R : List Nat := varsOf 56
def v35G : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def v35Pos : List Nat := [40,48,24,24,48,40]
def v35Neg : List Nat := [32,32,8,16,16,8]
def v35Mask : Nat := fullMask 6
def v35Base : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v35Steps : List (Nat × Nat × Nat) := []
def v35W : BT Decor := buildWiresBT 2 v35Base v35Steps
def v35AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(4,5),(3,4)],[(4,5),(3,5)]]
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
lemma v35Bound : Lower v35R v35G 4 := lower_of_forestBT (essPairs := [(VAR 3,16,24),(VAR 4,8,24),(VAR 5,8,40)]) (by decide +kernel) v35Bucket3Ok (by decide +kernel)
def v34R : List Nat := varsOf 57
def v34G : Nat := 0xffffffaaffaaaaaaffffffaaffaaaaaaffffffaaffaaaaaaffffffaaffaaaaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v35Bound
def v37R : List Nat := varsOf 58
def v37G : Nat := 0xcccccc00cc000000cccccc00cc000000cccccc00cc000000cccccc00cc000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,24,26)]) (by decide +kernel) v35Bound
def v36R : List Nat := varsOf 59
def v36G : Nat := 0xeeeeeeaaeeaaaa88eeeeeeaaeeaaaa88eeeeeeaaeeaaaa88eeeeeeaaeeaaaa88
def v36Pos : List Nat := [9,26,9,17,26,9,26,17,42,33,33,3,50,42,3,50,42,11,50,25,19,35,50,3,11,42,17,11,3,25,17,9,33,26,41,19,42,17,49,25,41,26,26,26,49,41,26]
def v36Neg : List Nat := [8,24,10,16,18,1,10,1,10,1,32,2,48,40,1,18,34,10,34,1,18,34,56,0,1,32,18,2,10,24,24,24,56,2,40,1,56,0,1,16,1,16,8,0,48,8,56]
def v36Mask : Nat := fullMask 47
def v36Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x31edfdba4ead,0x148010842a0),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x4e1a1bf7f952,0x21c378954),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f96ab0b2177,0x6415f0422147),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x5eea645c90da,0x5291e450901a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x31550265b700,0x501502653400)]
def v36Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,0,2),(2,0,2),(1,0,3),(1,1,2),(2,1,2),(0,1,3),(2,1,3),(0,2,3),(1,2,3),(0,0,17),(1,0,17),(2,0,17),(3,0,17),(0,1,17),(1,0,22),(3,0,22),(2,2,3),(1,2,4),(2,2,4),(1,2,5),(1,3,4),(2,3,4),(1,3,28),(3,3,28),(1,4,22),(1,4,5),(1,5,22),(1,3,35),(3,3,35),(1,1,17),(2,1,17),(3,1,17),(0,1,28),(2,1,28),(1,4,17),(3,4,17),(2,1,31),(3,5,17),(2,1,46),(2,1,32),(1,0,13),(1,3,13),(3,4,6),(1,4,13),(3,4,13),(2,6,13),(0,6,17),(1,13,55),(2,6,17),(3,2,6),(3,0,50),(3,2,50),(1,4,50),(3,4,50),(1,0,39),(1,2,39),(1,4,39),(2,4,39),(3,4,39),(2,6,39),(1,2,54),(1,3,58),(1,3,69),(3,3,69),(3,1,71),(3,4,71),(1,0,74),(2,1,74),(3,7,17),(3,3,49),(1,8,39),(1,3,42),(1,4,45),(1,4,9),(3,4,9),(0,9,11),(3,2,11),(0,3,9),(3,3,9),(1,3,85),(0,4,19),(1,4,19),(3,4,19),(3,3,91),(1,9,15),(2,9,15),(3,3,64),(1,2,87),(1,4,87),(1,4,18),(1,4,21),(0,1,29),(0,1,82),(0,29,82),(0,9,29),(3,9,29),(3,0,43),(0,1,43),(3,3,43),(3,2,29),(0,1,90),(0,1,108),(1,4,88),(3,4,88),(0,1,111),(3,10,29),(2,12,108),(1,4,95),(3,4,95),(0,12,29),(1,4,40),(3,13,29),(3,18,19),(1,4,16),(1,4,47),(3,4,23),(3,22,38)]
def v36W : BT Decor := buildWiresBT 7 v36Base v36Steps
def v36AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(4,5),(3,4)],[(4,5),(3,5)]]
def v36Autos : BT (List (Nat × Nat)) := btOfList 3 v36AutoList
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
def v36SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 1 0,5),some (subcubeFast 1 2,4),some (subcubeFast 8 0,6),some (subcubeFast 16 0,6),some (subcubeFast 32 0,6)]
def v36Slices : BT (Option (Nat × Nat)) := btOfList 3 v36SliceList
def v36Specs : List PoolSpec := [(1,[]),(0,[]),(3,[(0,0,1)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(2,[]),(0,[(1,2,5)]),(4,[]),(3,[]),(0,[(1,4,5)]),(3,[(0,0,1),(1,4,5)]),(5,[(1,2,3)]),(3,[(0,0,1),(1,3,28)]),(3,[(0,0,1),(3,5,17)]),(4,[(0,0,1),(1,2,5)]),(5,[(0,0,1),(1,2,5)]),(5,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(1,[(2,1,2)]),(3,[(1,0,1),(3,4,6)]),(3,[(1,0,1),(0,6,17)]),(3,[(1,0,1),(2,6,17)]),(4,[(1,0,1),(3,2,6)]),(1,[(3,2,6)]),(5,[(1,0,1),(3,2,6)]),(4,[(1,0,1),(2,6,17)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(5,[(2,0,1)]),(3,[(3,0,1)]),(4,[(3,0,1)]),(5,[(3,0,1)]),(0,[(1,0,13)]),(1,[(2,1,28)]),(4,[(1,0,2)]),(5,[(1,0,2)]),(1,[(0,1,28)]),(0,[(1,0,2)]),(4,[(1,0,2),(3,4,9)]),(4,[(1,0,2),(0,9,29)]),(4,[(1,0,17),(3,4,19)]),(3,[(1,0,17)]),(5,[(1,0,3),(3,2,11)]),(4,[(1,0,17)]),(3,[(3,3,9)]),(5,[(1,0,2),(3,3,9)]),(4,[(2,0,2)]),(5,[(2,0,2)]),(3,[(1,0,3)]),(4,[(3,2,11)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(3,[(2,1,17)]),(4,[(2,1,2)]),(5,[(2,1,2)]),(3,[(1,0,13)]),(4,[(2,1,2),(1,4,13)]),(4,[(2,1,2),(1,4,50)]),(4,[(2,1,2),(3,13,29)]),(3,[(1,3,13)]),(5,[(2,1,2),(1,3,13)]),(4,[(2,1,17)]),(3,[(0,1,17)]),(3,[(0,0,17)]),(3,[(0,0,17),(1,4,18)]),(3,[(1,0,17),(3,4,19)]),(3,[(2,0,17)]),(3,[(3,0,17)]),(4,[(3,0,17)]),(4,[(0,1,17)]),(3,[(0,1,17),(1,1,17)]),(3,[(1,1,17)]),(3,[(2,1,17),(1,4,39)]),(3,[(3,1,17)]),(3,[(3,1,17),(1,4,40)]),(4,[(1,2,4)]),(3,[(1,3,4)]),(3,[(1,4,17)]),(4,[(1,4,17)]),(3,[(3,4,17)]),(4,[(3,4,17)])]
def v36Pools : BT (Option BoundPool) := buildPoolsBT 7 v36W v36R v36Slices v36Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice5 : Slice v36R v36G (subcubeFast 32 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice4 : Slice v36R v36G (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice3 : Slice v36R v36G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice2 : Slice v36R v36G (subcubeFast 1 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice1 : Slice v36R v36G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Slice0 : Slice v36R v36G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v36R v36G p.1 p.2) v36Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v36R v36G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v36Slice0) (forall_cons (fun _ h => by cases h; exact v36Slice1) (forall_cons (fun _ h => by cases h; exact v36Slice2) (forall_cons (fun _ h => by cases h; exact v36Slice3) (forall_cons (fun _ h => by cases h; exact v36Slice4) (forall_cons (fun _ h => by cases h; exact v36Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v36R v36G c) v36Pools := buildPoolsBT_sound v36SlicesOk
def v36Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G (3 - 1) xs.toFinset) v36Empty := trivial
def v36Block3_0 : List NodeSpec := [([0,17,29,101],[],[0]),([0,2,35,102],[],[0]),([4,17,56,84],[],[0]),([0,17,56,122],[],[0]),([0,17,79,122],[],[0]),([0,17,35,122],[],[0]),([0,17,73,122],[],[0])]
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
def v36Block4_0 : List NodeSpec := [([0,3,4,22,28],[],[0]),([0,2,3,22,34],[],[0]),([0,2,3,4,35],[],[0]),([0,3,4,28,35],[],[0]),([0,3,4,13,55],[],[0]),([0,2,3,6,65],[],[0]),([0,2,3,4,68],[],[0]),([0,1,2,3,74],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_0 = true := by decide +kernel
def v36Block4_1 : List NodeSpec := [([0,2,3,8,65],[],[0]),([0,1,2,3,81],[],[0]),([0,1,2,3,91],[],[0]),([0,1,4,17,94],[],[0]),([0,4,14,17,41],[],[0]),([0,1,17,29,82],[7],[0]),([0,1,4,17,103],[7],[0]),([0,3,4,17,101],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_1 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_1 = true := by decide +kernel
def v36Block4_2 : List NodeSpec := [([0,2,3,4,109],[],[0]),([0,3,4,27,35],[],[0]),([0,3,4,35,85],[],[0]),([0,2,3,35,89],[],[0]),([0,2,3,35,91],[],[0]),([0,2,3,73,89],[],[0]),([0,2,3,73,91],[],[0]),([0,1,3,85,89],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_2 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_2 = true := by decide +kernel
def v36Block4_3 : List NodeSpec := [([0,2,4,35,86],[],[0]),([0,2,3,4,113],[],[0]),([0,1,3,4,115],[],[0]),([0,4,13,17,100],[],[0]),([0,1,17,29,53],[7],[0]),([0,1,4,17,120],[7],[0]),([0,2,4,22,50],[],[0]),([0,2,3,22,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_3 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_3 = true := by decide +kernel
def v36Block4_4 : List NodeSpec := [([0,1,3,64,66],[],[0]),([1,2,3,4,121],[],[0]),([0,4,16,17,56],[],[0]),([0,4,16,17,79],[],[0]),([0,4,16,17,35],[],[0]),([0,4,16,17,73],[],[0]),([0,1,2,3,123],[],[0]),([0,1,21,26,29],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_4 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_4 = true := by decide +kernel
def v36Block4_5 : List NodeSpec := [([0,1,2,3,124],[],[0]),([0,1,22,26,29],[],[0]),([0,2,3,4,125],[],[0]),([0,2,3,40,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test4_5 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Block4_5 = true := by decide +kernel
def v36Nodes4 : List NodeSpec := v36Block4_0 ++ v36Block4_1 ++ v36Block4_2 ++ v36Block4_3 ++ v36Block4_4 ++ v36Block4_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check4 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket3 4 v36Nodes4 = true := by
  unfold v36Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨v36Test4_0,v36Test4_1⟩,v36Test4_2⟩,v36Test4_3⟩,v36Test4_4⟩,v36Test4_5⟩
def v36Bucket4 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 4 xs.toFinset) v36Bucket4 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket3Ok v36Check4
def v36Block5_0 : List NodeSpec := [([0,2,3,4,5,22],[],[0,2]),([0,1,3,4,17,28],[6,7],[0]),([0,1,2,3,17,34],[9,10],[0]),([0,1,2,3,4,31],[12],[0]),([0,1,2,3,4,46],[7,8,13],[0]),([0,1,3,4,28,31],[6,14],[0]),([0,1,3,4,28,32],[],[0]),([0,1,2,3,4,32],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_0 = true := by decide +kernel
def v36Block5_1 : List NodeSpec := [([0,3,4,6,13,17],[],[0]),([0,2,3,4,6,50],[],[0]),([0,2,3,4,6,39],[],[0]),([0,2,3,4,13,54],[8],[0]),([0,1,3,4,17,58],[7],[0]),([0,1,2,3,17,51],[21],[0]),([0,1,2,3,4,55],[1,7,8,22],[0,2]),([0,1,2,3,4,57],[23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_1 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_1 = true := by decide +kernel
def v36Block5_2 : List NodeSpec := [([0,1,3,4,58,70],[],[0]),([0,1,3,4,57,58],[27],[0]),([0,1,2,3,4,70],[1],[0]),([0,2,3,4,7,22],[],[0]),([0,1,3,4,17,69],[7],[0]),([0,1,2,3,4,71],[1,16],[0]),([0,1,2,3,4,77],[],[0]),([0,1,3,4,25,69],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_2 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_2 = true := by decide +kernel
def v36Block5_3 : List NodeSpec := [([0,1,2,3,4,72],[],[0]),([2,3,4,8,13,49],[34],[0]),([0,3,4,8,13,17],[],[0]),([0,2,3,4,8,50],[],[0]),([0,2,3,4,8,39],[0],[0]),([0,1,3,4,17,42],[7],[0]),([0,1,2,3,4,24],[],[0]),([0,1,2,3,4,45],[16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_3 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_3 = true := by decide +kernel
def v36Block5_4 : List NodeSpec := [([1,2,3,4,42,49],[8],[0]),([0,2,3,4,41,42],[8],[0]),([0,1,3,4,25,42],[],[0]),([0,1,2,3,4,80],[],[0]),([0,1,4,9,11,17],[7,8],[0]),([0,1,3,4,9,85],[8],[0]),([0,1,2,3,4,19],[1,16],[0]),([0,1,4,9,15,17],[7,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_4 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_4 = true := by decide +kernel
def v36Block5_5 : List NodeSpec := [([0,1,3,4,9,64],[0],[0]),([0,1,2,4,15,87],[1],[0]),([0,1,2,3,4,37],[0],[0]),([0,1,2,3,4,93],[1],[0]),([0,1,2,3,4,94],[],[0]),([0,2,3,4,14,41],[],[0]),([0,1,3,4,17,41],[6,7],[0]),([0,1,2,3,4,36],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_5 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_5 = true := by decide +kernel
def v36Block5_6 : List NodeSpec := [([1,2,3,4,9,49],[8],[0]),([1,3,4,9,17,18],[],[0]),([1,3,4,9,17,21],[],[0]),([0,1,4,9,17,29],[],[0]),([0,1,4,9,17,87],[7],[0]),([0,1,3,4,17,82],[7],[0]),([0,1,3,4,17,83],[7,40],[0]),([0,1,3,4,9,43],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_6 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_6 = true := by decide +kernel
def v36Block5_7 : List NodeSpec := [([0,1,3,4,9,44],[],[0]),([0,1,2,3,4,103],[0,7,16,41],[0,1]),([0,1,2,3,4,90],[1],[0,1,3]),([0,1,2,3,4,92],[42],[0]),([0,1,2,3,4,104],[],[0]),([0,1,2,3,4,21],[],[0]),([1,2,3,4,19,21],[8],[0]),([0,2,3,4,35],[],[0,1,2,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_7 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_7 = true := by decide +kernel
def v36Block5_8 : List NodeSpec := [([0,1,2,3,4,35],[],[0]),([0,2,3,4,19,35],[1],[0,2]),([0,2,3,4,19,73],[],[0]),([0,1,2,3,4,85],[],[0]),([0,1,3,4,19,85],[8,44],[0]),([0,1,2,3,19,89],[],[0,2]),([0,1,2,3,91],[],[0]),([0,1,2,3,4,91],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_8 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_8 = true := by decide +kernel
def v36Block5_9 : List NodeSpec := [([0,1,2,3,19,91],[16],[0]),([1,2,3,4,9,21],[8],[0]),([0,2,3,4,9,35],[],[0,2]),([0,1,2,3,9,91],[],[0]),([0,1,2,3,4,48],[],[0]),([0,1,2,3,4,97],[],[0,1]),([0,1,3,4,10,108],[],[0,3]),([0,1,2,4,29,88],[16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_9 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_9 = true := by decide +kernel
def v36Block5_10 : List NodeSpec := [([0,1,2,3,4,111],[1],[0,3]),([0,1,2,3,4,114],[],[0]),([0,1,2,3,4,112],[],[0]),([0,2,3,4,12,100],[],[0]),([0,1,3,4,12,108],[],[0]),([0,1,2,4,29,95],[16],[0]),([0,1,2,3,4,118],[],[0]),([0,1,2,3,4,117],[8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_10 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_10 = true := by decide +kernel
def v36Block5_11 : List NodeSpec := [([0,1,2,3,4,64],[],[0]),([0,1,2,3,4,39],[16],[0,3]),([0,1,2,4,30,95],[],[0]),([0,1,2,3,4,116],[],[0]),([0,1,3,4,17,49],[7],[0]),([0,1,2,3,4,78],[],[0]),([0,2,3,4,13,41],[8],[0]),([0,1,4,13,15,17],[7,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_11 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_11 = true := by decide +kernel
def v36Block5_12 : List NodeSpec := [([0,1,3,4,13,64],[8],[0]),([0,3,4,13,17,22],[],[0]),([0,3,4,13,17,40],[],[0]),([0,1,4,13,17,29],[],[0]),([0,1,4,13,17,50],[7],[0]),([0,1,3,4,17,52],[7,58],[0]),([0,1,3,4,17,53],[7],[0]),([0,1,3,4,13,43],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_12 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_12 = true := by decide +kernel
def v36Block5_13 : List NodeSpec := [([0,1,3,4,13,44],[],[0]),([0,2,3,4,13,100],[8],[0,1]),([0,1,2,3,4,110],[],[0]),([0,1,2,3,4,61],[8,59],[0]),([0,1,2,3,4,67],[],[0,2,3]),([0,1,2,3,4,120],[1,7,16,60],[0,1]),([0,1,2,3,4,59],[],[0]),([0,1,2,4,39,50],[8,62],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_13 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_13 = true := by decide +kernel
def v36Block5_14 : List NodeSpec := [([0,1,2,3,4,62],[],[0,2]),([0,1,2,3,4,63],[],[0]),([0,1,2,3,4,22],[],[0]),([0,2,3,4,22,39],[8],[0,2]),([0,1,2,3,65],[],[0]),([0,1,2,3,4,65],[],[0]),([0,1,2,3,39,65],[16],[0]),([0,1,2,3,39,66],[],[0,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_14 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_14 = true := by decide +kernel
def v36Block5_15 : List NodeSpec := [([0,2,3,4,13,22],[8,64],[0]),([0,1,2,3,13,65],[],[0]),([1,2,3,4,18,19],[],[0]),([0,2,3,4,17,56],[],[0]),([0,2,3,4,17,79],[],[0]),([0,1,2,3,17,98],[66],[0]),([0,2,3,4,17,35],[],[0]),([0,2,3,4,17,73],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_15 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_15 = true := by decide +kernel
def v36Block5_16 : List NodeSpec := [([0,1,3,4,17,85],[8],[0]),([0,1,2,3,17,91],[67],[0]),([1,2,3,4,20,21],[],[0]),([0,1,3,4,17,96],[8],[0]),([0,1,2,3,4,47],[7,8,16],[0]),([0,1,3,4,21,26],[16],[0]),([0,1,2,3,4,99],[],[0]),([0,1,2,3,4,23],[7,8,16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_16 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_16 = true := by decide +kernel
def v36Block5_17 : List NodeSpec := [([0,1,3,4,22,26],[16],[0,5]),([0,1,2,3,4,33],[],[0]),([0,2,3,4,22,38],[72],[0]),([0,1,3,4,17,60],[8],[0]),([0,2,3,4,39,40],[],[0]),([0,1,3,4,17,64],[8],[0,2]),([0,1,2,3,17,65],[74],[0]),([0,1,2,3,17,119],[76],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_17 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_17 = true := by decide +kernel
def v36Block5_18 : List NodeSpec := [([0,1,17,26,29],[7,8,16,77,78],[0,1,2,3]),([0,1,4,17,26,107],[7,8],[0]),([0,1,2,3,4,105],[],[0]),([0,1,2,3,4,106],[],[0]),([0,1,2,3,4,108],[],[0]),([0,1,3,4,43,108],[8],[0]),([0,1,3,4,17,108],[8],[0]),([0,1,2,3,4,75],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_18 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_18 = true := by decide +kernel
def v36Block5_19 : List NodeSpec := [([0,1,2,3,4,76],[],[0,3]),([0,1,2,3,4,43],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test5_19 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Block5_19 = true := by decide +kernel
def v36Nodes5 : List NodeSpec := v36Block5_0 ++ v36Block5_1 ++ v36Block5_2 ++ v36Block5_3 ++ v36Block5_4 ++ v36Block5_5 ++ v36Block5_6 ++ v36Block5_7 ++ v36Block5_8 ++ v36Block5_9 ++ v36Block5_10 ++ v36Block5_11 ++ v36Block5_12 ++ v36Block5_13 ++ v36Block5_14 ++ v36Block5_15 ++ v36Block5_16 ++ v36Block5_17 ++ v36Block5_18 ++ v36Block5_19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check5 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket4 5 v36Nodes5 = true := by
  unfold v36Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v36Test5_0,v36Test5_1⟩,v36Test5_2⟩,v36Test5_3⟩,v36Test5_4⟩,v36Test5_5⟩,v36Test5_6⟩,v36Test5_7⟩,v36Test5_8⟩,v36Test5_9⟩,v36Test5_10⟩,v36Test5_11⟩,v36Test5_12⟩,v36Test5_13⟩,v36Test5_14⟩,v36Test5_15⟩,v36Test5_16⟩,v36Test5_17⟩,v36Test5_18⟩,v36Test5_19⟩
def v36Bucket5 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 5 xs.toFinset) v36Bucket5 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket4Ok v36Check5
def v36Block6_0 : List NodeSpec := [([0,1,2,3,4,5,17],[0,1,2,7,8,11],[0,2]),([0,1,3,4,28],[0,2,5,6,14,15],[0,1,3]),([0,1,2,3,4,28],[0,1,2,5,6,7,8,14,15,16],[0,1]),([0,2,3,4,6,13],[0,1,5,8,17,20],[0,1]),([0,1,2,3,4,6,17],[1,7,8,11,17],[0,2]),([0,1,3,4,58],[1,5,17,24,25,26],[0,1,3]),([0,1,2,3,4,58],[1,5,7,8,16,17,24,25,26],[0,1]),([0,1,2,3,4,7,17],[1,7,8,28],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_0 = true := by decide +kernel
def v36Block6_1 : List NodeSpec := [([0,1,2,3,4,69],[0,1,7,8,16],[0,1]),([0,2,3,4,8,13],[0,1,5,8,20,31],[0,1]),([0,1,2,3,4,8,17],[1,5,7,8,31],[0,2]),([0,1,2,3,4,42],[5,6,7,16,35],[0,1]),([0,1,2,3,4,9,11],[7,8],[0,2]),([0,1,2,3,4,9,15],[7,8],[0]),([0,1,2,3,4,41],[0,1,2,5,6,7,8,16,38],[0,1]),([0,1,2,3,4,9,41],[0,1,5,8,38],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_1 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_1 = true := by decide +kernel
def v36Block6_2 : List NodeSpec := [([0,1,2,3,4,9,42],[1,5,35],[0]),([0,1,3,4,9,17],[0,7,8,36,39],[0]),([0,1,2,3,4,9,29],[7,8,16,36],[0,1,3,4]),([0,1,2,3,4,19],[1,16,43,45],[0,1,2,4]),([0,1,2,3,4,9,19],[5,7,37,45],[0,2]),([0,1,2,3,4,87],[0,1,7,8,16,36,46,47],[0,1,2]),([0,1,2,3,4,9,87],[0,7,8,36],[0,2]),([0,1,2,3,4,10,29],[0,7,8,16,48],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_2 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_2 = true := by decide +kernel
def v36Block6_3 : List NodeSpec := [([0,1,2,3,4,88],[0,1,5,7,8,16,50,51],[0]),([0,1,2,3,4,12,29],[1,7,8,16,52],[0,1]),([0,1,2,3,4,95],[0,1,5,7,8,16,54],[0]),([0,1,2,3,4,49],[1,5,7,8,16,20,34,57],[0,1,2,5]),([0,1,2,3,4,13,49],[0,1,5,8,34],[0]),([0,1,2,3,4,13,42],[0,5,6],[0]),([0,1,2,3,4,13,15],[7,8],[0,2]),([0,1,3,4,13,17],[1,7,8,20,55],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_3 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_3 = true := by decide +kernel
def v36Block6_4 : List NodeSpec := [([0,1,2,3,4,13,29],[1,7,8,16,55],[0,1,3,4]),([0,1,2,3,4,50],[0,1,7,8,16,55,61,62],[0,1,2]),([0,1,2,3,4,13,50],[1,7,8,55],[0]),([0,1,2,3,4,39],[0,16,54,63],[0,1,2,4]),([0,1,2,3,4,13,39],[7,56,63],[0]),([0,1,2,3,4,17,18],[0,7,8,11,65],[0,2]),([0,1,2,3,4,17,19],[0,11,43],[0,2]),([0,1,2,3,4,17,20],[0,68],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_4 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_4 = true := by decide +kernel
def v36Block6_5 : List NodeSpec := [([0,1,2,3,4,21],[1,7,8,16,69,70],[0,2,3]),([0,1,2,3,4,17,21],[0,7,8,69],[0,2]),([0,1,2,3,4,22],[0,7,8,16,64,71],[0,2,3]),([0,1,2,3,4,17,22],[1,7,8,64],[0,2]),([0,1,2,3,4,17,38],[1,73],[0,2]),([0,1,2,3,4,17,39],[1,11,54],[0,2]),([0,1,2,3,4,17,40],[1,7,8,11,75],[0,2]),([0,1,3,4,17,26],[7,8,11,16,77],[0,1,2,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_5 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_5 = true := by decide +kernel
def v36Block6_6 : List NodeSpec := [([0,1,2,3,4,43],[0,1,11,79,80],[0,2,3]),([0,1,2,3,4,17,43],[11,16,79],[0,2,3]),([0,1,2,3,4,44],[0,1,7,8,11,81,82],[0,2,3]),([0,1,2,3,4,17,44],[7,8,11,16,81],[0,1,3,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test6_6 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Block6_6 = true := by decide +kernel
def v36Nodes6 : List NodeSpec := v36Block6_0 ++ v36Block6_1 ++ v36Block6_2 ++ v36Block6_3 ++ v36Block6_4 ++ v36Block6_5 ++ v36Block6_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check6 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket5 6 v36Nodes6 = true := by
  unfold v36Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v36Test6_0,v36Test6_1⟩,v36Test6_2⟩,v36Test6_3⟩,v36Test6_4⟩,v36Test6_5⟩,v36Test6_6⟩
def v36Bucket6 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 6 xs.toFinset) v36Bucket6 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket5Ok v36Check6
def v36Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,7,8,16],[0,1,2,3]),([0,1,2,3,4,6],[0,1,5,7,8,16,17,18,19],[0,1,2,3]),([0,1,2,3,4,7],[0,1,7,8,16,28,29,30],[0,1,2,3]),([0,1,2,3,4,8],[0,1,5,7,8,16,31,32,33],[0,1,2,3]),([0,1,2,3,4,9],[0,1,5,7,8,16,36,37],[0,1]),([0,1,2,3,4,10],[0,1,5,7,8,16,48,49],[0,1]),([0,1,2,3,4,12],[0,1,5,7,8,16,52,53],[0,1]),([0,1,2,3,4,13],[0,1,5,7,8,16,55,56],[0,1,2,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test7_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket6 7 v36Block7_0 = true := by decide +kernel
def v36Block7_1 : List NodeSpec := [([0,1,2,3,4,17],[0,1,7,8,11,16],[0,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test7_1 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket6 7 v36Block7_1 = true := by decide +kernel
def v36Nodes7 : List NodeSpec := v36Block7_0 ++ v36Block7_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check7 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket6 7 v36Nodes7 = true := by
  unfold v36Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v36Test7_0,v36Test7_1⟩
def v36Bucket7 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 7 xs.toFinset) v36Bucket7 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket6Ok v36Check7
def v36Block8_0 : List NodeSpec := [([0,1,2,3,4],[7,8,16],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Test8_0 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket7 8 v36Block8_0 = true := by decide +kernel
def v36Nodes8 : List NodeSpec := v36Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Check8 : checkNodesBT v36W v36G v36Mask v36Pools v36Autos v36Bucket7 8 v36Nodes8 = true := v36Test8_0
def v36Bucket8 : BT (List (List Nat)) := buildBucketsBT v36W v36Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v36G 8 xs.toFinset) v36Bucket8 := buildBucketsBT_sound (by decide) v36Pairs v36WOk v36PoolsOk v36AutosOk v36Bucket7Ok v36Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 9 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v36Bucket8Ok (by decide +kernel)
def v38R : List Nat := varsOf 60
def v38G : Nat := 0xf0f0f000f0000000f0f0f000f0000000f0f0f000f0000000f0f0f000f0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,24,28)]) (by decide +kernel) v35Bound
def v39R : List Nat := varsOf 61
def v39G : Nat := 0xfafafaaafaaaaaa0fafafaaafaaaaaa0fafafaaafaaaaaa0fafafaaafaaaaaa0
def v39Pos : List Nat := [9,28,9,17,28,9,28,17,44,33,33,5,52,44,5,52,44,13,52,25,21,37,52,5,13,44,17,13,5,25,17,9,33,28,41,21,44,17,49,25,41,28,28,28,49,41,28]
def v39Neg : List Nat := [8,24,12,16,20,1,12,1,12,1,32,4,48,40,1,20,36,12,36,1,20,36,56,0,1,32,20,4,12,24,24,24,56,4,40,1,56,0,1,16,1,16,8,0,48,8,56]
def v39Mask : Nat := fullMask 47
def v39Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x31edfdba4ead,0x148010842a0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4e1a1bf7f952,0x21c378954),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x6f96ab0b2177,0x6415f0422147),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x5eea645c90da,0x5291e450901a),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x31550265b700,0x501502653400)]
def v39Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,0,2),(2,0,2),(1,0,3),(1,1,2),(2,1,2),(0,1,3),(2,1,3),(0,2,3),(1,2,3),(0,0,17),(1,0,17),(2,0,17),(3,0,17),(0,1,17),(1,0,22),(3,0,22),(2,2,3),(1,2,4),(2,2,4),(1,2,5),(1,3,4),(2,3,4),(1,3,28),(3,3,28),(1,4,22),(1,4,5),(1,5,22),(1,3,35),(3,3,35),(1,1,17),(2,1,17),(3,1,17),(0,1,28),(2,1,28),(1,4,17),(3,4,17),(2,1,31),(3,5,17),(2,1,46),(2,1,32),(1,0,13),(1,3,13),(3,4,6),(1,4,13),(3,4,13),(2,6,13),(0,6,17),(1,13,55),(2,6,17),(3,2,6),(3,0,50),(3,2,50),(1,4,50),(3,4,50),(1,0,39),(1,2,39),(1,4,39),(2,4,39),(3,4,39),(2,6,39),(1,2,54),(1,3,58),(1,3,69),(3,3,69),(3,1,71),(3,4,71),(1,0,74),(2,1,74),(3,7,17),(3,3,49),(1,8,39),(1,3,42),(1,4,45),(1,4,9),(3,4,9),(0,9,11),(3,2,11),(0,3,9),(3,3,9),(1,3,85),(0,4,19),(1,4,19),(3,4,19),(3,3,91),(1,9,15),(2,9,15),(3,3,64),(1,2,87),(1,4,87),(1,4,18),(1,4,21),(0,1,29),(0,1,82),(0,29,82),(0,9,29),(3,9,29),(3,0,43),(0,1,43),(3,3,43),(3,2,29),(0,1,90),(0,1,108),(1,4,88),(3,4,88),(0,1,111),(3,10,29),(2,12,108),(1,4,95),(3,4,95),(0,12,29),(1,4,40),(3,13,29),(3,18,19),(1,4,16),(1,4,47),(3,4,23),(3,22,38)]
def v39W : BT Decor := buildWiresBT 7 v39Base v39Steps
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
def v39SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,5),some (subcubeFast 1 0,5),some (subcubeFast 1 4,4),some (subcubeFast 8 0,6),some (subcubeFast 16 0,6),some (subcubeFast 32 0,6)]
def v39Slices : BT (Option (Nat × Nat)) := btOfList 3 v39SliceList
def v39Specs : List PoolSpec := [(1,[]),(0,[]),(3,[(0,0,1)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(2,[]),(0,[(1,2,5)]),(4,[]),(3,[]),(0,[(1,4,5)]),(3,[(0,0,1),(1,4,5)]),(5,[(1,2,3)]),(3,[(0,0,1),(1,3,28)]),(3,[(0,0,1),(3,5,17)]),(4,[(0,0,1),(1,2,5)]),(5,[(0,0,1),(1,2,5)]),(5,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(1,[(2,1,2)]),(3,[(1,0,1),(3,4,6)]),(3,[(1,0,1),(0,6,17)]),(3,[(1,0,1),(2,6,17)]),(4,[(1,0,1),(3,2,6)]),(1,[(3,2,6)]),(5,[(1,0,1),(3,2,6)]),(4,[(1,0,1),(2,6,17)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(5,[(2,0,1)]),(3,[(3,0,1)]),(4,[(3,0,1)]),(5,[(3,0,1)]),(0,[(1,0,13)]),(1,[(2,1,28)]),(4,[(1,0,2)]),(5,[(1,0,2)]),(1,[(0,1,28)]),(0,[(1,0,2)]),(4,[(1,0,2),(3,4,9)]),(4,[(1,0,2),(0,9,29)]),(4,[(1,0,17),(3,4,19)]),(3,[(1,0,17)]),(5,[(1,0,3),(3,2,11)]),(4,[(1,0,17)]),(3,[(3,3,9)]),(5,[(1,0,2),(3,3,9)]),(4,[(2,0,2)]),(5,[(2,0,2)]),(3,[(1,0,3)]),(4,[(3,2,11)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(3,[(2,1,17)]),(4,[(2,1,2)]),(5,[(2,1,2)]),(3,[(1,0,13)]),(4,[(2,1,2),(1,4,13)]),(4,[(2,1,2),(1,4,50)]),(4,[(2,1,2),(3,13,29)]),(3,[(1,3,13)]),(5,[(2,1,2),(1,3,13)]),(4,[(2,1,17)]),(3,[(0,1,17)]),(3,[(0,0,17)]),(3,[(0,0,17),(1,4,18)]),(3,[(1,0,17),(3,4,19)]),(3,[(2,0,17)]),(3,[(3,0,17)]),(4,[(3,0,17)]),(4,[(0,1,17)]),(3,[(0,1,17),(1,1,17)]),(3,[(1,1,17)]),(3,[(2,1,17),(1,4,39)]),(3,[(3,1,17)]),(3,[(3,1,17),(1,4,40)]),(4,[(1,2,4)]),(3,[(1,3,4)]),(3,[(1,4,17)]),(4,[(1,4,17)]),(3,[(3,4,17)]),(4,[(3,4,17)])]
def v39Pools : BT (Option BoundPool) := buildPoolsBT 7 v39W v39R v39Slices v39Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice5 : Slice v39R v39G (subcubeFast 32 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice4 : Slice v39R v39G (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice3 : Slice v39R v39G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice2 : Slice v39R v39G (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice1 : Slice v39R v39G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Slice0 : Slice v39R v39G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v39R v39G p.1 p.2) v39Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v39R v39G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v39Slice0) (forall_cons (fun _ h => by cases h; exact v39Slice1) (forall_cons (fun _ h => by cases h; exact v39Slice2) (forall_cons (fun _ h => by cases h; exact v39Slice3) (forall_cons (fun _ h => by cases h; exact v39Slice4) (forall_cons (fun _ h => by cases h; exact v39Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v39R v39G c) v39Pools := buildPoolsBT_sound v39SlicesOk
def v39Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G (3 - 1) xs.toFinset) v39Empty := trivial
def v39Block3_0 : List NodeSpec := [([0,17,29,101],[],[0]),([0,2,35,102],[],[0]),([4,17,56,84],[],[0]),([0,17,56,122],[],[0]),([0,17,79,122],[],[0]),([0,17,35,122],[],[0]),([0,17,73,122],[],[0])]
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
def v39Block4_0 : List NodeSpec := [([0,3,4,22,28],[],[0]),([0,2,3,22,34],[],[0]),([0,2,3,4,35],[],[0]),([0,3,4,28,35],[],[0]),([0,3,4,13,55],[],[0]),([0,2,3,6,65],[],[0]),([0,2,3,4,68],[],[0]),([0,1,2,3,74],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_0 = true := by decide +kernel
def v39Block4_1 : List NodeSpec := [([0,2,3,8,65],[],[0]),([0,1,2,3,81],[],[0]),([0,1,2,3,91],[],[0]),([0,1,4,17,94],[],[0]),([0,4,14,17,41],[],[0]),([0,1,17,29,82],[7],[0]),([0,1,4,17,103],[7],[0]),([0,3,4,17,101],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_1 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_1 = true := by decide +kernel
def v39Block4_2 : List NodeSpec := [([0,2,3,4,109],[],[0]),([0,3,4,27,35],[],[0]),([0,3,4,35,85],[],[0]),([0,2,3,35,89],[],[0]),([0,2,3,35,91],[],[0]),([0,2,3,73,89],[],[0]),([0,2,3,73,91],[],[0]),([0,1,3,85,89],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_2 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_2 = true := by decide +kernel
def v39Block4_3 : List NodeSpec := [([0,2,4,35,86],[],[0]),([0,2,3,4,113],[],[0]),([0,1,3,4,115],[],[0]),([0,4,13,17,100],[],[0]),([0,1,17,29,53],[7],[0]),([0,1,4,17,120],[7],[0]),([0,2,4,22,50],[],[0]),([0,2,3,22,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_3 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_3 = true := by decide +kernel
def v39Block4_4 : List NodeSpec := [([0,1,3,64,66],[],[0]),([1,2,3,4,121],[],[0]),([0,4,16,17,56],[],[0]),([0,4,16,17,79],[],[0]),([0,4,16,17,35],[],[0]),([0,4,16,17,73],[],[0]),([0,1,2,3,123],[],[0]),([0,1,21,26,29],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_4 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_4 = true := by decide +kernel
def v39Block4_5 : List NodeSpec := [([0,1,2,3,124],[],[0]),([0,1,22,26,29],[],[0]),([0,2,3,4,125],[],[0]),([0,2,3,40,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test4_5 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Block4_5 = true := by decide +kernel
def v39Nodes4 : List NodeSpec := v39Block4_0 ++ v39Block4_1 ++ v39Block4_2 ++ v39Block4_3 ++ v39Block4_4 ++ v39Block4_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check4 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket3 4 v39Nodes4 = true := by
  unfold v39Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨v39Test4_0,v39Test4_1⟩,v39Test4_2⟩,v39Test4_3⟩,v39Test4_4⟩,v39Test4_5⟩
def v39Bucket4 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 4 xs.toFinset) v39Bucket4 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39Bucket3Ok v39Check4
def v39Block5_0 : List NodeSpec := [([0,2,3,4,5,22],[],[0,2]),([0,1,3,4,17,28],[6,7],[0]),([0,1,2,3,17,34],[9,10],[0]),([0,1,2,3,4,31],[12],[0]),([0,1,2,3,4,46],[7,8,13],[0]),([0,1,3,4,28,31],[6,14],[0]),([0,1,3,4,28,32],[],[0]),([0,1,2,3,4,32],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_0 = true := by decide +kernel
def v39Block5_1 : List NodeSpec := [([0,3,4,6,13,17],[],[0]),([0,2,3,4,6,50],[],[0]),([0,2,3,4,6,39],[],[0]),([0,2,3,4,13,54],[8],[0]),([0,1,3,4,17,58],[7],[0]),([0,1,2,3,17,51],[21],[0]),([0,1,2,3,4,55],[1,7,8,22],[0,2]),([0,1,2,3,4,57],[23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_1 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_1 = true := by decide +kernel
def v39Block5_2 : List NodeSpec := [([0,1,3,4,58,70],[],[0]),([0,1,3,4,57,58],[27],[0]),([0,1,2,3,4,70],[1],[0]),([0,2,3,4,7,22],[],[0]),([0,1,3,4,17,69],[7],[0]),([0,1,2,3,4,71],[1,16],[0]),([0,1,2,3,4,77],[],[0]),([0,1,3,4,25,69],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_2 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_2 = true := by decide +kernel
def v39Block5_3 : List NodeSpec := [([0,1,2,3,4,72],[],[0]),([2,3,4,8,13,49],[34],[0]),([0,3,4,8,13,17],[],[0]),([0,2,3,4,8,50],[],[0]),([0,2,3,4,8,39],[0],[0]),([0,1,3,4,17,42],[7],[0]),([0,1,2,3,4,24],[],[0]),([0,1,2,3,4,45],[16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_3 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_3 = true := by decide +kernel
def v39Block5_4 : List NodeSpec := [([1,2,3,4,42,49],[8],[0]),([0,2,3,4,41,42],[8],[0]),([0,1,3,4,25,42],[],[0]),([0,1,2,3,4,80],[],[0]),([0,1,4,9,11,17],[7,8],[0]),([0,1,3,4,9,85],[8],[0]),([0,1,2,3,4,19],[1,16],[0]),([0,1,4,9,15,17],[7,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_4 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_4 = true := by decide +kernel
def v39Block5_5 : List NodeSpec := [([0,1,3,4,9,64],[0],[0]),([0,1,2,4,15,87],[1],[0]),([0,1,2,3,4,37],[0],[0]),([0,1,2,3,4,93],[1],[0]),([0,1,2,3,4,94],[],[0]),([0,2,3,4,14,41],[],[0]),([0,1,3,4,17,41],[6,7],[0]),([0,1,2,3,4,36],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_5 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_5 = true := by decide +kernel
def v39Block5_6 : List NodeSpec := [([1,2,3,4,9,49],[8],[0]),([1,3,4,9,17,18],[],[0]),([1,3,4,9,17,21],[],[0]),([0,1,4,9,17,29],[],[0]),([0,1,4,9,17,87],[7],[0]),([0,1,3,4,17,82],[7],[0]),([0,1,3,4,17,83],[7,40],[0]),([0,1,3,4,9,43],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_6 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_6 = true := by decide +kernel
def v39Block5_7 : List NodeSpec := [([0,1,3,4,9,44],[],[0]),([0,1,2,3,4,103],[0,7,16,41],[0,1]),([0,1,2,3,4,90],[1],[0,1,3]),([0,1,2,3,4,92],[42],[0]),([0,1,2,3,4,104],[],[0]),([0,1,2,3,4,21],[],[0]),([1,2,3,4,19,21],[8],[0]),([0,2,3,4,35],[],[0,1,2,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_7 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_7 = true := by decide +kernel
def v39Block5_8 : List NodeSpec := [([0,1,2,3,4,35],[],[0]),([0,2,3,4,19,35],[1],[0,2]),([0,2,3,4,19,73],[],[0]),([0,1,2,3,4,85],[],[0]),([0,1,3,4,19,85],[8,44],[0]),([0,1,2,3,19,89],[],[0,2]),([0,1,2,3,91],[],[0]),([0,1,2,3,4,91],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_8 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_8 = true := by decide +kernel
def v39Block5_9 : List NodeSpec := [([0,1,2,3,19,91],[16],[0]),([1,2,3,4,9,21],[8],[0]),([0,2,3,4,9,35],[],[0,2]),([0,1,2,3,9,91],[],[0]),([0,1,2,3,4,48],[],[0]),([0,1,2,3,4,97],[],[0,1]),([0,1,3,4,10,108],[],[0,3]),([0,1,2,4,29,88],[16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_9 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_9 = true := by decide +kernel
def v39Block5_10 : List NodeSpec := [([0,1,2,3,4,111],[1],[0,3]),([0,1,2,3,4,114],[],[0]),([0,1,2,3,4,112],[],[0]),([0,2,3,4,12,100],[],[0]),([0,1,3,4,12,108],[],[0]),([0,1,2,4,29,95],[16],[0]),([0,1,2,3,4,118],[],[0]),([0,1,2,3,4,117],[8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_10 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_10 = true := by decide +kernel
def v39Block5_11 : List NodeSpec := [([0,1,2,3,4,64],[],[0]),([0,1,2,3,4,39],[16],[0,3]),([0,1,2,4,30,95],[],[0]),([0,1,2,3,4,116],[],[0]),([0,1,3,4,17,49],[7],[0]),([0,1,2,3,4,78],[],[0]),([0,2,3,4,13,41],[8],[0]),([0,1,4,13,15,17],[7,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_11 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_11 = true := by decide +kernel
def v39Block5_12 : List NodeSpec := [([0,1,3,4,13,64],[8],[0]),([0,3,4,13,17,22],[],[0]),([0,3,4,13,17,40],[],[0]),([0,1,4,13,17,29],[],[0]),([0,1,4,13,17,50],[7],[0]),([0,1,3,4,17,52],[7,58],[0]),([0,1,3,4,17,53],[7],[0]),([0,1,3,4,13,43],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_12 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_12 = true := by decide +kernel
def v39Block5_13 : List NodeSpec := [([0,1,3,4,13,44],[],[0]),([0,2,3,4,13,100],[8],[0,1]),([0,1,2,3,4,110],[],[0]),([0,1,2,3,4,61],[8,59],[0]),([0,1,2,3,4,67],[],[0,2,3]),([0,1,2,3,4,120],[1,7,16,60],[0,1]),([0,1,2,3,4,59],[],[0]),([0,1,2,4,39,50],[8,62],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_13 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_13 = true := by decide +kernel
def v39Block5_14 : List NodeSpec := [([0,1,2,3,4,62],[],[0,2]),([0,1,2,3,4,63],[],[0]),([0,1,2,3,4,22],[],[0]),([0,2,3,4,22,39],[8],[0,2]),([0,1,2,3,65],[],[0]),([0,1,2,3,4,65],[],[0]),([0,1,2,3,39,65],[16],[0]),([0,1,2,3,39,66],[],[0,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_14 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_14 = true := by decide +kernel
def v39Block5_15 : List NodeSpec := [([0,2,3,4,13,22],[8,64],[0]),([0,1,2,3,13,65],[],[0]),([1,2,3,4,18,19],[],[0]),([0,2,3,4,17,56],[],[0]),([0,2,3,4,17,79],[],[0]),([0,1,2,3,17,98],[66],[0]),([0,2,3,4,17,35],[],[0]),([0,2,3,4,17,73],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_15 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_15 = true := by decide +kernel
def v39Block5_16 : List NodeSpec := [([0,1,3,4,17,85],[8],[0]),([0,1,2,3,17,91],[67],[0]),([1,2,3,4,20,21],[],[0]),([0,1,3,4,17,96],[8],[0]),([0,1,2,3,4,47],[7,8,16],[0]),([0,1,3,4,21,26],[16],[0]),([0,1,2,3,4,99],[],[0]),([0,1,2,3,4,23],[7,8,16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_16 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_16 = true := by decide +kernel
def v39Block5_17 : List NodeSpec := [([0,1,3,4,22,26],[16],[0,5]),([0,1,2,3,4,33],[],[0]),([0,2,3,4,22,38],[72],[0]),([0,1,3,4,17,60],[8],[0]),([0,2,3,4,39,40],[],[0]),([0,1,3,4,17,64],[8],[0,2]),([0,1,2,3,17,65],[74],[0]),([0,1,2,3,17,119],[76],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_17 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_17 = true := by decide +kernel
def v39Block5_18 : List NodeSpec := [([0,1,17,26,29],[7,8,16,77,78],[0,1,2,3]),([0,1,4,17,26,107],[7,8],[0]),([0,1,2,3,4,105],[],[0]),([0,1,2,3,4,106],[],[0]),([0,1,2,3,4,108],[],[0]),([0,1,3,4,43,108],[8],[0]),([0,1,3,4,17,108],[8],[0]),([0,1,2,3,4,75],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_18 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_18 = true := by decide +kernel
def v39Block5_19 : List NodeSpec := [([0,1,2,3,4,76],[],[0,3]),([0,1,2,3,4,43],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test5_19 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Block5_19 = true := by decide +kernel
def v39Nodes5 : List NodeSpec := v39Block5_0 ++ v39Block5_1 ++ v39Block5_2 ++ v39Block5_3 ++ v39Block5_4 ++ v39Block5_5 ++ v39Block5_6 ++ v39Block5_7 ++ v39Block5_8 ++ v39Block5_9 ++ v39Block5_10 ++ v39Block5_11 ++ v39Block5_12 ++ v39Block5_13 ++ v39Block5_14 ++ v39Block5_15 ++ v39Block5_16 ++ v39Block5_17 ++ v39Block5_18 ++ v39Block5_19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check5 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket4 5 v39Nodes5 = true := by
  unfold v39Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v39Test5_0,v39Test5_1⟩,v39Test5_2⟩,v39Test5_3⟩,v39Test5_4⟩,v39Test5_5⟩,v39Test5_6⟩,v39Test5_7⟩,v39Test5_8⟩,v39Test5_9⟩,v39Test5_10⟩,v39Test5_11⟩,v39Test5_12⟩,v39Test5_13⟩,v39Test5_14⟩,v39Test5_15⟩,v39Test5_16⟩,v39Test5_17⟩,v39Test5_18⟩,v39Test5_19⟩
def v39Bucket5 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 5 xs.toFinset) v39Bucket5 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39Bucket4Ok v39Check5
def v39Block6_0 : List NodeSpec := [([0,1,2,3,4,5,17],[0,1,2,7,8,11],[0,2]),([0,1,3,4,28],[0,2,5,6,14,15],[0,1,3]),([0,1,2,3,4,28],[0,1,2,5,6,7,8,14,15,16],[0,1]),([0,2,3,4,6,13],[0,1,5,8,17,20],[0,1]),([0,1,2,3,4,6,17],[1,7,8,11,17],[0,2]),([0,1,3,4,58],[1,5,17,24,25,26],[0,1,3]),([0,1,2,3,4,58],[1,5,7,8,16,17,24,25,26],[0,1]),([0,1,2,3,4,7,17],[1,7,8,28],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_0 = true := by decide +kernel
def v39Block6_1 : List NodeSpec := [([0,1,2,3,4,69],[0,1,7,8,16],[0,1]),([0,2,3,4,8,13],[0,1,5,8,20,31],[0,1]),([0,1,2,3,4,8,17],[1,5,7,8,31],[0,2]),([0,1,2,3,4,42],[5,6,7,16,35],[0,1]),([0,1,2,3,4,9,11],[7,8],[0,2]),([0,1,2,3,4,9,15],[7,8],[0]),([0,1,2,3,4,41],[0,1,2,5,6,7,8,16,38],[0,1]),([0,1,2,3,4,9,41],[0,1,5,8,38],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_1 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_1 = true := by decide +kernel
def v39Block6_2 : List NodeSpec := [([0,1,2,3,4,9,42],[1,5,35],[0]),([0,1,3,4,9,17],[0,7,8,36,39],[0]),([0,1,2,3,4,9,29],[7,8,16,36],[0,1,3,4]),([0,1,2,3,4,19],[1,16,43,45],[0,1,2,4]),([0,1,2,3,4,9,19],[5,7,37,45],[0,2]),([0,1,2,3,4,87],[0,1,7,8,16,36,46,47],[0,1,2]),([0,1,2,3,4,9,87],[0,7,8,36],[0,2]),([0,1,2,3,4,10,29],[0,7,8,16,48],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_2 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_2 = true := by decide +kernel
def v39Block6_3 : List NodeSpec := [([0,1,2,3,4,88],[0,1,5,7,8,16,50,51],[0]),([0,1,2,3,4,12,29],[1,7,8,16,52],[0,1]),([0,1,2,3,4,95],[0,1,5,7,8,16,54],[0]),([0,1,2,3,4,49],[1,5,7,8,16,20,34,57],[0,1,2,5]),([0,1,2,3,4,13,49],[0,1,5,8,34],[0]),([0,1,2,3,4,13,42],[0,5,6],[0]),([0,1,2,3,4,13,15],[7,8],[0,2]),([0,1,3,4,13,17],[1,7,8,20,55],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_3 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_3 = true := by decide +kernel
def v39Block6_4 : List NodeSpec := [([0,1,2,3,4,13,29],[1,7,8,16,55],[0,1,3,4]),([0,1,2,3,4,50],[0,1,7,8,16,55,61,62],[0,1,2]),([0,1,2,3,4,13,50],[1,7,8,55],[0]),([0,1,2,3,4,39],[0,16,54,63],[0,1,2,4]),([0,1,2,3,4,13,39],[7,56,63],[0]),([0,1,2,3,4,17,18],[0,7,8,11,65],[0,2]),([0,1,2,3,4,17,19],[0,11,43],[0,2]),([0,1,2,3,4,17,20],[0,68],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_4 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_4 = true := by decide +kernel
def v39Block6_5 : List NodeSpec := [([0,1,2,3,4,21],[1,7,8,16,69,70],[0,2,3]),([0,1,2,3,4,17,21],[0,7,8,69],[0,2]),([0,1,2,3,4,22],[0,7,8,16,64,71],[0,2,3]),([0,1,2,3,4,17,22],[1,7,8,64],[0,2]),([0,1,2,3,4,17,38],[1,73],[0,2]),([0,1,2,3,4,17,39],[1,11,54],[0,2]),([0,1,2,3,4,17,40],[1,7,8,11,75],[0,2]),([0,1,3,4,17,26],[7,8,11,16,77],[0,1,2,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_5 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_5 = true := by decide +kernel
def v39Block6_6 : List NodeSpec := [([0,1,2,3,4,43],[0,1,11,79,80],[0,2,3]),([0,1,2,3,4,17,43],[11,16,79],[0,2,3]),([0,1,2,3,4,44],[0,1,7,8,11,81,82],[0,2,3]),([0,1,2,3,4,17,44],[7,8,11,16,81],[0,1,3,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test6_6 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Block6_6 = true := by decide +kernel
def v39Nodes6 : List NodeSpec := v39Block6_0 ++ v39Block6_1 ++ v39Block6_2 ++ v39Block6_3 ++ v39Block6_4 ++ v39Block6_5 ++ v39Block6_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check6 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket5 6 v39Nodes6 = true := by
  unfold v39Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v39Test6_0,v39Test6_1⟩,v39Test6_2⟩,v39Test6_3⟩,v39Test6_4⟩,v39Test6_5⟩,v39Test6_6⟩
def v39Bucket6 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 6 xs.toFinset) v39Bucket6 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39Bucket5Ok v39Check6
def v39Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,7,8,16],[0,1,2,3]),([0,1,2,3,4,6],[0,1,5,7,8,16,17,18,19],[0,1,2,3]),([0,1,2,3,4,7],[0,1,7,8,16,28,29,30],[0,1,2,3]),([0,1,2,3,4,8],[0,1,5,7,8,16,31,32,33],[0,1,2,3]),([0,1,2,3,4,9],[0,1,5,7,8,16,36,37],[0,1]),([0,1,2,3,4,10],[0,1,5,7,8,16,48,49],[0,1]),([0,1,2,3,4,12],[0,1,5,7,8,16,52,53],[0,1]),([0,1,2,3,4,13],[0,1,5,7,8,16,55,56],[0,1,2,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test7_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket6 7 v39Block7_0 = true := by decide +kernel
def v39Block7_1 : List NodeSpec := [([0,1,2,3,4,17],[0,1,7,8,11,16],[0,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test7_1 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket6 7 v39Block7_1 = true := by decide +kernel
def v39Nodes7 : List NodeSpec := v39Block7_0 ++ v39Block7_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check7 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket6 7 v39Nodes7 = true := by
  unfold v39Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v39Test7_0,v39Test7_1⟩
def v39Bucket7 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 7 xs.toFinset) v39Bucket7 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39Bucket6Ok v39Check7
def v39Block8_0 : List NodeSpec := [([0,1,2,3,4],[7,8,16],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Test8_0 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket7 8 v39Block8_0 = true := by decide +kernel
def v39Nodes8 : List NodeSpec := v39Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Check8 : checkNodesBT v39W v39G v39Mask v39Pools v39Autos v39Bucket7 8 v39Nodes8 = true := v39Test8_0
def v39Bucket8 : BT (List (List Nat)) := buildBucketsBT v39W v39Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v39G 8 xs.toFinset) v39Bucket8 := buildBucketsBT_sound (by decide) v39Pairs v39WOk v39PoolsOk v39AutosOk v39Bucket7Ok v39Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 9 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v39Bucket8Ok (by decide +kernel)
def v40R : List Nat := varsOf 30
def v40G : Nat := 0xfcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v6Bound
def v41R : List Nat := varsOf 46
def v41G : Nat := 0xfcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v41Bound : Lower v41R v41G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v19Bound
def v42R : List Nat := varsOf 54
def v42G : Nat := 0xfcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0fcfcfcfcfcfcc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bound : Lower v42R v42G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,2,18)]) (by decide +kernel) v19Bound
def v43R : List Nat := varsOf 58
def v43G : Nat := 0xffffffccffcccc00ffffffccffcccc00ffffffccffcccc00ffffffccffcccc00
def v43Pos : List Nat := [18,24,10,10,24,18,34,48,40,48,34,40]
def v43Neg : List Nat := [16,16,2,8,8,2,2,16,8,32,32,32]
def v43Mask : Nat := fullMask 12
def v43Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v43Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v43W : BT Decor := buildWiresBT 4 v43Base v43Steps
def v43AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(1,3)],[(1,4)],[(1,5)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(1,3)],[(3,4),(1,3)],[(3,5),(1,3)],[(3,4),(1,4)],[(4,5),(1,4)],[(3,5),(1,4)],[(3,5),(1,5)],[(4,5),(1,5)],[(3,4),(1,5)],[(4,5),(3,4),(1,3)],[(4,5),(3,5),(1,3)],[(4,5),(3,4),(1,4)],[(4,5),(3,5),(1,4)],[(4,5),(3,5),(1,5)],[(4,5),(3,4),(1,5)]]
def v43Autos : BT (List (Nat × Nat)) := btOfList 5 v43AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Pairs : goodPairs v43G v43Pos v43Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43BaseOk : ∀ x ∈ v43Base, faithful v43Pos v43Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43WOk : btAll (fun x => faithful v43Pos v43Neg x ∧ x.1 < 2^256) v43W := buildWiresBT_faithful v43BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v43G = v43G) v43Autos := btAll_ofList (autos_of (by decide +kernel))
def v43SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v43Slices : BT (Option (Nat × Nat)) := btOfList 2 v43SliceList
def v43Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v43Pools : BT (Option BoundPool) := buildPoolsBT 2 v43W v43R v43Slices v43Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Slice3 : Slice v43R v43G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Slice2 : Slice v43R v43G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Slice1 : Slice v43R v43G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Slice0 : Slice v43R v43G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v43R v43G p.1 p.2) v43Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v43R v43G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v43Slice0) (forall_cons (fun _ h => by cases h; exact v43Slice1) (forall_cons (fun _ h => by cases h; exact v43Slice2) (forall_cons (fun _ h => by cases h; exact v43Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v43R v43G c) v43Pools := buildPoolsBT_sound v43SlicesOk
def v43Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v43G (3 - 1) xs.toFinset) v43Empty := trivial
def v43Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Test3_0 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Empty 3 v43Block3_0 = true := by decide +kernel
def v43Nodes3 : List NodeSpec := v43Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Check3 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Empty 3 v43Nodes3 = true := v43Test3_0
def v43Bucket3 : BT (List (List Nat)) := buildBucketsBT v43W v43Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v43G 3 xs.toFinset) v43Bucket3 := buildBucketsBT_sound (by decide) v43Pairs v43WOk v43PoolsOk v43AutosOk v43EmptyOk v43Check3
def v43Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Test4_0 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket3 4 v43Block4_0 = true := by decide +kernel
def v43Nodes4 : List NodeSpec := v43Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Check4 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket3 4 v43Nodes4 = true := v43Test4_0
def v43Bucket4 : BT (List (List Nat)) := buildBucketsBT v43W v43Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v43G 4 xs.toFinset) v43Bucket4 := buildBucketsBT_sound (by decide) v43Pairs v43WOk v43PoolsOk v43AutosOk v43Bucket3Ok v43Check4
def v43Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Test5_0 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket4 5 v43Block5_0 = true := by decide +kernel
def v43Nodes5 : List NodeSpec := v43Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Check5 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket4 5 v43Nodes5 = true := v43Test5_0
def v43Bucket5 : BT (List (List Nat)) := buildBucketsBT v43W v43Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v43G 5 xs.toFinset) v43Bucket5 := buildBucketsBT_sound (by decide) v43Pairs v43WOk v43PoolsOk v43AutosOk v43Bucket4Ok v43Check5
def v43Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Test6_0 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket5 6 v43Block6_0 = true := by decide +kernel
def v43Nodes6 : List NodeSpec := v43Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Check6 : checkNodesBT v43W v43G v43Mask v43Pools v43Autos v43Bucket5 6 v43Nodes6 = true := v43Test6_0
def v43Bucket6 : BT (List (List Nat)) := buildBucketsBT v43W v43Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v43G 6 xs.toFinset) v43Bucket6 := buildBucketsBT_sound (by decide) v43Pairs v43WOk v43PoolsOk v43AutosOk v43Bucket5Ok v43Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bound : Lower v43R v43G 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) v43Bucket6Ok (by decide +kernel)
def v44R : List Nat := varsOf 60
def v44G : Nat := 0xfffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000
def v44Pos : List Nat := [20,24,12,12,24,20,36,48,40,48,36,40]
def v44Neg : List Nat := [16,16,4,8,8,4,4,16,8,32,32,32]
def v44Mask : Nat := fullMask 12
def v44Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1133,100),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,2334,280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,691,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,4032,3584)]
def v44Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v44W : BT Decor := buildWiresBT 4 v44Base v44Steps
def v44AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(2,3)],[(2,4)],[(2,5)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(2,3)],[(3,4),(2,3)],[(3,5),(2,3)],[(3,4),(2,4)],[(4,5),(2,4)],[(3,5),(2,4)],[(3,5),(2,5)],[(4,5),(2,5)],[(3,4),(2,5)],[(4,5),(3,4),(2,3)],[(4,5),(3,5),(2,3)],[(4,5),(3,4),(2,4)],[(4,5),(3,5),(2,4)],[(4,5),(3,5),(2,5)],[(4,5),(3,4),(2,5)]]
def v44Autos : BT (List (Nat × Nat)) := btOfList 5 v44AutoList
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
def v44SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def v44Slices : BT (Option (Nat × Nat)) := btOfList 2 v44SliceList
def v44Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v44Pools : BT (Option BoundPool) := buildPoolsBT 2 v44W v44R v44Slices v44Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice3 : Slice v44R v44G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice2 : Slice v44R v44G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice1 : Slice v44R v44G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Slice0 : Slice v44R v44G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v44R v44G p.1 p.2) v44Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v44R v44G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v44Slice0) (forall_cons (fun _ h => by cases h; exact v44Slice1) (forall_cons (fun _ h => by cases h; exact v44Slice2) (forall_cons (fun _ h => by cases h; exact v44Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v44R v44G c) v44Pools := buildPoolsBT_sound v44SlicesOk
def v44Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G (3 - 1) xs.toFinset) v44Empty := trivial
def v44Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test3_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Empty 3 v44Block3_0 = true := by decide +kernel
def v44Nodes3 : List NodeSpec := v44Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check3 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Empty 3 v44Nodes3 = true := v44Test3_0
def v44Bucket3 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 3 xs.toFinset) v44Bucket3 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44EmptyOk v44Check3
def v44Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Test4_0 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket3 4 v44Block4_0 = true := by decide +kernel
def v44Nodes4 : List NodeSpec := v44Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Check4 : checkNodesBT v44W v44G v44Mask v44Pools v44Autos v44Bucket3 4 v44Nodes4 = true := v44Test4_0
def v44Bucket4 : BT (List (List Nat)) := buildBucketsBT v44W v44Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v44G 4 xs.toFinset) v44Bucket4 := buildBucketsBT_sound (by decide) v44Pairs v44WOk v44PoolsOk v44AutosOk v44Bucket3Ok v44Check4
def v44Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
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
def v44Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bound : Lower v44R v44G 7 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) v44Bucket6Ok (by decide +kernel)
def v45R : List Nat := varsOf 62
def v45G : Nat := 0xfcfcfcc0fcc0c000fcfcfcc0fcc0c000fcfcfcc0fcc0c000fcfcfcc0fcc0c000
def v45Pos : List Nat := [26,28,14,14,22,28,14,28,22,44,38,38,22,26,26,42,38,42,50,50]
def v45Neg : List Nat := [24,24,10,12,20,20,6,12,6,12,6,36,18,18,10,10,34,34,18,34]
def v45Mask : Nat := fullMask 20
def v45Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xffd5d,0xff544),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x11ffe,4088),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2e2ef,0xc28f),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xc71b3,0x43033),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xf8e00,0xb0800)]
def v45Steps : List (Nat × Nat × Nat) := []
def v45W : BT Decor := buildWiresBT 3 v45Base v45Steps
def v45AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(1,2)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(1,2)],[(3,4),(1,2)],[(3,5),(1,2)],[(4,5),(3,4),(1,2)],[(4,5),(3,5),(1,2)]]
def v45Autos : BT (List (Nat × Nat)) := btOfList 4 v45AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Pairs : goodPairs v45G v45Pos v45Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45BaseOk : ∀ x ∈ v45Base, faithful v45Pos v45Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45WOk : btAll (fun x => faithful v45Pos v45Neg x ∧ x.1 < 2^256) v45W := buildWiresBT_faithful v45BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v45G = v45G) v45Autos := btAll_ofList (autos_of (by decide +kernel))
def v45SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,7),some (subcubeFast 0 4,7),some (subcubeFast 8 0,7),some (subcubeFast 16 0,7)]
def v45Slices : BT (Option (Nat × Nat)) := btOfList 2 v45SliceList
def v45Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v45Pools : BT (Option BoundPool) := buildPoolsBT 2 v45W v45R v45Slices v45Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Slice3 : Slice v45R v45G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Slice2 : Slice v45R v45G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Slice1 : Slice v45R v45G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Slice0 : Slice v45R v45G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v45R v45G p.1 p.2) v45Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v45R v45G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v45Slice0) (forall_cons (fun _ h => by cases h; exact v45Slice1) (forall_cons (fun _ h => by cases h; exact v45Slice2) (forall_cons (fun _ h => by cases h; exact v45Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v45R v45G c) v45Pools := buildPoolsBT_sound v45SlicesOk
def v45Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v45G (8 - 1) xs.toFinset) v45Empty := trivial
def v45Block8_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Test8_0 : checkNodesBT v45W v45G v45Mask v45Pools v45Autos v45Empty 8 v45Block8_0 = true := by decide +kernel
def v45Nodes8 : List NodeSpec := v45Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Check8 : checkNodesBT v45W v45G v45Mask v45Pools v45Autos v45Empty 8 v45Nodes8 = true := v45Test8_0
def v45Bucket8 : BT (List (List Nat)) := buildBucketsBT v45W v45Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v45G 8 xs.toFinset) v45Bucket8 := buildBucketsBT_sound (by decide) v45Pairs v45WOk v45PoolsOk v45AutosOk v45EmptyOk v45Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bound : Lower v45R v45G 9 := lower_of_forestBT (essPairs := [(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,6,22),(VAR 5,6,38)]) (by decide +kernel) v45Bucket8Ok (by decide +kernel)
def v46R : List Nat := varsOf 31
def v46G : Nat := 0xfefefeeafefefeeafefefeeafefefeeafefefeeafefefeeafefefeeafefefeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v46Bound : Lower v46R v46G 6 := lift_of (z := 9) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 3,2,10)]) (by decide +kernel) v6Bound
def v47R : List Nat := varsOf 47
def v47G : Nat := 0xfefefefefeeafeeafefefefefeeafeeafefefefefeeafeeafefefefefeeafeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v47Bound : Lower v47R v47G 6 := lift_of (z := 9) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 3,2,10)]) (by decide +kernel) v19Bound
def v48R : List Nat := varsOf 55
def v48G : Nat := 0xfefefefefefeeaeafefefefefefeeaeafefefefefefeeaeafefefefefefeeaea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bound : Lower v48R v48G 6 := lift_of (z := 17) (o := 0) (essPairs := [(VAR 0,0,1),(VAR 4,2,18)]) (by decide +kernel) v19Bound
def v49R : List Nat := varsOf 59
def v49G : Nat := 0xffffffeeffeeeeaaffffffeeffeeeeaaffffffeeffeeeeaaffffffeeffeeeeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bound : Lower v49R v49G 8 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v43Bound
def v50R : List Nat := varsOf 61
def v50G : Nat := 0xfffffffafffafaaafffffffafffafaaafffffffafffafaaafffffffafffafaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bound : Lower v50R v50G 8 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v44Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfefefeeafeeaeaa8fefefeeafeeaeaa8fefefeeafeeaeaa8fefefeeafeeaeaa8
def v0Pos : List Nat := [5,14,3,3,5,14,5,7,14,9,11,22,17,19,38,33,35,22,38,28,26,26,28,28,42,42,44,44,50,38,33,42,50,52,9,50,9,52,26,13,3,25,41,22,7,3,44,14,11,22,38,14,22,38,26,28,50,44,52,21,49,3]
def v0Neg : List Nat := [4,12,1,2,6,10,1,6,6,1,10,6,1,18,6,1,34,18,34,24,10,18,20,12,10,34,12,36,18,36,32,40,48,20,10,34,8,36,24,12,10,24,40,20,1,6,40,8,1,16,32,0,0,0,0,0,56,56,48,20,48,0]
def v0Mask : Nat := fullMask 62
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x380137944001b6dd,0x1100000009244),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x217fb949b3376dae,0x210c13376db8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xebed8a22cce49f3,0x80028a22cc04993),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x2c9c6d48ff80722,0x300c7d485980422),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1dd20a6b10fa3800,0x1f020a43106a2000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1724442bff05c000,0x17044429ea050000)]
def v0Steps : List (Nat × Nat × Nat) := [(1,0,1),(3,0,1),(1,0,3),(0,1,2),(1,1,2),(2,1,2),(1,1,3),(1,2,4),(1,2,6),(3,2,6),(1,3,4),(1,0,16),(3,0,16),(1,1,16),(1,3,5),(1,0,20),(1,4,5),(1,0,22),(3,0,22),(2,6,16),(1,16,20),(3,5,6),(3,5,16),(3,3,6),(1,0,26),(3,0,26),(3,0,10),(0,2,26),(3,2,26),(3,3,10),(3,4,10),(3,5,10),(0,10,26),(2,10,26),(3,10,26),(1,0,11),(3,11,26),(0,1,26),(3,1,26),(0,14,26),(1,0,45),(3,0,45),(1,0,28),(1,4,25),(1,0,9),(3,9,21),(2,26,50),(3,9,10),(1,9,26),(3,9,26),(1,0,55),(0,10,55),(2,10,55),(3,5,30),(0,10,30),(3,9,30),(0,10,17),(1,5,18),(0,10,63),(0,10,16),(2,10,65),(1,5,65),(1,4,66),(1,5,66),(1,2,7),(1,2,43),(1,2,44),(1,1,38),(2,10,28),(3,4,12),(3,5,12),(1,5,75),(0,26,70)]
def v0W : BT Decor := buildWiresBT 7 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,5)],[(1,2)],[(4,5),(3,4)],[(4,5),(3,5)],[(4,5),(1,2)],[(3,4),(1,2)],[(3,5),(1,2)],[(4,5),(3,4),(1,2)],[(4,5),(3,5),(1,2)]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 4 v0AutoList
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,8),some (subcubeFast 0 4,8),some (subcubeFast 0 8,6),some (subcubeFast 0 16,6),some (subcubeFast 0 32,6),some (subcubeFast 1 0,9),some (subcubeFast 1 2,7),some (subcubeFast 1 4,7),some (subcubeFast 1 8,5),some (subcubeFast 1 16,5),some (subcubeFast 1 32,5),some (subcubeFast 2 0,9),some (subcubeFast 2 4,5),some (subcubeFast 3 0,5),some (subcubeFast 4 0,9),some (subcubeFast 4 2,5),some (subcubeFast 8 0,9),some (subcubeFast 8 2,5),some (subcubeFast 8 4,5),some (subcubeFast 8 16,5),some (subcubeFast 8 32,5),some (subcubeFast 9 0,7),some (subcubeFast 9 2,4),some (subcubeFast 9 32,4),some (subcubeFast 10 0,6),some (subcubeFast 16 0,9),some (subcubeFast 16 8,5),some (subcubeFast 16 32,5),some (subcubeFast 17 0,7),some (subcubeFast 18 0,6),some (subcubeFast 20 0,6),some (subcubeFast 24 0,6),some (subcubeFast 32 0,9),some (subcubeFast 32 8,5),some (subcubeFast 32 16,5),some (subcubeFast 33 0,7),some (subcubeFast 34 0,6),some (subcubeFast 40 0,6),some (subcubeFast 48 0,6)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(5,[]),(11,[]),(0,[]),(14,[(1,0,1)]),(7,[]),(16,[(1,0,1)]),(25,[(1,0,1)]),(32,[(1,0,1)]),(14,[]),(1,[]),(5,[(1,3,4)]),(11,[(1,3,4)]),(21,[]),(0,[(1,3,4)]),(14,[(1,0,1),(1,3,4)]),(7,[(1,3,4)]),(32,[(1,0,1),(1,3,4)]),(14,[(1,3,4)]),(1,[(1,3,4)]),(1,[(1,0,1)]),(5,[(1,3,4),(1,3,5)]),(11,[(1,3,4),(1,3,5)]),(0,[(1,3,4),(1,3,5)]),(25,[(1,0,1),(1,3,5)]),(14,[(1,3,4),(1,3,5)]),(1,[(1,3,4),(1,3,5)]),(5,[(1,3,4),(1,3,5),(1,4,5)]),(11,[(1,3,4),(1,3,5),(1,4,5)]),(21,[(1,4,5)]),(28,[(1,3,5)]),(0,[(1,3,4),(1,3,5),(1,4,5)]),(14,[(1,3,4),(1,3,5),(1,4,5)]),(1,[(1,3,4),(1,3,5),(1,4,5)]),(31,[]),(2,[(1,4,5)]),(37,[]),(38,[]),(3,[(1,3,5)]),(16,[(1,0,1),(1,4,5)]),(25,[(1,3,5)]),(37,[(1,0,1)]),(32,[(1,3,4)]),(35,[(1,3,4)]),(31,[(1,0,1)]),(2,[]),(16,[]),(25,[]),(28,[]),(5,[(1,3,4),(3,5,6)]),(5,[(3,5,6)]),(21,[(3,5,6)]),(11,[(1,3,4),(3,5,6)]),(11,[(3,5,6)]),(14,[(1,3,4),(1,0,1),(3,5,6)]),(14,[(1,0,1),(3,5,6)]),(1,[(1,0,1),(3,5,6)]),(16,[(1,0,1),(3,5,6)]),(25,[(1,0,1),(3,5,6)]),(32,[(1,3,4),(1,0,1)]),(3,[]),(4,[]),(31,[(1,0,1),(3,5,6)]),(20,[]),(5,[(1,3,4),(1,3,5),(1,16,20)]),(11,[(1,3,4),(1,3,5),(1,16,20)]),(21,[(1,16,20)]),(16,[(1,0,1),(1,16,20)]),(8,[]),(14,[(1,3,4),(1,3,5),(1,16,20)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(13,[]),(16,[(1,16,20)]),(32,[]),(15,[]),(38,[(1,0,1)]),(5,[(1,3,4),(3,5,16)]),(11,[(1,3,4),(3,5,16)]),(10,[]),(0,[(1,3,4),(3,5,16)]),(16,[(1,0,1),(3,5,16)]),(25,[(1,0,1),(3,5,16)]),(14,[(1,3,4),(3,5,16)]),(1,[(1,3,4),(3,5,16)]),(16,[(3,5,16)]),(21,[(3,5,16)]),(25,[(3,5,16)]),(28,[(3,5,16)]),(5,[(1,3,4),(2,6,16)]),(11,[(1,3,4),(2,6,16)]),(14,[(1,0,1),(1,3,4),(2,6,16)]),(16,[(1,0,1),(2,6,16)]),(25,[(1,0,1),(2,6,16)]),(7,[(1,3,4),(2,6,16)]),(32,[(1,0,1),(1,3,4),(2,6,16)]),(5,[(3,3,6)]),(11,[(3,3,6)]),(14,[(1,0,1),(3,3,6)]),(7,[(3,3,6)]),(25,[(1,0,1),(3,3,6)]),(32,[(1,0,1),(3,3,6)]),(5,[(1,3,4),(2,6,16),(1,4,25)]),(11,[(1,3,4),(2,6,16),(1,4,25)]),(28,[(2,6,16)]),(21,[(2,6,16),(1,4,25)]),(16,[(1,0,1),(2,6,16),(1,4,25)]),(29,[]),(0,[(1,3,4),(1,4,25)]),(33,[]),(34,[]),(17,[]),(11,[(1,0,3)]),(6,[]),(14,[(1,0,3)]),(25,[(1,0,3)]),(32,[(1,0,3)]),(11,[(1,0,3),(1,3,4)]),(6,[(1,3,4)]),(14,[(1,0,3),(1,3,4)]),(32,[(1,0,3),(1,3,4)]),(0,[(1,0,3)]),(1,[(1,0,3)]),(5,[(1,3,4),(1,4,5)]),(16,[(1,4,5)]),(11,[(1,0,3),(1,3,4),(1,4,5)]),(6,[(1,3,4),(1,4,5)]),(14,[(1,0,3),(1,3,4),(1,4,5)]),(7,[(1,3,4),(1,4,5)]),(6,[(1,3,4),(1,3,5),(1,4,5)]),(31,[(1,0,20)]),(3,[(1,3,5),(1,0,20)]),(38,[(1,0,20)]),(25,[(0,1,2)]),(7,[(1,3,4),(1,3,5),(1,4,5)]),(4,[(1,3,4)]),(25,[(1,3,5),(1,0,20)]),(35,[]),(16,[(1,0,20),(1,4,5)]),(32,[(1,3,4),(1,0,20)]),(11,[(1,3,4),(1,3,5),(1,0,20)]),(6,[(1,3,4),(1,3,5)]),(14,[(1,3,4),(1,3,5),(1,0,20)]),(7,[(1,3,4),(1,3,5)]),(16,[(1,0,20)]),(25,[(1,0,3),(1,3,5)]),(5,[(0,1,2),(1,1,2)]),(3,[(1,0,3)]),(4,[(1,0,3)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(15,[(1,0,3)]),(11,[(1,0,3),(1,3,4),(3,5,16)]),(6,[(1,3,4),(3,5,16)]),(14,[(1,0,3),(1,3,4),(3,5,16)]),(25,[(1,0,3),(3,5,16)]),(7,[(1,3,4),(3,5,16)]),(5,[(1,4,5)]),(11,[(1,0,3),(1,4,5)]),(6,[(1,4,5)]),(14,[(1,0,3),(1,4,5)]),(11,[(1,4,5)]),(0,[(1,4,5)]),(7,[(1,4,5)]),(14,[(1,4,5)]),(1,[(1,4,5)]),(9,[]),(16,[(1,16,20),(1,0,26)]),(25,[(1,3,5),(1,0,26)]),(32,[(1,3,4),(1,0,26)]),(11,[(1,3,4),(1,0,16)]),(14,[(1,3,4),(1,0,16)]),(16,[(1,0,16)]),(25,[(1,0,16)]),(32,[(1,3,4),(1,0,16)]),(21,[(1,16,20),(3,5,30)]),(16,[(1,16,20),(1,0,26),(3,5,30)]),(25,[(1,3,5),(1,0,26),(3,5,30)]),(28,[(1,3,5),(3,5,30)]),(16,[(1,1,2)]),(25,[(1,1,2)]),(32,[(1,1,2)]),(5,[(1,1,2),(1,3,4)]),(32,[(1,1,2),(1,3,4)]),(0,[(1,3,4),(1,0,16)]),(21,[(1,1,2)]),(16,[(1,1,2),(1,0,16)]),(25,[(1,1,2),(1,0,16)]),(5,[(1,1,2),(1,3,4),(0,10,17)]),(11,[(1,3,4),(1,0,16),(0,10,17)]),(14,[(1,3,4),(1,0,16),(0,10,17)]),(16,[(1,1,2),(1,0,16),(0,10,17)]),(25,[(1,1,2),(1,0,16),(0,10,17)]),(22,[]),(16,[(1,1,2),(3,0,16)]),(25,[(1,1,2),(3,0,16)]),(0,[(1,3,4),(3,0,16)]),(11,[(1,3,4),(3,0,16)]),(14,[(1,3,4),(3,0,16)]),(16,[(3,0,16)]),(25,[(3,0,16)]),(32,[(1,3,4),(3,0,16)]),(11,[(1,3,4),(3,0,16),(1,5,18)]),(6,[(1,3,4),(1,5,18)]),(31,[(1,1,2)]),(25,[(1,1,2),(1,3,5)]),(11,[(1,3,4),(1,0,16),(1,3,5)]),(6,[(1,3,5),(1,3,4)]),(11,[(1,3,4),(3,0,16),(1,3,5)]),(6,[(1,3,5),(1,4,5),(1,3,4)]),(8,[(1,4,5)]),(0,[(1,3,5),(1,4,5),(1,3,4)]),(16,[(1,1,2),(1,4,5)]),(37,[(1,1,2)]),(27,[]),(11,[(1,3,5),(1,3,4),(0,10,16)]),(0,[(1,3,5),(1,3,4)]),(32,[(1,1,2),(1,3,4),(0,10,16)]),(5,[(1,3,4),(1,1,2),(3,3,10)]),(11,[(1,3,4),(3,3,10)]),(14,[(1,3,4),(3,3,10)]),(25,[(1,1,2),(3,3,10)]),(32,[(1,3,4),(1,1,2),(3,3,10)]),(5,[(1,1,2),(3,3,10)]),(11,[(1,3,4),(3,5,10)]),(14,[(1,3,4),(3,5,10)]),(16,[(1,1,2),(3,5,10)]),(25,[(1,1,2),(3,5,10)]),(5,[(1,3,4),(1,1,2),(3,5,10)]),(5,[(1,1,2),(3,5,10)]),(23,[]),(11,[(3,5,10)]),(14,[(3,5,10)]),(32,[(1,3,4),(1,1,2)]),(14,[(3,0,1)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(3,[(3,0,1)]),(4,[(3,0,1)]),(16,[(1,1,2),(1,16,20)]),(16,[(0,1,2),(1,1,2),(1,16,20)]),(25,[(0,1,2),(1,1,2),(1,3,5)]),(32,[(0,1,2),(1,1,2),(1,3,4)]),(5,[(1,1,2),(0,1,2)]),(38,[(0,1,2),(1,1,2)]),(37,[(0,1,2),(1,1,2)]),(31,[(0,1,2),(1,1,2)]),(12,[]),(24,[(1,16,20)]),(29,[(1,3,5)]),(36,[(1,3,4)]),(25,[(1,3,5),(1,1,2),(3,3,10)]),(38,[(1,1,2)]),(32,[(0,1,2),(1,1,2)]),(16,[(1,1,2),(1,16,20),(0,10,26)]),(16,[(1,1,2),(3,5,16)]),(25,[(1,1,2),(3,5,16)]),(11,[(1,3,4),(3,5,16),(1,0,28)]),(11,[(1,3,4),(3,5,16),(2,10,28)]),(11,[(1,3,4),(0,10,16)]),(14,[(1,3,4),(0,10,16)]),(5,[(1,1,2),(1,3,4),(0,10,16)]),(16,[(1,1,2),(0,10,16)]),(25,[(1,1,2),(0,10,16)]),(11,[(1,3,4),(0,10,16),(1,5,65)]),(0,[(1,3,4),(1,5,65)]),(11,[(1,3,4),(0,10,16),(2,10,65)]),(14,[(1,3,4),(0,10,16),(2,10,65)]),(16,[(1,1,2),(0,10,16),(2,10,65)]),(25,[(1,1,2),(0,10,16),(2,10,65)]),(19,[]),(26,[]),(0,[(1,3,4),(1,5,66)]),(11,[(3,3,10)]),(14,[(3,3,10)]),(32,[(1,1,2),(3,3,10)]),(6,[(1,3,4),(1,4,66)]),(0,[(1,3,4),(1,4,66)]),(1,[(1,3,4),(1,4,66)]),(7,[(1,3,4),(1,4,66)]),(18,[]),(5,[(1,1,3)]),(14,[(1,1,3)]),(25,[(1,1,3)]),(32,[(1,1,3)]),(5,[(1,1,3),(1,2,4)]),(0,[(1,2,4)]),(11,[(1,2,4)]),(1,[(1,1,3)]),(6,[(1,2,4)]),(16,[(1,2,4)]),(32,[(1,1,3),(1,2,4)]),(5,[(1,2,4)]),(7,[(1,1,3)]),(32,[(1,2,4)]),(11,[(1,2,4),(3,5,12)]),(1,[(1,1,3),(3,5,12)]),(14,[(1,1,3),(3,5,12)]),(16,[(1,2,4),(3,5,12)]),(25,[(1,1,3),(3,5,12)]),(5,[(1,1,3),(3,5,12)]),(7,[(1,1,3),(3,5,12)]),(11,[(3,5,12)]),(16,[(3,5,12)]),(24,[(1,2,4)]),(30,[]),(24,[]),(5,[(1,1,3),(1,4,5)]),(14,[(1,1,3),(1,4,5)]),(0,[(1,4,5),(1,0,22)]),(28,[(1,1,3)]),(11,[(1,4,5),(1,0,22)]),(16,[(1,4,5),(1,0,22)]),(14,[(1,4,5),(1,0,22)]),(1,[(1,4,5),(1,0,22)]),(25,[(1,0,22)]),(32,[(1,0,22)]),(25,[(1,1,3),(3,0,22)]),(32,[(1,1,3),(3,0,22)]),(0,[(1,4,5),(3,0,22)]),(11,[(1,4,5),(3,0,22)]),(16,[(1,4,5),(3,0,22)]),(14,[(1,4,5),(3,0,22)]),(1,[(1,4,5),(3,0,22)]),(25,[(3,0,22)]),(32,[(3,0,22)]),(38,[(1,1,3)]),(5,[(1,1,3),(3,4,12)]),(11,[(3,4,12)]),(14,[(1,1,3),(3,4,12)]),(16,[(3,4,12)]),(32,[(1,1,3),(3,4,12)]),(5,[(1,1,3),(3,4,12),(1,5,75)]),(0,[(1,5,75)]),(11,[(3,4,12),(1,5,75)]),(6,[(1,5,75)]),(14,[(1,1,3),(3,4,12),(1,5,75)]),(16,[(3,4,12),(1,5,75)]),(25,[(1,1,3),(1,5,75)]),(25,[(3,0,16),(1,3,5)]),(14,[(1,3,4),(3,0,16),(1,3,5)]),(37,[(3,0,16)]),(38,[(3,0,16)]),(16,[(3,0,16),(1,4,5)]),(5,[(1,3,4),(1,5,18)]),(14,[(1,3,4),(3,0,16),(1,5,18)]),(16,[(3,0,16),(1,5,18)]),(25,[(3,0,16),(1,5,18)]),(7,[(1,3,4),(1,5,18)]),(5,[(1,3,4),(1,1,16)]),(14,[(1,3,4),(1,1,16)]),(16,[(1,1,16)]),(25,[(1,1,16)]),(32,[(1,3,4),(1,1,16)]),(16,[(3,0,1),(1,16,20)]),(25,[(3,0,1),(1,3,5)]),(32,[(3,0,1),(1,3,4)]),(38,[(3,0,1)]),(37,[(3,0,1)]),(31,[(3,0,1)]),(16,[(1,16,20),(3,0,26)]),(25,[(1,3,5),(3,0,26)]),(32,[(1,3,4),(3,0,26)]),(16,[(0,1,2),(1,16,20)]),(25,[(0,1,2),(1,3,5)]),(32,[(0,1,2),(1,3,4)]),(38,[(0,1,2)]),(37,[(0,1,2)]),(31,[(0,1,2)]),(16,[(0,1,2),(1,16,20),(3,9,26)]),(25,[(0,1,2),(1,3,5),(3,9,26)]),(32,[(0,1,2),(1,3,4),(3,9,26)]),(16,[(2,1,2),(1,16,20)]),(25,[(2,1,2),(1,3,5)]),(32,[(2,1,2),(1,3,4)]),(38,[(2,1,2)]),(37,[(2,1,2)]),(31,[(2,1,2)]),(38,[(2,1,2),(3,11,26)]),(37,[(2,1,2),(3,11,26)]),(31,[(2,1,2),(3,11,26)]),(21,[(1,16,20),(0,1,26)]),(16,[(1,16,20),(0,1,26)]),(25,[(1,3,5),(0,1,26)]),(32,[(1,3,4),(0,1,26)]),(21,[(1,16,20),(3,1,26)]),(16,[(1,16,20),(3,1,26)]),(25,[(1,3,5),(3,1,26)]),(32,[(1,3,4),(3,1,26)]),(32,[(0,1,2)]),(16,[(2,1,2),(1,16,20),(3,11,26)]),(32,[(2,1,2),(1,3,4),(3,11,26)]),(32,[(2,1,2)]),(32,[(1,3,4),(1,0,28)]),(14,[(1,3,4),(3,5,16),(1,0,28)]),(16,[(3,5,16),(1,0,28)]),(25,[(3,5,16),(1,0,28)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 9 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 48 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 40 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 34 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 32 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 32 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 24 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 20 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 18 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 17 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 16 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 16 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 10 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 9 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 9 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 9 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 8 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 8 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 8 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 8 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 4 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 3 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 2 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 1 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v42R) (qGoal := v42G) (by decide +kernel) v42Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 1 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 1 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 1 0) 9 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 32) 6 := slice_fast_direct (zDead := 0) (qRoots := v46R) (qGoal := v46G) (by decide +kernel) v46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 8) 6 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 4) 8 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 2) 8 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (4 - 1) xs.toFinset) v0Empty := trivial
def v0Block4_0 : List NodeSpec := [([3,4,5,50,60],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_0 = true := by decide +kernel
def v0Nodes4 : List NodeSpec := v0Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Nodes4 = true := v0Test4_0
def v0Bucket4 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 4 xs.toFinset) v0Bucket4 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check4
def v0Block5_0 : List NodeSpec := [([1,2,16,21,22,50],[129],[0]),([0,1,2,16,22,51],[],[0]),([4,5,8,10,26,50],[],[0]),([0,4,5,8,10,55],[],[0]),([3,4,5,10,30,50],[1],[0]),([0,3,4,5,10,61],[],[0]),([0,3,4,5,9,60],[],[0]),([3,4,5,10,50,59],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [([0,1,2,20,22,62],[210],[0]),([0,3,4,5,10,52],[],[0]),([0,4,5,10,35,55],[],[0]),([0,3,4,5,10,57],[],[0]),([0,3,4,5,10,55],[],[0]),([0,3,4,5,10,56],[],[0]),([0,3,4,5,10,58],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_1 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v0Test5_0,v0Test5_1⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket4Ok v0Check5
def v0Block6_0 : List NodeSpec := [([0,1,2,3,4,5,45],[45,46,74],[0]),([0,1,2,9,16,21,22],[26,34,129,130,131,132,133],[0]),([1,2,4,5,8,26,50],[],[0]),([0,4,5,8,9,10,26],[146],[0]),([0,1,2,4,5,8,55],[],[0]),([1,2,3,4,5,30,50],[1],[0]),([0,3,4,5,9,10,30],[1,2],[0]),([0,1,2,3,4,5,61],[2,9],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([0,1,2,3,4,5,60],[1,8],[0]),([1,2,3,4,5,50,59],[],[0]),([0,3,4,5,9,10,59],[],[0]),([0,1,2,3,4,5,64],[],[0]),([0,1,2,4,5,20,62],[74,208],[0]),([0,1,2,10,17,20,22],[34,129,182],[0]),([0,1,2,10,18,20,22],[33,129,211],[0]),([0,1,2,10,20,22,65],[34,212],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([0,1,2,10,20,22,66],[33,182,212],[0]),([1,2,3,4,5,31,32],[2],[0]),([0,1,2,3,4,5,47],[],[0]),([0,3,4,5,9,10,31],[1],[0]),([0,3,4,5,10,26,50],[72,244],[0,2,3]),([0,4,5,9,10,26,35],[2],[0]),([0,3,4,5,10,26,53],[248],[0]),([0,3,4,5,9,10,54],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,3,4,5,10,55],[249,250,251],[0,2,3]),([0,3,4,5,9,10,55],[],[0]),([0,3,4,5,10,26,55],[1],[0]),([0,3,4,5,9,10,38],[1],[0]),([0,3,4,5,9,10,39],[1],[0]),([0,3,4,5,10,33,43],[1],[0]),([0,3,4,5,10,34,44],[64,68],[0]),([0,1,2,5,26,35,36],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([0,1,2,3,4,5,46],[1,8,45,46,74],[0]),([0,1,2,3,4,5,38],[],[0]),([0,3,4,5,10,16,55],[249],[0]),([0,1,2,9,18,20,22],[33,34,37,129,211,342,343],[0]),([0,1,2,3,4,5,78],[],[0]),([0,1,2,3,4,5,52],[],[0]),([0,1,2,3,4,5,55],[64],[0]),([0,1,2,3,4,5,56],[2,9],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,2,3,4,5,43,73],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([0,1,2,6,16,20,22],[5,6,7,23,26,27,28,29,30,31,32,33,34,35,36,37,38],[0]),([0,2,3,4,5,6,10,26],[2,3,19,63,68,69,70,71,72],[0]),([0,2,3,4,5,6,11,26],[1,2,69,72],[0]),([0,1,2,3,4,5,14,26],[2,39,41,44,59,60,73],[0]),([0,1,2,3,4,5,15,26],[3,9,44,75],[0]),([0,1,2,16,21,22],[12,26,28,34,42,46,129,131,134,135,136,137,138,139],[0]),([0,1,2,4,5,8,9,26],[44,63,65,120,145,147,148,149],[0]),([0,1,2,4,5,8,10,26],[44,65,120,121,122,145,147,148,150],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,4,5,8,11,26],[44,121,151,152],[0]),([0,1,2,3,4,5,9,30],[1,2,8,9,44,59,60,63,168,169,170],[0]),([0,1,2,3,4,5,10,30],[1,2,8,9,44],[0]),([0,1,2,3,4,5,11,30],[1,2,8,9,44,75],[0]),([0,1,2,3,4,5,9,59],[1,44,59,60,109,170,176,177,178],[0]),([0,1,2,3,4,5,10,59],[2,60,109,170],[0]),([0,1,2,3,4,5,11,59],[1,60,75,170],[0]),([0,1,2,3,4,5,62],[0,1,8,12,33,45,46,47,60,74,118,189,190,191,192,193],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,10,63],[1,2,8,9,60,202,203,204],[0]),([0,1,2,4,5,10,17,20],[44,141,175,182,207],[0]),([0,1,2,4,5,10,18,20],[33,67,141,182,202,209],[0]),([0,1,2,10,16,20,22],[26,27,30,31,32,33,34,35,36,37,129,180,181,182,206,213],[0,1,3]),([0,1,2,4,5,10,20,65],[44,182,216,217,218],[0]),([0,1,2,4,5,10,20,66],[33,182,217],[0]),([0,2,3,4,5,7,10,26],[1,2,64,113,235,236,237,238,239],[0]),([0,1,2,3,4,5,26,32],[39,41,44,59,60,73,113,150],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,3,4,5,10,31],[1,2,8,9,63,67],[0]),([0,3,4,5,9,10,26],[1,2,64,146,241,242,243,245,246,247],[0,2,3]),([0,2,3,4,5,10,26,43],[2,44,59,60,64,248],[0]),([0,2,3,4,5,10,26,44],[1,2,44,59,60,68,75],[0]),([0,1,2,4,5,10,26,35],[2,9,73,223,252],[0,1]),([0,1,2,3,4,5,38],[0,1,8,44,45,46,59,60,74],[0]),([0,1,2,3,4,5,10,38],[1,8,44],[0]),([0,1,2,3,4,5,26,38],[2,39,41,44,59,60,73],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,5,10,39],[1,8],[0]),([0,1,2,3,4,5,26,40],[39,41,44,59,60,73],[0]),([0,3,4,5,9,10,16,26],[11,241,243,245,246,247,254],[0]),([0,1,2,3,4,5,16,38],[2,33,44,45,46,59,74,255],[0]),([0,1,2,3,4,5,10,48],[2,79,109,258],[0]),([0,1,2,3,4,5,10,26],[1,2,8,9,39,41,44,59,60,64,73],[0]),([0,1,2,3,4,5,10,74],[60,259],[0]),([0,1,2,3,4,5,10,67],[1,2,8,9,44,74,218,265,266],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,3,4,5,10,69],[2,60,74,109,273],[0]),([0,1,2,18,20,22],[26,28,29,33,34,37,42,129,134,137,340,342,343,344],[0]),([0,1,2,3,4,5,26,70],[9,39,41,44,59,60,73,235],[0]),([0,1,2,3,4,5,9,31],[1,44,59,60,67,361,362,363],[0]),([0,1,2,3,4,5,11,31],[1,2,67,75],[0]),([0,1,2,3,4,5,26,50],[39,41,44,59,60,72,73,149],[0,2,3]),([0,1,2,3,4,5,9,54],[64],[0]),([0,1,2,3,4,5,55],[0,1,2,8,9,44,59,60,64,68,370,371,372],[0,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,2,3,4,5,9,55],[44,64],[0]),([0,1,2,3,4,5,26,55],[1,44,59,60,64],[0]),([0,1,2,3,4,5,26,41],[4,44,75],[0]),([0,2,3,4,5,11,26,44],[1,44,64],[0]),([0,1,2,3,4,5,26,42],[1,379,380,381],[0]),([0,1,2,3,4,5,43,44],[44,64],[0]),([0,1,2,3,4,5,33,43],[1,8],[0,4]),([0,1,2,3,4,5,26,71],[2,8,9,39,41,44,59,60,73],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,1,2,3,4,5,34,44],[1,2,8,9,64,68],[0]),([0,1,2,3,4,5,26,72],[1,8,9,75],[0]),([0,1,2,3,4,5,16,55],[1,11,44,59,74,307,370],[0]),([0,1,2,3,4,5,16,42],[1,44,74,307,381,391,392],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,2,4,5,6,16,20],[5,6,7,12,16,20,21,22,23,24,25,29,33,35,39,40,41,42,43,44],[0]),([0,1,2,3,4,5,16,27],[2,7,10,11,13,17,18,33,44,45,46,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[0]),([0,1,2,3,4,5,6,26],[0,1,2,3,16,19,23,29,39,40,41,42,43,44,63,64,65,66,67,68,69,72,73,76],[0]),([0,1,2,3,4,5,6,28],[0,1,2,3,5,6,16,19,41,42,43,60,67,72,77,78,79,80,81,82,83,84,85,86,87,88],[0]),([0,1,2,3,4,5,25],[0,1,8,9,44,59,60,74,89,90,91,92,93,94,95],[0]),([0,1,2,3,4,5,49],[0,1,2,8,9,44,45,59,60,74,93,102,103,104,105,106,107,108,109,110],[0]),([0,1,2,5,8,16,22],[12,28,33,36,42,45,46,47,115,120,123,124,125,126,127,128],[0]),([0,1,2,4,5,16,21],[12,20,42,44,46,136,137,139,140,141,142,143,144],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,1,2,4,5,8,26],[0,33,35,44,63,65,73,120,121,122,145],[0,4]),([0,1,2,4,5,8,28],[0,12,44,45,77,85,86,120,121,122,153,154,155,156,157],[0]),([0,1,2,3,4,5,30],[1,2,8,9,44,59,60,63,65,67,168,169,170],[0,4]),([0,1,2,3,4,5,59],[0,1,2,8,9,12,33,42,44,45,46,47,59,60,170,176,177,178,179],[0,4]),([0,1,2,3,4,5,10,17],[1,2,8,9,10,44,118,171,172,173,174,175,182,183,185,186,187,188,194],[0]),([0,1,2,3,4,5,10,18],[1,2,8,9,10,33,67,118,150,180,181,182,183,186,194,195,196,197,198,199,200,201,202,205],[0]),([0,1,2,4,5,10,16,20],[20,21,22,24,25,33,35,37,39,41,44,110,135,141,180,181,182,184,205,206,214,215],[0,1]),([0,1,2,4,5,16,35],[2,9,13,18,44,46,109,118,180,215,219,220,221,222,223,224],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,16,37],[2,9,10,11,13,17,18,33,44,45,46,59,60,62,118,135,182,215,225,226,227,228,229,230,231,232,233,234],[0]),([0,1,2,3,4,5,10,26],[1,2,8,9,39,41,44,59,60,63,64,68,73,150,184,205,206,214,240,253],[0,2,3,4]),([0,1,2,3,4,5,10,16,26],[11,13,17,18,33,39,41,44,59,62,73,182,184,205,214,240,253],[0]),([0,1,2,3,4,5,10,28],[1,2,8,9,41,44,59,60,77,78,80,83,84,85,87,109,110,150,154,180,181,205,256,257],[0]),([0,1,2,3,4,5,10,65],[1,8,13,44,111,150,180,181,182,194,205,218,260,261,262,263,264],[0]),([0,1,2,3,4,5,66],[0,1,8,13,18,44,59,60,67,74,118,267,268,269,270,271,272],[0]),([0,1,2,3,4,5,10,66],[1,8,13,33,111,150,182,194,205,267,268,269,270],[0]),([0,1,2,3,4,5,68],[0,1,2,8,9,44,45,59,60,74,111,167,205,270,272,277,278,279,280,281],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,2,3,4,5,13,76],[2,8,9,44,46,59,60,215,285,287,288,290,291,293,296,297,298,299,300,301,302,303,304,305,306],[0]),([0,1,2,3,4,5,12,23],[1,2,44,45,59,158,160,283,289,307,308,310,311,312,313,314,315,316,317],[0]),([0,1,2,3,4,5,12,24],[1,2,44,45,158,160,282,283,284,285,289,307,308,311,318,319,320,321,322,323,324,325,326],[0]),([0,1,2,3,4,5,77],[0,1,2,8,9,44,45,46,59,60,79,332,333,334,335,336,337,338,339],[0]),([0,1,2,4,5,18,20],[12,20,29,33,42,44,45,74,137,141,143,200,202,209,340,341],[0]),([0,1,2,3,4,5,63],[0,1,2,8,9,44,59,60,67,202,203,204,345,346,347,348,349],[0]),([0,1,2,16,20,22],[26,27,31,33,34,35,36,37,39,41,45,46,74,124],[0,1,2,3,4]),([0,1,2,3,4,5,7,26],[0,1,2,29,39,41,42,44,63,64,65,67,68,73,113,235,236,237,355,356,357,358,359,360],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,31],[0,1,2,8,9,44,59,60,63,65,67,361,362,363],[0,4]),([0,1,2,3,4,5,9,26],[1,2,8,9,39,41,44,59,60,63,64,68,73,149,364,365,366,367,368,369],[0,2,3]),([0,1,2,3,4,5,11,26],[1,2,8,9,39,41,44,59,60,63,64,68,73,75,151,373,374,375,376,377,378],[0,2,3]),([0,1,2,3,4,5,26,43],[1,2,39,41,44,59,60,63,64,67,68,73,248,382,383,384,385],[0]),([0,1,2,3,4,5,26,44],[1,2,39,41,44,59,60,63,64,67,68,73,75,113,386,387,388,389],[0]),([0,1,2,3,4,5,9,16,26],[11,33,39,41,44,59,62,64,73,364,366,367,368,369,390],[0]),([0,1,2,3,4,5,11,16,26],[11,13,33,44,64,373,375,376,377,378,393],[0]),([0,1,2,3,4,5,48],[0,1,2,8,9,12,44,45,46,47,60,77,154,157,258,394,395,396,397],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,26],[0,1,2,8,9,44,59,60,63,64,67,68,73],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6,16],[0,1,2,3,5,6,7,10,11,12,13,14,15,16,17,18,19,33,41,43,44,45,46,47,67,72],[0,2]),([0,1,2,3,4,5,29],[0,1,2,5,8,9,44,46,74,96,97,98,99,100,101,111],[0,1,3]),([0,1,2,4,5,8,16],[0,10,12,15,33,44,45,46,115,117,118,119,120,121,122],[0]),([0,1,2,3,4,5,8,22],[0,12,28,36,44,45,46,47,59,74,112,114,115,116,121,122,124,137,158,159,160,161,162,163,164,165,166,167],[0,1,3,5]),([0,1,2,3,4,5,17],[1,2,8,9,10,12,15,33,44,47,74,109,118,171,172,173,174,175],[0,1,5]),([0,1,2,3,4,5,10,16],[1,2,8,9,10,11,13,17,18,33,41,44,45,46,59,118,150,180,181,182,183,184,205],[0,2]),([0,1,2,3,4,5,35],[0,1,2,8,9,44,46,74,111,113,180,222,224,274,275,276],[0,1,3]),([0,1,2,3,4,5,12,13],[1,2,8,9,44,45,46,59,282,283,284,285,286,287,288,289,290,291,292,293,294,295,306,307],[0,8])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,12,22],[1,2,36,44,45,46,59,60,74,124,158,160,162,163,165,166,271,282,283,284,285,289,307,308,309,327],[0]),([0,1,2,3,4,5,75],[0,1,2,8,9,45,59,74,113,284,307,328,329,330,331,332],[0,1]),([0,1,2,3,4,5,16,17],[0,10,11,12,13,15,17,18,33,41,44,47,59,109,118,171,172,173,174,175],[0]),([0,1,2,3,4,5,18],[0,1,2,8,9,10,12,15,33,45,46,74,118,198,199,200,201,202],[0,2]),([0,1,2,3,4,5,16,19],[1,2,10,11,13,17,18,33,41,44,59,107,109,118,307,350,351,352,353,354],[0]),([0,1,2,4,5,16,20],[20,21,24,33,35,39,41,44,45,46,74],[0,1,2,4,6]),([0,1,2,3,4,5,26],[0,1,2,8,9,33,35,36,39,41,44,65,67,73],[0,2,3,4]),([0,1,2,3,4,5,16,26],[10,11,13,17,18,33,35,36,39,41,44,59,65,67,73,74],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,28],[0,1,2,8,9,33,41,45,46,60,77,78,83,85,87],[0,2,4])]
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
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7,8,9,45,46,74],[0,1,2,3]),([0,1,2,3,4,5,8],[0,1,2,4,8,9,12,45,46,74,112,113,114,115,116],[0,1]),([0,1,2,3,4,5,10],[0,1,2,8,9,45,46,74,113,150,180,181,182],[0,1,2,3]),([0,1,2,3,4,5,12],[0,1,2,8,9,45,46,74,113,282,283,284,285],[0,1]),([0,1,2,3,4,5,16],[0,1,2,8,9,10,11,17,33,41,45,46,74],[0,2,3,4,9])]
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
def v0Block11_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,8,45,46,74],[0,1,2,3,4,8,9])]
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
lemma v0Bound : Lower v0R v0G 12 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v0Bucket11Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (18374403814970813096 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [4,5]⟩, ⟨.or, [5,4]⟩, ⟨.and, [3,7]⟩, ⟨.or, [6,8]⟩, ⟨.or, [7,3]⟩, ⟨.or, [0,9]⟩, ⟨.or, [1,2]⟩, ⟨.and, [1,2]⟩, ⟨.or, [0,13]⟩, ⟨.and, [11,12]⟩, ⟨.and, [10,14]⟩, ⟨.or, [15,16]⟩], 17⟩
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
end PEqualNP.Outside.V_meta_79845__k12_aux
theorem PEqualNP.Outside.V_meta_79845__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403814970813096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403814970813096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := ⟨PEqualNP.Outside.V_meta_79845__k12_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_79845__k12_aux.GraphWideHeader.lower⟩
