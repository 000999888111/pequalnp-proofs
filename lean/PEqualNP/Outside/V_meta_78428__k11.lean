import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78428__k11_aux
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
def v1R : List Nat := varsOf 14
def v1G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def v1Pos : List Nat := [10,12,6,6,12,10]
def v1Neg : List Nat := [8,8,2,4,4,2]
def v1Mask : Nat := fullMask 6
def v1Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v1Steps : List (Nat × Nat × Nat) := []
def v1W : BT Decor := buildWiresBT 2 v1Base v1Steps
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
lemma v1Bound : Lower v1R v1G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10)]) (by decide +kernel) v1Bucket3Ok (by decide +kernel)
def v2R : List Nat := varsOf 25
def v2G : Nat := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00
def v2Pos : List Nat := [17,24,9,9,24,17]
def v2Neg : List Nat := [16,16,1,8,8,1]
def v2Mask : Nat := fullMask 6
def v2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v2Steps : List (Nat × Nat × Nat) := []
def v2W : BT Decor := buildWiresBT 2 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(0,3)],[(0,4)],[(3,4),(0,3)],[(3,4),(0,4)]]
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
lemma v2Bound : Lower v2R v2G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 4,1,17)]) (by decide +kernel) v2Bucket3Ok (by decide +kernel)
def v3R : List Nat := varsOf 29
def v3G : Nat := 0xfaaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,9,13)]) (by decide +kernel) v2Bound
def v5R : List Nat := varsOf 21
def v5G : Nat := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0
def v5Pos : List Nat := [17,20,5,5,20,17]
def v5Neg : List Nat := [16,16,1,4,4,1]
def v5Mask : Nat := fullMask 6
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,51,3)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(0,2)],[(0,4)],[(2,4),(0,2)],[(2,4),(0,4)]]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 23
def v4G : Nat := 0xfefeececfefeececfefeececfefeececfefeececfefeececfefeececfefeecec
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) v5Bound
def v6R : List Nat := varsOf 27
def v6G : Nat := 0xffaaee88ffaaee88ffaaee88ffaaee88ffaaee88ffaaee88ffaaee88ffaaee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,1,3)]) (by decide +kernel) v2Bound
def v7R : List Nat := varsOf 30
def v7G : Nat := 0xfffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0fffffcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) v1Bound
def v9R : List Nat := varsOf 11
def v9G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88
def v9Pos : List Nat := [9,10,3,3,10,9]
def v9Neg : List Nat := [8,8,1,2,2,1]
def v9Mask : Nat := fullMask 6
def v9Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def v9Steps : List (Nat × Nat × Nat) := []
def v9W : BT Decor := buildWiresBT 2 v9Base v9Steps
def v9AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(0,1)],[(0,3)],[(1,3),(0,1)],[(1,3),(0,3)]]
def v9Autos : BT (List (Nat × Nat)) := btOfList 3 v9AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Pairs : goodPairs v9G v9Pos v9Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9BaseOk : ∀ x ∈ v9Base, faithful v9Pos v9Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9WOk : btAll (fun x => faithful v9Pos v9Neg x ∧ x.1 < 2^256) v9W := buildWiresBT_faithful v9BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v9G = v9G) v9Autos := btAll_ofList (autos_of (by decide +kernel))
def v9SliceList : List (Option (Nat × Nat)) := []
def v9Slices : BT (Option (Nat × Nat)) := btOfList 1 v9SliceList
def v9Specs : List PoolSpec := []
def v9Pools : BT (Option BoundPool) := buildPoolsBT 1 v9W v9R v9Slices v9Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v9R v9G p.1 p.2) v9Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v9R v9G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v9R v9G c) v9Pools := buildPoolsBT_sound v9SlicesOk
def v9Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G (3 - 1) xs.toFinset) v9Empty := trivial
def v9Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Test3_0 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Empty 3 v9Block3_0 = true := by decide +kernel
def v9Nodes3 : List NodeSpec := v9Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Check3 : checkNodesBT v9W v9G v9Mask v9Pools v9Autos v9Empty 3 v9Nodes3 = true := v9Test3_0
def v9Bucket3 : BT (List (List Nat)) := buildBucketsBT v9W v9Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v9G 3 xs.toFinset) v9Bucket3 := buildBucketsBT_sound (by decide) v9Pairs v9WOk v9PoolsOk v9AutosOk v9EmptyOk v9Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9)]) (by decide +kernel) v9Bucket3Ok (by decide +kernel)
def v10R : List Nat := varsOf 15
def v10G : Nat := 0xec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80ec80
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,6,7)]) (by decide +kernel) v1Bound
def v8R : List Nat := varsOf 31
def v8G : Nat := 0xfeaaec80feaaec80feaaec80feaaec80feaaec80feaaec80feaaec80feaaec80
def v8Pos : List Nat := [10,13,7,7,7,19,28,7,10,11,28,17,14,13,19,26,13,26,17,17,25,21,10,28,11,25,10]
def v8Neg : List Nat := [8,12,5,6,4,18,24,3,2,3,12,1,12,5,3,24,9,18,16,20,24,5,3,20,9,9,24]
def v8Mask : Nat := fullMask 27
def v8Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x33d6abe,0x3616a84),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x542d3bd,0x4243a8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xa134de,0xa8341e),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x7d3b743,0x7119443),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2becc60,0x49e8060)]
def v8Steps : List (Nat × Nat × Nat) := [(2,0,1),(0,0,2),(0,0,3),(1,1,4),(0,2,3),(0,0,9),(2,3,6),(1,1,10),(2,2,10)]
def v8W : BT Decor := buildWiresBT 4 v8Base v8Steps
def v8AutoList : List (List (Nat × Nat)) := [[],[(1,4),(0,3)]]
def v8Autos : BT (List (Nat × Nat)) := btOfList 1 v8AutoList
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
def v8SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 4,5),some (subcubeFast 0 8,5),some (subcubeFast 2 0,5),some (subcubeFast 2 4,4),some (subcubeFast 2 8,4),some (subcubeFast 16 0,5),some (subcubeFast 16 1,4),some (subcubeFast 16 4,4)]
def v8Slices : BT (Option (Nat × Nat)) := btOfList 4 v8SliceList
def v8Specs : List PoolSpec := [(3,[]),(0,[]),(2,[(2,0,1)]),(5,[]),(4,[]),(1,[]),(2,[]),(6,[]),(7,[]),(6,[(0,0,2)]),(0,[(1,1,4)]),(1,[(1,1,4)]),(2,[(1,1,4)]),(8,[])]
def v8Pools : BT (Option BoundPool) := buildPoolsBT 4 v8W v8R v8Slices v8Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice8 : Slice v8R v8G (subcubeFast 16 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice7 : Slice v8R v8G (subcubeFast 16 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice6 : Slice v8R v8G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice5 : Slice v8R v8G (subcubeFast 2 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice4 : Slice v8R v8G (subcubeFast 2 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice3 : Slice v8R v8G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice2 : Slice v8R v8G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice1 : Slice v8R v8G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Slice0 : Slice v8R v8G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v8R v8G p.1 p.2) v8Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v8R v8G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v8Slice0) (forall_cons (fun _ h => by cases h; exact v8Slice1) (forall_cons (fun _ h => by cases h; exact v8Slice2) (forall_cons (fun _ h => by cases h; exact v8Slice3) (forall_cons (fun _ h => by cases h; exact v8Slice4) (forall_cons (fun _ h => by cases h; exact v8Slice5) (forall_cons (fun _ h => by cases h; exact v8Slice6) (forall_cons (fun _ h => by cases h; exact v8Slice7) (forall_cons (fun _ h => by cases h; exact v8Slice8) (fun _ h => (List.not_mem_nil h).elim))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v8R v8G c) v8Pools := buildPoolsBT_sound v8SlicesOk
def v8Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G (4 - 1) xs.toFinset) v8Empty := trivial
def v8Block4_0 : List NodeSpec := [([0,2,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test4_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 4 v8Block4_0 = true := by decide +kernel
def v8Nodes4 : List NodeSpec := v8Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check4 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Empty 4 v8Nodes4 = true := v8Test4_0
def v8Bucket4 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 4 xs.toFinset) v8Bucket4 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8EmptyOk v8Check4
def v8Block5_0 : List NodeSpec := [([0,1,3,4,6,9],[1,6],[0]),([0,1,2,3,4,10],[0,7],[0,1]),([0,1,2,3,4,11],[],[0]),([0,1,2,3,4,13],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test5_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket4 5 v8Block5_0 = true := by decide +kernel
def v8Nodes5 : List NodeSpec := v8Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check5 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket4 5 v8Nodes5 = true := v8Test5_0
def v8Bucket5 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 5 xs.toFinset) v8Bucket5 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8Bucket4Ok v8Check5
def v8Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8],[0]),([0,1,2,3,4,6],[0,1,4,5,6,7,8,9],[0]),([0,1,2,3,4,7],[0,1,3,5,6,7,8],[0]),([0,1,2,3,4,8],[0,1,3,4,5,6,7,8,10,11,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test6_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket5 6 v8Block6_0 = true := by decide +kernel
def v8Nodes6 : List NodeSpec := v8Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check6 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket5 6 v8Nodes6 = true := v8Test6_0
def v8Bucket6 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 6 xs.toFinset) v8Bucket6 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8Bucket5Ok v8Check6
def v8Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,3,4,5,6,7,8,13],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test7_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket6 7 v8Block7_0 = true := by decide +kernel
def v8Nodes7 : List NodeSpec := v8Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check7 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket6 7 v8Nodes7 = true := v8Test7_0
def v8Bucket7 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 7 xs.toFinset) v8Bucket7 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8Bucket6Ok v8Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 8 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,2,10),(VAR 4,1,17)]) (by decide +kernel) v8Bucket7Ok (by decide +kernel)
def v11R : List Nat := varsOf 35
def v11G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
def v11Pos : List Nat := [33,34,3,3,34,33]
def v11Neg : List Nat := [32,32,1,2,2,1]
def v11Mask : Nat := fullMask 6
def v11Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v11Steps : List (Nat × Nat × Nat) := []
def v11W : BT Decor := buildWiresBT 2 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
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
lemma v11Bound : Lower v11R v11G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 5,1,33)]) (by decide +kernel) v11Bucket3Ok (by decide +kernel)
def v12R : List Nat := varsOf 37
def v12G : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0
def v12Pos : List Nat := [33,36,5,5,36,33]
def v12Neg : List Nat := [32,32,1,4,4,1]
def v12Mask : Nat := fullMask 6
def v12Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v12Steps : List (Nat × Nat × Nat) := []
def v12W : BT Decor := buildWiresBT 2 v12Base v12Steps
def v12AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(0,2)],[(0,5)],[(2,5),(0,2)],[(2,5),(0,5)]]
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
lemma v12Bound : Lower v12R v12G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) v12Bucket3Ok (by decide +kernel)
def v13R : List Nat := varsOf 38
def v13G : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def v13Pos : List Nat := [34,36,6,6,36,34]
def v13Neg : List Nat := [32,32,2,4,4,2]
def v13Mask : Nat := fullMask 6
def v13Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,51,3)]
def v13Steps : List (Nat × Nat × Nat) := []
def v13W : BT Decor := buildWiresBT 2 v13Base v13Steps
def v13AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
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
lemma v13Bound : Lower v13R v13G 4 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 5,2,34)]) (by decide +kernel) v13Bucket3Ok (by decide +kernel)
def v15R : List Nat := varsOf 7
def v15G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v15Pos : List Nat := [5,6,3,3,6,5]
def v15Neg : List Nat := [4,4,1,2,2,1]
def v15Mask : Nat := fullMask 6
def v15Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v15Steps : List (Nat × Nat × Nat) := []
def v15W : BT Decor := buildWiresBT 2 v15Base v15Steps
def v15AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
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
lemma v15Bound : Lower v15R v15G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v15Bucket3Ok (by decide +kernel)
def v14R : List Nat := varsOf 39
def v14G : Nat := 0xe8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080
def v14Pos : List Nat := [37,38,38,37,35,38,7,7,35,7,37,35]
def v14Neg : List Nat := [36,36,34,5,3,6,6,5,34,3,33,33]
def v14Mask : Nat := fullMask 12
def v14Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3391,3335)]
def v14Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v14W : BT Decor := buildWiresBT 4 v14Base v14Steps
def v14AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(0,1)],[(0,2)],[(0,5)],[(2,5),(1,2)],[(2,5),(1,5)],[(2,5),(0,1)],[(1,2),(0,1)],[(1,5),(0,1)],[(1,2),(0,2)],[(2,5),(0,2)],[(1,5),(0,2)],[(1,5),(0,5)],[(2,5),(0,5)],[(1,2),(0,5)],[(2,5),(1,2),(0,1)],[(2,5),(1,5),(0,1)],[(2,5),(1,2),(0,2)],[(2,5),(1,5),(0,2)],[(2,5),(1,5),(0,5)],[(2,5),(1,2),(0,5)]]
def v14Autos : BT (List (Nat × Nat)) := btOfList 5 v14AutoList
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
def v14SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def v14Slices : BT (Option (Nat × Nat)) := btOfList 2 v14SliceList
def v14Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v14Pools : BT (Option BoundPool) := buildPoolsBT 2 v14W v14R v14Slices v14Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Slice3 : Slice v14R v14G (subcubeFast 0 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Slice2 : Slice v14R v14G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Slice1 : Slice v14R v14G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Slice0 : Slice v14R v14G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v14R v14G p.1 p.2) v14Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v14R v14G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v14Slice0) (forall_cons (fun _ h => by cases h; exact v14Slice1) (forall_cons (fun _ h => by cases h; exact v14Slice2) (forall_cons (fun _ h => by cases h; exact v14Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v14R v14G c) v14Pools := buildPoolsBT_sound v14SlicesOk
def v14Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G (3 - 1) xs.toFinset) v14Empty := trivial
def v14Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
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
def v14Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Test4_0 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket3 4 v14Block4_0 = true := by decide +kernel
def v14Nodes4 : List NodeSpec := v14Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Check4 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket3 4 v14Nodes4 = true := v14Test4_0
def v14Bucket4 : BT (List (List Nat)) := buildBucketsBT v14W v14Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G 4 xs.toFinset) v14Bucket4 := buildBucketsBT_sound (by decide) v14Pairs v14WOk v14PoolsOk v14AutosOk v14Bucket3Ok v14Check4
def v14Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Test5_0 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket4 5 v14Block5_0 = true := by decide +kernel
def v14Nodes5 : List NodeSpec := v14Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Check5 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket4 5 v14Nodes5 = true := v14Test5_0
def v14Bucket5 : BT (List (List Nat)) := buildBucketsBT v14W v14Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G 5 xs.toFinset) v14Bucket5 := buildBucketsBT_sound (by decide) v14Pairs v14WOk v14PoolsOk v14AutosOk v14Bucket4Ok v14Check5
def v14Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Test6_0 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket5 6 v14Block6_0 = true := by decide +kernel
def v14Nodes6 : List NodeSpec := v14Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Check6 : checkNodesBT v14W v14G v14Mask v14Pools v14Autos v14Bucket5 6 v14Nodes6 = true := v14Test6_0
def v14Bucket6 : BT (List (List Nat)) := buildBucketsBT v14W v14Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v14G 6 xs.toFinset) v14Bucket6 := buildBucketsBT_sound (by decide) v14Pairs v14WOk v14PoolsOk v14AutosOk v14Bucket5Ok v14Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 5,3,35)]) (by decide +kernel) v14Bucket6Ok (by decide +kernel)
def v16R : List Nat := varsOf 43
def v16G : Nat := 0xeeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v11Bound
def v17R : List Nat := varsOf 45
def v17G : Nat := 0xfffafffaffa0ffa0fffafffaffa0ffa0fffafffaffa0ffa0fffafffaffa0ffa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) v12Bound
def v18R : List Nat := varsOf 46
def v18G : Nat := 0xfcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0fcfcfcfcfcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v13Bound
def v19R : List Nat := varsOf 47
def v19G : Nat := 0xece8ece8ec80ec80ece8ece8ec80ec80ece8ece8ec80ec80ece8ece8ec80ec80
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 8 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v14Bound
def v20R : List Nat := varsOf 23
def v20G : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v15Bound
def v21R : List Nat := varsOf 51
def v21G : Nat := 0xeeeeeeeeaaaa8888eeeeeeeeaaaa8888eeeeeeeeaaaa8888eeeeeeeeaaaa8888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v11Bound
def v22R : List Nat := varsOf 53
def v22G : Nat := 0xfafafafaaaaaa0a0fafafafaaaaaa0a0fafafafaaaaaa0a0fafafafaaaaaa0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v12Bound
def v23R : List Nat := varsOf 54
def v23G : Nat := 0xfffffcfcffffc0c0fffffcfcffffc0c0fffffcfcffffc0c0fffffcfcffffc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,0,16)]) (by decide +kernel) v13Bound
def v24R : List Nat := varsOf 55
def v24G : Nat := 0xeaeae8e8aaaa8080eaeae8e8aaaa8080eaeae8e8aaaa8080eaeae8e8aaaa8080
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v14Bound
def v25R : List Nat := varsOf 27
def v25G : Nat := 0xeeaacc88eeaacc88eeaacc88eeaacc88eeaacc88eeaacc88eeaacc88eeaacc88
def v25Pos : List Nat := [10,3,3,25,26,10,25,17]
def v25Neg : List Nat := [8,1,2,24,24,2,9,1]
def v25Mask : Nat := fullMask 8
def v25Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,206,194),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,55,36),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,121,89),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,216,24)]
def v25Steps : List (Nat × Nat × Nat) := []
def v25W : BT Decor := buildWiresBT 2 v25Base v25Steps
def v25AutoList : List (List (Nat × Nat)) := [[],[(3,4),(0,1)]]
def v25Autos : BT (List (Nat × Nat)) := btOfList 1 v25AutoList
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
def v25Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v25Bound : Lower v25R v25G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,2,10),(VAR 4,1,17)]) (by decide +kernel) v25Bucket3Ok (by decide +kernel)
def v26R : List Nat := varsOf 59
def v26G : Nat := 0xeeaacc88eeaacc00eeaacc88eeaacc00eeaacc88eeaacc00eeaacc88eeaacc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,3,35)]) (by decide +kernel) v25Bound
def v27R : List Nat := varsOf 29
def v27G : Nat := 0xfaaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0faaaa0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,20,28)]) (by decide +kernel) v5Bound
def v28R : List Nat := varsOf 57
def v28G : Nat := 0xffaaaaaaffaaaa00ffaaaaaaffaaaa00ffaaaaaaffaaaa00ffaaaaaaffaaaa00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) v2Bound
def v29R : List Nat := varsOf 61
def v29G : Nat := 0xfaaaa0a0faaaa000faaaa0a0faaaa000faaaa0a0faaaa000faaaa0a0faaaa000
def v29Pos : List Nat := [17,28,13,13,28,13,28,37,37,37,37,60,49,60,49,17,17]
def v29Neg : List Nat := [16,24,9,12,20,5,12,52,5,36,33,52,33,44,48,1,0]
def v29Mask : Nat := fullMask 17
def v29Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1d7ad,0x9524),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2ffe,0x2bf8),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x287e,8270),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1f853,0x4893),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7f80,0x7e80)]
def v29Steps : List (Nat × Nat × Nat) := [(0,0,3),(1,0,3),(2,0,3),(3,0,3),(2,1,5),(2,2,5),(0,1,6),(0,2,6)]
def v29W : BT Decor := buildWiresBT 4 v29Base v29Steps
def v29AutoList : List (List (Nat × Nat)) := [[]]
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
def v29SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,5),some (subcubeFast 0 32,5),some (subcubeFast 0 40,4),some (subcubeFast 32 0,5)]
def v29Slices : BT (Option (Nat × Nat)) := btOfList 2 v29SliceList
def v29Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def v29Pools : BT (Option BoundPool) := buildPoolsBT 2 v29W v29R v29Slices v29Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice3 : Slice v29R v29G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice2 : Slice v29R v29G (subcubeFast 0 40) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice1 : Slice v29R v29G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Slice0 : Slice v29R v29G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v29R v29G p.1 p.2) v29Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v29R v29G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v29Slice0) (forall_cons (fun _ h => by cases h; exact v29Slice1) (forall_cons (fun _ h => by cases h; exact v29Slice2) (forall_cons (fun _ h => by cases h; exact v29Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v29R v29G c) v29Pools := buildPoolsBT_sound v29SlicesOk
def v29Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G (4 - 1) xs.toFinset) v29Empty := trivial
def v29Block4_0 : List NodeSpec := [([0,2,3,4,9],[],[0]),([0,1,3,4,10],[],[0]),([0,2,3,4,11],[],[0]),([0,1,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Test4_0 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 4 v29Block4_0 = true := by decide +kernel
def v29Nodes4 : List NodeSpec := v29Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Check4 : checkNodesBT v29W v29G v29Mask v29Pools v29Autos v29Empty 4 v29Nodes4 = true := v29Test4_0
def v29Bucket4 : BT (List (List Nat)) := buildBucketsBT v29W v29Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v29G 4 xs.toFinset) v29Bucket4 := buildBucketsBT_sound (by decide) v29Pairs v29WOk v29PoolsOk v29AutosOk v29EmptyOk v29Check4
def v29Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[2,3],[0]),([0,1,2,3,4,8],[2,3],[0])]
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
def v29Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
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
lemma v29Bound : Lower v29R v29G 7 := lower_of_forestBT (essPairs := [(VAR 0,12,13),(VAR 2,9,13),(VAR 3,5,13),(VAR 4,1,17),(VAR 5,5,37)]) (by decide +kernel) v29Bucket6Ok (by decide +kernel)
def v30R : List Nat := varsOf 30
def v30G : Nat := 0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,12,28)]) (by decide +kernel) v1Bound
def v31R : List Nat := varsOf 46
def v31G : Nat := 0xfcc0fcc0fc00fc00fcc0fcc0fc00fc00fcc0fcc0fc00fc00fcc0fcc0fc00fc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,6,38)]) (by decide +kernel) v1Bound
def v32R : List Nat := varsOf 58
def v32G : Nat := 0xffccccccff00cc00ffccccccff00cc00ffccccccff00cc00ffccccccff00cc00
def v32Pos : List Nat := [24,10,10,50,56,24,50,34]
def v32Neg : List Nat := [16,2,8,48,48,8,18,2]
def v32Mask : Nat := fullMask 8
def v32Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,206,194),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,55,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,121,89),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,216,24)]
def v32Steps : List (Nat × Nat × Nat) := []
def v32W : BT Decor := buildWiresBT 2 v32Base v32Steps
def v32AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,3)]]
def v32Autos : BT (List (Nat × Nat)) := btOfList 1 v32AutoList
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
def v32SliceList : List (Option (Nat × Nat)) := []
def v32Slices : BT (Option (Nat × Nat)) := btOfList 1 v32SliceList
def v32Specs : List PoolSpec := []
def v32Pools : BT (Option BoundPool) := buildPoolsBT 1 v32W v32R v32Slices v32Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v32R v32G p.1 p.2) v32Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v32R v32G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v32R v32G c) v32Pools := buildPoolsBT_sound v32SlicesOk
def v32Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G (3 - 1) xs.toFinset) v32Empty := trivial
def v32Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Test3_0 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Empty 3 v32Block3_0 = true := by decide +kernel
def v32Nodes3 : List NodeSpec := v32Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Check3 : checkNodesBT v32W v32G v32Mask v32Pools v32Autos v32Empty 3 v32Nodes3 = true := v32Test3_0
def v32Bucket3 : BT (List (List Nat)) := buildBucketsBT v32W v32Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v32G 3 xs.toFinset) v32Bucket3 := buildBucketsBT_sound (by decide) v32Pairs v32WOk v32PoolsOk v32AutosOk v32EmptyOk v32Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,8,24),(VAR 5,2,34)]) (by decide +kernel) v32Bucket3Ok (by decide +kernel)
def v33R : List Nat := varsOf 62
def v33G : Nat := 0xfcc0ccc0fc00cc00fcc0ccc0fc00cc00fcc0ccc0fc00cc00fcc0ccc0fc00cc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 6 := lift_of (z := 0) (o := 48) (essPairs := [(VAR 4,12,28),(VAR 5,6,38)]) (by decide +kernel) v1Bound
def v34R : List Nat := varsOf 15
def v34G : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeeafeea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) v1Bound
def v36R : List Nat := varsOf 15
def v36G : Nat := 0xece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8ece8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,2,10)]) (by decide +kernel) v15Bound
def v35R : List Nat := varsOf 31
def v35G : Nat := 0xfeeaece8feeaece8feeaece8feeaece8feeaece8feeaece8feeaece8feeaece8
def v35Pos : List Nat := [5,6,3,3,10,6,5,10,25,17,13,28,11,21,19,28,10,17,13,22,28,17,22,10,26,5,25]
def v35Neg : List Nat := [4,4,1,2,9,2,1,2,9,1,12,20,9,20,18,12,12,20,9,18,24,16,20,8,24,0,24]
def v35Mask : Nat := fullMask 27
def v35Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x626774d,0x41354),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1c950be,0x840a8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x25cac63,0x43ac03),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x5959d90,0x5959510),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x57aeb00,0x57a6800)]
def v35Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(0,4,6),(1,5,6),(3,1,2),(3,1,4),(3,1,6),(3,2,5),(3,0,2),(1,0,3),(3,0,3),(2,6,11),(1,1,14)]
def v35W : BT Decor := buildWiresBT 5 v35Base v35Steps
def v35AutoList : List (List (Nat × Nat)) := [[],[(3,4),(0,1)]]
def v35Autos : BT (List (Nat × Nat)) := btOfList 1 v35AutoList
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
def v35SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 8,5),some (subcubeFast 0 16,5),some (subcubeFast 1 0,5),some (subcubeFast 1 16,4),some (subcubeFast 2 0,5),some (subcubeFast 2 8,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5),some (subcubeFast 24 0,4)]
def v35Slices : BT (Option (Nat × Nat)) := btOfList 4 v35SliceList
def v35Specs : List PoolSpec := [(2,[]),(4,[]),(3,[]),(5,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(6,[]),(7,[]),(0,[]),(8,[]),(1,[]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(1,0,3)]),(4,[(1,0,3)]),(8,[(1,0,3)]),(1,[(3,0,3)]),(4,[(3,0,3)]),(9,[]),(8,[(3,0,3)])]
def v35Pools : BT (Option BoundPool) := buildPoolsBT 5 v35W v35R v35Slices v35Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice9 : Slice v35R v35G (subcubeFast 24 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice8 : Slice v35R v35G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v36R) (qGoal := v36G) (by decide +kernel) v36Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice7 : Slice v35R v35G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice6 : Slice v35R v35G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice5 : Slice v35R v35G (subcubeFast 2 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice4 : Slice v35R v35G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice3 : Slice v35R v35G (subcubeFast 1 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice2 : Slice v35R v35G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice1 : Slice v35R v35G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Slice0 : Slice v35R v35G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v35R v35G p.1 p.2) v35Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v35R v35G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v35Slice0) (forall_cons (fun _ h => by cases h; exact v35Slice1) (forall_cons (fun _ h => by cases h; exact v35Slice2) (forall_cons (fun _ h => by cases h; exact v35Slice3) (forall_cons (fun _ h => by cases h; exact v35Slice4) (forall_cons (fun _ h => by cases h; exact v35Slice5) (forall_cons (fun _ h => by cases h; exact v35Slice6) (forall_cons (fun _ h => by cases h; exact v35Slice7) (forall_cons (fun _ h => by cases h; exact v35Slice8) (forall_cons (fun _ h => by cases h; exact v35Slice9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v35R v35G c) v35Pools := buildPoolsBT_sound v35SlicesOk
def v35Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G (4 - 1) xs.toFinset) v35Empty := trivial
def v35Block4_0 : List NodeSpec := [([3,4,5,6,7],[],[0]),([0,1,2,3,17],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test4_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 4 v35Block4_0 = true := by decide +kernel
def v35Nodes4 : List NodeSpec := v35Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check4 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Empty 4 v35Nodes4 = true := v35Test4_0
def v35Bucket4 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 4 xs.toFinset) v35Bucket4 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35EmptyOk v35Check4
def v35Block5_0 : List NodeSpec := [([1,2,3,4,5,6],[1,2],[0]),([0,1,2,3,4,9],[7,8,9,10],[0]),([0,1,2,3,4,13],[],[0]),([0,1,3,4,6,7],[0],[0]),([0,1,3,4,6,10],[],[0]),([0,1,2,3,6,11],[9],[0]),([0,1,2,3,4,12],[9,10],[0]),([0,1,2,3,6,8],[10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test5_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket4 5 v35Block5_0 = true := by decide +kernel
def v35Block5_1 : List NodeSpec := [([0,1,2,3,11,14],[],[0]),([0,1,2,3,4,18],[7,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test5_1 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket4 5 v35Block5_1 = true := by decide +kernel
def v35Nodes5 : List NodeSpec := v35Block5_0 ++ v35Block5_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check5 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket4 5 v35Nodes5 = true := by
  unfold v35Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v35Test5_0,v35Test5_1⟩
def v35Bucket5 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 5 xs.toFinset) v35Bucket5 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket4Ok v35Check5
def v35Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10],[0,1]),([0,1,2,3,4,6],[0,1,2,6,7,8,9,10,11],[0]),([0,1,2,3,4,14],[0,1,2,6,7,8,9,10,12],[0,1]),([0,1,2,4,15],[0,2,3,8,13,14,15],[0]),([0,1,2,4,16],[0,2,7,8,16,17,18,19],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test6_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket5 6 v35Block6_0 = true := by decide +kernel
def v35Nodes6 : List NodeSpec := v35Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check6 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket5 6 v35Nodes6 = true := v35Test6_0
def v35Bucket6 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 6 xs.toFinset) v35Bucket6 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket5Ok v35Check6
def v35Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,7,8,9,10],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Test7_0 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket6 7 v35Block7_0 = true := by decide +kernel
def v35Nodes7 : List NodeSpec := v35Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Check7 : checkNodesBT v35W v35G v35Mask v35Pools v35Autos v35Bucket6 7 v35Nodes7 = true := v35Test7_0
def v35Bucket7 : BT (List (List Nat)) := buildBucketsBT v35W v35Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v35G 7 xs.toFinset) v35Bucket7 := buildBucketsBT_sound (by decide) v35Pairs v35WOk v35PoolsOk v35AutosOk v35Bucket6Ok v35Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,2,10),(VAR 4,1,17)]) (by decide +kernel) v35Bucket7Ok (by decide +kernel)
def v37R : List Nat := varsOf 47
def v37G : Nat := 0xfeeafeeafeaafeaafeeafeeafeaafeaafeeafeeafeaafeaafeeafeeafeaafeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 6 := lift_of (z := 1) (o := 32) (essPairs := [(VAR 0,0,1),(VAR 5,6,38)]) (by decide +kernel) v1Bound
def v38R : List Nat := varsOf 59
def v38G : Nat := 0xffeeeeeeffaaee88ffeeeeeeffaaee88ffeeeeeeffaaee88ffeeeeeeffaaee88
def v38Pos : List Nat := [9,10,3,3,10,9,24,17,17,34,33,33,50,24,56,50,56]
def v38Neg : List Nat := [8,8,1,2,2,1,8,1,16,2,1,32,48,16,48,18,40]
def v38Mask : Nat := fullMask 17
def v38Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3501,1188),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x921e,0x8218),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x16073,0x10043),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1f1c0,0xf100),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1de00,0x15800)]
def v38Steps : List (Nat × Nat × Nat) := []
def v38W : BT Decor := buildWiresBT 3 v38Base v38Steps
def v38AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,3)]]
def v38Autos : BT (List (Nat × Nat)) := btOfList 1 v38AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Pairs : goodPairs v38G v38Pos v38Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38BaseOk : ∀ x ∈ v38Base, faithful v38Pos v38Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38WOk : btAll (fun x => faithful v38Pos v38Neg x ∧ x.1 < 2^256) v38W := buildWiresBT_faithful v38BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v38G = v38G) v38Autos := btAll_ofList (autos_of (by decide +kernel))
def v38SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,5),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 0,5)]
def v38Slices : BT (Option (Nat × Nat)) := btOfList 2 v38SliceList
def v38Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v38Pools : BT (Option BoundPool) := buildPoolsBT 2 v38W v38R v38Slices v38Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Slice3 : Slice v38R v38G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Slice2 : Slice v38R v38G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Slice1 : Slice v38R v38G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Slice0 : Slice v38R v38G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v38R v38G p.1 p.2) v38Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v38R v38G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v38Slice0) (forall_cons (fun _ h => by cases h; exact v38Slice1) (forall_cons (fun _ h => by cases h; exact v38Slice2) (forall_cons (fun _ h => by cases h; exact v38Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v38R v38G c) v38Pools := buildPoolsBT_sound v38SlicesOk
def v38Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v38G (6 - 1) xs.toFinset) v38Empty := trivial
def v38Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Test6_0 : checkNodesBT v38W v38G v38Mask v38Pools v38Autos v38Empty 6 v38Block6_0 = true := by decide +kernel
def v38Nodes6 : List NodeSpec := v38Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Check6 : checkNodesBT v38W v38G v38Mask v38Pools v38Autos v38Empty 6 v38Nodes6 = true := v38Test6_0
def v38Bucket6 : BT (List (List Nat)) := buildBucketsBT v38W v38Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v38G 6 xs.toFinset) v38Bucket6 := buildBucketsBT_sound (by decide) v38Pairs v38WOk v38PoolsOk v38AutosOk v38EmptyOk v38Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) v38Bucket6Ok (by decide +kernel)
def v39R : List Nat := varsOf 61
def v39G : Nat := 0xfffafffaffaaffa0fffafffaffaaffa0fffafffaffaaffa0fffafffaffaaffa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,0,8),(VAR 4,1,17)]) (by decide +kernel) v12Bound
def v40R : List Nat := varsOf 62
def v40G : Nat := 0xfffffcfcfffffcc0fffffcfcfffffcc0fffffcfcfffffcc0fffffcfcfffffcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 6 := lift_of (z := 24) (o := 0) (essPairs := [(VAR 3,2,10),(VAR 4,0,16)]) (by decide +kernel) v13Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfeeaece8feaaec80feeaece8feaaec80feeaece8feaaec80feeaece8feaaec80
def v0Pos : List Nat := [10,13,10,28,7,21,10,11,28,17,38,35,42,7,13,37,11,7,14,26,42,28,38,49,54,19,26,35,7,7,21,14,17,13,25,49,19,37,13,35,60,38,10,54,21,54,17,25,19,7,23,17,45,10,14,45,13,60,21,60,42,57,58,37,11,19,35,10,13,37,53,13,42,17,49,10,28,11,37,10,14,35,21,37,37,23,19,28,58,46,7,17,38,30,35,21,30,23,17,19,35,14]
def v0Neg : List Nat := [8,12,9,24,3,22,2,3,12,1,6,3,41,6,5,33,9,5,12,18,34,20,36,33,22,3,24,33,4,1,5,8,16,8,24,48,18,5,9,34,52,34,6,50,20,52,5,9,22,2,22,24,44,24,6,41,1,44,1,56,40,56,56,1,8,16,32,3,4,36,52,41,2,20,52,12,22,5,41,0,2,1,16,32,44,18,1,8,50,34,22,0,50,22,50,4,24,3,3,50,2,4]
def v0Mask : Nat := fullMask 102
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1ecc7e66f7a59fd0ff7a83eab2,0x6004260888580c0606a83da94),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3b7763a90f50672e90bf5f3cd5,0x1e7721110800470e9003182cf0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x23b6bd50f08fd63b62f166e53a,0x20a4103e700255752051666522),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x212381b9997bf08546843d51cf,0x1009048817ab880468405110f),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xfa9e416426e0df91d47a80328,0x975241642682d391d05280028),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x10531a4564fa902ba809d09c00,0x8531844e47a902b8808d09000)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(0,0,2),(1,0,2),(2,0,2),(3,0,2),(1,0,3),(2,0,3),(1,0,4),(2,0,4),(2,0,6),(3,0,7),(0,2,3),(1,2,3),(2,2,3),(1,2,4),(2,2,4),(0,2,5),(3,2,5),(2,2,6),(0,2,7),(2,2,7),(3,2,7),(1,3,5),(3,3,5),(1,3,6),(1,3,7),(3,3,7),(1,4,6),(1,4,7),(3,4,7),(0,5,7),(3,5,7),(3,6,7),(0,2,39),(0,0,40),(1,0,40),(2,0,40),(2,2,39),(1,0,44),(2,0,44),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(1,1,3),(2,1,3),(1,1,4),(2,1,4),(1,1,11),(2,1,11),(1,3,11),(3,3,11),(1,4,11),(3,4,11),(1,6,11),(0,2,61),(1,2,16),(1,3,16),(3,3,16),(1,4,16),(3,4,16),(0,0,31),(0,2,31),(0,0,34),(0,1,34),(0,2,34),(0,0,69),(1,0,69),(2,0,69),(2,1,72),(1,1,8),(2,1,8),(1,3,8),(3,3,8),(1,4,8),(3,4,8),(1,1,10),(1,3,10),(1,4,10),(2,7,10),(3,1,12),(0,2,12),(3,2,12),(3,4,12),(0,7,29),(1,1,13),(2,2,13),(3,0,53),(0,2,53),(2,2,53),(3,2,53),(1,0,54),(2,0,54),(2,2,54),(0,0,19),(3,0,19),(3,1,19),(0,7,19),(1,3,104),(1,0,20),(2,0,20),(1,1,20),(3,1,20),(0,0,21),(3,0,21),(3,1,21),(0,7,21),(1,4,113),(1,0,22),(2,0,22),(1,1,22),(0,26,29),(1,1,105),(3,1,105),(0,2,105),(1,0,114),(0,2,114),(1,0,28),(1,2,91),(2,2,91),(3,2,91),(2,7,30),(3,0,32),(1,0,121),(1,1,121),(3,4,32),(1,0,33),(3,1,35),(1,0,123),(1,1,123),(3,3,35),(1,1,36),(2,2,17),(1,3,17),(1,4,17),(3,1,9),(3,3,9),(3,4,9),(0,5,9),(1,0,145),(2,12,16),(3,16,19),(1,16,23),(1,16,24),(0,0,63),(0,0,64),(2,2,65),(2,2,67),(3,8,9),(3,1,155),(2,0,156),(3,3,77),(0,5,77),(1,3,47),(1,4,47),(0,2,160),(0,2,81),(1,3,50),(1,4,50),(3,2,51),(3,8,51),(1,3,78),(2,0,166),(1,3,166),(0,51,81),(1,4,171),(2,2,82),(2,51,82),(2,2,73),(2,2,167),(2,2,52),(1,8,52),(0,2,178),(3,30,77),(0,9,51),(0,9,53),(0,9,29),(1,1,183),(3,1,183),(2,9,30),(3,10,12),(1,10,162),(3,10,51),(3,2,85),(3,4,46),(3,0,55),(3,11,51),(2,2,70),(3,11,53),(3,11,29),(2,2,196),(1,4,58),(3,4,48),(0,12,48),(0,29,48),(0,0,201),(1,0,201),(2,0,201),(3,0,201),(3,29,48),(3,3,48),(2,29,50),(1,15,47),(2,14,47),(2,2,210),(2,14,50),(0,14,160),(0,5,207),(0,14,48),(1,4,49),(1,49,163),(2,14,49),(2,2,212),(3,3,136),(0,2,209),(1,15,95),(1,18,46),(1,4,202),(3,4,203),(3,30,48),(3,4,45),(3,4,130),(2,2,152),(2,2,99)]
def v0W : BT Decor := buildWiresBT 8 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[]]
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,6),some (subcubeFast 0 2,6),some (subcubeFast 0 4,7),some (subcubeFast 0 16,6),some (subcubeFast 0 32,8),some (subcubeFast 0 40,5),some (subcubeFast 0 48,5),some (subcubeFast 1 0,6),some (subcubeFast 1 4,4),some (subcubeFast 1 16,5),some (subcubeFast 1 32,5),some (subcubeFast 1 48,4),some (subcubeFast 2 0,7),some (subcubeFast 2 4,5),some (subcubeFast 2 32,5),some (subcubeFast 2 40,4),some (subcubeFast 4 0,5),some (subcubeFast 4 32,4),some (subcubeFast 8 0,8),some (subcubeFast 8 1,5),some (subcubeFast 8 2,5),some (subcubeFast 8 4,5),some (subcubeFast 8 32,5),some (subcubeFast 16 0,8),some (subcubeFast 16 1,5),some (subcubeFast 16 2,5),some (subcubeFast 16 4,5),some (subcubeFast 24 0,7),some (subcubeFast 24 1,4),some (subcubeFast 24 2,4),some (subcubeFast 24 4,4),some (subcubeFast 32 0,8),some (subcubeFast 32 1,5),some (subcubeFast 32 4,5),some (subcubeFast 32 8,5),some (subcubeFast 34 0,5),some (subcubeFast 34 4,4),some (subcubeFast 48 1,4)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(0,[]),(18,[(0,0,1),(1,0,1)]),(23,[(0,0,1),(1,0,1)]),(31,[(0,0,1),(1,0,1)]),(4,[(0,0,1),(1,0,1)]),(12,[]),(13,[]),(19,[]),(9,[]),(27,[(0,0,1),(1,0,1)]),(10,[]),(18,[(0,0,1),(1,0,1),(3,6,7)]),(23,[(0,0,1),(1,0,1),(3,6,7)]),(31,[(0,0,1),(1,0,1),(3,6,7)]),(4,[(0,0,1),(1,0,1),(3,6,7)]),(27,[(0,0,1),(1,0,1),(3,6,7)]),(7,[]),(12,[(3,0,2)]),(2,[(0,0,1)]),(23,[(0,0,1),(3,0,2)]),(1,[]),(2,[]),(18,[(3,0,2)]),(18,[(0,0,1)]),(23,[(3,0,2)]),(23,[(0,0,1)]),(31,[(3,0,2)]),(4,[(3,0,2)]),(31,[(0,0,1)]),(4,[(0,0,1)]),(18,[]),(5,[]),(23,[]),(3,[]),(31,[]),(4,[]),(15,[]),(18,[(0,0,1),(2,0,6)]),(20,[]),(23,[(0,0,1),(2,0,6)]),(31,[(0,0,1),(2,0,6)]),(4,[(0,0,1),(2,0,6)]),(27,[(0,0,1),(2,0,6)]),(18,[(0,0,1),(2,2,6)]),(23,[(0,0,1),(2,2,6)]),(31,[(0,0,1),(2,2,6)]),(4,[(0,0,1),(2,2,6)]),(27,[(0,0,1),(2,2,6)]),(7,[(1,3,5)]),(1,[(1,3,5)]),(2,[(1,3,5)]),(12,[(1,3,5)]),(23,[(1,3,5)]),(3,[(1,3,5)]),(36,[]),(27,[(0,0,1)]),(23,[(0,0,1),(1,3,5)]),(4,[(0,0,1),(1,3,6)]),(23,[(1,3,5),(0,0,1),(1,3,6)]),(6,[]),(12,[(3,3,5)]),(7,[(3,3,5)]),(13,[(3,3,5)]),(23,[(0,0,1),(3,3,5)]),(2,[(3,3,5)]),(23,[(3,3,5)]),(23,[(3,3,5),(0,0,1)]),(1,[(3,3,5)]),(3,[(3,3,5)]),(18,[(0,0,1),(1,4,6)]),(4,[(0,0,1),(1,4,6)]),(31,[(0,0,1),(1,4,6)]),(22,[]),(23,[(0,0,1),(1,3,6)]),(31,[(0,0,1),(1,3,6)]),(18,[(0,0,1),(0,2,31)]),(12,[(0,2,31)]),(2,[(0,0,1),(1,3,6)]),(31,[(0,0,1),(1,3,6),(0,2,31)]),(16,[]),(23,[(0,0,1),(0,2,34)]),(2,[(0,0,1),(1,4,6)]),(27,[(0,0,1),(0,2,34)]),(12,[(0,2,34)]),(4,[(1,0,1)]),(12,[(0,0,2)]),(2,[(1,0,1)]),(18,[(0,0,2)]),(18,[(1,0,1)]),(23,[(0,0,2)]),(23,[(1,0,1)]),(31,[(0,0,2)]),(4,[(0,0,2)]),(31,[(1,0,1)]),(12,[(2,0,2)]),(4,[(1,0,1),(2,0,2)]),(18,[(2,0,2)]),(23,[(2,0,2)]),(31,[(2,0,2)]),(4,[(2,0,2)]),(12,[(1,0,3)]),(1,[(1,0,3)]),(23,[(1,0,1),(1,0,3)]),(27,[(1,0,1)]),(31,[(1,0,1),(1,0,3)]),(4,[(1,0,1),(1,0,3)]),(12,[(1,0,3),(1,3,5)]),(1,[(1,0,3),(1,3,5)]),(23,[(1,0,1),(1,0,3),(1,3,5)]),(0,[(1,3,5)]),(12,[(2,0,3)]),(1,[(2,0,3)]),(23,[(1,0,1),(2,0,3)]),(31,[(1,0,1),(2,0,3)]),(4,[(1,0,1),(2,0,3)]),(24,[]),(0,[(1,1,4)]),(18,[(1,0,1),(1,1,4)]),(31,[(1,0,1),(1,1,4)]),(4,[(1,0,1),(1,1,4)]),(0,[(2,1,4)]),(18,[(1,0,1),(2,1,4)]),(31,[(1,0,1),(2,1,4)]),(4,[(1,0,1),(2,1,4)]),(12,[(1,2,3)]),(1,[(1,2,3)]),(23,[(1,2,3)]),(28,[]),(31,[(1,2,3)]),(4,[(1,2,3)]),(18,[(1,0,1),(0,7,19)]),(27,[(1,0,1),(0,7,19)]),(12,[(2,2,3)]),(1,[(2,2,3)]),(23,[(2,2,3)]),(31,[(2,2,3)]),(4,[(2,2,3)]),(21,[]),(12,[(1,2,4)]),(0,[(1,2,4)]),(1,[(1,2,4)]),(18,[(1,2,4)]),(31,[(1,2,4)]),(4,[(1,2,4)]),(12,[(1,2,4),(0,7,21)]),(27,[(1,0,1),(0,7,21)]),(23,[(1,0,1),(0,7,21)]),(12,[(2,2,4)]),(0,[(2,2,4)]),(18,[(2,2,4)]),(31,[(2,2,4)]),(4,[(2,2,4)]),(26,[]),(12,[(0,2,7)]),(18,[(1,0,1),(0,2,7)]),(23,[(1,0,1),(0,2,7)]),(31,[(1,0,1),(0,2,7)]),(4,[(1,0,1),(0,2,7)]),(27,[(1,0,1),(0,2,7)]),(23,[(1,0,1),(0,2,7),(1,3,5)]),(17,[]),(0,[(3,3,5)]),(23,[(1,0,1),(0,2,7),(3,3,5)]),(12,[(0,5,7)]),(2,[(1,0,1),(0,5,7)]),(18,[(1,0,1),(0,2,7),(0,5,7)]),(23,[(1,0,1),(0,2,7),(0,5,7)]),(18,[(1,0,1),(0,5,7)]),(23,[(1,0,1),(0,5,7)]),(9,[(0,5,7)]),(12,[(3,5,7)]),(2,[(1,0,1),(3,5,7)]),(18,[(1,0,1),(0,2,7),(3,5,7)]),(23,[(1,0,1),(0,2,7),(3,5,7)]),(18,[(1,0,1),(3,5,7)]),(23,[(1,0,1),(3,5,7)]),(12,[(2,2,7)]),(18,[(1,0,1),(2,2,7)]),(23,[(1,0,1),(2,2,7)]),(31,[(1,0,1),(2,2,7)]),(4,[(1,0,1),(2,2,7)]),(27,[(1,0,1),(2,2,7)]),(12,[(3,2,7)]),(18,[(1,0,1),(3,2,7)]),(23,[(1,0,1),(3,2,7)]),(33,[]),(31,[(1,0,1),(3,2,7)]),(4,[(1,0,1),(3,2,7)]),(18,[(1,0,1),(3,2,7),(3,5,7)]),(23,[(1,0,1),(3,2,7),(3,5,7)]),(23,[(1,0,1),(1,3,5)]),(12,[(1,3,5),(0,7,29)]),(18,[(1,0,1),(0,7,29)]),(23,[(1,0,1),(1,3,5),(0,7,29)]),(27,[(1,0,1),(0,7,29)]),(31,[(1,0,1),(0,7,29)]),(11,[]),(23,[(1,0,1),(3,3,5)]),(12,[(3,3,5),(2,7,30)]),(18,[(1,0,1),(2,7,30)]),(23,[(1,0,1),(3,3,5),(2,7,30)]),(27,[(1,0,1),(2,7,30)]),(4,[(1,0,1),(2,7,30)]),(12,[(1,3,7)]),(23,[(1,0,1),(1,3,7)]),(31,[(1,0,1),(1,3,7)]),(4,[(1,0,1),(1,3,7)]),(12,[(1,3,7),(3,4,32)]),(18,[(1,0,1),(3,4,32)]),(31,[(1,0,1),(1,3,7),(3,4,32)]),(4,[(1,0,1),(1,3,7),(3,4,32)]),(12,[(3,3,7)]),(23,[(1,0,1),(3,3,7)]),(31,[(1,0,1),(3,3,7)]),(4,[(1,0,1),(3,3,7)]),(12,[(1,4,7)]),(18,[(1,0,1),(1,4,7)]),(31,[(1,0,1),(1,4,7)]),(4,[(1,0,1),(1,4,7)]),(12,[(1,4,7),(3,3,35)]),(23,[(1,0,1),(3,3,35)]),(31,[(1,0,1),(1,4,7),(3,3,35)]),(4,[(1,0,1),(1,4,7),(3,3,35)]),(12,[(3,4,7)]),(18,[(1,0,1),(3,4,7)]),(31,[(1,0,1),(3,4,7)]),(4,[(1,0,1),(3,4,7)]),(27,[(1,0,1),(0,5,7)]),(27,[(1,0,1),(3,5,7)]),(12,[(1,0,2)]),(18,[(1,0,2)]),(25,[]),(23,[(1,0,2)]),(12,[(1,0,2),(0,5,9)]),(7,[(0,5,9)]),(18,[(1,0,2),(0,5,9)]),(23,[(1,0,2),(0,5,9)]),(9,[(0,5,9)]),(4,[(1,0,2)]),(31,[(1,0,2)]),(32,[]),(4,[(1,0,3),(0,0,1),(2,0,6)]),(9,[(1,3,5)]),(2,[(1,0,3)]),(23,[(1,0,3)]),(31,[(1,0,3)]),(4,[(1,0,3)]),(29,[]),(12,[(0,2,5)]),(7,[(0,2,5)]),(18,[(0,2,5)]),(9,[(0,2,5)]),(23,[(0,2,5)]),(12,[(3,2,5)]),(18,[(3,2,5)]),(23,[(3,2,5)]),(12,[(0,2,39)]),(12,[(1,2,16)]),(9,[(3,3,5)]),(8,[]),(12,[(1,3,5),(1,3,16)]),(4,[(0,0,1),(2,0,6),(1,3,16)]),(12,[(1,3,16)]),(12,[(3,3,16)]),(12,[(1,4,16)]),(12,[(3,4,16)]),(18,[(1,0,1),(3,0,7)]),(23,[(1,0,1),(3,0,7)]),(31,[(1,0,1),(3,0,7)]),(4,[(1,0,1),(3,0,7)]),(14,[]),(27,[(1,0,1),(3,0,7)]),(32,[(1,1,4)]),(13,[(1,3,5)]),(18,[(1,0,1),(3,0,7),(1,4,17)]),(4,[(1,0,1),(3,0,7),(1,4,17)]),(31,[(1,0,1),(3,0,7),(1,4,17)]),(24,[(3,3,5)]),(18,[(0,0,2),(1,0,2)]),(23,[(0,0,2),(1,0,2)]),(31,[(0,0,2),(1,0,2)]),(4,[(0,0,2),(1,0,2)]),(27,[(0,0,2),(1,0,2)]),(18,[(0,0,2),(1,0,2),(3,8,9)]),(23,[(0,0,2),(1,0,2),(3,8,9)]),(31,[(0,0,2),(1,0,2),(3,8,9)]),(4,[(0,0,2),(1,0,2),(3,8,9)]),(27,[(0,0,2),(1,0,2),(3,8,9)]),(18,[(0,0,2),(3,0,2)]),(23,[(0,0,2),(3,0,2)]),(31,[(0,0,2),(3,0,2)]),(4,[(0,0,2),(3,0,2)]),(27,[(0,0,2),(3,0,2)]),(23,[(0,0,2),(1,0,3)]),(27,[(0,0,2)]),(4,[(0,0,2),(1,0,3)]),(2,[(1,1,8)]),(18,[(0,1,2),(0,0,2),(1,1,8)]),(23,[(0,1,2),(0,0,2),(1,1,8)]),(4,[(0,0,2),(1,1,8)]),(18,[(0,0,2),(0,1,2)]),(23,[(0,0,2),(0,1,2)]),(18,[(0,1,2)]),(23,[(0,1,2)]),(31,[(0,1,2)]),(4,[(0,1,2)]),(31,[(0,0,2),(3,1,2)]),(18,[(3,1,2)]),(23,[(3,1,2)]),(31,[(3,1,2)]),(4,[(3,1,2)]),(2,[(1,1,3)]),(18,[(0,0,2),(1,1,8)]),(18,[(0,0,2),(2,1,8)]),(2,[(1,3,47)]),(12,[(0,0,2),(0,2,160)]),(31,[(0,1,2),(1,3,47),(0,2,160)]),(23,[(1,1,3)]),(2,[(1,4,8)]),(2,[(3,4,8)]),(31,[(1,1,3)]),(4,[(1,1,3)]),(18,[(0,0,2),(3,8,51)]),(2,[(2,1,3)]),(23,[(2,1,3)]),(31,[(2,1,3)]),(4,[(2,1,3)]),(23,[(0,0,2),(1,1,8)]),(31,[(0,0,2),(1,1,8)]),(27,[(0,0,2),(1,1,8)]),(31,[(0,0,2),(1,3,8)]),(4,[(0,0,2),(1,3,8)]),(7,[(0,5,77)]),(12,[(0,0,2),(0,5,77)]),(2,[(2,1,8)]),(4,[(0,0,2),(2,1,8)]),(23,[(0,0,2),(2,1,8)]),(31,[(0,0,2),(2,1,8)]),(23,[(0,0,2),(2,2,3)]),(30,[]),(23,[(0,0,2),(1,3,5)]),(2,[(1,3,5),(1,3,8)]),(23,[(1,3,5),(0,0,2),(1,3,8)]),(23,[(0,0,2),(3,3,5)]),(23,[(3,3,5),(0,0,2)]),(18,[(0,0,2),(1,4,8)]),(4,[(0,0,2),(1,4,8)]),(31,[(0,0,2),(1,4,8)]),(4,[(0,0,2),(3,4,8)]),(2,[(1,3,8)]),(23,[(0,0,2),(1,3,8)]),(18,[(0,2,12)]),(4,[(1,0,3),(0,2,12)]),(2,[(3,3,8)]),(23,[(0,0,2),(3,3,8)]),(31,[(0,0,2),(3,3,8)]),(4,[(0,0,2),(3,3,8)]),(18,[(0,0,2),(3,4,8)]),(31,[(0,0,2),(3,4,8)]),(27,[(1,0,2)]),(7,[(3,4,9)]),(18,[(1,0,2),(3,4,9)]),(12,[(1,0,2),(3,4,9)]),(31,[(1,0,2),(3,4,9)]),(4,[(1,0,2),(3,4,9)]),(18,[(1,0,2),(0,9,51)]),(12,[(1,0,2),(0,9,51)]),(27,[(1,0,2),(0,9,51)]),(2,[(1,1,4)]),(18,[(1,1,4)]),(4,[(1,0,2),(1,1,4)]),(31,[(1,1,4)]),(4,[(1,1,4)]),(23,[(1,0,2),(0,9,53)]),(12,[(1,0,2),(0,9,53)]),(27,[(1,0,2),(0,9,53)]),(4,[(1,0,2),(1,1,4),(0,9,53)]),(18,[(1,0,2),(3,1,9)]),(23,[(1,0,2),(3,1,9)]),(31,[(1,0,2),(3,1,9)]),(4,[(1,0,2),(3,1,9)]),(27,[(1,0,2),(3,1,9)]),(18,[(1,0,2),(2,2,4)]),(31,[(1,0,2),(2,2,4)]),(4,[(1,0,2),(2,2,4)]),(3,[(1,0,2)]),(23,[(1,0,2),(1,3,5)]),(23,[(1,3,5),(1,0,2)]),(18,[(1,0,2),(0,9,29)]),(23,[(1,0,2),(1,3,5),(0,9,29)]),(27,[(1,0,2),(0,9,29)]),(23,[(1,0,2),(3,3,5)]),(23,[(3,3,5),(1,0,2)]),(18,[(1,0,2),(2,9,30)]),(23,[(1,0,2),(3,3,5),(2,9,30)]),(27,[(1,0,2),(2,9,30)]),(4,[(1,0,2),(2,9,30)]),(23,[(1,0,2),(3,3,9)]),(31,[(1,0,2),(3,3,9)]),(4,[(1,0,2),(3,3,9)]),(18,[(2,0,2),(3,0,2)]),(23,[(2,0,2),(3,0,2)]),(31,[(2,0,2),(3,0,2)]),(4,[(2,0,2),(3,0,2)]),(27,[(2,0,2),(3,0,2)]),(27,[(2,0,2)]),(4,[(2,0,2),(1,0,3)]),(18,[(2,0,2),(3,10,12)]),(27,[(2,0,2),(3,10,12)]),(4,[(2,0,2),(1,0,3),(3,10,12)]),(18,[(2,0,2),(0,1,2)]),(12,[(2,0,2),(0,2,160)]),(18,[(2,0,2),(3,10,51)]),(12,[(2,0,2),(3,10,51)]),(18,[(2,0,2),(1,1,10)]),(23,[(2,0,2),(1,1,10)]),(31,[(2,0,2),(1,1,10)]),(4,[(2,0,2),(1,1,10)]),(27,[(2,0,2),(1,1,10)]),(23,[(2,0,2),(1,3,5)]),(4,[(2,0,2),(1,3,10)]),(23,[(1,3,5),(2,0,2),(1,3,10)]),(23,[(2,0,2),(3,3,5)]),(23,[(2,0,2),(1,3,10)]),(31,[(2,0,2),(1,3,10)]),(18,[(2,0,2),(1,4,10)]),(31,[(2,0,2),(1,4,10)]),(4,[(2,0,2),(1,4,10)]),(2,[(1,1,11)]),(2,[(1,4,11)]),(2,[(1,4,47)]),(1,[(1,4,47)]),(3,[(3,0,2)]),(18,[(0,1,2),(1,4,47)]),(31,[(0,1,2),(1,4,47)]),(4,[(0,1,2),(1,4,47)]),(4,[(3,0,2),(3,1,2)]),(27,[(3,0,2)]),(27,[(3,0,2),(3,11,51)]),(18,[(3,0,2),(3,11,51)]),(23,[(3,0,2),(0,0,1)]),(0,[(1,4,6)]),(27,[(3,0,2),(0,0,1)]),(4,[(3,0,2),(1,1,4)]),(23,[(3,0,2),(3,11,53)]),(27,[(3,0,2),(3,11,53)]),(2,[(2,1,4)]),(18,[(2,1,4)]),(31,[(2,1,4)]),(4,[(2,1,4)]),(18,[(3,0,2),(1,1,11)]),(23,[(3,0,2),(1,1,11)]),(31,[(3,0,2),(1,1,11)]),(4,[(3,0,2),(1,1,11)]),(27,[(3,0,2),(1,1,11)]),(2,[(2,1,11)]),(18,[(3,0,2),(2,1,11)]),(23,[(3,0,2),(2,1,11)]),(31,[(3,0,2),(2,1,11)]),(4,[(3,0,2),(2,1,11)]),(18,[(3,0,2),(1,2,4)]),(31,[(3,0,2),(1,2,4)]),(4,[(3,0,2),(1,2,4)]),(18,[(3,0,2),(2,2,4)]),(31,[(3,0,2),(2,2,4)]),(4,[(3,0,2),(2,2,4)]),(23,[(3,0,2),(1,3,5)]),(23,[(3,0,2),(3,3,5)]),(2,[(1,3,11)]),(23,[(3,0,2),(1,3,11)]),(31,[(3,0,2),(1,3,11)]),(4,[(3,0,2),(1,3,11)]),(2,[(3,3,11)]),(23,[(3,0,2),(3,3,11)]),(31,[(3,0,2),(3,3,11)]),(4,[(3,0,2),(3,3,11)]),(2,[(3,3,11),(1,4,58)]),(18,[(3,0,2),(1,4,58)]),(31,[(3,0,2),(3,3,11),(1,4,58)]),(4,[(3,0,2),(3,3,11),(1,4,58)]),(18,[(3,0,2),(1,4,11)]),(31,[(3,0,2),(1,4,11)]),(4,[(3,0,2),(1,4,11)]),(2,[(3,4,11)]),(18,[(3,0,2),(3,4,11)]),(31,[(3,0,2),(3,4,11)]),(4,[(3,0,2),(3,4,11)]),(23,[(1,0,3),(2,0,3)]),(27,[]),(31,[(1,0,3),(2,0,3)]),(4,[(1,0,3),(2,0,3)]),(4,[(2,0,3)]),(18,[(1,1,2)]),(27,[(1,1,2)]),(4,[(1,0,3),(1,1,2)]),(2,[(1,0,3),(1,3,5)]),(23,[(1,0,3),(1,3,5)]),(6,[(1,0,3)]),(31,[(1,1,2)]),(1,[(1,3,5),(1,0,3)]),(12,[(1,3,5),(1,0,3),(0,12,48)]),(2,[(1,3,5),(1,0,3)]),(18,[(1,1,2),(0,29,48)]),(12,[(1,0,3),(1,3,5),(0,29,48)]),(27,[(1,1,2),(0,29,48)]),(31,[(1,1,2),(0,29,48)]),(23,[(1,1,2)]),(7,[(3,4,12)]),(2,[(1,0,3),(3,4,12)]),(12,[(1,0,3),(3,4,12)]),(20,[(3,4,12)]),(18,[(1,1,2),(3,4,12)]),(18,[(3,4,12)]),(31,[(1,0,3),(3,4,12)]),(4,[(1,0,3),(3,4,12)]),(4,[(1,1,2)]),(18,[(1,1,2),(0,12,48)]),(12,[(1,0,3),(0,12,48)]),(27,[(1,1,2),(0,12,48)]),(4,[(1,0,3),(1,1,2),(0,12,48)]),(27,[(3,1,2)]),(4,[(1,0,3),(3,1,2)]),(18,[(3,1,2),(3,4,12)]),(18,[(3,1,12)]),(23,[(1,0,3),(3,1,12)]),(27,[(3,1,12)]),(31,[(1,0,3),(3,1,12)]),(4,[(1,0,3),(3,1,12)]),(23,[(1,0,3),(0,2,12)]),(27,[(0,2,12)]),(31,[(1,0,3),(0,2,12)]),(18,[(0,2,12),(3,4,12)]),(31,[(1,0,3),(0,2,12),(3,4,12)]),(18,[(3,2,12)]),(31,[(1,0,3),(3,2,12)]),(27,[(3,2,12)]),(4,[(1,0,3),(3,2,12)]),(23,[(1,3,5),(1,0,3),(3,2,12)]),(23,[(1,0,3),(3,2,12)]),(18,[(3,2,12),(3,4,12)]),(31,[(1,0,3),(3,2,12),(3,4,12)]),(24,[(1,3,5)]),(23,[(1,3,5),(1,0,3)]),(23,[(2,0,3)]),(31,[(2,0,3)]),(2,[(2,0,3)]),(18,[(1,1,13)]),(23,[(2,0,3),(1,1,13)]),(27,[(1,1,13)]),(31,[(2,0,3),(1,1,13)]),(4,[(2,0,3),(1,1,13)]),(18,[(2,2,13)]),(23,[(2,0,3),(2,2,13)]),(27,[(2,2,13)]),(31,[(2,0,3),(2,2,13)]),(4,[(2,0,3),(2,2,13)]),(18,[(1,0,4)]),(18,[(1,0,4),(2,0,4)]),(31,[(1,0,4),(2,0,4)]),(4,[(1,0,4),(2,0,4)]),(1,[(2,0,4)]),(23,[(1,0,1),(3,1,35)]),(18,[(2,0,4)]),(4,[(1,0,4)]),(4,[(2,0,4)]),(31,[(1,0,4)]),(12,[(1,0,4)]),(2,[(1,0,4)]),(23,[(0,1,2),(0,0,2)]),(27,[(0,1,2),(0,0,2)]),(1,[(1,3,47)]),(31,[(0,0,2),(1,4,8),(0,2,81)]),(27,[(0,1,2)]),(23,[(0,1,2),(2,14,47)]),(27,[(0,1,2),(2,14,47)]),(23,[(1,1,2),(3,3,48)]),(12,[(3,3,48)]),(31,[(1,1,2),(3,3,48)]),(4,[(1,1,2),(3,3,48)]),(23,[(1,1,2),(0,14,48)]),(12,[(1,0,4),(0,14,48)]),(27,[(1,1,2),(0,14,48)]),(23,[(2,1,2)]),(23,[(2,1,2),(0,0,2)]),(27,[(2,1,2),(0,0,2)]),(27,[(2,1,2)]),(18,[(2,1,2)]),(31,[(2,1,2)]),(4,[(2,1,2)]),(23,[(2,1,2),(2,14,49)]),(27,[(2,1,2),(2,14,49)]),(27,[(1,0,1),(3,1,35)]),(31,[(2,0,4)]),(12,[(2,0,4)]),(2,[(2,0,4)]),(18,[(2,0,4),(0,1,2)]),(23,[(0,1,2),(1,15,47)]),(12,[(3,4,46)]),(18,[(2,0,4),(1,1,2)]),(20,[(2,0,4)]),(18,[(2,0,4),(2,1,2)]),(18,[(2,0,4),(3,1,2)]),(7,[(1,1,4)]),(18,[(2,0,4),(1,1,4)]),(31,[(2,0,4),(1,1,4)]),(4,[(2,0,4),(1,1,4)]),(7,[(1,1,4),(0,2,53)]),(23,[(0,2,53)]),(27,[(0,2,53)]),(37,[]),(27,[(0,1,2),(1,15,47),(0,2,209)]),(23,[(0,1,2),(1,15,47),(0,2,209)]),(7,[(2,2,4)]),(18,[(2,0,4),(2,2,4)]),(31,[(2,0,4),(2,2,4)]),(4,[(2,0,4),(2,2,4)]),(23,[(1,1,22)]),(2,[(1,1,22)]),(27,[(1,1,22)]),(27,[(0,0,2),(2,2,82)]),(23,[(0,0,2),(2,2,82)]),(35,[]),(18,[(2,2,4),(0,1,2)]),(23,[(1,3,5),(0,1,2)]),(2,[(1,3,5),(1,3,47)]),(23,[(1,3,5),(0,1,2),(1,3,47)]),(4,[(0,1,2),(1,3,47)]),(2,[(1,3,5),(1,4,47)]),(23,[(3,3,5),(0,1,2)]),(2,[(3,3,5),(1,4,47)]),(23,[(0,1,2),(1,3,47)]),(31,[(0,1,2),(1,3,47)]),(12,[(0,2,53)]),(4,[(1,1,4),(0,2,53)]),(18,[(1,1,4),(0,2,53)]),(23,[(2,2,3),(1,1,2)]),(31,[(2,2,3),(1,1,2)]),(4,[(2,2,3),(1,1,2)]),(5,[(1,1,2)]),(23,[(1,3,5),(1,1,2)]),(12,[(1,3,5),(3,3,48)]),(23,[(1,3,5),(1,1,2),(3,3,48)]),(12,[(1,3,5),(0,29,48)]),(23,[(1,3,5),(1,1,2),(0,29,48)]),(23,[(3,3,5),(1,1,2)]),(12,[(3,3,5),(3,3,48)]),(23,[(3,3,5),(1,1,2),(3,3,48)]),(12,[(3,3,5),(3,30,48)]),(18,[(1,1,2),(3,30,48)]),(23,[(3,3,5),(1,1,2),(3,30,48)]),(27,[(1,1,2),(3,30,48)]),(4,[(1,1,2),(3,30,48)]),(12,[(3,3,48),(0,5,207)]),(1,[(0,5,207)]),(2,[(0,5,207)]),(23,[(1,1,2),(3,3,48),(0,5,207)]),(18,[(1,1,2),(0,5,207)]),(27,[(1,1,2),(3,29,48)]),(18,[(1,1,2),(3,29,48)]),(31,[(1,1,2),(3,29,48)]),(12,[(3,4,48)]),(18,[(1,1,2),(3,4,48)]),(31,[(1,1,2),(3,4,48)]),(4,[(1,1,2),(3,4,48)]),(23,[(1,3,5),(2,1,2)]),(23,[(3,3,5),(2,1,2)]),(18,[(3,2,51)]),(27,[(3,2,51)]),(18,[(2,1,2),(1,4,49)]),(31,[(2,1,2),(1,4,49)]),(4,[(2,1,2),(1,4,49)]),(1,[(3,4,45)]),(23,[(1,2,3),(3,1,2)]),(31,[(1,2,3),(3,1,2)]),(4,[(1,2,3),(3,1,2)]),(23,[(2,2,3),(3,1,2)]),(31,[(2,2,3),(3,1,2)]),(4,[(2,2,3),(3,1,2)]),(5,[(3,1,2)]),(31,[(2,2,4),(3,1,2)]),(23,[(1,3,5),(3,1,2)]),(23,[(3,3,5),(3,1,2)]),(12,[(1,3,50)]),(2,[(1,3,50)]),(23,[(3,1,2),(1,3,50)]),(31,[(3,1,2),(1,3,50)]),(4,[(3,1,2),(1,3,50)]),(2,[(3,1,20)]),(18,[(3,1,20)]),(23,[(2,2,3),(3,1,20)]),(27,[(3,1,20)]),(31,[(2,2,3),(3,1,20)]),(4,[(2,2,3),(3,1,20)]),(12,[(1,4,50)]),(2,[(1,4,50)]),(18,[(3,1,2),(1,4,50)]),(31,[(3,1,2),(1,4,50)]),(4,[(3,1,2),(1,4,50)]),(12,[(2,2,53)]),(18,[(1,1,4),(2,2,53)]),(27,[(2,2,53)]),(23,[(2,2,53)]),(31,[(1,1,4),(2,2,53)]),(4,[(1,1,4),(2,2,53)]),(12,[(0,0,31)]),(18,[(1,0,1),(3,0,32)]),(27,[(1,0,1),(3,0,32)]),(12,[(0,2,160)]),(34,[]),(12,[(3,2,51)]),(31,[(1,1,3),(3,2,51)]),(23,[(1,1,3),(3,2,51)]),(4,[(1,1,3),(3,2,51)]),(18,[(0,0,2),(1,8,52),(0,2,178)]),(27,[(0,0,2),(1,8,52),(0,2,178)]),(12,[(2,2,152)]),(23,[(2,2,3),(2,1,3)]),(31,[(2,2,3),(2,1,3)]),(4,[(2,2,3),(2,1,3)]),(18,[(2,2,52)]),(23,[(2,1,3),(2,2,52)]),(27,[(2,2,52)]),(31,[(2,1,3),(2,2,52)]),(4,[(2,1,3),(2,2,52)]),(12,[(0,0,34)]),(12,[(0,0,34),(2,2,70)]),(27,[(0,0,1),(2,2,70)]),(23,[(0,0,1),(2,2,70)]),(6,[(2,2,70)]),(12,[(3,0,53)]),(23,[(3,0,53)]),(18,[(1,1,4),(3,0,53)]),(27,[(3,0,53)]),(31,[(1,1,4),(3,0,53)]),(4,[(1,1,4),(3,0,53)]),(18,[(1,2,4),(1,1,4)]),(31,[(1,2,4),(1,1,4)]),(4,[(1,2,4),(1,1,4)]),(31,[(1,1,4),(0,2,53)]),(23,[(3,2,53)]),(12,[(3,2,53)]),(27,[(3,2,53)]),(18,[(1,1,4),(3,2,53)]),(4,[(1,1,4),(3,2,53)]),(31,[(1,1,4),(3,2,53)]),(23,[(1,0,54)]),(18,[(2,1,4),(1,0,54)]),(27,[(1,0,54)]),(31,[(2,1,4),(1,0,54)]),(4,[(2,1,4),(1,0,54)]),(23,[(2,0,54)]),(18,[(2,1,4),(2,0,54)]),(27,[(2,0,54)]),(31,[(2,1,4),(2,0,54)]),(4,[(2,1,4),(2,0,54)]),(12,[(2,2,99)]),(23,[(2,0,54),(2,2,99)]),(27,[(2,0,54),(2,2,99)]),(18,[(2,1,4),(2,2,54)]),(27,[(2,2,54)]),(23,[(2,2,54)]),(31,[(2,1,4),(2,2,54)]),(4,[(2,1,4),(2,2,54)]),(18,[(0,0,19)]),(23,[(1,2,3),(0,0,19)]),(27,[(0,0,19)]),(31,[(1,2,3),(0,0,19)]),(4,[(1,2,3),(0,0,19)]),(18,[(3,0,19)]),(23,[(1,2,3),(3,0,19)]),(27,[(3,0,19)]),(31,[(1,2,3),(3,0,19)]),(4,[(1,2,3),(3,0,19)]),(18,[(3,1,19)]),(23,[(1,2,3),(3,1,19)]),(27,[(3,1,19)]),(31,[(1,2,3),(3,1,19)]),(4,[(1,2,3),(3,1,19)]),(18,[(1,0,20)]),(2,[(1,0,20)]),(23,[(2,2,3),(1,0,20)]),(27,[(1,0,20)]),(31,[(2,2,3),(1,0,20)]),(4,[(2,2,3),(1,0,20)]),(2,[(2,0,20)]),(18,[(2,0,20)]),(23,[(2,2,3),(2,0,20)]),(27,[(2,0,20)]),(31,[(2,2,3),(2,0,20)]),(4,[(2,2,3),(2,0,20)]),(2,[(1,1,20)]),(18,[(1,1,20)]),(23,[(2,2,3),(1,1,20)]),(27,[(1,1,20)]),(31,[(2,2,3),(1,1,20)]),(4,[(2,2,3),(1,1,20)]),(23,[(0,0,21)]),(18,[(1,2,4),(0,0,21)]),(27,[(0,0,21)]),(31,[(1,2,4),(0,0,21)]),(4,[(1,2,4),(0,0,21)]),(23,[(3,0,21)]),(18,[(1,2,4),(3,0,21)]),(27,[(3,0,21)]),(31,[(1,2,4),(3,0,21)]),(4,[(1,2,4),(3,0,21)]),(18,[(1,2,4),(3,1,21)]),(27,[(3,1,21)]),(23,[(3,1,21)]),(31,[(1,2,4),(3,1,21)]),(4,[(1,2,4),(3,1,21)]),(23,[(1,0,22)]),(2,[(1,0,22)]),(18,[(2,2,4),(1,0,22)]),(27,[(1,0,22)]),(31,[(2,2,4),(1,0,22)]),(4,[(2,2,4),(1,0,22)]),(2,[(2,0,22)]),(23,[(2,0,22)]),(18,[(2,2,4),(2,0,22)]),(27,[(2,0,22)]),(31,[(2,2,4),(2,0,22)]),(4,[(2,2,4),(2,0,22)]),(18,[(2,2,4),(1,1,22)]),(31,[(2,2,4),(1,1,22)]),(4,[(2,2,4),(1,1,22)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 10 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 48 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 34 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 34 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 32 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 32 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 24 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 24 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 24 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 24 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 16 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 16 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 8 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 8 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 8 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 4 32) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 2 40) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 2 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 1 48) 4 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 1 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 1 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 1 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 0 48) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 40) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v38R) (qGoal := v38G) (by decide +kernel) v38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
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
def v0Block5_0 : List NodeSpec := [([0,1,3,4,118,125],[],[0]),([0,1,3,4,197,201],[],[0]),([0,1,2,3,201,224],[],[0]),([0,1,2,3,201,225],[],[0])]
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
def v0Block6_0 : List NodeSpec := [([0,2,3,4,5,39,40],[],[0]),([0,2,3,4,5,39,44],[13,14],[0]),([0,1,2,3,4,91,118],[10,49,191,192,193,195,196],[0]),([0,1,2,3,4,91,125],[36,49,84,192],[0]),([0,1,2,3,4,91,126],[],[0]),([0,1,2,3,4,91,127],[],[0]),([0,1,3,4,5,155,156],[285,286],[0]),([0,2,4,5,51,77,79],[85,87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([0,1,3,4,5,81,162],[],[0]),([0,1,2,3,4,5,171],[33],[0]),([0,1,2,3,4,5,174],[],[0]),([0,1,2,3,5,51,172],[],[0]),([0,1,2,3,4,5,167],[],[0]),([0,1,2,3,4,8,180],[],[0]),([0,1,2,3,4,183,184],[50,54,238,273,388],[0]),([0,1,2,3,4,183,185],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([0,1,3,4,5,162,188],[],[0]),([0,1,2,4,29,200],[30,185,499,500,501],[0]),([0,1,2,4,12,201],[36,107,495,502,503,504,505],[0]),([0,1,3,5,15,47,163],[0,115,560],[0]),([0,1,2,3,5,15,210],[32],[0]),([0,1,2,3,5,15,211],[6],[0]),([0,1,3,4,5,160,163],[569,570],[0]),([0,1,2,3,4,5,213],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,1,2,3,4,5,210],[32],[0]),([0,1,2,3,5,191,210],[32],[0]),([0,1,3,4,5,163,217],[],[0]),([0,1,3,4,5,190,211],[],[0]),([0,1,2,4,5,163,220],[],[0]),([0,1,2,3,5,95,222],[],[0]),([1,2,3,4,5,46,74],[],[0]),([0,1,2,3,4,5,223],[32,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([0,1,2,3,4,201,202],[49,50,502,505,642,643],[0]),([0,1,2,3,4,201,203],[36,49,50,502,515,643],[0]),([0,1,2,3,4,201,204],[36,502],[0]),([0,1,2,3,4,201,205],[502,505],[0]),([0,1,2,3,4,30,175],[],[0]),([1,2,3,4,5,75,129],[],[0]),([1,2,3,4,5,129,169],[],[0]),([0,1,3,4,5,166,176],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,1,2,3,5,162,228],[],[0])]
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
def v0Block7_0 : List NodeSpec := [([0,2,3,4,5,39],[0,5,6,7,8,10,11,12,13,14,15],[0]),([0,1,2,3,4,5,61],[0,5,7,8,10,17,20,21,30,31,32,33,34,35],[0]),([0,1,2,3,4,5,62],[0,5,8,10,16,17,20,21,30,31,32,33,34,35,38],[0]),([0,1,2,3,4,25,29],[10,30,31,35,43,46,47,48,49,50,51,52,53],[0]),([0,1,2,4,29,31],[10,23,30,31,34,48,51,55,57,58],[0]),([0,1,2,3,4,30,34],[30,31,34,54,55,60,61,64,65,66,67,68,69,70,71,72],[0]),([0,1,2,3,4,5,69],[5,16,30,31,32,33,34,35,75,76,77,78,79],[0]),([0,1,2,3,4,5,72],[5,16,30,31,32,33,34,35,80,81,82,83],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,3,4,5,86],[0,5,7,8,10,20,21,30,31,32,33,34,35,86],[0]),([1,2,4,7,12,29],[7,10,30,36,88,103,105,106,107,108,109],[0]),([0,1,2,3,4,5,104],[0,5,6,7,20,21,30,31,32,33,34,35,86,125,130,131],[0]),([0,1,2,3,4,5,113],[0,5,20,21,30,31,32,33,34,35,86,139,140,144,145,146],[0]),([0,1,2,3,4,26,29],[30,31,35,49,50,51,52,53,109,154,157,159,160],[0]),([0,1,2,3,4,26,30],[30,31,34,60,64,65,67,68,72,154,156,157,161,162],[0]),([0,1,2,3,4,5,26,105],[30,31,130,154,160],[0]),([0,1,2,3,4,5,26,114],[32,33,146,155],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,26,37],[0,7,20,34,84,156,163,164,165,166,167,168,169],[0]),([0,1,2,3,4,26,38],[0,7,20,31,35,59,93,157,170,171,172,173,174,175],[0]),([0,1,2,3,4,5,26],[0,5,20,21,30,31,32,33,34,35,86,153,154,155,157],[0]),([0,1,2,3,4,28,38],[0,7,20,31,35,59,93,170,171,174,175,187,188,189],[0]),([0,1,2,3,4,91],[10,34,49,84,109,191,192,193,194],[0]),([0,1,2,3,4,29,91],[30,34,35,49,50,51,52,53,84,109,160],[0]),([0,1,2,3,4,128],[7,35,67,72,93,161,198,199,200,201,202],[0]),([0,1,3,4,5,121],[0,20,31,130,131],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,3,4,5,121],[0,20,21,30,31,32,33,34,35,130,131],[0]),([0,1,2,3,5,132],[0,20,33,103,204,207,208,209,210],[0]),([0,1,3,4,5,123],[0,20,59,145,146],[0]),([0,1,2,3,4,5,123],[0,20,21,30,31,32,33,34,35,59,145,146],[0]),([0,1,2,4,5,137],[0,20,31,103,216,219,220,221,222],[0]),([0,1,2,3,4,16,145],[0,6,7,21,34,40,233,234,235,236,237,238],[0]),([1,2,4,12,16,29],[10,36,42,106,107,109,196,241,242],[0]),([0,1,2,3,4,5,16,88],[20,21,37,79,137,243],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,5,12,62],[0,6,8,10,21,30,31,79,100,231],[0]),([0,1,2,3,4,5,147],[0,5,10,21,30,32,33,34,35,37,42,79],[0]),([0,1,2,3,4,5,148],[0,5,6,20,21,30,31,32,33,34,35,38,125],[0]),([1,2,3,4,5,16,146],[0,5,7,10,34,40,79,237],[0]),([0,1,2,3,4,5,149],[0,5,10,21,30,31,32,33,34,35,40,249,251],[0]),([0,1,2,3,4,5,150],[0,5,10,20,30,31,32,33,34,35,40],[0]),([0,1,2,3,4,29,62],[10,30,31,35,38,48,49,50,51,52,53,109,242],[0]),([0,1,2,3,4,30,62],[10,30,31,34,60,61,64,65,67,68,72,161,258],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,4,29,64],[10,30,31,34,37,42,48,49,242,260,261],[0]),([0,1,2,3,4,5,153],[8,16,20,21,30,31,32,33,34,35],[0]),([0,1,2,3,4,5,154],[16,20,21,30,31,32,33,34,35,38,59],[0]),([0,1,2,3,4,29,139],[7,30,31,35,50,51,52,53,109,270,273],[0]),([0,1,2,3,29,141],[7,51,53,59,109,242,271,273,274,275],[0]),([0,1,2,3,30,141],[7,59,60,62,68,161,240,258,271,274,276,277],[0]),([0,1,3,4,5,155],[0,6,7,8,10,21,259,283,284,285,286,287],[0]),([0,1,2,3,4,5,11,77],[0,5,20,21,26,27,79,85],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,2,3,4,5,8,87],[5,20,100,137],[0]),([1,2,3,4,5,8,42],[0,5,6,7,21,79,270],[0]),([0,2,3,4,5,47,77],[6,8,16,20,21,38,79,85,296,297,298,299],[0]),([0,1,2,3,4,5,8,160],[5,7,16,20,31,38,79,160,302],[0]),([0,1,2,3,4,5,47,81],[5,33,79,89,231],[0]),([0,1,2,3,4,5,50,81],[0,6,20,33,89],[0]),([0,2,3,4,5,8,51,77],[5,16,20,79,87,312],[0]),([0,2,3,4,5,8,51,78],[16,20,36,79,313],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,1,3,4,5,8,162],[0,20,31,79,300,314,315,316],[0]),([0,1,3,4,5,8,51,162],[20,21,31,315],[0]),([0,1,3,4,5,8,51,166],[20,31,79],[0]),([0,1,2,4,5,8,51,79],[16,30,36,79,85],[0]),([0,1,2,3,4,5,51,81],[20,33,89,294,318],[0]),([0,1,2,3,4,5,51,82],[5,20,30,31,33,294,319],[0]),([0,1,2,3,4,5,51,73],[5,30,317,320,321],[0]),([0,1,2,3,4,5,8,119],[0,21,91,92],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([0,1,2,3,4,5,167],[0,5,21,30,32,33,34,35,322],[0]),([0,1,2,3,4,5,8,167],[0,20,21],[0]),([0,1,2,3,4,5,51,167],[5,16,30],[0]),([0,2,3,4,5,8,52,77],[5,16,85],[0]),([0,1,2,3,4,5,52,81],[5,30,31,33,38,89,294],[0]),([0,1,2,3,4,5,52,82],[5,20,33,38],[0]),([0,1,2,3,4,5,8,178],[5,91,92],[0]),([0,1,2,3,4,8,30,77],[60,61,67,91],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([0,1,2,3,4,5,77,79],[5,6,10,20,30,31,85,87,330,331],[0]),([0,1,2,3,4,5,8,158],[5,6,16,30,31,91,92,312],[0]),([0,1,2,3,4,8,77,159],[20,92,332,333],[0]),([0,1,2,3,4,5,8,168],[16,20,21,30,31,79,313],[0]),([0,1,2,4,29,79],[10,30,31,34,36,48,87,294,331,341,342],[0]),([0,1,2,3,4,30,81],[7,30,31,34,60,64,65,67,68,72,161,294,344,345,346,347],[0]),([0,1,2,3,4,30,82],[30,31,34,60,61,67,68,72,277,294,348],[0]),([0,1,2,3,4,5,88],[0,5,16,20,21,30,32,33,34,35,351,352],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([0,1,2,3,4,5,8,120],[5,7,20,30,36],[0]),([0,1,2,3,4,5,163],[0,5,20,21,30,31,32,33,34,35,89],[0]),([0,1,2,3,5,51,144],[0,6,21,33,115,360,361,362,363,364],[0]),([0,1,2,3,4,5,181],[0,5,7,20,21,30,32,33,34,35,311,365,366,367],[0]),([0,1,2,3,4,5,51,181],[21,365,366],[0]),([0,1,2,3,4,5,182],[0,5,8,20,21,30,31,32,34,35,116,368,373,374,375,376],[0]),([0,1,2,3,29,144],[50,53,59,109,242,359,361,364,387],[0]),([0,1,2,3,4,183],[10,34,50,109,238,273,388,389,390],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([0,1,2,3,4,29,183],[30,34,35,49,50,51,52,53,109,238],[0]),([0,1,2,3,30,144],[62,64,68,161,258,277,359,361,363,364,392],[0]),([0,1,2,3,4,186],[7,35,62,64,72,161,239,393,394,395,396],[0]),([0,1,2,3,4,5,10,87],[20,21,36,100],[0]),([0,1,2,3,4,5,187],[0,5,10,16,20,21,30,32,33,34,35,243,407,408,409],[0]),([0,1,2,3,4,5,8,51],[5,16,20,30,31,87],[0]),([0,1,3,4,5,10,162],[0,6,20,31,79,314,316,339,410,411],[0]),([0,1,3,4,5,10,51,162],[20,21,314,411],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([0,1,2,3,4,5,189],[0,5,16,20,21,30,32,33,34,35,412,413],[0]),([0,1,2,3,4,5,51,189],[21,413],[0]),([0,1,2,4,29,84],[10,30,31,34,48,50,96,405,420,421],[0]),([0,1,2,3,4,8,30],[30,31,34,60,61,64,65,67,68,72,87,92],[0]),([1,2,3,4,5,11,46],[5,6,10,16,21,54,79,259],[0]),([0,2,3,4,5,47,55],[0,6,17,20,21,38,79,428],[0]),([0,1,2,3,4,5,11,160],[0,31,160,259,302],[0]),([0,1,2,3,4,5,47,59],[5,24,33,115,429],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([0,1,2,3,5,11,161],[5,8,17,33,36,54,79,196,430,431,432,433,434,435],[0]),([0,1,2,3,4,5,50,59],[6,20,24,33],[0]),([0,1,2,3,4,5,193],[5,7,16,20,21,30,32,33,34,35,438,439],[0]),([0,1,2,3,4,5,51,193],[0],[0]),([1,2,3,4,5,11,70],[16,20,21,33,115,440,441,442],[0]),([0,1,2,3,4,5,195],[5,8,16,20,21,30,31,32,34,35,116,444,445],[0]),([0,1,2,3,4,29,196],[10,27,30,34,35,48,49,50,51,52,53,109],[0]),([0,1,2,3,5,198],[0,33,79,437,473,476,477,478,479],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([0,1,2,4,12,29,48],[36,38,48,106,107,109,246,492,493,494,495,496,497,498],[0]),([0,1,2,3,5,48,90],[0,31,33,115,507,508,509,510,511,512,513,514],[0]),([0,1,2,3,4,5,200],[0,5,16,20,21,30,32,33,34,35,101,243,259,516,517,518,519],[0]),([0,1,2,4,12,29,50],[36,38,48,106,107,109,246,307,309,495,496,497,520,521],[0]),([0,1,2,3,5,50,90],[0,31,33,115,507,508,509,510,512,513,514,522],[0]),([0,1,2,3,4,5,88,131],[0,5,20,31,79,243,351,352,530],[0]),([0,1,2,4,12,29,88],[30,31,36,38,106,109,246,351,352,495,496,497,501,529],[0]),([0,1,2,3,5,88,90],[0,31,33,36,115,244,507,508,509,510,512,513,514,531,532],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Block7_15 : List NodeSpec := [([0,1,2,4,12,29,89],[30,31,36,38,106,109,137,246,495,496,497,533,535,536,537],[0]),([0,1,2,3,5,89,90],[0,31,33,36,115,244,508,509,510,512,513,514,539,540],[0]),([0,1,2,12,29,90],[36,109,196,496,497,512,514,541,542],[0]),([0,1,2,3,5,14,15,47],[0,33,115,305],[0]),([0,1,2,3,5,14,15,50],[0,310,560],[0]),([0,1,2,3,5,15,134],[0,7,32,33,59,560,561,562],[0]),([0,1,2,3,5,15,163],[0,32,33,59,89,259,294,560,562],[0]),([0,1,3,4,5,47,163],[0,20,33,79,318,568,569,571],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_15 = true := by decide +kernel
def v0Block7_16 : List NodeSpec := [([0,1,3,4,5,14,47,163],[0,21,33,231],[0]),([0,1,3,4,5,14,47,190],[0,33,79],[0]),([0,1,2,3,4,5,14,160],[0,31,314,572],[0]),([0,1,2,3,4,5,47,122],[20,21,33,115,304,305],[0]),([0,1,2,3,4,5,210],[0,5,20,21,30,31,32,33,34,35,573,574],[0]),([0,1,2,3,4,5,14,210],[5,32,33],[0]),([0,1,2,3,4,5,47,210],[0,20,21,303,566,573],[0]),([0,1,2,4,5,14,207],[20,21,31,38,152,247,259,575,576,577,578],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_16 = true := by decide +kernel
def v0Block7_17 : List NodeSpec := [([0,1,2,3,4,5,215],[0,5,20,21,30,31,32,33,34,35,259,567,579,580,581],[0]),([0,1,2,3,4,5,14,215],[21,259,579],[0]),([0,1,3,4,5,49,163],[0,20,33,79,152,259,318,339,571,583,584],[0]),([0,1,3,4,5,14,49,163],[0,21,259,318],[0]),([0,1,2,3,4,5,218],[0,5,21,30,31,32,33,34,35,259,589,590],[0]),([0,1,2,3,4,5,14,218],[21,259],[0]),([0,1,2,3,4,5,14,212],[20],[0]),([0,1,2,3,4,5,71,163],[5,20,21,79,231,318],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_17 = true := by decide +kernel
def v0Block7_18 : List NodeSpec := [([0,1,2,3,4,5,14,219],[0,6,20,21,79],[0]),([0,1,2,3,4,5,211],[0,5,20,21,30,31,32,33,34,35,38,79,231],[0]),([0,1,2,3,4,5,134,163],[5,20,21,79,152,215,318],[0]),([0,1,2,3,4,5,134,190],[20,21,215],[0]),([0,1,2,3,4,5,14,211],[0,5,21,32,33,79],[0]),([0,1,2,3,4,5,136,163],[0,5,20,59,79,240,294,318],[0]),([0,1,2,3,4,5,76,163],[0,5,20,79,318],[0]),([0,1,2,3,5,15,22,47],[21,32,33,115,152,560,594],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_18 = true := by decide +kernel
def v0Block7_19 : List NodeSpec := [([0,1,2,3,4,5,15,160],[31,32,33,115,302,572],[0]),([0,1,2,3,4,5,47,209],[33,303,304,305,593,596],[0]),([0,1,2,3,4,5,47,191],[115,597],[0]),([0,1,2,4,5,15,207],[20,21,31,38,152,247,259,560,575,576,577,578,594,599],[0]),([0,1,2,3,5,15,22,50],[6,21,32,33,560],[0]),([0,1,2,3,5,15,95],[0,32,33,368,560,562,606,607,608],[0]),([0,1,2,3,4,5,221],[5,16,20,21,30,31,32,33,34,35,38,79,115,610,611],[0]),([0,1,2,3,5,15,117],[0,32,33,152,560,562,616,617,618],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_19 = true := by decide +kernel
def v0Block7_20 : List NodeSpec := [([0,1,2,3,4,5,18,46],[10,16,30,621],[0]),([0,1,2,3,4,30,46],[10,30,31,34,36,38,54,60,61,64,65,67,68,72,621],[0]),([0,1,2,4,29,160],[31,34,51,109,160,302,572,624,625,626],[0]),([0,1,2,3,29,161],[51,53,59,196,242,433,435,572,623,627],[0]),([0,1,2,3,30,161],[54,60,68,258,433,434,435,572,628,629],[0]),([0,1,2,3,4,30,161],[30,31,34,38,60,61,64,65,67,68,72,161,433,434,435,572,628,629],[0]),([0,1,2,3,4,5,162],[0,5,16,20,21,30,32,33,34,35,302],[0]),([0,1,2,3,5,95,161],[8,33,303,368,430,431,433,434,435,572,607,608,632],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_20 = true := by decide +kernel
def v0Block7_21 : List NodeSpec := [([0,1,2,3,4,5,95],[0,5,16,20,21,30,31,32,34,35,607,633,634],[0]),([0,1,2,3,4,30,157],[10,30,31,34,60,61,64,65,67,68,72,258],[0]),([0,1,2,4,29,207],[31,34,49,50,109,492,493,577,578,640,641],[0]),([0,1,2,3,4,201],[34,49,50,502,504,505,515,642,643],[0]),([0,1,2,3,4,29,201],[30,34,35,48,49,50,52,53,109,515],[0]),([0,1,2,4,30,207],[31,35,64,67,492,493,577,578,645,646],[0]),([0,1,2,3,4,226],[35,64,67,72,498,647,648,649,650,651],[0]),([0,1,2,4,207,214],[31,247,577,578,652,653,654,655,656],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_21 = true := by decide +kernel
def v0Block7_22 : List NodeSpec := [([0,1,2,4,206,207],[31,38,49,50,247,273,577,578,657,658,659],[0]),([0,1,2,3,4,30,151],[10,30,31,34,60,61,64,65,68,72,137],[0]),([0,1,2,3,5,227],[0,6,7,33,59,671],[0]),([0,1,2,3,4,29,208],[30,34,35,48,49,50,51,52,53,109,310],[0]),([0,1,2,3,4,5,175],[5,8,10,16,20,21,30,31,32,33,34,35],[0]),([0,1,2,3,4,5,68,162],[0,6,7,16,21,79,314],[0]),([0,1,2,3,4,5,51,175],[0,7,20,21,79,259],[0]),([0,1,2,3,4,5,176],[0,5,7,20,21,30,31,32,33,34,35],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_22 = true := by decide +kernel
def v0Block7_23 : List NodeSpec := [([0,1,2,3,4,5,129,162],[0,6,16,21,79,314],[0]),([0,1,2,3,4,5,129,166],[0,21],[0]),([0,1,2,3,4,5,51,176],[5,16,20,21,30,31,79],[0]),([0,1,2,3,4,5,130,162],[0,16,20,31,79,314,572,708],[0]),([0,1,2,3,4,5,75,162],[0,16,20,79,314],[0]),([0,1,2,3,4,5,51,75],[0,6,16,20,21],[0]),([0,1,2,3,4,5,51,169],[0,5,16,20,30,31],[0]),([0,1,2,3,4,5,179],[0,5,7,20,21,30,31,32,33,34,35,85,713,714],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_23 = true := by decide +kernel
def v0Block7_24 : List NodeSpec := [([0,1,2,3,4,5,229],[0,5,8,10,16,21,30,31,32,33,34,35,38,715],[0]),([0,1,2,3,4,5,194],[5,16,20,21,30,31,32,33,34,35,725,726,727,728],[0]),([0,1,2,3,4,5,95,135],[0,8,16,20,33,368,607,633,738],[0]),([0,1,2,3,4,5,230],[0,5,16,21,30,31,32,33,34,35,755,756,757],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_24 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14 ++ v0Block7_15 ++ v0Block7_16 ++ v0Block7_17 ++ v0Block7_18 ++ v0Block7_19 ++ v0Block7_20 ++ v0Block7_21 ++ v0Block7_22 ++ v0Block7_23 ++ v0Block7_24
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩,v0Test7_15⟩,v0Test7_16⟩,v0Test7_17⟩,v0Test7_18⟩,v0Test7_19⟩,v0Test7_20⟩,v0Test7_21⟩,v0Test7_22⟩,v0Test7_23⟩,v0Test7_24⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10],[0]),([0,1,2,3,4,5,6,11],[0,5,6,7,8,10,16,17,18,19,20,21,22,23,24,25,26,27,28,29],[0]),([0,1,2,3,4,5,16],[0,5,6,8,10,16,20,21,30,31,32,33,34,35,37,38,39,40,41,42],[0]),([0,1,2,3,4,5,25],[5,6,8,16,18,20,21,30,31,32,33,34,35,36,43,44,45,46,47,54],[0]),([0,1,2,3,4,6,29],[10,23,29,30,31,35,48,50,51,52,55,56,59],[0]),([0,1,2,3,4,6,30],[7,23,28,29,30,31,34,38,54,55,60,61,62,63,64,65,72],[0]),([0,1,2,3,4,5,31],[5,6,7,16,20,21,23,30,31,32,33,34,35,55,57,73,74],[0]),([0,1,2,3,4,5,34],[5,8,16,20,21,25,30,31,32,33,34,35,55,69,70,71],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([0,2,3,4,5,7,16],[0,5,7,8,10,16,20,35,84],[0]),([0,1,2,3,4,5,7,8],[0,5,6,7,8,10,16,20,21,79,84,85,86,87,88,89,90,91,92,93],[0]),([0,1,2,3,4,5,7,10],[0,5,6,7,8,10,16,20,21,84,86,88,90,93,94,95,96,97,98,99],[0]),([1,2,3,4,5,7,12],[0,5,30,38,88,100,101,102,103,104,105],[0]),([1,2,3,4,5,7,13],[0,5,7,16,30,88,103,110,111,112,113,114],[0]),([0,2,3,4,5,7,53],[5,8,16,20,32,90,103,116,117,118,119],[0]),([0,2,3,4,5,7,54],[5,6,8,16,32,90,103,115,120,121,122,123],[0]),([0,1,2,3,4,5,7,19],[0,5,6,7,16,20,21,30,31,84,86,88,90,93,103,124,125,126,127,128,129],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([0,1,2,3,4,5,7,20],[0,5,7,16,20,21,30,31,38,79,84,86,88,90,93,103,127,132,133,134,135,136,137],[0]),([0,1,2,3,4,5,7,21],[0,5,6,8,16,20,21,32,33,84,86,88,90,93,103,115,127,138,139,140,141,142,143],[0]),([0,1,2,3,4,5,7,22],[0,5,8,16,20,21,32,33,79,84,86,88,90,93,103,115,127,147,148,149,150,151,152],[0]),([0,1,2,3,4,5,26],[0,5,7,20,21,30,31,32,33,34,35,79,86,115,153,154,155,156,157,158],[0]),([0,1,2,3,4,5,7,26],[0,5,7,8,20,21,84,86,88,90,93,115,153,154,155,156,157],[0]),([0,1,2,3,4,5,27],[0,7,20,30,31,32,33,34,35,79,86,176,177,178,179,180,181],[0]),([0,1,2,3,4,5,7,28],[0,5,6,7,8,20,21,84,86,88,90,93,115,182,183,184,185,186,187],[0]),([0,1,2,3,4,7,29],[7,10,30,31,35,49,50,51,52,59,84,88,103,109,190],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,2,3,4,7,30],[7,30,31,34,38,60,64,65,67,72,84,88,93,103,127,161,197],[0]),([0,1,2,3,4,5,32],[0,20,21,31,32,33,34,35,88,103,203,204,205,206],[0]),([0,1,2,3,4,5,33],[0,5,7,20,21,30,31,32,33,34,35,88,103,211,212,213,214],[0]),([0,1,2,3,4,5,35],[0,20,21,30,31,33,34,35,90,103,215,216,217,218],[0]),([0,1,2,3,4,5,36],[0,5,8,20,21,30,31,32,33,34,35,90,103,115,223,224,225,226],[0]),([0,1,2,3,4,7,37],[0,7,20,35,84,93,115,163,167,168,185,227],[0]),([0,1,2,3,4,7,38],[0,7,20,31,34,59,84,93,115,170,174,175,228],[0]),([0,2,3,4,5,16,17],[0,5,6,7,8,10,16,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,2,3,4,5,9,16],[0,5,6,7,8,10,16,20,21,37,39,40,41,229,230,231,232,238,239],[0]),([0,1,2,3,4,5,11,16],[0,5,6,7,8,10,16,17,20,21,22,24,26,27,37,39,40,41,79],[0]),([1,2,3,4,5,12,16],[0,5,8,10,16,30,36,37,38,42,100,101,240],[0]),([0,1,2,3,4,5,12,16],[0,5,6,7,8,10,16,20,30,31,37,39,40,41,42,100,231,243,244,245,246],[0]),([1,2,3,4,5,13,16],[5,7,8,10,16,30,37,38,42,110,111],[0]),([0,1,2,3,4,5,7],[0,5,21,30,31,32,33,34,35,84,86,88,90,93],[0]),([0,1,2,3,4,5,16,19],[0,5,6,7,8,16,20,21,30,31,37,38,39,40,41,124,125,126,128,129,247],[0]),([0,1,2,3,4,5,16,20],[0,5,6,7,8,16,20,21,30,31,37,38,39,40,41,79,132,133,134,135,136,137,247],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,16,23],[0,5,8,10,16,20,21,31,34,35,36,37,39,40,41,59,79,240,248,249,250,251,252],[0]),([0,1,2,3,4,5,16,24],[0,5,6,8,10,16,20,21,31,34,35,36,37,39,40,41,59,240,253,254,255],[0]),([0,1,2,3,4,5,41],[6,8,10,16,20,30,31,32,33,34,35,38,79,256],[0]),([0,1,2,3,4,5,16,63],[0,5,6,8,10,16,20,21,37,38,39,40,41,257],[0]),([0,1,2,3,4,5,62],[0,5,6,8,10,16,17,20,21,30,31,32,33,34,35,38,54,79,231,259],[0]),([0,1,2,3,4,5,16,62],[0,5,6,8,10,16,17,20,21,37,38,39,40,41],[0]),([0,1,2,3,4,16,29],[7,10,30,31,35,37,38,41,42,48,49,50,51,52,59,242],[0]),([0,1,2,3,4,16,30],[7,10,30,31,34,37,38,40,42,54,60,61,64,65,67,72,247,258],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,16,30],[0,5,6,7,8,10,16,20,30,31,34,35,37,38,39,40,41,42,54,59,60,61,64,65,67,72,258],[0]),([0,1,2,3,4,5,64],[0,5,7,8,16,20,21,30,31,32,33,34,35,37,38,42,262],[0]),([0,1,2,3,4,5,65],[8,16,20,21,31,32,33,34,35,37,42,263],[0]),([0,1,2,3,4,5,66],[0,5,8,16,20,21,30,31,32,33,34,35,39,42,59,231,247,264],[0]),([0,1,2,3,4,5,67],[16,20,21,30,31,33,34,35,38,39,42,59,265],[0]),([0,1,2,3,4,5,8,17],[0,5,6,7,8,10,16,20,21,85,87,89,91,92,266,267,268,269],[0]),([0,2,3,4,5,17,53],[5,6,8,16,20,32,36,115,116,127,196,267,270,271,272],[0]),([0,1,2,3,4,5,17,22],[0,5,6,8,16,20,21,32,33,36,127,147,148,149,150,151,152,196,266,267,268,269],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,139],[0,5,6,7,21,30,31,32,33,34,35,36,54,115,240,270],[0]),([0,1,2,3,4,17,29],[7,10,30,31,35,50,51,52,59,109,196,266,269,270,271,273],[0]),([0,1,2,3,4,17,30],[7,30,31,34,54,60,62,64,65,72,127,161,240,266,268,270,271],[0]),([0,1,2,3,4,5,140],[0,5,6,7,21,30,31,32,33,34,35,127,266,271],[0]),([0,1,2,3,5,141],[0,5,6,7,8,33,36,59,115,240],[0]),([0,1,2,3,4,5,141],[0,5,6,7,8,21,30,31,32,33,34,35,36,59,115,127,267,271],[0]),([0,1,3,4,5,8,9],[0,6,7,8,10,16,21,278,279,280,281,282],[0]),([0,1,3,4,5,8,11],[0,7,8,10,16,21,27,35,92,288,289,290,291,292],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,2,3,4,5,8,11],[0,7,8,10,16,17,21,22,24,26,27,79,85,87,89,91,92,259,288,289,290,291],[0]),([0,1,2,3,4,5,8,12],[0,8,10,16,21,30,31,38,85,87,89,91,92,100,137,243,244,245,246,293,294,295],[0]),([0,1,2,3,4,5,8,47],[0,5,6,8,16,20,21,36,54,79,85,87,89,91,92,160,300,301,302,303,304,305],[0]),([0,1,2,3,4,5,8,50],[0,5,6,8,16,20,21,36,54,79,85,87,89,91,92,160,306,307,308,309,310],[0]),([0,1,2,3,4,5,8,51],[0,5,7,16,20,21,30,31,79,85,87,89,91,92,294,311,317,320,321],[0]),([0,1,2,3,4,5,8,52],[0,5,6,7,16,20,21,30,31,38,85,87,89,91,92,294,323,324,325,326],[0]),([0,1,2,3,4,5,77],[0,5,8,16,20,21,30,31,32,33,34,35,38,85,296,299,312,327,328,329],[0]),([0,1,2,3,4,5,8,77],[0,5,8,10,16,20,21,79,85,87,89,91,92,296,299,312,327,328],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,2,3,4,5,8,78],[0,5,6,8,10,16,20,21,36,54,85,87,89,91,92,313,334,335,336,337],[0]),([0,1,2,3,4,5,8,20],[0,6,16,21,30,31,38,79,85,87,89,91,92,132,134,135,136,137,294,338,339],[0]),([0,1,2,3,4,5,11],[0,5,17,20,21,22,24,27,30,31,32,33,34,35],[0]),([0,1,2,3,4,8,29],[7,10,30,31,35,38,48,50,51,52,59,87,92,160,294,340],[0]),([0,1,2,3,4,8,30],[7,30,31,34,38,54,60,61,64,65,72,87,91,92,294,343],[0]),([0,1,2,3,4,5,79],[0,5,7,16,20,21,30,31,32,33,34,35,36,87,294,330,331,349,350],[0]),([0,1,2,3,4,5,8,79],[0,7,10,16,21,30,36,79,85,87,89,91,92,294,330,331,349,350],[0]),([0,1,2,3,4,5,80],[5,7,16,20,31,32,33,34,35,79,87,294,353,354,355,356],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,3,4,5,81],[0,5,8,16,20,21,30,31,32,33,34,35,89,294,318,345,346,347],[0]),([0,1,2,3,4,5,82],[5,16,20,30,31,33,34,35,79,89,115,294,319,348,357,358],[0]),([0,1,2,3,4,5,9,51],[0,5,6,7,16,20,21,30,31,127,229,230,232,238,239,311,317,320,321,359],[0]),([0,1,2,3,4,5,9,53],[0,5,6,8,16,20,21,32,33,36,116,229,230,232,238,239,359,368,369,370,371,372],[0]),([0,1,2,3,4,5,142],[0,5,7,20,21,30,31,32,33,34,35,38,115,229,377,378,379,380,381],[0]),([0,1,3,4,5,9,22],[8,16,21,32,148,232,359,382,383,384,385],[0]),([0,1,2,3,4,9,29],[7,10,30,31,35,38,50,51,52,59,109,230,238,359,386],[0]),([0,1,2,3,4,9,30],[7,30,31,34,38,60,62,64,65,72,127,161,230,238,239,359,391],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,1,2,3,4,5,143],[0,5,6,7,20,21,30,31,32,33,34,35,230,359,397,398,399],[0]),([0,1,2,3,5,144],[0,6,8,21,33,115,232,361,363,364],[0]),([0,1,2,3,4,5,144],[0,5,8,20,21,30,31,32,33,34,35,232,359,361,363,364],[0]),([0,1,3,4,5,10,11],[0,6,7,8,10,21,400,401,402,403,404],[0]),([0,1,2,3,4,5,10,12],[0,8,10,16,21,30,31,38,94,96,97,98,99,100,137,243,244,245,246,405,406],[0]),([0,1,2,3,4,5,8],[0,5,16,20,21,30,31,32,33,34,35,85,87,89,92],[0]),([0,1,2,3,4,5,10,51],[0,5,6,7,16,20,21,30,31,94,96,97,98,99,311,317,320,321,339,405],[0]),([0,1,2,3,4,5,83],[5,8,16,20,21,30,31,32,33,34,35,38,94,414,415,416,417,418],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,3,4,10,29],[10,30,31,35,38,48,50,51,52,59,96,99,405,419],[0]),([0,1,2,3,4,10,30],[7,30,31,34,38,60,61,62,64,65,72,96,98,99,339,405,422],[0]),([0,1,2,3,4,5,84],[5,6,7,16,20,21,30,31,32,33,34,35,96,405,420,423,424],[0]),([0,1,2,3,4,5,85],[5,8,16,20,21,30,31,32,33,34,35,97,405,425,426,427],[0]),([0,1,2,3,4,5,11,47],[0,5,6,8,16,17,20,21,22,24,26,27,36,54,79,160,302,303,304,305],[0]),([0,1,2,3,4,5,11,50],[0,5,6,8,16,17,20,21,22,24,26,27,36,54,79,160,307,308,309,310,436],[0]),([0,1,2,3,4,5,11,51],[0,5,7,16,17,20,21,22,24,26,27,30,31,79,127,311,317,320,321,437],[0]),([0,1,2,3,4,5,11,52],[0,5,6,7,16,17,20,21,22,24,26,27,30,31,38,127,323,324,325,326,437],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,4,5,11,53],[0,5,8,16,17,20,21,22,24,26,27,32,33,36,79,115,116,368,369,371,372,437,443],[0]),([0,1,2,3,4,5,11,54],[0,5,6,8,16,17,20,21,22,24,26,27,32,33,36,115,120,231,437,446,447,448,449],[0]),([0,1,2,3,4,5,55],[0,5,7,17,20,21,30,31,32,33,34,35,38,115,231,259,428,450,451,452,453,454],[0]),([0,1,2,3,4,5,11,55],[0,5,7,8,16,17,21,22,24,26,27,79,115,259,428,450,451,452,453],[0]),([0,1,2,3,4,5,11,56],[0,5,6,7,8,17,20,21,22,24,26,27,115,455,456,457,458,459],[0]),([0,1,2,3,4,5,11,20],[0,6,16,17,21,22,24,26,27,30,31,38,79,127,132,134,135,136,137,437],[0]),([0,1,3,4,5,11,21],[6,8,16,21,24,32,115,139,437,460,461,462],[0]),([0,1,3,4,5,11,22],[8,16,21,24,32,115,148,432,437,463,464,465],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Block8_14 : List NodeSpec := [([0,1,2,3,4,5,11,22],[0,8,16,17,21,22,24,26,27,32,33,79,127,147,149,150,151,152,231,437,463,464,465],[0]),([0,1,2,3,4,11,29],[7,10,22,27,30,31,35,38,50,51,52,59,109,160,437,466],[0]),([0,1,2,3,4,11,30],[7,22,26,27,30,31,34,38,54,60,64,65,72,127,161,437,467],[0]),([0,1,2,3,4,5,57],[0,5,7,16,20,21,22,30,31,32,33,34,35,36,437,468,469,470,471],[0]),([0,1,2,3,4,5,58],[0,5,20,22,31,32,33,34,35,79,437,472,473,474,475],[0]),([0,1,2,3,4,5,59],[0,5,8,20,21,24,30,31,32,33,34,35,115,429,437,480,481,482],[0]),([0,1,2,3,4,5,60],[0,5,20,24,30,31,33,34,35,79,437,483,484,485,486],[0]),([0,1,2,4,5,12,13],[0,16,30,35,36,246,259,487,488,489,490,491],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_14 = true := by decide +kernel
def v0Block8_15 : List NodeSpec := [([0,1,2,3,4,5,12,48],[0,5,8,16,20,21,30,31,36,38,100,101,137,243,244,245,246,259,492,493,494,498,506,515],[0]),([0,1,2,3,4,5,12,50],[0,5,6,8,16,20,21,30,31,36,38,79,100,101,243,244,245,246,307,308,309,310,520,521],[0]),([0,1,2,3,4,5,87],[0,5,20,21,30,31,32,33,34,35,36,100,523,524,525,526,527],[0]),([0,1,2,3,4,5,88],[0,5,16,20,21,30,31,32,33,34,35,36,79,243,351,352,528,529,530],[0]),([0,1,2,3,4,5,12,88],[0,8,16,21,30,31,36,38,100,243,244,245,246,351,352,528,529,530],[0]),([0,1,2,3,4,5,12,89],[0,6,8,21,30,31,36,38,100,137,243,244,245,246,533,534,535,536,538],[0]),([0,1,2,4,12,29],[10,30,34,36,109,246,488,496],[0]),([0,1,2,3,5,90],[0,8,33,36,115,244,512,513,514],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_15 = true := by decide +kernel
def v0Block8_16 : List NodeSpec := [([0,1,2,3,5,12,90],[0,8,31,32,36,115,244,512,513,514],[0]),([0,1,2,3,4,5,13,48],[0,5,7,8,16,20,21,30,31,38,110,111,137,259,491,492,493,498,506,515,543,544,545],[0]),([0,1,2,3,4,5,13,50],[0,5,6,7,8,16,20,21,30,31,36,79,110,111,307,308,309,310,491,520,543,544,545],[0]),([0,1,2,3,4,5,92],[0,5,7,16,20,21,30,31,32,33,34,35,36,110,546,547,548,549,550],[0]),([0,1,2,3,4,5,93],[0,5,7,16,20,21,30,31,32,33,34,35,79,545,551,552,553,554,555],[0]),([0,1,2,3,5,14,15],[0,32,33,35,259,488,557,558,559,562,563,564],[0]),([0,1,2,3,4,5,14,47],[0,5,16,20,21,32,33,79,231,302,303,304,305,556,563,565,566,567,572],[0]),([0,1,2,3,4,5,14,48],[0,5,16,20,21,32,33,152,231,247,259,492,493,498,506,515,556,563,565,566,567],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_16 = true := by decide +kernel
def v0Block8_17 : List NodeSpec := [([0,1,2,3,4,5,14,49],[0,5,16,20,21,32,33,152,259,339,556,563,565,566,567,582,585,586,587,588],[0]),([0,1,2,3,4,5,14,50],[0,5,6,16,20,21,32,33,79,231,247,307,308,309,310,520,556,563,565,566,567],[0]),([0,1,2,3,4,5,14,71],[0,5,6,7,20,25,32,33,55,59,231,556,563,565,566,567],[0]),([0,1,2,3,4,5,134],[0,5,8,20,21,30,31,32,33,34,35,38,59,215,231,240,561,591],[0]),([0,1,2,3,4,5,14,134],[0,5,7,32,33,59,215,231,556,561,563,565,566,567,591],[0]),([0,1,2,3,4,5,163],[0,5,8,20,21,30,31,32,33,34,35,59,79,89,240,294,318],[0]),([0,1,2,3,4,5,14,163],[0,7,21,32,33,59,89,231,294,318,556,563,565,566,567],[0]),([0,1,2,3,4,5,14,190],[0,6,7,21,32,33,59,97,152,231,405,556,563,565,566,567],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_17 = true := by decide +kernel
def v0Block8_18 : List NodeSpec := [([0,1,2,3,4,5,15,47],[0,5,16,20,21,32,33,79,115,231,302,303,304,305,562,564,572,592,593,594,595],[0]),([0,1,2,3,4,5,15,48],[0,5,16,20,21,32,33,115,152,231,247,259,492,493,498,506,515,560,562,564,592,593,594,598],[0]),([0,1,2,3,4,5,15,49],[0,5,16,20,21,32,33,115,152,259,339,562,564,582,585,586,587,588,592,593,594,600],[0]),([0,1,2,3,4,5,15,50],[0,5,6,16,20,21,32,33,79,115,231,247,307,308,309,310,520,560,562,564,592,593,594,601],[0]),([0,1,2,3,5,15,53],[0,5,8,32,33,368,372,488,560,562,593,602,603,604,605],[0]),([0,1,2,3,4,5,138],[0,5,10,16,20,21,30,31,32,33,34,35,59,90,103,115,223,609],[0]),([0,1,2,3,5,15,22],[0,8,21,32,33,488,562,594,612,613,614,615],[0]),([0,1,2,3,4,5,173],[0,5,10,16,20,21,30,31,32,33,34,35,59,79,115,127,319,609,619,620],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_18 = true := by decide +kernel
def v0Block8_19 : List NodeSpec := [([0,1,2,3,4,5,42],[0,5,6,7,21,30,31,32,33,34,35,115,240,270],[0]),([0,1,2,3,4,5,46],[5,6,8,10,16,20,21,30,31,32,33,34,35,36],[0]),([0,1,2,3,4,5,22,47],[5,8,20,21,32,33,79,115,147,149,150,151,152,302,303,304,305,339,572,622],[0]),([0,1,2,3,4,5,50],[0,5,16,20,21,30,31,32,33,34,35,307,308,310],[0]),([0,1,2,3,4,29,47],[7,10,30,31,35,36,38,50,51,52,59,160,270,302,305,572,623],[0]),([0,1,2,3,4,30,47],[7,30,31,34,38,54,60,64,65,72,302,304,305,572,628],[0]),([0,1,2,3,4,5,160],[0,5,16,20,21,30,31,32,33,34,35,302,314,572,626,630,631],[0]),([0,1,2,3,5,161],[5,8,33,36,303,430,433,434,435],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_19 = true := by decide +kernel
def v0Block8_20 : List NodeSpec := [([0,1,2,3,4,5,161],[0,5,8,16,20,21,30,31,32,33,34,35,303,430,433,434,435,572],[0]),([0,1,2,3,4,5,157],[5,6,8,10,16,20,21,30,31,32,33,34,35],[0]),([0,1,2,3,4,5,192],[0,5,7,17,20,21,30,31,32,33,34,35,115],[0]),([0,1,3,4,5,20,48],[5,21,30,38,132,133,137,492,493,635,636,637,638],[0]),([0,1,2,3,4,29,48],[7,10,30,31,35,38,49,50,51,52,59,492,493,515,639],[0]),([0,1,2,3,4,30,48],[7,30,31,34,38,60,64,65,67,72,247,492,493,498,515,644],[0]),([0,1,2,4,5,207],[20,21,31,38,492,575,576,577,578],[0]),([0,1,2,3,4,5,207],[0,16,20,21,30,31,32,33,34,35,492,493,575,576,577,578],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_20 = true := by decide +kernel
def v0Block8_21 : List NodeSpec := [([0,1,2,3,4,5,199],[0,16,20,21,30,31,32,33,34,35,493,506,660,661,662,663],[0]),([0,1,2,3,4,5,124],[0,5,7,21,30,31,32,33,34,35,115,270],[0]),([0,1,2,3,4,5,151],[5,8,10,16,21,30,31,32,33,34,35,36],[0]),([0,1,2,3,4,29,49],[7,10,30,31,35,36,50,51,52,59,270,585,586,588,664],[0]),([0,1,2,3,4,30,49],[7,30,31,34,60,64,65,72,339,585,586,587,588,665],[0]),([0,1,2,3,4,5,170],[0,5,16,21,30,31,32,33,34,35,666,667],[0]),([0,1,2,3,4,5,216],[0,5,16,21,30,31,32,33,34,35,582,585,668,669,670],[0]),([0,1,2,3,4,5,45],[0,5,6,7,20,21,30,31,32,33,34,35,115],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_21 = true := by decide +kernel
def v0Block8_22 : List NodeSpec := [([0,1,2,3,4,5,43],[5,6,8,10,16,20,21,30,31,32,33,34,35,54],[0]),([0,1,3,4,5,19,50],[5,6,21,30,124,125,307,520,672,673,674],[0]),([0,1,3,4,5,20,50],[5,6,21,30,38,132,133,137,307,520,675,676,677,678],[0]),([0,1,2,3,4,5,20,50],[5,6,20,21,30,31,79,132,134,135,136,137,307,308,309,310,520,675,676,677],[0]),([0,1,2,3,4,5,22,50],[5,6,8,20,21,32,33,79,147,149,150,151,152,307,308,309,310,520,679],[0]),([0,1,2,3,4,29,50],[7,10,30,31,35,38,49,50,51,52,59,160,273,307,310,520,680],[0]),([0,1,2,3,4,30,50],[7,30,31,34,38,54,60,62,64,65,67,72,247,307,309,310,520,681],[0]),([0,1,2,3,4,5,164],[0,5,6,16,20,21,30,31,32,33,34,35,307,520,682,683,684,685,686],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_22 = true := by decide +kernel
def v0Block8_23 : List NodeSpec := [([0,1,2,3,4,5,109],[0,16,20,31,32,33,34,35,79,132,687,688,689,690,691,692],[0]),([0,1,2,3,4,5,165],[0,5,8,16,20,21,30,31,32,33,34,35,308,520,693,694,695,696,697],[0]),([0,1,2,3,4,5,96],[0,8,16,20,30,31,33,34,35,368,698,699,700,701,702,703],[0]),([0,1,2,3,4,5,68],[5,10,16,20,21,23,30,31,32,33,34,35,55,704],[0]),([0,1,2,3,4,5,51,68],[0,5,7,20,23,30,31,55,231,259,311,317,320,321,704],[0]),([0,1,2,3,4,5,129],[0,5,7,20,21,30,31,32,33,34,35,36,115,240,705,706],[0]),([0,1,2,3,4,5,51,129],[0,5,7,16,20,30,31,231,311,317,320,321,705,706],[0]),([0,1,2,3,4,5,162],[0,5,16,20,21,30,31,32,33,34,35,79,302,314,572,707,708],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_23 = true := by decide +kernel
def v0Block8_24 : List NodeSpec := [([0,1,2,3,4,5,51,162],[5,7,20,21,30,31,231,302,311,314,317,320,321,572,707],[0]),([0,1,2,3,4,5,51,166],[5,6,7,20,21,30,231,259,311,317,320,321,666,667,709,710,711,712],[0]),([0,1,2,3,4,5,133],[0,5,6,21,30,31,32,33,34,35,88,103,240],[0]),([0,1,2,3,4,5,152],[5,8,10,16,20,21,30,31,32,33,34,35,37,38,42],[0]),([0,1,2,4,5,20,52],[6,20,21,30,31,132,323,488,716,717,718],[0]),([0,1,2,3,4,5,177],[0,5,6,16,20,21,30,31,32,33,34,35,323,719,720,721,722,723],[0]),([0,1,2,3,4,5,70],[5,10,16,20,21,25,30,31,32,34,35,55,59,724],[0]),([0,1,2,3,4,5,94],[0,5,8,20,21,30,31,32,34,35,729,730,731,732,733,734],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_24 = true := by decide +kernel
def v0Block8_25 : List NodeSpec := [([0,1,2,3,5,21,53],[5,6,8,32,33,138,140,368,372,488,735,736,737],[0]),([0,1,2,3,4,5,95],[0,5,8,16,20,21,30,31,32,34,35,79,368,607,608,632,633,634,738],[0]),([0,1,2,3,4,5,53,95],[5,8,20,21,32,33,38,368,369,371,372,607,608,632,633,634,738],[0]),([0,1,2,3,4,5,53,97],[5,6,8,20,21,32,33,38,368,369,371,372,739,740,741,742,743,744],[0]),([0,1,2,3,4,5,98],[0,5,8,21,30,31,32,33,34,35,745,746,747,748,749],[0]),([0,1,2,3,4,5,99],[5,16,20,21,30,31,32,33,34,35,750,751,752,753,754],[0]),([0,1,2,3,4,5,100],[0,5,6,8,16,20,21,30,31,32,33,34,35,446,758,759,760,761,762],[0]),([0,1,2,3,4,5,101],[5,16,20,21,30,31,32,33,34,35,763,764,765,766,767],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_25 = true := by decide +kernel
def v0Block8_26 : List NodeSpec := [([0,1,2,3,4,5,102],[0,5,20,21,30,31,32,33,34,35,768,769,770,771,772],[0]),([0,1,2,3,4,5,103],[0,6,16,20,21,30,31,32,33,34,35,124,773,774,775,776,777],[0]),([0,1,2,3,4,5,106],[0,5,20,21,30,32,33,34,35,137,778,779,780,781,782,783],[0]),([0,1,2,3,4,5,107],[5,16,20,21,30,32,33,34,35,137,784,785,786,787,788,789],[0]),([0,1,2,3,4,5,108],[0,16,20,21,30,32,33,34,35,132,137,790,791,792,793,794,795],[0]),([0,1,2,3,4,5,110],[5,6,8,16,20,21,30,31,32,33,34,35,796,797,798,799,800],[0]),([0,1,2,3,4,5,111],[0,5,8,20,21,30,31,32,33,34,35,801,802,803,804,805],[0]),([0,1,2,3,4,5,112],[0,16,20,21,30,31,32,33,34,35,138,806,807,808,809,810],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_26 = true := by decide +kernel
def v0Block8_27 : List NodeSpec := [([0,1,2,3,4,5,115],[0,5,8,20,21,30,31,32,34,35,152,811,812,813,814,815,816],[0]),([0,1,2,3,4,5,116],[5,16,20,21,30,31,32,33,34,35,152,817,818,819,820,821,822],[0]),([0,1,2,3,4,5,117],[0,8,16,20,21,30,31,32,34,35,147,152,616,617,618,823,824,825],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_27 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13 ++ v0Block8_14 ++ v0Block8_15 ++ v0Block8_16 ++ v0Block8_17 ++ v0Block8_18 ++ v0Block8_19 ++ v0Block8_20 ++ v0Block8_21 ++ v0Block8_22 ++ v0Block8_23 ++ v0Block8_24 ++ v0Block8_25 ++ v0Block8_26 ++ v0Block8_27
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩,v0Test8_14⟩,v0Test8_15⟩,v0Test8_16⟩,v0Test8_17⟩,v0Test8_18⟩,v0Test8_19⟩,v0Test8_20⟩,v0Test8_21⟩,v0Test8_22⟩,v0Test8_23⟩,v0Test8_24⟩,v0Test8_25⟩,v0Test8_26⟩,v0Test8_27⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6],[5,6,8,16,21,23,25,28,29,30,32,34,35,36,55],[0]),([0,1,2,3,4,5,7],[0,5,7,20,21,30,32,34,35,84,88,90,93,103,115],[0]),([0,1,2,3,4,5,16],[5,8,10,16,20,21,30,32,34,35,38,231],[0]),([0,1,2,3,4,5,17],[0,5,6,7,21,30,32,34,35,36,115,240,270],[0]),([0,1,2,3,4,5,8],[5,8,16,21,30,32,34,35,87,89,91,92,294],[0]),([0,1,2,3,4,5,9],[0,5,6,7,21,30,32,34,35,115,230,232,238,239,359],[0]),([0,1,2,3,4,5,10],[5,6,8,16,21,30,32,34,35,96,97,98,99,405],[0]),([0,1,2,3,4,5,11],[0,5,7,21,22,24,26,27,30,32,34,35,115,437],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,12],[0,5,21,30,32,34,35,36,244,245,246,488],[0]),([0,1,2,3,4,5,13],[5,7,16,21,30,32,34,35,36,488,491,543,544],[0]),([0,1,2,3,4,5,14],[0,5,8,21,30,32,34,35,488,556,563,565],[0]),([0,1,2,3,4,5,15],[5,16,21,30,32,33,34,35,115,488,562,564,592],[0]),([0,1,2,3,4,5,47],[5,21,30,32,34,35,36,302,303,304,305,572],[0]),([0,1,2,3,4,5,48],[5,20,21,30,32,34,35,492,493,498,506,515],[0]),([0,1,2,3,4,5,49],[5,21,30,32,34,35,36,582,585,586,587,588],[0]),([0,1,2,3,4,5,50],[5,6,20,21,30,32,34,35,307,308,309,310,520],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,2,3,4,5,51],[5,20,21,30,32,34,35,317,320,321,488],[0]),([0,1,2,3,4,5,52],[5,6,21,30,32,34,35,324,325,326,488],[0]),([0,1,2,3,4,5,53],[5,8,20,21,30,32,34,35,369,371,372,488],[0]),([0,1,2,3,4,5,54],[5,6,8,21,30,32,34,35,447,448,449,488],[0]),([0,1,2,3,4,5,19],[5,6,21,30,32,34,35,126,128,129,488],[0]),([0,1,2,3,4,5,20],[5,21,30,31,32,34,35,36,134,135,136,137,488],[0]),([0,1,2,3,4,5,21],[5,6,8,21,30,32,34,35,141,142,143,488],[0]),([0,1,2,3,4,5,22],[5,8,21,30,32,33,34,35,149,150,151,152,488],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,29],[30,35,52,488],[0]),([0,1,2,3,4,30],[30,34,35,65,488],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_3 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1 ++ v0Block9_2 ++ v0Block9_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨v0Test9_0,v0Test9_1⟩,v0Test9_2⟩,v0Test9_3⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5],[30,32,34,35,488],[0])]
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
lemma v0Bound : Lower v0R v0G 11 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,3,35)]) (by decide +kernel) v0Bucket10Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) := (18368754515633171584 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [3,5]⟩, ⟨.and, [6,7]⟩, ⟨.and, [2,8]⟩, ⟨.or, [2,8]⟩, ⟨.and, [1,10]⟩, ⟨.and, [3,10]⟩, ⟨.or, [0,12]⟩, ⟨.or, [4,11]⟩, ⟨.and, [13,14]⟩, ⟨.or, [9,15]⟩], 16⟩
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 11 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  exact cnt.trans (List.countP_le_length.trans sz)
end GraphWideHeader
end PEqualNP.Outside.V_meta_78428__k11_aux
theorem PEqualNP.Outside.V_meta_78428__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368754515633171584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368754515633171584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_78428__k11_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_78428__k11_aux.GraphWideHeader.lower⟩
