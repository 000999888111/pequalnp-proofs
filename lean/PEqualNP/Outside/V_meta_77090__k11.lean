import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77090__k11_aux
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
def v1R : List Nat := varsOf 51
def v1G : Nat := 0xffff8888eeee0000ffff8888eeee0000ffff8888eeee0000ffff8888eeee0000
def v1Pos : List Nat := [17,18,17,48,35,19,48,19,35,35,18,17]
def v1Neg : List Nat := [16,16,1,16,3,3,32,16,34,33,3,0]
def v1Mask : Nat := fullMask 12
def v1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2997,1588),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1970,1328),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3311,139),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,856,832)]
def v1Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(0,0,2),(1,0,2),(2,0,2),(3,0,2),(1,3,6),(2,3,6),(1,1,7),(2,1,7),(0,1,8),(3,1,8)]
def v1W : BT Decor := buildWiresBT 5 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(1,5)],[(0,1)],[(0,5)],[(1,5),(0,1)],[(1,5),(0,5)]]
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
def v1Block3_0 : List NodeSpec := [([2,3,4,5],[],[0]),([0,1,2,11],[],[0]),([0,1,2,12],[],[0]),([0,2,3,13],[],[0]),([0,2,3,14],[],[0]),([0,2,3,15],[],[0]),([0,2,3,16],[],[0])]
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
def v1Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0]),([0,1,2,3,5],[],[0]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0,1]),([0,1,2,3,8],[],[0,1]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
lemma v1Bound : Lower v1R v1G 6 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 4,1,17),(VAR 5,3,35)]) (by decide +kernel) v1Bucket5Ok (by decide +kernel)
def v2R : List Nat := varsOf 53
def v2G : Nat := 0xfffff0f0aaaa0000fffff0f0aaaa0000fffff0f0aaaa0000fffff0f0aaaa0000
def v2Pos : List Nat := [17,21,48,17,37,36,21,48]
def v2Neg : List Nat := [16,20,32,1,5,4,5,16]
def v2Mask : Nat := fullMask 8
def v2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,91,88),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,114,114),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,207,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,180,4)]
def v2Steps : List (Nat × Nat × Nat) := []
def v2W : BT Decor := buildWiresBT 2 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,2)]]
def v2Autos : BT (List (Nat × Nat)) := btOfList 1 v2AutoList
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
def v2Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v2Bound : Lower v2R v2G 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,32,36),(VAR 4,1,17),(VAR 5,4,36)]) (by decide +kernel) v2Bucket3Ok (by decide +kernel)
def v3R : List Nat := varsOf 54
def v3G : Nat := 0xfffff0f0cccc0000fffff0f0cccc0000fffff0f0cccc0000fffff0f0cccc0000
def v3Pos : List Nat := [18,22,48,18,38,36,22,48]
def v3Neg : List Nat := [16,20,32,2,6,4,6,16]
def v3Mask : Nat := fullMask 8
def v3Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,91,88),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,114,114),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,207,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,180,4)]
def v3Steps : List (Nat × Nat × Nat) := []
def v3W : BT Decor := buildWiresBT 2 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,2)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 1 v3AutoList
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
def v3Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v3Bound : Lower v3R v3G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,32,36),(VAR 4,2,18),(VAR 5,4,36)]) (by decide +kernel) v3Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 55
def v4G : Nat := 0xfffff8f8eeee0000fffff8f8eeee0000fffff8f8eeee0000fffff8f8eeee0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 7 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) v1Bound
def v5R : List Nat := varsOf 57
def v5G : Nat := 0xffffff00aaaa0000ffffff00aaaa0000ffffff00aaaa0000ffffff00aaaa0000
def v5Pos : List Nat := [17,25,48,17,41,40,25,48]
def v5Neg : List Nat := [16,24,32,1,9,8,9,16]
def v5Mask : Nat := fullMask 8
def v5Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,91,88),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,114,114),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,207,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,180,4)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,3)]]
def v5Autos : BT (List (Nat × Nat)) := btOfList 1 v5AutoList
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
def v5Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 3,32,40),(VAR 4,1,17),(VAR 5,8,40)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v6R : List Nat := varsOf 58
def v6G : Nat := 0xffffff00cccc0000ffffff00cccc0000ffffff00cccc0000ffffff00cccc0000
def v6Pos : List Nat := [18,26,48,18,42,40,26,48]
def v6Neg : List Nat := [16,24,32,2,10,8,10,16]
def v6Mask : Nat := fullMask 8
def v6Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,91,88),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,114,114),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,207,131),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,180,4)]
def v6Steps : List (Nat × Nat × Nat) := []
def v6W : BT Decor := buildWiresBT 2 v6Base v6Steps
def v6AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,3)]]
def v6Autos : BT (List (Nat × Nat)) := btOfList 1 v6AutoList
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
def v6Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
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
lemma v6Bound : Lower v6R v6G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,32,40),(VAR 4,2,18),(VAR 5,8,40)]) (by decide +kernel) v6Bucket3Ok (by decide +kernel)
def v7R : List Nat := varsOf 59
def v7G : Nat := 0xffffff88eeee0000ffffff88eeee0000ffffff88eeee0000ffffff88eeee0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 7 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,32,40)]) (by decide +kernel) v1Bound
def v8R : List Nat := varsOf 60
def v8G : Nat := 0xfffffff0f0000000fffffff0f0000000fffffff0f0000000fffffff0f0000000
def v8Pos : List Nat := [36,40,28,48,36,48,44,28,28,28,40,36]
def v8Neg : List Nat := [32,32,12,16,4,32,12,16,24,20,12,0]
def v8Mask : Nat := fullMask 12
def v8Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3029,1620),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1990,1348),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,940,904),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3195,35)]
def v8Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(0,0,3),(1,0,3),(2,0,3),(3,0,3),(1,2,6),(2,2,6),(1,1,7),(2,1,7),(0,1,8),(3,1,8)]
def v8W : BT Decor := buildWiresBT 5 v8Base v8Steps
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
def v8Block3_0 : List NodeSpec := [([2,3,4,5],[],[0]),([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,2,3,13],[],[0]),([0,2,3,14],[],[0]),([0,2,3,15],[],[0]),([0,2,3,16],[],[0])]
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
def v8Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0]),([0,1,2,3,5],[],[0]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0,1]),([0,1,2,3,8],[],[0,1]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Test4_0 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket3 4 v8Block4_0 = true := by decide +kernel
def v8Nodes4 : List NodeSpec := v8Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Check4 : checkNodesBT v8W v8G v8Mask v8Pools v8Autos v8Bucket3 4 v8Nodes4 = true := v8Test4_0
def v8Bucket4 : BT (List (List Nat)) := buildBucketsBT v8W v8Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v8G 4 xs.toFinset) v8Bucket4 := buildBucketsBT_sound (by decide) v8Pairs v8WOk v8PoolsOk v8AutosOk v8Bucket3Ok v8Check4
def v8Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 6 := lower_of_forestBT (essPairs := [(VAR 2,24,28),(VAR 3,20,28),(VAR 4,12,28),(VAR 5,4,36)]) (by decide +kernel) v8Bucket5Ok (by decide +kernel)
def v9R : List Nat := varsOf 61
def v9G : Nat := 0xfffffff0faaa0000fffffff0faaa0000fffffff0faaa0000fffffff0faaa0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 7 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,16,17)]) (by decide +kernel) v8Bound
def v10R : List Nat := varsOf 62
def v10G : Nat := 0xfffffff0fccc0000fffffff0fccc0000fffffff0fccc0000fffffff0fccc0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 7 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) v8Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfffffff8feee0000fffffff8feee0000fffffff8feee0000fffffff8feee0000
def v0Pos : List Nat := [17,18,35,35,28,21,37,17,28,41,18,17,22,26,42,19,36,35,21,48,22,49,52,25,40,25,36,17,49,37,28,18,18,41,40,48,36,48,38,26,48,37,40,22,21,18,52,19,38,38,37,22,18,49,35,50,37,28,17,21,17,48,35,51,49,21,44,35,56,19,39,43,45,42,17,18,50,36,40,52,56,23,27,29]
def v0Neg : List Nat := [16,16,33,34,24,20,33,20,20,33,2,1,20,24,34,3,4,3,5,16,6,33,20,9,8,24,32,0,32,5,12,6,34,9,9,32,33,0,34,10,20,32,32,2,16,3,16,2,6,7,20,16,20,1,1,34,7,13,5,1,33,33,2,34,16,4,32,7,24,16,7,11,13,10,3,0,2,20,24,4,8,7,11,13]
def v0Mask : Nat := fullMask 84
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe05ebdd6492023aa68aed,0xe05c83f62201620a68a44),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x61ae8c0dba8c18012f40e,0x616c8c183a8c18012c408),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xaa1460b0f5a5064551170,0xaa14a07170100e05511a0),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xd43940200048643806310,0xd43900200008643802010),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xf9c33beb8f9a9dafcbdb3,0x6031001c5100024831b3),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1f3dde1e7477e356b424c,0x4b08006591420424c)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,0,2),(2,0,2),(0,0,4),(1,0,4),(2,0,4),(3,0,4),(3,1,15),(1,2,4),(1,3,15),(3,3,15),(0,4,5),(1,4,5),(2,4,5),(3,4,5),(0,4,10),(1,4,10),(2,4,10),(3,4,10),(0,5,10),(1,5,10),(2,5,10),(0,5,15),(1,5,15),(2,5,15),(3,5,15),(1,5,17),(3,2,4),(1,2,5),(3,2,5),(0,4,38),(0,15,38),(1,15,38),(3,1,41),(3,5,42),(1,10,41),(3,10,41),(2,15,38),(1,2,15),(1,1,47),(3,1,47),(1,3,47),(3,3,47),(0,5,47),(3,5,47),(1,10,18),(3,2,19),(1,1,25),(3,1,25),(3,2,25),(3,3,25),(0,5,25),(3,5,25),(1,1,27),(1,3,27),(1,5,27),(2,5,27),(1,15,27),(1,15,28),(0,2,67),(1,1,30),(1,2,30),(1,15,30),(1,2,71),(1,1,32),(3,1,32),(3,2,32),(3,3,32),(1,1,34),(1,2,34),(3,2,34),(2,4,34),(1,10,34),(0,0,5),(1,0,5),(1,1,83),(1,3,83),(3,3,83),(0,1,21),(1,1,21),(3,1,21),(3,3,21),(0,17,83),(2,17,83),(0,21,83),(1,21,83),(3,4,83),(3,5,83),(1,1,91),(1,10,91),(3,2,83),(1,1,99),(3,1,99),(1,3,99),(3,3,99),(0,4,99),(1,4,99),(2,4,99),(0,2,21),(3,2,21),(3,23,83),(0,25,83),(3,2,110),(3,27,83),(2,2,112),(1,1,80),(2,1,80),(3,1,80),(1,2,80),(1,3,80),(2,3,80),(3,28,83),(3,0,5),(1,0,20),(1,1,122),(3,1,122),(0,5,122),(2,5,122),(2,0,20),(1,1,20),(3,0,128),(2,1,20),(3,1,20),(1,2,20),(2,2,20),(1,0,40),(1,1,40),(1,2,40),(2,5,40),(0,0,21),(3,0,21),(1,1,139),(3,1,139),(1,4,139),(1,0,89),(1,5,89),(3,0,44),(3,1,44),(3,2,44),(1,5,45),(1,0,22),(1,2,22),(3,0,150),(1,3,150),(3,3,150),(3,2,22),(3,1,81),(3,2,81),(1,3,79),(1,1,24),(0,0,158),(2,4,158),(1,3,24),(1,0,26),(1,1,26),(1,3,26),(1,5,24),(3,3,165),(2,5,24),(3,0,25),(3,0,56),(1,2,57),(3,2,57),(1,1,58),(1,3,58),(3,3,58),(0,5,58),(1,5,58),(2,5,58),(3,5,58),(3,1,54),(0,5,54),(3,5,54),(1,2,60),(1,2,61),(1,5,162),(1,3,160),(1,2,137),(1,1,65),(0,1,13),(3,1,13),(3,5,13),(0,5,189),(1,5,189),(2,5,189),(3,5,189),(1,1,125),(1,4,125),(2,32,125),(1,1,126),(2,1,126),(3,1,126),(1,2,126),(0,21,122),(1,80,188),(2,13,80),(1,1,95),(3,1,95),(1,2,95),(2,83,125),(1,1,190),(1,3,36),(1,5,36),(2,5,36),(3,3,37),(1,0,38),(3,20,189),(2,21,189),(1,0,23),(1,0,191),(3,0,191),(3,0,192),(3,2,192),(0,2,94),(3,3,94),(2,94,189),(1,126,189),(0,13,37),(1,3,178),(1,4,214),(3,1,228),(3,3,228),(2,13,38),(1,1,12),(2,5,12),(1,1,96),(1,1,177),(0,13,128),(1,0,236),(2,13,20),(0,1,94),(1,1,94),(3,1,94),(1,4,198),(3,4,198),(2,13,22),(1,1,31),(0,4,245),(2,4,245),(2,5,245),(2,1,31),(2,2,31),(1,3,31),(2,3,31),(2,4,31),(2,94,125),(3,0,240),(3,2,240),(1,8,126),(1,12,126),(3,4,201),(3,1,142),(3,2,142),(1,1,149),(3,1,149),(1,1,121),(1,2,264),(3,2,264),(3,121,264),(3,1,70),(1,3,70),(3,3,70),(0,4,70),(2,4,70),(3,15,21),(2,21,121),(1,15,23),(3,1,275),(3,2,275),(1,2,253),(1,1,253),(1,74,121),(2,32,121),(1,1,33),(1,1,52),(1,3,52),(3,20,32),(2,21,31),(1,2,219),(3,31,32),(3,2,73),(3,3,186),(1,2,6),(1,80,267),(3,36,83),(1,1,104),(1,3,104),(3,3,29),(3,1,105),(3,3,105),(3,20,83),(1,1,109),(1,2,109),(1,9,80),(1,11,80),(1,2,159),(1,2,116),(3,80,94),(3,3,207),(2,21,264),(3,20,264),(1,2,246),(2,5,246),(3,31,264),(3,126,264),(1,36,121),(1,3,272),(1,1,259),(1,89,121),(1,22,121),(3,31,142),(1,2,131),(2,21,132),(0,21,133),(1,1,39),(1,3,39),(3,20,21),(0,122,325),(1,127,131),(1,39,127),(2,21,127),(3,2,88),(2,88,138),(3,1,35),(3,3,35),(2,35,138),(1,3,154)]
def v0W : BT Decor := buildWiresBT 9 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(0,1)],[(2,3),(0,1)],[(4,5),(1,3),(0,2)],[(4,5),(1,2),(0,3)],[(4,5),(2,3),(1,3),(0,2)],[(4,5),(2,3),(1,2),(0,3)]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 3 v0AutoList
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,7),some (subcubeFast 2 0,7),some (subcubeFast 3 0,6),some (subcubeFast 4 0,7),some (subcubeFast 5 0,4),some (subcubeFast 6 0,4),some (subcubeFast 8 0,7),some (subcubeFast 9 0,4),some (subcubeFast 10 0,4),some (subcubeFast 12 0,6)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 4 v0SliceList
def v0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(9,[]),(3,[(3,0,4)]),(1,[(3,0,4)]),(9,[(3,0,4)]),(4,[]),(3,[(3,0,4),(1,3,15)]),(3,[(1,0,5)]),(1,[(1,0,5)]),(9,[(1,0,5)]),(3,[(1,0,5),(3,3,83)]),(1,[(1,0,2)]),(6,[(1,0,2)]),(6,[]),(9,[(0,4,10)]),(0,[(0,4,10)]),(3,[(0,4,10)]),(2,[(1,4,10)]),(0,[(1,4,10)]),(3,[(1,4,10)]),(9,[(2,4,10)]),(0,[(2,4,10)]),(3,[(2,4,10)]),(6,[(3,0,4),(1,2,15)]),(2,[(3,4,10)]),(0,[(3,4,10)]),(3,[(3,4,10)]),(0,[(3,1,13)]),(1,[(3,0,4),(1,5,15)]),(1,[(3,0,4),(3,5,15)]),(1,[(1,4,5),(1,0,5)]),(1,[(3,4,5),(1,0,5)]),(0,[(0,1,13)]),(2,[(3,5,13)]),(1,[(0,4,5),(1,0,20)]),(1,[(1,0,4)]),(3,[(1,0,4)]),(6,[(1,0,4)]),(3,[(1,0,4),(3,1,13)]),(9,[(1,0,4),(3,1,13)]),(6,[(1,0,4),(3,1,13)]),(5,[]),(9,[(1,0,4)]),(1,[(1,2,4)]),(1,[(3,2,4)]),(1,[(3,2,4),(1,3,36)]),(1,[(1,2,5)]),(1,[(3,2,5),(1,0,38)]),(1,[(3,2,5)]),(9,[(1,4,10)]),(1,[(0,4,5)]),(1,[(0,4,5),(1,2,20)]),(1,[(1,4,5),(3,0,21)]),(1,[(1,4,5)]),(1,[(1,4,5),(3,2,21)]),(1,[(2,4,5)]),(1,[(3,4,5),(1,0,23)]),(1,[(3,4,5)]),(2,[(0,4,5)]),(0,[(0,4,5)]),(3,[(1,4,5),(3,0,21)]),(6,[(1,4,5),(3,0,21)]),(2,[(1,4,5)]),(2,[(1,4,5),(0,2,94)]),(1,[(0,0,4)]),(1,[(1,4,5),(1,0,5),(0,21,83)]),(1,[(1,0,5),(3,5,83)]),(0,[(3,5,13)]),(6,[(3,0,4)]),(0,[(1,2,15)]),(2,[(1,2,15)]),(3,[(3,0,4),(1,3,47)]),(3,[(0,4,5),(1,0,20)]),(6,[(0,4,5),(1,0,20)]),(2,[(0,5,15)]),(2,[(0,5,15),(2,2,31)]),(0,[(1,5,15)]),(2,[(1,5,15)]),(0,[(1,5,15),(3,1,32)]),(0,[(1,5,15),(3,2,32)]),(2,[(1,5,15),(3,2,32)]),(0,[(2,5,15)]),(2,[(2,5,15)]),(0,[(3,5,15)]),(0,[(1,1,121)]),(0,[(1,1,121),(3,121,264)]),(6,[(1,0,5)]),(6,[(1,0,5),(3,2,83)]),(3,[(1,5,10)]),(0,[(3,2,83)]),(2,[(3,2,83)]),(3,[(1,0,5),(3,3,99)]),(0,[(1,4,5)]),(0,[(1,4,5),(3,1,21)]),(0,[(1,4,5),(0,2,21)]),(0,[(1,4,5),(3,2,21)]),(0,[(3,4,5)]),(2,[(3,4,5)]),(8,[]),(7,[]),(0,[(3,4,83)]),(1,[(3,0,5)]),(3,[(3,0,5)]),(6,[(3,0,5)]),(3,[(3,0,5),(1,1,121)]),(9,[(3,0,5),(1,1,121)]),(6,[(3,0,5),(1,1,121)]),(0,[(1,4,5),(1,1,121)]),(9,[(3,0,5)]),(3,[(2,5,10)]),(9,[(2,5,10)]),(2,[(2,5,10)]),(3,[(0,4,5)]),(6,[(0,4,5)]),(9,[(0,4,5),(1,0,20)]),(0,[(0,4,5),(1,1,122)]),(0,[(0,4,5),(1,1,20)]),(0,[(0,4,5),(2,1,20)]),(0,[(0,4,5),(1,2,20)]),(0,[(0,4,5),(2,2,20)]),(1,[(0,4,5),(2,0,20)]),(3,[(0,4,5),(2,0,20)]),(6,[(0,4,5),(2,0,20)]),(2,[(0,4,5),(2,2,20)]),(9,[(0,4,5),(2,0,20)]),(0,[(0,5,15)]),(0,[(0,5,15),(1,1,31)]),(9,[(0,4,5)]),(3,[(1,4,5)]),(6,[(1,4,5)]),(0,[(2,4,5)]),(3,[(2,4,5)]),(6,[(2,4,5)]),(1,[(1,4,5),(0,0,21)]),(3,[(1,4,5),(0,0,21)]),(6,[(1,4,5),(0,0,21)]),(2,[(1,4,5),(0,2,21)]),(9,[(1,4,5),(0,0,21)]),(2,[(1,4,5),(3,2,21)]),(3,[(1,4,5),(3,1,21)]),(6,[(1,4,5),(3,1,21)]),(0,[(1,4,5),(3,1,94)]),(6,[(1,4,5),(3,2,21)]),(9,[(1,4,5),(3,0,21)]),(0,[(1,4,5),(3,1,139)]),(9,[(1,4,5)]),(2,[(2,4,5)]),(9,[(2,4,5)]),(6,[(2,4,5),(1,2,22)]),(3,[(2,4,5),(1,3,150)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 8 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 12 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 3 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (4 - 1) xs.toFinset) v0Empty := trivial
def v0Block4_0 : List NodeSpec := [([3,4,5,10,42],[],[0]),([3,4,5,10,97],[],[0]),([2,3,4,5,203],[],[0]),([2,3,4,5,280],[],[0]),([3,4,5,43,291],[],[0]),([2,3,4,5,292],[],[0]),([3,4,5,114,291],[],[0]),([2,3,5,114,196],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_0 = true := by decide +kernel
def v0Block4_1 : List NodeSpec := [([3,4,5,114,304],[],[0]),([0,2,21,210,264],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_1 = true := by decide +kernel
def v0Nodes4 : List NodeSpec := v0Block4_0 ++ v0Block4_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Nodes4 = true := by
  unfold v0Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v0Test4_0,v0Test4_1⟩
def v0Bucket4 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 4 xs.toFinset) v0Bucket4 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check4
def v0Block5_0 : List NodeSpec := [([1,3,4,5,10,41],[],[0,4]),([1,2,3,4,5,66],[],[0]),([1,2,3,4,5,67],[],[0]),([1,2,3,4,5,71],[],[0]),([2,3,4,5,10,74],[],[0]),([1,2,4,5,10,76],[],[0]),([1,3,10,17,21,83],[],[0]),([1,3,4,5,10,91],[],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [([1,2,3,4,5,110],[],[0]),([1,2,3,4,5,112],[],[0]),([2,3,4,5,10,114],[],[0]),([1,2,4,5,10,118],[],[0]),([1,2,3,4,5,120],[],[0]),([1,2,3,4,5,134],[],[0]),([0,2,3,4,5,135],[],[0]),([1,2,3,4,5,145],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_1 = true := by decide +kernel
def v0Block5_2 : List NodeSpec := [([0,2,3,4,5,146],[],[0]),([0,2,3,4,5,155],[],[0]),([0,1,2,4,5,157],[],[0]),([0,1,2,4,5,164],[],[0]),([0,1,2,4,5,166],[],[0]),([1,2,3,4,5,169],[],[0]),([0,2,3,4,5,179],[],[0]),([0,1,2,3,4,180],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_2 = true := by decide +kernel
def v0Block5_3 : List NodeSpec := [([0,1,2,3,4,181],[],[0]),([0,1,2,4,5,185],[],[0]),([0,2,3,4,5,187],[],[0]),([1,2,3,4,32,125],[],[0]),([1,2,3,4,5,139],[],[0]),([2,3,4,5,13,74],[1],[0]),([1,2,3,4,5,122],[],[0]),([2,3,4,5,122,189],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_3 = true := by decide +kernel
def v0Block5_4 : List NodeSpec := [([1,2,3,4,21,122],[],[0]),([1,2,3,4,23,122],[],[0]),([2,3,4,5,80,188],[35],[0]),([2,3,4,5,13,114],[],[0]),([1,2,3,4,5,204],[],[0]),([1,2,3,4,5,208],[],[0]),([0,2,4,5,189,210],[],[0]),([0,2,4,5,189,213],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_4 = true := by decide +kernel
def v0Block5_5 : List NodeSpec := [([0,3,4,5,132,189],[],[0]),([0,2,3,4,5,215],[],[0]),([2,3,4,5,139,189],[],[0]),([0,3,4,5,108,189],[],[0]),([0,2,3,4,5,216],[],[0]),([2,3,4,5,189,218],[],[0]),([2,3,4,5,189,220],[],[0]),([0,3,4,5,189,221],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_5 = true := by decide +kernel
def v0Block5_6 : List NodeSpec := [([0,3,4,5,147,189],[],[0]),([0,2,3,4,5,224],[],[0]),([0,2,3,4,5,225],[],[0]),([0,1,2,4,5,227],[],[0]),([0,2,3,4,5,229],[],[0]),([0,1,2,4,5,230],[],[0]),([2,3,4,5,58,232],[],[0]),([1,2,3,4,58,93],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_6 = true := by decide +kernel
def v0Block5_7 : List NodeSpec := [([2,3,4,5,58,234],[],[0]),([0,2,3,4,5,235],[],[0]),([0,2,3,4,5,236],[],[0]),([1,2,3,4,125,139],[],[0]),([0,2,3,4,5,241],[],[0]),([0,2,3,4,5,198],[],[0]),([0,2,3,4,5,245],[],[0]),([0,1,2,3,4,254],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_7 = true := by decide +kernel
def v0Block5_8 : List NodeSpec := [([2,3,4,5,139,241],[],[0]),([1,3,4,5,139,147],[],[0]),([0,1,3,4,5,256],[],[0]),([0,3,4,5,222,241],[],[0]),([0,3,4,5,147,241],[],[0]),([1,3,4,5,139,222],[],[0]),([0,1,4,5,222,223],[],[0]),([0,3,4,5,147,239],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_8 = true := by decide +kernel
def v0Block5_9 : List NodeSpec := [([0,1,4,5,147,223],[],[0]),([0,3,4,5,147,188],[],[0]),([1,2,3,4,5,257],[],[0]),([2,3,4,5,126,232],[1],[0]),([1,2,3,4,93,126],[68],[0]),([1,2,3,4,5,258],[],[0]),([2,3,4,5,126,234],[1],[0]),([2,3,4,5,199,217],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_9 = true := by decide +kernel
def v0Block5_10 : List NodeSpec := [([2,3,4,5,188,217],[],[0]),([0,2,3,4,5,263],[],[0]),([2,3,4,5,139,264],[],[0]),([1,2,3,4,121,273],[],[0]),([1,2,3,4,121,275],[],[0]),([2,3,5,15,253,267],[],[0]),([2,3,4,5,74,121],[],[0]),([1,2,3,4,5,281],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_10 = true := by decide +kernel
def v0Block5_11 : List NodeSpec := [([0,2,3,4,5,42],[],[0]),([0,2,3,4,5,283],[],[0]),([0,1,2,4,5,284],[],[0]),([1,2,3,4,32,122],[],[0]),([1,2,3,4,33,122],[],[0]),([0,2,3,4,32,128],[],[0]),([0,2,3,4,33,128],[],[0]),([0,1,2,3,4,285],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_11 = true := by decide +kernel
def v0Block5_12 : List NodeSpec := [([0,2,3,4,21,245],[],[0]),([0,1,2,3,4,286],[],[0]),([0,2,3,4,23,245],[],[0]),([0,2,3,4,5,276],[],[0]),([0,1,3,4,5,277],[],[0]),([2,3,4,5,122,245],[],[0]),([1,3,4,5,122,136],[],[0]),([0,3,4,5,136,245],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_12 = true := by decide +kernel
def v0Block5_13 : List NodeSpec := [([0,3,4,5,245,250],[],[0]),([0,2,3,4,33,245],[],[0]),([0,1,3,4,5,287],[],[0]),([0,3,4,5,136,249],[],[0]),([0,1,4,5,136,251],[],[0]),([0,1,4,5,136,252],[],[0]),([0,1,3,5,136,253],[],[0]),([1,3,4,5,122,250],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_13 = true := by decide +kernel
def v0Block5_14 : List NodeSpec := [([0,2,3,4,32,245],[],[0]),([0,1,2,3,4,288],[],[0]),([2,3,4,5,74,139],[],[0]),([1,3,4,5,75,139],[],[0]),([0,2,3,4,5,74],[],[0]),([0,1,3,4,5,289],[],[0]),([2,3,4,5,74,143],[],[0]),([0,3,4,5,68,74],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_14 = true := by decide +kernel
def v0Block5_15 : List NodeSpec := [([0,3,4,5,74,75],[],[0]),([1,3,4,5,68,139],[],[0]),([0,1,4,5,68,76],[],[0]),([0,1,4,5,75,76],[],[0]),([0,1,2,4,5,290],[],[0]),([2,3,4,5,6,43],[],[0,1]),([0,2,3,4,5,114],[],[0]),([1,2,3,23,83,142],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_15 = true := by decide +kernel
def v0Block5_16 : List NodeSpec := [([2,3,4,5,114,121],[1],[0]),([2,3,4,5,80,267],[88],[0]),([1,2,3,5,80,142],[],[0]),([0,2,3,4,5,97],[],[0]),([0,1,2,21,83,210],[],[0]),([0,2,3,4,5,294],[],[0]),([0,1,2,4,5,295],[],[0]),([0,2,3,4,5,297],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_16 = true := by decide +kernel
def v0Block5_17 : List NodeSpec := [([0,1,2,4,5,298],[],[0]),([0,2,3,4,21,114],[],[0]),([0,1,3,21,83,117],[],[0]),([1,2,3,5,80,139],[],[0]),([0,1,3,5,21,117],[],[0]),([0,1,3,5,22,117],[],[0]),([0,2,3,4,23,114],[],[0]),([0,2,3,4,23,300],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_17 = true := by decide +kernel
def v0Block5_18 : List NodeSpec := [([0,2,3,4,5,300],[],[0]),([0,1,3,4,5,301],[],[0]),([2,3,4,5,6,114],[],[0,1]),([1,3,4,5,80,291],[0],[0]),([2,3,4,5,9,114],[],[0]),([1,2,3,4,5,302],[],[0]),([2,3,4,5,11,114],[],[0]),([1,2,4,5,11,118],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_18 = true := by decide +kernel
def v0Block5_19 : List NodeSpec := [([1,2,3,4,5,303],[],[0]),([2,3,4,5,14,114],[],[0]),([2,3,4,5,82,114],[],[0]),([1,2,3,5,80,196],[],[0]),([1,2,3,4,5,202],[],[0]),([2,3,4,5,114,122],[],[0]),([1,3,4,5,117,122],[],[0]),([2,3,4,5,114,159],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_19 = true := by decide +kernel
def v0Block5_20 : List NodeSpec := [([2,3,4,5,114,129],[],[0]),([0,3,4,5,114,117],[],[0]),([0,3,4,5,113,114],[],[0]),([0,2,3,4,93,114],[],[0]),([2,3,4,5,115,122],[],[0]),([0,3,4,5,115,117],[],[0]),([0,1,3,4,5,305],[],[0]),([0,1,4,5,117,118],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_20 = true := by decide +kernel
def v0Block5_21 : List NodeSpec := [([0,1,4,5,117,119],[],[0]),([0,1,3,4,93,117],[],[0]),([1,3,4,5,113,122],[],[0]),([1,2,3,4,93,122],[],[0]),([0,1,2,3,5,306],[],[0]),([0,1,2,4,5,307],[],[0]),([0,2,4,5,210,264],[],[0]),([0,2,3,21,36,264],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_21 = true := by decide +kernel
def v0Block5_22 : List NodeSpec := [([0,2,3,4,211,264],[],[0]),([0,2,3,4,212,264],[],[0]),([2,3,4,5,122,264],[],[0]),([0,3,4,5,132,264],[],[0]),([0,2,3,4,23,264],[],[0]),([0,2,3,4,5,309],[],[0]),([2,3,4,21,139,264],[],[0]),([0,3,4,21,107,264],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_22 = true := by decide +kernel
def v0Block5_23 : List NodeSpec := [([0,3,4,21,108,264],[],[0]),([0,2,3,21,23,264],[],[0]),([0,2,3,4,21,308],[],[0]),([0,3,4,5,108,264],[],[0]),([0,2,3,4,5,308],[],[0]),([0,2,3,4,21,264],[],[0]),([2,3,4,5,237,264],[],[0]),([0,3,4,5,264,310],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_23 = true := by decide +kernel
def v0Block5_24 : List NodeSpec := [([0,2,3,4,264,311],[],[0]),([2,3,4,5,255,264],[],[0]),([0,2,3,4,144,264],[],[0]),([0,2,3,23,142,264],[],[0]),([0,3,4,5,136,264],[],[0]),([0,2,3,4,33,264],[],[0]),([0,2,3,4,5,312],[],[0]),([0,2,3,4,5,313],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_24 = true := by decide +kernel
def v0Block5_25 : List NodeSpec := [([0,1,2,4,5,315],[],[0]),([2,3,4,5,70,232],[],[0]),([1,2,3,4,70,93],[],[0]),([2,3,4,5,70,234],[],[0]),([0,2,3,4,5,316],[],[0]),([1,2,3,5,122,142],[],[0]),([0,1,3,5,132,142],[],[0]),([0,1,3,5,132,253],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_25 = true := by decide +kernel
def v0Block5_26 : List NodeSpec := [([1,2,3,4,139,274],[],[0]),([0,2,3,4,5,317],[],[0]),([0,3,4,5,136,267],[],[0]),([0,1,3,5,136,142],[],[0]),([0,1,2,3,5,319],[],[0]),([2,3,4,5,34,267],[],[0]),([2,3,4,5,217,267],[],[0]),([2,3,4,5,122,128],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_26 = true := by decide +kernel
def v0Block5_27 : List NodeSpec := [([1,3,4,5,122,132],[],[0]),([2,3,4,21,87,122],[],[0]),([2,3,4,21,89,122],[],[0]),([1,3,4,21,107,122],[],[0]),([1,3,4,21,108,122],[],[0]),([1,2,3,21,23,122],[],[0]),([1,2,3,4,21,202],[],[0]),([1,2,3,4,21,197],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_27 = true := by decide +kernel
def v0Block5_28 : List NodeSpec := [([2,3,4,5,89,122],[],[0]),([1,3,4,5,108,122],[],[0]),([1,2,3,4,5,197],[],[0]),([2,3,4,5,122,198],[],[0]),([2,3,4,21,122,128],[],[0]),([2,3,5,21,122,128],[],[0]),([2,3,5,22,122,128],[],[0]),([2,3,4,23,122,128],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_28 = true := by decide +kernel
def v0Block5_29 : List NodeSpec := [([3,4,5,122,128,132],[],[0]),([3,4,5,122,128,133],[],[0]),([2,3,4,21,122,130],[],[0]),([2,3,4,23,122,130],[],[0]),([3,4,5,122,130,132],[],[0]),([3,4,5,122,130,133],[],[0]),([1,3,4,5,122,320],[],[0]),([1,3,4,21,122,132],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_29 = true := by decide +kernel
def v0Block5_30 : List NodeSpec := [([1,3,5,22,122,132],[],[0]),([1,3,4,21,122,133],[],[0]),([1,3,4,23,122,133],[],[0]),([2,3,4,5,122,323],[],[0]),([1,2,4,5,122,324],[],[0]),([1,2,3,4,122,325],[],[0]),([1,2,3,5,122,325],[],[0]),([2,3,4,5,127,128],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_30 = true := by decide +kernel
def v0Block5_31 : List NodeSpec := [([1,3,4,5,127,320],[],[0]),([1,2,3,4,5,327],[],[0]),([1,3,4,5,122,133],[],[0]),([2,3,4,5,127,323],[],[0]),([1,2,4,5,127,324],[],[0]),([1,2,3,4,5,328],[],[0]),([1,2,3,4,127,325],[],[0]),([1,2,3,5,127,325],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_31 = true := by decide +kernel
def v0Block5_32 : List NodeSpec := [([1,3,4,5,127,136],[],[0]),([1,2,3,4,138,325],[],[0]),([1,2,3,4,139,325],[],[0]),([0,1,3,4,107,325],[],[0]),([0,1,3,4,108,325],[],[0]),([1,2,3,4,325,326],[],[0]),([1,2,3,4,197,325],[],[0]),([0,1,3,4,322,325],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_32 = true := by decide +kernel
def v0Block5_33 : List NodeSpec := [([0,1,3,4,321,325],[],[0]),([1,2,3,4,5,329],[],[0]),([0,1,2,3,5,325],[],[0]),([2,3,4,5,89,138],[],[0]),([1,3,4,5,138,330],[],[0]),([1,2,3,4,5,331],[],[0]),([3,4,5,89,107,138],[],[0]),([3,4,5,89,108,138],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_33 = true := by decide +kernel
def v0Block5_34 : List NodeSpec := [([2,3,4,5,89,139],[],[0]),([1,3,4,5,108,138],[],[0]),([2,3,4,5,138,332],[],[0]),([1,2,4,5,138,333],[],[0]),([1,2,3,4,5,334],[],[0]),([1,4,5,90,108,138],[],[0]),([1,3,4,5,108,139],[],[0]),([0,3,4,5,89,147],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_34 = true := by decide +kernel
def v0Block5_35 : List NodeSpec := [([0,3,4,5,108,241],[],[0]),([0,1,4,5,108,223],[],[0]),([1,3,4,5,138,147],[],[0]),([2,3,4,5,139,198],[],[0]),([3,4,5,89,108,139],[],[0]),([0,2,3,4,21,263],[],[0]),([0,2,3,4,23,263],[],[0]),([1,2,3,4,23,197],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_35 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1 ++ v0Block5_2 ++ v0Block5_3 ++ v0Block5_4 ++ v0Block5_5 ++ v0Block5_6 ++ v0Block5_7 ++ v0Block5_8 ++ v0Block5_9 ++ v0Block5_10 ++ v0Block5_11 ++ v0Block5_12 ++ v0Block5_13 ++ v0Block5_14 ++ v0Block5_15 ++ v0Block5_16 ++ v0Block5_17 ++ v0Block5_18 ++ v0Block5_19 ++ v0Block5_20 ++ v0Block5_21 ++ v0Block5_22 ++ v0Block5_23 ++ v0Block5_24 ++ v0Block5_25 ++ v0Block5_26 ++ v0Block5_27 ++ v0Block5_28 ++ v0Block5_29 ++ v0Block5_30 ++ v0Block5_31 ++ v0Block5_32 ++ v0Block5_33 ++ v0Block5_34 ++ v0Block5_35
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test5_0,v0Test5_1⟩,v0Test5_2⟩,v0Test5_3⟩,v0Test5_4⟩,v0Test5_5⟩,v0Test5_6⟩,v0Test5_7⟩,v0Test5_8⟩,v0Test5_9⟩,v0Test5_10⟩,v0Test5_11⟩,v0Test5_12⟩,v0Test5_13⟩,v0Test5_14⟩,v0Test5_15⟩,v0Test5_16⟩,v0Test5_17⟩,v0Test5_18⟩,v0Test5_19⟩,v0Test5_20⟩,v0Test5_21⟩,v0Test5_22⟩,v0Test5_23⟩,v0Test5_24⟩,v0Test5_25⟩,v0Test5_26⟩,v0Test5_27⟩,v0Test5_28⟩,v0Test5_29⟩,v0Test5_30⟩,v0Test5_31⟩,v0Test5_32⟩,v0Test5_33⟩,v0Test5_34⟩,v0Test5_35⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket4Ok v0Check5
def v0Block6_0 : List NodeSpec := [([1,3,4,5,10,15,17],[8],[0]),([1,3,4,5,10,15,38],[],[0]),([1,3,4,5,10,15,47],[],[0]),([1,2,3,4,5,10,18],[9],[0]),([1,2,3,4,5,10,19],[3,7],[0]),([1,2,3,4,5,15,25],[3,6],[0]),([1,2,3,4,5,15,27],[],[0]),([1,2,3,4,5,15,28],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([1,2,3,4,5,15,30],[6],[0]),([1,2,3,4,5,10,32],[3],[0]),([1,2,3,4,5,10,34],[3],[0]),([1,3,4,5,10,17,83],[],[0]),([1,3,4,5,10,83,99],[],[0]),([1,2,3,4,5,10,85],[3,12],[0]),([1,2,3,4,5,10,86],[13],[0]),([1,2,3,4,10,21,83],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([1,2,3,4,10,23,83],[],[0]),([1,2,3,4,5,25,83],[11],[0]),([1,2,3,4,5,27,83],[],[0]),([1,2,3,4,5,10,80],[0,3],[0]),([1,2,3,4,5,28,83],[],[0]),([1,2,3,4,5,30,83],[3,11],[0]),([1,2,3,4,5,10,122],[3],[0]),([0,2,3,4,5,10,128],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([0,1,2,3,4,5,98],[],[0]),([0,1,2,3,4,5,40],[2,16],[0,4]),([1,2,3,4,5,10,139],[3],[0]),([0,2,3,4,5,10,89],[],[0]),([0,1,2,3,4,5,44],[2,16],[0,4]),([0,1,2,3,4,5,45],[],[0]),([0,1,3,4,5,10,150],[0],[0]),([0,1,2,3,4,5,81],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([0,1,2,3,4,5,79],[16],[0]),([0,1,2,3,4,5,158],[0],[0]),([0,1,2,3,4,5,161],[],[0]),([0,1,2,3,4,5,26],[16],[0]),([0,1,2,3,4,5,165],[0,3,16],[0]),([0,1,2,3,4,5,167],[],[0]),([0,1,2,3,4,5,168],[],[0]),([1,2,3,4,5,25,168],[0,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([0,1,2,3,4,5,56],[],[0,2]),([0,2,3,4,5,57],[],[0]),([0,1,2,3,4,5,57],[],[0]),([0,2,3,4,5,25,57],[2],[0]),([0,1,2,3,4,5,58],[],[0]),([0,1,3,4,5,25,58],[0],[0]),([0,1,2,3,4,5,54],[2],[0]),([0,1,2,3,4,5,59],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [([0,1,2,3,4,5,60],[],[0]),([0,1,2,3,4,5,61],[],[0]),([1,2,3,4,5,10,168],[0],[0]),([0,2,3,4,5,10,57],[],[0]),([0,1,3,4,5,10,58],[0],[0]),([0,1,2,3,4,5,162],[],[0]),([1,2,3,4,5,26,162],[0],[0]),([0,1,2,3,4,5,163],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [([0,1,2,3,4,5,160],[16],[0]),([0,1,2,3,4,5,47],[],[0]),([0,1,3,4,5,26,47],[0,26],[0]),([0,1,2,4,5,164],[],[0]),([0,1,2,3,4,5,164],[],[0]),([0,1,2,4,5,26,164],[16],[0]),([0,1,2,3,4,5,55],[],[0,1]),([0,1,2,3,4,5,148],[],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [([0,1,2,3,4,5,137],[],[0]),([1,2,3,4,5,10,162],[0],[0]),([0,1,3,4,5,10,47],[0],[0]),([0,1,2,4,5,10,164],[],[0]),([0,1,2,3,4,5,25],[2],[0,2]),([0,1,2,3,4,5,62],[],[0]),([0,1,2,3,4,5,63],[3],[0]),([0,1,2,3,4,5,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [([0,1,2,3,4,5,65],[0,2,3],[0]),([2,3,4,5,13,15,189],[6,30],[0]),([1,2,3,4,5,15,58],[],[0]),([1,2,3,4,5,15,125],[0],[0]),([1,2,3,4,5,15,126],[6],[0]),([1,2,3,4,5,13,32],[0,31],[0]),([1,2,3,4,5,13,34],[32],[0]),([2,3,4,5,13,83,189],[11],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Block6_10 : List NodeSpec := [([1,2,3,4,5,58,83],[],[0]),([1,2,3,4,13,21,83],[0,33],[0]),([1,2,3,4,13,23,83],[34],[0]),([1,2,3,4,5,13,80],[0],[0]),([1,2,3,5,13,80,83],[],[0]),([1,2,3,5,13,83,95],[],[0]),([1,2,3,4,5,83,125],[],[0]),([1,2,3,4,13,83,125],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_10 = true := by decide +kernel
def v0Block6_11 : List NodeSpec := [([1,2,3,4,5,83,126],[11],[0]),([1,2,3,4,13,83,190],[36],[0]),([1,2,3,4,5,122],[],[0]),([1,2,3,4,5,13,122],[37],[0]),([1,2,3,4,5,83,122],[],[0]),([0,2,3,4,5,17,189],[],[0]),([0,2,3,4,5,36,189],[43],[0]),([0,2,3,4,5,37,189],[43],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_11 = true := by decide +kernel
def v0Block6_12 : List NodeSpec := [([0,2,3,4,5,38,189],[],[0]),([0,2,3,4,5,170,189],[],[0]),([0,2,3,4,5,171,189],[],[0]),([0,2,3,4,5,20,189],[1,30,41,43],[0,1]),([0,2,3,4,5,21,189],[1,30,41,43],[0,1]),([0,2,3,4,5,22,189],[],[0]),([0,2,3,4,5,23,189],[],[0]),([0,2,3,4,5,189,191],[30],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_12 = true := by decide +kernel
def v0Block6_13 : List NodeSpec := [([0,2,3,4,5,189,192],[30,41,43],[0,1]),([0,2,3,4,5,189,193],[],[0]),([0,2,3,4,5,189,194],[],[0]),([2,3,4,5,13,16,189],[6,38],[0]),([0,2,3,4,5,25,189],[44],[0]),([0,2,3,4,5,58,189],[],[0]),([0,2,3,4,5,125,189],[],[0]),([0,2,3,4,5,94,189],[41,43],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_13 = true := by decide +kernel
def v0Block6_14 : List NodeSpec := [([0,2,3,4,5,126,189],[],[0]),([0,2,3,4,5,189,190],[],[0]),([1,2,3,4,5,13,168],[0,20],[0]),([0,1,3,4,5,17,58],[0],[0]),([0,1,2,4,5,13,210],[48],[0]),([0,1,2,3,4,5,226],[],[0]),([0,1,2,3,4,5,178],[16],[0]),([1,2,3,4,5,13,214],[50],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_14 = true := by decide +kernel
def v0Block6_15 : List NodeSpec := [([0,1,3,4,5,38,58],[],[0,4]),([0,1,2,3,4,5,175],[],[0]),([0,1,2,3,4,5,228],[2,16],[0,4]),([0,1,2,3,4,5,231],[],[0]),([0,2,3,4,5,13,57],[1,2],[0]),([1,2,3,4,5,7,58],[2],[0]),([1,2,3,4,5,8,58],[],[0]),([1,2,3,4,5,12,58],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_15 = true := by decide +kernel
def v0Block6_16 : List NodeSpec := [([1,2,3,4,5,58,96],[],[0]),([0,1,2,3,4,5,172],[],[0]),([0,1,2,3,4,5,171],[],[0]),([0,1,2,3,4,5,173],[],[0]),([0,1,2,3,4,5,174],[],[0]),([0,1,2,3,4,5,176],[],[0,4]),([0,1,2,3,4,5,177],[0,2,3],[0]),([0,2,3,4,5,58,188],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_16 = true := by decide +kernel
def v0Block6_17 : List NodeSpec := [([0,2,3,4,5,13,128],[],[0]),([0,1,3,4,5,13,132],[54],[0]),([0,1,2,3,4,5,238],[0,2],[0]),([1,2,3,4,5,13,139],[0,55],[0]),([0,2,3,4,5,13,89],[1],[0]),([0,1,3,4,5,13,108],[57],[0]),([0,1,2,3,4,21,125],[],[0]),([0,1,2,3,4,21,190],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_17 = true := by decide +kernel
def v0Block6_18 : List NodeSpec := [([0,1,2,3,4,5,94],[2,3,16],[0,4,7]),([0,1,2,3,4,5,126],[2],[0]),([0,1,2,3,4,5,244],[],[0]),([1,2,3,4,5,13,217],[0,59],[0]),([0,1,2,3,4,23,125],[0],[0]),([0,1,2,3,4,23,190],[],[0]),([0,1,2,3,4,5,122],[],[0]),([1,2,3,4,5,122,125],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_18 = true := by decide +kernel
def v0Block6_19 : List NodeSpec := [([0,1,2,3,4,5,31],[2,3,16],[0,4,7]),([0,1,2,3,4,5,195],[],[0]),([0,1,2,3,4,5,191],[0],[0,2]),([0,1,2,3,4,5,182],[],[0]),([0,1,2,3,4,5,20],[0,2,3,16],[0,2,4,5]),([0,1,2,3,4,5,22],[],[0]),([0,1,2,3,4,125,126],[0],[0]),([0,1,2,3,4,94,125],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_19 = true := by decide +kernel
def v0Block6_20 : List NodeSpec := [([0,1,2,3,4,5,190],[],[0]),([1,2,3,4,5,139],[],[0]),([0,1,2,3,4,5,139],[],[0]),([1,2,3,4,5,94,139],[0,55,63,64],[0,1]),([0,1,2,3,4,5,240],[3,16],[0,1,2]),([0,2,3,4,5,241],[],[0]),([0,1,2,3,4,5,241],[],[0]),([0,2,3,4,5,94,241],[2],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_20 = true := by decide +kernel
def v0Block6_21 : List NodeSpec := [([0,1,3,4,5,94,222],[4,66],[0,4]),([0,1,3,4,5,147],[],[0]),([0,1,2,3,4,5,147],[],[0]),([0,1,3,4,5,94,147],[3],[0,1]),([0,1,2,3,4,5,95],[],[0]),([0,1,2,3,5,94,95],[0],[0]),([0,1,2,3,4,94,190],[0],[0]),([0,2,3,4,5,13,241],[1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_21 = true := by decide +kernel
def v0Block6_22 : List NodeSpec := [([0,1,3,4,5,13,147],[],[0]),([0,1,2,3,5,13,95],[0],[0]),([1,2,3,4,5,7,126],[2],[0]),([1,2,3,4,5,8,126],[2],[0]),([1,2,3,4,5,12,126],[67],[0]),([1,2,3,4,5,96,126],[69],[0]),([0,1,2,3,4,5,217],[],[0]),([1,2,3,4,5,126,217],[0,59],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_22 = true := by decide +kernel
def v0Block6_23 : List NodeSpec := [([0,2,3,4,5,198],[],[0]),([0,1,2,3,4,5,198],[],[0]),([0,2,3,4,5,126,198],[2],[0]),([0,2,3,4,5,126,199],[],[0]),([0,1,2,3,4,5,200],[],[0,2]),([0,1,2,3,4,5,201],[],[0]),([0,1,2,3,4,5,142],[],[0]),([0,1,2,3,5,126,142],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_23 = true := by decide +kernel
def v0Block6_24 : List NodeSpec := [([0,1,2,3,4,5,125],[],[0]),([0,2,3,4,5,126,188],[],[0]),([0,2,3,4,5,13,198],[1,2],[0]),([0,1,2,3,5,13,142],[0],[0]),([0,1,2,3,4,126,190],[],[0]),([0,1,2,3,4,5,149],[2],[0]),([0,1,2,3,4,5,34],[],[0]),([0,1,2,3,4,5,209],[0],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_24 = true := by decide +kernel
def v0Block6_25 : List NodeSpec := [([0,1,2,3,4,5,194],[],[0]),([0,1,2,3,4,5,183],[],[0]),([2,3,4,5,15,121,264],[6],[0]),([1,2,3,4,5,15,70],[],[0]),([1,2,3,4,15,21,121],[],[0]),([1,2,3,4,15,23,121],[],[0]),([1,2,3,4,5,15,142],[],[0]),([1,2,3,5,15,121,142],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_25 = true := by decide +kernel
def v0Block6_26 : List NodeSpec := [([1,2,3,5,15,121,253],[],[0]),([1,2,3,4,5,32,121],[31],[0]),([1,2,3,4,15,32,121],[],[0]),([1,2,3,4,15,33,121],[],[0]),([1,2,3,4,5,34,121],[32],[0]),([1,2,3,4,5,15,139],[],[0]),([1,2,3,4,5,121,139],[55],[0]),([1,2,3,4,5,15,162],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_26 = true := by decide +kernel
def v0Block6_27 : List NodeSpec := [([0,1,3,4,5,36,47],[0,26],[0]),([0,1,2,4,5,15,210],[],[0]),([0,1,2,3,4,5,41],[2,16],[0,4]),([0,1,2,3,4,5,46],[],[0]),([0,1,2,3,4,5,48],[],[0]),([0,1,2,3,4,5,49],[],[0]),([0,1,2,3,4,5,50],[74],[0]),([0,1,2,3,4,5,51],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_27 = true := by decide +kernel
def v0Block6_28 : List NodeSpec := [([0,1,2,3,4,5,52],[0,2,3,16],[0,4]),([0,1,2,3,4,5,53],[],[0]),([0,1,2,4,5,15,164],[],[0]),([1,2,3,4,5,15,122],[0],[0]),([0,2,3,4,5,15,128],[],[0]),([0,1,3,4,5,15,132],[],[0]),([0,1,2,3,4,20,32],[],[0]),([0,1,2,3,4,20,33],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_28 = true := by decide +kernel
def v0Block6_29 : List NodeSpec := [([0,2,3,4,5,15,89],[],[0]),([0,1,3,4,5,15,108],[],[0]),([0,1,2,3,4,21,31],[],[0]),([0,1,2,3,4,21,34],[0],[0]),([0,1,2,3,4,5,273],[0],[0]),([1,2,3,4,5,15,149],[0,6],[0]),([0,1,2,3,4,22,32],[0],[0]),([0,1,2,3,4,22,33],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_29 = true := by decide +kernel
def v0Block6_30 : List NodeSpec := [([0,1,2,3,4,23,31],[0],[0]),([0,1,2,3,4,23,34],[],[0]),([0,1,2,3,4,5,275],[0,2,3,16],[0,1]),([1,2,3,4,5,31,122],[0,37,75,76],[0,1]),([0,2,3,4,5,245],[],[0]),([0,1,2,3,4,5,245],[],[0]),([0,2,3,4,5,31,245],[2],[0,1]),([0,1,2,3,4,5,219],[3,16],[0,1,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_30 = true := by decide +kernel
def v0Block6_31 : List NodeSpec := [([0,1,3,4,5,136],[],[0]),([0,1,2,3,4,5,136],[],[0]),([0,1,3,4,5,31,136],[3],[0]),([0,1,3,4,5,31,250],[4,78],[0,1,4]),([0,1,2,3,4,5,253],[0],[0]),([0,1,2,3,5,31,253],[0],[0,1]),([0,1,2,3,4,5,33],[],[0]),([0,1,2,3,4,31,33],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_31 = true := by decide +kernel
def v0Block6_32 : List NodeSpec := [([0,2,3,4,5,15,245],[],[0]),([0,1,3,4,5,15,136],[],[0]),([0,1,2,3,5,15,253],[0],[0]),([0,1,2,3,4,31,32],[],[0]),([1,2,3,4,5,32,139],[55,63,64],[0,1]),([0,1,2,3,4,5,73],[3,16],[0,1,2]),([0,2,3,4,5,74],[81],[0,1]),([0,1,2,3,4,5,74],[0,31,81],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_32 = true := by decide +kernel
def v0Block6_33 : List NodeSpec := [([0,2,3,4,5,32,74],[2,81],[0,1]),([0,1,3,4,5,32,68],[4,44],[0,4]),([0,1,3,4,5,75],[82],[0,1]),([0,1,2,3,4,5,75],[],[0]),([0,1,3,4,5,32,75],[3,83],[0,1]),([0,1,2,3,4,5,21],[0,2,3,16],[0,2,4,5]),([0,1,2,3,4,32,34],[0],[0]),([0,2,3,4,5,15,74],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_33 = true := by decide +kernel
def v0Block6_34 : List NodeSpec := [([0,1,3,4,5,15,75],[],[0]),([0,1,2,3,4,5,282],[],[0]),([0,1,2,3,4,5,248],[0],[0,2]),([0,1,2,3,4,5,186],[16],[0]),([0,1,2,3,4,33,34],[],[0]),([0,1,2,3,4,5,32],[2,3,16],[0,4,7]),([1,2,3,4,5,34,149],[0,32],[0]),([0,1,2,3,4,5,77],[],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_34 = true := by decide +kernel
def v0Block6_35 : List NodeSpec := [([0,1,2,3,4,5,43],[],[0]),([0,1,2,3,4,5,78],[],[0]),([0,1,2,3,4,5,80],[0,2,3,16],[0,4,7]),([0,1,2,3,5,34,80],[0],[0]),([0,1,2,3,5,15,80],[0],[0]),([2,3,4,5,83,121,264],[11,87],[0]),([1,2,3,4,5,70,83],[],[0]),([1,2,3,4,21,83,121],[0,33],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_35 = true := by decide +kernel
def v0Block6_36 : List NodeSpec := [([1,2,3,4,23,83,121],[34],[0]),([1,2,3,4,5,80,121],[0],[0]),([1,2,3,4,5,83,142],[0],[0]),([0,1,2,3,17,21,83],[],[0]),([0,1,2,3,4,5,91],[2,16],[0,4]),([0,1,2,3,4,5,92],[],[0]),([1,2,3,4,5,83,162],[],[0]),([0,1,3,4,5,36,99],[90],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_36 = true := by decide +kernel
def v0Block6_37 : List NodeSpec := [([0,1,2,4,5,83,210],[],[0]),([0,1,2,3,21,36,83],[],[0]),([0,1,2,3,4,83,211],[0],[0]),([0,1,2,3,4,83,212],[],[0]),([0,1,2,3,4,5,104],[0,2,16],[0,4]),([0,1,2,3,4,5,184],[],[0,4]),([0,1,2,3,4,5,293],[],[0]),([0,1,2,4,5,83,296],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_37 = true := by decide +kernel
def v0Block6_38 : List NodeSpec := [([0,1,2,3,4,5,100],[],[0]),([0,1,2,3,4,5,101],[],[0,6]),([0,1,2,3,4,5,102],[],[0,4]),([0,1,2,3,4,5,103],[94],[0]),([0,1,2,3,4,5,105],[0,2,16],[0,4]),([0,1,2,3,4,5,106],[],[0]),([0,2,3,4,5,83,128],[],[0]),([0,1,3,4,5,83,132],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_38 = true := by decide +kernel
def v0Block6_39 : List NodeSpec := [([0,1,2,3,4,23,83],[],[0]),([0,1,2,3,4,5,299],[0],[0]),([1,2,3,4,21,83,139],[95],[0]),([0,2,3,4,21,83,89],[96],[0]),([0,1,3,4,21,83,107],[97],[0]),([0,1,3,4,21,83,108],[98],[0]),([0,1,2,3,21,23,83],[],[0]),([0,1,2,3,4,21,80],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_39 = true := by decide +kernel
def v0Block6_40 : List NodeSpec := [([0,1,2,3,21,80,83],[],[0,1]),([0,1,2,3,21,83,95],[],[0]),([1,2,3,4,5,83,139],[0],[0]),([0,2,3,4,5,83,89],[],[0]),([0,1,3,4,5,83,108],[],[0]),([0,1,2,3,5,21,80],[],[0,1]),([0,1,2,3,5,21,95],[0],[0]),([1,2,3,4,5,83,149],[0,11],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_40 = true := by decide +kernel
def v0Block6_41 : List NodeSpec := [([0,1,2,3,5,22,80],[0],[0,1]),([0,1,2,3,5,22,95],[],[0]),([0,1,2,3,4,21,83],[0],[0]),([1,2,3,4,23,83,126],[34],[0]),([0,1,2,3,4,23,80],[0],[0]),([0,1,2,3,4,23,109],[],[0]),([0,1,2,3,4,83,109],[],[0]),([0,1,2,3,4,5,109],[2,3,16],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_41 = true := by decide +kernel
def v0Block6_42 : List NodeSpec := [([1,2,3,4,5,6,80],[0],[0,1,2]),([1,2,3,4,5,9,80],[0],[0]),([1,2,3,4,5,11,80],[0],[0]),([0,1,2,3,5,13,80],[],[0]),([1,2,3,4,5,14,80],[0],[0]),([1,2,3,4,5,80,82],[0],[0]),([1,2,3,4,5,80,122],[37,62,75,76],[0,1]),([0,2,3,4,5,114],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_42 = true := by decide +kernel
def v0Block6_43 : List NodeSpec := [([0,1,2,3,4,5,114],[0],[0]),([0,2,3,4,5,80,114],[2],[0,1]),([0,2,3,4,5,80,115],[1,44,101],[0,1]),([0,1,2,3,4,5,116],[0,3,16],[0,1,2]),([0,1,3,4,5,117],[],[0,1]),([0,1,2,3,4,5,117],[],[0]),([0,1,3,4,5,80,117],[3],[0]),([0,1,3,4,5,80,113],[4,8,44],[0,1,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_43 = true := by decide +kernel
def v0Block6_44 : List NodeSpec := [([0,1,2,3,4,80,93],[0,1,8,102],[0,1]),([0,2,3,4,5,83,114],[],[0]),([0,1,3,4,5,83,117],[],[0]),([0,1,2,3,5,80,94],[],[0]),([0,2,3,4,5,83,241],[],[0]),([0,1,3,4,5,83,147],[],[0]),([0,1,2,3,4,83,190],[0],[0]),([0,1,2,3,5,34,95],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_44 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_44 = true := by decide +kernel
def v0Block6_45 : List NodeSpec := [([0,1,2,3,4,32,83],[0],[0]),([0,1,2,3,4,5,205],[],[0]),([0,1,2,3,4,5,206],[0],[0,2]),([0,1,2,3,4,5,207],[16],[0]),([0,2,3,4,5,36,264],[109],[0]),([0,2,3,4,5,264,265],[],[0]),([0,2,3,4,5,264,266],[],[0]),([0,2,3,4,5,20,264],[1,87,107,109],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_45 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_45 = true := by decide +kernel
def v0Block6_46 : List NodeSpec := [([0,2,3,4,21,264],[65,110],[0,1,4,7]),([0,2,3,4,5,21,264],[1,87,107,109],[0,1]),([0,2,3,4,5,22,264],[],[0]),([0,2,3,4,23,264],[],[0]),([0,2,3,4,5,23,264],[],[0]),([0,2,3,4,5,246,264],[87,104,107,109],[0,1]),([0,2,3,4,5,242,264],[87],[0]),([0,2,3,4,5,247,264],[87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_46 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_46 = true := by decide +kernel
def v0Block6_47 : List NodeSpec := [([0,2,3,4,5,243,264],[],[0]),([2,3,4,5,84,121,264],[11,104],[0]),([0,2,3,4,5,70,264],[],[0]),([0,2,3,4,5,30,264],[44],[0]),([0,2,3,4,21,121,264],[87],[0]),([0,2,3,4,23,121,264],[87],[0]),([0,2,3,4,5,31,264],[107,109],[0,1]),([0,2,3,4,5,142,264],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_47 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_47 = true := by decide +kernel
def v0Block6_48 : List NodeSpec := [([0,2,3,4,5,253,264],[87],[0]),([0,2,3,4,5,126,264],[],[0]),([0,1,2,3,21,36,121],[],[0,4]),([0,1,2,3,5,36,142],[],[0,4]),([0,1,2,3,5,36,253],[3],[0,4]),([0,1,2,3,4,5,314],[],[0]),([0,1,2,3,4,5,272],[0,16],[0]),([1,2,3,4,5,7,70],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_48 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_48 = true := by decide +kernel
def v0Block6_49 : List NodeSpec := [([1,2,3,4,5,8,70],[],[0]),([1,2,3,4,5,12,70],[],[0]),([1,2,3,4,5,70,96],[],[0]),([0,1,2,3,4,5,265],[],[0]),([0,1,2,3,4,5,268],[],[0]),([0,1,2,3,4,5,269],[],[0]),([0,1,2,3,4,5,270],[],[0]),([0,1,2,3,4,5,271],[],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_49 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_49 = true := by decide +kernel
def v0Block6_50 : List NodeSpec := [([0,1,2,3,4,5,259],[0,2],[0]),([0,2,3,4,5,70,267],[],[0]),([0,2,3,4,5,69,121],[1,2],[0]),([1,2,3,4,5,121,122],[0,37],[0]),([0,2,3,4,5,121,128],[1],[0]),([0,1,3,4,5,121,132],[54],[0]),([0,1,2,3,5,20,142],[],[0,1]),([0,1,2,3,5,20,253],[0],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_50 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_50 = true := by decide +kernel
def v0Block6_51 : List NodeSpec := [([0,1,2,3,4,23,121],[0,99],[0]),([1,2,3,4,21,121,139],[0],[0]),([0,2,3,4,21,89,121],[96],[0]),([0,1,3,4,21,107,121],[97],[0]),([0,1,3,4,21,108,121],[98],[0]),([0,1,2,3,21,23,121],[],[0]),([0,1,2,3,4,21,253],[0],[0]),([0,1,2,3,4,21,274],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_51 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_51 = true := by decide +kernel
def v0Block6_52 : List NodeSpec := [([0,1,2,3,4,121,274],[0],[0]),([0,2,3,4,5,89,121],[],[0]),([0,1,3,4,5,108,121],[57],[0]),([0,1,2,3,4,5,274],[0,2],[0]),([0,1,2,3,4,21,121],[0,95],[0]),([0,1,2,3,4,5,318],[],[0]),([1,2,3,4,23,121,217],[],[0]),([0,1,2,3,23,121,142],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_52 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_52 = true := by decide +kernel
def v0Block6_53 : List NodeSpec := [([0,1,2,3,4,23,253],[],[0]),([0,1,2,3,23,121,253],[],[0]),([1,2,3,4,5,121,217],[0,59],[0]),([0,1,2,3,5,23,142],[0],[0]),([0,1,2,3,5,23,253],[],[0]),([0,2,3,4,5,121,245],[1,2],[0]),([0,1,3,4,5,121,136],[],[0]),([0,1,2,3,5,31,142],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_53 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_53 = true := by decide +kernel
def v0Block6_54 : List NodeSpec := [([0,1,2,3,4,33,121],[0,84],[0]),([1,2,3,4,5,139,142],[],[0]),([0,1,2,3,4,5,242],[0],[0,2]),([0,1,2,3,4,5,260],[],[0]),([0,1,2,3,4,5,261],[],[0]),([0,1,2,3,5,13,253],[],[0]),([0,1,2,3,4,5,279],[0],[0,2]),([0,1,2,3,4,5,247],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_54 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_54 = true := by decide +kernel
def v0Block6_55 : List NodeSpec := [([0,1,2,3,4,5,278],[],[0]),([0,1,2,3,4,233,253],[],[0]),([0,2,3,4,5,253,267],[88],[0]),([0,1,2,3,5,126,253],[],[0]),([0,2,3,4,5,126,267],[],[0]),([0,2,3,4,5,121,198],[1,2],[0]),([0,1,2,3,4,121,125],[0],[0]),([1,2,3,4,5,122,123],[37],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_55 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_55 = true := by decide +kernel
def v0Block6_56 : List NodeSpec := [([1,2,3,4,5,122,124],[],[0]),([1,2,3,4,5,98,122],[],[0]),([1,2,3,4,5,111,122],[],[0]),([1,2,3,4,5,20,122],[0,37,75,76],[0,1]),([1,2,3,4,21,122],[],[0,1]),([1,2,3,4,5,21,122],[37,75,76],[0,1]),([1,2,3,4,5,22,122],[],[0]),([1,2,3,4,23,122],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_56 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_56 = true := by decide +kernel
def v0Block6_57 : List NodeSpec := [([1,2,3,4,5,23,122],[],[0]),([1,2,3,4,5,34,122],[],[0]),([1,2,3,4,5,122,126],[37],[0]),([0,1,2,3,4,5,123],[118],[0]),([0,1,2,3,4,5,124],[],[0,2]),([0,1,2,3,4,5,111],[],[0]),([0,1,2,3,4,21,122],[],[0]),([0,1,2,3,4,23,122],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_57 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_57 = true := by decide +kernel
def v0Block6_58 : List NodeSpec := [([2,3,4,5,122,128],[],[0]),([1,2,3,4,5,122,128],[],[0]),([2,3,4,5,20,122,128],[37,119],[0,1]),([2,3,4,5,122,130],[],[0]),([2,3,4,5,20,122,130],[120],[0,1]),([1,2,3,4,5,122,131],[1,75,76],[0,1,2]),([1,3,4,5,122,132],[],[0,4]),([1,2,3,4,5,122,132],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_58 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_58 = true := by decide +kernel
def v0Block6_59 : List NodeSpec := [([1,3,4,5,20,122,132],[75,121],[0,4]),([1,3,4,5,122,133],[],[0]),([1,3,4,5,20,122,133],[117,122],[0,7]),([1,2,3,4,5,39,122],[8,37,76],[0,4]),([1,2,3,4,20,21,122],[],[0,1]),([1,2,3,5,20,21,122],[],[0,4,7]),([1,2,3,5,20,22,122],[62],[0,1]),([1,2,3,4,20,23,122],[62],[0,1,4,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_59 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_59 = true := by decide +kernel
def v0Block6_60 : List NodeSpec := [([0,1,3,4,5,122,133],[],[0]),([1,2,3,4,5,127,128],[],[0]),([1,2,3,4,5,127,131],[124,125],[0,1]),([1,3,4,5,127,133],[],[0]),([1,3,4,5,20,127,133],[126,127],[0,2,4,7]),([1,2,3,4,5,39,127],[123,125],[0,4]),([1,2,3,4,20,21,127],[],[0,2]),([1,2,3,5,20,21,127],[],[0,4,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_60 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_60 = true := by decide +kernel
def v0Block6_61 : List NodeSpec := [([1,2,3,5,20,22,127],[0],[0,4,7]),([1,2,3,4,20,23,127],[0],[0,2]),([1,2,3,4,5,22,127],[],[0]),([1,2,3,4,5,23,127],[],[0]),([1,2,3,4,5,122,127],[],[0]),([0,2,3,4,5,20,245],[2,129],[0,2,4,7]),([0,1,3,4,5,20,136],[3],[0,2,4,7]),([1,2,3,4,20,21,138],[],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_61 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_61 = true := by decide +kernel
def v0Block6_62 : List NodeSpec := [([1,2,3,4,20,21,139],[],[0,2]),([0,1,3,4,20,21,107],[],[0,2]),([0,1,3,4,20,21,108],[],[0,2]),([0,1,2,3,4,21,22],[0],[0]),([0,1,2,3,20,21,22],[],[0,4,5]),([0,1,2,3,4,20,23],[0],[0,2]),([0,1,2,3,4,325],[],[0,1,2]),([0,1,2,3,4,20,325],[],[0,2,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_62 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_62 = true := by decide +kernel
def v0Block6_63 : List NodeSpec := [([0,1,2,3,4,21,325],[],[0,1,2]),([1,2,3,4,5,20,139],[55,63,64],[0,2,4,7]),([0,1,2,3,4,5,325],[0,2,3,16],[0,2,4,5]),([0,1,2,3,5,22,23],[],[0]),([0,1,2,3,20,22,23],[],[0]),([0,1,2,3,5,20,21],[],[0,4,5]),([1,2,3,4,5,88,138],[137,138],[0,1]),([2,3,4,5,89,138],[96],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_63 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_63 = true := by decide +kernel
def v0Block6_64 : List NodeSpec := [([1,2,3,4,5,89,138],[],[0]),([2,3,4,5,21,89,138],[136],[0,1]),([1,3,4,5,107,138],[97,137],[0]),([1,3,4,5,21,107,138],[139,140],[0,4]),([1,2,3,4,5,35,138],[136,138],[0]),([1,3,4,5,108,138],[98],[0]),([1,2,3,4,5,108,138],[],[0]),([1,3,4,5,21,108,138],[137,141],[0,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_64 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_64 = true := by decide +kernel
def v0Block6_65 : List NodeSpec := [([1,2,3,4,21,22,138],[0],[0]),([1,2,3,5,21,23,138],[0],[0]),([1,2,3,4,5,23,138],[],[0]),([1,2,3,4,5,22,138],[],[0]),([1,2,3,4,5,21,139],[0,55,63,64],[0,1]),([1,2,3,4,5,138,139],[0,95],[0]),([0,2,3,4,5,89,94],[1,142,143],[0,1]),([0,2,3,4,5,21,241],[2,144],[0,1,2,4,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_65 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_65 = true := by decide +kernel
def v0Block6_66 : List NodeSpec := [([0,1,3,4,5,94,108],[8,57,145],[0]),([0,1,3,4,5,21,147],[3],[0,1,2,4,7]),([1,2,3,4,5,139,140],[],[0]),([1,2,3,4,5,139,141],[55],[0]),([1,2,3,4,5,72,139],[],[0]),([1,2,3,4,5,45,139],[],[0]),([1,2,3,4,5,22,139],[],[0]),([1,2,3,4,5,23,139],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_66 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_66 = true := by decide +kernel
def v0Block6_67 : List NodeSpec := [([1,2,3,4,5,126,139],[55],[0]),([1,2,3,4,5,34,139],[],[0]),([0,1,2,3,4,5,140],[],[0,2]),([0,1,2,3,4,5,141],[147],[0]),([0,1,2,3,4,5,72],[],[0]),([2,3,4,5,89,139],[],[0]),([1,2,3,4,5,89,139],[],[0]),([2,3,4,5,21,89,139],[55,96],[0,1,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_67 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_67 = true := by decide +kernel
def v0Block6_68 : List NodeSpec := [([1,3,4,5,108,139],[],[0]),([1,2,3,4,5,108,139],[],[0]),([1,3,4,5,21,108,139],[63,98],[0,2,4,7]),([1,2,3,4,21,22,139],[95],[0]),([1,2,3,5,21,23,139],[95],[0]),([1,2,3,4,21,34,139],[95],[0]),([0,1,2,3,4,21,149],[],[0]),([0,1,2,3,21,22,23],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_68 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_68 = true := by decide +kernel
def v0Block6_69 : List NodeSpec := [([0,1,2,3,4,5,262],[],[0,2]),([0,2,3,4,5,263],[],[0]),([0,1,2,3,4,5,263],[],[0]),([0,2,3,4,5,149,263],[2],[0]),([0,1,2,3,4,5,156],[],[0]),([0,1,2,3,4,23,149],[],[0]),([0,2,3,4,5,22,263],[],[0]),([0,1,2,3,4,5,151],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_69 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_69 = true := by decide +kernel
def v0Block6_70 : List NodeSpec := [([0,1,2,3,4,5,152],[152],[0]),([0,1,2,3,4,5,153],[],[0,5]),([0,1,2,4,5,22,335],[],[0]),([0,1,2,3,4,22,325],[],[0]),([0,1,2,3,4,23,325],[],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_70 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_70 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9 ++ v0Block6_10 ++ v0Block6_11 ++ v0Block6_12 ++ v0Block6_13 ++ v0Block6_14 ++ v0Block6_15 ++ v0Block6_16 ++ v0Block6_17 ++ v0Block6_18 ++ v0Block6_19 ++ v0Block6_20 ++ v0Block6_21 ++ v0Block6_22 ++ v0Block6_23 ++ v0Block6_24 ++ v0Block6_25 ++ v0Block6_26 ++ v0Block6_27 ++ v0Block6_28 ++ v0Block6_29 ++ v0Block6_30 ++ v0Block6_31 ++ v0Block6_32 ++ v0Block6_33 ++ v0Block6_34 ++ v0Block6_35 ++ v0Block6_36 ++ v0Block6_37 ++ v0Block6_38 ++ v0Block6_39 ++ v0Block6_40 ++ v0Block6_41 ++ v0Block6_42 ++ v0Block6_43 ++ v0Block6_44 ++ v0Block6_45 ++ v0Block6_46 ++ v0Block6_47 ++ v0Block6_48 ++ v0Block6_49 ++ v0Block6_50 ++ v0Block6_51 ++ v0Block6_52 ++ v0Block6_53 ++ v0Block6_54 ++ v0Block6_55 ++ v0Block6_56 ++ v0Block6_57 ++ v0Block6_58 ++ v0Block6_59 ++ v0Block6_60 ++ v0Block6_61 ++ v0Block6_62 ++ v0Block6_63 ++ v0Block6_64 ++ v0Block6_65 ++ v0Block6_66 ++ v0Block6_67 ++ v0Block6_68 ++ v0Block6_69 ++ v0Block6_70
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩,v0Test6_10⟩,v0Test6_11⟩,v0Test6_12⟩,v0Test6_13⟩,v0Test6_14⟩,v0Test6_15⟩,v0Test6_16⟩,v0Test6_17⟩,v0Test6_18⟩,v0Test6_19⟩,v0Test6_20⟩,v0Test6_21⟩,v0Test6_22⟩,v0Test6_23⟩,v0Test6_24⟩,v0Test6_25⟩,v0Test6_26⟩,v0Test6_27⟩,v0Test6_28⟩,v0Test6_29⟩,v0Test6_30⟩,v0Test6_31⟩,v0Test6_32⟩,v0Test6_33⟩,v0Test6_34⟩,v0Test6_35⟩,v0Test6_36⟩,v0Test6_37⟩,v0Test6_38⟩,v0Test6_39⟩,v0Test6_40⟩,v0Test6_41⟩,v0Test6_42⟩,v0Test6_43⟩,v0Test6_44⟩,v0Test6_45⟩,v0Test6_46⟩,v0Test6_47⟩,v0Test6_48⟩,v0Test6_49⟩,v0Test6_50⟩,v0Test6_51⟩,v0Test6_52⟩,v0Test6_53⟩,v0Test6_54⟩,v0Test6_55⟩,v0Test6_56⟩,v0Test6_57⟩,v0Test6_58⟩,v0Test6_59⟩,v0Test6_60⟩,v0Test6_61⟩,v0Test6_62⟩,v0Test6_63⟩,v0Test6_64⟩,v0Test6_65⟩,v0Test6_66⟩,v0Test6_67⟩,v0Test6_68⟩,v0Test6_69⟩,v0Test6_70⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([1,2,3,4,5,10,15],[0,1,3,5,6,7,8],[0]),([1,2,3,4,5,10,83],[0,1,3,8,10,11,12],[0,4]),([0,1,2,3,4,5,10,20],[0,3,8,14,15],[0,4]),([0,1,2,3,4,5,10,21],[0,3,8,14,15],[0,4]),([0,1,2,3,4,5,10,22],[0,3,8],[0,4]),([0,1,2,3,4,5,24],[0,2,3,8,16,17,18,19],[0,4]),([0,1,2,3,4,5,25],[2,8,16,20,21,22],[0,4]),([0,1,2,3,4,5,10,25],[8,14],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([0,1,2,3,4,5,26],[2,8,16,23,24,25],[0,4]),([0,1,2,3,4,5,10,26],[8,15],[0]),([0,1,2,3,4,5,27],[0,2,3,8,16,27,28,29],[0]),([1,2,3,4,5,13,15],[0,1,6],[0,1]),([1,2,3,4,5,13,83],[0,1,11],[0,1]),([0,2,3,4,5,189],[30,38,41,42,43],[0,1]),([0,2,3,4,5,13,189],[2,30,38,41,43],[0,1]),([0,1,2,3,4,5,13,17],[0,3,46],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([0,1,2,3,4,5,13,36],[8,40,47],[0]),([0,1,2,3,4,5,13,37],[40,49],[0,4]),([0,1,2,3,4,5,13,38],[0,3,51],[0,4]),([0,1,2,3,4,5,13,25],[3,8,20,22,38],[0]),([0,1,2,3,4,5,58],[0,2,3,16,22,52],[0]),([0,1,2,3,4,5,13,58],[3,22],[0]),([0,1,2,3,4,5,13,20],[0,38,39,40,53],[0,1]),([0,1,2,3,4,5,13,21],[0,38,39,40,56],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,1,2,3,4,5,13,22],[0,58],[0]),([0,1,2,3,4,5,13,23],[0,60],[0]),([0,1,2,3,4,5,125],[0,2,3,16,61,62],[0,1]),([0,1,2,3,4,5,13,125],[0,61],[0]),([0,1,2,3,4,5,94],[2,3,16,65],[0,1]),([0,1,2,3,4,5,13,94],[38,39,40,65],[0,1]),([0,1,2,3,4,5,126],[2,3,16],[0,1,4,7]),([0,1,2,3,4,5,13,126],[38],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,1,2,3,4,5,190],[0,2,3,16,70],[0,1]),([0,1,2,3,4,5,13,190],[0,36],[0]),([1,2,3,4,5,15,121],[0,1,6],[0,1]),([0,1,2,3,4,5,15,17],[0,3,8],[0,4]),([0,1,2,3,4,5,15,36],[0,3,71],[0]),([0,1,2,3,4,5,15,38],[0,3],[0,4]),([0,1,2,3,4,5,47],[0,2,3,5,7,16,26,72,73],[0,4]),([0,1,2,3,4,5,15,47],[0,3,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,3,4,5,15,26],[3,8,25,71],[0]),([0,1,2,3,4,5,15,20],[0,5,6,71],[0,1]),([0,1,2,3,4,5,15,21],[0,5,6,71],[0,1]),([0,1,2,3,4,5,15,22],[0],[0]),([0,1,2,3,4,5,15,23],[0],[0]),([0,1,2,3,4,5,31],[2,3,16,77],[0,1]),([0,1,2,3,4,5,15,31],[5,6,71],[0,1]),([0,1,2,3,4,5,32],[0,2,3,16,31,79,80],[0,1,4,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,2,3,4,5,15,32],[0,5,6,71],[0,1]),([0,1,2,3,4,5,33],[0,2,3,16,84,85],[0,1,4,7]),([0,1,2,3,4,5,15,33],[0],[0]),([0,1,2,3,4,5,34],[2,3,16,32,86],[0,1]),([0,1,2,3,4,5,15,34],[],[0]),([1,2,3,4,5,83,121],[0,1,11],[0,1]),([0,1,2,3,4,5,17,83],[0,3],[0,4]),([0,1,2,3,4,5,36,83],[0,3,89],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([0,1,2,3,4,5,29,83],[3,8,89,91],[0,4]),([0,1,2,3,4,5,99],[0,2,3,10,12,16,90,92,93],[0,4]),([0,1,2,3,4,5,83,99],[0,3,10],[0,4]),([0,1,2,3,4,5,20,83],[0,10,11,89],[0,1]),([0,1,2,3,4,21,83],[0,33,65,95],[0,1]),([0,1,2,3,4,5,21,83],[0,10,11,89,95],[0,1]),([0,1,2,3,4,5,22,83],[0],[0]),([0,1,2,3,4,23,83],[0,34,99,100],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([0,1,2,3,4,5,23,83],[0,99],[0]),([0,1,2,3,4,5,80],[0,2,3,16],[0,1,4]),([0,1,2,3,4,5,80,83],[0,10,11,89],[0,1]),([0,1,2,3,4,5,83,94],[10,11,89],[0,1]),([0,1,2,3,4,5,34,83],[],[0]),([0,1,2,3,4,5,95],[0,2,3,16,103],[0,1,4,7]),([0,1,2,3,4,5,83,95],[0],[0]),([0,2,3,4,5,264],[87,104,107,108,109],[0,1,4,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([0,2,3,4,5,121,264],[2,87,104,107,109],[0,1]),([0,1,2,3,4,5,36,121],[47,106],[0,4]),([0,1,2,3,4,5,70],[0,2,3,16,112,113],[0,4]),([0,1,2,3,4,5,70,121],[3,112],[0,4]),([0,1,2,3,4,5,30,121],[3,8,104,112,114],[0,4]),([0,1,2,3,4,5,20,121],[0,53,104,105,106],[0,1]),([0,1,2,3,4,21,121],[0,65,95],[0,1,4,7]),([0,1,2,3,4,5,21,121],[0,56,104,105,106],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([0,1,2,3,4,5,22,121],[0,58],[0]),([0,1,2,3,4,23,121],[0,99,100],[0]),([0,1,2,3,4,5,23,121],[0,60],[0]),([0,1,2,3,4,5,31,121],[77,104,105,106],[0,1]),([0,1,2,3,4,5,142],[0,2,3,16,65,95],[0,1,4,7]),([0,1,2,3,4,5,121,142],[0,65],[0]),([0,1,2,3,4,5,253],[0,2,3,16],[0,1,4,7]),([0,1,2,3,4,5,121,253],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([0,1,2,3,4,5,121,126],[104],[0]),([1,2,3,4,5,122],[37,62,75,76,117],[0,1,2,3,4,7]),([0,1,2,3,4,5,122],[0,2,3,16,37,61,62,75,76],[0,1]),([1,2,3,4,5,20,122],[0,37,62,75,76],[0,1]),([0,1,2,3,4,5,20,122],[0,61,62],[0,1,2,4,7]),([1,2,3,4,5,20,127],[1,61,123,124,125],[0,1,2,4,7]),([0,1,2,3,4,5,20,31],[0,53,77,115,116,128],[0,1,2,4,7]),([0,1,2,3,4,20,21],[],[0,1,2,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([0,1,2,3,4,5,20,21],[53,56,62,95,115,116,131,132],[0,2,4,5]),([0,1,2,3,5,20,22],[0,62,133],[0,2,4,5]),([0,1,2,3,4,5,20,22],[58,133,134,135],[0,2,4,5]),([0,1,2,3,4,5,22],[0,2,3,16,134,135],[0,2,4,5]),([1,2,3,4,5,21,138],[1,65,95,136,137,138],[0,1,4,7]),([0,1,2,3,4,5,21,94],[0,56,65,95,131,132],[0,1,4,7]),([1,2,3,4,5,139],[55,63,64,95,146],[0,1,2,3,4,7]),([0,1,2,3,4,5,139],[0,2,3,16,55,63,64,65,95],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([1,2,3,4,5,21,139],[0,55,63,64,95],[0,1,2,4,7]),([0,1,2,3,4,5,21,139],[0,65,95],[0,2,4,7]),([0,1,2,3,4,21,22],[0,95,133],[0,2,4,5]),([0,1,2,3,4,5,21,22],[58,133,134,135],[0,2,4,5]),([0,1,2,3,4,5,149],[0,2,3,16,133,149],[0,1]),([0,1,2,3,4,5,22,149],[0,58,133],[0]),([0,1,2,3,4,5,22,34],[0,86],[0]),([0,1,2,3,4,5,150],[0,2,3,16,134,151],[0,2,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([0,1,2,3,4,5,22,150],[3,134],[0,4]),([0,1,2,3,4,5,22,154],[3,134,135],[0,4]),([0,1,2,3,4,22,23],[],[0,2]),([0,1,2,3,4,5,22,23],[],[0]),([0,1,2,3,4,5,20],[0,2,3,16,53,62,115,116],[0,2,4,5]),([0,1,2,3,4,5,21],[0,2,3,16,56,95,131,132],[0,2,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,2,3,4,5,10],[0,1,2,3,4,8,14,15,16],[0,4]),([0,1,2,3,4,5,13],[0,1,2,3,16,38,39,40,45],[0,1]),([0,1,2,3,4,5,15],[0,1,2,3,5,6,7,16,71],[0,1,4,7]),([0,1,2,3,4,5,83],[0,1,2,3,10,11,12,16,89],[0,1,4,7]),([0,1,2,3,4,5,121],[0,1,2,3,16,104,105,106,111],[0,1,4,7]),([0,1,2,3,4,5,20],[0,2,3,16,53,61,62,115,116,130],[0,1,2,3,4,5]),([0,1,2,3,4,5,21],[0,2,3,16,56,65,95,131,132,148],[0,1,2,3,4,5]),([0,1,2,3,4,5,22],[0,2,3,16,58,133,134,135,149,150],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := v0Test8_0
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,16],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := v0Test9_0
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 10 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,16,18),(VAR 2,24,28),(VAR 3,20,28),(VAR 4,1,17),(VAR 5,3,35)]) (by decide +kernel) v0Bucket9Ok (by decide +kernel)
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

def fn (x : Fin 6 → Bool) := (30082727935 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [6,3]⟩, ⟨.or, [7,2]⟩, ⟨.and, [5,8]⟩, ⟨.and, [2,3]⟩, ⟨.or, [10,5]⟩, ⟨.or, [11,1]⟩, ⟨.or, [12,0]⟩, ⟨.and, [4,13]⟩, ⟨.or, [9,14]⟩, ⟨.not, [15]⟩], 16⟩
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

theorem lower (s : Nat) (has : HasCircuitSize 6 fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G true (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 10 ≤ C.gates.countP isBin at cnt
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
end PEqualNP.Outside.V_meta_77090__k11_aux
theorem PEqualNP.Outside.V_meta_77090__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30082727935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30082727935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_77090__k11_aux.GraphWideHeader.upper, PEqualNP.Outside.V_meta_77090__k11_aux.GraphWideHeader.lower⟩
