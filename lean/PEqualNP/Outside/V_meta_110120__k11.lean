import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110120__k11_aux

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
def v2R : List Nat := varsOf 102
def v2G : Nat := 0xfffffffffcfcfcfcc0c0c0c000000000fffffffffcfcfcfcc0c0c0c000000000
def v2Pos : List Nat := [66,68,38,96,66,96,70,38,38,38,68,66]
def v2Neg : List Nat := [64,64,6,32,2,64,6,32,36,34,6,0]
def v2Mask : Nat := fullMask 12
def v2Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3029,1620),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1990,1348),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,940,904),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,3195,35)]
def v2Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(0,0,3),(1,0,3),(2,0,3),(3,0,3),(1,2,6),(2,2,6),(1,1,7),(2,1,7),(0,1,8),(3,1,8)]
def v2W : BT Decor := buildWiresBT 5 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(2,5)],[(1,2)],[(1,5)],[(2,5),(1,2)],[(2,5),(1,5)]]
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
def v2Block3_0 : List NodeSpec := [([2,3,4,5],[],[0]),([0,1,3,11],[],[0]),([0,1,3,12],[],[0]),([0,2,3,13],[],[0]),([0,2,3,14],[],[0]),([0,2,3,15],[],[0]),([0,2,3,16],[],[0])]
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
def v2Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0]),([0,1,2,3,5],[],[0]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0,1]),([0,1,2,3,8],[],[0,1]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0])]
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
lemma v2Bound : Lower v2R v2G 6 := lower_of_forestBT (essPairs := [(VAR 1,36,38),(VAR 2,34,38),(VAR 5,6,38),(VAR 6,2,66)]) (by decide +kernel) v2Bucket5Ok (by decide +kernel)
def v3R : List Nat := varsOf 112
def v3G : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def v3Pos : List Nat := [80,96,48,48,96,80]
def v3Neg : List Nat := [64,64,16,32,32,16]
def v3Mask : Nat := fullMask 6
def v3Base : List Decor := [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,45,36),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,30,24),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,51,3)]
def v3Steps : List (Nat × Nat × Nat) := []
def v3W : BT Decor := buildWiresBT 2 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(5,6)],[(4,5)],[(4,6)],[(5,6),(4,5)],[(5,6),(4,6)]]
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
lemma v3Bound : Lower v3R v3G 4 := lower_of_forestBT (essPairs := [(VAR 4,32,48),(VAR 5,16,48),(VAR 6,16,80)]) (by decide +kernel) v3Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 114
def v4G : Nat := 0xffffffffffff0000cccc000000000000ffffffffffff0000cccc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,48,50)]) (by decide +kernel) v3Bound
def v5R : List Nat := varsOf 116
def v5G : Nat := 0xffffffffffff0000f0f0000000000000ffffffffffff0000f0f0000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,48,52)]) (by decide +kernel) v3Bound
def v1R : List Nat := varsOf 118
def v1G : Nat := 0xfffffffffcfc0000c0c0000000000000fffffffffcfc0000c0c0000000000000
def v1Pos : List Nat := [82,84,54,54,84,54,96,96,82,82,96,54,98,84,96,100,112,54,114,82,98,82,86,98,98,100]
def v1Neg : List Nat := [80,80,50,52,68,38,64,66,66,18,32,20,34,20,34,68,80,22,50,50,66,16,70,64,2,36]
def v1Mask : Nat := fullMask 26
def v1Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x1fe1b2d,0x15e53a4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x242a83e,0x242a838),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x6f2b3f,0x2f2a0f),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x397dcec,0x20c542c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x3fdf7d3,0xd181d3)]
def v1Steps : List (Nat × Nat × Nat) := [(0,0,3),(2,0,3),(0,1,2),(3,1,2),(2,1,6),(0,2,5),(2,2,5),(0,2,6),(2,2,6),(0,3,4),(1,3,4),(2,3,4),(3,3,4),(0,4,5),(1,4,5),(2,4,5),(3,4,5),(0,4,6),(1,4,6),(2,4,6),(3,4,6),(0,0,4),(2,1,26),(0,2,26),(2,2,26),(1,3,26),(2,3,26),(1,5,26),(0,2,32),(2,2,32),(2,0,4),(1,0,14),(2,0,14),(2,1,14),(0,2,14),(2,2,14),(2,0,17),(0,2,17),(2,2,17),(0,2,37),(2,2,37),(2,3,37),(2,1,18),(2,2,18),(0,1,19),(0,2,19),(2,0,21),(0,2,35),(2,2,35),(1,3,35),(0,2,9),(2,2,55),(2,1,12),(2,1,22),(2,1,25),(2,2,25),(0,2,27),(2,2,61),(2,1,28),(1,3,28),(2,3,28),(2,1,46),(2,2,46),(2,2,36),(0,2,38),(0,3,40),(2,0,39),(3,0,15),(0,1,15),(3,1,15),(0,2,15),(3,0,75),(0,1,75),(2,2,15),(3,2,15),(3,14,15),(2,2,16),(2,0,78),(2,1,51)]
def v1W : BT Decor := buildWiresBT 7 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(1,2)]]
def v1Autos : BT (List (Nat × Nat)) := btOfList 1 v1AutoList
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
def v1SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 6,4),some (subcubeFast 0 16,6)]
def v1Slices : BT (Option (Nat × Nat)) := btOfList 2 v1SliceList
def v1Specs : List PoolSpec := [(2,[]),(0,[]),(1,[]),(3,[]),(1,[(0,0,3)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(1,[(2,0,4)]),(3,[(2,0,3),(2,1,6)]),(3,[(0,0,4)]),(3,[(0,0,4),(2,1,26)]),(3,[(0,0,4),(1,3,28)]),(3,[(2,0,4)]),(3,[(0,3,4)]),(3,[(0,3,4),(1,0,14)]),(3,[(0,3,4),(2,0,14)]),(3,[(1,3,4)]),(3,[(1,3,4),(3,0,15)]),(3,[(2,3,4)]),(3,[(3,3,4)])]
def v1Pools : BT (Option BoundPool) := buildPoolsBT 5 v1W v1R v1Slices v1Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Slice3 : Slice v1R v1G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Slice2 : Slice v1R v1G (subcubeFast 0 6) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Slice1 : Slice v1R v1G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Slice0 : Slice v1R v1G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v1R v1G p.1 p.2) v1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v1R v1G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v1Slice0) (forall_cons (fun _ h => by cases h; exact v1Slice1) (forall_cons (fun _ h => by cases h; exact v1Slice2) (forall_cons (fun _ h => by cases h; exact v1Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v1R v1G c) v1Pools := buildPoolsBT_sound v1SlicesOk
def v1Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G (3 - 1) xs.toFinset) v1Empty := trivial
def v1Block3_0 : List NodeSpec := [([3,4,44,69],[],[0]),([3,4,7,33],[],[0]),([3,4,33,77],[],[0])]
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
def v1Block4_0 : List NodeSpec := [([1,2,3,4,32],[],[0]),([1,2,3,4,37],[],[0]),([0,2,3,4,47],[],[0]),([0,1,3,4,48],[],[0]),([0,2,3,4,49],[],[0]),([0,1,3,4,50],[],[0]),([0,2,3,4,55],[8],[0]),([0,2,3,4,56],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_0 = true := by decide +kernel
def v1Block4_1 : List NodeSpec := [([0,2,4,9,14],[],[0]),([0,2,4,9,17],[],[0]),([0,2,3,4,57],[],[0]),([0,2,3,4,58],[],[0]),([0,2,3,4,59],[],[0]),([0,1,3,4,60],[],[0]),([0,2,3,4,61],[10],[0]),([0,2,3,4,62],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_1 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_1 = true := by decide +kernel
def v1Block4_2 : List NodeSpec := [([0,2,3,4,63],[],[0]),([0,1,2,4,64],[11],[0]),([0,1,2,4,65],[],[0]),([0,2,3,4,66],[],[0]),([0,1,3,4,67],[],[0]),([2,3,4,36,38],[],[0]),([1,3,4,36,40],[],[0]),([1,2,3,4,44],[15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_2 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_2 = true := by decide +kernel
def v1Block4_3 : List NodeSpec := [([1,2,3,4,45],[],[0]),([2,3,4,37,38],[],[0]),([1,3,4,37,40],[],[0]),([1,2,3,4,71],[],[0]),([0,1,3,4,40],[],[0]),([1,3,4,40,44],[],[0]),([1,3,4,40,68],[],[0]),([0,1,3,14,75],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_3 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_3 = true := by decide +kernel
def v1Block4_4 : List NodeSpec := [([0,1,2,3,80],[],[0]),([1,2,4,14,32],[],[0]),([0,1,4,14,75],[],[0]),([0,1,2,4,80],[],[0]),([2,3,4,7,32],[],[0]),([2,3,4,8,32],[],[0]),([1,2,3,4,33],[],[0]),([1,2,3,4,34],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_4 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_4 = true := by decide +kernel
def v1Block4_5 : List NodeSpec := [([1,2,4,17,32],[],[0]),([2,3,4,32,73],[],[0]),([2,3,4,32,74],[],[0]),([1,3,4,32,75],[],[0]),([1,3,4,32,79],[],[0]),([1,3,4,72,75],[],[0]),([1,3,4,33,75],[],[0]),([1,3,4,75,76],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_5 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_5 = true := by decide +kernel
def v1Block4_6 : List NodeSpec := [([0,1,3,16,75],[],[0]),([0,1,4,17,75],[],[0]),([1,2,3,4,82],[],[0]),([0,1,3,4,75],[],[0]),([0,2,3,4,83],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_6 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_6 = true := by decide +kernel
def v1Nodes4 : List NodeSpec := v1Block4_0 ++ v1Block4_1 ++ v1Block4_2 ++ v1Block4_3 ++ v1Block4_4 ++ v1Block4_5 ++ v1Block4_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check4 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Nodes4 = true := by
  unfold v1Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v1Test4_0,v1Test4_1⟩,v1Test4_2⟩,v1Test4_3⟩,v1Test4_4⟩,v1Test4_5⟩,v1Test4_6⟩
def v1Bucket4 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 4 xs.toFinset) v1Bucket4 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket3Ok v1Check4
def v1Block5_0 : List NodeSpec := [([1,2,3,4,5,6],[3,4],[0]),([1,2,3,4,5,26],[4],[0]),([0,1,2,3,4,10],[],[0]),([0,1,2,3,4,11],[3,5],[0]),([0,1,2,4,5,14],[1],[0]),([0,1,2,4,5,17],[],[0]),([0,1,2,3,4,18],[2,3],[0]),([0,1,2,3,4,19],[1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_0 = true := by decide +kernel
def v1Block5_1 : List NodeSpec := [([0,1,2,3,4,20],[],[0]),([0,1,2,3,4,21],[],[0]),([1,2,3,4,6,35],[7],[0]),([0,2,3,4,9],[8],[0]),([0,2,3,4,6,9],[2],[0]),([0,1,2,3,4,12],[2,6],[0]),([0,1,2,3,4,13],[2,3,6],[0]),([0,1,2,4,6,14],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_1 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_1 = true := by decide +kernel
def v1Block5_2 : List NodeSpec := [([0,1,2,4,6,17],[1],[0]),([0,1,2,3,4,22],[2],[0]),([0,1,2,3,4,23],[1],[0]),([0,1,2,3,4,24],[],[0]),([0,1,2,3,4,25],[2,3],[0]),([1,2,3,4,26,35],[3,7],[0]),([0,2,3,4,27],[10],[0]),([0,2,3,4,26,27],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_2 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_2 = true := by decide +kernel
def v1Block5_3 : List NodeSpec := [([0,1,2,3,4,28],[2,9],[0]),([0,1,2,3,4,29],[2,3,9],[0]),([0,1,2,3,4,30],[],[0]),([0,1,2,3,4,31],[],[0]),([0,1,2,3,4,52],[],[0]),([0,1,2,3,4,53],[3,12],[0]),([0,1,2,3,4,54],[],[0]),([0,1,2,3,4,46],[2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_3 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_3 = true := by decide +kernel
def v1Block5_4 : List NodeSpec := [([1,2,3,4,14,36],[0,14],[0]),([1,2,3,4,37],[15],[0]),([0,1,2,3,4,37],[],[0]),([1,2,3,4,14,37],[1,15],[0,1]),([0,1,2,3,4,39],[1,2],[0,1]),([0,1,3,4,40],[],[0,1]),([0,1,2,3,4,40],[1,2,13],[0,1]),([0,1,3,4,14,40],[3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_4 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_4 = true := by decide +kernel
def v1Block5_5 : List NodeSpec := [([0,1,2,3,14,15],[],[0]),([0,1,2,4,14,15],[],[0,1]),([0,1,2,4,14,16],[3],[0]),([0,1,2,3,14,17],[3],[0]),([0,1,2,3,4,16],[],[0]),([0,1,2,3,4,17],[],[0]),([1,2,3,4,32],[],[0]),([0,1,2,3,4,32],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_5 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_5 = true := by decide +kernel
def v1Block5_6 : List NodeSpec := [([1,2,3,4,15,32],[1],[0]),([1,2,3,4,15,72],[0,17],[0,1]),([0,1,3,4,75],[],[0,1]),([0,1,2,3,4,75],[1,2,16],[0,1]),([0,1,3,4,15,75],[3],[0,1]),([0,1,2,3,4,78],[1,2],[0,1]),([0,1,2,3,15,16],[3],[0]),([0,1,2,4,15,17],[3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_6 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_6 = true := by decide +kernel
def v1Block5_7 : List NodeSpec := [([0,1,2,3,4,51],[2],[0]),([0,1,2,3,4,70],[],[0]),([0,1,2,3,4,81],[18],[0]),([0,1,2,3,16,17],[],[0]),([0,1,2,4,16,17],[],[0]),([0,1,2,3,4,14],[1,2,3],[0,1]),([0,1,2,3,4,15],[1,2,3],[0,1]),([0,1,2,3,4,41],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_7 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_7 = true := by decide +kernel
def v1Block5_8 : List NodeSpec := [([0,1,2,3,4,42],[19],[0]),([0,1,2,3,4,43],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_8 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_8 = true := by decide +kernel
def v1Nodes5 : List NodeSpec := v1Block5_0 ++ v1Block5_1 ++ v1Block5_2 ++ v1Block5_3 ++ v1Block5_4 ++ v1Block5_5 ++ v1Block5_6 ++ v1Block5_7 ++ v1Block5_8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check5 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Nodes5 = true := by
  unfold v1Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨v1Test5_0,v1Test5_1⟩,v1Test5_2⟩,v1Test5_3⟩,v1Test5_4⟩,v1Test5_5⟩,v1Test5_6⟩,v1Test5_7⟩,v1Test5_8⟩
def v1Bucket5 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 5 xs.toFinset) v1Bucket5 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket4Ok v1Check5
def v1Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0]),([0,1,2,3,4,6],[0,1,2,3,6],[0]),([0,1,2,3,4,26],[0,1,2,3,9],[0]),([0,1,2,3,4,35],[0,1,2,3,7,12],[0]),([0,1,2,3,4,14],[1,2,3,13],[0,1]),([0,1,2,3,4,15],[1,2,3,16],[0,1]),([0,1,2,3,4,16],[1,2,3,18],[0,1]),([0,1,2,3,4,17],[1,2,3,19],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test6_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket5 6 v1Block6_0 = true := by decide +kernel
def v1Nodes6 : List NodeSpec := v1Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check6 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket5 6 v1Nodes6 = true := v1Test6_0
def v1Bucket6 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 6 xs.toFinset) v1Bucket6 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket5Ok v1Check6
def v1Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test7_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket6 7 v1Block7_0 = true := by decide +kernel
def v1Nodes7 : List NodeSpec := v1Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Check7 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket6 7 v1Nodes7 = true := v1Test7_0
def v1Bucket7 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 7 xs.toFinset) v1Bucket7 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket6Ok v1Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 8 := lower_of_forestBT (essPairs := [(VAR 1,52,54),(VAR 2,50,54),(VAR 4,38,54),(VAR 5,22,54),(VAR 6,18,82)]) (by decide +kernel) v1Bucket7Ok (by decide +kernel)
def v6R : List Nat := varsOf 103
def v6G : Nat := 0xfffffffffefefefec0c0c0c000000000fffffffffefefefec0c0c0c000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 7 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,64,65)]) (by decide +kernel) v2Bound
def v7R : List Nat := varsOf 118
def v7G : Nat := 0xffffffffffff0000c0c0000000000000ffffffffffff0000c0c0000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 6 := lift_of (z := 0) (o := 6) (essPairs := [(VAR 1,52,54),(VAR 2,50,54)]) (by decide +kernel) v3Bound
def v9R : List Nat := varsOf 104
def v9G : Nat := 0xffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 4 := carry_of (swaps := [(3,4)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v8R : List Nat := varsOf 105
def v8G : Nat := 0xffffffffffaaffaaff00ff0000000000ffffffffffaaffaaff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,64,65)]) (by decide +kernel) v9Bound
def v10R : List Nat := varsOf 120
def v10G : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,48,56)]) (by decide +kernel) v3Bound
def v12R : List Nat := varsOf 120
def v12G : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,48,56)]) (by decide +kernel) v3Bound
def v11R : List Nat := varsOf 121
def v11G : Nat := 0xffffffffffaa0000ff00000000000000ffffffffffaa0000ff00000000000000
def v11Pos : List Nat := [56,81,57,56,57,56,57,88,81,81,88,96,96,81,97,97,96]
def v11Neg : List Nat := [48,80,49,40,41,24,25,24,17,65,80,64,32,49,65,33,0]
def v11Mask : Nat := fullMask 17
def v11Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xe356,0xe354),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1277,248),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x27ff,9703),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1d87d,0xb01d),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1ff82,0x4e02)]
def v11Steps : List (Nat × Nat × Nat) := [(0,3,4),(2,1,5),(1,3,4),(2,3,4),(3,3,4),(2,2,5),(0,1,7),(0,2,7)]
def v11W : BT Decor := buildWiresBT 4 v11Base v11Steps
def v11AutoList : List (List (Nat × Nat)) := [[]]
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
def v11SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 9,4),some (subcubeFast 0 16,5),some (subcubeFast 1 0,5)]
def v11Slices : BT (Option (Nat × Nat)) := btOfList 2 v11SliceList
def v11Specs : List PoolSpec := [(0,[]),(3,[]),(2,[]),(1,[])]
def v11Pools : BT (Option BoundPool) := buildPoolsBT 2 v11W v11R v11Slices v11Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice3 : Slice v11R v11G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice2 : Slice v11R v11G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice1 : Slice v11R v11G (subcubeFast 0 9) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Slice0 : Slice v11R v11G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v11R v11G p.1 p.2) v11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v11R v11G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v11Slice0) (forall_cons (fun _ h => by cases h; exact v11Slice1) (forall_cons (fun _ h => by cases h; exact v11Slice2) (forall_cons (fun _ h => by cases h; exact v11Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v11R v11G c) v11Pools := buildPoolsBT_sound v11SlicesOk
def v11Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G (4 - 1) xs.toFinset) v11Empty := trivial
def v11Block4_0 : List NodeSpec := [([0,2,3,4,6],[],[0]),([0,1,3,4,10],[],[0]),([0,2,3,4,11],[],[0]),([0,1,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test4_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 4 v11Block4_0 = true := by decide +kernel
def v11Nodes4 : List NodeSpec := v11Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check4 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Empty 4 v11Nodes4 = true := v11Test4_0
def v11Bucket4 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 4 xs.toFinset) v11Bucket4 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11EmptyOk v11Check4
def v11Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,7],[0,1,2,3],[0]),([0,1,2,3,4,8],[0,1],[0]),([0,1,2,3,4,9],[0,1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Test5_0 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket4 5 v11Block5_0 = true := by decide +kernel
def v11Nodes5 : List NodeSpec := v11Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Check5 : checkNodesBT v11W v11G v11Mask v11Pools v11Autos v11Bucket4 5 v11Nodes5 = true := v11Test5_0
def v11Bucket5 : BT (List (List Nat)) := buildBucketsBT v11W v11Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v11G 5 xs.toFinset) v11Bucket5 := buildBucketsBT_sound (by decide) v11Pairs v11WOk v11PoolsOk v11AutosOk v11Bucket4Ok v11Check5
def v11Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 7 := lower_of_forestBT (essPairs := [(VAR 0,80,81),(VAR 3,48,56),(VAR 4,40,56),(VAR 5,24,56),(VAR 6,17,81)]) (by decide +kernel) v11Bucket6Ok (by decide +kernel)
def v14R : List Nat := varsOf 106
def v14G : Nat := 0xffffffffffccffccff00ff0000000000ffffffffffccffccff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,64,66)]) (by decide +kernel) v9Bound
def v13R : List Nat := varsOf 122
def v13G : Nat := 0xffffffffffcc0000ff00000000000000ffffffffffcc0000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 7 := carry_of (swaps := [(0,1)]) (roots2 := v11R) (T2 := v11G) (by decide +kernel) v11Bound
def v16R : List Nat := varsOf 108
def v16G : Nat := 0xfffffffffff0fff0ff00ff0000000000fffffffffff0fff0ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,64,68)]) (by decide +kernel) v9Bound
def v15R : List Nat := varsOf 124
def v15G : Nat := 0xfffffffffff00000ff00000000000000fffffffffff00000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 7 := carry_of (swaps := [(1,2),(0,2)]) (roots2 := v11R) (T2 := v11G) (by decide +kernel) v11Bound
def v17R : List Nat := varsOf 109
def v17G : Nat := 0xfffffffffffafffaff00ff0000000000fffffffffffafffaff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 6 := lift_of (z := 5) (o := 0) (essPairs := [(VAR 0,64,65),(VAR 2,64,68)]) (by decide +kernel) v9Bound
def v18R : List Nat := varsOf 110
def v18G : Nat := 0xfffffffffffcfffcffc0ffc000000000fffffffffffcfffcffc0ffc000000000
def v18Pos : List Nat := [66,68,38,38,40,42,40,38,40,44,42,72,66,72,96,38,98,68,68,96,68,98,98,44,96,70,74,100]
def v18Neg : List Nat := [64,64,34,36,32,34,8,6,10,36,10,8,2,64,32,4,34,6,4,64,36,64,32,12,0,6,10,36]
def v18Mask : Nat := fullMask 28
def v18Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x66194ad,0x60315a4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xa96828e,0xa968288),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x4802f70,0x4800d40),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x9e9c7fc,0x851423c),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf7f7803,0x282003)]
def v18Steps : List (Nat × Nat × Nat) := [(1,0,3),(3,0,3),(1,1,2),(2,1,2),(1,1,6),(1,2,5),(3,2,5),(1,2,6),(3,2,6),(0,3,4),(1,3,4),(2,3,4),(3,3,4),(0,4,5),(1,4,5),(2,4,5),(3,4,5),(0,4,6),(1,4,6),(2,4,6),(3,4,6),(1,0,4),(3,1,26),(1,2,26),(3,2,26),(0,3,26),(3,3,26),(0,5,26),(1,2,32),(3,2,32),(3,0,4),(0,0,15),(3,0,15),(3,1,15),(1,2,15),(3,2,15),(1,0,16),(1,2,16),(3,2,16),(1,1,18),(1,2,18),(1,2,37),(3,2,37),(1,3,37),(3,1,19),(3,2,19),(1,0,20),(1,2,35),(3,2,35),(2,3,35),(1,2,9),(3,2,55),(1,1,13),(1,1,22),(1,2,22),(1,1,25),(1,2,27),(3,2,61),(3,1,28),(0,3,28),(3,3,28),(3,1,48),(3,2,48),(1,1,14),(1,2,68),(2,1,14),(1,2,14),(2,4,71),(2,32,71),(2,2,14),(3,2,14),(3,14,32),(1,0,75),(3,14,15),(1,2,17),(3,2,36),(3,2,38),(3,0,39),(3,1,51)]
def v18W : BT Decor := buildWiresBT 7 v18Base v18Steps
def v18AutoList : List (List (Nat × Nat)) := [[],[(1,2)]]
def v18Autos : BT (List (Nat × Nat)) := btOfList 1 v18AutoList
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
def v18SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,5),some (subcubeFast 4 0,5),some (subcubeFast 6 0,4),some (subcubeFast 8 0,6)]
def v18Slices : BT (Option (Nat × Nat)) := btOfList 2 v18SliceList
def v18Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[]),(1,[(1,0,3)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(1,[(3,0,4)]),(3,[(3,0,3),(1,1,6)]),(3,[(1,0,4)]),(3,[(1,0,4),(3,1,26)]),(3,[(1,0,4),(0,3,28)]),(3,[(3,0,4)]),(3,[(0,3,4)]),(3,[(1,3,4)]),(3,[(1,3,4),(0,0,15)]),(3,[(1,3,4),(3,0,15)]),(3,[(2,3,4)]),(3,[(3,3,4)])]
def v18Pools : BT (Option BoundPool) := buildPoolsBT 5 v18W v18R v18Slices v18Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice3 : Slice v18R v18G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice2 : Slice v18R v18G (subcubeFast 6 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice1 : Slice v18R v18G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Slice0 : Slice v18R v18G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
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
def v18Block3_0 : List NodeSpec := [([3,4,7,33],[],[0]),([3,4,33,69],[],[0]),([3,4,47,81],[],[0])]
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
def v18Block4_0 : List NodeSpec := [([1,2,3,4,32],[],[0]),([0,2,3,4,44],[],[0]),([0,1,3,4,45],[],[0]),([1,2,3,4,37],[],[0]),([0,2,3,4,49],[],[0]),([0,1,3,4,50],[],[0]),([0,2,3,4,55],[8],[0]),([0,2,3,4,56],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_0 = true := by decide +kernel
def v18Block4_1 : List NodeSpec := [([0,2,4,9,15],[],[0]),([0,2,4,9,16],[],[0]),([0,2,3,4,57],[],[0]),([0,2,3,4,58],[],[0]),([0,1,3,4,59],[],[0]),([0,2,3,4,60],[],[0]),([0,2,3,4,61],[],[0]),([0,2,3,4,62],[10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_1 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_1 = true := by decide +kernel
def v18Block4_2 : List NodeSpec := [([0,2,3,4,63],[],[0]),([0,1,2,4,64],[11],[0]),([0,1,2,4,65],[],[0]),([0,2,3,4,66],[],[0]),([0,1,3,4,67],[],[0]),([2,3,4,7,32],[],[0]),([2,3,4,8,32],[],[0]),([1,2,3,4,33],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_2 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_2 = true := by decide +kernel
def v18Block4_3 : List NodeSpec := [([1,2,3,4,34],[],[0]),([1,2,4,15,32],[],[0]),([1,2,4,16,32],[],[0]),([2,3,4,32,68],[],[0]),([2,3,4,32,70],[],[0]),([1,3,4,32,71],[],[0]),([1,3,4,32,74],[],[0]),([1,3,4,71,76],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_3 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_3 = true := by decide +kernel
def v18Block4_4 : List NodeSpec := [([1,3,4,74,76],[],[0]),([1,3,4,33,71],[],[0]),([1,3,4,71,73],[],[0]),([0,1,3,15,71],[],[0]),([0,1,4,15,71],[],[0]),([0,1,4,16,71],[],[0]),([0,1,3,17,71],[],[0]),([1,2,3,4,77],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_4 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_4 = true := by decide +kernel
def v18Block4_5 : List NodeSpec := [([0,1,3,4,71],[],[0]),([0,1,2,3,78],[],[0]),([0,1,2,4,78],[],[0]),([2,3,4,36,38],[],[0]),([1,3,4,36,40],[],[0]),([1,2,3,4,46],[],[0]),([1,2,3,4,47],[16],[0]),([2,3,4,37,38],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_5 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_5 = true := by decide +kernel
def v18Block4_6 : List NodeSpec := [([1,3,4,37,40],[],[0]),([1,2,3,4,82],[],[0]),([0,1,3,4,40],[],[0]),([1,3,4,40,80],[],[0]),([1,3,4,40,47],[],[0]),([0,2,3,4,83],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test4_6 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Block4_6 = true := by decide +kernel
def v18Nodes4 : List NodeSpec := v18Block4_0 ++ v18Block4_1 ++ v18Block4_2 ++ v18Block4_3 ++ v18Block4_4 ++ v18Block4_5 ++ v18Block4_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check4 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket3 4 v18Nodes4 = true := by
  unfold v18Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v18Test4_0,v18Test4_1⟩,v18Test4_2⟩,v18Test4_3⟩,v18Test4_4⟩,v18Test4_5⟩,v18Test4_6⟩
def v18Bucket4 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 4 xs.toFinset) v18Bucket4 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket3Ok v18Check4
def v18Block5_0 : List NodeSpec := [([1,2,3,4,5,6],[3,4],[0]),([1,2,3,4,5,26],[4],[0]),([0,1,2,3,4,10],[],[0]),([0,1,2,3,4,11],[3,5],[0]),([0,1,2,4,5,15],[0],[0]),([0,1,2,4,5,16],[],[0]),([0,1,2,3,4,18],[0,2,3],[0]),([0,1,2,3,4,19],[2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_0 = true := by decide +kernel
def v18Block5_1 : List NodeSpec := [([0,1,2,3,4,20],[],[0]),([0,1,2,3,4,21],[],[0]),([1,2,3,4,6,35],[7],[0]),([0,2,3,4,9],[8],[0]),([0,2,3,4,6,9],[2],[0]),([0,1,2,3,4,12],[2,3,6],[0]),([0,1,2,3,4,13],[2,6],[0]),([0,1,2,4,6,15],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_1 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_1 = true := by decide +kernel
def v18Block5_2 : List NodeSpec := [([0,1,2,4,6,16],[0],[0]),([0,1,2,3,4,22],[2,3],[0]),([0,1,2,3,4,23],[],[0]),([0,1,2,3,4,24],[0],[0]),([0,1,2,3,4,25],[2],[0]),([1,2,3,4,26,35],[3,7],[0]),([0,2,3,4,27],[10],[0]),([0,2,3,4,26,27],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_2 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_2 = true := by decide +kernel
def v18Block5_3 : List NodeSpec := [([0,1,2,3,4,28],[2,9],[0]),([0,1,2,3,4,29],[2,3,9],[0]),([0,1,2,3,4,30],[],[0]),([0,1,2,3,4,31],[],[0]),([0,1,2,3,4,52],[3,12],[0]),([0,1,2,3,4,53],[],[0]),([0,1,2,3,4,48],[2,3],[0]),([0,1,2,3,4,54],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_3 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_3 = true := by decide +kernel
def v18Block5_4 : List NodeSpec := [([1,2,3,4,32],[],[0]),([0,1,2,3,4,32],[],[0]),([1,2,3,4,14,32],[0],[0]),([1,2,3,4,14,76],[1],[0,1]),([0,1,3,4,71],[],[0,1]),([0,1,2,3,4,71],[0,2,13],[0,1]),([0,1,3,4,14,71],[3],[0,1]),([0,1,2,3,4,75],[0,2],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_4 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_4 = true := by decide +kernel
def v18Block5_5 : List NodeSpec := [([0,1,2,3,14,15],[],[0]),([0,1,2,4,14,15],[],[0,1]),([0,1,2,4,14,16],[3],[0,1]),([0,1,2,3,14,17],[3],[0]),([0,1,2,3,4,16],[],[0]),([0,1,2,3,4,17],[],[0]),([1,2,3,4,15,36],[1,15],[0]),([1,2,3,4,37],[16],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_5 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_5 = true := by decide +kernel
def v18Block5_6 : List NodeSpec := [([0,1,2,3,4,37],[],[0]),([1,2,3,4,15,37],[0,16],[0,1]),([0,1,2,3,4,39],[0,2],[0,1]),([0,1,3,4,40],[],[0,1]),([0,1,2,3,4,40],[0,2,14],[0,1]),([0,1,3,4,15,40],[3],[0,1]),([0,1,2,3,15,16],[3],[0]),([0,1,2,4,15,17],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_6 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_6 = true := by decide +kernel
def v18Block5_7 : List NodeSpec := [([0,1,2,3,4,41],[],[0]),([0,1,2,3,4,42],[],[0]),([0,1,2,3,4,43],[17],[0]),([0,1,2,3,16,17],[],[0]),([0,1,2,4,16,17],[],[0]),([0,1,2,3,4,14],[0,2,3],[0,1]),([0,1,2,3,4,15],[0,2,3],[0,1]),([0,1,2,3,4,51],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_7 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_7 = true := by decide +kernel
def v18Block5_8 : List NodeSpec := [([0,1,2,3,4,79],[18],[0]),([0,1,2,3,4,72],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test5_8 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Block5_8 = true := by decide +kernel
def v18Nodes5 : List NodeSpec := v18Block5_0 ++ v18Block5_1 ++ v18Block5_2 ++ v18Block5_3 ++ v18Block5_4 ++ v18Block5_5 ++ v18Block5_6 ++ v18Block5_7 ++ v18Block5_8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check5 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket4 5 v18Nodes5 = true := by
  unfold v18Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨v18Test5_0,v18Test5_1⟩,v18Test5_2⟩,v18Test5_3⟩,v18Test5_4⟩,v18Test5_5⟩,v18Test5_6⟩,v18Test5_7⟩,v18Test5_8⟩
def v18Bucket5 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 5 xs.toFinset) v18Bucket5 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket4Ok v18Check5
def v18Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0]),([0,1,2,3,4,6],[0,1,2,3,6],[0]),([0,1,2,3,4,26],[0,1,2,3,9],[0]),([0,1,2,3,4,35],[0,1,2,3,7,12],[0]),([0,1,2,3,4,14],[0,2,3,13],[0,1]),([0,1,2,3,4,15],[0,2,3,14],[0,1]),([0,1,2,3,4,16],[0,2,3,17],[0,1]),([0,1,2,3,4,17],[0,2,3,18],[0,1])]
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
def v18Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Test7_0 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket6 7 v18Block7_0 = true := by decide +kernel
def v18Nodes7 : List NodeSpec := v18Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Check7 : checkNodesBT v18W v18G v18Mask v18Pools v18Autos v18Bucket6 7 v18Nodes7 = true := v18Test7_0
def v18Bucket7 : BT (List (List Nat)) := buildBucketsBT v18W v18Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v18G 7 xs.toFinset) v18Bucket7 := buildBucketsBT_sound (by decide) v18Pairs v18WOk v18PoolsOk v18AutosOk v18Bucket6Ok v18Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 8 := lower_of_forestBT (essPairs := [(VAR 1,36,38),(VAR 2,34,38),(VAR 3,32,40),(VAR 5,6,38),(VAR 6,2,66)]) (by decide +kernel) v18Bucket7Ok (by decide +kernel)
def v19R : List Nat := varsOf 122
def v19G : Nat := 0xffffffffffff0000ffcc000000000000ffffffffffff0000ffcc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 6 := lift_of (z := 0) (o := 10) (essPairs := [(VAR 1,48,50),(VAR 3,48,56)]) (by decide +kernel) v3Bound
def v20R : List Nat := varsOf 124
def v20G : Nat := 0xffffffffffff0000fff0000000000000ffffffffffff0000fff0000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 6 := lift_of (z := 0) (o := 12) (essPairs := [(VAR 2,48,52),(VAR 3,48,56)]) (by decide +kernel) v3Bound
def v0R : List Nat := varsOf 127
def v0G : Nat := 0xfffffffffffe0000ffc0000000000000fffffffffffe0000ffc0000000000000
def v0Pos : List Nat := [54,81,55,84,54,56,58,56,54,56,54,60,58,81,84,88,88,81,98,96,60,57,96,97,54,82,100,104,112,98,98,98,58,86,90,114,84,84,96,60,57,100,104,112,82,84,97,82,88,96,85,89,55,57,55,54,96,81,81,99,105,101,97,83,92,89,102,106,108,96,85,82,81,55,100,104,83,98,82,84,81,102,106,99,108,105,113,101,97,96,87,91,93,56,112,113,56,96,82,98,55,59,61,56,62,54,116,112,81]
def v0Neg : List Nat := [52,80,53,80,50,48,50,40,38,24,22,52,26,17,20,80,24,65,66,32,44,41,64,33,20,50,36,40,48,34,64,2,42,22,26,50,22,52,34,28,25,68,72,80,80,68,65,66,72,0,69,73,51,49,23,6,48,1,49,67,73,69,1,19,28,25,38,42,44,80,21,19,16,7,4,8,67,50,2,69,64,70,74,35,76,41,49,37,64,65,71,75,77,8,64,80,26,66,16,32,39,51,53,42,46,36,52,16,73]
def v0Mask : Nat := fullMask 109
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10709de91342fe7c410000a22006,0x10701ee892c2fe7c410000a22004),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x33c0c0e728c88d0900fe3041555,0x1b30c0e728c88d0805fa2041550),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7501492865520d422b205104d1d,0x7501492865520c422b205104d05),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1e13834081b1029058508319ae0,0x11813834081b1009058508311280),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1ff5fc41d3c386fdb9bf1333ffff,0xc65804021e3857019be1301fe7f),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffbe3fe2e3c79f24fc9fdfc1ff5,0x7f800e8201c053000693eb809f5),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1c0edffffdffff0ffe7efecfe00a,0x1002df179020380dfe004046800a)]
def v0Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,1,3),(2,1,3),(0,1,4),(3,1,4),(1,1,5),(3,1,5),(1,2,3),(2,2,3),(3,2,4),(1,2,13),(0,3,4),(3,3,4),(0,4,5),(2,4,5),(0,4,6),(2,4,6),(0,4,7),(2,4,13),(0,5,6),(1,5,6),(2,5,6),(3,5,6),(1,5,7),(2,6,7),(0,6,25),(1,6,25),(3,6,33),(2,6,25),(2,4,34),(1,5,34),(3,5,34),(1,2,26),(2,2,26),(1,3,26),(2,3,26),(0,4,26),(1,4,26),(2,4,26),(0,2,45),(3,2,45),(0,3,45),(3,3,45),(0,5,45),(2,5,45),(0,6,13),(1,6,13),(2,6,13),(3,6,13),(0,6,45),(2,6,45),(2,7,13),(3,7,45),(1,7,26),(3,7,53),(3,2,27),(3,3,27),(0,4,27),(0,2,64),(3,2,64),(3,3,64),(1,5,64),(1,6,64),(3,7,64),(3,4,27),(3,13,27),(3,7,72),(2,4,28),(1,7,28),(2,4,29),(1,13,29),(1,1,6),(3,2,78),(0,4,78),(0,5,80),(2,4,81),(2,5,81),(2,6,81),(1,5,80),(3,5,80),(0,5,78),(1,5,78),(3,5,78),(0,7,78),(3,26,78),(3,29,78),(3,1,6),(3,1,7),(1,1,26),(1,3,95),(3,3,95),(0,6,95),(2,6,95),(0,45,95),(2,45,95),(0,4,95),(3,26,95),(1,3,39),(1,1,45),(2,1,41),(0,4,41),(2,5,43),(1,3,101),(3,3,101),(3,3,47),(0,1,49),(3,1,30),(0,6,30),(1,1,31),(1,5,31),(1,1,59),(3,1,60),(0,1,27),(3,1,27),(0,1,64),(1,1,64),(3,1,64),(1,26,64),(3,26,64),(3,26,27),(0,1,126),(3,1,126),(3,3,126),(1,1,28),(1,1,29),(2,1,29),(0,4,30),(3,26,30),(2,4,31),(3,1,116),(0,4,116),(2,4,116),(1,3,120),(3,3,120),(1,5,120),(2,4,120),(3,3,62),(0,1,63),(2,4,63),(1,3,123),(3,3,123),(3,3,66),(0,1,67),(1,1,114),(0,64,114),(1,1,70),(1,1,61),(1,1,38),(2,1,38),(1,3,38),(2,3,38),(1,6,38),(2,4,114),(2,27,31),(1,2,55),(3,28,30),(1,1,162),(1,28,31),(3,1,164),(3,1,75),(3,2,131),(1,1,73),(1,1,151),(2,6,151),(1,5,135),(1,1,138),(3,1,137),(1,0,3),(2,0,3),(0,0,4),(3,0,4),(1,0,5),(1,2,113),(0,4,178),(3,5,178),(0,6,178),(2,6,178),(3,6,178),(0,45,178),(3,26,178),(2,4,186),(2,6,186),(2,4,42),(2,4,103),(1,42,103),(1,3,103),(3,43,178),(1,3,100),(1,5,183),(0,45,183),(1,5,185),(3,6,185),(3,28,178),(2,1,199),(1,3,199),(0,4,199),(2,4,199),(2,4,183),(0,1,195),(0,3,195),(3,3,195),(0,4,195),(2,4,195),(3,26,195),(1,3,119),(1,3,182),(0,64,182),(2,4,119),(2,4,182),(2,1,182),(1,3,121),(1,5,196),(2,6,196),(0,4,150),(2,4,216),(0,4,212),(2,4,184),(3,50,178),(2,6,202),(1,3,213),(2,3,213),(0,4,8),(2,169,213),(2,178,215),(1,5,204),(2,1,209),(1,3,209),(2,3,209),(0,1,208),(0,3,208),(3,3,208),(0,0,6),(3,0,6),(3,2,115),(2,4,239),(2,5,239),(0,44,95),(0,41,44),(2,64,239),(2,27,239),(2,4,246),(1,28,239),(0,1,248),(3,3,248),(0,4,248),(2,4,248),(0,8,195),(2,14,26),(1,9,26),(3,10,195),(1,11,26),(3,11,195),(2,4,205),(2,4,136),(3,18,195),(1,19,26),(3,19,195),(2,4,206),(2,4,207),(2,44,210),(0,4,242),(2,4,242),(1,38,239),(1,50,239),(2,195,228),(0,205,261),(1,205,209),(1,206,209),(3,20,195),(1,208,239),(0,4,12),(0,6,277),(2,4,278),(2,6,278),(1,6,277),(0,4,281),(3,6,281),(2,4,283),(1,0,26),(3,0,45),(3,6,12),(2,12,26),(3,0,27),(3,0,64),(1,0,28),(2,12,28),(1,0,13),(2,4,32),(2,4,35),(3,0,78),(2,4,86),(2,4,93),(0,5,298),(2,4,299),(2,5,299),(1,5,298),(3,5,302),(2,4,303),(2,5,93),(2,27,93),(1,28,93),(1,3,285),(0,4,285),(0,27,285),(2,27,285),(1,2,118),(2,49,285),(0,27,95),(0,4,191),(2,45,97),(0,95,124),(1,43,103),(2,27,103),(1,0,52),(1,2,52),(1,3,52),(0,27,41),(3,2,117),(3,0,105),(3,2,105),(3,3,105),(3,3,289),(2,27,45),(1,0,50),(1,26,289),(2,4,289),(1,26,63),(3,3,290),(1,0,38),(2,0,38),(1,26,38),(0,4,291),(3,2,153),(0,27,211),(0,4,340),(2,27,214),(3,0,88),(3,2,88),(3,3,88),(1,71,120),(0,27,139),(0,64,139),(1,63,71),(3,2,152),(3,0,122),(3,2,122),(3,3,122),(1,2,94),(1,3,181),(1,3,238),(1,38,238),(2,8,38),(1,2,166),(1,0,55),(1,29,50),(1,28,56),(3,2,168),(3,0,131),(1,99,132)]
def v0W : BT Decor := buildWiresBT 9 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(1,2)]]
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 3,6),some (subcubeFast 0 5,6),some (subcubeFast 0 15,4),some (subcubeFast 1 2,6),some (subcubeFast 1 4,6),some (subcubeFast 1 14,4),some (subcubeFast 1 16,8),some (subcubeFast 2 5,5),some (subcubeFast 2 13,4),some (subcubeFast 2 16,6),some (subcubeFast 3 0,7),some (subcubeFast 4 3,5),some (subcubeFast 4 11,4),some (subcubeFast 5 0,7),some (subcubeFast 6 0,7),some (subcubeFast 6 1,5),some (subcubeFast 6 16,5),some (subcubeFast 8 1,6),some (subcubeFast 8 3,5),some (subcubeFast 8 5,5),some (subcubeFast 8 16,7),some (subcubeFast 9 0,8)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 5 v0SliceList
def v0Specs : List PoolSpec := [(6,[]),(10,[]),(13,[]),(21,[]),(21,[(3,1,5)]),(6,[(3,1,5)]),(13,[(3,1,5)]),(14,[]),(0,[]),(18,[]),(13,[(0,5,6)]),(1,[(3,1,5)]),(2,[]),(13,[(0,5,6),(2,4,26)]),(6,[(0,5,6)]),(13,[(1,5,6)]),(13,[(1,5,6),(0,4,27)]),(6,[(1,5,6)]),(13,[(2,5,6)]),(6,[(2,5,6)]),(13,[(3,5,6)]),(6,[(3,5,6)]),(21,[(3,1,5),(1,6,13)]),(6,[(3,1,5),(1,6,13)]),(14,[(1,6,13)]),(10,[(1,6,13)]),(21,[(1,1,6)]),(6,[(1,1,6)]),(13,[(1,1,6)]),(1,[(1,1,6)]),(21,[(1,1,6),(0,5,78)]),(6,[(1,1,6),(0,5,78)]),(14,[(0,5,78)]),(10,[(0,5,78)]),(6,[(1,1,6),(0,5,80)]),(10,[(0,5,6)]),(21,[(0,5,6)]),(14,[(0,5,6)]),(21,[(0,5,6),(1,1,26)]),(6,[(0,5,6),(1,1,26)]),(1,[]),(10,[(0,5,6),(1,2,26)]),(21,[(0,5,6),(1,2,26)]),(6,[(0,5,6),(1,2,26)]),(10,[(0,5,6),(1,3,26)]),(14,[(0,5,6),(1,3,26)]),(6,[(0,5,6),(1,3,26)]),(10,[(0,5,6),(2,4,26)]),(21,[(0,5,6),(2,4,26)]),(14,[(0,5,6),(2,4,26)]),(13,[(1,5,7)]),(21,[(1,5,7)]),(6,[(1,5,7)]),(13,[(2,6,7)]),(21,[(2,6,7)]),(6,[(2,6,7)]),(6,[(0,5,6),(1,7,26)]),(14,[(0,5,6),(1,7,26)]),(21,[(0,5,6),(1,7,26)]),(10,[(1,5,6)]),(21,[(1,5,6)]),(14,[(1,5,6)]),(21,[(1,5,6),(3,1,27)]),(6,[(1,5,6),(3,1,27)]),(10,[(1,5,6),(3,2,27)]),(21,[(1,5,6),(3,2,27)]),(6,[(1,5,6),(3,2,27)]),(10,[(1,5,6),(3,3,27)]),(14,[(1,5,6),(3,3,27)]),(6,[(1,5,6),(3,3,27)]),(10,[(1,5,6),(0,4,27)]),(21,[(1,5,6),(0,4,27)]),(14,[(1,5,6),(0,4,27)]),(14,[(1,6,13),(3,7,53)]),(17,[]),(10,[(2,5,6)]),(21,[(2,5,6)]),(10,[(3,6,13)]),(14,[(2,5,6)]),(10,[(3,5,6)]),(21,[(3,5,6)]),(14,[(3,5,6)]),(7,[]),(14,[(1,5,7)]),(10,[(0,6,30)]),(13,[(1,5,7),(0,6,30)]),(21,[(1,5,7),(0,6,30)]),(6,[(1,5,7),(0,6,30)]),(14,[(1,5,7),(0,6,30)]),(14,[(2,6,7)]),(10,[(1,5,31)]),(13,[(2,6,7),(1,5,31)]),(21,[(2,6,7),(1,5,31)]),(6,[(2,6,7),(1,5,31)]),(14,[(2,6,7),(1,5,31)]),(14,[(1,0,5)]),(21,[(1,5,7),(3,1,30)]),(6,[(1,5,7),(3,1,30)]),(21,[(1,5,7),(3,1,30),(1,2,113)]),(10,[(1,2,113)]),(6,[(1,5,7),(3,1,30),(1,2,113)]),(11,[]),(8,[]),(9,[(1,0,5)]),(12,[]),(10,[(2,6,178)]),(13,[(2,6,178)]),(21,[(2,6,178)]),(6,[(2,6,178)]),(21,[(0,5,6),(3,26,178)]),(6,[(0,5,6),(3,26,178)]),(21,[(1,5,6),(0,1,27)]),(6,[(1,5,6),(0,1,27)]),(21,[(1,5,6),(0,4,27),(0,6,178)]),(21,[(1,5,6),(0,6,178)]),(6,[(1,5,6),(0,6,178)]),(10,[(0,6,178)]),(1,[(1,1,114)]),(21,[(1,5,7),(0,6,30),(1,1,114)]),(6,[(1,5,7),(0,6,30),(1,1,114)]),(13,[(0,6,178)]),(21,[(0,6,178)]),(10,[(0,6,178),(1,3,182)]),(0,[(1,3,182)]),(13,[(0,6,178),(1,3,182)]),(1,[(1,3,182)]),(6,[(0,6,178),(1,3,182)]),(6,[(0,6,178)]),(6,[(0,5,6),(0,5,45)]),(21,[(2,5,6),(3,28,178)]),(6,[(2,5,6),(3,28,178)]),(6,[(0,5,6),(0,6,45)]),(21,[(3,5,6),(0,6,178)]),(6,[(3,5,6),(0,6,178)]),(14,[(1,0,5),(0,6,178)]),(3,[]),(21,[(0,6,178),(2,1,182)]),(6,[(0,6,178),(2,1,182)]),(1,[(2,1,182)]),(14,[(1,0,5),(0,6,178),(1,3,182)]),(6,[(1,1,3),(1,2,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(6,[(1,1,3)]),(1,[(2,1,3)]),(6,[(2,1,3)]),(6,[(1,5,6),(0,6,178),(1,3,213)]),(19,[]),(6,[(1,5,6),(0,6,178),(2,3,213)]),(6,[(0,5,6),(2,5,43)]),(14,[(1,0,5),(2,6,178)]),(21,[(2,6,178),(1,5,183)]),(6,[(2,6,178),(1,5,183)]),(21,[(3,6,178)]),(6,[(3,6,178)]),(14,[(3,0,6)]),(21,[(2,6,7),(1,1,31)]),(6,[(2,6,7),(1,1,31)]),(21,[(2,6,7),(1,1,31),(3,2,115)]),(10,[(3,2,115)]),(6,[(2,6,7),(1,1,31),(3,2,115)]),(9,[(3,0,6)]),(1,[(3,1,116)]),(21,[(2,6,7),(1,5,31),(3,1,116)]),(6,[(2,6,7),(1,5,31),(3,1,116)]),(0,[(3,3,195)]),(7,[(3,3,195)]),(1,[(3,3,195)]),(11,[(3,3,195)]),(6,[(2,6,178),(1,5,183),(3,3,195)]),(21,[(1,5,6),(2,27,239)]),(6,[(1,5,6),(2,27,239)]),(21,[(2,5,6),(1,28,239)]),(6,[(2,5,6),(1,28,239)]),(21,[(3,5,6),(1,5,183)]),(6,[(3,5,6),(1,5,183)]),(1,[(1,1,3),(0,4,8)]),(1,[(1,1,3),(0,8,195)]),(19,[(0,4,8)]),(19,[(0,8,195)]),(15,[]),(1,[(0,1,4)]),(7,[(0,3,195)]),(6,[(2,6,178),(1,5,183),(3,10,195)]),(1,[(3,1,4)]),(1,[(0,1,195)]),(7,[(0,3,4)]),(0,[(0,3,4)]),(0,[(0,3,195)]),(6,[(2,6,178),(1,5,183),(0,1,195)]),(1,[(0,3,4)]),(6,[(2,6,178),(1,5,183),(3,18,195)]),(0,[(3,3,4)]),(1,[(3,3,4)]),(1,[(0,3,195)]),(6,[(2,6,178),(1,5,183),(0,3,195)]),(5,[]),(4,[]),(10,[(2,4,239)]),(13,[(2,4,239)]),(21,[(2,4,239)]),(21,[(2,5,239)]),(6,[(2,5,239)]),(6,[(1,1,5)]),(21,[(1,1,5)]),(13,[(1,1,5)]),(6,[(1,1,5),(0,6,277)]),(10,[(3,6,12)]),(6,[(1,1,5),(3,6,12)]),(14,[(3,6,12)]),(21,[(1,1,5),(3,6,12)]),(14,[(1,0,13)]),(6,[(3,1,5),(1,2,13)]),(10,[(1,2,13)]),(21,[(3,1,5),(1,2,13)]),(6,[(3,1,5),(1,6,25)]),(10,[(2,6,13)]),(6,[(3,1,5),(2,6,13)]),(14,[(2,6,13)]),(21,[(3,1,5),(2,6,13)]),(14,[(3,0,78)]),(6,[(1,1,6),(3,2,78)]),(10,[(3,2,78)]),(21,[(1,1,6),(3,2,78)]),(21,[(1,1,6),(3,5,78)]),(10,[(3,5,78)]),(6,[(1,1,6),(3,5,78)]),(14,[(3,5,78)]),(6,[(3,1,6)]),(21,[(3,1,6)]),(13,[(3,1,6)]),(10,[(2,5,93)]),(6,[(3,1,6),(2,5,93)]),(14,[(2,5,93)]),(21,[(3,1,6),(2,5,93)]),(14,[(0,5,6),(1,0,26)]),(6,[(0,5,6),(1,1,26),(3,26,95)]),(10,[(0,5,6),(1,2,118)]),(17,[(1,2,118)]),(6,[(1,5,6),(0,5,6)]),(6,[(2,5,6),(0,5,6)]),(13,[(0,5,6),(1,1,26)]),(6,[(0,5,6),(1,2,26),(1,1,26)]),(21,[(0,5,6),(1,2,26),(1,1,26)]),(6,[(0,5,6),(2,2,26),(1,1,26)]),(21,[(0,5,6),(2,2,26),(1,1,26)]),(10,[(0,5,6),(2,2,26)]),(6,[(0,5,6),(1,3,26),(1,1,26)]),(6,[(0,5,6),(1,1,26),(1,3,95)]),(21,[(0,5,6),(1,1,26),(3,26,95)]),(6,[(0,5,6),(1,1,26),(3,3,95)]),(21,[(0,5,6),(2,4,26),(1,1,26)]),(9,[]),(6,[(1,5,6),(0,5,6),(1,1,26)]),(6,[(2,5,6),(0,5,6),(1,1,26)]),(14,[(1,0,3)]),(9,[(1,0,3)]),(14,[(3,0,4)]),(9,[(1,2,3)]),(16,[]),(0,[(3,2,4)]),(14,[(0,3,4)]),(7,[(3,3,4)]),(14,[(3,3,4)]),(14,[(0,5,6),(2,3,26)]),(10,[(0,5,6),(2,3,26)]),(14,[(0,5,6),(1,4,26)]),(6,[(3,1,5),(0,6,13)]),(10,[(0,6,13)]),(14,[(0,6,13),(1,0,52)]),(21,[(3,1,5),(0,6,13)]),(14,[(0,6,13)]),(6,[(3,1,5),(0,6,13),(1,2,52)]),(10,[(0,6,13),(1,2,52)]),(21,[(3,1,5),(0,6,13),(1,2,52)]),(6,[(3,1,5),(0,6,13),(1,3,52)]),(10,[(0,6,13),(1,3,52)]),(14,[(0,6,13),(1,3,52)]),(6,[(3,1,5),(2,6,25)]),(13,[(0,5,6),(1,3,26)]),(21,[(0,5,6),(1,1,26),(1,2,26)]),(6,[(0,5,6),(1,3,26),(2,1,41)]),(21,[(0,5,6),(2,1,41)]),(6,[(0,5,6),(3,3,45)]),(20,[]),(6,[(1,5,6),(0,5,6),(1,3,26)]),(6,[(2,5,6),(0,5,6),(1,3,26)]),(6,[(3,5,6),(0,5,6),(1,3,26)]),(6,[(0,5,6),(1,1,26),(0,45,95)]),(20,[(0,5,6)]),(6,[(0,5,6),(1,5,6)]),(21,[(0,5,6),(1,5,6)]),(21,[(0,5,6),(1,5,6),(0,4,27)]),(6,[(0,5,6),(1,5,6),(3,26,27)]),(21,[(0,5,6),(1,5,6),(3,26,27)]),(21,[(0,5,6),(1,5,6),(0,1,27)]),(13,[(1,5,6),(3,1,27)]),(13,[(1,5,6),(3,3,27)]),(6,[(0,5,6),(2,5,6)]),(21,[(0,5,6),(2,5,6)]),(6,[(0,5,6),(3,5,6)]),(21,[(0,5,6),(3,5,6)]),(14,[(1,5,6),(3,0,27)]),(10,[(1,6,13),(3,2,153)]),(17,[(3,2,153)]),(13,[(1,5,6),(0,1,27)]),(6,[(1,5,6),(3,2,27),(0,1,27)]),(21,[(1,5,6),(3,2,27),(0,1,27)]),(6,[(1,5,6),(3,3,27),(0,1,27)]),(6,[(1,5,6),(0,1,27),(1,3,119)]),(21,[(1,5,6),(0,4,27),(0,1,27)]),(21,[(3,5,6),(1,5,6),(0,1,27)]),(6,[(1,1,6),(1,5,78)]),(10,[(1,5,78)]),(14,[(1,5,78),(3,0,88)]),(21,[(1,1,6),(1,5,78)]),(14,[(1,5,78)]),(6,[(1,1,6),(1,5,78),(3,2,88)]),(10,[(1,5,78),(3,2,88)]),(21,[(1,1,6),(1,5,78),(3,2,88)]),(6,[(1,1,6),(1,5,78),(3,3,88)]),(10,[(1,5,78),(3,3,88)]),(14,[(1,5,78),(3,3,88)]),(6,[(1,1,5),(1,6,277)]),(6,[(1,5,6),(3,2,27),(3,1,27)]),(21,[(1,5,6),(3,2,27),(3,1,27)]),(6,[(1,5,6),(3,3,27),(3,1,27)]),(6,[(1,5,6),(3,1,27),(1,3,120)]),(6,[(1,5,6),(3,1,27),(3,3,120)]),(21,[(1,5,6),(0,4,27),(3,1,27)]),(6,[(1,5,6),(3,1,64)]),(6,[(1,5,6),(3,3,27),(0,1,63)]),(21,[(1,5,6),(0,1,63)]),(21,[(1,5,6),(3,1,27),(3,2,27)]),(6,[(1,5,6),(3,3,64)]),(6,[(1,5,6),(0,1,64)]),(21,[(1,5,6),(0,4,27),(0,1,64)]),(21,[(1,5,6),(0,4,27),(3,1,64)]),(6,[(2,5,6),(1,5,6)]),(21,[(2,5,6),(1,5,6),(0,4,27)]),(6,[(3,5,6),(1,5,6)]),(21,[(3,5,6),(1,5,6),(0,4,27)]),(20,[(1,5,6)]),(0,[(1,3,181)]),(1,[(1,3,181)]),(0,[(1,3,238)]),(1,[(1,3,238)]),(13,[(1,1,3)]),(6,[(1,1,3),(1,5,6)]),(13,[(2,1,3)]),(13,[(0,1,4)]),(21,[(0,1,4)]),(13,[(3,1,4)]),(21,[(3,1,4)]),(10,[(0,3,4)]),(13,[(0,3,4)]),(10,[(3,3,4)]),(13,[(3,3,4)]),(6,[(1,5,6),(2,5,6)]),(21,[(1,5,6),(2,5,6)]),(6,[(1,5,6),(3,5,6)]),(21,[(1,5,6),(3,5,6)]),(14,[(2,5,6),(1,0,28)]),(6,[(2,5,6),(1,1,28)]),(6,[(3,1,5),(3,6,13)]),(6,[(3,1,5),(3,6,13),(1,2,55)]),(6,[(2,5,6),(3,5,6)]),(21,[(2,5,6),(3,5,6)]),(6,[(3,5,6),(1,1,29)]),(6,[(3,5,6),(1,1,29),(3,2,131)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 9 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 9 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 8 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 8 5) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 8 3) 5 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 8 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 6 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 6 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 6 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 4 11) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 4 3) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 3 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 2 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 2 13) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 2 5) 5 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 1 16) 8 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 1 14) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 1 4) 6 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 1 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 15) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 5) 6 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 3) 6 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (4 - 1) xs.toFinset) v0Empty := trivial
def v0Block4_0 : List NodeSpec := [([4,5,6,14,271],[],[0])]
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
def v0Block5_0 : List NodeSpec := [([2,3,5,6,24,36],[],[0]),([2,3,6,7,64,87],[],[0]),([1,2,3,5,64,114],[],[0]),([1,3,4,6,68,179],[],[0]),([1,3,4,6,108,179],[],[0]),([1,3,5,6,45,179],[],[0]),([1,3,5,6,64,179],[],[0]),([1,2,3,5,64,186],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [([1,2,3,6,124,178],[],[0]),([2,3,5,64,119,182],[],[0]),([2,3,5,64,120,182],[],[0]),([1,2,5,63,64,182],[],[0]),([2,3,5,64,121,182],[],[0]),([2,3,5,64,123,182],[],[0]),([1,2,5,64,67,182],[],[0]),([1,2,3,5,64,199],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_1 = true := by decide +kernel
def v0Block5_2 : List NodeSpec := [([1,2,3,29,64,182],[],[0]),([2,3,5,64,150,182],[],[0]),([2,3,5,64,182,216],[],[0]),([1,2,5,64,182,212],[],[0]),([2,3,5,6,64,150],[],[0]),([1,2,5,6,64,212],[],[0]),([1,2,3,5,64,182],[],[0]),([1,2,3,5,64,219],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_2 = true := by decide +kernel
def v0Block5_3 : List NodeSpec := [([1,2,3,5,64,210],[],[0]),([2,3,4,6,68,150],[],[0]),([2,3,4,6,108,150],[],[0]),([2,3,5,6,45,150],[],[0]),([2,3,5,6,215,220],[],[0]),([4,5,6,8,14,213],[140,141,142],[0]),([2,3,4,6,108,169],[],[0]),([1,2,4,6,108,226],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_3 = true := by decide +kernel
def v0Block5_4 : List NodeSpec := [([1,3,5,6,45,240],[],[0]),([1,3,5,6,64,240],[],[0]),([2,3,6,44,95,195],[],[0]),([1,2,6,41,44,195],[],[0]),([2,3,5,6,45,136],[],[0]),([1,2,5,6,45,207],[],[0]),([1,2,3,6,45,218],[],[0]),([4,6,8,14,26,195],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_4 = true := by decide +kernel
def v0Block5_5 : List NodeSpec := [([2,3,4,6,195,243],[],[0]),([1,2,4,6,195,244],[],[0]),([1,2,3,22,26,208],[],[0]),([1,2,3,6,44,210],[],[0]),([1,2,3,4,6,266],[],[0]),([4,5,6,14,195,228],[176],[0]),([4,5,6,8,14,208],[141,142],[0]),([4,5,6,8,14,209],[141,142],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_5 = true := by decide +kernel
def v0Block5_6 : List NodeSpec := [([4,5,6,14,195,253],[141,177],[0]),([2,3,4,5,6,271],[],[0]),([2,4,5,6,206,256],[],[0]),([2,4,5,6,205,261],[],[0]),([2,3,5,6,208,259],[],[0]),([2,3,4,5,6,273],[],[0]),([2,3,5,6,64,136],[],[0]),([2,3,5,6,208,260],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_6 = true := by decide +kernel
def v0Block5_7 : List NodeSpec := [([2,4,5,6,261,272],[],[0]),([1,2,5,6,208,264],[],[0]),([1,2,4,5,6,274],[],[0]),([1,2,5,6,64,207],[],[0]),([1,2,5,6,208,265],[],[0]),([1,2,3,5,64,188],[],[0]),([1,3,5,6,44,312],[],[0]),([1,3,5,6,45,312],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_7 = true := by decide +kernel
def v0Block5_8 : List NodeSpec := [([1,2,3,6,124,285],[],[0]),([0,2,3,6,95,124],[],[0]),([0,5,6,14,45,192],[],[0]),([0,4,5,6,192,254],[],[0]),([0,4,5,6,14,191],[],[0]),([0,5,6,44,96,104],[],[0]),([0,5,6,45,96,104],[],[0]),([0,4,5,6,104,191],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_8 = true := by decide +kernel
def v0Block5_9 : List NodeSpec := [([0,1,2,5,41,124],[],[0]),([0,1,2,6,41,124],[],[0]),([1,3,5,6,45,324],[],[0]),([0,5,6,14,45,194],[],[0]),([0,5,6,14,45,110],[],[0]),([0,2,5,6,49,316],[],[0]),([0,5,6,45,110,111],[],[0]),([0,2,5,6,49,315],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_9 = true := by decide +kernel
def v0Block5_10 : List NodeSpec := [([0,2,3,6,64,317],[],[0]),([1,3,5,6,64,339],[],[0]),([1,3,5,6,71,339],[],[0]),([0,5,6,64,140,143],[],[0]),([0,5,6,71,140,143],[],[0]),([0,4,5,6,143,340],[],[0]),([1,3,5,6,64,350],[],[0]),([0,2,5,6,67,348],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_10 = true := by decide +kernel
def v0Block5_11 : List NodeSpec := [([0,5,6,64,147,148],[],[0]),([0,2,5,6,67,341],[],[0]),([1,3,5,6,64,354],[],[0]),([1,2,3,6,64,197],[],[0]),([2,3,5,6,58,64],[],[0]),([1,2,5,6,64,355],[],[0]),([2,3,5,6,64,90],[],[0]),([1,2,5,6,64,356],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_11 = true := by decide +kernel
def v0Block5_12 : List NodeSpec := [([0,5,6,8,14,64],[],[0]),([0,4,5,6,14,358],[],[0]),([0,5,6,14,56,228],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_12 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1 ++ v0Block5_2 ++ v0Block5_3 ++ v0Block5_4 ++ v0Block5_5 ++ v0Block5_6 ++ v0Block5_7 ++ v0Block5_8 ++ v0Block5_9 ++ v0Block5_10 ++ v0Block5_11 ++ v0Block5_12
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test5_0,v0Test5_1⟩,v0Test5_2⟩,v0Test5_3⟩,v0Test5_4⟩,v0Test5_5⟩,v0Test5_6⟩,v0Test5_7⟩,v0Test5_8⟩,v0Test5_9⟩,v0Test5_10⟩,v0Test5_11⟩,v0Test5_12⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket4Ok v0Check5
def v0Block6_0 : List NodeSpec := [([2,3,4,5,6,7,33],[0,2],[0]),([2,3,4,5,6,7,34],[],[0]),([2,3,5,6,7,13,45],[13,14],[0]),([2,3,4,5,7,26,53],[],[0]),([2,3,5,6,7,13,64],[16,17],[0]),([2,3,4,5,6,7,72],[1,2],[0]),([2,3,4,5,7,28,53],[],[0]),([2,3,4,5,6,7,77],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([2,3,4,5,6,7,36],[],[0]),([2,3,4,5,6,7,81],[],[0]),([2,3,4,5,6,7,83],[0,2],[0]),([2,3,5,6,7,45,78],[13,14],[0]),([2,3,4,5,6,7,91],[1,2],[0]),([2,3,5,6,7,64,78],[16,17],[0]),([2,3,4,6,7,27,87],[30],[0]),([2,3,4,6,7,28,87],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([2,3,4,5,6,7,92],[],[0]),([2,3,4,5,6,7,82],[34],[0]),([2,3,5,6,7,45,95],[],[0]),([1,3,5,6,7,39,45],[],[0]),([1,2,5,6,7,41,45],[],[0]),([1,2,3,5,6,7,45],[],[0]),([2,3,5,6,7,45,101],[47],[0]),([1,3,5,6,7,45,47],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [([1,2,5,6,7,45,49],[],[0]),([1,2,3,5,6,30,45],[],[0]),([1,2,3,5,6,31,45],[],[0]),([1,2,3,5,6,45,59],[],[0]),([1,2,3,5,6,45,60],[],[0]),([1,2,3,5,7,26,64],[],[0]),([1,2,3,4,5,7,126],[],[0]),([1,2,3,6,7,26,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [([1,2,3,4,6,7,126],[],[0]),([1,2,3,4,5,6,134],[],[0]),([1,2,3,4,6,26,116],[8],[0]),([2,3,5,6,7,64,120],[],[0]),([1,3,5,6,7,62,64],[],[0]),([1,2,5,6,7,63,64],[],[0]),([2,3,5,6,7,64,123],[70],[0]),([1,3,5,6,7,64,66],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [([1,2,5,6,7,64,67],[],[0]),([1,2,3,5,7,28,64],[],[0]),([1,2,3,6,7,29,64],[],[0]),([1,2,3,5,6,30,64],[],[0]),([1,2,3,5,6,31,64],[],[0]),([1,2,3,5,6,64,70],[],[0]),([1,2,3,5,6,61,64],[],[0]),([1,2,3,5,6,7,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [([1,2,3,4,5,27,114],[8],[0]),([1,2,3,4,5,6,160],[],[0]),([1,2,3,5,6,61,71],[],[0]),([1,2,3,4,5,6,162],[8,12,40],[0]),([1,2,3,4,5,6,164],[8,12,40],[0]),([1,2,3,4,5,29,114],[],[0]),([1,2,3,4,6,29,116],[],[0]),([1,2,3,4,5,6,151],[1,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [([1,2,3,4,5,6,170],[],[0]),([1,2,3,4,5,6,159],[8,12,40],[0]),([1,2,3,4,5,6,171],[],[0]),([1,2,3,4,5,6,138],[8,12,40],[0]),([1,2,3,4,5,6,137],[8,12,40],[0]),([1,3,4,5,6,20,179],[100],[0]),([1,3,4,5,6,21,179],[],[0]),([1,3,4,5,6,22,179],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [([1,3,4,5,6,23,179],[],[0]),([1,3,4,5,6,26,179],[8,12,40,98,99,100,101],[0]),([1,3,4,5,6,27,179],[8,12,40,98,99,100,101],[0]),([1,3,4,5,6,28,179],[],[0]),([1,3,4,5,6,29,179],[],[0]),([1,2,3,4,6,68,113],[],[0]),([1,2,3,4,6,108,113],[],[0]),([1,2,3,5,6,45,113],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [([1,2,3,5,6,64,113],[],[0]),([2,3,5,6,45,95,178],[],[0]),([2,3,4,5,6,95,186],[],[0]),([2,4,5,6,42,103,178],[],[0]),([2,3,5,6,45,103,178],[],[0]),([2,3,4,5,6,103,186],[],[0]),([1,2,5,6,41,45,178],[],[0]),([1,2,4,5,6,41,186],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Block6_10 : List NodeSpec := [([1,2,3,5,6,45,178],[],[0]),([1,2,3,4,6,108,178],[],[0]),([1,2,3,4,5,6,193],[],[0]),([2,3,5,6,45,100,178],[],[0]),([2,3,5,6,45,101,178],[],[0]),([1,2,5,6,45,49,178],[],[0]),([1,2,3,5,6,45,183],[],[0]),([1,2,3,5,6,45,185],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_10 = true := by decide +kernel
def v0Block6_11 : List NodeSpec := [([1,2,3,4,5,6,185],[],[0]),([1,2,3,5,6,45,186],[],[0]),([1,2,3,5,26,64,178],[],[0]),([1,2,3,4,5,126,178],[],[0]),([1,2,3,4,5,27,186],[],[0]),([1,2,3,6,26,64,178],[],[0]),([1,2,3,4,6,126,178],[],[0]),([1,2,3,4,5,29,186],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_11 = true := by decide +kernel
def v0Block6_12 : List NodeSpec := [([1,2,3,4,5,6,199],[8,12,40],[0]),([1,2,3,4,6,26,195],[],[0]),([1,2,3,4,5,6,187],[],[0]),([2,3,5,6,64,119,178],[],[0]),([2,3,4,5,27,119,182],[],[0]),([2,3,5,6,64,120,178],[],[0]),([2,3,4,5,27,120,182],[],[0]),([1,2,5,6,63,64,178],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_12 = true := by decide +kernel
def v0Block6_13 : List NodeSpec := [([1,2,4,5,27,63,182],[],[0]),([2,3,5,6,64,121,178],[],[0]),([2,3,5,6,64,123,178],[],[0]),([1,2,5,6,64,67,178],[],[0]),([1,2,3,5,28,64,178],[],[0]),([1,2,3,6,29,64,178],[],[0]),([1,2,3,5,64,182],[113],[0,1]),([1,2,3,5,6,64,182],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_13 = true := by decide +kernel
def v0Block6_14 : List NodeSpec := [([1,2,3,5,64,178,182],[],[0]),([1,2,3,5,6,64,183],[],[0]),([1,2,3,5,64,178,184],[],[0]),([1,2,3,5,6,64,196],[],[0]),([1,2,3,4,6,68,178],[0],[0]),([1,2,3,5,27,64,182],[113],[0,1]),([1,2,3,5,6,64,178],[17],[0]),([1,2,3,4,5,38,182],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_14 = true := by decide +kernel
def v0Block6_15 : List NodeSpec := [([1,2,3,4,5,27,199],[],[0]),([1,2,3,4,27,29,182],[],[0]),([2,3,4,5,27,150,182],[],[0]),([2,3,4,5,27,182,216],[],[0]),([1,2,4,5,27,182,212],[],[0]),([1,2,3,4,5,64,182],[115],[0]),([1,2,3,4,5,29,182],[],[0]),([1,2,3,4,5,27,210],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_15 = true := by decide +kernel
def v0Block6_16 : List NodeSpec := [([1,2,3,4,5,182,210],[],[0]),([2,3,4,5,6,27,150],[8,12,82,88,117,118,119],[0]),([1,2,4,5,6,27,212],[12,74,122,123,124,125,126],[0]),([1,2,3,4,5,6,210],[8,12,40],[0]),([1,2,3,4,5,27,182],[],[0]),([1,2,3,4,5,6,224],[8,12,40],[0]),([1,2,3,4,5,6,202],[8,12,40],[0]),([1,2,3,4,5,29,199],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_16 = true := by decide +kernel
def v0Block6_17 : List NodeSpec := [([1,2,3,4,28,29,182],[],[0]),([1,2,3,4,5,6,186],[],[0]),([2,3,4,5,6,28,150],[],[0]),([1,2,4,5,6,28,212],[],[0]),([2,3,4,5,6,163,199],[9,12,101],[0]),([2,3,4,5,6,199,200],[8,82,102],[0]),([1,2,4,5,6,199,201],[12,102,104],[0]),([1,2,3,4,5,6,203],[8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_17 = true := by decide +kernel
def v0Block6_18 : List NodeSpec := [([2,3,4,5,6,28,163],[],[0]),([1,2,4,5,6,28,201],[],[0]),([1,2,3,5,6,56,180],[],[0]),([2,3,4,5,29,150,182],[119],[0]),([2,3,4,5,29,182,216],[],[0]),([1,2,4,5,29,182,212],[126],[0]),([1,2,3,4,5,56,182],[],[0]),([1,2,3,4,5,76,182],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_18 = true := by decide +kernel
def v0Block6_19 : List NodeSpec := [([2,3,4,5,6,29,150],[],[0]),([1,2,4,5,6,29,212],[],[0]),([2,3,4,5,6,20,150],[119],[0]),([2,3,4,5,6,21,150],[],[0]),([2,3,4,5,6,22,150],[],[0]),([2,3,4,5,6,23,150],[],[0]),([2,3,4,5,6,220],[8,9,101,119],[0]),([2,3,4,5,6,26,150],[1,12,88,117,118,119],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_19 = true := by decide +kernel
def v0Block6_20 : List NodeSpec := [([2,3,4,5,22,150,182],[119],[0]),([2,3,4,5,23,150,182],[],[0]),([2,3,4,5,6,182,220],[9,12,82,101],[0]),([2,3,4,5,6,150,213],[12,88,117,118,119],[0]),([2,3,4,5,6,150,215],[8,12,88,117,118],[0]),([2,3,4,5,6,182,221],[8,137],[0]),([1,2,4,5,6,222],[12,126],[0]),([1,2,4,5,6,182,222],[74,126],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_20 = true := by decide +kernel
def v0Block6_21 : List NodeSpec := [([2,3,4,5,6,8,213],[8,12,142,143],[0]),([2,3,4,5,6,9,213],[9,12,144,145],[0]),([2,3,4,5,6,169,213],[9,12,101,135],[0]),([2,3,4,5,6,213,229],[1,8,82,102],[0]),([1,2,4,5,6,213,226],[12,102,104,146],[0]),([1,2,4,5,6,213,227],[9,12,147,148],[0]),([1,2,3,4,5,6,215],[8,12,40],[0]),([1,2,3,5,6,213,215],[127],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_21 = true := by decide +kernel
def v0Block6_22 : List NodeSpec := [([1,2,3,4,6,108,213],[0,149],[0]),([1,2,3,4,5,6,225],[],[0]),([1,2,3,4,5,213,225],[],[0]),([1,2,3,4,5,6,213],[0,8,12,40],[0]),([1,2,3,4,5,6,230],[8,12,40],[0]),([1,2,3,4,5,6,231],[],[0]),([1,2,3,4,5,6,209],[8,12,40],[0]),([1,2,3,4,5,6,208],[8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_22 = true := by decide +kernel
def v0Block6_23 : List NodeSpec := [([1,3,4,5,6,20,240],[],[0]),([1,3,4,5,6,21,240],[],[0]),([1,3,4,5,6,22,240],[],[0]),([1,3,4,5,6,23,240],[],[0]),([1,3,4,5,6,26,240],[8,12,40,101,158,159,160],[0]),([1,3,4,5,6,27,240],[8,12,40,101,158,159,160],[0]),([1,3,4,5,6,28,240],[],[0]),([1,3,4,5,6,29,240],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_23 = true := by decide +kernel
def v0Block6_24 : List NodeSpec := [([1,2,3,5,6,45,115],[],[0]),([1,2,3,5,6,64,115],[],[0]),([2,3,5,6,45,95,239],[],[0]),([2,3,4,6,26,95,195],[],[0]),([2,4,5,6,42,103,239],[],[0]),([2,3,5,6,45,103,239],[],[0]),([2,3,4,6,26,103,195],[],[0]),([1,2,5,6,41,45,239],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_24 = true := by decide +kernel
def v0Block6_25 : List NodeSpec := [([1,2,4,6,26,41,195],[],[0]),([1,2,3,5,6,45,239],[],[0]),([2,3,5,6,45,100,239],[],[0]),([2,3,5,6,45,101,239],[],[0]),([1,2,5,6,45,49,239],[],[0]),([1,2,3,5,6,45,195],[],[0,1]),([1,2,3,5,6,45,196],[],[0]),([1,2,3,6,26,45,195],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_25 = true := by decide +kernel
def v0Block6_26 : List NodeSpec := [([1,2,3,5,26,64,239],[17],[0]),([1,2,3,4,5,126,239],[],[0]),([1,2,3,6,26,64,239],[],[0]),([1,2,3,4,6,126,239],[],[0]),([1,2,3,4,6,26,246],[],[0]),([1,2,3,4,6,26,248],[],[0]),([1,2,3,4,26,29,195],[],[0]),([1,2,3,4,5,6,248],[8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_26 = true := by decide +kernel
def v0Block6_27 : List NodeSpec := [([2,3,4,6,8,26,195],[],[0]),([2,3,4,6,9,26,195],[],[0]),([2,3,4,6,10,26,195],[],[0]),([2,3,4,6,11,26,195],[],[0]),([2,3,4,6,26,195,205],[],[0]),([2,3,4,6,26,136,195],[],[0]),([1,2,4,6,18,26,195],[],[0]),([1,2,4,6,19,26,195],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_27 = true := by decide +kernel
def v0Block6_28 : List NodeSpec := [([1,2,4,6,26,42,195],[],[0]),([1,2,4,6,26,195,206],[],[0]),([1,2,4,6,26,195,207],[],[0]),([1,2,3,4,22,26,195],[],[0]),([1,2,3,4,23,26,195],[],[0]),([1,2,3,6,26,44,195],[],[0,1]),([1,2,3,4,6,26,208],[],[0]),([1,2,3,4,6,26,209],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_28 = true := by decide +kernel
def v0Block6_29 : List NodeSpec := [([1,2,3,4,6,26,210],[],[0]),([1,2,3,4,6,195,210],[],[0]),([2,3,4,5,6,26,136],[8,12,82,94,162,163,164],[0]),([1,2,4,5,6,26,207],[12,74,165,166,167,168,169],[0]),([2,3,5,6,64,119,239],[],[0]),([2,3,4,5,6,119,246],[],[0]),([2,3,5,6,64,120,239],[],[0]),([2,3,4,5,6,120,246],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_29 = true := by decide +kernel
def v0Block6_30 : List NodeSpec := [([1,2,5,6,63,64,239],[],[0]),([1,2,4,5,6,63,246],[],[0]),([2,3,5,6,64,121,239],[],[0]),([2,3,5,6,64,123,239],[],[0]),([1,2,5,6,64,67,239],[],[0]),([1,2,3,5,28,64,239],[],[0]),([1,2,3,6,29,64,239],[],[0]),([1,2,3,5,6,64,245],[17],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_30 = true := by decide +kernel
def v0Block6_31 : List NodeSpec := [([1,2,3,4,5,6,245],[0],[0]),([1,2,3,5,6,64,246],[],[0]),([1,2,3,5,6,64,239],[],[0]),([1,2,3,4,5,6,269],[],[0]),([1,2,3,4,6,29,246],[],[0]),([1,2,3,4,5,6,247],[],[0]),([1,2,3,4,5,6,270],[8,12,40],[0]),([1,2,3,4,5,6,252],[8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_31 = true := by decide +kernel
def v0Block6_32 : List NodeSpec := [([1,2,3,4,28,29,195],[],[0]),([1,2,3,4,6,29,248],[],[0]),([2,3,4,5,6,28,136],[],[0]),([1,2,4,5,6,28,207],[],[0]),([1,2,3,4,5,6,246],[],[0]),([2,3,4,5,6,248,249],[8,82,102],[0]),([2,3,4,5,6,165,248],[9,12,101],[0]),([1,2,4,5,6,248,250],[12,102,104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_32 = true := by decide +kernel
def v0Block6_33 : List NodeSpec := [([1,2,3,4,5,6,251],[8,12,40],[0]),([2,3,4,5,6,28,165],[],[0]),([1,2,4,5,6,28,250],[],[0]),([1,2,3,5,6,56,241],[],[0]),([2,3,4,6,29,195,205],[],[0]),([2,3,4,6,29,136,195],[164],[0]),([1,2,4,6,29,195,207],[169],[0]),([1,2,3,4,6,29,208],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_33 = true := by decide +kernel
def v0Block6_34 : List NodeSpec := [([1,2,3,4,6,29,209],[],[0]),([2,3,4,5,6,29,136],[],[0]),([1,2,4,5,6,29,207],[],[0]),([1,2,3,4,6,29,195],[],[0]),([4,5,6,8,14,195],[140,141,142,151],[0,1]),([2,3,4,5,6,195,228],[12,178],[0]),([2,3,4,5,6,8,208],[8,12,142],[0]),([2,3,4,5,6,8,209],[8,12,142],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_34 = true := by decide +kernel
def v0Block6_35 : List NodeSpec := [([2,3,4,5,6,195,253],[8,12,179],[0]),([2,3,4,5,6,9,208],[9,12,144],[0]),([2,3,4,5,6,9,209],[9,12,144],[0]),([2,4,5,6,10,195,206],[12,182],[0]),([2,3,4,5,6,10,208],[8,12,181],[0]),([2,3,4,5,6,10,209],[8,12,181],[0]),([2,3,4,5,6,256],[8,12,82,180,183],[0]),([2,3,4,5,6,195,256],[82,102,180],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_35 = true := by decide +kernel
def v0Block6_36 : List NodeSpec := [([2,3,4,5,6,11,208],[8,12,184],[0]),([2,3,4,5,6,11,209],[8,12,184],[0]),([2,3,4,5,6,195,258],[8,12],[0]),([2,4,5,6,18,195,205],[186,187],[0]),([2,4,5,6,195,205,206],[12,182,188],[0]),([2,3,4,5,6,205,208],[8,12,185],[0]),([2,3,4,5,6,205,209],[12,185],[0]),([2,3,4,5,6,195,259],[8,82,102],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_36 = true := by decide +kernel
def v0Block6_37 : List NodeSpec := [([2,3,4,5,6,20,136],[],[0]),([2,3,4,5,6,21,136],[],[0]),([2,3,4,5,6,22,136],[],[0]),([2,3,4,5,6,23,136],[],[0]),([2,3,4,5,6,260],[8,9,101,164],[0]),([2,3,4,5,6,27,136],[1,12,94,162,163,164],[0]),([2,3,4,5,6,195,260],[9,12,82,101],[0]),([2,3,4,5,6,136,208],[8,12,94,162,163],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_37 = true := by decide +kernel
def v0Block6_38 : List NodeSpec := [([2,3,4,5,6,136,209],[12,94,162,163],[0]),([1,2,4,5,6,18,208],[12,187,190],[0]),([1,2,4,5,6,18,209],[12,187,190],[0]),([1,2,4,5,6,261],[9,12,147,191],[0,1]),([1,2,4,5,6,195,261],[9,147],[0,1]),([1,2,4,5,6,19,208],[12,192,193],[0]),([1,2,4,5,6,19,209],[12,192,193],[0]),([1,2,4,5,6,195,263],[12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_38 = true := by decide +kernel
def v0Block6_39 : List NodeSpec := [([1,2,4,5,6,206,208],[12,188,194],[0]),([1,2,4,5,6,206,209],[188,194],[0]),([1,2,4,5,6,195,264],[9,12,147],[0]),([1,2,4,5,6,20,207],[],[0]),([1,2,4,5,6,21,207],[],[0]),([1,2,4,5,6,22,207],[],[0]),([1,2,4,5,6,23,207],[],[0]),([1,2,4,5,6,265],[12,102,104,169],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_39 = true := by decide +kernel
def v0Block6_40 : List NodeSpec := [([1,2,4,5,6,27,207],[3,165,166,167,168,169],[0]),([1,2,4,5,6,207,208],[12,165,166,167,168],[0]),([1,2,4,5,6,207,209],[165,166,167,168],[0]),([1,2,4,5,6,195,265],[12,74,102,104],[0]),([1,2,3,4,5,6,275],[],[0]),([1,2,3,5,6,21,208],[],[0]),([1,2,3,5,6,22,208],[],[0]),([1,2,3,4,6,51,195],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_40 = true := by decide +kernel
def v0Block6_41 : List NodeSpec := [([2,3,4,5,6,208,235],[8,82,102],[0]),([2,3,4,5,6,173,208],[9,12,101],[0]),([1,2,4,5,6,208,236],[9,12,147],[0]),([1,2,4,5,6,208,237],[12,102,104],[0]),([1,2,3,5,6,208,209],[152],[0]),([2,3,4,5,6,172,209],[9,12,101],[0]),([2,3,4,5,6,209,232],[8,82,102],[0]),([1,2,4,5,6,209,233],[12,102,104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_41 = true := by decide +kernel
def v0Block6_42 : List NodeSpec := [([1,2,4,5,6,209,234],[9,12,147],[0]),([1,2,3,5,6,64,195],[17],[0]),([1,2,3,4,5,27,188],[],[0]),([1,2,3,5,6,208,241],[152],[0]),([1,2,3,4,5,6,276],[8,12,40],[0]),([0,1,2,3,5,64,98],[],[0]),([0,1,2,3,5,64,287],[],[0]),([0,1,2,3,5,6,45],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_42 = true := by decide +kernel
def v0Block6_43 : List NodeSpec := [([1,2,3,5,6,45,293],[],[0]),([1,2,3,5,6,64,293],[],[0]),([0,1,3,5,6,17,45],[],[0]),([0,1,3,5,6,17,64],[],[0]),([0,2,3,5,6,10,36],[],[0]),([0,1,2,3,5,6,64],[],[0]),([1,2,3,5,6,45,296],[],[0]),([1,2,3,5,6,64,296],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_43 = true := by decide +kernel
def v0Block6_44 : List NodeSpec := [([0,1,3,5,6,45,79],[],[0]),([0,1,3,5,6,64,79],[],[0]),([0,1,2,3,6,64,87],[],[0]),([0,1,2,3,6,64,89],[],[0]),([0,2,3,5,6,10,304],[],[0]),([1,2,3,5,6,64,285],[],[0]),([1,2,3,4,5,6,310],[],[0]),([2,3,5,6,45,95,285],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_44 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_44 = true := by decide +kernel
def v0Block6_45 : List NodeSpec := [([2,4,5,6,42,103,285],[],[0]),([2,3,5,6,44,103,285],[],[0]),([2,3,5,6,45,103,285],[],[0]),([1,3,4,5,6,26,312],[2,8,12,40,237,238],[0]),([1,2,3,5,6,44,118],[],[0]),([1,2,3,5,6,45,118],[],[0]),([1,2,5,6,41,45,285],[],[0]),([2,3,5,6,45,100,285],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_45 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_45 = true := by decide +kernel
def v0Block6_46 : List NodeSpec := [([2,3,5,6,45,101,285],[],[0]),([1,2,5,6,45,49,285],[],[0]),([1,2,3,5,26,64,285],[],[0]),([1,2,3,4,5,126,285],[],[0]),([1,2,3,6,26,64,285],[],[0]),([1,2,3,4,6,126,285],[],[0]),([0,2,3,5,6,64,95],[],[0]),([0,2,3,4,5,6,314],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_46 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_46 = true := by decide +kernel
def v0Block6_47 : List NodeSpec := [([2,3,5,6,45,60,95],[],[0]),([0,3,5,6,39,45,95],[],[0]),([0,3,5,6,40,45,95],[],[0]),([0,2,5,6,41,45,95],[],[0]),([0,2,3,4,5,6,191],[249],[0]),([2,3,5,6,45,95,286],[],[0]),([0,3,5,6,45,46,95],[],[0]),([0,3,5,6,45,47,95],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_47 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_47 = true := by decide +kernel
def v0Block6_48 : List NodeSpec := [([0,2,5,6,45,49,95],[],[0]),([0,2,3,5,6,45,96],[251],[0]),([0,2,3,5,6,45,97],[],[0]),([0,2,3,5,6,45,101],[],[0]),([0,2,3,4,5,6,243],[],[0]),([0,2,3,5,26,64,95],[],[0]),([0,2,3,4,5,95,126],[],[0]),([0,2,3,6,26,64,95],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_48 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_48 = true := by decide +kernel
def v0Block6_49 : List NodeSpec := [([0,2,3,4,6,95,126],[],[0]),([2,3,5,6,45,103,174],[],[0]),([2,4,5,6,42,103,177],[],[0]),([2,3,5,6,45,103,177],[],[0]),([0,4,5,6,14,26,192],[82,141,249,258],[0]),([0,3,5,6,14,45,103],[],[0]),([0,3,4,5,6,103,254],[],[0]),([0,4,5,6,16,42,103],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_49 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_49 = true := by decide +kernel
def v0Block6_50 : List NodeSpec := [([0,3,5,6,16,45,103],[],[0]),([0,2,5,6,18,45,103],[],[0]),([0,2,4,5,6,103,244],[],[0]),([0,2,5,6,19,45,103],[],[0]),([0,2,4,5,6,103,262],[],[0]),([0,2,5,6,41,44,103],[],[0]),([0,2,5,6,41,45,103],[],[0]),([0,2,4,5,6,103,189],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_50 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_50 = true := by decide +kernel
def v0Block6_51 : List NodeSpec := [([0,2,4,5,6,42,190],[],[0]),([0,2,4,5,6,42,191],[249],[0]),([0,4,5,6,39,42,103],[],[0]),([0,2,5,6,42,44,103],[],[0]),([0,2,5,6,42,45,103],[],[0]),([0,2,3,5,6,45,192],[],[0]),([0,2,3,20,22,26,103],[],[0]),([0,2,3,21,23,26,103],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_51 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_51 = true := by decide +kernel
def v0Block6_52 : List NodeSpec := [([0,2,3,5,6,45,103],[],[0]),([0,2,3,4,5,6,318],[],[0]),([0,3,5,6,39,44,103],[],[0]),([0,2,3,5,6,44,95],[],[0]),([2,3,5,6,45,103,286],[],[0]),([0,3,5,6,45,47,103],[],[0]),([0,2,5,6,45,48,103],[],[0]),([0,2,5,6,45,49,103],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_52 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_52 = true := by decide +kernel
def v0Block6_53 : List NodeSpec := [([0,2,3,5,6,45,190],[],[0]),([0,2,3,5,6,45,95],[],[0]),([0,2,3,5,26,64,103],[],[0]),([0,2,3,4,5,103,126],[],[0]),([0,2,3,6,26,64,103],[],[0]),([0,2,3,4,6,103,126],[],[0]),([1,2,3,5,6,45,320],[],[0]),([0,1,3,5,6,45,321],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_53 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_53 = true := by decide +kernel
def v0Block6_54 : List NodeSpec := [([0,1,2,5,6,45,322],[],[0]),([0,2,3,5,6,103,295],[],[0]),([0,1,2,5,6,41,64],[],[0]),([0,1,2,4,5,6,323],[],[0]),([1,2,5,6,41,45,308],[],[0]),([0,4,5,6,26,96,104],[12,280],[0,1]),([0,2,5,6,41,44,96],[],[0]),([0,2,5,6,41,45,96],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_54 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_54 = true := by decide +kernel
def v0Block6_55 : List NodeSpec := [([0,2,4,5,6,41,191],[],[0]),([0,2,5,6,41,45,106],[],[0]),([0,2,4,5,6,41,255],[],[0]),([1,2,5,6,41,45,286],[],[0]),([0,2,5,6,41,45,100],[],[0]),([0,2,5,6,41,45,101],[],[0]),([0,1,2,4,5,6,244],[],[0]),([0,1,2,5,26,41,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_55 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_55 = true := by decide +kernel
def v0Block6_56 : List NodeSpec := [([0,1,2,4,5,41,126],[],[0]),([0,1,2,6,26,41,64],[],[0]),([0,1,2,4,6,41,126],[],[0]),([2,3,5,6,45,100,286],[],[0]),([2,3,5,6,45,101,286],[],[0]),([1,2,3,5,6,45,117],[],[0]),([1,2,5,6,45,49,286],[],[0]),([2,3,5,6,45,100,174],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_56 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_56 = true := by decide +kernel
def v0Block6_57 : List NodeSpec := [([0,3,5,6,14,45,100],[],[0]),([0,3,5,6,45,47,100],[],[0]),([0,2,5,6,45,48,100],[],[0]),([0,2,5,6,45,49,100],[],[0]),([0,2,3,5,6,45,194],[],[0]),([0,2,3,5,6,100,101],[],[0]),([1,2,3,5,6,45,325],[],[0]),([0,1,3,5,6,45,326],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_57 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_57 = true := by decide +kernel
def v0Block6_58 : List NodeSpec := [([0,1,2,5,6,45,327],[],[0]),([2,3,5,6,45,101,174],[],[0]),([2,3,5,6,45,59,101],[47],[0]),([0,3,5,6,14,45,101],[],[0]),([0,3,5,6,15,45,101],[],[0]),([0,3,5,6,45,47,101],[],[0]),([0,2,5,6,45,48,101],[],[0]),([0,2,5,6,45,49,101],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_58 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_58 = true := by decide +kernel
def v0Block6_59 : List NodeSpec := [([0,2,3,5,6,45,109],[],[0]),([0,2,3,5,6,45,110],[],[0]),([1,2,5,6,45,49,313],[48],[0]),([0,2,5,6,45,49,112],[],[0]),([0,2,5,6,45,49,110],[],[0]),([1,2,3,5,6,45,289],[],[0]),([0,2,3,5,6,45,120],[],[0]),([0,1,2,5,6,45,63],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_59 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_59 = true := by decide +kernel
def v0Block6_60 : List NodeSpec := [([0,1,2,3,5,6,125],[],[0]),([0,1,2,3,5,6,329],[],[0]),([1,2,3,5,6,45,291],[],[0]),([1,2,3,5,6,45,330],[],[0]),([0,1,2,3,5,45,69],[],[0]),([0,1,2,3,6,45,68],[],[0]),([0,2,5,6,42,45,100],[],[0]),([0,2,3,5,6,45,243],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_60 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_60 = true := by decide +kernel
def v0Block6_61 : List NodeSpec := [([0,2,5,6,42,45,101],[],[0]),([0,2,3,5,6,45,257],[],[0]),([0,1,2,3,5,45,126],[],[0]),([0,1,2,3,5,26,125],[],[0]),([0,1,2,3,6,45,126],[],[0]),([0,1,2,3,6,26,125],[],[0]),([0,1,2,3,26,50,56],[],[0]),([1,2,3,5,26,64,289],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_61 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_61 = true := by decide +kernel
def v0Block6_62 : List NodeSpec := [([1,2,3,4,5,126,289],[],[0]),([0,2,3,5,26,64,119],[],[0]),([0,2,3,4,5,119,126],[],[0]),([0,2,3,5,26,64,120],[],[0]),([0,2,3,4,5,120,126],[],[0]),([0,1,2,5,26,63,64],[],[0]),([0,1,2,4,5,63,126],[],[0]),([1,2,3,5,26,64,290],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_62 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_62 = true := by decide +kernel
def v0Block6_63 : List NodeSpec := [([0,2,3,5,26,64,121],[],[0]),([0,2,3,5,26,64,123],[],[0]),([0,1,2,5,26,64,67],[],[0]),([0,1,2,3,5,28,64],[],[0]),([0,1,2,3,26,28,64],[],[0]),([0,1,2,3,26,56,64],[],[0]),([0,1,2,3,5,26,124],[290],[0]),([0,1,2,3,26,29,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_63 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_63 = true := by decide +kernel
def v0Block6_64 : List NodeSpec := [([0,1,2,3,5,64,126],[],[0]),([0,1,2,3,5,26,64],[],[0]),([0,1,2,3,4,5,337],[],[0]),([1,2,3,4,5,126,311],[],[0]),([0,2,3,4,5,126,127],[],[0]),([0,2,3,4,5,126,128],[],[0]),([0,1,2,4,5,126,129],[],[0]),([0,1,2,3,5,125,126],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_64 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_64 = true := by decide +kernel
def v0Block6_65 : List NodeSpec := [([1,2,3,6,26,64,289],[],[0]),([1,2,3,4,6,126,289],[],[0]),([0,2,3,6,26,64,119],[],[0]),([0,2,3,4,6,119,126],[],[0]),([0,2,3,6,26,64,120],[],[0]),([0,2,3,4,6,120,126],[],[0]),([0,1,2,6,26,63,64],[],[0]),([0,1,2,4,6,63,126],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_65 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_65 = true := by decide +kernel
def v0Block6_66 : List NodeSpec := [([1,2,3,6,26,64,290],[],[0]),([0,2,3,6,26,64,121],[],[0]),([0,2,3,6,26,64,123],[],[0]),([0,1,2,6,26,64,67],[],[0]),([0,1,2,3,6,29,64],[],[0]),([0,1,2,3,26,50,64],[],[0]),([0,1,2,3,6,26,124],[290],[0]),([0,1,2,3,6,64,126],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_66 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_66 = true := by decide +kernel
def v0Block6_67 : List NodeSpec := [([0,1,2,3,6,26,64],[],[0]),([0,1,2,3,4,6,337],[],[0]),([1,2,3,4,6,126,311],[],[0]),([0,2,3,4,6,126,127],[],[0]),([0,2,3,4,6,126,128],[],[0]),([0,1,2,4,6,126,129],[],[0]),([0,1,2,3,6,125,126],[],[0]),([1,2,3,4,5,6,331],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_67 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_67 = true := by decide +kernel
def v0Block6_68 : List NodeSpec := [([0,2,3,4,5,6,319],[],[0]),([0,1,2,4,5,6,333],[],[0]),([0,1,2,3,5,6,124],[290],[0]),([0,1,2,3,4,6,126],[],[0]),([0,1,2,3,4,5,126],[],[0]),([2,3,5,6,64,119,289],[],[0]),([2,3,5,6,64,120,289],[],[0]),([1,3,4,5,6,27,339],[2,8,12,40,303,304],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_68 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_68 = true := by decide +kernel
def v0Block6_69 : List NodeSpec := [([1,2,3,5,6,64,153],[],[0]),([1,2,3,5,6,71,153],[],[0]),([1,2,5,6,63,64,289],[],[0]),([2,3,5,6,64,121,289],[],[0]),([2,3,5,6,64,123,289],[],[0]),([1,2,5,6,64,67,289],[],[0]),([1,2,3,5,28,64,289],[],[0]),([1,2,3,6,29,64,289],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_69 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_69 = true := by decide +kernel
def v0Block6_70 : List NodeSpec := [([0,3,5,6,62,64,119],[],[0]),([0,2,5,6,63,64,119],[],[0]),([0,2,3,4,5,6,340],[111],[0]),([2,3,5,6,64,119,290],[],[0]),([0,3,5,6,64,66,119],[],[0]),([0,2,5,6,64,67,119],[],[0]),([0,2,3,5,6,64,211],[310],[0]),([0,2,3,5,28,64,119],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_70 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_70 = true := by decide +kernel
def v0Block6_71 : List NodeSpec := [([0,2,3,6,29,64,119],[],[0]),([0,2,3,5,6,64,123],[],[0]),([0,2,3,5,6,64,120],[],[0]),([1,2,3,5,6,64,343],[],[0]),([0,1,3,5,6,64,344],[],[0]),([0,1,2,5,6,64,345],[],[0]),([0,2,3,5,6,119,282],[],[0]),([2,3,5,6,61,64,120],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_71 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_71 = true := by decide +kernel
def v0Block6_72 : List NodeSpec := [([2,3,5,6,61,71,120],[],[0]),([0,3,5,6,62,64,120],[],[0]),([0,2,5,6,63,64,120],[],[0]),([2,3,5,6,64,120,290],[],[0]),([0,3,5,6,64,65,120],[],[0]),([0,3,5,6,64,66,120],[],[0]),([0,2,5,6,64,67,120],[],[0]),([0,2,3,5,6,64,139],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_72 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_72 = true := by decide +kernel
def v0Block6_73 : List NodeSpec := [([0,2,3,5,6,64,140],[329],[0]),([0,2,3,5,28,64,120],[],[0]),([0,2,3,6,29,64,120],[],[0]),([0,2,3,4,5,6,346],[],[0]),([1,2,5,6,63,64,328],[],[0]),([0,2,5,6,63,64,144],[],[0]),([0,2,4,5,6,63,347],[],[0]),([0,4,5,6,27,140,143],[12,333],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_73 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_73 = true := by decide +kernel
def v0Block6_74 : List NodeSpec := [([0,2,5,6,63,64,140],[],[0]),([0,2,5,6,63,71,140],[],[0]),([0,2,4,5,6,63,340],[111],[0]),([1,2,5,6,63,64,290],[],[0]),([0,2,5,6,63,64,121],[],[0]),([0,2,5,6,63,64,123],[],[0]),([0,1,2,5,28,63,64],[],[0]),([0,1,2,6,29,63,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_74 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_74 = true := by decide +kernel
def v0Block6_75 : List NodeSpec := [([0,1,2,4,5,6,349],[],[0]),([2,3,5,6,64,121,290],[],[0]),([2,3,5,6,64,123,290],[],[0]),([1,2,3,5,6,64,152],[],[0]),([1,2,5,6,64,67,290],[],[0]),([1,2,3,5,28,64,290],[],[0]),([1,2,3,6,29,64,290],[],[0]),([0,3,5,6,64,66,121],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_75 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_75 = true := by decide +kernel
def v0Block6_76 : List NodeSpec := [([0,2,5,6,64,67,121],[],[0]),([0,2,3,5,6,64,217],[336],[0]),([0,2,3,5,28,64,121],[],[0]),([0,2,3,6,29,64,121],[],[0]),([0,2,3,5,6,121,123],[],[0]),([1,2,3,5,6,64,351],[],[0]),([0,1,3,5,6,64,352],[],[0]),([0,1,2,5,6,64,353],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_76 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_76 = true := by decide +kernel
def v0Block6_77 : List NodeSpec := [([2,3,5,6,64,70,123],[70],[0]),([0,3,5,6,64,66,123],[],[0]),([0,2,5,6,64,67,123],[],[0]),([0,2,3,5,6,64,146],[],[0]),([0,2,3,5,6,64,147],[337],[0]),([0,2,3,5,28,64,123],[],[0]),([0,2,3,6,29,64,123],[],[0]),([1,2,5,6,64,67,334],[71],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_77 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_77 = true := by decide +kernel
def v0Block6_78 : List NodeSpec := [([0,2,5,6,64,67,149],[],[0]),([0,2,5,6,64,67,147],[],[0]),([0,1,2,5,28,64,67],[],[0]),([0,1,2,6,29,64,67],[],[0]),([1,2,3,5,28,64,291],[],[0]),([1,2,3,5,6,64,291],[],[0]),([1,2,3,6,29,64,183],[],[0]),([0,1,2,3,5,57,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_78 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_78 = true := by decide +kernel
def v0Block6_79 : List NodeSpec := [([1,2,3,5,6,64,330],[],[0]),([0,1,2,3,6,51,64],[],[0]),([0,2,3,5,6,64,346],[],[0]),([0,2,3,5,6,64,342],[],[0]),([1,3,4,5,6,38,354],[1,2,3,8,12,40],[0]),([1,2,3,5,6,64,94],[17],[0]),([1,2,3,5,6,64,174],[],[0]),([1,2,3,5,6,64,175],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_79 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_79 = true := by decide +kernel
def v0Block6_80 : List NodeSpec := [([1,2,3,5,6,64,176],[17],[0]),([1,2,3,4,6,38,197],[0],[0]),([1,2,3,5,6,64,177],[],[0]),([2,3,4,5,6,38,58],[1,2,3,8,11,12],[0]),([1,2,4,5,6,38,355],[1,2,3,74,343,344],[0]),([1,2,3,5,6,64,181],[17],[0]),([1,2,3,4,5,38,188],[],[0]),([2,3,4,5,6,38,90],[1,2,3,8,12,29],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_80 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_80 = true := by decide +kernel
def v0Block6_81 : List NodeSpec := [([1,2,4,5,6,38,356],[1,2,3,12,345,346],[0]),([1,2,3,5,6,64,238],[17],[0]),([1,2,3,4,5,6,357],[8,12,40],[0]),([1,2,3,5,6,64,335],[],[0]),([1,2,3,5,6,64,336],[],[0]),([0,4,5,6,8,14,38],[140,141,142],[0,1]),([0,2,3,5,6,8,64],[348],[0]),([0,2,3,4,5,6,358],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_81 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_81 = true := by decide +kernel
def v0Block6_82 : List NodeSpec := [([0,2,3,5,6,9,64],[],[0]),([0,2,3,5,6,10,64],[],[0]),([0,2,3,5,6,11,64],[],[0]),([0,2,3,5,6,64,154],[],[0]),([0,2,4,5,6,155,157],[],[0]),([0,2,3,5,6,64,155],[],[0]),([0,1,2,5,6,18,64],[],[0]),([0,1,2,5,6,19,64],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_82 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_82 = true := by decide +kernel
def v0Block6_83 : List NodeSpec := [([0,1,2,5,6,64,156],[],[0]),([0,1,2,5,6,64,157],[],[0]),([0,1,2,3,6,37,64],[],[0]),([0,1,2,3,5,64,158],[],[0]),([1,3,4,5,6,28,359],[],[0]),([1,2,3,4,5,126,291],[],[0]),([1,2,3,4,6,126,291],[],[0]),([0,4,5,6,8,14,50],[140,141],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_83 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_83 = true := by decide +kernel
def v0Block6_84 : List NodeSpec := [([0,1,2,3,4,6,361],[],[0]),([1,2,3,4,5,126,183],[],[0]),([1,2,3,4,5,29,210],[],[0]),([0,1,2,3,4,5,362],[],[0]),([0,1,2,3,5,28,125],[],[0]),([1,2,3,4,6,126,183],[],[0]),([1,2,3,4,6,29,210],[],[0]),([0,1,2,3,6,29,125],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_84 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_84 = true := by decide +kernel
def v0Block6_85 : List NodeSpec := [([1,3,4,5,6,29,363],[],[0]),([1,2,3,4,29,182,195],[],[0]),([0,2,3,4,5,6,365],[],[0]),([1,2,3,5,6,56,204],[],[0]),([1,2,3,4,6,68,196],[0],[0]),([1,2,3,4,6,56,218],[],[0]),([0,4,5,6,8,14,56],[140,141],[0,1]),([0,2,3,5,6,56,228],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_85 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_85 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9 ++ v0Block6_10 ++ v0Block6_11 ++ v0Block6_12 ++ v0Block6_13 ++ v0Block6_14 ++ v0Block6_15 ++ v0Block6_16 ++ v0Block6_17 ++ v0Block6_18 ++ v0Block6_19 ++ v0Block6_20 ++ v0Block6_21 ++ v0Block6_22 ++ v0Block6_23 ++ v0Block6_24 ++ v0Block6_25 ++ v0Block6_26 ++ v0Block6_27 ++ v0Block6_28 ++ v0Block6_29 ++ v0Block6_30 ++ v0Block6_31 ++ v0Block6_32 ++ v0Block6_33 ++ v0Block6_34 ++ v0Block6_35 ++ v0Block6_36 ++ v0Block6_37 ++ v0Block6_38 ++ v0Block6_39 ++ v0Block6_40 ++ v0Block6_41 ++ v0Block6_42 ++ v0Block6_43 ++ v0Block6_44 ++ v0Block6_45 ++ v0Block6_46 ++ v0Block6_47 ++ v0Block6_48 ++ v0Block6_49 ++ v0Block6_50 ++ v0Block6_51 ++ v0Block6_52 ++ v0Block6_53 ++ v0Block6_54 ++ v0Block6_55 ++ v0Block6_56 ++ v0Block6_57 ++ v0Block6_58 ++ v0Block6_59 ++ v0Block6_60 ++ v0Block6_61 ++ v0Block6_62 ++ v0Block6_63 ++ v0Block6_64 ++ v0Block6_65 ++ v0Block6_66 ++ v0Block6_67 ++ v0Block6_68 ++ v0Block6_69 ++ v0Block6_70 ++ v0Block6_71 ++ v0Block6_72 ++ v0Block6_73 ++ v0Block6_74 ++ v0Block6_75 ++ v0Block6_76 ++ v0Block6_77 ++ v0Block6_78 ++ v0Block6_79 ++ v0Block6_80 ++ v0Block6_81 ++ v0Block6_82 ++ v0Block6_83 ++ v0Block6_84 ++ v0Block6_85
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩,v0Test6_10⟩,v0Test6_11⟩,v0Test6_12⟩,v0Test6_13⟩,v0Test6_14⟩,v0Test6_15⟩,v0Test6_16⟩,v0Test6_17⟩,v0Test6_18⟩,v0Test6_19⟩,v0Test6_20⟩,v0Test6_21⟩,v0Test6_22⟩,v0Test6_23⟩,v0Test6_24⟩,v0Test6_25⟩,v0Test6_26⟩,v0Test6_27⟩,v0Test6_28⟩,v0Test6_29⟩,v0Test6_30⟩,v0Test6_31⟩,v0Test6_32⟩,v0Test6_33⟩,v0Test6_34⟩,v0Test6_35⟩,v0Test6_36⟩,v0Test6_37⟩,v0Test6_38⟩,v0Test6_39⟩,v0Test6_40⟩,v0Test6_41⟩,v0Test6_42⟩,v0Test6_43⟩,v0Test6_44⟩,v0Test6_45⟩,v0Test6_46⟩,v0Test6_47⟩,v0Test6_48⟩,v0Test6_49⟩,v0Test6_50⟩,v0Test6_51⟩,v0Test6_52⟩,v0Test6_53⟩,v0Test6_54⟩,v0Test6_55⟩,v0Test6_56⟩,v0Test6_57⟩,v0Test6_58⟩,v0Test6_59⟩,v0Test6_60⟩,v0Test6_61⟩,v0Test6_62⟩,v0Test6_63⟩,v0Test6_64⟩,v0Test6_65⟩,v0Test6_66⟩,v0Test6_67⟩,v0Test6_68⟩,v0Test6_69⟩,v0Test6_70⟩,v0Test6_71⟩,v0Test6_72⟩,v0Test6_73⟩,v0Test6_74⟩,v0Test6_75⟩,v0Test6_76⟩,v0Test6_77⟩,v0Test6_78⟩,v0Test6_79⟩,v0Test6_80⟩,v0Test6_81⟩,v0Test6_82⟩,v0Test6_83⟩,v0Test6_84⟩,v0Test6_85⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([2,3,4,5,6,7,25],[0,1,2,5,8,9],[0]),([2,3,4,5,6,7,13,26],[1,4,5,6,8,10,11,12,14],[0]),([2,3,4,5,6,7,13,27],[1,4,5,6,8,11,12,15,17],[0]),([2,3,4,5,6,7,13,28],[1,8,18,19],[0]),([2,3,4,5,6,7,13,29],[1,8,20,21],[0]),([2,3,4,5,6,7,53],[1,2,8,9,22,23,24,25],[0]),([2,3,4,5,6,7,80],[0,1,2,8,9,27],[0]),([2,3,4,5,6,7,26,78],[1,8,10,12,14,26,27,28,29],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([2,3,4,5,6,7,27,78],[1,8,12,15,17,26,27,28,29],[0]),([2,3,4,5,6,7,28,78],[1,8,18,19],[0]),([2,3,4,5,6,7,29,78],[1,8,20,21],[0]),([2,3,4,5,6,7,87],[1,2,8,9,30,31,32,33],[0]),([2,3,4,5,6,7,26,95],[1,12,35,37,38,39],[0]),([1,3,4,5,6,7,26,39],[2,12,40,41,42,43],[0]),([1,2,4,5,6,7,26,41],[3,12,44,45,46],[0]),([1,2,3,4,5,6,7,43],[1,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([1,2,3,5,6,7,45],[13,14,47,48,49],[0]),([1,2,3,4,5,6,7,45],[1,2,3,8,12,14,40],[0]),([1,2,3,5,6,7,26,45],[0,47,48,49],[0]),([1,2,3,4,5,7,26,27],[],[0]),([1,2,3,4,6,7,26,27],[],[0]),([1,2,3,4,6,7,26,28],[0],[0]),([1,2,3,4,5,7,26,29],[0],[0]),([1,2,3,4,5,6,26,30],[1,8,12,40,50,51,52],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([1,2,3,4,5,6,7,28],[1,8],[0]),([1,2,3,4,5,6,26,31],[1,8,12,40,53,54,55],[0]),([1,2,3,4,5,6,7,29],[1,8],[0]),([1,2,3,4,5,6,26,60],[1,12,35,40,56,57,58],[0]),([2,3,4,5,6,7,27,120],[1,12,59,61,62,63],[0]),([1,3,4,5,6,7,27,62],[2,12,40,64,65,66],[0]),([1,2,4,5,6,7,27,63],[3,12,67,68,69],[0]),([1,2,3,5,6,7,64],[16,17,70,71,72],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([1,2,3,4,5,6,7,64],[1,2,3,8,12,17,40],[0]),([1,2,3,5,6,7,27,64],[0,70,71,72],[0]),([1,2,3,4,5,6,7,38],[1,2,3,8,12,40],[0]),([1,2,3,4,5,7,27,28],[0],[0]),([1,2,3,4,6,7,27,29],[0],[0]),([1,2,3,4,5,6,27,30],[1,8,12,40,50,51,52],[0]),([1,2,3,4,5,6,27,31],[1,8,12,40,53,54,55],[0]),([1,2,3,4,5,6,27,61],[1,8,12,25,40,73,74],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([2,3,4,5,6,7,28,55],[1,8,18,19,77],[0]),([1,2,3,4,5,6,7,50],[1,8],[0]),([1,2,3,4,5,6,7,74],[1,8],[0]),([1,2,3,4,5,7,28,29],[],[0]),([1,2,3,4,6,7,28,29],[],[0]),([1,2,3,4,5,6,28,30],[1,8],[0]),([1,2,3,4,5,6,7,26],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,28,31],[1,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([1,2,3,4,5,6,7,27],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,28,75],[1,8,75],[0]),([2,3,4,5,6,7,29,131],[1,8,20,21,79],[0]),([1,2,3,4,5,6,7,56],[1,8],[0]),([1,2,3,4,5,6,7,76],[1,8],[0]),([1,2,3,4,5,6,29,30],[1,8],[0]),([1,2,3,4,5,6,29,31],[1,8],[0]),([1,2,3,4,5,6,29,73],[1,8,82],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Block7_7 : List NodeSpec := [([1,2,3,4,5,6,133],[1,8,40,52,74],[0]),([1,2,3,4,5,6,114],[1,8,12,40,74,84,85,86,87,88],[0]),([1,2,3,4,5,6,135],[1,8,40,55,74],[0]),([1,2,3,4,5,6,116],[1,8,12,40,74,90,91,92,93,94],[0]),([1,3,4,5,6,179],[8,9,12,40,98,99,100,101],[0]),([1,2,3,4,5,6,20,113],[0,1,97],[0]),([1,2,3,4,5,6,21,113],[0,1,97],[0]),([1,2,3,4,5,6,22,113],[1,8,82],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_7 = true := by decide +kernel
def v0Block7_8 : List NodeSpec := [([1,2,3,4,5,6,23,113],[1,8,82],[0]),([1,2,3,4,5,6,26,113],[1,8,12,40,83,96,97],[0]),([1,2,3,4,5,6,27,113],[1,8,12,40,82,83,96,97],[0]),([1,2,3,4,5,6,28,113],[1,8],[0]),([1,2,3,4,5,6,29,113],[0,1,8,82],[0]),([2,3,4,5,6,26,95,178],[1,12,38,39,101],[0]),([2,3,4,5,6,26,103,178],[8,82,95,102,103],[0]),([1,2,4,5,6,26,41,178],[3,12,46,102,104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_8 = true := by decide +kernel
def v0Block7_9 : List NodeSpec := [([1,2,3,4,5,6,43,178],[1,2,3,8,12,40],[0]),([1,2,3,5,6,45,178],[14,48],[0,1]),([1,2,3,4,5,6,45,178],[0,1,2,3,8,12,14,40],[0]),([1,2,3,5,6,26,45,178],[0,48],[0,1]),([1,2,3,4,5,26,27,178],[],[0]),([1,2,3,4,6,26,27,178],[14,17],[0]),([1,2,3,4,6,26,28,178],[0,19],[0]),([1,2,3,4,5,26,29,178],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_9 = true := by decide +kernel
def v0Block7_10 : List NodeSpec := [([1,2,3,4,5,6,28,178],[],[0]),([1,2,3,4,5,6,29,178],[0,8,21],[0]),([1,2,3,4,5,6,26,183],[0,8,12,40,105,106,107,108],[0]),([1,2,3,4,5,6,186],[0,8,12,40,109,110],[0]),([1,2,3,4,5,6,26,186],[0,109,110],[0,1]),([1,2,3,4,5,6,178,186],[0],[0]),([2,3,4,5,6,27,119,178],[8,82,95,102,111,112],[0]),([2,3,4,5,6,27,120,178],[1,8,12,62,63,101],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_10 = true := by decide +kernel
def v0Block7_11 : List NodeSpec := [([1,2,4,5,6,27,63,178],[3,12,69,102,104],[0]),([1,2,3,5,6,64,178],[17,71],[0,1]),([1,2,3,4,5,6,64,178],[0,1,2,3,8,12,17,40],[0]),([1,2,3,5,6,27,64,178],[0,17,71],[0,1]),([1,2,3,4,5,6,38,178],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,27,28,178],[0],[0]),([1,2,3,4,6,27,29,178],[0,21],[0]),([1,2,3,4,5,27,182],[114,115],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_11 = true := by decide +kernel
def v0Block7_12 : List NodeSpec := [([1,2,3,4,5,6,27,182],[8,12,40,116,120,121,127],[0,1]),([1,2,3,4,5,27,178,182],[8],[0]),([1,2,3,4,5,6,27,183],[0,8,12,40,105,106,107,108],[0]),([1,2,3,4,5,27,178,184],[0],[0]),([1,2,3,4,5,6,50,178],[128],[0]),([1,2,3,4,5,6,74,178],[0,19],[0]),([1,2,3,4,5,28,29,178],[],[0]),([1,2,3,4,6,28,29,178],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_12 = true := by decide +kernel
def v0Block7_13 : List NodeSpec := [([1,2,3,4,5,6,26,178],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,27,178],[0,1,2,3,8,12,17,40],[0]),([1,2,3,4,5,6,28,182],[0],[0,1]),([1,2,3,4,5,6,28,183],[],[0]),([1,2,3,4,5,6,199],[0,8,12,40,129,130],[0,1]),([1,2,3,4,5,6,28,199],[0],[0,1]),([1,2,3,4,5,6,178,199],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,56,178],[0,8,131],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_13 = true := by decide +kernel
def v0Block7_14 : List NodeSpec := [([1,2,3,4,5,6,76,178],[0,8,21],[0]),([1,2,3,4,5,29,182],[8,127,132,133],[0,1]),([1,2,3,4,5,6,29,182],[0,8,21],[0,1]),([1,2,3,4,5,29,178,182],[0,8],[0]),([1,2,3,4,5,29,178,184],[],[0]),([2,3,4,5,6,150],[8,9,12,84,88,101,117,118,119],[0]),([2,3,4,5,6,150,182],[8,9,12,84,88,101,116,117,118,119,135],[0]),([2,3,4,5,6,182,216],[8,12,82,102,116,134,136,137,138],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_14 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_14 = true := by decide +kernel
def v0Block7_15 : List NodeSpec := [([1,2,4,5,6,212],[12,121,122,123,124,125,126,139],[0]),([1,2,4,5,6,182,212],[12,102,104,121,122,123,124,125,126],[0]),([1,2,3,4,5,6,213],[0,8,12,40,115],[0,1]),([1,2,3,4,5,6,215],[0,8,12,40,127],[0]),([1,2,3,4,5,6,178,213],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,178,215],[0,1,2,3,8,12,40,127],[0]),([1,2,3,4,5,6,182,184],[0,8,12,40],[0]),([1,2,3,4,5,6,204],[8,40,74,108],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_15 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_15 = true := by decide +kernel
def v0Block7_16 : List NodeSpec := [([1,2,3,4,5,6,195],[0,8,12,40,74,82,101,151,152],[0]),([1,2,3,4,5,6,182],[0,8,12,40,74,127],[0]),([1,2,3,4,5,6,178,198],[],[0]),([1,2,3,4,5,6,178,223],[0,154],[0]),([1,3,4,5,6,240],[8,9,12,40,101,158,159,160],[0]),([1,2,3,4,5,6,20,115],[1,8,82],[0]),([1,2,3,4,5,6,21,115],[1,8,82],[0]),([1,2,3,4,5,6,22,115],[0,1,157],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_16 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_16 = true := by decide +kernel
def v0Block7_17 : List NodeSpec := [([1,2,3,4,5,6,23,115],[0,1,157],[0]),([1,2,3,4,5,6,26,115],[1,8,12,40,82,89,156,157],[0]),([1,2,3,4,5,6,27,115],[1,8,12,40,89,156,157],[0]),([1,2,3,4,5,6,28,115],[1,8],[0]),([1,2,3,4,5,6,29,115],[0,1,8,82],[0]),([2,3,4,5,6,26,95,239],[1,8,12,38,39,101],[0]),([2,3,4,5,6,26,103,239],[1,8,82,102,155,161],[0]),([1,2,4,5,6,26,41,239],[3,12,46,102,104],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_17 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_17 = true := by decide +kernel
def v0Block7_18 : List NodeSpec := [([1,2,3,4,5,6,43,239],[0,1,2,3,8,12,40],[0]),([1,2,3,5,6,45,239],[14,48],[0,1]),([1,2,3,4,5,6,45,239],[0,1,2,3,8,12,14,40],[0]),([1,2,3,5,6,26,45,239],[0,14,48],[0,1]),([1,2,3,4,5,26,27,239],[17],[0]),([1,2,3,4,6,26,27,239],[],[0]),([1,2,3,4,6,26,28,239],[0],[0]),([1,2,3,4,5,26,29,239],[0,21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_18 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_18 = true := by decide +kernel
def v0Block7_19 : List NodeSpec := [([1,2,3,4,5,6,28,239],[],[0]),([1,2,3,4,6,26,195],[152],[0,1]),([1,2,3,4,5,6,26,195],[8,12,40,82,101,151,152],[0,1]),([1,2,3,4,6,26,195,239],[152],[0]),([1,2,3,4,6,26,239,242],[0],[0]),([1,2,3,4,5,6,29,239],[0,8,21],[0]),([2,3,4,5,6,27,119,239],[8,82,102,111,112,155],[0]),([2,3,4,5,6,27,120,239],[1,12,62,63,101],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_19 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_19 = true := by decide +kernel
def v0Block7_20 : List NodeSpec := [([1,2,4,5,6,27,63,239],[3,12,69,102,104],[0]),([1,2,3,5,6,64,239],[17,71],[0,1]),([1,2,3,4,5,6,64,239],[0,1,2,3,8,12,17,40],[0]),([1,2,3,5,6,27,64,239],[0,71],[0,1]),([1,2,3,4,5,6,38,239],[1,2,3,8,12,40],[0]),([1,2,3,4,5,27,28,239],[0],[0]),([1,2,3,4,6,27,29,239],[0],[0]),([1,2,3,4,5,6,246],[0,8,12,40,170,171],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_20 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_20 = true := by decide +kernel
def v0Block7_21 : List NodeSpec := [([1,2,3,4,5,6,27,246],[0,170,171],[0,1]),([1,2,3,4,5,6,239,246],[0],[0]),([1,2,3,4,5,6,50,239],[],[0]),([1,2,3,4,5,6,74,239],[0,19],[0]),([1,2,3,4,5,28,29,239],[],[0]),([1,2,3,4,6,28,29,239],[],[0]),([1,2,3,4,5,6,26,239],[0,1,2,3,8,12,14,40],[0]),([1,2,3,4,5,6,28,195],[0],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_21 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_21 = true := by decide +kernel
def v0Block7_22 : List NodeSpec := [([1,2,3,4,5,6,27,239],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,248],[0,8,12,40,172,173],[0,1]),([1,2,3,4,5,6,28,248],[0],[0,1]),([1,2,3,4,5,6,239,248],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,56,239],[0,8],[0]),([1,2,3,4,5,6,76,239],[0,8],[0]),([1,2,3,4,6,29,195],[152,174,175],[0,1]),([1,2,3,4,5,6,29,195],[0,8,21],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_22 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_22 = true := by decide +kernel
def v0Block7_23 : List NodeSpec := [([1,2,3,4,6,29,195,239],[0,152],[0]),([1,2,3,4,6,29,239,242],[],[0]),([2,3,4,5,6,8,195],[8,12,74,101,142,143,147,151],[0]),([2,3,4,5,6,9,195],[8,9,12,74,82,144,145,151,180],[0]),([2,3,4,5,6,10,195],[0,8,12,82,102,152,180,181],[0]),([2,3,4,5,6,11,195],[0,8,9,12,101,152,184],[0]),([2,3,4,5,6,195,205],[1,8,12,82,102,180,185,189],[0]),([2,3,4,5,6,136],[8,9,12,90,94,101,162,163,164],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_23 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_23 = true := by decide +kernel
def v0Block7_24 : List NodeSpec := [([2,3,4,5,6,136,195],[8,9,12,82,90,94,101,135,162,163,164],[0]),([1,2,4,5,6,18,195],[0,9,74,147,151,152,187,190],[0,1]),([1,2,4,5,6,19,195],[0,12,102,104,151,152,192,193],[0]),([1,2,4,5,6,195,206],[3,9,12,74,147,151,188,194,195],[0,1]),([1,2,4,5,6,207],[12,102,104,151,165,166,167,168,169],[0]),([1,2,4,5,6,195,207],[12,102,104,151,165,166,167,168,169,196],[0]),([1,2,3,4,5,6,20,195],[],[0,1]),([1,2,3,4,5,6,21,195],[8],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_24 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_24 = true := by decide +kernel
def v0Block7_25 : List NodeSpec := [([1,2,3,4,5,6,22,195],[0],[0,1]),([1,2,3,4,5,6,23,195],[0,152],[0,1]),([1,2,3,4,5,6,208],[0,8,12,40,152],[0,1]),([1,2,3,4,5,6,195,208],[8,12,40,82,101,151],[0,1]),([1,2,3,4,5,6,209],[0,8,12,40,152],[0,1]),([1,2,3,4,5,6,195,209],[8,12,40,82,101,151,152],[0,1]),([1,2,3,4,5,6,27,195],[0,8,12,17,40,82,101,151,152],[0]),([1,2,3,4,5,6,188,195],[0,1,2,3,135,152,196,197],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_25 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_25 = true := by decide +kernel
def v0Block7_26 : List NodeSpec := [([1,2,3,4,5,6,208,239],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,209,239],[1,2,3,8,12,40],[0]),([1,2,3,4,5,6,195,241],[0,8,12,40,152,198,199,200],[0]),([1,2,3,4,5,6,195,242],[0,8,12,40],[0]),([1,2,3,4,5,6,239,267],[],[0]),([1,2,3,4,5,6,239,268],[0,202],[0]),([0,1,2,3,4,5,6,278],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,281],[0,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_26 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_26 = true := by decide +kernel
def v0Block7_27 : List NodeSpec := [([0,1,2,3,4,5,6,280],[0,8],[0]),([0,1,2,3,4,5,6,283],[0,8],[0]),([0,1,2,3,5,6,12,45],[14],[0]),([0,1,2,3,4,5,6,288],[0,1,8],[0]),([0,1,2,3,5,6,12,64],[17],[0]),([0,1,2,3,4,5,27,98],[8],[0]),([0,1,2,3,4,5,27,287],[0],[0]),([0,1,2,3,4,5,6,292],[0,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_27 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_27 = true := by decide +kernel
def v0Block7_28 : List NodeSpec := [([0,1,2,3,4,5,29,98],[0],[0]),([0,1,2,3,4,5,29,287],[],[0]),([0,1,2,3,4,5,22,98],[0],[0]),([0,1,2,3,4,5,23,98],[],[0]),([0,1,2,3,4,5,6,279],[0,2,3,8,12,40,206],[0]),([0,1,2,3,4,5,6,26],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,28],[0,8],[0]),([0,1,2,3,4,5,6,284],[0,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_28 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_28 = true := by decide +kernel
def v0Block7_29 : List NodeSpec := [([1,2,3,4,5,6,26,293],[1,4,5,6,8,12,40,135],[0]),([1,2,3,4,5,6,27,293],[1,4,5,6,8,12,40],[0]),([1,2,3,4,5,6,28,293],[1,135],[0]),([1,2,3,4,5,6,29,293],[0,8],[0]),([0,1,3,4,5,6,17,26],[7,8,12,101,212,213,214],[0]),([0,1,3,4,5,6,17,27],[7,8,12,40,212,213,214],[0]),([0,1,3,4,5,6,17,28],[8,212],[0]),([0,1,3,4,5,6,17,29],[8,212],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_29 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_29 = true := by decide +kernel
def v0Block7_30 : List NodeSpec := [([0,1,2,3,4,5,6,32],[0,1,8],[0]),([0,1,2,3,4,5,6,33],[0,2,8,40,215],[0]),([0,1,2,3,4,5,6,35],[0,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,34],[0,8],[0]),([0,1,2,3,5,6,13,45],[13,14],[0]),([0,1,2,3,4,5,26,53],[8],[0]),([0,1,2,3,4,5,26,54],[0],[0]),([0,1,2,3,5,6,13,64],[16,17],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_30 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_30 = true := by decide +kernel
def v0Block7_31 : List NodeSpec := [([0,1,2,3,4,5,6,72],[0,1,2,8,40],[0]),([0,1,2,3,4,5,28,53],[0],[0]),([0,1,2,3,4,5,28,54],[],[0]),([0,1,2,3,4,5,6,77],[0,8],[0]),([0,1,2,3,4,5,6,36],[0,8],[0]),([0,1,2,3,4,5,6,27],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,29],[0,8],[0]),([0,1,2,3,4,5,6,294],[0,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_31 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_31 = true := by decide +kernel
def v0Block7_32 : List NodeSpec := [([1,2,3,4,5,6,26,296],[1,8,12,26,27,28,40],[0]),([1,2,3,4,5,6,27,296],[1,8,12,26,27,28,40,135],[0]),([1,2,3,4,5,6,28,296],[1,135],[0]),([1,2,3,4,5,6,29,296],[0,8],[0]),([0,1,3,4,5,6,26,79],[7,8,12,40,221,222,223],[0]),([0,1,3,4,5,6,27,79],[7,8,12,101,221,222,223],[0]),([0,1,3,4,5,6,28,79],[8,221],[0]),([0,1,3,4,5,6,29,79],[8,221],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_32 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_32 = true := by decide +kernel
def v0Block7_33 : List NodeSpec := [([0,1,2,3,4,5,6,81],[0,8,34],[0]),([0,1,2,3,4,5,6,85],[0,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,83],[0,2,8,40],[0]),([0,1,2,3,4,5,6,86],[0,8],[0]),([0,1,2,3,5,6,45,78],[13,14],[0]),([0,1,2,3,4,5,6,91],[0,1,2,8,40],[0]),([0,1,2,3,5,6,64,78],[16,17],[0]),([0,1,2,3,4,6,27,87],[8,30],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_33 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_33 = true := by decide +kernel
def v0Block7_34 : List NodeSpec := [([0,1,2,3,4,6,27,89],[0,224],[0]),([0,1,2,3,4,6,28,87],[0],[0]),([0,1,2,3,4,6,28,89],[],[0]),([0,1,2,3,4,5,6,92],[0,8],[0]),([0,1,2,3,4,5,6,82],[0,8,34],[0]),([0,1,2,3,4,5,6,297],[0,8],[0]),([0,1,2,3,4,5,6,299],[0,8],[0]),([0,1,2,3,4,5,6,302],[0,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_34 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_34 = true := by decide +kernel
def v0Block7_35 : List NodeSpec := [([0,1,2,3,4,5,6,301],[0,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,303],[0,2,3,8,12,40],[0]),([0,1,2,3,5,6,45,93],[14],[0]),([0,1,2,3,4,6,26,141],[8],[0]),([0,1,2,3,4,6,26,305],[0],[0]),([0,1,2,3,5,6,64,93],[17],[0]),([0,1,2,3,4,5,6,306],[0,1,8],[0]),([0,1,2,3,4,5,6,307],[0,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_35 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_35 = true := by decide +kernel
def v0Block7_36 : List NodeSpec := [([0,1,2,3,4,6,29,141],[0],[0]),([0,1,2,3,4,6,29,305],[],[0]),([0,1,2,3,4,5,6,304],[0,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,300],[0,8],[0]),([1,2,3,4,5,6,309],[0,8,14,40,74],[0]),([1,2,3,4,5,6,27,285],[8,10,12,14,35,36,40],[0]),([1,2,3,4,5,6,28,285],[0],[0]),([1,2,3,4,5,6,29,285],[0,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_36 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_36 = true := by decide +kernel
def v0Block7_37 : List NodeSpec := [([2,3,4,5,6,26,95,285],[12,35,38,39,101],[0]),([2,3,4,5,6,26,103,285],[8,82,102,235,236],[0]),([1,2,3,4,5,6,26,118],[0,8,12,35,40,57,74,82],[0]),([1,2,4,5,6,26,41,285],[12,36,46,102,104],[0]),([1,2,3,5,6,45,285],[14,48],[0,1]),([1,2,3,5,6,26,45,285],[14,48],[0,1]),([1,2,3,4,5,26,27,285],[],[0]),([1,2,3,4,6,26,27,285],[239],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_37 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_37 = true := by decide +kernel
def v0Block7_38 : List NodeSpec := [([1,2,3,4,6,26,28,285],[14,240],[0]),([1,2,3,4,5,26,29,285],[14],[0]),([0,2,3,4,5,6,102],[8,9,39],[0]),([0,2,3,4,5,6,27,95],[8,12,38,39,241],[0]),([0,2,3,4,5,6,28,95],[8,39],[0]),([0,2,3,4,5,6,29,95],[8,39],[0]),([2,3,4,5,6,26,60,95],[12,35,56,58,101],[0]),([0,3,4,5,6,26,39,95],[12,41,241,242,243],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_38 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_38 = true := by decide +kernel
def v0Block7_39 : List NodeSpec := [([0,3,4,5,6,26,40,95],[12,101,104,244,245,246],[0]),([0,2,4,5,6,26,41,95],[12,38,44,104,247],[0]),([0,2,3,4,5,6,26,96],[38,248],[0]),([0,2,3,4,5,6,26,97],[1,9,38,250],[0]),([0,2,3,5,6,45,95],[39,47,251],[0,1]),([0,2,3,5,6,26,45,95],[39,47,251],[0]),([0,2,3,4,5,6,26,102],[1,39],[0]),([0,2,3,4,5,6,26,101],[39,252],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_39 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_39 = true := by decide +kernel
def v0Block7_40 : List NodeSpec := [([0,2,3,4,5,26,27,95],[],[0]),([0,2,3,4,6,26,27,95],[253],[0]),([0,2,3,4,6,26,28,95],[39,254],[0]),([0,2,3,4,5,26,29,95],[39],[0]),([0,1,2,3,5,6,45,95],[14,39],[0]),([2,3,4,5,6,26,103,174],[8,82,102,249,255,256],[0]),([2,3,4,5,6,26,103,177],[8,82,102,236,257],[0]),([0,3,4,5,6,14,26,103],[82,102,141,249,258],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_40 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_40 = true := by decide +kernel
def v0Block7_41 : List NodeSpec := [([0,3,4,5,6,16,26,103],[82,102,236,259,260],[0]),([0,2,4,5,6,18,26,103],[186,187,236,249,261],[0]),([0,2,4,5,6,19,26,103],[102,192,236,262,263],[0]),([0,2,4,5,6,26,41,103],[12,44,45,102,249],[0]),([0,2,4,5,6,42,103],[249,264,265],[0]),([0,2,4,5,6,26,42,103],[9,102,249,264],[0]),([0,2,3,4,5,6,26,192],[7,8,12,82,249,252],[0]),([0,2,3,4,6,20,26,103],[236],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_41 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_41 = true := by decide +kernel
def v0Block7_42 : List NodeSpec := [([0,2,3,4,6,21,26,103],[236],[0]),([0,2,3,4,5,22,26,103],[236],[0]),([0,2,3,4,5,23,26,103],[236],[0]),([0,2,3,4,5,6,43,103],[7,82,102,236,249],[0]),([0,2,3,5,6,26,44,103],[236,266],[0]),([0,2,3,5,6,45,103],[47,49],[0]),([0,2,3,4,5,6,45,103],[1,7,8,47,49,82,102,236,249],[0]),([0,2,3,5,6,26,45,103],[47,49,236],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_42 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_42 = true := by decide +kernel
def v0Block7_43 : List NodeSpec := [([0,2,3,4,5,6,26,190],[7,8,82,102,236,252],[0]),([0,2,3,4,5,26,27,103],[],[0]),([0,2,3,4,6,26,27,103],[],[0]),([0,2,3,4,6,26,28,103],[236],[0]),([0,2,3,4,5,26,29,103],[236],[0]),([0,2,3,4,5,6,28,103],[82,236],[0]),([0,2,3,4,5,6,29,103],[82,236],[0]),([0,2,3,4,5,6,26,95],[1,39],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_43 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_43 = true := by decide +kernel
def v0Block7_44 : List NodeSpec := [([0,2,3,4,5,6,95,103],[35,39,82,236],[0]),([1,2,3,4,5,6,26,320],[0,8,12,40,267,268,269,270],[0]),([0,1,3,4,5,6,26,321],[2,8,12,40,272,273,274],[0]),([0,1,2,4,5,6,26,322],[3,8,12,275,276,277],[0]),([0,1,2,3,5,6,45,52],[13,14,48,252],[0]),([0,1,2,3,5,6,26,295],[0,8,9,12,101,278],[0]),([0,1,2,4,5,6,107],[12,46],[0]),([0,1,2,4,5,6,27,41],[12,44,46,279],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_44 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_44 = true := by decide +kernel
def v0Block7_45 : List NodeSpec := [([0,1,2,4,5,6,28,41],[12,46],[0]),([0,1,2,4,5,6,29,41],[12,46],[0]),([1,2,4,5,6,26,41,308],[12,36,46,102,104],[0]),([0,2,4,5,6,26,41,96],[12,38,104],[0]),([0,2,4,5,6,26,41,106],[12,45,281,282],[0]),([0,1,2,5,6,41,45],[46,48],[0,1]),([0,1,2,5,6,26,41,45],[46,48],[0,1]),([0,1,2,4,5,6,26,107],[3,46],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_45 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_45 = true := by decide +kernel
def v0Block7_46 : List NodeSpec := [([0,1,2,4,5,6,26,49],[283,284],[0]),([0,1,2,4,5,26,27,41],[285],[0]),([0,1,2,4,6,26,27,41],[285],[0]),([0,1,2,4,6,26,28,41],[46,286],[0]),([0,1,2,4,5,26,29,41],[46,287],[0]),([0,1,2,3,5,6,45],[14],[0]),([0,1,2,3,4,5,6,45],[0,1,2,3,8,12,14,40],[0]),([0,1,2,3,4,5,6,108],[0,8,149],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_46 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_46 = true := by decide +kernel
def v0Block7_47 : List NodeSpec := [([0,1,2,3,4,5,6,84],[0,8],[0]),([1,2,3,5,6,45,286],[14,48],[0,1]),([0,2,3,5,6,45,100],[47,49],[0]),([0,1,2,3,5,6,45,105],[13,14,48],[0]),([0,2,3,5,6,45,101],[39,47],[0,1]),([0,1,2,3,5,6,45,101],[14,39,47],[0]),([0,1,2,5,6,45,49],[48,283],[0,1]),([0,1,2,3,5,6,27,45],[13,14,47,48],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_47 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_47 = true := by decide +kernel
def v0Block7_48 : List NodeSpec := [([0,1,2,3,5,6,28,45],[14],[0]),([0,1,2,3,5,6,29,45],[14],[0]),([0,1,2,3,5,6,45,50],[14],[0]),([0,1,2,3,5,6,45,56],[14],[0]),([0,1,2,3,4,5,6,43],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,50],[0,8],[0]),([0,1,2,3,4,5,6,51],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,56],[0,8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_48 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_48 = true := by decide +kernel
def v0Block7_49 : List NodeSpec := [([0,1,2,3,4,5,6,57],[0,1,2,3,8,12,40],[0]),([1,2,3,5,6,26,45,286],[14,48],[0,1]),([0,2,3,5,6,26,45,100],[47,49,288],[0,1]),([0,2,3,5,6,26,45,101],[39],[0,1]),([0,1,2,5,6,26,45,49],[283,289],[0,1]),([0,1,2,3,5,26,27,45],[],[0]),([0,1,2,3,6,26,27,45],[],[0]),([0,1,2,3,6,26,28,45],[14],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_49 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_49 = true := by decide +kernel
def v0Block7_50 : List NodeSpec := [([0,1,2,3,5,26,29,45],[14],[0]),([0,1,2,3,6,26,45,50],[14],[0]),([0,1,2,3,5,26,45,56],[14],[0]),([1,2,3,4,5,26,27,289],[],[0]),([0,2,3,4,5,26,27,119],[],[0]),([0,2,3,4,5,26,27,120],[],[0]),([0,1,2,4,5,26,27,63],[],[0]),([0,1,2,3,5,26,64],[290,292],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_50 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_50 = true := by decide +kernel
def v0Block7_51 : List NodeSpec := [([0,1,2,3,4,5,26,64],[290],[0]),([0,1,2,3,5,26,27,64],[290,292],[0,1]),([0,1,2,3,4,5,26,38],[],[0]),([0,1,2,3,4,5,27,28],[0],[0]),([0,1,2,3,4,26,27,28],[],[0]),([0,1,2,3,4,5,26,29],[0],[0]),([0,1,2,3,4,26,27,29],[],[0]),([0,1,2,3,4,5,126],[293,294],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_51 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_51 = true := by decide +kernel
def v0Block7_52 : List NodeSpec := [([0,1,2,3,4,5,26,126],[293,294],[0,1]),([0,1,2,3,4,5,27,126],[293,294],[0,1]),([1,2,3,4,6,26,27,289],[],[0]),([0,2,3,4,6,26,27,119],[295],[0]),([0,2,3,4,6,26,27,120],[],[0]),([0,1,2,4,6,26,27,63],[],[0]),([0,1,2,3,6,26,64],[290,292],[0,1]),([0,1,2,3,4,6,26,64],[290],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_52 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_52 = true := by decide +kernel
def v0Block7_53 : List NodeSpec := [([0,1,2,3,6,26,27,64],[290,292],[0,1]),([0,1,2,3,4,6,26,38],[],[0]),([0,1,2,3,4,6,27,29],[0],[0]),([0,1,2,3,4,6,26,28],[0],[0]),([0,1,2,3,4,6,126],[293,294],[0,1]),([0,1,2,3,4,6,26,126],[293,294],[0,1]),([0,1,2,3,4,6,27,126],[293,294],[0,1]),([1,2,3,4,5,6,26,289],[8,12,15,17,40,59,60],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_53 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_53 = true := by decide +kernel
def v0Block7_54 : List NodeSpec := [([0,2,3,4,5,6,26,120],[8,12,62,63,296],[0]),([0,1,2,4,5,6,26,63],[12,67,69,297],[0]),([0,1,2,3,5,6,26,64],[16,17,70,71,290],[0,1]),([0,1,2,3,4,5,6,126],[0,1,2,3,8,12,40,293],[0]),([1,2,3,4,6,26,28,291],[19],[0]),([0,1,2,3,4,6,26,50],[0,128],[0]),([0,1,2,3,4,6,26,74],[298],[0]),([0,1,2,3,4,6,28,29],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_54 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_54 = true := by decide +kernel
def v0Block7_55 : List NodeSpec := [([0,1,2,3,4,26,28,29],[],[0]),([0,1,2,3,4,6,26,27],[],[0]),([1,2,3,4,5,6,26,291],[0,8,12,18,19,40,75,76],[0]),([0,1,2,3,4,5,28,29],[],[0]),([0,1,2,3,4,5,26,27],[],[0]),([1,2,3,4,5,26,29,183],[21,108],[0]),([0,1,2,3,4,5,26,56],[0,131],[0]),([0,1,2,3,4,5,26,76],[300],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_55 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_55 = true := by decide +kernel
def v0Block7_56 : List NodeSpec := [([0,1,2,3,4,5,6,74],[0,8],[0]),([0,1,2,3,4,5,6,76],[0,8],[0]),([1,2,3,4,5,6,332],[0,8,17,40,74],[0]),([1,2,3,4,5,6,28,289],[0],[0]),([1,2,3,4,5,6,29,289],[0,8],[0]),([2,3,4,5,6,27,119,289],[8,82,102,111,112,302],[0]),([2,3,4,5,6,27,120,289],[12,59,62,63,101],[0]),([1,2,3,4,5,6,27,153],[0,8,12,25,40,73,74,82],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_56 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_56 = true := by decide +kernel
def v0Block7_57 : List NodeSpec := [([1,2,4,5,6,27,63,289],[12,60,69,102,104],[0]),([1,2,3,5,6,64,289],[17,71],[0,1]),([1,2,3,5,6,27,64,289],[17,71],[0,1]),([1,2,3,4,5,27,28,289],[17],[0]),([1,2,3,4,6,27,29,289],[17],[0]),([0,3,4,5,6,27,62,119],[12,82,102,305,306,307],[0]),([0,2,4,5,6,27,63,119],[12,68,102,111,308],[0]),([0,2,3,4,5,6,27,211],[8,111,309],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_57 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_57 = true := by decide +kernel
def v0Block7_58 : List NodeSpec := [([0,2,3,5,6,64,119],[70,72,112,310],[0]),([0,2,3,5,6,27,64,119],[72,112,310],[0]),([0,2,3,4,5,6,27,214],[8,112,252],[0]),([0,2,3,4,5,27,28,119],[112],[0]),([0,2,3,4,6,27,29,119],[112,311],[0]),([0,2,3,4,5,6,29,119],[82,112],[0]),([0,2,3,4,5,6,28,119],[82,112],[0]),([0,2,3,4,5,6,27,120],[1,63],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_58 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_58 = true := by decide +kernel
def v0Block7_59 : List NodeSpec := [([0,2,3,4,5,6,119,120],[59,63,82,112],[0]),([1,2,3,4,5,6,27,343],[0,8,12,40,312,313,314,315],[0]),([0,1,3,4,5,6,27,344],[2,8,12,40,317,318,319],[0]),([0,1,2,4,5,6,27,345],[3,8,12,320,321,322],[0]),([0,1,2,3,5,6,64,88],[16,17,71,252],[0]),([0,1,2,3,5,6,27,282],[0,8,9,12,101,323],[0]),([0,2,3,4,5,6,142],[8,9,63],[0]),([0,2,3,4,5,6,28,120],[8,63],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_59 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_59 = true := by decide +kernel
def v0Block7_60 : List NodeSpec := [([0,2,3,4,5,6,29,120],[8,63],[0]),([2,3,4,5,6,27,61,120],[9,12,25,59,101],[0]),([0,3,4,5,6,27,62,120],[12,64,296,324,325],[0]),([0,2,4,5,6,27,63,120],[12,62,67,104,326],[0]),([0,2,3,4,5,6,27,139],[1,9,62,327],[0]),([0,2,3,4,5,6,27,140],[62,328],[0]),([0,2,3,5,6,64,120],[63,70,329],[0,1]),([0,2,3,5,6,27,64,120],[63,70,329],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_60 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_60 = true := by decide +kernel
def v0Block7_61 : List NodeSpec := [([0,2,3,4,5,6,27,123],[252,330],[0]),([0,2,3,4,5,6,27,142],[1,63],[0]),([0,2,3,4,5,27,28,120],[63],[0]),([0,2,3,4,6,27,29,120],[63],[0]),([0,1,2,3,5,6,64,120],[17,63],[0]),([0,1,2,4,5,6,145],[12,69],[0]),([0,1,2,4,5,6,28,63],[12,69],[0]),([0,1,2,4,5,6,29,63],[12,69],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_61 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_61 = true := by decide +kernel
def v0Block7_62 : List NodeSpec := [([1,2,4,5,6,27,63,328],[12,60,69,102,104],[0]),([0,2,4,5,6,27,63,144],[12,68,331,332],[0]),([0,2,4,5,6,27,63,140],[12,62,104],[0]),([0,1,2,5,6,63,64],[69,71],[0,1]),([0,1,2,5,6,27,63,64],[69,71],[0,1]),([0,1,2,4,5,6,27,67],[284,334],[0]),([0,1,2,4,5,6,27,145],[3,69],[0]),([0,1,2,4,5,27,28,63],[69],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_62 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_62 = true := by decide +kernel
def v0Block7_63 : List NodeSpec := [([0,1,2,4,6,27,29,63],[69],[0]),([1,2,3,5,6,64,290],[17,71],[0,1]),([0,2,3,5,6,64,121],[70,72,335,336],[0]),([0,1,2,3,5,6,64,122],[16,17,71],[0]),([0,2,3,5,6,64,123],[70,330,337],[0,1]),([0,1,2,3,5,6,64,123],[17,70,330],[0]),([0,1,2,5,6,64,67],[71,334],[0,1]),([0,1,2,3,5,28,64],[338,339],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_63 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_63 = true := by decide +kernel
def v0Block7_64 : List NodeSpec := [([0,1,2,3,5,6,28,64],[17,338],[0]),([0,1,2,3,6,29,64],[340,341],[0,1]),([0,1,2,3,5,6,29,64],[17,340],[0]),([0,1,2,3,5,6,56,64],[17],[0]),([0,1,2,3,5,6,50,64],[17],[0]),([0,1,2,3,4,5,6,38],[0,1,2,3,8,12,40],[0]),([0,1,2,3,4,5,6,68],[0,1,2,3,8,12,17,40],[0]),([0,1,2,3,4,5,6,69],[0,1,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_64 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_64 = true := by decide +kernel
def v0Block7_65 : List NodeSpec := [([1,2,3,5,6,27,64,290],[17,71],[0,1]),([0,2,3,5,6,27,64,121],[72,335,336],[0,1]),([0,2,3,5,6,27,64,123],[330,337],[0,1]),([0,1,2,5,6,27,64,67],[334,342],[0,1]),([0,1,2,3,5,27,28,64],[17,338,339],[0,1]),([0,1,2,3,6,27,29,64],[17,340,341],[0,1]),([1,2,3,4,5,6,38,94],[0,1,2,3,8,12,40,82],[0]),([1,2,3,4,5,6,38,174],[1,2,3,8,12,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_65 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_65 = true := by decide +kernel
def v0Block7_66 : List NodeSpec := [([1,2,3,4,5,6,38,175],[0,1,2,3,8,12,40,74],[0]),([1,2,3,4,5,6,38,176],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,38,177],[0,1,2,3,8,12,40],[0]),([1,2,3,4,5,6,38,181],[0,1,2,3,8,12,40],[0,1]),([1,2,3,4,5,6,38,238],[1,2,3,8,12,40],[0,1]),([1,2,3,4,5,6,38,335],[0,8,12,40,74,82,101],[0]),([1,2,3,4,5,6,38,336],[1,2,3,8,135,196,197],[0]),([0,2,3,4,5,6,8,38],[3,8,12,142,143,347],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_66 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_66 = true := by decide +kernel
def v0Block7_67 : List NodeSpec := [([0,2,3,4,5,6,9,38],[1,3,8,9,12,144,145,349],[0]),([0,2,3,4,5,6,10,38],[0,1,8,12,181,350,351],[0]),([0,2,3,4,5,6,11,38],[0,1,8,12,184,352,353],[0]),([0,2,3,4,5,6,38,154],[1,8,9,12,101,135],[0]),([0,2,3,4,5,6,38,155],[1,7,8,82,102],[0]),([0,1,2,4,5,6,18,38],[0,3,12,187,190,354,355],[0]),([0,1,2,4,5,6,19,38],[0,3,12,192,193,356,357],[0]),([0,1,2,4,5,6,38,156],[3,12,102,104,196],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_67 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_67 = true := by decide +kernel
def v0Block7_68 : List NodeSpec := [([0,1,2,4,5,6,38,157],[3,9,12,74,147],[0,1]),([0,1,2,3,5,6,64],[17],[0]),([0,1,2,3,4,5,6,64],[0,1,2,3,8,12,17,40],[0]),([0,1,2,3,5,6,38,64],[0,17],[0]),([0,1,2,3,4,5,28,38],[0],[0]),([0,1,2,3,4,6,29,38],[0],[0]),([0,1,2,3,4,5,6,37],[0,8],[0]),([0,1,2,3,4,6,37,38],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_68 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_68 = true := by decide +kernel
def v0Block7_69 : List NodeSpec := [([0,1,2,3,4,5,6,158],[0,8],[0]),([0,1,2,3,4,5,38,158],[0],[0]),([1,2,3,4,5,27,28,291],[19],[0]),([0,1,2,3,4,5,28,64],[338],[0]),([0,1,2,3,4,27,28,29],[],[0]),([1,2,3,4,5,6,27,291],[0,8,12,18,19,40,75,76],[0]),([1,2,3,4,6,27,29,183],[21,108],[0]),([0,1,2,3,4,6,29,64],[340],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_69 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_69 = true := by decide +kernel
def v0Block7_70 : List NodeSpec := [([1,2,3,4,5,6,338],[0,8,19,40,74],[0]),([1,2,3,4,5,6,29,291],[0,8],[0]),([1,2,3,4,5,6,28,166],[0,8,75,82],[0]),([1,2,3,4,5,28,29,291],[],[0]),([1,2,3,4,6,28,29,291],[],[0]),([1,2,3,4,5,6,28,360],[0,8],[0]),([0,1,3,4,5,6,28,161],[8,365],[0]),([1,2,3,4,5,6,50,174],[3,8,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_70 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_70 = true := by decide +kernel
def v0Block7_71 : List NodeSpec := [([1,2,3,4,5,6,50,330],[0],[0]),([0,2,3,4,5,6,8,50],[3,8,12,143],[0]),([0,2,3,4,5,6,9,50],[8,145],[0]),([0,1,2,3,5,6,21,50],[],[0]),([0,1,2,3,5,6,22,50],[128],[0]),([0,1,2,3,5,6,50,74],[0],[0]),([0,1,2,3,4,6,29,50],[],[0]),([0,1,2,3,4,5,50,69],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_71 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_71 = true := by decide +kernel
def v0Block7_72 : List NodeSpec := [([1,2,3,4,5,28,29,183],[],[0]),([0,1,2,3,4,5,28,56],[],[0]),([0,1,2,3,4,5,28,76],[],[0]),([0,1,2,3,4,5,28,126],[293],[0]),([0,1,2,3,4,5,29,126],[293],[0]),([1,2,3,4,6,28,29,183],[],[0]),([0,1,2,3,4,6,29,74],[],[0]),([0,1,2,3,4,6,28,126],[293],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_72 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_72 = true := by decide +kernel
def v0Block7_73 : List NodeSpec := [([0,1,2,3,4,6,29,126],[293],[0]),([1,2,3,4,5,6,29,168],[0,8,82],[0]),([1,2,3,4,6,29,183,195],[108],[0]),([1,2,3,4,5,29,182,183],[108],[0]),([1,2,3,4,5,6,29,364],[0,8],[0]),([0,1,3,4,5,6,29,167],[8,369],[0]),([0,2,3,4,5,6,99,132],[82],[0]),([1,2,3,4,5,6,56,174],[3,8,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_73 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_73 = true := by decide +kernel
def v0Block7_74 : List NodeSpec := [([1,2,3,4,5,6,56,196],[0,131],[0]),([0,2,3,4,5,6,8,56],[3,8,12,143],[0]),([0,2,3,4,5,6,9,56],[8,145],[0]),([0,1,2,3,5,6,20,56],[131],[0]),([0,1,2,3,5,6,23,56],[],[0]),([0,1,2,3,5,6,56,76],[0],[0]),([0,1,2,3,4,6,56,68],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_74 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_74 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6 ++ v0Block7_7 ++ v0Block7_8 ++ v0Block7_9 ++ v0Block7_10 ++ v0Block7_11 ++ v0Block7_12 ++ v0Block7_13 ++ v0Block7_14 ++ v0Block7_15 ++ v0Block7_16 ++ v0Block7_17 ++ v0Block7_18 ++ v0Block7_19 ++ v0Block7_20 ++ v0Block7_21 ++ v0Block7_22 ++ v0Block7_23 ++ v0Block7_24 ++ v0Block7_25 ++ v0Block7_26 ++ v0Block7_27 ++ v0Block7_28 ++ v0Block7_29 ++ v0Block7_30 ++ v0Block7_31 ++ v0Block7_32 ++ v0Block7_33 ++ v0Block7_34 ++ v0Block7_35 ++ v0Block7_36 ++ v0Block7_37 ++ v0Block7_38 ++ v0Block7_39 ++ v0Block7_40 ++ v0Block7_41 ++ v0Block7_42 ++ v0Block7_43 ++ v0Block7_44 ++ v0Block7_45 ++ v0Block7_46 ++ v0Block7_47 ++ v0Block7_48 ++ v0Block7_49 ++ v0Block7_50 ++ v0Block7_51 ++ v0Block7_52 ++ v0Block7_53 ++ v0Block7_54 ++ v0Block7_55 ++ v0Block7_56 ++ v0Block7_57 ++ v0Block7_58 ++ v0Block7_59 ++ v0Block7_60 ++ v0Block7_61 ++ v0Block7_62 ++ v0Block7_63 ++ v0Block7_64 ++ v0Block7_65 ++ v0Block7_66 ++ v0Block7_67 ++ v0Block7_68 ++ v0Block7_69 ++ v0Block7_70 ++ v0Block7_71 ++ v0Block7_72 ++ v0Block7_73 ++ v0Block7_74
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩,v0Test7_7⟩,v0Test7_8⟩,v0Test7_9⟩,v0Test7_10⟩,v0Test7_11⟩,v0Test7_12⟩,v0Test7_13⟩,v0Test7_14⟩,v0Test7_15⟩,v0Test7_16⟩,v0Test7_17⟩,v0Test7_18⟩,v0Test7_19⟩,v0Test7_20⟩,v0Test7_21⟩,v0Test7_22⟩,v0Test7_23⟩,v0Test7_24⟩,v0Test7_25⟩,v0Test7_26⟩,v0Test7_27⟩,v0Test7_28⟩,v0Test7_29⟩,v0Test7_30⟩,v0Test7_31⟩,v0Test7_32⟩,v0Test7_33⟩,v0Test7_34⟩,v0Test7_35⟩,v0Test7_36⟩,v0Test7_37⟩,v0Test7_38⟩,v0Test7_39⟩,v0Test7_40⟩,v0Test7_41⟩,v0Test7_42⟩,v0Test7_43⟩,v0Test7_44⟩,v0Test7_45⟩,v0Test7_46⟩,v0Test7_47⟩,v0Test7_48⟩,v0Test7_49⟩,v0Test7_50⟩,v0Test7_51⟩,v0Test7_52⟩,v0Test7_53⟩,v0Test7_54⟩,v0Test7_55⟩,v0Test7_56⟩,v0Test7_57⟩,v0Test7_58⟩,v0Test7_59⟩,v0Test7_60⟩,v0Test7_61⟩,v0Test7_62⟩,v0Test7_63⟩,v0Test7_64⟩,v0Test7_65⟩,v0Test7_66⟩,v0Test7_67⟩,v0Test7_68⟩,v0Test7_69⟩,v0Test7_70⟩,v0Test7_71⟩,v0Test7_72⟩,v0Test7_73⟩,v0Test7_74⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([2,3,4,5,6,7,13],[0,1,2,4,5,6,7,8,9],[0]),([2,3,4,5,6,7,78],[0,1,2,7,8,9,26,27,28],[0]),([1,2,3,4,5,6,7,26],[0,1,2,3,8,10,12,14,35,36,37,40],[0]),([1,2,3,4,5,6,7,27],[0,1,2,3,8,12,15,17,40,59,60,61],[0]),([1,2,3,4,5,6,7,28],[0,1,2,3,8,12,18,19,40,75,76,78],[0]),([1,2,3,4,5,6,7,29],[0,1,2,3,8,12,20,21,40,79,80,81],[0]),([1,2,3,4,5,6,30],[1,8,40,50,51,52,74,83],[0]),([1,2,3,4,5,6,31],[1,8,40,53,54,55,74,89],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([1,2,3,4,5,6,113],[0,1,8,9,12,40,82,83,96,97],[0]),([1,2,3,4,5,6,26,178],[0,1,2,3,8,12,14,36,40],[0,1]),([1,2,3,4,5,6,27,178],[0,1,2,3,8,12,17,40,60],[0,1]),([1,2,3,4,5,6,28,178],[0,1,2,3,8,12,19,40,76],[0,1]),([1,2,3,4,5,6,29,178],[0,1,2,3,8,12,21,40,80],[0,1]),([1,2,3,4,5,6,182],[0,8,12,40,116,120,121,127,134],[0,1]),([1,2,3,4,5,6,178,182],[0,1,2,3,8,12,40,74,82,101,116,120,121,127],[0]),([1,2,3,4,5,6,183],[8,40,74,105,106,107,108,150],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([1,2,3,4,5,6,178,184],[0,1,2,3,8,40,74,153,154],[0]),([1,2,3,4,5,6,115],[0,1,8,9,12,40,82,89,156,157],[0]),([1,2,3,4,5,6,26,239],[0,1,2,3,8,12,14,36,40],[0,1]),([1,2,3,4,5,6,27,239],[0,1,2,3,8,12,17,40,60],[0,1]),([1,2,3,4,5,6,28,239],[0,1,2,3,8,12,19,40,76],[0,1]),([1,2,3,4,5,6,29,239],[0,1,2,3,8,12,21,40,80],[0,1]),([1,2,3,4,5,6,195],[0,8,12,40,82,101,151,152],[0,1]),([1,2,3,4,5,6,195,239],[0,1,2,3,8,12,40,74,82,101,151,152],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([1,2,3,4,5,6,239,242],[0,1,2,3,8,40,74,201,202],[0]),([0,1,2,3,4,5,6,277],[0,1,2,3,8,9,40,203],[0]),([0,1,2,3,4,5,6,12,26],[1,8,12,14,82,203,204,205],[0]),([0,1,2,3,4,5,6,12,27],[1,8,12,17,82,203,204,205],[0]),([0,1,2,3,4,5,6,12,28],[1,8,19,203],[0]),([0,1,2,3,4,5,6,12,29],[1,8,21,203],[0]),([0,1,2,3,4,5,6,98],[0,1,2,3,8,9,12,35,37,40],[0]),([0,1,2,3,4,5,6,287],[0,1,2,3,8,9,40,207,208,209,210],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([1,2,3,4,5,6,293],[0,1,4,5,6,8,40,135,211],[0]),([0,1,3,4,5,6,17],[6,8,40,101,212,213,214],[0]),([0,1,2,3,4,5,6,25],[0,1,2,3,5,8,9,40],[0]),([0,1,2,3,4,5,6,13,26],[1,4,5,6,8,10,12,14,82],[0]),([0,1,2,3,4,5,6,13,27],[1,4,5,6,8,12,15,17,82],[0]),([0,1,2,3,4,5,6,13,28],[1,5,8,18,19],[0]),([0,1,2,3,4,5,6,13,29],[1,5,8,20,21],[0]),([0,1,2,3,4,5,6,53],[0,1,2,3,8,9,22,23,24,25,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,1,2,3,4,5,6,54],[0,1,2,3,8,9,40,216,217,218,219],[0]),([1,2,3,4,5,6,296],[0,1,8,26,27,28,40,135,220],[0]),([0,1,3,4,5,6,79],[8,28,40,101,221,222,223],[0]),([0,1,2,3,4,5,6,80],[0,1,2,3,8,9,27,40],[0]),([0,1,2,3,4,5,6,26,78],[1,8,10,12,14,26,27,28,82],[0]),([0,1,2,3,4,5,6,27,78],[1,8,12,15,17,26,27,28,82],[0]),([0,1,2,3,4,5,6,28,78],[1,8,18,19,27],[0]),([0,1,2,3,4,5,6,29,78],[1,8,20,21,27],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,5,6,87],[0,1,2,3,8,9,30,31,32,33,40],[0]),([0,1,2,3,4,5,6,89],[0,1,2,3,8,9,40,224,225,226,227],[0]),([0,1,2,3,4,5,6,298],[0,1,2,3,8,9,40,228],[0]),([0,1,2,3,4,5,6,26,93],[1,8,12,14,82,228,229,230],[0]),([0,1,2,3,4,5,6,27,93],[1,8,12,17,82,228,229,230],[0]),([0,1,2,3,4,5,6,28,93],[1,8,19,228],[0]),([0,1,2,3,4,5,6,29,93],[1,8,21,228],[0]),([0,1,2,3,4,5,6,141],[0,1,2,3,8,9,12,40,59,61],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,1,2,3,4,5,6,305],[0,1,2,3,8,9,40,231,232,233,234],[0]),([1,2,3,4,5,6,285],[0,8,10,14,35,36,40,74,235],[0]),([1,2,3,4,5,6,26,285],[0,8,10,12,14,35,36,40,82,101],[0,1]),([0,2,3,4,5,6,95],[8,9,35,38,39,101,241],[0]),([0,2,3,4,5,6,26,95],[1,8,12,35,38,39,101,241],[0,1]),([0,1,2,3,4,5,6,26,95],[1,8,12,14,35,37,38,39],[0]),([0,2,3,4,5,6,26,103],[1,7,8,35,37,82,102,236,249,252],[0,1]),([0,1,2,3,4,5,6,26,52],[1,8,10,12,14,36,267,268,270,271],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,2,4,5,6,41],[12,36,44,45,46,279],[0]),([0,1,2,4,5,6,26,41],[3,12,36,44,46,102,104,279],[0,1]),([0,1,2,3,4,5,6,43],[0,1,2,3,8,12,14,40],[0]),([0,1,2,3,5,6,45],[13,14,47,48,49],[0,1]),([0,1,2,3,4,5,6,45],[0,1,2,3,8,12,14,40],[0]),([0,1,2,3,5,6,26,45],[0,13,14,47,48],[0,1]),([0,1,2,3,4,5,26,27],[290,291],[0,1]),([0,1,2,3,4,6,26,27],[290,291],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,2,3,4,5,6,26,27],[10,14,15,17,35,36,59,60,290],[0,1]),([0,1,2,3,4,6,26,28],[0,14,19,298,299],[0,1]),([0,1,2,3,4,5,6,26,28],[14,18,19,75,76,298],[0,1]),([0,1,2,3,4,5,26,29],[0,14,21,300,301],[0,1]),([0,1,2,3,4,5,6,26,29],[14,20,21,79,80,300],[0,1]),([0,1,2,3,4,5,6,28],[0,1,2,3,8,12,19,40],[0]),([0,1,2,3,4,5,6,29],[0,1,2,3,8,12,21,40],[0]),([1,2,3,4,5,6,289],[0,8,15,17,40,59,60,74,302],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([1,2,3,4,5,6,27,289],[0,8,12,15,17,40,59,60,82,101],[0,1]),([0,2,3,4,5,6,27,119],[7,8,59,61,82,102,111,112,305],[0]),([0,1,2,3,4,5,6,27,88],[1,8,12,15,17,60,312,313,315,316],[0]),([0,2,3,4,5,6,120],[8,9,59,62,63,101,296],[0]),([0,2,3,4,5,6,27,120],[1,8,12,59,62,63,101,296],[0,1]),([0,1,2,3,4,5,6,27,120],[1,8,12,17,59,61,62,63],[0]),([0,1,2,4,5,6,63],[12,60,67,68,69,297],[0]),([0,1,2,4,5,6,27,63],[3,12,60,67,69,102,104,297],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,1,2,3,5,6,64],[16,17,70,71,72],[0,1]),([0,1,2,3,4,5,6,64],[0,1,2,3,8,12,17,40],[0]),([0,1,2,3,5,6,27,64],[0,16,17,70,71],[0,1]),([0,1,2,3,4,5,6,38],[0,1,2,3,8,12,40],[0,1]),([0,1,2,3,4,5,27,28],[0,17,19,358,359],[0,1]),([0,1,2,3,4,5,6,27,28],[17,18,19,75,76,358],[0,1]),([0,1,2,3,4,6,27,29],[0,17,21,360,361],[0,1]),([0,1,2,3,4,5,6,27,29],[17,20,21,79,80,360],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([1,2,3,4,5,6,291],[0,8,18,19,40,74,75,76,362],[0]),([1,2,3,4,5,6,28,291],[0,8,18,19,40,75,76],[0,1]),([0,1,2,3,4,5,6,28,130],[1,8,19,75,363],[0]),([0,1,2,3,4,5,6,28,55],[1,8,18,19,77,364],[0]),([0,1,2,3,4,5,6,50],[0,1,2,3,8,12,40,128],[0,1]),([0,1,2,3,4,5,6,74],[0,1,2,3,8,12,19,40],[0]),([0,1,2,3,4,5,28,29],[366,367],[0,1]),([0,1,2,3,4,6,28,29],[366,367],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,4,5,6,28,29],[19,21,366],[0]),([0,1,2,3,4,5,6,26],[0,1,2,3,8,12,14,40],[0]),([0,1,2,3,4,5,6,27],[0,1,2,3,8,12,17,40],[0]),([1,2,3,4,5,6,29,183],[0,8,21,40,80,105,106,107,108],[0,1]),([0,1,2,3,4,5,6,29,131],[1,8,20,21,79,368],[0]),([0,1,2,3,4,5,6,29,99],[1,8,21,135],[0]),([0,1,2,3,4,5,6,56],[0,1,2,3,8,12,40,131],[0,1]),([0,1,2,3,4,5,6,76],[0,1,2,3,8,12,21,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_13 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_13 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0 ++ v0Block8_1 ++ v0Block8_2 ++ v0Block8_3 ++ v0Block8_4 ++ v0Block8_5 ++ v0Block8_6 ++ v0Block8_7 ++ v0Block8_8 ++ v0Block8_9 ++ v0Block8_10 ++ v0Block8_11 ++ v0Block8_12 ++ v0Block8_13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := by
  unfold v0Nodes8 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test8_0,v0Test8_1⟩,v0Test8_2⟩,v0Test8_3⟩,v0Test8_4⟩,v0Test8_5⟩,v0Test8_6⟩,v0Test8_7⟩,v0Test8_8⟩,v0Test8_9⟩,v0Test8_10⟩,v0Test8_11⟩,v0Test8_12⟩,v0Test8_13⟩
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([1,2,3,4,5,6,7],[0,1,2,3,7],[0]),([1,2,3,4,5,6,178],[0,1,2,3,8,40,95],[0,1]),([1,2,3,4,5,6,239],[0,1,2,3,8,40,155],[0,1]),([0,1,2,3,4,5,6,12],[0,1,2,3,7,8,9,203,204,205],[0]),([0,1,2,3,4,5,6,13],[0,1,2,3,4,5,6,7,8,9],[0]),([0,1,2,3,4,5,6,78],[0,1,2,3,7,8,9,26,27,28],[0]),([0,1,2,3,4,5,6,93],[0,1,2,3,7,8,9,228,229,230],[0]),([0,1,2,3,4,5,6,26],[0,1,2,3,8,10,12,14,35,36,37,40],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,6,27],[0,1,2,3,8,12,15,17,40,59,60,61],[0,1]),([0,1,2,3,4,5,6,28],[0,1,2,3,8,12,18,19,40,75,76,78],[0,1]),([0,1,2,3,4,5,6,29],[0,1,2,3,8,12,20,21,40,79,80,81],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0 ++ v0Block9_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := by
  unfold v0Nodes9 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v0Test9_0,v0Test9_1⟩
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,7],[0,1])]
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
lemma v0Bound : Lower v0R v0G 11 := lower_of_forestBT (essPairs := [(VAR 0,80,81),(VAR 1,52,54),(VAR 2,50,54),(VAR 3,48,56),(VAR 4,38,54),(VAR 5,22,54),(VAR 6,17,81)]) (by decide +kernel) v0Bucket10Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fn (x : Fin 7 → Bool) := (340282366920936045630164107848618868736 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 7) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.or,[3,2]⟩, ⟨.or,[7,1]⟩, ⟨.or,[8,0]⟩, ⟨.and,[6,9]⟩, ⟨.and,[4,10]⟩, ⟨.and,[1,2]⟩, ⟨.or,[12,3]⟩, ⟨.and,[4,13]⟩, ⟨.or,[14,6]⟩, ⟨.and,[5,15]⟩, ⟨.or,[11,16]⟩],17⟩
theorem upper : HasCircuitSize 7 fn 11 := ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (has : HasCircuitSize 7 fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  by_contra! small
  have cnt := circuit_lower_on_samples (f:=fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 11 ≤ C.gates.countP isBin at cnt
  change C.gates.length ≤ s at sz
  have le := List.countP_le_length (l:=C.gates) (p:=isBin)
  omega

end GraphWideHeader
end PEqualNP.Outside.V_meta_110120__k11_aux

theorem PEqualNP.Outside.V_meta_110120__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920936045630164107848618868736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920936045630164107848618868736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_110120__k11_aux.GraphWideHeader.upper,PEqualNP.Outside.V_meta_110120__k11_aux.GraphWideHeader.lower⟩
