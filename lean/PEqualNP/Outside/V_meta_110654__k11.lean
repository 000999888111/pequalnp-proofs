import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110654__k11_aux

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
def v2R : List Nat := varsOf 82
def v2G : Nat := 0xffffccccffffcccccccc0000cccc0000ffffccccffffcccccccc0000cccc0000
def v2Pos : List Nat := [66,80,18,18,80,66]
def v2Neg : List Nat := [64,64,2,16,16,2]
def v2Mask : Nat := fullMask 6
def v2Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,45,36),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,51,3)]
def v2Steps : List (Nat × Nat × Nat) := []
def v2W : BT Decor := buildWiresBT 2 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(4,6)],[(1,4)],[(1,6)],[(4,6),(1,4)],[(4,6),(1,6)]]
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
lemma v2Bound : Lower v2R v2G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 4,2,18),(VAR 6,2,66)]) (by decide +kernel) v2Bucket3Ok (by decide +kernel)
def v1R : List Nat := varsOf 83
def v1G : Nat := 0xeeeecccceeeecccc8888000088880000eeeecccceeeecccc8888000088880000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,18,19)]) (by decide +kernel) v2Bound
def v3R : List Nat := varsOf 115
def v3G : Nat := 0xeeeecccc000000008888000000000000eeeecccc000000008888000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 6 := lift_of (z := 0) (o := 33) (essPairs := [(VAR 0,50,51),(VAR 5,19,51)]) (by decide +kernel) v2Bound
def v5R : List Nat := varsOf 54
def v5G : Nat := 0xffffccccf0f00000ffffccccf0f00000ffffccccf0f00000ffffccccf0f00000
def v5Pos : List Nat := [20,22,20,22,48,34,48,38]
def v5Neg : List Nat := [16,18,4,6,16,2,32,6]
def v5Mask : Nat := fullMask 8
def v5Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,170,170),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,143,140),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,95,19),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,240,64)]
def v5Steps : List (Nat × Nat × Nat) := []
def v5W : BT Decor := buildWiresBT 2 v5Base v5Steps
def v5AutoList : List (List (Nat × Nat)) := [[],[(4,5),(1,2)]]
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
lemma v5Bound : Lower v5R v5G 4 := lower_of_forestBT (essPairs := [(VAR 1,32,34),(VAR 2,16,20),(VAR 4,4,20),(VAR 5,2,34)]) (by decide +kernel) v5Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 55
def v4G : Nat := 0xeeeecccca0a00000eeeecccca0a00000eeeecccca0a00000eeeecccca0a00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,20,21)]) (by decide +kernel) v5Bound
def v6R : List Nat := varsOf 67
def v6G : Nat := 0xeeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 4 := carry_of (swaps := [(2,3),(0,2),(0,4),(0,1)]) (roots2 := v2R) (T2 := v2G) (by decide +kernel) v2Bound
def v8R : List Nat := varsOf 97
def v8G : Nat := 0xffffffffaaaaaaaaaaaaaaaa00000000ffffffffaaaaaaaaaaaaaaaa00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 4 := carry_of (swaps := [(4,5),(0,1)]) (roots2 := v2R) (T2 := v2G) (by decide +kernel) v2Bound
def v7R : List Nat := varsOf 99
def v7G : Nat := 0xeeeeeeeeaaaaaaaa8888888800000000eeeeeeeeaaaaaaaa8888888800000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,33,35)]) (by decide +kernel) v8Bound
def v9R : List Nat := varsOf 101
def v9G : Nat := 0xffffffffa0a0a0a0aaaaaaaa00000000ffffffffa0a0a0a0aaaaaaaa00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,65,69)]) (by decide +kernel) v8Bound
def v11R : List Nat := varsOf 99
def v11G : Nat := 0xeeeeeeee000000008888888800000000eeeeeeee000000008888888800000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,3,35)]) (by decide +kernel) v6Bound
def v12R : List Nat := varsOf 39
def v12G : Nat := 0xeeeeeeeea0a0a0a0eeeeeeeea0a0a0a0eeeeeeeea0a0a0a0eeeeeeeea0a0a0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 4 := carry_of (swaps := [(0,3),(0,4)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v13R : List Nat := varsOf 102
def v13G : Nat := 0xfffffffff0f0f0f0cccccccc00000000fffffffff0f0f0f0cccccccc00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 4 := carry_of (swaps := [(1,2),(5,6),(4,5)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v10R : List Nat := varsOf 103
def v10G : Nat := 0xeeeeeeeea0a0a0a08888888800000000eeeeeeeea0a0a0a08888888800000000
def v10Pos : List Nat := [69,98,35,35,69,98,35,98,39,39,97,39,69,102,71]
def v10Neg : List Nat := [68,96,33,34,65,66,3,34,38,37,65,7,5,38,67]
def v10Mask : Nat := fullMask 15
def v10Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x5f5d,0x5e54),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x6bee,0x69e8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7b11,0x3b01),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x2fee,9102),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x74b3,0x4433)]
def v10Steps : List (Nat × Nat × Nat) := [(0,0,4),(2,1,5)]
def v10W : BT Decor := buildWiresBT 3 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(0,6)]]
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
def v10SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 36,4),some (subcubeFast 0 64,4),some (subcubeFast 4 0,5)]
def v10Slices : BT (Option (Nat × Nat)) := btOfList 3 v10SliceList
def v10Specs : List PoolSpec := [(1,[]),(5,[]),(2,[]),(3,[]),(0,[]),(4,[])]
def v10Pools : BT (Option BoundPool) := buildPoolsBT 3 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice5 : Slice v10R v10G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice4 : Slice v10R v10G (subcubeFast 0 64) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice3 : Slice v10R v10G (subcubeFast 0 36) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice2 : Slice v10R v10G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice1 : Slice v10R v10G (subcubeFast 0 2) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice0 : Slice v10R v10G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v10Slice0) (forall_cons (fun _ h => by cases h; exact v10Slice1) (forall_cons (fun _ h => by cases h; exact v10Slice2) (forall_cons (fun _ h => by cases h; exact v10Slice3) (forall_cons (fun _ h => by cases h; exact v10Slice4) (forall_cons (fun _ h => by cases h; exact v10Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (4 - 1) xs.toFinset) v10Empty := trivial
def v10Block4_0 : List NodeSpec := [([0,2,3,4,6],[],[0])]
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
def v10Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,4],[0])]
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
def v10Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4,5],[0])]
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
lemma v10Bound : Lower v10R v10G 7 := lower_of_forestBT (essPairs := [(VAR 0,34,35),(VAR 1,33,35),(VAR 2,65,69),(VAR 5,3,35),(VAR 6,5,69)]) (by decide +kernel) v10Bucket6Ok (by decide +kernel)
def v15R : List Nat := varsOf 112
def v15G : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 4 := carry_of (swaps := [(3,5),(2,5),(4,5),(1,4)]) (roots2 := v2R) (T2 := v2G) (by decide +kernel) v2Bound
def v14R : List Nat := varsOf 115
def v14G : Nat := 0xeeeeccccaaaa00008888000000000000eeeeccccaaaa00008888000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 6 := lift_of (z := 0) (o := 3) (essPairs := [(VAR 0,50,51),(VAR 1,49,51)]) (by decide +kernel) v15Bound
def v16R : List Nat := varsOf 117
def v16G : Nat := 0xffffffffa0a00000aaaa000000000000ffffffffa0a00000aaaa000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 6 := lift_of (z := 0) (o := 5) (essPairs := [(VAR 0,48,49),(VAR 2,81,85)]) (by decide +kernel) v15Bound
def v18R : List Nat := varsOf 114
def v18G : Nat := 0xffffcccc00000000cccc000000000000ffffcccc00000000cccc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,18,50)]) (by decide +kernel) v2Bound
def v19R : List Nat := varsOf 114
def v19G : Nat := 0xffffccccffff0000cccc000000000000ffffccccffff0000cccc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,48,50)]) (by decide +kernel) v15Bound
def v20R : List Nat := varsOf 116
def v20G : Nat := 0xfffffffff0f00000ffff000000000000fffffffff0f00000ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,80,84)]) (by decide +kernel) v15Bound
def v17R : List Nat := varsOf 118
def v17G : Nat := 0xffffccccf0f00000cccc000000000000ffffccccf0f00000cccc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 7 := carry_of (swaps := [(3,4),(0,4)]) (roots2 := v10R) (T2 := v10G) (by decide +kernel) v10Bound
def v21R : List Nat := varsOf 75
def v21G : Nat := 0xffeeffeeffeeffeeff88ff88ff88ff88ffeeffeeffeeffeeff88ff88ff88ff88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) v6Bound
def v22R : List Nat := varsOf 91
def v22G : Nat := 0xffeeccccffeeccccff880000ff880000ffeeccccffeeccccff880000ff880000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 6 := lift_of (z := 8) (o := 1) (essPairs := [(VAR 0,18,19),(VAR 3,16,24)]) (by decide +kernel) v2Bound
def v23R : List Nat := varsOf 107
def v23G : Nat := 0xffeeffee00000000ff88ff8800000000ffeeffee00000000ff88ff8800000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 6 := lift_of (z := 8) (o := 32) (essPairs := [(VAR 3,32,40),(VAR 5,3,35)]) (by decide +kernel) v6Bound
def v24R : List Nat := varsOf 122
def v24G : Nat := 0xffffcccc00000000ffcc000000000000ffffcccc00000000ffcc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 6 := lift_of (z := 8) (o := 32) (essPairs := [(VAR 3,48,56),(VAR 5,18,50)]) (by decide +kernel) v2Bound
def v25R : List Nat := varsOf 60
def v25G : Nat := 0xfffff000f0f0f000fffff000f0f0f000fffff000f0f0f000fffff000f0f0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 4 := carry_of (swaps := [(2,3),(1,2),(2,5),(2,4)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v26R : List Nat := varsOf 61
def v26G : Nat := 0xffaaf000f0a0f000ffaaf000f0a0f000ffaaf000f0a0f000ffaaf000f0a0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,20,21)]) (by decide +kernel) v25Bound
def v28R : List Nat := varsOf 88
def v28G : Nat := 0xffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 4 := carry_of (swaps := [(2,3),(1,3)]) (roots2 := v2R) (T2 := v2G) (by decide +kernel) v2Bound
def v27R : List Nat := varsOf 93
def v27G : Nat := 0xffaaf000ffaaf000ff000000ff000000ffaaf000ffaaf000ff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 6 := lift_of (z := 0) (o := 5) (essPairs := [(VAR 0,80,81),(VAR 2,72,76)]) (by decide +kernel) v28Bound
def v29R : List Nat := varsOf 108
def v29G : Nat := 0xfffffffff0f0f0f0ff00ff0000000000fffffffff0f0f0f0ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 4 := carry_of (swaps := [(2,3),(1,2),(5,6),(4,5)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v30R : List Nat := varsOf 109
def v30G : Nat := 0xffaaffaaf0a0f0a0ff00ff0000000000ffaaffaaf0a0f0a0ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,68,69)]) (by decide +kernel) v29Bound
def v31R : List Nat := varsOf 121
def v31G : Nat := 0xffaaff00ffaaff00ff00000000000000ffaaff00ffaaff00ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v31Bound : Lower v31R v31G 6 := lift_of (z := 0) (o := 33) (essPairs := [(VAR 0,80,81),(VAR 5,24,56)]) (by decide +kernel) v28Bound
def v32R : List Nat := varsOf 124
def v32G : Nat := 0xfffff000f0f0f000ff00000000000000fffff000f0f0f000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v32Bound : Lower v32R v32G 6 := lift_of (z := 0) (o := 36) (essPairs := [(VAR 2,72,76),(VAR 5,24,56)]) (by decide +kernel) v28Bound
def v33R : List Nat := varsOf 46
def v33G : Nat := 0xffccffccf000f000ffccffccf000f000ffccffccf000f000ffccffccf000f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v33Bound : Lower v33R v33G 4 := carry_of (swaps := [(3,4)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v34R : List Nat := varsOf 62
def v34G : Nat := 0xffccfcccf000f000ffccfcccf000f000ffccfcccf000f000ffccfcccf000f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v34Bound : Lower v34R v34G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,40,56)]) (by decide +kernel) v33Bound
def v36R : List Nat := varsOf 90
def v36G : Nat := 0xffccffccffccffccff000000ff000000ffccffccffccffccff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v36Bound : Lower v36R v36G 4 := carry_of (swaps := [(2,3),(5,6),(3,4)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v35R : List Nat := varsOf 94
def v35G : Nat := 0xffccfcccffccfcccff000000ff000000ffccfcccffccfcccff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v35Bound : Lower v35R v35G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,72,76)]) (by decide +kernel) v36Bound
def v38R : List Nat := varsOf 104
def v38G : Nat := 0xffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v38Bound : Lower v38R v38G 4 := carry_of (swaps := [(2,3),(4,5),(1,3)]) (roots2 := v2R) (T2 := v2G) (by decide +kernel) v2Bound
def v37R : List Nat := varsOf 106
def v37G : Nat := 0xffccffccff00ff00ff00ff0000000000ffccffccff00ff00ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v37Bound : Lower v37R v37G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,96,98)]) (by decide +kernel) v38Bound
def v39R : List Nat := varsOf 108
def v39G : Nat := 0xfffffffff000f000ff00ff0000000000fffffffff000f000ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v39Bound : Lower v39R v39G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,72,76)]) (by decide +kernel) v38Bound
def v40R : List Nat := varsOf 110
def v40G : Nat := 0xffccffccf000f000ff00ff0000000000ffccffccf000f000ff00ff0000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v40Bound : Lower v40R v40G 6 := lift_of (z := 0) (o := 6) (essPairs := [(VAR 1,96,98),(VAR 2,72,76)]) (by decide +kernel) v38Bound
def v42R : List Nat := varsOf 116
def v42G : Nat := 0xfffffffff0f0f0f0ffff000000000000fffffffff0f0f0f0ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v42Bound : Lower v42R v42G 4 := carry_of (swaps := [(3,6),(2,6),(1,2),(5,6),(4,5)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v41R : List Nat := varsOf 118
def v41G : Nat := 0xfffffcfcf0f0f0f0ffff000000000000fffffcfcf0f0f0f0ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v41Bound : Lower v41R v41G 5 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,96,98)]) (by decide +kernel) v42Bound
def v43R : List Nat := varsOf 122
def v43G : Nat := 0xffccffccff00ff00ff00000000000000ffccffccff00ff00ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v43Bound : Lower v43R v43G 6 := lift_of (z := 0) (o := 18) (essPairs := [(VAR 1,96,98),(VAR 4,40,56)]) (by decide +kernel) v38Bound
def v44R : List Nat := varsOf 124
def v44G : Nat := 0xfffffffff000f000ff00000000000000fffffffff000f000ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v44Bound : Lower v44R v44G 6 := lift_of (z := 0) (o := 20) (essPairs := [(VAR 2,72,76),(VAR 4,40,56)]) (by decide +kernel) v38Bound
def v46R : List Nat := varsOf 29
def v46G : Nat := 0xffaaf000ffaaf000ffaaf000ffaaf000ffaaf000ffaaf000ffaaf000ffaaf000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v46Bound : Lower v46R v46G 4 := carry_of (swaps := [(0,1),(3,5),(3,4)]) (roots2 := v5R) (T2 := v5G) (by decide +kernel) v5Bound
def v45R : List Nat := varsOf 31
def v45G : Nat := 0xffeefcccffeefcccffeefcccffeefcccffeefcccffeefcccffeefcccffeefccc
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v45Bound : Lower v45R v45G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) v46Bound
def v47R : List Nat := varsOf 47
def v47G : Nat := 0xffeeffeef0a0f0a0ffeeffeef0a0f0a0ffeeffeef0a0f0a0ffeeffeef0a0f0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v47Bound : Lower v47R v47G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,4,5)]) (by decide +kernel) v33Bound
def v48R : List Nat := varsOf 62
def v48G : Nat := 0xfffffcccf0f0f000fffffcccf0f0f000fffffcccf0f0f000fffffcccf0f0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v48Bound : Lower v48R v48G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,32,34)]) (by decide +kernel) v25Bound
def v50R : List Nat := varsOf 89
def v50G : Nat := 0xffaaff00ffaaff00ff000000ff000000ffaaff00ffaaff00ff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v50Bound : Lower v50R v50G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,80,81)]) (by decide +kernel) v28Bound
def v51R : List Nat := varsOf 90
def v51G : Nat := 0xffffffccffffffccffcc0000ffcc0000ffffffccffffffccffcc0000ffcc0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v51Bound : Lower v51R v51G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) v28Bound
def v49R : List Nat := varsOf 91
def v49G : Nat := 0xffeeffccffeeffccff880000ff880000ffeeffccffeeffccff880000ff880000
def v49Pos : List Nat := [66,81,19,19,24,25,24,19,66,67,26,72,72,81,81]
def v49Neg : List Nat := [64,80,17,18,16,17,8,3,2,3,18,8,64,17,65]
def v49Mask : Nat := fullMask 15
def v49Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x62ae,0x62a4),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1933,1928),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,7280,2112),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x64fe,9278),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7b03,0x5003)]
def v49Steps : List (Nat × Nat × Nat) := []
def v49W : BT Decor := buildWiresBT 3 v49Base v49Steps
def v49AutoList : List (List (Nat × Nat)) := [[]]
def v49Autos : BT (List (Nat × Nat)) := btOfList 1 v49AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Pairs : goodPairs v49G v49Pos v49Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49BaseOk : ∀ x ∈ v49Base, faithful v49Pos v49Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49WOk : btAll (fun x => faithful v49Pos v49Neg x ∧ x.1 < 2^256) v49W := buildWiresBT_faithful v49BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v49G = v49G) v49Autos := btAll_ofList (autos_of (by decide +kernel))
def v49SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 16,5),some (subcubeFast 2 0,5),some (subcubeFast 8 0,5)]
def v49Slices : BT (Option (Nat × Nat)) := btOfList 2 v49SliceList
def v49Specs : List PoolSpec := [(0,[]),(3,[]),(1,[]),(2,[])]
def v49Pools : BT (Option BoundPool) := buildPoolsBT 2 v49W v49R v49Slices v49Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Slice3 : Slice v49R v49G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Slice2 : Slice v49R v49G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v50R) (qGoal := v50G) (by decide +kernel) v50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Slice1 : Slice v49R v49G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Slice0 : Slice v49R v49G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v49R v49G p.1 p.2) v49Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v49R v49G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v49Slice0) (forall_cons (fun _ h => by cases h; exact v49Slice1) (forall_cons (fun _ h => by cases h; exact v49Slice2) (forall_cons (fun _ h => by cases h; exact v49Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v49R v49G c) v49Pools := buildPoolsBT_sound v49SlicesOk
def v49Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v49G (6 - 1) xs.toFinset) v49Empty := trivial
def v49Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Test6_0 : checkNodesBT v49W v49G v49Mask v49Pools v49Autos v49Empty 6 v49Block6_0 = true := by decide +kernel
def v49Nodes6 : List NodeSpec := v49Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Check6 : checkNodesBT v49W v49G v49Mask v49Pools v49Autos v49Empty 6 v49Nodes6 = true := v49Test6_0
def v49Bucket6 : BT (List (List Nat)) := buildBucketsBT v49W v49Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v49G 6 xs.toFinset) v49Bucket6 := buildBucketsBT_sound (by decide) v49Pairs v49WOk v49PoolsOk v49AutosOk v49EmptyOk v49Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v49Bound : Lower v49R v49G 7 := lower_of_forestBT (essPairs := [(VAR 0,18,19),(VAR 1,17,19),(VAR 3,16,24),(VAR 4,3,19),(VAR 6,2,66)]) (by decide +kernel) v49Bucket6Ok (by decide +kernel)
def v53R : List Nat := varsOf 90
def v53G : Nat := 0xffffccccffffccccffcc0000ffcc0000ffffccccffffccccffcc0000ffcc0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v53Bound : Lower v53R v53G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,16,24)]) (by decide +kernel) v2Bound
def v54R : List Nat := varsOf 92
def v54G : Nat := 0xfffff000fffff000ff000000ff000000fffff000fffff000ff000000ff000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v54Bound : Lower v54R v54G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,72,76)]) (by decide +kernel) v28Bound
def v52R : List Nat := varsOf 94
def v52G : Nat := 0xfffffcccfffffcccffcc0000ffcc0000fffffcccfffffcccffcc0000ffcc0000
def v52Pos : List Nat := [18,76,22,24,74,24,18,76,66,28,22,76,24,80,80,70,84,84,80]
def v52Neg : List Nat := [16,72,20,16,72,8,2,12,2,20,6,68,72,64,16,6,68,20,0]
def v52Mask : Nat := fullMask 19
def v52Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8555,0x8540),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x38e86,0x38e84),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,6842,4274),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x7766d,0x2420d),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x7e992,0x13812)]
def v52Steps : List (Nat × Nat × Nat) := [(0,3,4),(1,0,5),(1,3,4),(2,3,4),(3,3,4),(1,2,5),(3,0,7),(3,2,7)]
def v52W : BT Decor := buildWiresBT 4 v52Base v52Steps
def v52AutoList : List (List (Nat × Nat)) := [[]]
def v52Autos : BT (List (Nat × Nat)) := btOfList 1 v52AutoList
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
def v52SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,5),some (subcubeFast 2 0,5),some (subcubeFast 4 0,5),some (subcubeFast 8 4,4)]
def v52Slices : BT (Option (Nat × Nat)) := btOfList 2 v52SliceList
def v52Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v52Pools : BT (Option BoundPool) := buildPoolsBT 2 v52W v52R v52Slices v52Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice3 : Slice v52R v52G (subcubeFast 8 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice2 : Slice v52R v52G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v53R) (qGoal := v53G) (by decide +kernel) v53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice1 : Slice v52R v52G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v54R) (qGoal := v54G) (by decide +kernel) v54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Slice0 : Slice v52R v52G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v51R) (qGoal := v51G) (by decide +kernel) v51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v52R v52G p.1 p.2) v52Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v52R v52G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v52Slice0) (forall_cons (fun _ h => by cases h; exact v52Slice1) (forall_cons (fun _ h => by cases h; exact v52Slice2) (forall_cons (fun _ h => by cases h; exact v52Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v52R v52G c) v52Pools := buildPoolsBT_sound v52SlicesOk
def v52Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G (4 - 1) xs.toFinset) v52Empty := trivial
def v52Block4_0 : List NodeSpec := [([1,2,3,4,6],[],[0]),([0,1,3,4,10],[],[0]),([1,2,3,4,11],[],[0]),([0,1,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test4_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 4 v52Block4_0 = true := by decide +kernel
def v52Nodes4 : List NodeSpec := v52Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check4 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Empty 4 v52Nodes4 = true := v52Test4_0
def v52Bucket4 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 4 xs.toFinset) v52Bucket4 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52EmptyOk v52Check4
def v52Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,7],[0,1,2,3],[0]),([0,1,2,3,4,8],[0,2],[0]),([0,1,2,3,4,9],[0,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test5_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket4 5 v52Block5_0 = true := by decide +kernel
def v52Nodes5 : List NodeSpec := v52Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check5 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket4 5 v52Nodes5 = true := v52Test5_0
def v52Bucket5 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 5 xs.toFinset) v52Bucket5 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket4Ok v52Check5
def v52Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Test6_0 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket5 6 v52Block6_0 = true := by decide +kernel
def v52Nodes6 : List NodeSpec := v52Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Check6 : checkNodesBT v52W v52G v52Mask v52Pools v52Autos v52Bucket5 6 v52Nodes6 = true := v52Test6_0
def v52Bucket6 : BT (List (List Nat)) := buildBucketsBT v52W v52Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v52G 6 xs.toFinset) v52Bucket6 := buildBucketsBT_sound (by decide) v52Pairs v52WOk v52PoolsOk v52AutosOk v52Bucket5Ok v52Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v52Bound : Lower v52R v52G 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 2,72,76),(VAR 3,16,24),(VAR 4,2,18),(VAR 6,2,66)]) (by decide +kernel) v52Bucket6Ok (by decide +kernel)
def v56R : List Nat := varsOf 105
def v56G : Nat := 0xffffffffffaaffaaffaaffaa00000000ffffffffffaaffaaffaaffaa00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v56Bound : Lower v56R v56G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,32,33)]) (by decide +kernel) v38Bound
def v55R : List Nat := varsOf 107
def v55G : Nat := 0xffeeffeeffaaffaaff88ff8800000000ffeeffeeffaaffaaff88ff8800000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v55Bound : Lower v55R v55G 7 := carry_of (swaps := [(0,1),(4,5)]) (roots2 := v49R) (T2 := v49G) (by decide +kernel) v49Bound
def v57R : List Nat := varsOf 109
def v57G : Nat := 0xfffffffff0a0f0a0ffaaffaa00000000fffffffff0a0f0a0ffaaffaa00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v57Bound : Lower v57R v57G 6 := lift_of (z := 1) (o := 4) (essPairs := [(VAR 0,32,33),(VAR 2,65,69)]) (by decide +kernel) v38Bound
def v58R : List Nat := varsOf 110
def v58G : Nat := 0xfffffffff0f0f0f0ffccffcc00000000fffffffff0f0f0f0ffccffcc00000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v58Bound : Lower v58R v58G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,32,34)]) (by decide +kernel) v29Bound
def v60R : List Nat := varsOf 113
def v60G : Nat := 0xffffffffaaaa0000aaaa000000000000ffffffffaaaa0000aaaa000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v60Bound : Lower v60R v60G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,48,49)]) (by decide +kernel) v15Bound
def v61R : List Nat := varsOf 120
def v61G : Nat := 0xffffffffff00ff00ff00000000000000ffffffffff00ff00ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v61Bound : Lower v61R v61G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,40,56)]) (by decide +kernel) v38Bound
def v62R : List Nat := varsOf 120
def v62G : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v62Bound : Lower v62R v62G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,64,72)]) (by decide +kernel) v15Bound
def v59R : List Nat := varsOf 121
def v59G : Nat := 0xffffffffffaaff00ffaa000000000000ffffffffffaaff00ffaa000000000000
def v59Pos : List Nat := [49,56,73,56,49,56,81,49,72,73,81,81,96,104,72,96]
def v59Neg : List Nat := [48,48,65,40,33,24,80,17,8,9,17,65,64,40,40,0]
def v59Mask : Nat := fullMask 16
def v59Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3797,3732),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x632e,0x6328),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,3323,1251),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xb0bb,0x601b),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xff44,6212)]
def v59Steps : List (Nat × Nat × Nat) := [(0,3,4),(1,1,5),(1,3,4),(2,3,4),(3,3,4),(2,2,5),(3,1,7),(0,2,7)]
def v59W : BT Decor := buildWiresBT 4 v59Base v59Steps
def v59AutoList : List (List (Nat × Nat)) := [[]]
def v59Autos : BT (List (Nat × Nat)) := btOfList 1 v59AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Pairs : goodPairs v59G v59Pos v59Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59BaseOk : ∀ x ∈ v59Base, faithful v59Pos v59Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59WOk : btAll (fun x => faithful v59Pos v59Neg x ∧ x.1 < 2^256) v59W := buildWiresBT_faithful v59BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v59G = v59G) v59Autos := btAll_ofList (autos_of (by decide +kernel))
def v59SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 16,5),some (subcubeFast 1 0,5),some (subcubeFast 8 0,5)]
def v59Slices : BT (Option (Nat × Nat)) := btOfList 2 v59SliceList
def v59Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def v59Pools : BT (Option BoundPool) := buildPoolsBT 2 v59W v59R v59Slices v59Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Slice3 : Slice v59R v59G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v60R) (qGoal := v60G) (by decide +kernel) v60Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Slice2 : Slice v59R v59G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v61R) (qGoal := v61G) (by decide +kernel) v61Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Slice1 : Slice v59R v59G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v56R) (qGoal := v56G) (by decide +kernel) v56Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Slice0 : Slice v59R v59G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v62R) (qGoal := v62G) (by decide +kernel) v62Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v59R v59G p.1 p.2) v59Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v59R v59G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v59Slice0) (forall_cons (fun _ h => by cases h; exact v59Slice1) (forall_cons (fun _ h => by cases h; exact v59Slice2) (forall_cons (fun _ h => by cases h; exact v59Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v59R v59G c) v59Pools := buildPoolsBT_sound v59SlicesOk
def v59Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v59G (4 - 1) xs.toFinset) v59Empty := trivial
def v59Block4_0 : List NodeSpec := [([0,2,3,4,6],[],[0]),([0,1,3,4,10],[],[0]),([0,2,3,4,11],[],[0]),([0,1,3,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Test4_0 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Empty 4 v59Block4_0 = true := by decide +kernel
def v59Nodes4 : List NodeSpec := v59Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Check4 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Empty 4 v59Nodes4 = true := v59Test4_0
def v59Bucket4 : BT (List (List Nat)) := buildBucketsBT v59W v59Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v59G 4 xs.toFinset) v59Bucket4 := buildBucketsBT_sound (by decide) v59Pairs v59WOk v59PoolsOk v59AutosOk v59EmptyOk v59Check4
def v59Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,7],[0,1,2,3],[0]),([0,1,2,3,4,8],[],[0]),([0,1,2,3,4,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Test5_0 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Bucket4 5 v59Block5_0 = true := by decide +kernel
def v59Nodes5 : List NodeSpec := v59Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Check5 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Bucket4 5 v59Nodes5 = true := v59Test5_0
def v59Bucket5 : BT (List (List Nat)) := buildBucketsBT v59W v59Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v59G 5 xs.toFinset) v59Bucket5 := buildBucketsBT_sound (by decide) v59Pairs v59WOk v59PoolsOk v59AutosOk v59Bucket4Ok v59Check5
def v59Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Test6_0 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Bucket5 6 v59Block6_0 = true := by decide +kernel
def v59Nodes6 : List NodeSpec := v59Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Check6 : checkNodesBT v59W v59G v59Mask v59Pools v59Autos v59Bucket5 6 v59Nodes6 = true := v59Test6_0
def v59Bucket6 : BT (List (List Nat)) := buildBucketsBT v59W v59Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v59G 6 xs.toFinset) v59Bucket6 := buildBucketsBT_sound (by decide) v59Pairs v59WOk v59PoolsOk v59AutosOk v59Bucket5Ok v59Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v59Bound : Lower v59R v59G 7 := lower_of_forestBT (essPairs := [(VAR 0,48,49),(VAR 3,48,56),(VAR 4,33,49),(VAR 5,17,49),(VAR 6,8,72)]) (by decide +kernel) v59Bucket6Ok (by decide +kernel)
def v64R : List Nat := varsOf 120
def v64G : Nat := 0xffffff00ffffff00ff00000000000000ffffff00ffffff00ff00000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v64Bound : Lower v64R v64G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,24,56)]) (by decide +kernel) v28Bound
def v63R : List Nat := varsOf 122
def v63G : Nat := 0xffffffccffffff00ffcc000000000000ffffffccffffff00ffcc000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v63Bound : Lower v63R v63G 7 := carry_of (swaps := [(0,1),(4,5)]) (roots2 := v59R) (T2 := v59G) (by decide +kernel) v59Bound
def v65R : List Nat := varsOf 124
def v65G : Nat := 0xfffffffff0f0f000ffff000000000000fffffffff0f0f000ffff000000000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v65Bound : Lower v65R v65G 6 := lift_of (z := 8) (o := 4) (essPairs := [(VAR 2,72,76),(VAR 3,68,76)]) (by decide +kernel) v15Bound
def v0R : List Nat := varsOf 127
def v0G : Nat := 0xffeefcccf0a0f000ff88000000000000ffeefcccf0a0f000ff88000000000000
def v0Pos : List Nat := [85,98,85,76,113,77,56,57,56,51,56,51,76,77,51,78,102,58,106,114,78,51,85,60,55,55,108,98,99,113,76,106,79,85,98,102,79,120,113,56,85,113,87,92,115,87,108,60,102,108,55,98,56,58,78,87,99,120,51,106,98,58,60,77,85,57,51,93,92,55,85,56,57,114,92,98,99,107,58,87,56,103,118,56,76,62,56,98,120,51,114,114,99,98,108,106,98,94,60,78,107,76,98,76,60,56,106,113,51,118,109,117]
def v0Neg : List Nat := [84,96,86,72,112,73,48,49,40,35,24,19,12,13,50,74,100,50,104,112,14,49,81,52,39,23,104,34,35,49,68,42,71,69,66,70,75,104,81,104,21,33,23,28,83,71,100,28,38,46,53,32,26,26,70,86,97,112,83,74,2,42,44,29,5,25,18,29,29,54,20,41,41,50,88,35,34,105,48,83,42,101,116,112,4,54,50,104,88,33,96,48,67,82,44,34,50,86,48,72,43,44,38,8,116,16,66,97,67,86,101,101]
def v0Mask : Nat := fullMask 112
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xd8101202b16f8584375333606ab5,0xd8101202a99b8504375333602aa0),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x345bbea6fa243ded341d9b3fca02,0x3453b0619a243cf3341d9b12ca04),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe1ae40368479c0c7ed1b47d1b02d,0xe16240360079c0c7ed0b43913005),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x47bec179659aea72c8b1c496b5e8,0xb84181259ae83288b08414b528),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xbb060f6dc7ff66b4bfe223ea4fd5,0x2307296cc67e86b49d4022ea4cd5),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xff55ffef7ba67f3fd2ecbfaf4fd2,0xc975ceef7ba0630f42a0bdaf43d2),(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xecfbfd96be599bcb7f7ffc5db03f,0xfd0a358ea4000fc070ff444d803f)]
def v0Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,3),(2,0,3),(0,0,4),(3,0,4),(0,0,6),(2,0,6),(2,1,3),(0,1,4),(0,1,5),(3,1,5),(0,1,6),(2,1,6),(2,2,3),(0,2,6),(2,1,21),(3,3,5),(1,3,6),(3,3,6),(0,4,5),(0,4,6),(2,4,6),(0,5,6),(2,5,6),(2,6,21),(2,2,6),(0,4,8),(0,6,33),(1,1,34),(2,1,34),(1,3,34),(1,6,33),(2,6,33),(3,6,33),(0,5,34),(2,5,34),(2,5,39),(3,3,38),(0,5,38),(3,1,45),(2,5,40),(2,2,16),(1,3,16),(2,4,16),(1,6,16),(3,3,51),(0,4,51),(2,6,16),(3,3,54),(0,4,54),(1,3,18),(0,4,18),(2,4,18),(2,2,19),(1,3,19),(2,4,19),(1,3,29),(3,3,29),(0,4,29),(2,4,29),(2,2,30),(1,3,30),(3,3,30),(0,4,30),(2,4,30),(2,2,26),(1,6,10),(2,6,10),(2,5,10),(0,1,73),(0,5,73),(2,2,13),(1,16,21),(0,2,24),(3,2,24),(0,5,24),(2,5,25),(1,16,25),(2,6,55),(1,16,27),(0,0,51),(2,5,27),(2,2,28),(2,5,28),(2,2,23),(2,6,91),(2,6,72)]
def v0W : BT Decor := buildWiresBT 7 v0Base v0Steps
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
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 3,6),some (subcubeFast 0 5,7),some (subcubeFast 0 6,7),some (subcubeFast 0 9,5),some (subcubeFast 0 17,5),some (subcubeFast 0 18,6),some (subcubeFast 0 20,7),some (subcubeFast 0 33,7),some (subcubeFast 0 36,7),some (subcubeFast 0 52,5),some (subcubeFast 0 65,5),some (subcubeFast 0 80,5),some (subcubeFast 0 96,5),some (subcubeFast 1 2,6),some (subcubeFast 1 4,6),some (subcubeFast 1 8,5),some (subcubeFast 1 16,6),some (subcubeFast 1 18,5),some (subcubeFast 1 20,5),some (subcubeFast 1 32,5),some (subcubeFast 1 64,5),some (subcubeFast 1 80,4),some (subcubeFast 2 1,6),some (subcubeFast 2 4,6),some (subcubeFast 2 16,5),some (subcubeFast 2 17,4),some (subcubeFast 2 32,6),some (subcubeFast 2 64,5),some (subcubeFast 2 65,4),some (subcubeFast 4 1,6),some (subcubeFast 4 16,6),some (subcubeFast 4 32,6),some (subcubeFast 4 48,5),some (subcubeFast 8 1,7),some (subcubeFast 8 2,6),some (subcubeFast 8 4,6),some (subcubeFast 8 16,7),some (subcubeFast 8 18,5),some (subcubeFast 8 20,5),some (subcubeFast 8 36,5),some (subcubeFast 8 52,4),some (subcubeFast 8 64,5),some (subcubeFast 12 0,6),some (subcubeFast 12 32,5)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 6 v0SliceList
def v0Specs : List PoolSpec := [(1,[]),(2,[]),(33,[]),(13,[]),(7,[]),(22,[]),(33,[(0,2,6)]),(13,[(0,2,6)]),(7,[(0,2,6)]),(22,[(0,2,6)]),(6,[]),(0,[(0,2,6)]),(6,[(0,0,1)]),(16,[]),(0,[]),(2,[(1,0,3)]),(36,[]),(6,[(1,0,3)]),(36,[(0,2,6)]),(2,[(1,0,3),(0,4,8)]),(10,[]),(29,[]),(7,[(0,6,33)]),(13,[(0,4,8)]),(33,[(0,6,33),(1,1,34)]),(33,[(0,6,33),(2,1,34)]),(1,[(0,6,33)]),(7,[(0,6,33),(1,3,34)]),(1,[(0,6,33),(1,3,34)]),(3,[]),(33,[(0,6,33)]),(4,[]),(7,[(1,6,33)]),(1,[(1,6,33)]),(33,[(1,6,33)]),(7,[(1,6,33),(3,3,38)]),(1,[(1,6,33),(3,3,38)]),(25,[]),(1,[(1,6,33),(0,5,38)]),(7,[(2,6,33)]),(1,[(2,6,33)]),(7,[(3,6,33)]),(1,[(3,6,33)]),(2,[(2,0,3)]),(6,[(2,0,3)]),(8,[(2,0,3)]),(1,[(0,1,5)]),(6,[(2,0,3),(0,1,5)]),(43,[]),(33,[(0,1,5)]),(36,[(0,1,5)]),(31,[(2,0,3)]),(42,[]),(34,[]),(17,[]),(20,[]),(1,[(3,1,5)]),(33,[(3,1,5)]),(6,[(2,0,3),(3,1,5)]),(36,[(3,1,5)]),(33,[(0,1,6)]),(36,[(0,1,6)]),(1,[(0,1,6)]),(26,[(2,0,3)]),(1,[(2,1,6)]),(36,[(2,1,6)]),(33,[(2,1,6)]),(33,[(0,2,6),(2,6,21)]),(35,[]),(14,[]),(18,[]),(1,[(0,5,6)]),(36,[(0,5,6)]),(33,[(0,5,6)]),(40,[]),(1,[(2,5,6)]),(36,[(2,5,6)]),(33,[(2,5,6)]),(21,[]),(2,[(0,0,4)]),(6,[(0,1,5)]),(32,[]),(1,[(0,1,5),(0,4,5)]),(9,[]),(33,[(0,1,5),(0,4,5)]),(13,[(0,4,5)]),(22,[(0,4,5)]),(30,[(0,1,5)]),(2,[(0,0,4),(0,4,5)]),(30,[]),(15,[]),(5,[]),(11,[]),(6,[(3,1,5)]),(6,[(0,1,6)]),(26,[(0,0,4)]),(2,[(0,0,4),(2,4,18)]),(6,[(2,1,6)]),(1,[(0,4,5)]),(33,[(0,4,5)]),(6,[(0,5,6)]),(6,[(2,5,10)]),(36,[(2,5,10)]),(19,[]),(8,[(0,0,4)]),(6,[(2,5,6)]),(33,[(2,5,10)]),(1,[(2,5,10)]),(6,[(1,6,10),(0,1,73)]),(33,[(1,6,10),(0,1,73)]),(36,[(1,6,10),(0,1,73)]),(1,[(1,6,10),(0,1,73)]),(6,[(1,6,10)]),(33,[(1,6,10)]),(36,[(1,6,10)]),(1,[(1,6,10)]),(6,[(2,6,10)]),(33,[(2,6,10)]),(36,[(2,6,10)]),(1,[(2,6,10)]),(7,[(1,6,10)]),(12,[]),(7,[(2,6,10)]),(2,[(3,0,4)]),(2,[(0,0,6)]),(6,[(0,0,6)]),(16,[(0,2,6)]),(2,[(2,0,6)]),(6,[(2,0,6)]),(33,[(2,2,13)]),(7,[(2,2,13)]),(1,[(2,1,3)]),(6,[(2,1,3)]),(7,[(2,1,3)]),(26,[(0,2,6)]),(34,[(0,2,6)]),(26,[]),(1,[(0,1,4)]),(33,[(0,1,4)]),(7,[(0,1,4)]),(5,[(0,2,6)]),(8,[]),(33,[(0,1,5),(0,2,6)]),(36,[(0,1,5),(0,2,6)]),(31,[]),(29,[(0,1,5)]),(27,[]),(7,[(0,2,6),(1,16,21)]),(2,[(1,16,21)]),(23,[]),(7,[(2,2,16)]),(33,[(0,1,5),(2,2,16)]),(36,[(0,1,5),(2,2,16)]),(7,[(1,3,6)]),(8,[(1,3,6)]),(2,[(1,3,6)]),(33,[(0,1,5),(0,5,24)]),(36,[(0,1,5),(0,5,24)]),(7,[(3,3,6)]),(8,[(3,3,6)]),(2,[(3,3,6)]),(39,[]),(7,[(1,3,16)]),(1,[(0,1,5),(1,3,16)]),(8,[(1,3,16)]),(6,[(0,1,5),(1,3,16)]),(2,[(1,3,16)]),(7,[(1,3,16),(2,6,16)]),(7,[(0,4,6)]),(7,[(2,4,16)]),(24,[]),(16,[(0,1,5)]),(2,[(0,4,5)]),(2,[(0,4,6)]),(7,[(2,4,6)]),(2,[(2,4,6)]),(2,[(2,4,16)]),(7,[(1,6,16)]),(8,[(1,6,16),(0,0,51)]),(28,[]),(2,[(1,6,16),(0,0,51)]),(8,[(1,6,16)]),(2,[(1,6,16)]),(7,[(2,6,16)]),(8,[(2,6,16)]),(2,[(2,6,16)]),(1,[(3,3,6)]),(41,[]),(37,[]),(1,[(0,4,6)]),(33,[(3,1,5),(0,2,6)]),(36,[(3,1,5),(0,2,6)]),(29,[(3,1,5)]),(30,[(3,1,5)]),(7,[(0,1,6)]),(2,[(1,3,18)]),(7,[(0,1,6),(1,3,18)]),(13,[(2,4,18)]),(2,[(2,4,18)]),(7,[(0,1,6),(2,4,18)]),(7,[(2,1,6)]),(33,[(2,1,6),(2,2,19)]),(13,[(2,2,19)]),(7,[(2,1,6),(2,2,19)]),(36,[(2,1,6),(2,2,19)]),(1,[(2,1,6),(1,3,19)]),(2,[(1,3,19)]),(2,[(2,4,19)]),(7,[(2,2,3)]),(1,[(2,1,21)]),(6,[(1,3,6)]),(1,[(1,3,6)]),(6,[(3,3,6)]),(1,[(2,4,6)]),(2,[(0,5,6)]),(33,[(0,2,6),(0,5,6)]),(36,[(0,2,6),(0,5,6)]),(29,[(0,5,6)]),(30,[(0,5,6)]),(2,[(2,5,6)]),(33,[(0,2,6),(2,5,6)]),(36,[(0,2,6),(2,5,6)]),(29,[(2,5,6)]),(30,[(2,5,6)]),(7,[(2,2,6)]),(33,[(2,2,6)]),(7,[(0,2,6),(2,6,21)]),(38,[]),(1,[(3,3,5)]),(2,[(3,3,5)]),(6,[(3,3,5)]),(7,[(2,2,23)]),(33,[(2,2,23)]),(36,[(2,2,23)]),(26,[(2,2,23)]),(7,[(2,2,23),(2,6,91)]),(33,[(2,2,23),(2,6,91)]),(36,[(2,2,23),(2,6,91)]),(29,[(3,3,5)]),(7,[(3,3,29)]),(8,[(3,3,29)]),(7,[(3,3,30)]),(8,[(3,3,30)]),(33,[(0,2,24)]),(36,[(0,2,24)]),(7,[(1,3,6),(0,2,24)]),(33,[(3,2,24)]),(36,[(3,2,24)]),(7,[(1,3,6),(3,2,24)]),(33,[(0,5,24)]),(36,[(0,5,24)]),(33,[(2,5,25)]),(36,[(2,5,25)]),(7,[(2,2,26)]),(36,[(2,2,26)]),(33,[(0,4,5),(2,2,26)]),(26,[(2,2,26)]),(7,[(2,2,26),(2,6,72)]),(36,[(2,2,26),(2,6,72)]),(6,[(2,6,72)]),(7,[(0,4,29)]),(7,[(0,4,30)]),(33,[(0,4,6)]),(2,[(0,4,18)]),(36,[(2,5,27)]),(6,[(2,5,27)]),(33,[(2,4,6)]),(16,[(2,2,28)]),(33,[(2,4,6),(2,2,28)]),(36,[(2,2,28)]),(7,[(2,4,6),(2,2,28)]),(36,[(2,5,28)]),(6,[(2,5,28)]),(7,[(1,3,29)]),(2,[(0,5,6),(1,3,29)]),(8,[(1,3,29)]),(7,[(2,4,29)]),(2,[(0,5,6),(2,4,29)]),(7,[(2,2,30)]),(33,[(2,5,6),(2,2,30)]),(26,[(2,2,30)]),(36,[(2,5,6),(2,2,30)]),(7,[(1,3,30)]),(8,[(1,3,30)]),(7,[(2,4,30)])]
def v0Pools : BT (Option BoundPool) := buildPoolsBT 9 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice43 : Slice v0R v0G (subcubeFast 12 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice42 : Slice v0R v0G (subcubeFast 12 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice41 : Slice v0R v0G (subcubeFast 8 64) 5 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice40 : Slice v0R v0G (subcubeFast 8 52) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice39 : Slice v0R v0G (subcubeFast 8 36) 5 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice38 : Slice v0R v0G (subcubeFast 8 20) 5 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice37 : Slice v0R v0G (subcubeFast 8 18) 5 := slice_fast_direct (zDead := 0) (qRoots := v9R) (qGoal := v9G) (by decide +kernel) v9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice36 : Slice v0R v0G (subcubeFast 8 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice35 : Slice v0R v0G (subcubeFast 8 4) 6 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice34 : Slice v0R v0G (subcubeFast 8 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice33 : Slice v0R v0G (subcubeFast 8 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice32 : Slice v0R v0G (subcubeFast 4 48) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice31 : Slice v0R v0G (subcubeFast 4 32) 6 := slice_fast_direct (zDead := 0) (qRoots := v22R) (qGoal := v22G) (by decide +kernel) v22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice30 : Slice v0R v0G (subcubeFast 4 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice29 : Slice v0R v0G (subcubeFast 4 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice28 : Slice v0R v0G (subcubeFast 2 65) 4 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice27 : Slice v0R v0G (subcubeFast 2 64) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice26 : Slice v0R v0G (subcubeFast 2 32) 6 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice25 : Slice v0R v0G (subcubeFast 2 17) 4 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice24 : Slice v0R v0G (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice23 : Slice v0R v0G (subcubeFast 2 4) 6 := slice_fast_direct (zDead := 0) (qRoots := v31R) (qGoal := v31G) (by decide +kernel) v31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice22 : Slice v0R v0G (subcubeFast 2 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v32R) (qGoal := v32G) (by decide +kernel) v32Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice21 : Slice v0R v0G (subcubeFast 1 80) 4 := slice_fast_direct (zDead := 0) (qRoots := v33R) (qGoal := v33G) (by decide +kernel) v33Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice20 : Slice v0R v0G (subcubeFast 1 64) 5 := slice_fast_direct (zDead := 0) (qRoots := v34R) (qGoal := v34G) (by decide +kernel) v34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice19 : Slice v0R v0G (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v35R) (qGoal := v35G) (by decide +kernel) v35Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice18 : Slice v0R v0G (subcubeFast 1 20) 5 := slice_fast_direct (zDead := 0) (qRoots := v37R) (qGoal := v37G) (by decide +kernel) v37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice17 : Slice v0R v0G (subcubeFast 1 18) 5 := slice_fast_direct (zDead := 0) (qRoots := v39R) (qGoal := v39G) (by decide +kernel) v39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice16 : Slice v0R v0G (subcubeFast 1 16) 6 := slice_fast_direct (zDead := 0) (qRoots := v40R) (qGoal := v40G) (by decide +kernel) v40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice15 : Slice v0R v0G (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice14 : Slice v0R v0G (subcubeFast 1 4) 6 := slice_fast_direct (zDead := 0) (qRoots := v43R) (qGoal := v43G) (by decide +kernel) v43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 1 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v44R) (qGoal := v44G) (by decide +kernel) v44Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 0 96) 5 := slice_fast_direct (zDead := 0) (qRoots := v45R) (qGoal := v45G) (by decide +kernel) v45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 0 80) 5 := slice_fast_direct (zDead := 0) (qRoots := v47R) (qGoal := v47G) (by decide +kernel) v47Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 0 65) 5 := slice_fast_direct (zDead := 0) (qRoots := v48R) (qGoal := v48G) (by decide +kernel) v48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 0 52) 5 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 0 36) 7 := slice_fast_direct (zDead := 0) (qRoots := v49R) (qGoal := v49G) (by decide +kernel) v49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 0 33) 7 := slice_fast_direct (zDead := 0) (qRoots := v52R) (qGoal := v52G) (by decide +kernel) v52Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 0 20) 7 := slice_fast_direct (zDead := 0) (qRoots := v55R) (qGoal := v55G) (by decide +kernel) v55Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 18) 6 := slice_fast_direct (zDead := 0) (qRoots := v57R) (qGoal := v57G) (by decide +kernel) v57Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 17) 5 := slice_fast_direct (zDead := 0) (qRoots := v58R) (qGoal := v58G) (by decide +kernel) v58Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 9) 5 := slice_fast_direct (zDead := 0) (qRoots := v41R) (qGoal := v41G) (by decide +kernel) v41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 6) 7 := slice_fast_direct (zDead := 0) (qRoots := v59R) (qGoal := v59G) (by decide +kernel) v59Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 5) 7 := slice_fast_direct (zDead := 0) (qRoots := v63R) (qGoal := v63G) (by decide +kernel) v63Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 3) 6 := slice_fast_direct (zDead := 0) (qRoots := v65R) (qGoal := v65G) (by decide +kernel) v65Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (forall_cons (fun _ h => by cases h; exact v0Slice14) (forall_cons (fun _ h => by cases h; exact v0Slice15) (forall_cons (fun _ h => by cases h; exact v0Slice16) (forall_cons (fun _ h => by cases h; exact v0Slice17) (forall_cons (fun _ h => by cases h; exact v0Slice18) (forall_cons (fun _ h => by cases h; exact v0Slice19) (forall_cons (fun _ h => by cases h; exact v0Slice20) (forall_cons (fun _ h => by cases h; exact v0Slice21) (forall_cons (fun _ h => by cases h; exact v0Slice22) (forall_cons (fun _ h => by cases h; exact v0Slice23) (forall_cons (fun _ h => by cases h; exact v0Slice24) (forall_cons (fun _ h => by cases h; exact v0Slice25) (forall_cons (fun _ h => by cases h; exact v0Slice26) (forall_cons (fun _ h => by cases h; exact v0Slice27) (forall_cons (fun _ h => by cases h; exact v0Slice28) (forall_cons (fun _ h => by cases h; exact v0Slice29) (forall_cons (fun _ h => by cases h; exact v0Slice30) (forall_cons (fun _ h => by cases h; exact v0Slice31) (forall_cons (fun _ h => by cases h; exact v0Slice32) (forall_cons (fun _ h => by cases h; exact v0Slice33) (forall_cons (fun _ h => by cases h; exact v0Slice34) (forall_cons (fun _ h => by cases h; exact v0Slice35) (forall_cons (fun _ h => by cases h; exact v0Slice36) (forall_cons (fun _ h => by cases h; exact v0Slice37) (forall_cons (fun _ h => by cases h; exact v0Slice38) (forall_cons (fun _ h => by cases h; exact v0Slice39) (forall_cons (fun _ h => by cases h; exact v0Slice40) (forall_cons (fun _ h => by cases h; exact v0Slice41) (forall_cons (fun _ h => by cases h; exact v0Slice42) (forall_cons (fun _ h => by cases h; exact v0Slice43) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (5 - 1) xs.toFinset) v0Empty := trivial
def v0Block5_0 : List NodeSpec := [([1,5,6,21,33,37],[],[0]),([2,5,6,33,36,37],[],[0]),([2,3,6,33,45,46],[],[0])]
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
def v0Block6_0 : List NodeSpec := [([1,3,5,6,21,33,34],[6,9,19],[0]),([1,3,5,6,21,33,39],[],[0]),([2,3,5,6,33,34,35],[5,23,24],[0]),([2,3,5,6,33,34,36],[19,25],[0]),([1,2,5,6,33,37],[27,28,29],[0]),([1,2,5,6,33,34,37],[2,23],[0]),([1,2,3,5,6,33,41],[0,2,5,19,21,23],[0]),([1,2,3,5,6,33,42],[5,19],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [([1,2,5,6,33,44],[20,35,36],[0]),([1,2,3,6,33,45],[20,31,37,38],[0]),([1,2,3,5,6,33,45],[5,19,32],[0]),([1,2,3,5,6,33,43],[0,21,39],[0]),([1,2,3,5,6,33,34],[2,5,19,23],[0]),([1,2,3,5,6,33,47],[],[0]),([2,3,6,10,16,26,51],[37,82,85,87],[0]),([2,3,6,10,16,26,54],[82,87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [([1,2,3,6,10,26,54],[4],[0]),([1,3,5,6,10,21,59],[],[0]),([1,2,3,6,10,26,77],[86],[0]),([0,2,3,6,16,26,86],[85],[0]),([0,2,3,6,16,26,56],[],[0]),([0,2,3,6,26,50,54],[],[0]),([0,2,3,6,16,26,53],[85],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [([1,3,5,6,21,33],[0,6,8,9,17,19,20,21],[0]),([1,2,3,5,6,33,34],[0,2,4,5,19,20,21,22,23,26,29,30,31],[0]),([1,2,3,5,6,33,38],[0,4,5,17,19,20,21,29,31,32,33,34],[0]),([1,2,3,5,6,33,39],[0,4,5,17,19,20,21,29,31,39,40],[0]),([1,2,3,5,6,33,40],[0,2,4,5,19,20,21,23,29,31,41,42],[0]),([2,3,4,5,6,9,16,51],[3,46,49,51],[0]),([2,3,4,5,6,9,16,54],[46,51],[0]),([1,2,3,4,5,6,9,54],[0,4,21],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Block7_1 : List NodeSpec := [([1,3,4,5,6,9,18,21],[43],[0]),([2,3,6,10,16,26],[4,37,50,80,81,82,83,84,85,86,88],[0]),([2,3,4,5,6,10,16,51],[3,37,46,87],[0]),([2,3,4,5,6,10,16,54],[46,87],[0]),([1,2,3,6,10,16,26],[4,10,50,80,81,82,83,84,85,86,88],[0]),([1,2,3,4,5,6,10,54],[0,4,21],[0]),([1,3,4,5,6,10,18,21],[10,79],[0]),([1,2,3,5,6,10,59],[0,2,5,61,95,96],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_1 = true := by decide +kernel
def v0Block7_2 : List NodeSpec := [([1,2,3,6,10,26,29],[4,10,31,72,81,83,86,100],[0]),([1,2,3,6,10,26,75],[4,10,31,81,83,85,98,101,102,103],[0]),([1,2,3,5,6,10,26,73],[4,37,88,89,95,98],[0]),([1,2,3,5,6,10,26,74],[4,31,37],[0]),([2,3,4,5,6,10,76],[3,5,31,92,95,108,109,110,111],[0]),([1,2,3,4,5,6,10,77],[5,79],[0]),([0,3,4,5,6,16,79],[9,46,48,81,145,146,147,148,149],[0]),([0,2,3,4,6,16,82],[1,74,121,146,153,154,156,157],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_2 = true := by decide +kernel
def v0Block7_3 : List NodeSpec := [([0,2,3,4,5,6,16,84],[3,46],[0]),([0,2,3,4,5,6,16,55],[],[0]),([0,2,3,4,5,6,49,54],[53,163,167],[0]),([0,2,3,4,5,6,16,85],[3,5,46],[0]),([0,2,3,6,16,26,27],[4,50,80,81,83,85,168],[0]),([0,2,3,6,16,26,50],[50,80,81,82,83,85,86,169,170],[0]),([0,2,3,4,6,16,26,51],[80,82,87,171],[0]),([0,2,3,4,6,16,26,54],[80,82,87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_3 = true := by decide +kernel
def v0Block7_4 : List NodeSpec := [([0,2,3,4,5,6,16,86],[3,46],[0]),([0,2,3,4,5,6,16,56],[],[0]),([0,2,3,4,5,6,50,54],[91],[0]),([2,3,4,5,6,16,87],[3,5,121,171,177,178,179,180],[0]),([0,2,3,4,5,6,16,52],[3,46],[0]),([0,2,3,4,5,6,16,53],[3,46],[0]),([0,1,3,4,5,6,79],[0,9,48,81,147,148],[0]),([0,1,2,3,4,5,6,85],[0,3,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_4 = true := by decide +kernel
def v0Block7_5 : List NodeSpec := [([0,1,2,3,6,16,26,27],[],[0]),([0,1,2,3,4,6,26,54],[4],[0]),([0,1,2,3,4,5,6,56],[4],[0]),([0,1,3,4,5,18,21,25],[1],[0]),([0,1,3,4,5,6,21,57],[],[0]),([0,1,3,4,5,18,21,27],[1],[0]),([0,1,3,4,5,6,21,59],[],[0]),([0,1,2,3,5,6,27,59],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_5 = true := by decide +kernel
def v0Block7_6 : List NodeSpec := [([0,1,3,4,21,29,30],[8,20,55,71,75,92,141],[0]),([0,1,3,4,5,6,92],[21,235,236,237],[0]),([0,1,3,4,5,6,93],[21,257,258,259],[0]),([0,1,2,3,6,26,27,29],[4,10,81],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_6 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0 ++ v0Block7_1 ++ v0Block7_2 ++ v0Block7_3 ++ v0Block7_4 ++ v0Block7_5 ++ v0Block7_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := by
  unfold v0Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v0Test7_0,v0Test7_1⟩,v0Test7_2⟩,v0Test7_3⟩,v0Test7_4⟩,v0Test7_5⟩,v0Test7_6⟩
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,3,4,5,6,7,21],[0,1,6,7,8,9,10,11],[0]),([1,3,4,5,6,8,21],[0,6,8,9,15,17,18],[0]),([1,2,3,5,6,33],[0,2,4,5,17,19],[0]),([2,3,4,5,6,9,16],[4,5,43,45,46,47,48,49,50],[0]),([1,2,3,4,5,6,9,16],[0,2,3,4,5,43,44,46,47,48,49,50,52,53,54,55],[0]),([2,3,4,5,6,9,17],[4,43,48,56,57,58,59],[0]),([1,2,3,4,5,6,9,18],[0,2,3,4,5,43,44,53,54,60,61,62,63],[0]),([1,2,3,4,5,6,9,19],[0,2,3,4,5,43,44,52,53,54,55,63,64,65,66],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Block8_1 : List NodeSpec := [([1,3,4,5,6,9,21],[0,6,8,18,21,43,44,48,51,52,55],[0]),([1,3,4,5,6,9,31],[0,43,44,45,52,67,68,69,70],[0]),([1,2,3,4,5,6,9,29],[0,2,3,4,5,29,43,44,45,48,55,71,72,73,74],[0]),([1,2,3,4,5,6,9,30],[0,2,3,4,5,29,43,44,45,48,52,55,75,76,77,78],[0]),([2,3,4,5,6,10,16],[3,4,5,37,46,49,50,79,80,81],[0]),([1,2,3,4,5,6,10,16],[0,2,3,4,5,10,46,49,50,79,80,81,89,90,91,92],[0]),([2,3,4,5,6,10,17],[3,4,56,57,59,79,81,93],[0]),([1,2,3,4,5,6,10,18],[0,2,3,4,5,10,60,61,62,79,90,91,94,95],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_1 = true := by decide +kernel
def v0Block8_2 : List NodeSpec := [([1,2,3,4,5,6,10,19],[0,2,3,4,5,10,64,65,66,79,89,90,91,92,95,97],[0]),([1,3,4,5,6,10,21],[0,6,7,8,10,18,21,55,79,81,89,92],[0]),([1,2,3,5,6,10,26],[0,2,4,10,16,81,83,85,88,95,98,99],[0]),([1,2,3,4,5,6,10,29],[0,2,3,4,5,10,31,71,72,73,79,81,83,90,92,100,104],[0]),([1,2,3,4,5,6,10,30],[0,2,3,4,5,10,31,75,76,77,79,81,83,89,90,92,104,105],[0]),([1,2,3,4,5,6,10,75],[0,2,3,4,10,31,79,81,90,92,101,102,103,104,106,107],[0]),([1,2,3,4,5,6,10,73],[0,2,3,4,10,31,37,69,79,89,90,92,112,113,114,115],[0]),([1,2,3,4,5,6,10,74],[0,2,3,4,10,31,37,55,69,79,90,116,117,118,119],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_2 = true := by decide +kernel
def v0Block8_3 : List NodeSpec := [([0,1,3,4,5,6,10,21],[0,1,6,7,8,10,20,21,55,79],[0]),([0,1,2,3,4,5,6,73],[0,1,2,3,4,5,10,20,21,29,31,69,112,113,115,120,121],[0]),([0,1,2,3,4,5,6,74],[0,1,2,3,4,10,29,31,55,69,116,117,119,122],[0]),([1,3,4,5,6,11,21],[0,6,8,9,10,123],[0]),([0,1,3,4,5,6,12,21],[0,1,6,7,8,10,126],[0]),([0,1,3,4,5,6,13,21],[0,1,6,7,8,10,126],[0]),([0,1,3,4,5,6,78],[0,3,13,69,127,128,129,130],[0]),([0,1,3,4,5,6,14,21],[0,1,6,8,9,10,18,21,131,132,134,135],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_3 = true := by decide +kernel
def v0Block8_4 : List NodeSpec := [([0,1,3,4,5,6,15,21],[0,1,6,7,8,9,10,18,134,137,140],[0]),([0,3,4,5,6,16,21],[1,8,9,46,48,80,81,87,121,142,143,144,145,146],[0]),([0,3,4,5,6,16,48],[1,5,46,48,80,81,144,146,149,150,151,152],[0]),([0,2,3,4,5,6,16,24],[4,5,46,49,50,80,121,144,145,146,153,154,155],[0]),([0,2,3,4,5,6,16,25],[4,5,46,48,49,50,80,121,145,158,159,160,161],[0]),([0,2,3,4,5,6,16,49],[1,4,5,46,48,49,50,80,121,146,149,162,163,164,165,166],[0]),([0,2,3,4,6,16,26],[1,4,50,80,81,82,83,84,86,172],[0]),([0,2,3,4,5,6,16,27],[3,4,5,46,49,50,80,81,83,121,168,173],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_4 = true := by decide +kernel
def v0Block8_5 : List NodeSpec := [([0,2,3,4,5,6,16,28],[3,4,5,46,49,50,80,83,121,144,146,174,175],[0]),([0,2,3,4,5,6,16,50],[1,3,5,46,49,50,80,81,121,146,169,170,176],[0]),([0,2,3,4,5,6,16,51],[1,3,4,5,46,49,80,121,144,149,177,181,182],[0]),([0,2,3,4,5,6,16,54],[1,3,4,5,46,49,80,121,144,146,149,183,184,185],[0]),([0,1,3,4,5,6,16,21],[0,1,6,8,9,10,20,21,46,48,80,81,142,144,146,149],[0]),([0,1,3,4,5,6,48],[1,21,46,52,80,89,149,150,151,152],[0]),([0,1,2,3,4,5,6,16,25],[1,5,29,52,160,186,187],[0]),([0,1,2,3,4,5,6,49],[0,1,3,4,5,10,20,29,48,49,50,149,162,163,165,166,188],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_5 = true := by decide +kernel
def v0Block8_6 : List NodeSpec := [([0,1,2,3,4,6,16,26],[1,4,10,50,80,81,82,83,84,86,172],[0]),([0,1,2,3,4,5,6,16,27],[1,5,89,92,173,189],[0]),([0,1,2,3,4,5,6,50],[0,1,2,3,4,5,10,20,29,50,80,81,91,146,149,169,170,176],[0]),([0,1,2,3,4,5,6,51],[0,1,2,3,4,5,10,20,21,29,55,92,149,177,182],[0]),([0,1,2,3,4,5,6,54],[0,1,2,3,4,5,10,21,29,146,149,183,185],[0]),([0,3,4,5,6,17,21],[1,8,48,56,81,93,121,144,190,191,192,193],[0]),([0,2,3,4,5,6,17,24],[1,4,56,57,59,93,121,136,144,153,155,192],[0]),([0,2,3,4,5,6,17,25],[1,4,48,56,57,59,93,121,136,158,160,161,192],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_6 = true := by decide +kernel
def v0Block8_7 : List NodeSpec := [([0,2,3,4,5,6,17,27],[1,3,4,56,57,59,81,83,91,93,121,168,173],[0]),([0,2,3,4,5,6,17,28],[1,3,4,56,57,59,83,91,93,121,144,174,175],[0]),([0,1,3,4,5,6,18,21],[0,1,6,7,8,9,10,62,134,146],[0]),([0,1,2,3,4,5,6,18,25],[1,2,5,29],[0]),([0,1,2,3,4,5,6,57],[0,1,2,3,4,5,10,29,60,61,136,149,188,195,196],[0]),([0,1,2,3,4,5,6,18,27],[1,5,10,91],[0]),([0,1,2,3,4,5,6,59],[0,1,2,3,4,5,10,29,61,91,94,136,149,197,198,199],[0]),([0,1,3,4,5,6,19,21],[0,1,6,7,8,9,10,20,55,64,92,134,187],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_7 = true := by decide +kernel
def v0Block8_8 : List NodeSpec := [([0,1,3,4,5,6,60],[0,1,5,52,64,89,97,136,149,201,202,203,204],[0]),([0,1,2,3,4,5,6,61],[0,1,2,3,4,5,10,29,65,66,136,149,187,188,205,206],[0]),([0,1,2,3,4,5,6,62],[0,1,2,3,4,5,10,20,29,65,91,92,97,136,149,207],[0]),([0,1,3,4,5,6,21,22],[0,1,6,7,8,9,10,52,89,134,209],[0]),([0,1,3,4,5,6,21,24],[0,1,6,8,9,10,18,20,68,121,146,210,211],[0]),([0,1,3,4,5,6,21,25],[0,1,6,8,9,10,18,20,48,52,186,187,212],[0]),([0,1,3,4,5,6,21,27],[0,1,6,7,8,9,10,18,20,81,89,92,189],[0]),([0,1,3,4,5,6,21,28],[0,1,6,7,8,9,10,18,20,121,146,213],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_8 = true := by decide +kernel
def v0Block8_9 : List NodeSpec := [([0,1,3,4,5,21,29],[0,8,48,71,81,100,121,134,144,214,215,216,217,218],[0]),([0,1,3,4,5,6,21,29],[0,1,6,8,9,10,20,48,71,81,100,121,134,144,214,215],[0]),([0,1,3,4,5,21,30],[8,20,48,75,81,92,105,134,141,144,187,219,220,221,222,223],[0]),([0,1,3,4,5,6,21,30],[0,1,6,8,9,10,20,55,75,92,105,134,141,187,219,220],[0]),([0,1,3,4,5,6,21],[0,1,6,8,10],[0]),([0,1,3,4,5,6,24,31],[0,1,10,20,52,67,68,69,92,121,149,154,155,210,211,226],[0]),([0,1,3,4,5,6,25,31],[0,1,10,20,21,52,67,68,69,149,159,160,161,186,212,226,227],[0]),([0,1,3,4,5,6,91],[21,228,229,230,231,232,233,234],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_9 = true := by decide +kernel
def v0Block8_10 : List NodeSpec := [([0,1,2,4,5,6,23,25],[2,4,16,20,29,48,158,159,238],[0]),([0,1,2,3,4,5,6,64],[0,1,3,5,10,21,29,48,72,73,74,161,239,240],[0]),([0,1,2,3,4,5,6,69],[0,1,3,5,10,20,21,29,76,77,92,121,241,242],[0]),([0,1,3,4,5,6,80],[0,20,21,144,146,155,210,211,243,244,245],[0]),([0,1,3,4,5,6,24,80],[0,29,52,121,146,155,210,211,243,244,245],[0]),([0,1,3,4,5,6,24,81],[0,1,10,21,29,52,68,121,149,154,155,210,211,246,247,248],[0]),([0,1,2,4,5,6,24,25],[0,2,16,20,29,121,186,211],[0]),([0,1,2,3,4,5,6,82],[0,1,2,3,4,5,10,20,21,29,74,121,146,153,154,249,250],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_10 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_10 = true := by decide +kernel
def v0Block8_11 : List NodeSpec := [([0,1,2,3,4,5,6,25,29],[2,4,29,48,187],[0]),([0,1,2,3,4,5,6,83],[0,1,2,3,4,5,10,21,29,74,158,159,187,251,252],[0]),([0,1,3,4,5,6,72],[10,21,98,172,253,254,255,256],[0]),([0,1,2,3,5,6,26,27],[4,10,16,20,81,83,85,92,168],[0]),([0,1,2,3,4,6,26,29],[4,10,20,72,81,83,86,100,121],[0]),([0,1,2,3,4,5,6,65],[0,1,2,3,5,21,29,72,81,83,92,100,121,260],[0]),([0,1,2,3,4,5,6,70],[0,1,2,3,5,20,21,29,76,83,105,261],[0]),([0,1,2,3,4,5,6,27,58],[1,5,91,263],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_11 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_11 = true := by decide +kernel
def v0Block8_12 : List NodeSpec := [([0,1,2,3,5,6,27,28],[0,10,16,20,121,189,213],[0]),([0,1,2,3,4,5,6,27,29],[4,10,81,83,92,121],[0]),([0,1,2,3,4,5,6,27,65],[4,83,89,92,121,189,260],[0]),([0,1,2,3,4,5,6,88],[0,1,2,3,4,5,10,21,29,83,92,168,264,265],[0]),([0,1,3,4,5,6,89],[0,10,20,21,144,146,175,213,267,268,269,270],[0]),([0,1,3,4,5,6,28,89],[0,10,20,121,146,175,213,267,268,269,270],[0]),([0,1,2,3,4,5,6,90],[0,1,2,3,4,5,10,20,21,29,83,121,174,271,272],[0]),([0,1,2,3,4,5,6,63],[0,1,2,3,4,5,10,21,29,72,73,74,121,273,274,275],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_12 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_12 = true := by decide +kernel
def v0Block8_13 : List NodeSpec := [([0,1,2,3,4,5,6,29,64],[2,29,48,71,73,144,161,187],[0]),([0,1,2,3,4,5,6,29,65],[10,71,81,83,92,100,121,144],[0]),([0,1,2,3,4,5,6,66],[0,1,2,3,4,5,10,21,29,72,83,100,121,276,277],[0]),([0,1,2,3,4,6,29,30],[0,4,20,55,71,75,92,141],[0]),([0,1,3,4,5,6,67],[0,21,52,75,89,105,219,278,279,280,281],[0]),([0,1,3,4,5,6,30,67],[0,20,55,75,92,105,141,187,219,278,279,280],[0]),([0,1,2,3,4,5,6,68],[0,1,2,3,4,5,10,21,29,76,77,161,187,282,283],[0]),([0,1,2,3,4,5,6,71],[0,1,2,3,4,5,10,20,21,29,76,83,92,105,284],[0])]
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
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5,6,7],[0,1,2,3,4,5,10,12,13,14],[0]),([1,2,3,4,5,6,8],[0,2,4,5,15,16,17],[0]),([1,2,3,4,5,6,9],[0,2,4,16,43,44,45,52],[0]),([1,2,3,4,5,6,10],[0,2,3,4,10,16,79],[0]),([0,1,2,3,4,5,6,10],[0,1,2,3,4,10,79],[0]),([1,2,3,4,5,6,11],[0,2,4,5,10,123],[0]),([0,1,2,3,4,5,6,12],[0,1,2,3,4,10,13,124,125],[0]),([0,1,2,3,4,5,6,13],[0,1,2,3,4,10,13,127,128],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Block9_1 : List NodeSpec := [([0,1,2,3,4,5,6,14],[0,1,2,4,5,10,16,53,131,132,133,136],[0]),([0,1,2,3,4,5,6,15],[0,1,2,3,4,5,10,16,91,136,137,138,139],[0]),([0,2,3,4,5,6,16],[1,4,5,46,49,50,80,141],[0]),([0,1,2,3,4,5,6,16],[0,1,2,4,5,10,46,49,50,80,146],[0]),([0,2,3,4,5,6,17],[1,4,56,57,59,93],[0]),([0,1,2,3,4,5,6,18],[0,1,2,3,4,5,10,60,61,62,94,136,146,194],[0]),([0,1,2,3,4,5,6,19],[0,1,2,3,4,5,10,20,64,65,66,92,97,136,187,200],[0]),([0,1,2,3,4,5,6,20],[0,1,2,4,10,21,68,141,208],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_1 = true := by decide +kernel
def v0Block9_2 : List NodeSpec := [([0,1,3,4,5,6,21],[0,1,6,8,10,18,21,48,52,81,89,144],[0]),([0,1,2,3,4,5,6,21],[0,1,2,4,6,8,10,21,52,141],[0]),([0,1,2,3,4,5,6,32],[0,1,2,4,10,21,52,141,224,225],[0]),([0,1,3,4,5,6,31],[0,1,10,68,141],[0]),([0,1,2,3,4,5,6,23],[0,1,2,4,5,10,16,29,48,136,141,161,228,229,230],[0]),([0,1,2,3,4,5,6,24],[0,1,2,4,5,10,16,20,21,29,52,121,146,153,154,155,210,211],[0]),([0,1,2,3,4,5,6,25],[0,1,2,4,5,10,16,21,29,52,158,159,160,186,187,212],[0]),([0,1,2,3,4,5,6,26],[0,1,2,4,5,10,16,81,83,98,99,136,172],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_2 = true := by decide +kernel
def v0Block9_3 : List NodeSpec := [([0,1,2,3,4,5,6,27],[0,1,2,3,4,5,10,13,16,92,168,173,189,262],[0]),([0,1,2,3,4,5,6,28],[0,1,2,3,4,5,10,13,16,20,121,146,174,175,213,266],[0]),([0,1,2,3,4,5,6,29],[0,1,2,4,5,10,71,72,73,100,121,136,141,214],[0]),([0,1,2,3,4,5,6,30],[0,1,2,4,5,10,20,75,76,77,92,105,136,141,187,219],[0])]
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
def v0Block10_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,4,10,16,141],[0])]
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
lemma v0Bound : Lower v0R v0G 11 := lower_of_forestBT (essPairs := [(VAR 0,50,51),(VAR 1,49,51),(VAR 2,72,76),(VAR 3,48,56),(VAR 4,35,51),(VAR 5,19,51),(VAR 6,12,76)]) (by decide +kernel) v0Bucket10Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fn (x : Fin 7 → Bool) := (340194032981721073571562775241388195840 : Nat).testBit (tableIndex x)
def sample (r : Row) (i : Fin 7) := r.val.testBit i.val
def witness : Circuit := ⟨[⟨.and,[0,4]⟩, ⟨.or,[1,6]⟩, ⟨.and,[7,8]⟩, ⟨.and,[4,5]⟩, ⟨.and,[2,6]⟩, ⟨.or,[3,9]⟩, ⟨.or,[10,11]⟩, ⟨.and,[12,13]⟩, ⟨.and,[1,5]⟩, ⟨.and,[6,15]⟩, ⟨.or,[14,16]⟩],17⟩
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
end PEqualNP.Outside.V_meta_110654__k11_aux

theorem PEqualNP.Outside.V_meta_110654__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194032981721073571562775241388195840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194032981721073571562775241388195840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_110654__k11_aux.GraphWideHeader.upper,PEqualNP.Outside.V_meta_110654__k11_aux.GraphWideHeader.lower⟩
