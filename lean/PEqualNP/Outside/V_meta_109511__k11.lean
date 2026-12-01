import Mathlib
import PEqualNP.Defs
-- The generic lemmas below come from the merged file PEqualNP/Outside/V_meta_76609__k9.lean.
namespace PEqualNP.Outside.V_meta_109511__k11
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
def G_0 : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def R_0 : List Nat := varsOf 15
def pos_0 : List Nat := [6,3,3,9,6,3,9,6,9,6]
def neg_0 : List Nat := [4,1,2,12,2,10,0,12,1,10]
def fmask_0 : Nat := fullMask 10
def base_0 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x16e,0x102),(0xcccccccccccccccccccccccccccccccc,0x2b7,0x234),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x291,0x89),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x148,0x2a8)]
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
def nodes_0_3 : List NodeSpec := [([0,1,2,3],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_0_3 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_2 3 nodes_0_3 = true := by decide +kernel
def bk_0_3 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_3
set_option maxRecDepth 500000 in
lemma bk_0_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 3 xs.toFinset) bk_0_3 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_2_ok chk_0_3
set_option maxRecDepth 500000 in
lemma root_0_ok : forestRootCheck R_0 G_0 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,2,6),(VAR 3,1,9)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_0_in : bucketContainsBT bk_0_3 R_0 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_0 : Lower R_0 G_0 4 := lower_of_forestBT root_0_ok bk_0_3_ok root_0_in
def G_1 : Nat := 0xeaeae0e0eaeae0e0eaeae0e0eaeae0e0
def R_1 : List Nat := varsOf 23
lemma low_1_ok : carryOK [(3,4),(1,2)] R_1 G_1 R_0 G_0 = true := by decide +kernel
lemma low_1 : Lower R_1 G_1 4 := carry_of low_1_ok low_0
def G_2 : Nat := 0xeeeaece0eeeaece0eeeaece0eeeaece0
def R_2 : List Nat := varsOf 31
lemma low_2_ok : liftCheck 8 0 R_2 G_2 R_1 G_1 [(VAR 3,2,10)] = true := by decide +kernel
lemma low_2 : Lower R_2 G_2 5 := lift_of low_2_ok low_1
def G_3 : Nat := 0xfcccf0c0fcccf0c0fcccf0c0fcccf0c0
def R_3 : List Nat := varsOf 30
lemma low_3_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_3 G_3 R_0 G_0 = true := by decide +kernel
lemma low_3 : Lower R_3 G_3 4 := carry_of low_3_ok low_0
def G_4 : Nat := 0xa888a080a888a080a888a080a888a080
def R_4 : List Nat := varsOf 31
lemma low_4_ok : liftCheck 0 1 R_4 G_4 R_3 G_3 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_4 : Lower R_4 G_4 5 := lift_of low_4_ok low_3
def G_5 : Nat := 0xfaaaf0a0faaaf0a0faaaf0a0faaaf0a0
def R_5 : List Nat := varsOf 29
lemma low_5_ok : carryOK [(3,4),(2,3),(1,2)] R_5 G_5 R_0 G_0 = true := by decide +kernel
lemma low_5 : Lower R_5 G_5 4 := carry_of low_5_ok low_0
def G_6 : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def R_6 : List Nat := varsOf 31
lemma low_6_ok : liftCheck 0 2 R_6 G_6 R_5 G_5 [(VAR 1,5,7)] = true := by decide +kernel
lemma low_6 : Lower R_6 G_6 5 := lift_of low_6_ok low_5
def G_7 : Nat := 0xeac8eac0eac8eac0eac8eac0eac8eac0
def R_7 : List Nat := varsOf 31
lemma low_7_ok : liftCheck 0 16 R_7 G_7 R_0 G_0 [(VAR 4,3,19)] = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 5 := lift_of low_7_ok low_0
def G_8 : Nat := 0xfafafaf0fafaaa00fafafaf0fafaaa00
def R_8 : List Nat := varsOf 61
lemma low_8_ok : carryOK [(4,5),(3,5),(2,4),(1,2)] R_8 G_8 R_2 G_2 = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 5 := carry_of low_8_ok low_2
def G_9 : Nat := 0xc8c8c0c0c8c80000c8c8c0c0c8c80000
def R_9 : List Nat := varsOf 55
lemma low_9_ok : carryOK [(4,5),(3,4),(2,4),(1,2),(0,1)] R_9 G_9 R_4 G_4 = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 5 := carry_of low_9_ok low_4
def G_10 : Nat := 0xeac8aa00eac8aa00eac8aa00eac8aa00
def R_10 : List Nat := varsOf 31
lemma low_10_ok : carryOK [(3,4),(2,4)] R_10 G_10 R_6 G_6 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 5 := carry_of low_10_ok low_6
def G_11 : Nat := 0xeac8eac0eac8aa00eac8eac0eac8aa00
def R_11 : List Nat := varsOf 63
def pos_11 : List Nat := [9,22,9,19,11,22,9,39,13,19,9,19,9,39,9,22,38,38,19,41,9,11,30,9,13,30,30,25,46,41,51]
def neg_11 : List Nat := [8,20,10,17,10,18,12,35,12,18,1,3,17,7,33,6,6,36,35,40,3,3,28,5,5,26,14,17,14,33,35]
def fmask_11 : Nat := fullMask 31
def base_11 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x69bc7fdd,0x69b47c88),(0xcccccccccccccccccccccccccccccccc,0x5667aaba,0x5635aab4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1743a1a2,0x15c3a142),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x3ff85555,0x16480155),(0xffff0000ffff0000ffff0000ffff0000,0x4e448a2a,0xa40122a),(0xffffffff00000000ffffffff00000000,0x700b2080,0x600e4080)]
def steps_11 : List (Nat × Nat × Nat) := [(2,0,3)]
def W_11 : BT Decor := buildWiresBT 3 base_11 steps_11
def autosL_11 : List (List (Nat × Nat)) := [[]]
def autos_11 : BT (List (Nat × Nat)) := btOfList 1 autosL_11
def slicesL_11 : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 8 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,5)]
def slices_11 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_11
def ps_11 : List PoolSpec := [(0,[]),(2,[]),(3,[]),(1,[])]
def P_11 : BT (Option BoundPool) := buildPoolsBT 2 W_11 R_11 slices_11 ps_11
set_option maxRecDepth 500000 in
lemma gp_11 : goodPairs G_11 pos_11 neg_11 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_11_ok : ∀ x ∈ base_11, faithful pos_11 neg_11 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_11_ok : btAll (fun x => faithful pos_11 neg_11 x ∧ x.1 < 2^128) W_11 := buildWiresBT_faithful base_11_ok
set_option maxRecDepth 500000 in
lemma autos_11_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_11 = G_11) autos_11 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_11_0_ok : sliceDirectCheck 0 2 0 R_11 G_11 R_8 G_8 = true := by decide +kernel
lemma sl_11_0 : Slice R_11 G_11 (subcubeFast 0 2) 5 := slice_fast_direct sl_11_0_ok low_8
lemma sl_11_1_ok : sliceDirectCheck 8 0 0 R_11 G_11 R_9 G_9 = true := by decide +kernel
lemma sl_11_1 : Slice R_11 G_11 (subcubeFast 8 0) 5 := slice_fast_direct sl_11_1_ok low_9
lemma sl_11_2_ok : sliceDirectCheck 32 0 0 R_11 G_11 R_10 G_10 = true := by decide +kernel
lemma sl_11_2 : Slice R_11 G_11 (subcubeFast 32 0) 5 := slice_fast_direct sl_11_2_ok low_10
lemma sl_11_3_ok : sliceDirectCheck 0 32 0 R_11 G_11 R_7 G_7 = true := by decide +kernel
lemma sl_11_3 : Slice R_11 G_11 (subcubeFast 0 32) 5 := slice_fast_direct sl_11_3_ok low_7
set_option maxRecDepth 500000 in
lemma slices_11_ok : btAll (fun o => ∀ p, o = some p → Slice R_11 G_11 p.1 p.2) slices_11 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_11 G_11 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_11_0) (forall_cons (fun _ h => by cases h; exact sl_11_1) (forall_cons (fun _ h => by cases h; exact sl_11_2) (forall_cons (fun _ h => by cases h; exact sl_11_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_11_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_11 G_11 c) P_11 := buildPoolsBT_sound slices_11_ok
def bk_11_init : BT (List (List Nat)) := BT.empty
lemma bk_11_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 (0 - 1) xs.toFinset) bk_11_init := trivial
def nodes_11_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_0 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_init 0 nodes_11_0 = true := by decide +kernel
def bk_11_0 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_0
set_option maxRecDepth 500000 in
lemma bk_11_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 0 xs.toFinset) bk_11_0 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_init_ok chk_11_0
def nodes_11_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_1 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_0 1 nodes_11_1 = true := by decide +kernel
def bk_11_1 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_1
set_option maxRecDepth 500000 in
lemma bk_11_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 1 xs.toFinset) bk_11_1 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_0_ok chk_11_1
def nodes_11_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_2 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_1 2 nodes_11_2 = true := by decide +kernel
def bk_11_2 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_2
set_option maxRecDepth 500000 in
lemma bk_11_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 2 xs.toFinset) bk_11_2 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_1_ok chk_11_2
def nodes_11_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_3 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_2 3 nodes_11_3 = true := by decide +kernel
def bk_11_3 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_3
set_option maxRecDepth 500000 in
lemma bk_11_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 3 xs.toFinset) bk_11_3 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_2_ok chk_11_3
def nodes_11_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_4 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_3 4 nodes_11_4 = true := by decide +kernel
def bk_11_4 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_4
set_option maxRecDepth 500000 in
lemma bk_11_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 4 xs.toFinset) bk_11_4 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_3_ok chk_11_4
def nodes_11_5 : List NodeSpec := [([6,0,1,2,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_5 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_4 5 nodes_11_5 = true := by decide +kernel
def bk_11_5 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_5
set_option maxRecDepth 500000 in
lemma bk_11_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 5 xs.toFinset) bk_11_5 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_4_ok chk_11_5
def nodes_11_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_11_6 : checkNodesBT W_11 G_11 fmask_11 P_11 autos_11 bk_11_5 6 nodes_11_6 = true := by decide +kernel
def bk_11_6 : BT (List (List Nat)) := buildBucketsBT W_11 nodes_11_6
set_option maxRecDepth 500000 in
lemma bk_11_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_11 6 xs.toFinset) bk_11_6 :=
  buildBucketsBT_sound (by decide) gp_11 W_11_ok P_11_ok autos_11_ok bk_11_5_ok chk_11_6
set_option maxRecDepth 500000 in
lemma root_11_ok : forestRootCheck R_11 G_11 [(VAR 0,8,9),(VAR 1,17,19),(VAR 2,18,22),(VAR 3,1,9),(VAR 4,3,19),(VAR 5,6,38)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_11_in : bucketContainsBT bk_11_6 R_11 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_11 : Lower R_11 G_11 7 := lower_of_forestBT root_11_ok bk_11_6_ok root_11_in
def G_12 : Nat := 0xccc0c0c0cc00c000ccc0c0c0cc00c000
def R_12 : List Nat := varsOf 62
lemma low_12_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_12 G_12 R_4 G_4 = true := by decide +kernel
lemma low_12 : Lower R_12 G_12 5 := carry_of low_12_ok low_4
def G_13 : Nat := 0x88808080880080008880808088008000
def R_13 : List Nat := varsOf 63
lemma low_13_ok : liftCheck 0 1 R_13 G_13 R_12 G_12 [(VAR 0,14,15)] = true := by decide +kernel
lemma low_13 : Lower R_13 G_13 6 := lift_of low_13_ok low_12
def G_14 : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def R_14 : List Nat := varsOf 15
lemma low_14_ok : carryOK [(1,2)] R_14 G_14 R_0 G_0 = true := by decide +kernel
lemma low_14 : Lower R_14 G_14 4 := carry_of low_14_ok low_0
def G_15 : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def R_15 : List Nat := varsOf 31
lemma low_15_ok : liftCheck 16 0 R_15 G_15 R_14 G_14 [(VAR 4,10,26)] = true := by decide +kernel
lemma low_15 : Lower R_15 G_15 5 := lift_of low_15_ok low_14
def G_16 : Nat := 0xeac8e0c0eac8e0c0eac8e0c0eac8e0c0
def R_16 : List Nat := varsOf 31
lemma low_16_ok : liftCheck 0 8 R_16 G_16 R_1 G_1 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_16 : Lower R_16 G_16 5 := lift_of low_16_ok low_1
def G_17 : Nat := 0xffccf0c0ffc0f0c0ffccf0c0ffc0f0c0
def R_17 : List Nat := varsOf 62
lemma low_17_ok : carryOK [(4,5),(3,4),(2,3),(1,4),(0,2)] R_17 G_17 R_15 G_15 = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 5 := carry_of low_17_ok low_15
def G_18 : Nat := 0xeac8eac8eac0eac0eac8eac8eac0eac0
def R_18 : List Nat := varsOf 47
lemma low_18_ok : carryOK [(4,5)] R_18 G_18 R_7 G_7 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 5 := carry_of low_18_ok low_7
def G_19 : Nat := 0xeac0e0c0eac0e0c0eac0e0c0eac0e0c0
def R_19 : List Nat := varsOf 31
lemma low_19_ok : carryOK [(3,4),(2,3),(1,2),(0,2)] R_19 G_19 R_6 G_6 = true := by decide +kernel
lemma low_19 : Lower R_19 G_19 5 := carry_of low_19_ok low_6
def G_20 : Nat := 0xeac8e0c0eac0e0c0eac8e0c0eac0e0c0
def R_20 : List Nat := varsOf 63
def pos_20 : List Nat := [6,13,6,7,27,6,7,51,13,25,51,13,51,6,27,14,27,6,22,51,6,13,38,51,45]
def neg_20 : List Nat := [4,12,5,5,26,2,3,50,5,9,19,9,49,12,19,12,11,18,18,3,34,37,34,35,37]
def fmask_20 : Nat := fullMask 25
def base_20 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1a95fda,0x1a95f4c),(0xcccccccccccccccccccccccccccccccc,0xdff4fd,0xdf44f0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x176a96f,0x120a10f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x121cb12,0x1aa12),(0xffff0000ffff0000ffff0000ffff0000,0x8d5690,0x65490),(0xffffffff00000000ffffffff00000000,0x1c81480,0x1f01080)]
def steps_20 : List (Nat × Nat × Nat) := [(3,2,4)]
def W_20 : BT Decor := buildWiresBT 3 base_20 steps_20
def autosL_20 : List (List (Nat × Nat)) := [[]]
def autos_20 : BT (List (Nat × Nat)) := btOfList 1 autosL_20
def slicesL_20 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 16,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,5)]
def slices_20 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_20
def ps_20 : List PoolSpec := [(0,[]),(2,[]),(3,[]),(1,[])]
def P_20 : BT (Option BoundPool) := buildPoolsBT 2 W_20 R_20 slices_20 ps_20
set_option maxRecDepth 500000 in
lemma gp_20 : goodPairs G_20 pos_20 neg_20 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_20_ok : ∀ x ∈ base_20, faithful pos_20 neg_20 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_20_ok : btAll (fun x => faithful pos_20 neg_20 x ∧ x.1 < 2^128) W_20 := buildWiresBT_faithful base_20_ok
set_option maxRecDepth 500000 in
lemma autos_20_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_20 = G_20) autos_20 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_20_0_ok : sliceDirectCheck 0 1 0 R_20 G_20 R_17 G_17 = true := by decide +kernel
lemma sl_20_0 : Slice R_20 G_20 (subcubeFast 0 1) 5 := slice_fast_direct sl_20_0_ok low_17
lemma sl_20_1_ok : sliceDirectCheck 0 16 0 R_20 G_20 R_18 G_18 = true := by decide +kernel
lemma sl_20_1 : Slice R_20 G_20 (subcubeFast 0 16) 5 := slice_fast_direct sl_20_1_ok low_18
lemma sl_20_2_ok : sliceDirectCheck 32 0 0 R_20 G_20 R_19 G_19 = true := by decide +kernel
lemma sl_20_2 : Slice R_20 G_20 (subcubeFast 32 0) 5 := slice_fast_direct sl_20_2_ok low_19
lemma sl_20_3_ok : sliceDirectCheck 0 32 0 R_20 G_20 R_16 G_16 = true := by decide +kernel
lemma sl_20_3 : Slice R_20 G_20 (subcubeFast 0 32) 5 := slice_fast_direct sl_20_3_ok low_16
set_option maxRecDepth 500000 in
lemma slices_20_ok : btAll (fun o => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) slices_20 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_20_0) (forall_cons (fun _ h => by cases h; exact sl_20_1) (forall_cons (fun _ h => by cases h; exact sl_20_2) (forall_cons (fun _ h => by cases h; exact sl_20_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_20_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_20 G_20 c) P_20 := buildPoolsBT_sound slices_20_ok
def bk_20_init : BT (List (List Nat)) := BT.empty
lemma bk_20_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 (0 - 1) xs.toFinset) bk_20_init := trivial
def nodes_20_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_0 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_init 0 nodes_20_0 = true := by decide +kernel
def bk_20_0 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_0
set_option maxRecDepth 500000 in
lemma bk_20_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 0 xs.toFinset) bk_20_0 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_init_ok chk_20_0
def nodes_20_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_1 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_0 1 nodes_20_1 = true := by decide +kernel
def bk_20_1 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_1
set_option maxRecDepth 500000 in
lemma bk_20_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 1 xs.toFinset) bk_20_1 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_0_ok chk_20_1
def nodes_20_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_2 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_1 2 nodes_20_2 = true := by decide +kernel
def bk_20_2 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_2
set_option maxRecDepth 500000 in
lemma bk_20_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 2 xs.toFinset) bk_20_2 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_1_ok chk_20_2
def nodes_20_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_3 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_2 3 nodes_20_3 = true := by decide +kernel
def bk_20_3 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_3
set_option maxRecDepth 500000 in
lemma bk_20_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 3 xs.toFinset) bk_20_3 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_2_ok chk_20_3
def nodes_20_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_4 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_3 4 nodes_20_4 = true := by decide +kernel
def bk_20_4 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_4
set_option maxRecDepth 500000 in
lemma bk_20_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 4 xs.toFinset) bk_20_4 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_3_ok chk_20_4
def nodes_20_5 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_5 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_4 5 nodes_20_5 = true := by decide +kernel
def bk_20_5 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_5
set_option maxRecDepth 500000 in
lemma bk_20_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 5 xs.toFinset) bk_20_5 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_4_ok chk_20_5
def nodes_20_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_6 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_5 6 nodes_20_6 = true := by decide +kernel
def bk_20_6 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_6
set_option maxRecDepth 500000 in
lemma bk_20_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 6 xs.toFinset) bk_20_6 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_5_ok chk_20_6
set_option maxRecDepth 500000 in
lemma root_20_ok : forestRootCheck R_20 G_20 [(VAR 0,12,13),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,5,13),(VAR 4,9,25),(VAR 5,19,51)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_20_in : bucketContainsBT bk_20_6 R_20 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_20 : Lower R_20 G_20 7 := lower_of_forestBT root_20_ok bk_20_6_ok root_20_in
def G_21 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def R_21 : List Nat := varsOf 7
def pos_21 : List Nat := [5,6,3,3,6,5]
def neg_21 : List Nat := [4,4,1,2,2,1]
def fmask_21 : Nat := fullMask 6
def base_21 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2d,0x24),(0xcccccccccccccccccccccccccccccccc,0x1e,0x18),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33,0x3)]
def steps_21 : List (Nat × Nat × Nat) := []
def W_21 : BT Decor := buildWiresBT 2 base_21 steps_21
def autosL_21 : List (List (Nat × Nat)) := []
def autos_21 : BT (List (Nat × Nat)) := btOfList 1 autosL_21
def slicesL_21 : List (Option (Nat × Nat)) := []
def slices_21 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_21
def ps_21 : List PoolSpec := []
def P_21 : BT (Option BoundPool) := buildPoolsBT 1 W_21 R_21 slices_21 ps_21
set_option maxRecDepth 500000 in
lemma gp_21 : goodPairs G_21 pos_21 neg_21 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_21_ok : ∀ x ∈ base_21, faithful pos_21 neg_21 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_21_ok : btAll (fun x => faithful pos_21 neg_21 x ∧ x.1 < 2^128) W_21 := buildWiresBT_faithful base_21_ok
set_option maxRecDepth 500000 in
lemma autos_21_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_21 = G_21) autos_21 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_21_ok : btAll (fun o => ∀ p, o = some p → Slice R_21 G_21 p.1 p.2) slices_21 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_21 G_21 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_21_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_21 G_21 c) P_21 := buildPoolsBT_sound slices_21_ok
def bk_21_init : BT (List (List Nat)) := BT.empty
lemma bk_21_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_21 (0 - 1) xs.toFinset) bk_21_init := trivial
def nodes_21_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_21_0 : checkNodesBT W_21 G_21 fmask_21 P_21 autos_21 bk_21_init 0 nodes_21_0 = true := by decide +kernel
def bk_21_0 : BT (List (List Nat)) := buildBucketsBT W_21 nodes_21_0
set_option maxRecDepth 500000 in
lemma bk_21_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_21 0 xs.toFinset) bk_21_0 :=
  buildBucketsBT_sound (by decide) gp_21 W_21_ok P_21_ok autos_21_ok bk_21_init_ok chk_21_0
def nodes_21_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_21_1 : checkNodesBT W_21 G_21 fmask_21 P_21 autos_21 bk_21_0 1 nodes_21_1 = true := by decide +kernel
def bk_21_1 : BT (List (List Nat)) := buildBucketsBT W_21 nodes_21_1
set_option maxRecDepth 500000 in
lemma bk_21_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_21 1 xs.toFinset) bk_21_1 :=
  buildBucketsBT_sound (by decide) gp_21 W_21_ok P_21_ok autos_21_ok bk_21_0_ok chk_21_1
def nodes_21_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_21_2 : checkNodesBT W_21 G_21 fmask_21 P_21 autos_21 bk_21_1 2 nodes_21_2 = true := by decide +kernel
def bk_21_2 : BT (List (List Nat)) := buildBucketsBT W_21 nodes_21_2
set_option maxRecDepth 500000 in
lemma bk_21_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_21 2 xs.toFinset) bk_21_2 :=
  buildBucketsBT_sound (by decide) gp_21 W_21_ok P_21_ok autos_21_ok bk_21_1_ok chk_21_2
def nodes_21_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_21_3 : checkNodesBT W_21 G_21 fmask_21 P_21 autos_21 bk_21_2 3 nodes_21_3 = true := by decide +kernel
def bk_21_3 : BT (List (List Nat)) := buildBucketsBT W_21 nodes_21_3
set_option maxRecDepth 500000 in
lemma bk_21_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_21 3 xs.toFinset) bk_21_3 :=
  buildBucketsBT_sound (by decide) gp_21 W_21_ok P_21_ok autos_21_ok bk_21_2_ok chk_21_3
set_option maxRecDepth 500000 in
lemma root_21_ok : forestRootCheck R_21 G_21 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_21_in : bucketContainsBT bk_21_3 R_21 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_21 : Lower R_21 G_21 4 := lower_of_forestBT root_21_ok bk_21_3_ok root_21_in
def G_22 : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def R_22 : List Nat := varsOf 15
lemma low_22_ok : liftCheck 0 8 R_22 G_22 R_21 G_21 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_22 : Lower R_22 G_22 5 := lift_of low_22_ok low_21
def G_23 : Nat := 0xe8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8
def R_23 : List Nat := varsOf 23
lemma low_23_ok : carryOK [(3,4),(0,1)] R_23 G_23 R_22 G_22 = true := by decide +kernel
lemma low_23 : Lower R_23 G_23 5 := carry_of low_23_ok low_22
def G_24 : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def R_24 : List Nat := varsOf 31
lemma low_24_ok : liftCheck 8 0 R_24 G_24 R_23 G_23 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_24 : Lower R_24 G_24 6 := lift_of low_24_ok low_23
def G_25 : Nat := 0xeecceeccee88ee00eecceeccee88ee00
def R_25 : List Nat := varsOf 59
lemma low_25_ok : carryOK [(3,5),(2,3),(1,3),(0,1)] R_25 G_25 R_24 G_24 = true := by decide +kernel
lemma low_25 : Lower R_25 G_25 6 := carry_of low_25_ok low_24
def G_26 : Nat := 0xeac8e0c0ea88e000eac8e0c0ea88e000
def R_26 : List Nat := varsOf 63
lemma low_26_ok : liftCheck 0 4 R_26 G_26 R_25 G_25 [(VAR 2,9,13)] = true := by decide +kernel
lemma low_26 : Lower R_26 G_26 7 := lift_of low_26_ok low_25
def G_27 : Nat := 0xffccf000ffccf000ffccf000ffccf000
def R_27 : List Nat := varsOf 30
lemma low_27_ok : carryOK [(3,4),(2,4),(1,4),(0,3)] R_27 G_27 R_0 G_0 = true := by decide +kernel
lemma low_27 : Lower R_27 G_27 4 := carry_of low_27_ok low_0
def G_28 : Nat := 0xfafaf000fafaf000fafaf000fafaf000
def R_28 : List Nat := varsOf 29
lemma low_28_ok : carryOK [(1,4),(0,2)] R_28 G_28 R_0 G_0 = true := by decide +kernel
lemma low_28 : Lower R_28 G_28 4 := carry_of low_28_ok low_0
def G_29 : Nat := 0xeeccee00eeccee00eeccee00eeccee00
def R_29 : List Nat := varsOf 27
lemma low_29_ok : carryOK [(3,4),(2,3),(1,3),(0,1)] R_29 G_29 R_0 G_0 = true := by decide +kernel
lemma low_29 : Lower R_29 G_29 4 := carry_of low_29_ok low_0
def G_30 : Nat := 0xeac8e000eac8e000eac8e000eac8e000
def R_30 : List Nat := varsOf 31
def pos_30 : List Nat := [13,14,19,19,13,15,13,15,22,19,22,14,14,22,22,13,25,14,25]
def neg_30 : List Nat := [12,12,18,17,9,11,5,7,6,3,21,10,6,4,18,21,9,7,17]
def fmask_30 : Nat := fullMask 19
def base_30 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x582fd,0x786f8),(0xcccccccccccccccccccccccccccccccc,0x27fae,0x25ba4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2fdf3,0x2b5c3),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x798f3,0x10833),(0xffff0000ffff0000ffff0000ffff0000,0x5670c,0x4c40c)]
def steps_30 : List (Nat × Nat × Nat) := [(0,0,1),(0,0,3),(3,6,1)]
def W_30 : BT Decor := buildWiresBT 3 base_30 steps_30
def autosL_30 : List (List (Nat × Nat)) := [[],[(3,4),(1,2)],[(2,3),(0,1)],[(3,4),(2,3),(1,3),(0,1)],[(1,4),(0,2)],[(3,4),(2,4),(1,4),(0,3)]]
def autos_30 : BT (List (Nat × Nat)) := btOfList 3 autosL_30
def slicesL_30 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4),some (subcubeFast 0 16,4)]
def slices_30 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_30
def ps_30 : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def P_30 : BT (Option BoundPool) := buildPoolsBT 3 W_30 R_30 slices_30 ps_30
set_option maxRecDepth 500000 in
lemma gp_30 : goodPairs G_30 pos_30 neg_30 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_30_ok : ∀ x ∈ base_30, faithful pos_30 neg_30 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_30_ok : btAll (fun x => faithful pos_30 neg_30 x ∧ x.1 < 2^128) W_30 := buildWiresBT_faithful base_30_ok
set_option maxRecDepth 500000 in
lemma autos_30_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_30 = G_30) autos_30 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_30_0_ok : sliceDirectCheck 0 1 0 R_30 G_30 R_27 G_27 = true := by decide +kernel
lemma sl_30_0 : Slice R_30 G_30 (subcubeFast 0 1) 4 := slice_fast_direct sl_30_0_ok low_27
lemma sl_30_1_ok : sliceDirectCheck 0 2 0 R_30 G_30 R_28 G_28 = true := by decide +kernel
lemma sl_30_1 : Slice R_30 G_30 (subcubeFast 0 2) 4 := slice_fast_direct sl_30_1_ok low_28
lemma sl_30_2_ok : sliceDirectCheck 0 4 0 R_30 G_30 R_29 G_29 = true := by decide +kernel
lemma sl_30_2 : Slice R_30 G_30 (subcubeFast 0 4) 4 := slice_fast_direct sl_30_2_ok low_29
lemma sl_30_3_ok : sliceDirectCheck 0 8 0 R_30 G_30 R_1 G_1 = true := by decide +kernel
lemma sl_30_3 : Slice R_30 G_30 (subcubeFast 0 8) 4 := slice_fast_direct sl_30_3_ok low_1
lemma sl_30_4_ok : sliceDirectCheck 0 16 0 R_30 G_30 R_0 G_0 = true := by decide +kernel
lemma sl_30_4 : Slice R_30 G_30 (subcubeFast 0 16) 4 := slice_fast_direct sl_30_4_ok low_0
set_option maxRecDepth 500000 in
lemma slices_30_ok : btAll (fun o => ∀ p, o = some p → Slice R_30 G_30 p.1 p.2) slices_30 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_30 G_30 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_30_0) (forall_cons (fun _ h => by cases h; exact sl_30_1) (forall_cons (fun _ h => by cases h; exact sl_30_2) (forall_cons (fun _ h => by cases h; exact sl_30_3) (forall_cons (fun _ h => by cases h; exact sl_30_4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 500000 in
lemma P_30_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_30 G_30 c) P_30 := buildPoolsBT_sound slices_30_ok
def bk_30_init : BT (List (List Nat)) := BT.empty
lemma bk_30_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 (0 - 1) xs.toFinset) bk_30_init := trivial
def nodes_30_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_0 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_init 0 nodes_30_0 = true := by decide +kernel
def bk_30_0 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_0
set_option maxRecDepth 500000 in
lemma bk_30_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 0 xs.toFinset) bk_30_0 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_init_ok chk_30_0
def nodes_30_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_1 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_0 1 nodes_30_1 = true := by decide +kernel
def bk_30_1 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_1
set_option maxRecDepth 500000 in
lemma bk_30_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 1 xs.toFinset) bk_30_1 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_0_ok chk_30_1
def nodes_30_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_2 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_1 2 nodes_30_2 = true := by decide +kernel
def bk_30_2 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_2
set_option maxRecDepth 500000 in
lemma bk_30_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 2 xs.toFinset) bk_30_2 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_1_ok chk_30_2
def nodes_30_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_3 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_2 3 nodes_30_3 = true := by decide +kernel
def bk_30_3 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_3
set_option maxRecDepth 500000 in
lemma bk_30_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 3 xs.toFinset) bk_30_3 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_2_ok chk_30_3
def nodes_30_4 : List NodeSpec := [([7,0,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_4 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_3 4 nodes_30_4 = true := by decide +kernel
def bk_30_4 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_4
set_option maxRecDepth 500000 in
lemma bk_30_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 4 xs.toFinset) bk_30_4 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_3_ok chk_30_4
def nodes_30_5 : List NodeSpec := [([5,0,1,2,3,4],[],[]),([6,0,1,2,3,4],[0],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_5 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_4 5 nodes_30_5 = true := by decide +kernel
def bk_30_5 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_5
set_option maxRecDepth 500000 in
lemma bk_30_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 5 xs.toFinset) bk_30_5 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_4_ok chk_30_5
def nodes_30_6 : List NodeSpec := [([0,1,2,3,4],[1,0,2,3,4],[0,1,2,3,4,5])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_30_6 : checkNodesBT W_30 G_30 fmask_30 P_30 autos_30 bk_30_5 6 nodes_30_6 = true := by decide +kernel
def bk_30_6 : BT (List (List Nat)) := buildBucketsBT W_30 nodes_30_6
set_option maxRecDepth 500000 in
lemma bk_30_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_30 6 xs.toFinset) bk_30_6 :=
  buildBucketsBT_sound (by decide) gp_30 W_30_ok P_30_ok autos_30_ok bk_30_5_ok chk_30_6
set_option maxRecDepth 500000 in
lemma root_30_ok : forestRootCheck R_30 G_30 [(VAR 0,12,13),(VAR 1,12,14),(VAR 2,9,13),(VAR 3,5,13),(VAR 4,3,19)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_30_in : bucketContainsBT bk_30_6 R_30 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_30 : Lower R_30 G_30 7 := lower_of_forestBT root_30_ok bk_30_6_ok root_30_in
def G_31 : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def R_31 : List Nat := varsOf 15
def pos_31 : List Nat := [5,14,3,3,5,9,14,9,3,5,14,14,3,7]
def neg_31 : List Nat := [4,12,2,1,1,8,6,1,6,6,8,10,0,6]
def fmask_31 : Nat := fullMask 14
def base_31 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x33bd,0x98),(0xcccccccccccccccccccccccccccccccc,0x3d4e,0x2b44),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2e53,0x2343),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xce2,0xc22)]
def steps_31 : List (Nat × Nat × Nat) := [(0,0,1),(1,4,2),(3,4,2),(1,0,1),(0,7,2),(2,7,2),(2,0,1),(3,0,1),(0,1,2),(1,1,2),(2,1,2),(1,14,3),(3,14,3)]
def W_31 : BT Decor := buildWiresBT 5 base_31 steps_31
def autosL_31 : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(2,3),(1,2)],[(1,3)],[(2,3),(1,3)]]
def autos_31 : BT (List (Nat × Nat)) := btOfList 3 autosL_31
def slicesL_31 : List (Option (Nat × Nat)) := []
def slices_31 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_31
def ps_31 : List PoolSpec := []
def P_31 : BT (Option BoundPool) := buildPoolsBT 1 W_31 R_31 slices_31 ps_31
set_option maxRecDepth 500000 in
lemma gp_31 : goodPairs G_31 pos_31 neg_31 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_31_ok : ∀ x ∈ base_31, faithful pos_31 neg_31 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_31_ok : btAll (fun x => faithful pos_31 neg_31 x ∧ x.1 < 2^128) W_31 := buildWiresBT_faithful base_31_ok
set_option maxRecDepth 500000 in
lemma autos_31_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_31 = G_31) autos_31 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_31_ok : btAll (fun o => ∀ p, o = some p → Slice R_31 G_31 p.1 p.2) slices_31 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_31 G_31 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_31_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_31 G_31 c) P_31 := buildPoolsBT_sound slices_31_ok
def bk_31_init : BT (List (List Nat)) := BT.empty
lemma bk_31_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 (0 - 1) xs.toFinset) bk_31_init := trivial
def nodes_31_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_0 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_init 0 nodes_31_0 = true := by decide +kernel
def bk_31_0 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_0
set_option maxRecDepth 500000 in
lemma bk_31_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 0 xs.toFinset) bk_31_0 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_init_ok chk_31_0
def nodes_31_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_1 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_0 1 nodes_31_1 = true := by decide +kernel
def bk_31_1 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_1
set_option maxRecDepth 500000 in
lemma bk_31_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 1 xs.toFinset) bk_31_1 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_0_ok chk_31_1
def nodes_31_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_2 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_1 2 nodes_31_2 = true := by decide +kernel
def bk_31_2 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_2
set_option maxRecDepth 500000 in
lemma bk_31_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 2 xs.toFinset) bk_31_2 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_1_ok chk_31_2
def nodes_31_3 : List NodeSpec := [([5,0,1,3],[],[]),([6,0,1,3],[],[]),([8,0,1,3],[],[]),([9,0,1,3],[],[]),([13,12,0,3],[],[]),([15,0,1,2],[],[]),([16,0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_3 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_2 3 nodes_31_3 = true := by decide +kernel
def bk_31_3 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_3
set_option maxRecDepth 500000 in
lemma bk_31_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 3 xs.toFinset) bk_31_3 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_2_ok chk_31_3
def nodes_31_4 : List NodeSpec := [([4,0,1,2,3],[],[0,1]),([7,0,1,2,3],[],[0,1]),([10,0,1,2,3],[],[]),([11,0,1,2,3],[],[]),([12,0,1,2,3],[],[0]),([13,0,1,2,3],[],[0]),([14,0,1,2,3],[],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_4 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_3 4 nodes_31_4 = true := by decide +kernel
def bk_31_4 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_4
set_option maxRecDepth 500000 in
lemma bk_31_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 4 xs.toFinset) bk_31_4 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_3_ok chk_31_4
def nodes_31_5 : List NodeSpec := [([0,1,2,3],[],[0,2,4,1,5,3])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_31_5 : checkNodesBT W_31 G_31 fmask_31 P_31 autos_31 bk_31_4 5 nodes_31_5 = true := by decide +kernel
def bk_31_5 : BT (List (List Nat)) := buildBucketsBT W_31 nodes_31_5
set_option maxRecDepth 500000 in
lemma bk_31_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_31 5 xs.toFinset) bk_31_5 :=
  buildBucketsBT_sound (by decide) gp_31 W_31_ok P_31_ok autos_31_ok bk_31_4_ok chk_31_5
set_option maxRecDepth 500000 in
lemma root_31_ok : forestRootCheck R_31 G_31 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5),(VAR 3,1,9)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_31_in : bucketContainsBT bk_31_5 R_31 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_31 : Lower R_31 G_31 6 := lower_of_forestBT root_31_ok bk_31_5_ok root_31_in
def G_32 : Nat := 0xeaa8e8a8eaa8e8a8eaa8e8a8eaa8e8a8
def R_32 : List Nat := varsOf 31
lemma low_32_ok : liftCheck 0 16 R_32 G_32 R_31 G_31 [(VAR 4,9,25)] = true := by decide +kernel
lemma low_32 : Lower R_32 G_32 7 := lift_of low_32_ok low_31
def G_33 : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def R_33 : List Nat := varsOf 15
lemma low_33_ok : liftCheck 8 0 R_33 G_33 R_21 G_21 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_33 : Lower R_33 G_33 5 := lift_of low_33_ok low_21
def G_34 : Nat := 0xe8a8c800e8a8c800e8a8c800e8a8c800
def R_34 : List Nat := varsOf 31
lemma low_34_ok : liftCheck 0 8 R_34 G_34 R_23 G_23 [(VAR 3,3,11)] = true := by decide +kernel
lemma low_34 : Lower R_34 G_34 6 := lift_of low_34_ok low_23
def G_35 : Nat := 0xeaa8c888eaa8c888eaa8c888eaa8c888
def R_35 : List Nat := varsOf 31
lemma low_35_ok : liftCheck 0 16 R_35 G_35 R_31 G_31 [(VAR 4,5,21)] = true := by decide +kernel
lemma low_35 : Lower R_35 G_35 7 := lift_of low_35_ok low_31
def G_36 : Nat := 0xfffcccccfff0c0c0fffcccccfff0c0c0
def R_36 : List Nat := varsOf 62
lemma low_36_ok : carryOK [(4,5),(1,4),(0,1)] R_36 G_36 R_2 G_2 = true := by decide +kernel
lemma low_36 : Lower R_36 G_36 5 := carry_of low_36_ok low_2
def G_37 : Nat := 0xfaaafaaafaa0f0a0faaafaaafaa0f0a0
def R_37 : List Nat := varsOf 61
lemma low_37_ok : carryOK [(3,5),(2,3),(1,2)] R_37 G_37 R_24 G_24 = true := by decide +kernel
lemma low_37 : Lower R_37 G_37 6 := carry_of low_37_ok low_24
def G_38 : Nat := 0xeeaacc88eeaacc88eeaacc88eeaacc88
def R_38 : List Nat := varsOf 27
lemma low_38_ok : carryOK [(3,4),(2,3)] R_38 G_38 R_0 G_0 = true := by decide +kernel
lemma low_38 : Lower R_38 G_38 4 := carry_of low_38_ok low_0
def G_39 : Nat := 0xa8a88888a0a08080a8a88888a0a08080
def R_39 : List Nat := varsOf 55
lemma low_39_ok : carryOK [(4,5),(3,4)] R_39 G_39 R_4 G_4 = true := by decide +kernel
lemma low_39 : Lower R_39 G_39 5 := carry_of low_39_ok low_4
def G_40 : Nat := 0xeaeac8c8eaeac0c0eaeac8c8eaeac0c0
def R_40 : List Nat := varsOf 55
lemma low_40_ok : carryOK [(4,5),(3,4)] R_40 G_40 R_7 G_7 = true := by decide +kernel
lemma low_40 : Lower R_40 G_40 5 := carry_of low_40_ok low_7
def G_41 : Nat := 0xfcfcccccf0f0c0c0fcfcccccf0f0c0c0
def R_41 : List Nat := varsOf 54
lemma low_41_ok : carryOK [(3,5),(2,4),(1,2),(0,1)] R_41 G_41 R_0 G_0 = true := by decide +kernel
lemma low_41 : Lower R_41 G_41 4 := carry_of low_41_ok low_0
def G_42 : Nat := 0xc888c888c080c080c888c888c080c080
def R_42 : List Nat := varsOf 47
lemma low_42_ok : carryOK [(4,5),(0,1)] R_42 G_42 R_4 G_4 = true := by decide +kernel
lemma low_42 : Lower R_42 G_42 5 := carry_of low_42_ok low_4
def G_43 : Nat := 0xeaa8eaa8eaa0eaa0eaa8eaa8eaa0eaa0
def R_43 : List Nat := varsOf 47
lemma low_43_ok : carryOK [(4,5),(2,3),(1,2)] R_43 G_43 R_32 G_32 = true := by decide +kernel
lemma low_43 : Lower R_43 G_43 7 := carry_of low_43_ok low_32
def G_44 : Nat := 0xfaaafaaaf0a0f0a0faaafaaaf0a0f0a0
def R_44 : List Nat := varsOf 45
lemma low_44_ok : carryOK [(3,5),(2,3),(1,2)] R_44 G_44 R_0 G_0 = true := by decide +kernel
lemma low_44 : Lower R_44 G_44 4 := carry_of low_44_ok low_0
def G_45 : Nat := 0xfaaafaaafaa0faa0faaafaaafaa0faa0
def R_45 : List Nat := varsOf 45
lemma low_45_ok : carryOK [(3,5),(2,3),(1,2)] R_45 G_45 R_33 G_33 = true := by decide +kernel
lemma low_45 : Lower R_45 G_45 5 := carry_of low_45_ok low_33
def G_46 : Nat := 0xeaa0c080eaa0c080eaa0c080eaa0c080
def R_46 : List Nat := varsOf 31
lemma low_46_ok : carryOK [(2,3),(1,2)] R_46 G_46 R_34 G_34 = true := by decide +kernel
lemma low_46 : Lower R_46 G_46 6 := carry_of low_46_ok low_34
def G_47 : Nat := 0xfff0c0c0fff0c0c0fff0c0c0fff0c0c0
def R_47 : List Nat := varsOf 30
lemma low_47_ok : carryOK [(3,4),(2,3),(1,4),(0,2)] R_47 G_47 R_0 G_0 = true := by decide +kernel
lemma low_47 : Lower R_47 G_47 4 := carry_of low_47_ok low_0
def G_48 : Nat := 0xfaa0f0a0faa0f0a0faa0f0a0faa0f0a0
def R_48 : List Nat := varsOf 29
lemma low_48_ok : carryOK [(3,4),(2,3),(1,2),(0,2)] R_48 G_48 R_22 G_22 = true := by decide +kernel
lemma low_48 : Lower R_48 G_48 5 := carry_of low_48_ok low_22
def G_49 : Nat := 0xeaeac8c8eaeac8c8eaeac8c8eaeac8c8
def R_49 : List Nat := varsOf 23
lemma low_49_ok : carryOK [(3,4)] R_49 G_49 R_0 G_0 = true := by decide +kernel
lemma low_49 : Lower R_49 G_49 4 := carry_of low_49_ok low_0
def G_50 : Nat := 0xeaa0eaa0eaa0eaa0eaa0eaa0eaa0eaa0
def R_50 : List Nat := varsOf 15
lemma low_50_ok : carryOK [(2,3),(1,2)] R_50 G_50 R_22 G_22 = true := by decide +kernel
lemma low_50 : Lower R_50 G_50 5 := carry_of low_50_ok low_22
def G_51 : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0
def R_51 : List Nat := varsOf 13
lemma low_51_ok : carryOK [(2,3),(1,2)] R_51 G_51 R_21 G_21 = true := by decide +kernel
lemma low_51 : Lower R_51 G_51 4 := carry_of low_51_ok low_21
def G_52 : Nat := 0xeaa8c888eaa0c080eaa8c888eaa0c080
def R_52 : List Nat := varsOf 63
def pos_52 : List Nat := [14,21,7,7,14,7,14,21,35,14,21,21,35,21,25,14,35,14,14,21,35,25,27,27,25,51,53,43,21,14,21,46,46,43,46,53,21,30,53,51,7,23,15,15,39,7,35,14,30,14,35,15,53,29,7,39,43,30,30,57,15,14,7,21,21,7,14,57,43,51,27,27,7,51,14,30,29,35,51,57]
def neg_52 : List Nat := [12,20,6,5,10,3,6,5,3,13,16,28,34,17,17,28,1,42,38,37,33,9,19,11,24,19,36,42,6,44,49,44,42,11,38,52,19,28,37,49,4,6,12,13,5,11,6,26,26,11,5,11,49,28,2,6,9,6,22,49,6,2,19,1,13,1,4,41,41,0,10,26,13,18,58,58,13,42,34,24]
def fmask_52 : Nat := fullMask 80
def base_52 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf3fbd9fc7fda5ff97dae,0x111bc91e38d242f963a8),(0xcccccccccccccccccccccccccccccccc,0x6ff677cfffa7aad7937d,0x6ec076cbe2171ac61174),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1d07f6fbbf7df40eaeff,0x110516a45f6cb40c8acf),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x9cdc3f2b8c27a9e6c251,0xbdd9012bac23a9a28a11),(0xffff0000ffff0000ffff0000ffff0000,0xdae98e3102f857e86c82,0x8e804c3180b84340ec02),(0xffffffff00000000ffffffff00000000,0xe238099450cf8e111100,0x6c18081000cdec1e1000)]
def steps_52 : List (Nat × Nat × Nat) := [(0,0,1),(0,6,2),(3,6,2),(0,0,4),(0,1,2),(3,0,1),(3,11,2),(3,11,4),(0,0,2),(3,14,1),(1,14,3),(0,0,5),(1,17,2),(0,18,1),(0,1,5),(2,1,2),(3,2,5),(3,14,5),(3,14,3),(1,20,14),(1,22,14),(1,0,2),(0,27,1),(0,27,3),(2,27,3),(0,27,4),(2,0,2),(3,32,1),(3,0,2),(3,34,1),(3,34,4),(0,0,3),(3,37,1),(3,37,2),(2,1,3),(2,2,3),(1,41,37),(1,0,3),(0,43,1),(0,43,2),(2,43,2),(0,43,4),(2,0,3),(3,0,3),(3,49,1),(3,49,2),(3,49,4),(1,2,3),(0,53,4),(1,9,2),(2,55,3),(3,9,2),(1,9,3),(1,10,9),(1,40,9),(1,20,2),(0,61,0),(2,53,9),(3,19,4),(1,41,17),(3,10,0),(3,10,4),(3,67,0),(3,20,0),(3,21,0),(0,1,3),(3,71,2),(3,40,0),(3,40,2),(3,40,4),(3,75,0),(3,2,3),(0,2,3),(1,78,20),(1,41,20),(3,78,1),(0,53,0),(0,53,1),(3,54,0),(3,41,0),(3,41,1),(1,22,41),(3,77,1),(3,22,0)]
def W_52 : BT Decor := buildWiresBT 7 base_52 steps_52
def autosL_52 : List (List (Nat × Nat)) := [[]]
def autos_52 : BT (List (Nat × Nat)) := btOfList 1 autosL_52
def slicesL_52 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 2,6),some (subcubeFast 0 4,4),some (subcubeFast 8 0,5),some (subcubeFast 0 8,5),some (subcubeFast 8 1,4),some (subcubeFast 16 0,5),some (subcubeFast 0 16,7),some (subcubeFast 16 2,4),some (subcubeFast 0 18,5),some (subcubeFast 32 0,6),some (subcubeFast 0 32,7),some (subcubeFast 32 1,4),some (subcubeFast 32 2,5),some (subcubeFast 32 4,4),some (subcubeFast 0 36,4),some (subcubeFast 0 40,4),some (subcubeFast 32 16,5),some (subcubeFast 0 48,6),some (subcubeFast 32 18,4)]
def slices_52 : BT (Option (Nat × Nat)) := btOfList 5 slicesL_52
def ps_52 : List PoolSpec := [(4,[]),(3,[]),(7,[]),(6,[]),(11,[]),(10,[]),(11,[(0,0,1),(3,6,2)]),(8,[]),(19,[]),(18,[(0,0,1)]),(0,[]),(5,[]),(12,[]),(18,[]),(13,[]),(1,[]),(14,[]),(11,[(0,0,1)]),(9,[]),(18,[(3,0,1)]),(11,[(3,0,1)]),(16,[]),(7,[(0,0,2),(1,14,3)]),(11,[(0,0,2),(3,14,3)]),(2,[]),(11,[(0,0,2)]),(7,[(0,0,2)]),(15,[]),(7,[(2,0,2)]),(18,[(3,0,2)]),(11,[(3,0,2)]),(11,[(0,0,3),(3,37,2)]),(11,[(0,0,3)]),(18,[(3,0,3)]),(11,[(3,0,3)]),(7,[(3,0,3)]),(17,[]),(18,[(0,1,2)]),(11,[(0,1,2)]),(11,[(0,1,3)]),(11,[(0,2,3)]),(7,[(0,2,3)]),(7,[(1,2,3)]),(7,[(2,2,3)])]
def P_52 : BT (Option BoundPool) := buildPoolsBT 6 W_52 R_52 slices_52 ps_52
set_option maxRecDepth 500000 in
lemma gp_52 : goodPairs G_52 pos_52 neg_52 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_52_ok : ∀ x ∈ base_52, faithful pos_52 neg_52 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_52_ok : btAll (fun x => faithful pos_52 neg_52 x ∧ x.1 < 2^128) W_52 := buildWiresBT_faithful base_52_ok
set_option maxRecDepth 500000 in
lemma autos_52_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_52 = G_52) autos_52 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_52_0_ok : sliceDirectCheck 0 1 0 R_52 G_52 R_36 G_36 = true := by decide +kernel
lemma sl_52_0 : Slice R_52 G_52 (subcubeFast 0 1) 5 := slice_fast_direct sl_52_0_ok low_36
lemma sl_52_1_ok : sliceDirectCheck 0 2 0 R_52 G_52 R_37 G_37 = true := by decide +kernel
lemma sl_52_1 : Slice R_52 G_52 (subcubeFast 0 2) 6 := slice_fast_direct sl_52_1_ok low_37
lemma sl_52_2_ok : sliceDirectCheck 0 4 32 R_52 G_52 R_38 G_38 = true := by decide +kernel
lemma sl_52_2 : Slice R_52 G_52 (subcubeFast 0 4) 4 := slice_fast_direct sl_52_2_ok low_38
lemma sl_52_3_ok : sliceDirectCheck 8 0 0 R_52 G_52 R_39 G_39 = true := by decide +kernel
lemma sl_52_3 : Slice R_52 G_52 (subcubeFast 8 0) 5 := slice_fast_direct sl_52_3_ok low_39
lemma sl_52_4_ok : sliceDirectCheck 0 8 0 R_52 G_52 R_40 G_40 = true := by decide +kernel
lemma sl_52_4 : Slice R_52 G_52 (subcubeFast 0 8) 5 := slice_fast_direct sl_52_4_ok low_40
lemma sl_52_5_ok : sliceDirectCheck 8 1 0 R_52 G_52 R_41 G_41 = true := by decide +kernel
lemma sl_52_5 : Slice R_52 G_52 (subcubeFast 8 1) 4 := slice_fast_direct sl_52_5_ok low_41
lemma sl_52_6_ok : sliceDirectCheck 16 0 0 R_52 G_52 R_42 G_42 = true := by decide +kernel
lemma sl_52_6 : Slice R_52 G_52 (subcubeFast 16 0) 5 := slice_fast_direct sl_52_6_ok low_42
lemma sl_52_7_ok : sliceDirectCheck 0 16 0 R_52 G_52 R_43 G_43 = true := by decide +kernel
lemma sl_52_7 : Slice R_52 G_52 (subcubeFast 0 16) 7 := slice_fast_direct sl_52_7_ok low_43
lemma sl_52_8_ok : sliceDirectCheck 16 2 0 R_52 G_52 R_44 G_44 = true := by decide +kernel
lemma sl_52_8 : Slice R_52 G_52 (subcubeFast 16 2) 4 := slice_fast_direct sl_52_8_ok low_44
lemma sl_52_9_ok : sliceDirectCheck 0 18 0 R_52 G_52 R_45 G_45 = true := by decide +kernel
lemma sl_52_9 : Slice R_52 G_52 (subcubeFast 0 18) 5 := slice_fast_direct sl_52_9_ok low_45
lemma sl_52_10_ok : sliceDirectCheck 32 0 0 R_52 G_52 R_46 G_46 = true := by decide +kernel
lemma sl_52_10 : Slice R_52 G_52 (subcubeFast 32 0) 6 := slice_fast_direct sl_52_10_ok low_46
lemma sl_52_11_ok : sliceDirectCheck 0 32 0 R_52 G_52 R_35 G_35 = true := by decide +kernel
lemma sl_52_11 : Slice R_52 G_52 (subcubeFast 0 32) 7 := slice_fast_direct sl_52_11_ok low_35
lemma sl_52_12_ok : sliceDirectCheck 32 1 0 R_52 G_52 R_47 G_47 = true := by decide +kernel
lemma sl_52_12 : Slice R_52 G_52 (subcubeFast 32 1) 4 := slice_fast_direct sl_52_12_ok low_47
lemma sl_52_13_ok : sliceDirectCheck 32 2 0 R_52 G_52 R_48 G_48 = true := by decide +kernel
lemma sl_52_13 : Slice R_52 G_52 (subcubeFast 32 2) 5 := slice_fast_direct sl_52_13_ok low_48
lemma sl_52_14_ok : sliceDirectCheck 32 4 0 R_52 G_52 R_38 G_38 = true := by decide +kernel
lemma sl_52_14 : Slice R_52 G_52 (subcubeFast 32 4) 4 := slice_fast_direct sl_52_14_ok low_38
lemma sl_52_15_ok : sliceDirectCheck 0 36 0 R_52 G_52 R_38 G_38 = true := by decide +kernel
lemma sl_52_15 : Slice R_52 G_52 (subcubeFast 0 36) 4 := slice_fast_direct sl_52_15_ok low_38
lemma sl_52_16_ok : sliceDirectCheck 0 40 0 R_52 G_52 R_49 G_49 = true := by decide +kernel
lemma sl_52_16 : Slice R_52 G_52 (subcubeFast 0 40) 4 := slice_fast_direct sl_52_16_ok low_49
lemma sl_52_17_ok : sliceDirectCheck 32 16 0 R_52 G_52 R_50 G_50 = true := by decide +kernel
lemma sl_52_17 : Slice R_52 G_52 (subcubeFast 32 16) 5 := slice_fast_direct sl_52_17_ok low_50
lemma sl_52_18_ok : sliceDirectCheck 0 48 0 R_52 G_52 R_31 G_31 = true := by decide +kernel
lemma sl_52_18 : Slice R_52 G_52 (subcubeFast 0 48) 6 := slice_fast_direct sl_52_18_ok low_31
lemma sl_52_19_ok : sliceDirectCheck 32 18 0 R_52 G_52 R_51 G_51 = true := by decide +kernel
lemma sl_52_19 : Slice R_52 G_52 (subcubeFast 32 18) 4 := slice_fast_direct sl_52_19_ok low_51
set_option maxRecDepth 500000 in
lemma slices_52_ok : btAll (fun o => ∀ p, o = some p → Slice R_52 G_52 p.1 p.2) slices_52 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_52 G_52 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_52_0) (forall_cons (fun _ h => by cases h; exact sl_52_1) (forall_cons (fun _ h => by cases h; exact sl_52_2) (forall_cons (fun _ h => by cases h; exact sl_52_3) (forall_cons (fun _ h => by cases h; exact sl_52_4) (forall_cons (fun _ h => by cases h; exact sl_52_5) (forall_cons (fun _ h => by cases h; exact sl_52_6) (forall_cons (fun _ h => by cases h; exact sl_52_7) (forall_cons (fun _ h => by cases h; exact sl_52_8) (forall_cons (fun _ h => by cases h; exact sl_52_9) (forall_cons (fun _ h => by cases h; exact sl_52_10) (forall_cons (fun _ h => by cases h; exact sl_52_11) (forall_cons (fun _ h => by cases h; exact sl_52_12) (forall_cons (fun _ h => by cases h; exact sl_52_13) (forall_cons (fun _ h => by cases h; exact sl_52_14) (forall_cons (fun _ h => by cases h; exact sl_52_15) (forall_cons (fun _ h => by cases h; exact sl_52_16) (forall_cons (fun _ h => by cases h; exact sl_52_17) (forall_cons (fun _ h => by cases h; exact sl_52_18) (forall_cons (fun _ h => by cases h; exact sl_52_19) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_52_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_52 G_52 c) P_52 := buildPoolsBT_sound slices_52_ok
def bk_52_init : BT (List (List Nat)) := BT.empty
lemma bk_52_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 (0 - 1) xs.toFinset) bk_52_init := trivial
def nodes_52_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_0 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_init 0 nodes_52_0 = true := by decide +kernel
def bk_52_0 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_0
set_option maxRecDepth 500000 in
lemma bk_52_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 0 xs.toFinset) bk_52_0 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_init_ok chk_52_0
def nodes_52_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_1 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_0 1 nodes_52_1 = true := by decide +kernel
def bk_52_1 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_1
set_option maxRecDepth 500000 in
lemma bk_52_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 1 xs.toFinset) bk_52_1 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_0_ok chk_52_1
def nodes_52_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_2 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_1 2 nodes_52_2 = true := by decide +kernel
def bk_52_2 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_2
set_option maxRecDepth 500000 in
lemma bk_52_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 2 xs.toFinset) bk_52_2 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_1_ok chk_52_2
def nodes_52_3 : List NodeSpec := [([19,16,0,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_3 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_2 3 nodes_52_3 = true := by decide +kernel
def bk_52_3 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_3
set_option maxRecDepth 500000 in
lemma bk_52_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 3 xs.toFinset) bk_52_3 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_2_ok chk_52_3
def nodes_52_4 : List NodeSpec := [([17,9,16,1,2],[],[]),([18,16,0,1,4],[],[0]),([20,10,16,0,4],[],[]),([19,14,0,3,4],[],[0]),([19,9,0,2,3],[],[]),([20,59,0,2,3],[],[]),([62,9,1,2,3],[],[]),([64,19,0,2,3],[],[]),([41,19,0,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_4 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_3 4 nodes_52_4 = true := by decide +kernel
def bk_52_4 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_4
set_option maxRecDepth 500000 in
lemma bk_52_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 4 xs.toFinset) bk_52_4 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_3_ok chk_52_4
def nodes_52_5 : List NodeSpec := [([10,9,6,2,3,5],[],[]),([9,16,0,1,2,5],[],[0]),([17,16,0,1,2,4],[],[0]),([10,16,0,1,4,5],[],[0]),([21,16,0,1,4,5],[],[]),([20,16,0,1,2,4],[],[0]),([22,16,0,1,2,4],[],[]),([23,16,0,1,2,4],[],[]),([20,24,0,1,2,4],[],[]),([22,24,0,1,2,4],[],[]),([23,24,0,1,2,4],[],[]),([17,9,14,1,2,3],[13],[0]),([18,14,0,1,3,4],[],[0]),([20,10,14,0,3,4],[],[0]),([25,0,1,2,3,4],[],[]),([26,0,1,2,3,4],[],[]),([42,0,1,2,4,5],[],[]),([54,49,0,1,2,5],[],[]),([56,9,0,1,2,5],[],[]),([18,9,0,1,2,3],[13],[0]),([59,0,1,2,3,5],[],[0]),([20,10,9,0,2,3],[13],[0]),([60,0,1,2,3,5],[],[]),([61,9,0,1,2,3],[13],[0]),([63,0,1,2,3,5],[],[]),([19,0,2,3,4],[24,8,14],[0]),([41,18,0,1,3,4],[],[0]),([65,0,1,2,3,4],[],[]),([68,0,1,2,3,5],[],[]),([20,67,10,0,2,3],[37],[]),([69,10,0,2,3,4],[],[]),([41,20,10,0,3,4],[],[]),([76,0,1,2,3,5],[],[]),([62,0,1,2,3,4],[24],[0]),([78,61,0,1,3,4],[],[]),([79,0,1,2,3,4],[],[]),([80,0,1,2,3,4],[],[]),([84,0,1,2,3,5],[],[]),([87,0,1,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_5 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_4 5 nodes_52_5 = true := by decide +kernel
def bk_52_5 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_5
set_option maxRecDepth 500000 in
lemma bk_52_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 5 xs.toFinset) bk_52_5 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_4_ok chk_52_5
def nodes_52_6 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4,5],[]),([8,0,1,2,3,4,5],[4,5,6],[]),([9,6,1,2,3,5],[7,2,8,9,10,11],[0]),([9,6,0,1,2,3,5],[12,13,8,9],[]),([10,6,0,2,3,4,5],[10,14],[0]),([12,0,1,2,3,4,5],[0,1,4,5],[]),([13,0,1,2,3,5],[10,7,19,12],[]),([9,11,1,2,3,5],[7,10,19,12],[]),([15,0,1,2,3,4,5],[5,4],[]),([16,0,1,2,4,5],[0,21,22],[0]),([16,14,0,1,2,4,5],[1,21],[0]),([24,0,1,2,4,5],[11,23],[0]),([24,14,0,1,2,4,5],[0,23],[0]),([23,14,0,1,2,3,4],[4],[0]),([9,14,0,1,2,3,5],[11,13,12],[0]),([17,14,0,1,2,3,4],[4,24,11],[0]),([10,14,0,1,3,4,5],[10],[0]),([21,14,0,1,3,4,5],[],[0]),([20,14,0,1,2,3,4],[5],[0]),([22,14,0,1,2,3,4],[],[0]),([28,0,2,3,4,5],[12,27],[]),([28,0,1,2,3,4,5],[5,4,12,27],[]),([29,0,1,2,4,5],[10,12,27],[]),([30,0,1,2,4,5],[10,12,27],[]),([31,0,1,2,3,5],[10,7,24],[]),([14,0,1,2,3,4,5],[0,1,4,5],[]),([33,0,1,2,3,4,5],[2,3,4,5,16],[]),([9,32,0,1,2,3,5],[12,13],[]),([10,32,0,1,3,4,5],[16],[]),([35,0,1,2,3,4,5],[5,4],[]),([36,0,1,2,3,5],[10,7,29,12],[]),([38,0,1,2,3,4,5],[2,3],[]),([39,0,1,2,3,4,5],[4,5,31],[]),([40,37,0,1,2,4,5],[],[]),([20,37,0,1,2,3,4],[],[]),([41,37,0,1,2,4,5],[],[0]),([22,37,0,1,2,3,4],[],[]),([44,0,2,3,4,5],[12,21,11],[]),([44,0,1,2,3,4,5],[5,4,12,21],[]),([45,0,1,3,4,5],[11,0,21,12],[]),([45,0,1,2,3,4,5],[0,4,5,11,21,12],[]),([46,0,1,3,4,5],[10,24,12,27],[]),([47,0,1,2,3,5],[10,7,21,12],[]),([20,48,0,1,2,3,4],[],[]),([22,48,0,1,2,3,4],[],[]),([50,0,1,2,3,4,5],[5,4],[]),([51,0,1,2,3,4,5],[1,4,5],[]),([52,0,1,2,3,5],[10,7,33,12],[]),([53,49,0,1,2,4,5],[],[0]),([55,9,0,1,2,3,5],[11],[0]),([57,9,0,1,2,3,5],[13,12],[]),([58,9,0,1,2,3,5],[],[]),([17,9,0,1,2,3],[12,8,11],[0]),([10,9,0,1,2,3,5],[3,13,12],[0]),([21,9,0,1,2,3,5],[12,13],[]),([40,9,0,1,2,3,5],[3],[0]),([20,9,0,1,2,3],[12,7],[0]),([53,9,0,1,2,3,5],[3],[0]),([41,9,0,1,2,3,5],[13,12],[]),([22,9,0,1,2,3],[12,8,13],[]),([18,0,1,2,3,4],[24,4,14,36],[0]),([41,17,0,1,2,3,4],[5],[0]),([66,0,1,2,3,4,5],[3,2,5,4],[]),([67,0,1,2,3,5],[8,37,3],[0]),([67,10,0,1,2,3,5],[2,37,8],[0]),([20,10,0,2,3,4],[14,18,4,24,16,38],[0]),([53,10,0,1,3,4,5],[7,16],[]),([41,10,0,1,3,4,5],[15],[0]),([70,0,1,2,3,4,5],[4,5],[]),([41,21,0,1,3,4,5],[],[]),([72,0,1,2,3,4,5],[15,4,5],[]),([53,71,0,1,2,4,5],[7],[]),([73,0,1,2,3,4,5],[3,2],[]),([74,0,1,2,3,4,5],[15,4,5,21],[]),([75,0,1,2,3,5],[8,3,21],[0]),([77,40,0,1,2,4,5],[],[]),([69,0,1,2,3,4],[12,5,4,24,14],[0]),([61,0,1,2,3,4],[24,4,12,36,14],[0]),([78,20,0,1,2,3,4],[5],[0]),([41,20,0,1,2,3,4],[5],[0]),([81,0,1,2,3,4,5],[5,4],[]),([22,78,0,1,2,3,4],[21],[]),([82,0,1,2,3,4,5],[0,3,2,16],[]),([83,0,1,2,3,4,5],[16],[]),([54,0,1,2,3,5],[16,3,0,27,7],[0]),([85,0,1,2,3,4,5],[5,4],[]),([86,0,1,2,3,4,5],[5,4],[]),([22,41,0,1,2,3,4],[],[0]),([88,0,1,2,3,4,5],[2,3,16],[]),([89,0,1,2,3,4],[24,14,12],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_6 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_5 6 nodes_52_6 = true := by decide +kernel
def bk_52_6 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_6
set_option maxRecDepth 500000 in
lemma bk_52_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 6 xs.toFinset) bk_52_6 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_5_ok chk_52_6
def nodes_52_7 : List NodeSpec := [([6,0,1,2,3,4,5],[15,14,16,17,10,1,0,3,2,7,5,4,18,11],[0]),([11,0,1,2,3,4,5],[10,15,16,2,4,0,1,3,5,7,20,12],[0]),([14,0,1,2,3,4,5],[16,10,25,4,15,1,0,3,2,11,5,26],[0]),([27,0,1,2,3,4,5],[10,16,15,2,1,0,3,5,4,27],[0]),([32,0,1,2,3,4,5],[16,27,15,0,1,2,3,5,4,10,28,11],[0]),([34,0,1,2,3,4,5],[10,2,4,5,12,30,15,0,1,3,16],[0]),([37,0,1,2,3,4,5],[1,11,16,32,0,15,2,3,4,10],[0]),([43,0,1,2,3,4,5],[10,0,15,16,2,4,12,21,11,3,5],[0]),([48,0,1,2,3,4,5],[11,0,1,21,15],[0]),([49,0,1,2,3,4,5],[10,1,16,2,4,12,34,15,3,5,35],[0]),([9,0,1,2,3,5],[11,13,7,3,2],[0]),([17,0,1,2,3,4],[5,14,36,10,16,11,4],[0]),([10,0,1,2,3,4,5],[16,15,18,2,4,38,14,10,1,0,3,5],[0]),([21,0,1,2,3,4,5],[16,15,18,10,0,1,2,3,5,4,27],[0]),([71,0,1,2,3,4,5],[1,11,15,16,10,2,3,4,39,14,7],[0]),([40,0,1,2,3,4,5],[0,15,16,2,18,14,21,10,3,4],[0]),([20,0,1,2,3,4],[5,15,12,16,18,7],[0]),([78,0,1,2,3,4,5],[1,11,4,5,40,10,15,0,2,3,16,41],[0]),([53,0,1,2,3,4,5],[0,16,10,2,27,15,1,3,5,4,42],[0]),([41,0,1,2,3,4,5],[0,21,4,5,43,10,15,1,2,3,16],[0]),([77,0,1,2,3,4,5],[1,11,16,10,15,0,2,3,4,5,27],[0]),([22,0,1,2,3,4],[5,14,36,24,12,4],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_7 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_6 7 nodes_52_7 = true := by decide +kernel
def bk_52_7 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_7
set_option maxRecDepth 500000 in
lemma bk_52_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 7 xs.toFinset) bk_52_7 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_6_ok chk_52_7
def nodes_52_8 : List NodeSpec := [([0,1,2,3,4,5],[2,15,4,5],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_52_8 : checkNodesBT W_52 G_52 fmask_52 P_52 autos_52 bk_52_7 8 nodes_52_8 = true := by decide +kernel
def bk_52_8 : BT (List (List Nat)) := buildBucketsBT W_52 nodes_52_8
set_option maxRecDepth 500000 in
lemma bk_52_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_52 8 xs.toFinset) bk_52_8 :=
  buildBucketsBT_sound (by decide) gp_52 W_52_ok P_52_ok autos_52_ok bk_52_7_ok chk_52_8
set_option maxRecDepth 500000 in
lemma root_52_ok : forestRootCheck R_52 G_52 [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,6,14),(VAR 4,5,21),(VAR 5,3,35)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_52_in : bucketContainsBT bk_52_8 R_52 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_52 : Lower R_52 G_52 9 := lower_of_forestBT root_52_ok bk_52_8_ok root_52_in
def G_53 : Nat := 0xeaa8eaa8e8a8e8a8eaa8eaa8e8a8e8a8
def R_53 : List Nat := varsOf 47
lemma low_53_ok : carryOK [(4,5)] R_53 G_53 R_32 G_32 = true := by decide +kernel
lemma low_53 : Lower R_53 G_53 7 := carry_of low_53_ok low_32
def G_54 : Nat := 0xeaa8c888e8a8c888eaa8c888e8a8c888
def R_54 : List Nat := varsOf 63
lemma low_54_ok : liftCheck 0 16 R_54 G_54 R_53 G_53 [(VAR 4,5,21)] = true := by decide +kernel
lemma low_54 : Lower R_54 G_54 8 := lift_of low_54_ok low_53
def G_55 : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8
def R_55 : List Nat := varsOf 23
lemma low_55_ok : carryOK [(3,4)] R_55 G_55 R_33 G_33 = true := by decide +kernel
lemma low_55 : Lower R_55 G_55 5 := carry_of low_55_ok low_33
def G_56 : Nat := 0xeac8e8c8eac8e8c8eac8e8c8eac8e8c8
def R_56 : List Nat := varsOf 31
lemma low_56_ok : liftCheck 0 8 R_56 G_56 R_55 G_55 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_56 : Lower R_56 G_56 6 := lift_of low_56_ok low_55
def G_57 : Nat := 0xe8a8c888e8a8c888e8a8c888e8a8c888
def R_57 : List Nat := varsOf 31
lemma low_57_ok : liftCheck 0 8 R_57 G_57 R_23 G_23 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_57 : Lower R_57 G_57 6 := lift_of low_57_ok low_23
def G_58 : Nat := 0xfcfccc00f000c000fcfccc00f000c000
def R_58 : List Nat := varsOf 62
lemma low_58_ok : carryOK [(4,5),(3,5),(2,4),(1,2),(0,1)] R_58 G_58 R_30 G_30 = true := by decide +kernel
lemma low_58 : Lower R_58 G_58 7 := carry_of low_58_ok low_30
def G_59 : Nat := 0xfaaafa00f000f000faaafa00f000f000
def R_59 : List Nat := varsOf 61
lemma low_59_ok : carryOK [(4,5),(3,4),(2,5),(1,3),(0,3)] R_59 G_59 R_6 G_6 = true := by decide +kernel
lemma low_59 : Lower R_59 G_59 5 := carry_of low_59_ok low_6
def G_60 : Nat := 0xffffff00f000f000ffffff00f000f000
def R_60 : List Nat := varsOf 60
lemma low_60_ok : carryOK [(3,4),(2,4),(1,5),(0,3)] R_60 G_60 R_0 G_0 = true := by decide +kernel
lemma low_60 : Lower R_60 G_60 4 := carry_of low_60_ok low_0
def G_61 : Nat := 0xeeaacc00ee00cc00eeaacc00ee00cc00
def R_61 : List Nat := varsOf 59
lemma low_61_ok : carryOK [(4,5),(3,5),(2,4),(1,3),(0,3)] R_61 G_61 R_6 G_6 = true := by decide +kernel
lemma low_61 : Lower R_61 G_61 5 := carry_of low_61_ok low_6
def G_62 : Nat := 0xffffcc00ff00cc00ffffcc00ff00cc00
def R_62 : List Nat := varsOf 58
lemma low_62_ok : carryOK [(3,4),(2,5),(1,4),(0,3)] R_62 G_62 R_0 G_0 = true := by decide +kernel
lemma low_62 : Lower R_62 G_62 4 := carry_of low_62_ok low_0
def G_63 : Nat := 0xe8e8c8c8e0e0c0c0e8e8c8c8e0e0c0c0
def R_63 : List Nat := varsOf 55
lemma low_63_ok : carryOK [(4,5),(3,4),(1,2),(0,1)] R_63 G_63 R_57 G_57 = true := by decide +kernel
lemma low_63 : Lower R_63 G_63 6 := carry_of low_63_ok low_57
def G_64 : Nat := 0xe8a8e8a8e000e000e8a8e8a8e000e000
def R_64 : List Nat := varsOf 47
lemma low_64_ok : carryOK [(4,5),(1,2)] R_64 G_64 R_34 G_34 = true := by decide +kernel
lemma low_64 : Lower R_64 G_64 6 := carry_of low_64_ok low_34
def G_65 : Nat := 0xeeaaeeaaee00ee00eeaaeeaaee00ee00
def R_65 : List Nat := varsOf 43
lemma low_65_ok : carryOK [(3,5),(2,3),(1,3)] R_65 G_65 R_0 G_0 = true := by decide +kernel
lemma low_65 : Lower R_65 G_65 4 := carry_of low_65_ok low_0
def G_66 : Nat := 0xe8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0
def R_66 : List Nat := varsOf 39
lemma low_66_ok : carryOK [(3,5),(0,2)] R_66 G_66 R_22 G_22 = true := by decide +kernel
lemma low_66 : Lower R_66 G_66 5 := carry_of low_66_ok low_22
def G_67 : Nat := 0xfaaafa00faaafa00faaafa00faaafa00
def R_67 : List Nat := varsOf 29
lemma low_67_ok : carryOK [(3,4),(1,3)] R_67 G_67 R_0 G_0 = true := by decide +kernel
lemma low_67 : Lower R_67 G_67 4 := carry_of low_67_ok low_0
def G_68 : Nat := 0xe8a8c800e000c000e8a8c800e000c000
def R_68 : List Nat := varsOf 63
def pos_68 : List Nat := [14,29,14,15,43,14,15,14,51,15,29,43,29,43,55,29,14,43,14,29,29,43,53,51,51,53,30,30,30,55,55,43,14,46,53,46,46,14,51,29,43,14,14,53,30,43]
def neg_68 : List Nat := [12,28,13,13,42,10,11,6,50,7,13,11,25,41,54,21,28,35,42,45,27,57,21,35,49,49,28,26,22,39,23,45,44,44,52,42,38,8,57,23,39,4,26,37,12,9]
def fmask_68 : Nat := fullMask 46
def base_68 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x29c4e3faff5a,0x29c0e3fabe4c),(0xcccccccccccccccccccccccccccccccc,0x377bfda76bfd,0x59878964bf0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1ebf7e5dd6ef,0x1b97f449c68f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x37bb9c3fbeff,0x346b8c3d3c7f),(0xffff0000ffff0000ffff0000ffff0000,0x18c47fd8d502,0x4c45f71d102),(0xffffffff00000000ffffffff00000000,0x295ee3e26910,0x95fa3ae6110)]
def steps_68 : List (Nat × Nat × Nat) := [(0,1,2),(0,6,3),(3,7,0),(3,7,4),(3,6,3),(0,6,4),(3,6,4),(0,1,5),(3,1,5),(1,1,2),(0,15,0),(0,1,3),(0,2,3),(0,15,3),(0,15,4),(2,1,2),(3,21,3),(3,22,5),(3,21,5),(3,1,3),(3,17,2),(3,17,4),(3,25,2),(3,25,5),(0,1,4),(3,30,2),(0,2,4),(3,1,4),(3,33,2),(3,14,2),(3,14,3)]
def W_68 : BT Decor := buildWiresBT 6 base_68 steps_68
def autosL_68 : List (List (Nat × Nat)) := [[],[(4,5),(1,2)]]
def autos_68 : BT (List (Nat × Nat)) := btOfList 1 autosL_68
def slicesL_68 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 2,5),some (subcubeFast 0 3,4),some (subcubeFast 0 4,5),some (subcubeFast 0 5,4),some (subcubeFast 0 8,6),some (subcubeFast 0 16,6),some (subcubeFast 0 20,4),some (subcubeFast 0 24,5),some (subcubeFast 0 32,6),some (subcubeFast 0 34,4),some (subcubeFast 0 40,5),some (subcubeFast 0 48,5)]
def slices_68 : BT (Option (Nat × Nat)) := btOfList 4 slicesL_68
def ps_68 : List PoolSpec := [(0,[]),(6,[]),(9,[]),(3,[]),(0,[(0,1,2)]),(1,[]),(5,[]),(2,[]),(7,[]),(10,[]),(4,[]),(0,[(0,1,3),(3,17,4)]),(0,[(0,1,3)]),(8,[]),(11,[]),(0,[(0,1,4)]),(12,[]),(0,[(0,1,5)])]
def P_68 : BT (Option BoundPool) := buildPoolsBT 5 W_68 R_68 slices_68 ps_68
set_option maxRecDepth 500000 in
lemma gp_68 : goodPairs G_68 pos_68 neg_68 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_68_ok : ∀ x ∈ base_68, faithful pos_68 neg_68 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_68_ok : btAll (fun x => faithful pos_68 neg_68 x ∧ x.1 < 2^128) W_68 := buildWiresBT_faithful base_68_ok
set_option maxRecDepth 500000 in
lemma autos_68_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_68 = G_68) autos_68 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_68_0_ok : sliceDirectCheck 0 1 0 R_68 G_68 R_58 G_58 = true := by decide +kernel
lemma sl_68_0 : Slice R_68 G_68 (subcubeFast 0 1) 7 := slice_fast_direct sl_68_0_ok low_58
lemma sl_68_1_ok : sliceDirectCheck 0 2 0 R_68 G_68 R_59 G_59 = true := by decide +kernel
lemma sl_68_1 : Slice R_68 G_68 (subcubeFast 0 2) 5 := slice_fast_direct sl_68_1_ok low_59
lemma sl_68_2_ok : sliceDirectCheck 0 3 0 R_68 G_68 R_60 G_60 = true := by decide +kernel
lemma sl_68_2 : Slice R_68 G_68 (subcubeFast 0 3) 4 := slice_fast_direct sl_68_2_ok low_60
lemma sl_68_3_ok : sliceDirectCheck 0 4 0 R_68 G_68 R_61 G_61 = true := by decide +kernel
lemma sl_68_3 : Slice R_68 G_68 (subcubeFast 0 4) 5 := slice_fast_direct sl_68_3_ok low_61
lemma sl_68_4_ok : sliceDirectCheck 0 5 0 R_68 G_68 R_62 G_62 = true := by decide +kernel
lemma sl_68_4 : Slice R_68 G_68 (subcubeFast 0 5) 4 := slice_fast_direct sl_68_4_ok low_62
lemma sl_68_5_ok : sliceDirectCheck 0 8 0 R_68 G_68 R_63 G_63 = true := by decide +kernel
lemma sl_68_5 : Slice R_68 G_68 (subcubeFast 0 8) 6 := slice_fast_direct sl_68_5_ok low_63
lemma sl_68_6_ok : sliceDirectCheck 0 16 0 R_68 G_68 R_64 G_64 = true := by decide +kernel
lemma sl_68_6 : Slice R_68 G_68 (subcubeFast 0 16) 6 := slice_fast_direct sl_68_6_ok low_64
lemma sl_68_7_ok : sliceDirectCheck 0 20 0 R_68 G_68 R_65 G_65 = true := by decide +kernel
lemma sl_68_7 : Slice R_68 G_68 (subcubeFast 0 20) 4 := slice_fast_direct sl_68_7_ok low_65
lemma sl_68_8_ok : sliceDirectCheck 0 24 0 R_68 G_68 R_66 G_66 = true := by decide +kernel
lemma sl_68_8 : Slice R_68 G_68 (subcubeFast 0 24) 5 := slice_fast_direct sl_68_8_ok low_66
lemma sl_68_9_ok : sliceDirectCheck 0 32 0 R_68 G_68 R_34 G_34 = true := by decide +kernel
lemma sl_68_9 : Slice R_68 G_68 (subcubeFast 0 32) 6 := slice_fast_direct sl_68_9_ok low_34
lemma sl_68_10_ok : sliceDirectCheck 0 34 0 R_68 G_68 R_67 G_67 = true := by decide +kernel
lemma sl_68_10 : Slice R_68 G_68 (subcubeFast 0 34) 4 := slice_fast_direct sl_68_10_ok low_67
lemma sl_68_11_ok : sliceDirectCheck 0 40 0 R_68 G_68 R_23 G_23 = true := by decide +kernel
lemma sl_68_11 : Slice R_68 G_68 (subcubeFast 0 40) 5 := slice_fast_direct sl_68_11_ok low_23
lemma sl_68_12_ok : sliceDirectCheck 0 48 0 R_68 G_68 R_22 G_22 = true := by decide +kernel
lemma sl_68_12 : Slice R_68 G_68 (subcubeFast 0 48) 5 := slice_fast_direct sl_68_12_ok low_22
set_option maxRecDepth 500000 in
lemma slices_68_ok : btAll (fun o => ∀ p, o = some p → Slice R_68 G_68 p.1 p.2) slices_68 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_68 G_68 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_68_0) (forall_cons (fun _ h => by cases h; exact sl_68_1) (forall_cons (fun _ h => by cases h; exact sl_68_2) (forall_cons (fun _ h => by cases h; exact sl_68_3) (forall_cons (fun _ h => by cases h; exact sl_68_4) (forall_cons (fun _ h => by cases h; exact sl_68_5) (forall_cons (fun _ h => by cases h; exact sl_68_6) (forall_cons (fun _ h => by cases h; exact sl_68_7) (forall_cons (fun _ h => by cases h; exact sl_68_8) (forall_cons (fun _ h => by cases h; exact sl_68_9) (forall_cons (fun _ h => by cases h; exact sl_68_10) (forall_cons (fun _ h => by cases h; exact sl_68_11) (forall_cons (fun _ h => by cases h; exact sl_68_12) (fun _ h => (List.not_mem_nil h).elim))))))))))))))
set_option maxRecDepth 500000 in
lemma P_68_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_68 G_68 c) P_68 := buildPoolsBT_sound slices_68_ok
def bk_68_init : BT (List (List Nat)) := BT.empty
lemma bk_68_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 (0 - 1) xs.toFinset) bk_68_init := trivial
def nodes_68_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_0 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_init 0 nodes_68_0 = true := by decide +kernel
def bk_68_0 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_0
set_option maxRecDepth 500000 in
lemma bk_68_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 0 xs.toFinset) bk_68_0 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_init_ok chk_68_0
def nodes_68_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_1 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_0 1 nodes_68_1 = true := by decide +kernel
def bk_68_1 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_1
set_option maxRecDepth 500000 in
lemma bk_68_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 1 xs.toFinset) bk_68_1 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_0_ok chk_68_1
def nodes_68_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_2 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_1 2 nodes_68_2 = true := by decide +kernel
def bk_68_2 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_2
set_option maxRecDepth 500000 in
lemma bk_68_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 2 xs.toFinset) bk_68_2 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_1_ok chk_68_2
def nodes_68_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_3 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_2 3 nodes_68_3 = true := by decide +kernel
def bk_68_3 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_3
set_option maxRecDepth 500000 in
lemma bk_68_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 3 xs.toFinset) bk_68_3 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_2_ok chk_68_3
def nodes_68_4 : List NodeSpec := [([18,17,16,4,5],[],[]),([18,17,20,0,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_4 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_3 4 nodes_68_4 = true := by decide +kernel
def bk_68_4 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_4
set_option maxRecDepth 500000 in
lemma bk_68_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 4 xs.toFinset) bk_68_4 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_3_ok chk_68_4
def nodes_68_5 : List NodeSpec := [([8,1,2,3,4,5],[],[]),([9,0,1,2,3,5],[],[]),([17,16,2,3,4,5],[],[0]),([17,20,0,2,3,5],[],[0]),([18,20,0,1,3,5],[],[0]),([18,17,15,0,4,5],[],[0,1]),([23,0,1,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_5 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_4 5 nodes_68_5 = true := by decide +kernel
def bk_68_5 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_5
set_option maxRecDepth 500000 in
lemma bk_68_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 5 xs.toFinset) bk_68_5 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_4_ok chk_68_5
def nodes_68_6 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2],[0,1]),([10,0,1,2,3,4,5],[],[]),([11,0,1,2,3,4,5],[],[]),([12,0,1,2,3,4,5],[],[]),([13,6,0,2,3,4,5],[3],[]),([14,6,0,2,3,4,5],[],[]),([16,1,2,3,4,5],[7,3],[0,1]),([19,0,1,2,4,5],[7],[]),([19,0,1,2,3,4,5],[],[]),([20,0,1,2,3,5],[7,3],[0]),([17,15,0,2,3,4,5],[6],[0,1]),([6,0,1,2,3,4,5],[],[]),([22,0,1,2,3,4,5],[2],[0]),([24,0,1,2,3,4,5],[],[]),([17,21,0,2,3,4,5],[6],[]),([25,21,0,2,3,4,5],[],[]),([26,0,1,2,3,4,5],[6],[]),([27,0,1,2,3,5],[11],[]),([27,17,0,1,2,3,5],[1],[]),([18,17,0,1,2,4,5],[5,9,8],[0]),([28,0,1,2,3,4,5],[5],[]),([29,0,1,2,3,4],[7],[]),([31,0,1,2,3,4,5],[],[]),([32,30,0,1,2,3,5],[5],[]),([34,0,1,2,3,4,5],[],[]),([35,0,1,2,3,4,5],[],[]),([36,0,1,2,4,5],[7],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_6 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_5 6 nodes_68_6 = true := by decide +kernel
def bk_68_6 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_6
set_option maxRecDepth 500000 in
lemma bk_68_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 6 xs.toFinset) bk_68_6 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_5_ok chk_68_6
def nodes_68_7 : List NodeSpec := [([6,0,1,2,3,4,5],[4,3,5,6,1,2],[0,1]),([15,0,1,2,3,4,5],[5,7,3,6,8,9,0,1,2],[0,1]),([21,0,1,2,3,4,5],[3,10,8,0,6,1,2,5],[0]),([17,0,1,2,3,4,5],[12,6,13,14,3,5],[0]),([25,0,1,2,3,4,5],[5,7,6,13,2,9,0,3,1],[0]),([30,0,1,2,3,4,5],[15,1,13,16,3,5],[0]),([33,0,1,2,3,4,5],[5,13,7,9,0,3,6,2],[0]),([13,0,1,2,3,4,5],[2,9,17,14,16,3],[1,0]),([14,0,1,2,3,4,5],[5,7,14,6,0,3,1,16],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_7 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_6 7 nodes_68_7 = true := by decide +kernel
def bk_68_7 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_7
set_option maxRecDepth 500000 in
lemma bk_68_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 7 xs.toFinset) bk_68_7 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_6_ok chk_68_7
def nodes_68_8 : List NodeSpec := [([0,1,2,3,4,5],[0,6,1,2,13,14,16],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_68_8 : checkNodesBT W_68 G_68 fmask_68 P_68 autos_68 bk_68_7 8 nodes_68_8 = true := by decide +kernel
def bk_68_8 : BT (List (List Nat)) := buildBucketsBT W_68 nodes_68_8
set_option maxRecDepth 500000 in
lemma bk_68_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_68 8 xs.toFinset) bk_68_8 :=
  buildBucketsBT_sound (by decide) gp_68 W_68_ok P_68_ok autos_68_ok bk_68_7_ok chk_68_8
set_option maxRecDepth 500000 in
lemma root_68_ok : forestRootCheck R_68 G_68 [(VAR 0,28,29),(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,13,29),(VAR 5,11,43)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_68_in : bucketContainsBT bk_68_8 R_68 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_68 : Lower R_68 G_68 9 := lower_of_forestBT root_68_ok bk_68_8_ok root_68_in
def G_69 : Nat := 0xfffcccccf0f00000fffcccccf0f00000
def R_69 : List Nat := varsOf 62
lemma low_69_ok : carryOK [(4,5),(3,5),(2,5),(1,5),(0,4)] R_69 G_69 R_7 G_7 = true := by decide +kernel
lemma low_69 : Lower R_69 G_69 5 := carry_of low_69_ok low_7
def G_70 : Nat := 0xfaaafaaaf0a00000faaafaaaf0a00000
def R_70 : List Nat := varsOf 61
lemma low_70_ok : carryOK [(2,5),(1,2),(0,2)] R_70 G_70 R_16 G_16 = true := by decide +kernel
lemma low_70 : Lower R_70 G_70 5 := carry_of low_70_ok low_16
def G_71 : Nat := 0xeeaacc88eeaa0000eeaacc88eeaa0000
def R_71 : List Nat := varsOf 59
lemma low_71_ok : carryOK [(4,5),(2,4),(0,1)] R_71 G_71 R_16 G_16 = true := by decide +kernel
lemma low_71 : Lower R_71 G_71 5 := carry_of low_71_ok low_16
def G_72 : Nat := 0xeaeac8c8e0e00000eaeac8c8e0e00000
def R_72 : List Nat := varsOf 55
lemma low_72_ok : carryOK [(4,5),(3,4)] R_72 G_72 R_30 G_30 = true := by decide +kernel
lemma low_72 : Lower R_72 G_72 7 := carry_of low_72_ok low_30
def G_73 : Nat := 0xffffccccf0f00000ffffccccf0f00000
def R_73 : List Nat := varsOf 54
lemma low_73_ok : carryOK [(3,5),(2,5),(1,5),(0,4)] R_73 G_73 R_0 G_0 = true := by decide +kernel
lemma low_73 : Lower R_73 G_73 4 := carry_of low_73_ok low_0
def G_74 : Nat := 0xfafafafaf0f00000fafafafaf0f00000
def R_74 : List Nat := varsOf 53
lemma low_74_ok : carryOK [(3,4),(1,5),(0,2)] R_74 G_74 R_0 G_0 = true := by decide +kernel
lemma low_74 : Lower R_74 G_74 4 := carry_of low_74_ok low_0
def G_75 : Nat := 0xeeeecccceeee0000eeeecccceeee0000
def R_75 : List Nat := varsOf 51
lemma low_75_ok : carryOK [(3,5),(2,4),(1,4),(0,1)] R_75 G_75 R_0 G_0 = true := by decide +kernel
lemma low_75 : Lower R_75 G_75 4 := carry_of low_75_ok low_0
def G_76 : Nat := 0xeaa8eaa8e0a0e0a0eaa8eaa8e0a0e0a0
def R_76 : List Nat := varsOf 47
lemma low_76_ok : carryOK [(4,5),(1,2)] R_76 G_76 R_35 G_35 = true := by decide +kernel
lemma low_76 : Lower R_76 G_76 7 := carry_of low_76_ok low_35
def G_77 : Nat := 0xeaa8c888e0a00000eaa8c888e0a00000
def R_77 : List Nat := varsOf 63
def pos_77 : List Nat := [21,30,23,35,21,39,23,30,21,29,21,29,30,35,30,30,35,46,21,23,39,35,57,46,57,29,46,57,21,57,21,35,46,46,43,51,43,23,29,53,23]
def neg_77 : List Nat := [20,28,22,33,17,37,19,22,28,17,5,5,54,3,26,14,2,42,37,7,7,34,49,14,41,28,38,25,22,56,19,41,12,44,41,49,42,20,25,49,17]
def fmask_77 : Nat := fullMask 41
def base_77 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1fcfb7d2f7d,0x1ccc95c2e78),(0xcccccccccccccccccccccccccccccccc,0x13f84bbf0ee,0x1054bbf0c4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1e3569edff7,0x23169c9da7),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x572fc2da82,0x57ab82c102),(0xffff0000ffff0000ffff0000ffff0000,0x1e87b4cdfd7,0x1e87a4053d7),(0xffffffff00000000ffffffff00000000,0x9fadf32028,0x9ea5661028)]
def steps_77 : List (Nat × Nat × Nat) := [(0,0,1),(0,6,2),(3,7,3),(3,6,2),(3,6,3),(0,1,2),(3,1,2),(3,12,3),(1,0,1),(0,14,2),(2,14,2),(0,14,3),(0,14,4),(0,14,5),(2,0,1),(3,20,2),(3,0,1),(3,22,2),(3,23,3),(3,11,0),(1,1,2),(0,26,0),(3,27,3),(2,1,2),(3,29,0),(3,29,3),(3,29,4)]
def W_77 : BT Decor := buildWiresBT 6 base_77 steps_77
def autosL_77 : List (List (Nat × Nat)) := [[],[(4,5),(1,2)]]
def autos_77 : BT (List (Nat × Nat)) := btOfList 1 autosL_77
def slicesL_77 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 2,5),some (subcubeFast 0 4,5),some (subcubeFast 0 8,7),some (subcubeFast 0 9,4),some (subcubeFast 0 10,4),some (subcubeFast 0 12,4),some (subcubeFast 0 16,7),some (subcubeFast 0 18,4),some (subcubeFast 0 32,7),some (subcubeFast 0 36,4),some (subcubeFast 0 48,6)]
def slices_77 : BT (Option (Nat × Nat)) := btOfList 4 slicesL_77
def ps_77 : List PoolSpec := [(3,[]),(0,[]),(3,[(0,0,1)]),(7,[(0,0,1)]),(1,[]),(9,[(0,0,1)]),(2,[]),(9,[(1,0,1),(0,14,2)]),(9,[(1,0,1),(0,14,3)]),(11,[(1,0,1)]),(9,[(1,0,1)]),(4,[]),(8,[]),(7,[]),(5,[]),(9,[]),(9,[(2,0,1)]),(9,[(3,0,1)]),(7,[(3,0,1)]),(7,[(0,1,2)]),(9,[(0,1,2)]),(3,[(0,1,2)]),(10,[]),(7,[(2,1,2),(3,29,3)]),(7,[(2,1,2)]),(6,[])]
def P_77 : BT (Option BoundPool) := buildPoolsBT 5 W_77 R_77 slices_77 ps_77
set_option maxRecDepth 500000 in
lemma gp_77 : goodPairs G_77 pos_77 neg_77 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_77_ok : ∀ x ∈ base_77, faithful pos_77 neg_77 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_77_ok : btAll (fun x => faithful pos_77 neg_77 x ∧ x.1 < 2^128) W_77 := buildWiresBT_faithful base_77_ok
set_option maxRecDepth 500000 in
lemma autos_77_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_77 = G_77) autos_77 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_77_0_ok : sliceDirectCheck 0 1 0 R_77 G_77 R_69 G_69 = true := by decide +kernel
lemma sl_77_0 : Slice R_77 G_77 (subcubeFast 0 1) 5 := slice_fast_direct sl_77_0_ok low_69
lemma sl_77_1_ok : sliceDirectCheck 0 2 0 R_77 G_77 R_70 G_70 = true := by decide +kernel
lemma sl_77_1 : Slice R_77 G_77 (subcubeFast 0 2) 5 := slice_fast_direct sl_77_1_ok low_70
lemma sl_77_2_ok : sliceDirectCheck 0 4 0 R_77 G_77 R_71 G_71 = true := by decide +kernel
lemma sl_77_2 : Slice R_77 G_77 (subcubeFast 0 4) 5 := slice_fast_direct sl_77_2_ok low_71
lemma sl_77_3_ok : sliceDirectCheck 0 8 0 R_77 G_77 R_72 G_72 = true := by decide +kernel
lemma sl_77_3 : Slice R_77 G_77 (subcubeFast 0 8) 7 := slice_fast_direct sl_77_3_ok low_72
lemma sl_77_4_ok : sliceDirectCheck 0 9 0 R_77 G_77 R_73 G_73 = true := by decide +kernel
lemma sl_77_4 : Slice R_77 G_77 (subcubeFast 0 9) 4 := slice_fast_direct sl_77_4_ok low_73
lemma sl_77_5_ok : sliceDirectCheck 0 10 0 R_77 G_77 R_74 G_74 = true := by decide +kernel
lemma sl_77_5 : Slice R_77 G_77 (subcubeFast 0 10) 4 := slice_fast_direct sl_77_5_ok low_74
lemma sl_77_6_ok : sliceDirectCheck 0 12 0 R_77 G_77 R_75 G_75 = true := by decide +kernel
lemma sl_77_6 : Slice R_77 G_77 (subcubeFast 0 12) 4 := slice_fast_direct sl_77_6_ok low_75
lemma sl_77_7_ok : sliceDirectCheck 0 16 0 R_77 G_77 R_76 G_76 = true := by decide +kernel
lemma sl_77_7 : Slice R_77 G_77 (subcubeFast 0 16) 7 := slice_fast_direct sl_77_7_ok low_76
lemma sl_77_8_ok : sliceDirectCheck 0 18 0 R_77 G_77 R_44 G_44 = true := by decide +kernel
lemma sl_77_8 : Slice R_77 G_77 (subcubeFast 0 18) 4 := slice_fast_direct sl_77_8_ok low_44
lemma sl_77_9_ok : sliceDirectCheck 0 32 0 R_77 G_77 R_35 G_35 = true := by decide +kernel
lemma sl_77_9 : Slice R_77 G_77 (subcubeFast 0 32) 7 := slice_fast_direct sl_77_9_ok low_35
lemma sl_77_10_ok : sliceDirectCheck 0 36 0 R_77 G_77 R_38 G_38 = true := by decide +kernel
lemma sl_77_10 : Slice R_77 G_77 (subcubeFast 0 36) 4 := slice_fast_direct sl_77_10_ok low_38
lemma sl_77_11_ok : sliceDirectCheck 0 48 0 R_77 G_77 R_31 G_31 = true := by decide +kernel
lemma sl_77_11 : Slice R_77 G_77 (subcubeFast 0 48) 6 := slice_fast_direct sl_77_11_ok low_31
set_option maxRecDepth 500000 in
lemma slices_77_ok : btAll (fun o => ∀ p, o = some p → Slice R_77 G_77 p.1 p.2) slices_77 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_77 G_77 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_77_0) (forall_cons (fun _ h => by cases h; exact sl_77_1) (forall_cons (fun _ h => by cases h; exact sl_77_2) (forall_cons (fun _ h => by cases h; exact sl_77_3) (forall_cons (fun _ h => by cases h; exact sl_77_4) (forall_cons (fun _ h => by cases h; exact sl_77_5) (forall_cons (fun _ h => by cases h; exact sl_77_6) (forall_cons (fun _ h => by cases h; exact sl_77_7) (forall_cons (fun _ h => by cases h; exact sl_77_8) (forall_cons (fun _ h => by cases h; exact sl_77_9) (forall_cons (fun _ h => by cases h; exact sl_77_10) (forall_cons (fun _ h => by cases h; exact sl_77_11) (fun _ h => (List.not_mem_nil h).elim)))))))))))))
set_option maxRecDepth 500000 in
lemma P_77_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_77 G_77 c) P_77 := buildPoolsBT_sound slices_77_ok
def bk_77_init : BT (List (List Nat)) := BT.empty
lemma bk_77_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 (0 - 1) xs.toFinset) bk_77_init := trivial
def nodes_77_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_0 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_init 0 nodes_77_0 = true := by decide +kernel
def bk_77_0 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_0
set_option maxRecDepth 500000 in
lemma bk_77_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 0 xs.toFinset) bk_77_0 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_init_ok chk_77_0
def nodes_77_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_1 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_0 1 nodes_77_1 = true := by decide +kernel
def bk_77_1 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_1
set_option maxRecDepth 500000 in
lemma bk_77_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 1 xs.toFinset) bk_77_1 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_0_ok chk_77_1
def nodes_77_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_2 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_1 2 nodes_77_2 = true := by decide +kernel
def bk_77_2 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_2
set_option maxRecDepth 500000 in
lemma bk_77_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 2 xs.toFinset) bk_77_2 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_1_ok chk_77_2
def nodes_77_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_3 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_2 3 nodes_77_3 = true := by decide +kernel
def bk_77_3 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_3
set_option maxRecDepth 500000 in
lemma bk_77_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 3 xs.toFinset) bk_77_3 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_2_ok chk_77_3
def nodes_77_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_4 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_3 4 nodes_77_4 = true := by decide +kernel
def bk_77_4 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_4
set_option maxRecDepth 500000 in
lemma bk_77_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 4 xs.toFinset) bk_77_4 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_3_ok chk_77_4
def nodes_77_5 : List NodeSpec := [([8,0,1,2,4,5],[],[]),([13,6,0,2,4,5],[],[]),([24,0,1,2,4,5],[],[]),([28,0,1,2,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_5 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_4 5 nodes_77_5 = true := by decide +kernel
def bk_77_5 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_5
set_option maxRecDepth 500000 in
lemma bk_77_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 5 xs.toFinset) bk_77_5 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_4_ok chk_77_5
def nodes_77_6 : List NodeSpec := [([7,0,1,2,3,4,5],[0],[0]),([9,0,1,2,3,4,5],[],[]),([10,0,1,2,4,5],[],[]),([10,6,0,1,2,4,5],[0],[]),([11,6,0,2,3,4,5],[1],[]),([12,6,0,2,3,4,5],[],[0]),([15,0,1,3,4,5],[1,7],[]),([15,0,1,2,3,4,5],[],[]),([16,0,1,3,4,5],[],[]),([17,0,1,2,4,5],[1,8],[]),([18,0,1,2,3,5],[4,9],[]),([19,0,1,2,3,4],[],[]),([6,0,1,2,3,4,5],[0,2],[]),([21,0,1,2,3,4,5],[],[]),([11,20,0,2,3,4,5],[],[]),([23,0,1,2,3,4,5],[0],[0]),([25,0,1,2,3,4,5],[],[]),([27,0,1,2,3,4,5],[0],[0]),([30,0,1,2,3,4,5],[],[]),([11,0,1,2,3,4,5],[],[]),([31,0,1,2,4,5],[6,23],[1]),([32,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_6 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_5 6 nodes_77_6 = true := by decide +kernel
def bk_77_6 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_6
set_option maxRecDepth 500000 in
lemma bk_77_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 6 xs.toFinset) bk_77_6 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_5_ok chk_77_6
def nodes_77_7 : List NodeSpec := [([6,0,1,2,3,4,5],[2,3,4,1,5,6],[0]),([14,0,1,2,3,4,5],[1,10,4,11,12,6,0,13],[0]),([20,0,1,2,3,4,5],[4,14,6,0,13,12,15,16,1],[0]),([22,0,1,2,3,4,5],[1,17,18,6,0,11,13,15,4],[0]),([11,0,1,2,3,4,5],[19,20,6,4,21,1],[0,1]),([26,0,1,2,3,4,5],[4,1,6,14,12,22],[0]),([29,0,1,2,3,4,5],[6,0,13,24,1,25,15,22,4],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_7 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_6 7 nodes_77_7 = true := by decide +kernel
def bk_77_7 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_7
set_option maxRecDepth 500000 in
lemma bk_77_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 7 xs.toFinset) bk_77_7 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_6_ok chk_77_7
def nodes_77_8 : List NodeSpec := [([0,1,2,3,4,5],[0,13,15],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_77_8 : checkNodesBT W_77 G_77 fmask_77 P_77 autos_77 bk_77_7 8 nodes_77_8 = true := by decide +kernel
def bk_77_8 : BT (List (List Nat)) := buildBucketsBT W_77 nodes_77_8
set_option maxRecDepth 500000 in
lemma bk_77_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_77 8 xs.toFinset) bk_77_8 :=
  buildBucketsBT_sound (by decide) gp_77 W_77_ok P_77_ok autos_77_ok bk_77_7_ok chk_77_8
set_option maxRecDepth 500000 in
lemma root_77_ok : forestRootCheck R_77 G_77 [(VAR 0,20,21),(VAR 1,28,30),(VAR 2,17,21),(VAR 3,22,30),(VAR 4,5,21),(VAR 5,3,35)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_77_in : bucketContainsBT bk_77_8 R_77 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_77 : Lower R_77 G_77 9 := lower_of_forestBT root_77_ok bk_77_8_ok root_77_in
def G_78 : Nat := 0xfffcccccf0f00000ffccccccf0000000
def R_78 : List Nat := varsOf 126
lemma low_78_ok : carryOK [(5,6),(3,4),(1,4),(0,5)] R_78 G_78 R_11 G_11 = true := by decide +kernel
lemma low_78 : Lower R_78 G_78 7 := carry_of low_78_ok low_11
def G_79 : Nat := 0xaaa00000a0a00000aa000000a0000000
def R_79 : List Nat := varsOf 125
lemma low_79_ok : carryOK [(5,6),(4,5),(1,4)] R_79 G_79 R_13 G_13 = true := by decide +kernel
lemma low_79 : Lower R_79 G_79 6 := carry_of low_79_ok low_13
def G_80 : Nat := 0xfaaafaaaf0a00000faaafaaaf0000000
def R_80 : List Nat := varsOf 125
lemma low_80_ok : carryOK [(5,6),(2,5),(1,2),(0,2)] R_80 G_80 R_20 G_20 = true := by decide +kernel
lemma low_80 : Lower R_80 G_80 7 := carry_of low_80_ok low_20
def G_81 : Nat := 0xfff00000f0f00000ff000000f0000000
def R_81 : List Nat := varsOf 124
lemma low_81_ok : carryOK [(4,6),(3,5),(2,3),(1,2),(0,4)] R_81 G_81 R_4 G_4 = true := by decide +kernel
lemma low_81 : Lower R_81 G_81 5 := carry_of low_81_ok low_4
def G_82 : Nat := 0xeeaacc88eeaa0000ee88cc88ee000000
def R_82 : List Nat := varsOf 123
lemma low_82_ok : carryOK [(5,6),(4,5),(2,4),(0,1)] R_82 G_82 R_26 G_26 = true := by decide +kernel
lemma low_82 : Lower R_82 G_82 7 := carry_of low_82_ok low_26
def G_83 : Nat := 0xffaaffaaffaa0000ffaaffaaff000000
def R_83 : List Nat := varsOf 121
lemma low_83_ok : carryOK [(4,6),(3,4),(2,5),(1,3),(0,3)] R_83 G_83 R_15 G_15 = true := by decide +kernel
lemma low_83 : Lower R_83 G_83 5 := carry_of low_83_ok low_15
def G_84 : Nat := 0xeaa8eaa8e0a0e0a0ea88ea88e000e000
def R_84 : List Nat := varsOf 111
lemma low_84_ok : carryOK [(5,6),(4,5),(2,3),(1,2)] R_84 G_84 R_52 G_52 = true := by decide +kernel
lemma low_84 : Lower R_84 G_84 9 := carry_of low_84_ok low_52
def G_85 : Nat := 0xfffcfffcf0f0f0f0ffccffccf000f000
def R_85 : List Nat := varsOf 110
lemma low_85_ok : carryOK [(4,6),(3,5),(2,3),(1,5),(0,2)] R_85 G_85 R_2 G_2 = true := by decide +kernel
lemma low_85 : Lower R_85 G_85 5 := carry_of low_85_ok low_2
def G_86 : Nat := 0xaaa0aaa0a0a0a0a0aa00aa00a000a000
def R_86 : List Nat := varsOf 109
lemma low_86_ok : carryOK [(4,6),(3,5),(2,3),(1,2)] R_86 G_86 R_4 G_4 = true := by decide +kernel
lemma low_86 : Lower R_86 G_86 5 := carry_of low_86_ok low_4
def G_87 : Nat := 0xfaaafaaaf0a0f0a0faaafaaaf000f000
def R_87 : List Nat := varsOf 109
lemma low_87_ok : carryOK [(4,6),(3,5),(2,3),(1,2)] R_87 G_87 R_7 G_7 = true := by decide +kernel
lemma low_87 : Lower R_87 G_87 5 := carry_of low_87_ok low_7
def G_88 : Nat := 0xfff0fff0f0f0f0f0ff00ff00f000f000
def R_88 : List Nat := varsOf 108
lemma low_88_ok : carryOK [(3,6),(2,5),(1,3),(0,2)] R_88 G_88 R_0 G_0 = true := by decide +kernel
lemma low_88 : Lower R_88 G_88 4 := carry_of low_88_ok low_0
def G_89 : Nat := 0xeeaaeeaaeeaaeeaaee88ee88ee00ee00
def R_89 : List Nat := varsOf 107
lemma low_89_ok : carryOK [(4,5),(3,6),(2,3),(1,3)] R_89 G_89 R_24 G_24 = true := by decide +kernel
lemma low_89 : Lower R_89 G_89 6 := carry_of low_89_ok low_24
def G_90 : Nat := 0xe0a00000e0a00000e0000000e0000000
def R_90 : List Nat := varsOf 95
lemma low_90_ok : carryOK [(5,6),(1,4),(0,2)] R_90 G_90 R_13 G_13 = true := by decide +kernel
lemma low_90 : Lower R_90 G_90 6 := carry_of low_90_ok low_13
def G_91 : Nat := 0xeaa8c888eaa8c888ea88c888ea88c888
def R_91 : List Nat := varsOf 95
lemma low_91_ok : carryOK [(5,6),(2,3)] R_91 G_91 R_54 G_54 = true := by decide +kernel
lemma low_91 : Lower R_91 G_91 8 := carry_of low_91_ok low_54
def G_92 : Nat := 0xeeaa0000eeaa0000ee000000ee000000
def R_92 : List Nat := varsOf 91
lemma low_92_ok : carryOK [(4,6),(3,6),(2,4),(1,3),(0,4)] R_92 G_92 R_4 G_4 = true := by decide +kernel
lemma low_92 : Lower R_92 G_92 5 := carry_of low_92_ok low_4
def G_93 : Nat := 0xeeaacc88eeaacc88ee88cc88ee88cc88
def R_93 : List Nat := varsOf 91
lemma low_93_ok : carryOK [(4,6),(3,4),(2,3)] R_93 G_93 R_56 G_56 = true := by decide +kernel
lemma low_93 : Lower R_93 G_93 6 := carry_of low_93_ok low_56
def G_94 : Nat := 0xe0a0e0a0e0a0e0a0e000e000e000e000
def R_94 : List Nat := varsOf 79
lemma low_94_ok : carryOK [(4,6),(2,3),(1,2),(0,2)] R_94 G_94 R_4 G_4 = true := by decide +kernel
lemma low_94 : Lower R_94 G_94 5 := carry_of low_94_ok low_4
def G_95 : Nat := 0xeaa8eaa8eaa8eaa8ea88ea88ea88ea88
def R_95 : List Nat := varsOf 79
lemma low_95_ok : carryOK [(4,6),(2,3)] R_95 G_95 R_32 G_32 = true := by decide +kernel
lemma low_95 : Lower R_95 G_95 7 := carry_of low_95_ok low_32
def G_96 : Nat := 0xeeaaeeaaeeaaeeaaee00ee00ee00ee00
def R_96 : List Nat := varsOf 75
lemma low_96_ok : carryOK [(3,6),(2,3),(1,3)] R_96 G_96 R_0 G_0 = true := by decide +kernel
lemma low_96 : Lower R_96 G_96 4 := carry_of low_96_ok low_0
def G_97 : Nat := 0xea88c888e0000000ea88c888e0000000
def R_97 : List Nat := varsOf 63
lemma low_97_ok : carryOK [(3,5),(2,3),(0,3)] R_97 G_97 R_68 G_68 = true := by decide +kernel
lemma low_97 : Lower R_97 G_97 9 := carry_of low_97_ok low_68
def G_98 : Nat := 0xffccccccf0000000ffccccccf0000000
def R_98 : List Nat := varsOf 62
lemma low_98_ok : carryOK [(3,4),(2,4),(1,3),(0,5)] R_98 G_98 R_6 G_6 = true := by decide +kernel
lemma low_98 : Lower R_98 G_98 5 := carry_of low_98_ok low_6
def G_99 : Nat := 0xfaaafaaaf0000000faaafaaaf0000000
def R_99 : List Nat := varsOf 61
lemma low_99_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,5)] R_99 G_99 R_6 G_6 = true := by decide +kernel
lemma low_99 : Lower R_99 G_99 5 := carry_of low_99_ok low_6
def G_100 : Nat := 0xee88cc88ee000000ee88cc88ee000000
def R_100 : List Nat := varsOf 59
lemma low_100_ok : carryOK [(4,5),(3,4),(2,3),(1,3),(0,1)] R_100 G_100 R_34 G_34 = true := by decide +kernel
lemma low_100 : Lower R_100 G_100 6 := carry_of low_100_ok low_34
def G_101 : Nat := 0xffaaffaaff000000ffaaffaaff000000
def R_101 : List Nat := varsOf 57
lemma low_101_ok : carryOK [(3,4),(2,3),(1,5),(0,3)] R_101 G_101 R_0 G_0 = true := by decide +kernel
lemma low_101 : Lower R_101 G_101 4 := carry_of low_101_ok low_0
def G_102 : Nat := 0xea88ea88e000e000ea88ea88e000e000
def R_102 : List Nat := varsOf 47
lemma low_102_ok : carryOK [(4,5),(2,3),(1,3)] R_102 G_102 R_34 G_34 = true := by decide +kernel
lemma low_102 : Lower R_102 G_102 6 := carry_of low_102_ok low_34
def G_103 : Nat := 0xea88c888ea88c888ea88c888ea88c888
def R_103 : List Nat := varsOf 31
lemma low_103_ok : carryOK [(2,3)] R_103 G_103 R_57 G_57 = true := by decide +kernel
lemma low_103 : Lower R_103 G_103 6 := carry_of low_103_ok low_57
def G_104 : Nat := 0xee88cc88ee88cc88ee88cc88ee88cc88
def R_104 : List Nat := varsOf 27
lemma low_104_ok : carryOK [(3,4),(2,3),(0,1)] R_104 G_104 R_22 G_22 = true := by decide +kernel
lemma low_104 : Lower R_104 G_104 5 := carry_of low_104_ok low_22
def G_105 : Nat := 0xea88ea88ea88ea88ea88ea88ea88ea88
def R_105 : List Nat := varsOf 15
lemma low_105_ok : carryOK [(2,3)] R_105 G_105 R_22 G_22 = true := by decide +kernel
lemma low_105 : Lower R_105 G_105 5 := carry_of low_105_ok low_22
def G_106 : Nat := 0xeaa8c888e0a00000ea88c888e0000000
def R_106 : List Nat := varsOf 127
def pos_106 : List Nat := [29,30,35,35,29,39,39,31,31,29,31,29,35,46,87,85,85,57,57,87,46,30,85,35,85,85,39,30,30,85,57,94,46,94,117,99,57,46,57,43,87,51,31,30,99,29,87,51,46,121,46,43,95,43,93,31,30,57,87,35,46,110,51,57,57,121,94,85,85,117,29,29,99,31,29,121,29,61,61,29,47,57,121,30,55,55,110,59,46,46,29,43,93,35,46,47,30,94,35,103,29,61,39,103,35,35,30,99,31,30,35,35,39,43,46,29,107,93,117,85,57,117,35,85,61,93,57,57,110,62,110,62,110,62,110,85,35,121,30,94,85,39,39,87,107,59,29,43,46,30,35,93,87,125,43]
def neg_106 : List Nat := [28,28,34,33,25,38,37,27,23,21,15,13,3,14,23,21,20,49,41,19,38,86,5,67,81,69,7,26,14,84,25,92,42,86,53,67,56,45,113,41,7,49,25,27,34,24,83,23,58,41,10,42,27,11,25,21,23,53,86,97,44,78,19,58,60,56,26,86,92,113,60,27,97,28,23,113,17,60,45,53,45,89,89,60,53,23,42,58,54,102,45,3,28,32,15,15,90,90,101,101,20,53,3,71,38,42,19,98,26,24,37,1,34,106,106,92,105,89,101,116,120,116,41,25,25,13,17,27,44,60,108,58,106,54,102,77,2,120,15,14,89,36,33,91,106,27,84,40,6,54,50,92,71,60,98]
def fmask_106 : Nat := fullMask 155
def base_106 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7cff380fffbdbfcbcb7fffbcefaf7dc67cfdffd,0x102d480fc70c4eccc37dda04bf2cfec47cedfd8),(0xcccccccccccccccccccccccccccccccc,0x57bed7f0417ffcfebf903047dbddfab9cb875ee,0x5738d7880071fc3cbe0048ce53dd90b1cb875a4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3b4fcff3aed34fbd779f6fc35d56d27bf79eff3,0x3b42ce722c841bcd739e65937808126b671ef63),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x6bf0e7ff13e3433dfcffec7b3ff2cf3d8362f93,0x28b9e9fbd3e3203d4cf62d7b07f2cb1d8042c93),(0xffff0000ffff0000ffff0000ffff0000,0x3a69eaafbe8343314befeffc7d2ef56fb6fcf93,0x2e6922adba8343311bebeffc7d1ee56e92bc393),(0xffffffff00000000ffffffff00000000,0x65b637fd757cbecebf76923fa2f92fd4496306c,0x669627f07d74b2c27d9e9639a0b12f50016006c),(0xffffffffffffffff0000000000000000,0x3819ad52af0088a1044093e2452510ea349c000,0x58592d403fe088f020609382c00404aa3a00000)]
def steps_106 : List (Nat × Nat × Nat) := [(0,0,1),(0,7,2),(3,8,2),(3,8,3),(1,7,2),(0,9,3),(3,9,3),(0,9,4),(3,9,4),(0,0,2),(2,0,2),(0,0,6),(2,0,6),(0,2,4),(3,2,4),(1,2,5),(0,22,0),(0,22,4),(2,2,5),(0,2,6),(2,2,6),(1,3,6),(0,28,2),(0,28,4),(3,3,6),(0,4,6),(2,4,6),(0,7,3),(3,34,2),(3,7,3),(3,36,2),(0,0,3),(0,2,3),(0,7,5),(3,40,2),(3,40,3),(3,40,4),(3,1,3),(3,7,5),(3,45,3),(0,1,3),(0,0,5),(0,1,2),(3,49,3),(3,1,2),(1,51,7),(3,51,3),(3,47,2),(3,44,2),(3,2,3),(1,56,7),(0,2,5),(3,2,5),(1,59,7),(0,3,5),(1,0,1),(0,62,2),(0,63,3),(3,64,0),(0,63,5),(0,1,5),(2,62,2),(0,62,3),(0,69,5),(0,62,4),(0,71,2),(0,71,3),(0,71,5),(0,62,5),(3,75,3),(2,0,1),(3,77,2),(3,77,3),(3,77,5),(3,80,3),(3,80,4),(3,0,1),(3,83,2),(0,84,3),(3,84,3),(3,1,5),(3,83,3),(3,83,5),(3,89,3),(1,59,83),(1,56,83),(1,16,1),(2,93,8),(2,16,1),(3,95,0),(3,95,5),(3,16,1),(3,98,3),(3,51,5),(0,16,3),(3,101,3),(0,102,4),(3,102,4),(0,3,4),(2,28,102),(0,28,0),(0,28,16),(0,16,5),(3,109,3),(3,109,2),(3,16,5),(3,112,3),(3,0,5),(2,1,2),(1,115,16),(3,115,3),(1,44,16),(3,44,16),(1,67,16),(3,67,16),(3,67,4),(1,87,16),(3,87,16),(3,87,2),(1,0,2),(0,126,1),(2,126,1),(0,126,3),(0,126,4),(0,126,5),(3,17,1),(3,17,3),(3,47,0),(3,0,2),(3,135,1),(3,136,3),(3,135,3),(3,135,5),(3,139,3),(1,44,135),(1,87,135),(3,61,2),(2,38,1),(3,144,0),(3,38,1),(3,146,2),(2,38,2),(3,148,0),(3,38,2),(0,38,5),(3,151,2),(1,151,2),(3,151,3),(3,38,5),(1,1,2),(0,156,38),(0,156,0),(0,156,3),(3,115,38),(3,115,4),(3,51,38),(3,67,38),(3,87,38),(3,87,3),(3,59,38),(3,59,3),(3,0,3),(3,168,1),(3,169,2),(3,168,2),(3,168,5),(2,156,168),(1,51,168),(1,87,168),(1,59,168),(1,48,1),(3,48,1),(3,178,2),(3,178,3),(0,111,3),(3,19,2),(2,2,3),(3,26,0),(1,26,3),(0,185,4),(3,154,2),(0,154,4),(3,154,4),(2,1,5),(1,51,48),(1,44,48),(3,67,3),(3,114,1),(3,194,2),(3,194,3),(3,114,2),(0,197,3),(3,114,3),(3,114,4),(0,200,3),(1,51,114),(1,44,114),(3,49,0),(0,49,3),(3,205,0),(3,50,0),(0,49,5),(3,208,3),(3,208,4),(3,49,5),(3,211,0),(3,211,3),(3,87,0),(3,158,3),(3,115,0),(3,96,3),(0,96,4),(3,96,4),(0,0,4),(3,0,4),(1,100,0),(3,100,0),(3,100,3),(3,67,0),(3,54,0),(0,47,5),(3,227,4),(3,47,5),(3,229,0),(3,145,2),(0,145,4),(3,145,4),(0,145,6),(1,234,3),(0,235,2),(2,145,6),(0,28,145),(3,31,145),(3,31,0),(3,44,5),(3,241,0),(3,67,2),(0,243,3),(3,193,0),(3,193,2),(0,122,3),(3,59,0),(3,61,0),(3,214,2),(3,214,3),(0,125,3),(2,39,0),(3,65,4),(1,205,0),(2,39,1),(3,256,5),(3,39,1),(0,39,5),(3,259,0),(3,39,5),(3,261,0),(2,149,6),(0,28,149),(3,56,1),(3,248,3),(3,59,1),(3,249,2),(3,61,1),(3,269,2)]
def W_106 : BT Decor := buildWiresBT 9 base_106 steps_106
def autosL_106 : List (List (Nat × Nat)) := [[]]
def autos_106 : BT (List (Nat × Nat)) := btOfList 1 autosL_106
def slicesL_106 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 2 0,6),some (subcubeFast 0 2,7),some (subcubeFast 2 1,5),some (subcubeFast 0 4,7),some (subcubeFast 0 6,5),some (subcubeFast 0 8,7),some (subcubeFast 0 9,4),some (subcubeFast 0 12,4),some (subcubeFast 0 16,9),some (subcubeFast 0 17,5),some (subcubeFast 2 16,5),some (subcubeFast 0 18,5),some (subcubeFast 2 17,4),some (subcubeFast 0 20,6),some (subcubeFast 32 0,6),some (subcubeFast 0 32,8),some (subcubeFast 32 4,5),some (subcubeFast 0 36,6),some (subcubeFast 32 16,5),some (subcubeFast 0 48,7),some (subcubeFast 32 20,4),some (subcubeFast 64 0,9),some (subcubeFast 0 64,9),some (subcubeFast 64 1,5),some (subcubeFast 0 65,5),some (subcubeFast 64 2,5),some (subcubeFast 0 66,5),some (subcubeFast 64 4,6),some (subcubeFast 0 68,5),some (subcubeFast 64 6,4),some (subcubeFast 64 8,7),some (subcubeFast 0 72,7),some (subcubeFast 64 9,4),some (subcubeFast 0 73,4),some (subcubeFast 64 10,4),some (subcubeFast 0 74,4),some (subcubeFast 64 12,4),some (subcubeFast 0 76,4),some (subcubeFast 64 16,6),some (subcubeFast 0 80,7),some (subcubeFast 64 32,6),some (subcubeFast 0 96,7),some (subcubeFast 64 36,5),some (subcubeFast 64 40,4),some (subcubeFast 0 104,4),some (subcubeFast 64 48,5),some (subcubeFast 0 112,6)]
def slices_106 : BT (Option (Nat × Nat)) := btOfList 6 slicesL_106
def ps_106 : List PoolSpec := [(23,[]),(22,[]),(23,[(0,0,1),(0,7,2),(3,8,3)]),(1,[]),(3,[]),(11,[]),(22,[(0,0,1),(0,7,2)]),(23,[(0,0,1),(0,7,2)]),(6,[]),(9,[]),(16,[]),(15,[]),(0,[]),(2,[]),(22,[(0,0,1)]),(23,[(0,0,1)]),(4,[]),(31,[(0,0,1)]),(32,[(0,0,1)]),(9,[(0,0,1),(3,7,3)]),(16,[(0,0,1),(3,7,3)]),(23,[(0,0,1),(3,7,3)]),(17,[]),(42,[(0,0,1),(3,40,2)]),(22,[(0,0,1),(0,7,5),(3,40,2)]),(42,[(0,0,1),(3,40,3)]),(22,[(0,0,1),(0,7,5),(3,40,3)]),(47,[(0,0,1)]),(22,[(0,0,1),(0,7,5),(3,40,4)]),(16,[(0,0,1)]),(42,[(0,0,1)]),(22,[(0,0,1),(0,7,5)]),(19,[]),(0,[(3,7,5)]),(22,[(0,0,1),(3,7,5)]),(22,[(0,1,2),(0,0,1)]),(23,[(0,1,2),(0,0,1)]),(23,[(3,1,2),(3,51,3),(0,0,1)]),(9,[(3,1,2),(0,0,1)]),(22,[(3,1,2),(0,0,1)]),(23,[(3,1,2),(0,0,1)]),(33,[]),(9,[(3,1,3),(0,0,1)]),(37,[]),(18,[]),(44,[]),(9,[(0,0,1)]),(25,[]),(24,[]),(42,[(1,0,1),(0,62,2)]),(22,[(0,1,5),(1,0,1),(0,62,2)]),(5,[]),(13,[]),(9,[(1,0,1),(0,62,2)]),(22,[(1,0,1),(0,62,2)]),(16,[(1,0,1),(0,62,2)]),(23,[(1,0,1),(0,62,2)]),(28,[]),(14,[]),(23,[(1,0,1),(2,62,2)]),(16,[(1,0,1),(0,62,3)]),(42,[(1,0,1),(0,62,3)]),(22,[(0,1,5),(1,0,1),(0,62,3)]),(9,[(1,0,1),(0,62,3)]),(23,[(1,0,1),(0,62,3)]),(22,[(1,0,1),(0,62,3)]),(34,[]),(47,[(1,0,1)]),(22,[(0,1,5),(1,0,1),(0,62,4)]),(10,[]),(22,[(1,0,1),(0,62,4)]),(20,[(1,0,1)]),(23,[(1,0,1),(0,62,4)]),(22,[(1,0,1),(0,62,5)]),(23,[(1,0,1),(0,62,5)]),(21,[]),(9,[(1,0,1),(0,62,5)]),(16,[(1,0,1)]),(42,[(1,0,1)]),(22,[(0,1,5),(1,0,1)]),(32,[]),(31,[(0,2,5)]),(42,[]),(9,[(1,0,1)]),(31,[]),(22,[(1,0,1)]),(23,[(1,0,1)]),(23,[(2,0,1),(3,77,2)]),(30,[]),(35,[]),(36,[]),(47,[(2,0,1)]),(22,[(2,0,1),(3,77,5),(3,80,4)]),(16,[(2,0,1)]),(42,[(2,0,1)]),(22,[(2,0,1),(3,77,5)]),(26,[]),(27,[]),(22,[(0,0,5),(2,0,1)]),(23,[(0,1,2),(2,0,1)]),(9,[(2,0,1)]),(22,[(2,0,1)]),(23,[(2,0,1)]),(23,[(3,0,1),(3,83,2),(3,84,3)]),(9,[(3,0,1),(3,83,2)]),(22,[(3,0,1),(3,83,2)]),(23,[(3,0,1),(3,83,2)]),(9,[(3,0,1),(3,83,3)]),(16,[(3,0,1)]),(42,[(3,0,1)]),(22,[(3,0,1),(3,83,5)]),(22,[(0,1,5),(3,0,1)]),(0,[(3,1,5)]),(20,[(3,0,1)]),(22,[(3,1,5),(3,0,1)]),(29,[]),(9,[(3,0,1)]),(22,[(3,0,1)]),(23,[(3,0,1)]),(23,[(0,0,2)]),(22,[(0,0,2),(3,16,1)]),(23,[(0,0,2),(3,16,1)]),(32,[(0,0,2)]),(31,[(0,0,2)]),(9,[(0,0,2),(0,16,3)]),(6,[(0,0,2)]),(42,[(0,0,2),(3,109,3)]),(43,[]),(42,[(0,0,2)]),(41,[]),(22,[(0,1,2),(0,0,2)]),(23,[(0,1,2),(0,0,2)]),(23,[(0,1,2)]),(23,[(2,1,2),(3,115,3),(0,0,2)]),(23,[(2,1,2),(0,0,2)]),(46,[]),(47,[]),(9,[(0,2,3),(0,0,2)]),(9,[(0,0,2)]),(22,[(0,0,2)]),(23,[(1,0,2),(0,126,1)]),(23,[(1,0,2),(2,126,1)]),(23,[(1,0,2),(0,126,3)]),(7,[]),(23,[(1,0,2),(0,126,4)]),(23,[(1,0,2),(0,126,5)]),(23,[(1,0,2)]),(23,[(2,0,2),(3,17,1)]),(38,[]),(23,[(0,1,2),(2,0,2)]),(8,[]),(23,[(2,0,2)]),(23,[(3,0,2),(3,135,1),(3,136,3)]),(22,[(3,0,2),(3,135,1)]),(23,[(3,0,2),(3,135,1)]),(9,[(3,0,2),(3,135,3)]),(42,[(3,0,2)]),(9,[(3,0,2)]),(22,[(3,0,2)]),(23,[(3,0,2)]),(9,[(0,0,3),(3,38,2)]),(16,[(0,0,3),(3,38,2)]),(31,[(0,38,5),(3,151,2)]),(32,[(0,38,5),(3,151,2)]),(31,[(0,38,5)]),(32,[(0,38,5)]),(16,[(0,0,3)]),(31,[(0,0,5)]),(9,[(0,0,3)]),(9,[(0,2,3),(0,0,3)]),(31,[(3,168,1)]),(32,[(3,168,1)]),(31,[(3,168,2)]),(9,[(3,0,3),(3,168,2)]),(32,[(3,168,2)]),(16,[(3,0,3)]),(6,[(3,168,5)]),(9,[(3,0,3)]),(42,[(3,48,1)]),(22,[(0,0,5),(3,48,1)]),(20,[]),(22,[(0,1,5),(0,0,5)]),(22,[(0,0,5)]),(22,[(3,0,5),(3,114,1)]),(42,[(3,114,1)]),(42,[(3,114,2)]),(20,[(3,114,3)]),(22,[(3,0,5),(3,114,4)]),(12,[]),(22,[(3,0,5)]),(23,[(0,1,2),(3,49,0)]),(31,[(0,1,2),(3,49,0)]),(31,[(0,1,2),(3,205,0)]),(32,[(0,1,2),(3,205,0)]),(31,[(0,1,2)]),(32,[(0,1,2)]),(9,[(0,1,2),(3,49,3)]),(47,[(0,1,2)]),(43,[(3,208,4)]),(42,[(0,1,2)]),(9,[(0,1,2)]),(22,[(0,1,2)]),(23,[(1,1,2),(0,156,0),(3,158,3)]),(23,[(1,1,2),(0,156,0)]),(23,[(1,1,2)]),(23,[(2,1,2),(3,115,0)]),(6,[(0,1,2)]),(23,[(2,1,2),(3,115,3)]),(23,[(2,1,2),(3,115,4)]),(23,[(2,1,2)]),(42,[(3,1,2),(3,51,3)]),(9,[(3,1,2),(3,51,3)]),(23,[(3,1,2),(3,51,3)]),(23,[(3,1,2),(3,51,5)]),(22,[(3,1,2),(3,51,5)]),(9,[(3,1,2),(3,51,5)]),(42,[(3,1,2)]),(9,[(3,1,2)]),(22,[(3,1,2)]),(23,[(3,1,2)]),(9,[(0,1,3),(3,47,2)]),(47,[(0,1,3)]),(6,[(0,47,5),(3,227,4)]),(31,[(0,47,5)]),(31,[(0,1,5)]),(16,[(0,1,3)]),(32,[(0,1,5)]),(20,[(0,1,3)]),(9,[(0,1,3)]),(6,[(0,0,1)]),(40,[]),(39,[]),(9,[(3,1,3),(3,44,2)]),(32,[(3,44,2)]),(16,[(3,1,3),(3,44,2)]),(16,[(3,1,3)]),(31,[(3,44,5)]),(32,[(3,44,5)]),(20,[(3,1,3)]),(9,[(0,2,3),(3,1,3)]),(9,[(3,1,3)]),(42,[(3,67,0)]),(22,[(0,1,5),(3,67,0)]),(42,[(3,67,2)]),(20,[(3,67,3)]),(31,[(0,1,5),(3,67,4)]),(22,[(0,1,5),(3,67,4)]),(2,[(3,67,4)]),(22,[(0,1,5)]),(42,[(3,87,0),(3,214,3)]),(20,[(3,87,0)]),(22,[(3,1,5),(3,87,0)]),(42,[(3,87,0)]),(42,[(3,87,2)]),(22,[(3,1,5),(3,87,2)]),(20,[(3,87,3)]),(22,[(3,1,5)]),(32,[(0,39,5)]),(31,[(0,39,5)]),(9,[(0,2,3)]),(6,[(3,56,1)]),(42,[(3,59,0),(3,248,3)]),(42,[(3,59,0)]),(42,[(3,59,1)]),(20,[(3,61,0)]),(45,[])]
def P_106 : BT (Option BoundPool) := buildPoolsBT 9 W_106 R_106 slices_106 ps_106
set_option maxRecDepth 500000 in
lemma gp_106 : goodPairs G_106 pos_106 neg_106 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_106_ok : ∀ x ∈ base_106, faithful pos_106 neg_106 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_106_ok : btAll (fun x => faithful pos_106 neg_106 x ∧ x.1 < 2^128) W_106 := buildWiresBT_faithful base_106_ok
set_option maxRecDepth 500000 in
lemma autos_106_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_106 = G_106) autos_106 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_106_0_ok : sliceDirectCheck 0 1 0 R_106 G_106 R_78 G_78 = true := by decide +kernel
lemma sl_106_0 : Slice R_106 G_106 (subcubeFast 0 1) 7 := slice_fast_direct sl_106_0_ok low_78
lemma sl_106_1_ok : sliceDirectCheck 2 0 0 R_106 G_106 R_79 G_79 = true := by decide +kernel
lemma sl_106_1 : Slice R_106 G_106 (subcubeFast 2 0) 6 := slice_fast_direct sl_106_1_ok low_79
lemma sl_106_2_ok : sliceDirectCheck 0 2 0 R_106 G_106 R_80 G_80 = true := by decide +kernel
lemma sl_106_2 : Slice R_106 G_106 (subcubeFast 0 2) 7 := slice_fast_direct sl_106_2_ok low_80
lemma sl_106_3_ok : sliceDirectCheck 2 1 0 R_106 G_106 R_81 G_81 = true := by decide +kernel
lemma sl_106_3 : Slice R_106 G_106 (subcubeFast 2 1) 5 := slice_fast_direct sl_106_3_ok low_81
lemma sl_106_4_ok : sliceDirectCheck 0 4 0 R_106 G_106 R_82 G_82 = true := by decide +kernel
lemma sl_106_4 : Slice R_106 G_106 (subcubeFast 0 4) 7 := slice_fast_direct sl_106_4_ok low_82
lemma sl_106_5_ok : sliceDirectCheck 0 6 0 R_106 G_106 R_83 G_83 = true := by decide +kernel
lemma sl_106_5 : Slice R_106 G_106 (subcubeFast 0 6) 5 := slice_fast_direct sl_106_5_ok low_83
lemma sl_106_6_ok : sliceDirectCheck 0 8 64 R_106 G_106 R_72 G_72 = true := by decide +kernel
lemma sl_106_6 : Slice R_106 G_106 (subcubeFast 0 8) 7 := slice_fast_direct sl_106_6_ok low_72
lemma sl_106_7_ok : sliceDirectCheck 0 9 64 R_106 G_106 R_73 G_73 = true := by decide +kernel
lemma sl_106_7 : Slice R_106 G_106 (subcubeFast 0 9) 4 := slice_fast_direct sl_106_7_ok low_73
lemma sl_106_8_ok : sliceDirectCheck 0 12 64 R_106 G_106 R_75 G_75 = true := by decide +kernel
lemma sl_106_8 : Slice R_106 G_106 (subcubeFast 0 12) 4 := slice_fast_direct sl_106_8_ok low_75
lemma sl_106_9_ok : sliceDirectCheck 0 16 0 R_106 G_106 R_84 G_84 = true := by decide +kernel
lemma sl_106_9 : Slice R_106 G_106 (subcubeFast 0 16) 9 := slice_fast_direct sl_106_9_ok low_84
lemma sl_106_10_ok : sliceDirectCheck 0 17 0 R_106 G_106 R_85 G_85 = true := by decide +kernel
lemma sl_106_10 : Slice R_106 G_106 (subcubeFast 0 17) 5 := slice_fast_direct sl_106_10_ok low_85
lemma sl_106_11_ok : sliceDirectCheck 2 16 0 R_106 G_106 R_86 G_86 = true := by decide +kernel
lemma sl_106_11 : Slice R_106 G_106 (subcubeFast 2 16) 5 := slice_fast_direct sl_106_11_ok low_86
lemma sl_106_12_ok : sliceDirectCheck 0 18 0 R_106 G_106 R_87 G_87 = true := by decide +kernel
lemma sl_106_12 : Slice R_106 G_106 (subcubeFast 0 18) 5 := slice_fast_direct sl_106_12_ok low_87
lemma sl_106_13_ok : sliceDirectCheck 2 17 0 R_106 G_106 R_88 G_88 = true := by decide +kernel
lemma sl_106_13 : Slice R_106 G_106 (subcubeFast 2 17) 4 := slice_fast_direct sl_106_13_ok low_88
lemma sl_106_14_ok : sliceDirectCheck 0 20 0 R_106 G_106 R_89 G_89 = true := by decide +kernel
lemma sl_106_14 : Slice R_106 G_106 (subcubeFast 0 20) 6 := slice_fast_direct sl_106_14_ok low_89
lemma sl_106_15_ok : sliceDirectCheck 32 0 0 R_106 G_106 R_90 G_90 = true := by decide +kernel
lemma sl_106_15 : Slice R_106 G_106 (subcubeFast 32 0) 6 := slice_fast_direct sl_106_15_ok low_90
lemma sl_106_16_ok : sliceDirectCheck 0 32 0 R_106 G_106 R_91 G_91 = true := by decide +kernel
lemma sl_106_16 : Slice R_106 G_106 (subcubeFast 0 32) 8 := slice_fast_direct sl_106_16_ok low_91
lemma sl_106_17_ok : sliceDirectCheck 32 4 0 R_106 G_106 R_92 G_92 = true := by decide +kernel
lemma sl_106_17 : Slice R_106 G_106 (subcubeFast 32 4) 5 := slice_fast_direct sl_106_17_ok low_92
lemma sl_106_18_ok : sliceDirectCheck 0 36 0 R_106 G_106 R_93 G_93 = true := by decide +kernel
lemma sl_106_18 : Slice R_106 G_106 (subcubeFast 0 36) 6 := slice_fast_direct sl_106_18_ok low_93
lemma sl_106_19_ok : sliceDirectCheck 32 16 0 R_106 G_106 R_94 G_94 = true := by decide +kernel
lemma sl_106_19 : Slice R_106 G_106 (subcubeFast 32 16) 5 := slice_fast_direct sl_106_19_ok low_94
lemma sl_106_20_ok : sliceDirectCheck 0 48 0 R_106 G_106 R_95 G_95 = true := by decide +kernel
lemma sl_106_20 : Slice R_106 G_106 (subcubeFast 0 48) 7 := slice_fast_direct sl_106_20_ok low_95
lemma sl_106_21_ok : sliceDirectCheck 32 20 0 R_106 G_106 R_96 G_96 = true := by decide +kernel
lemma sl_106_21 : Slice R_106 G_106 (subcubeFast 32 20) 4 := slice_fast_direct sl_106_21_ok low_96
lemma sl_106_22_ok : sliceDirectCheck 64 0 0 R_106 G_106 R_97 G_97 = true := by decide +kernel
lemma sl_106_22 : Slice R_106 G_106 (subcubeFast 64 0) 9 := slice_fast_direct sl_106_22_ok low_97
lemma sl_106_23_ok : sliceDirectCheck 0 64 0 R_106 G_106 R_77 G_77 = true := by decide +kernel
lemma sl_106_23 : Slice R_106 G_106 (subcubeFast 0 64) 9 := slice_fast_direct sl_106_23_ok low_77
lemma sl_106_24_ok : sliceDirectCheck 64 1 0 R_106 G_106 R_98 G_98 = true := by decide +kernel
lemma sl_106_24 : Slice R_106 G_106 (subcubeFast 64 1) 5 := slice_fast_direct sl_106_24_ok low_98
lemma sl_106_25_ok : sliceDirectCheck 0 65 0 R_106 G_106 R_69 G_69 = true := by decide +kernel
lemma sl_106_25 : Slice R_106 G_106 (subcubeFast 0 65) 5 := slice_fast_direct sl_106_25_ok low_69
lemma sl_106_26_ok : sliceDirectCheck 64 2 0 R_106 G_106 R_99 G_99 = true := by decide +kernel
lemma sl_106_26 : Slice R_106 G_106 (subcubeFast 64 2) 5 := slice_fast_direct sl_106_26_ok low_99
lemma sl_106_27_ok : sliceDirectCheck 0 66 0 R_106 G_106 R_70 G_70 = true := by decide +kernel
lemma sl_106_27 : Slice R_106 G_106 (subcubeFast 0 66) 5 := slice_fast_direct sl_106_27_ok low_70
lemma sl_106_28_ok : sliceDirectCheck 64 4 0 R_106 G_106 R_100 G_100 = true := by decide +kernel
lemma sl_106_28 : Slice R_106 G_106 (subcubeFast 64 4) 6 := slice_fast_direct sl_106_28_ok low_100
lemma sl_106_29_ok : sliceDirectCheck 0 68 0 R_106 G_106 R_71 G_71 = true := by decide +kernel
lemma sl_106_29 : Slice R_106 G_106 (subcubeFast 0 68) 5 := slice_fast_direct sl_106_29_ok low_71
lemma sl_106_30_ok : sliceDirectCheck 64 6 0 R_106 G_106 R_101 G_101 = true := by decide +kernel
lemma sl_106_30 : Slice R_106 G_106 (subcubeFast 64 6) 4 := slice_fast_direct sl_106_30_ok low_101
lemma sl_106_31_ok : sliceDirectCheck 64 8 0 R_106 G_106 R_72 G_72 = true := by decide +kernel
lemma sl_106_31 : Slice R_106 G_106 (subcubeFast 64 8) 7 := slice_fast_direct sl_106_31_ok low_72
lemma sl_106_32_ok : sliceDirectCheck 0 72 0 R_106 G_106 R_72 G_72 = true := by decide +kernel
lemma sl_106_32 : Slice R_106 G_106 (subcubeFast 0 72) 7 := slice_fast_direct sl_106_32_ok low_72
lemma sl_106_33_ok : sliceDirectCheck 64 9 0 R_106 G_106 R_73 G_73 = true := by decide +kernel
lemma sl_106_33 : Slice R_106 G_106 (subcubeFast 64 9) 4 := slice_fast_direct sl_106_33_ok low_73
lemma sl_106_34_ok : sliceDirectCheck 0 73 0 R_106 G_106 R_73 G_73 = true := by decide +kernel
lemma sl_106_34 : Slice R_106 G_106 (subcubeFast 0 73) 4 := slice_fast_direct sl_106_34_ok low_73
lemma sl_106_35_ok : sliceDirectCheck 64 10 0 R_106 G_106 R_74 G_74 = true := by decide +kernel
lemma sl_106_35 : Slice R_106 G_106 (subcubeFast 64 10) 4 := slice_fast_direct sl_106_35_ok low_74
lemma sl_106_36_ok : sliceDirectCheck 0 74 0 R_106 G_106 R_74 G_74 = true := by decide +kernel
lemma sl_106_36 : Slice R_106 G_106 (subcubeFast 0 74) 4 := slice_fast_direct sl_106_36_ok low_74
lemma sl_106_37_ok : sliceDirectCheck 64 12 0 R_106 G_106 R_75 G_75 = true := by decide +kernel
lemma sl_106_37 : Slice R_106 G_106 (subcubeFast 64 12) 4 := slice_fast_direct sl_106_37_ok low_75
lemma sl_106_38_ok : sliceDirectCheck 0 76 0 R_106 G_106 R_75 G_75 = true := by decide +kernel
lemma sl_106_38 : Slice R_106 G_106 (subcubeFast 0 76) 4 := slice_fast_direct sl_106_38_ok low_75
lemma sl_106_39_ok : sliceDirectCheck 64 16 0 R_106 G_106 R_102 G_102 = true := by decide +kernel
lemma sl_106_39 : Slice R_106 G_106 (subcubeFast 64 16) 6 := slice_fast_direct sl_106_39_ok low_102
lemma sl_106_40_ok : sliceDirectCheck 0 80 0 R_106 G_106 R_76 G_76 = true := by decide +kernel
lemma sl_106_40 : Slice R_106 G_106 (subcubeFast 0 80) 7 := slice_fast_direct sl_106_40_ok low_76
lemma sl_106_41_ok : sliceDirectCheck 64 32 0 R_106 G_106 R_103 G_103 = true := by decide +kernel
lemma sl_106_41 : Slice R_106 G_106 (subcubeFast 64 32) 6 := slice_fast_direct sl_106_41_ok low_103
lemma sl_106_42_ok : sliceDirectCheck 0 96 0 R_106 G_106 R_35 G_35 = true := by decide +kernel
lemma sl_106_42 : Slice R_106 G_106 (subcubeFast 0 96) 7 := slice_fast_direct sl_106_42_ok low_35
lemma sl_106_43_ok : sliceDirectCheck 64 36 0 R_106 G_106 R_104 G_104 = true := by decide +kernel
lemma sl_106_43 : Slice R_106 G_106 (subcubeFast 64 36) 5 := slice_fast_direct sl_106_43_ok low_104
lemma sl_106_44_ok : sliceDirectCheck 64 40 0 R_106 G_106 R_49 G_49 = true := by decide +kernel
lemma sl_106_44 : Slice R_106 G_106 (subcubeFast 64 40) 4 := slice_fast_direct sl_106_44_ok low_49
lemma sl_106_45_ok : sliceDirectCheck 0 104 0 R_106 G_106 R_49 G_49 = true := by decide +kernel
lemma sl_106_45 : Slice R_106 G_106 (subcubeFast 0 104) 4 := slice_fast_direct sl_106_45_ok low_49
lemma sl_106_46_ok : sliceDirectCheck 64 48 0 R_106 G_106 R_105 G_105 = true := by decide +kernel
lemma sl_106_46 : Slice R_106 G_106 (subcubeFast 64 48) 5 := slice_fast_direct sl_106_46_ok low_105
lemma sl_106_47_ok : sliceDirectCheck 0 112 0 R_106 G_106 R_31 G_31 = true := by decide +kernel
lemma sl_106_47 : Slice R_106 G_106 (subcubeFast 0 112) 6 := slice_fast_direct sl_106_47_ok low_31
set_option maxRecDepth 500000 in
lemma slices_106_ok : btAll (fun o => ∀ p, o = some p → Slice R_106 G_106 p.1 p.2) slices_106 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_106 G_106 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_106_0) (forall_cons (fun _ h => by cases h; exact sl_106_1) (forall_cons (fun _ h => by cases h; exact sl_106_2) (forall_cons (fun _ h => by cases h; exact sl_106_3) (forall_cons (fun _ h => by cases h; exact sl_106_4) (forall_cons (fun _ h => by cases h; exact sl_106_5) (forall_cons (fun _ h => by cases h; exact sl_106_6) (forall_cons (fun _ h => by cases h; exact sl_106_7) (forall_cons (fun _ h => by cases h; exact sl_106_8) (forall_cons (fun _ h => by cases h; exact sl_106_9) (forall_cons (fun _ h => by cases h; exact sl_106_10) (forall_cons (fun _ h => by cases h; exact sl_106_11) (forall_cons (fun _ h => by cases h; exact sl_106_12) (forall_cons (fun _ h => by cases h; exact sl_106_13) (forall_cons (fun _ h => by cases h; exact sl_106_14) (forall_cons (fun _ h => by cases h; exact sl_106_15) (forall_cons (fun _ h => by cases h; exact sl_106_16) (forall_cons (fun _ h => by cases h; exact sl_106_17) (forall_cons (fun _ h => by cases h; exact sl_106_18) (forall_cons (fun _ h => by cases h; exact sl_106_19) (forall_cons (fun _ h => by cases h; exact sl_106_20) (forall_cons (fun _ h => by cases h; exact sl_106_21) (forall_cons (fun _ h => by cases h; exact sl_106_22) (forall_cons (fun _ h => by cases h; exact sl_106_23) (forall_cons (fun _ h => by cases h; exact sl_106_24) (forall_cons (fun _ h => by cases h; exact sl_106_25) (forall_cons (fun _ h => by cases h; exact sl_106_26) (forall_cons (fun _ h => by cases h; exact sl_106_27) (forall_cons (fun _ h => by cases h; exact sl_106_28) (forall_cons (fun _ h => by cases h; exact sl_106_29) (forall_cons (fun _ h => by cases h; exact sl_106_30) (forall_cons (fun _ h => by cases h; exact sl_106_31) (forall_cons (fun _ h => by cases h; exact sl_106_32) (forall_cons (fun _ h => by cases h; exact sl_106_33) (forall_cons (fun _ h => by cases h; exact sl_106_34) (forall_cons (fun _ h => by cases h; exact sl_106_35) (forall_cons (fun _ h => by cases h; exact sl_106_36) (forall_cons (fun _ h => by cases h; exact sl_106_37) (forall_cons (fun _ h => by cases h; exact sl_106_38) (forall_cons (fun _ h => by cases h; exact sl_106_39) (forall_cons (fun _ h => by cases h; exact sl_106_40) (forall_cons (fun _ h => by cases h; exact sl_106_41) (forall_cons (fun _ h => by cases h; exact sl_106_42) (forall_cons (fun _ h => by cases h; exact sl_106_43) (forall_cons (fun _ h => by cases h; exact sl_106_44) (forall_cons (fun _ h => by cases h; exact sl_106_45) (forall_cons (fun _ h => by cases h; exact sl_106_46) (forall_cons (fun _ h => by cases h; exact sl_106_47) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_106_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_106 G_106 c) P_106 := buildPoolsBT_sound slices_106_ok
def bk_106_init : BT (List (List Nat)) := BT.empty
lemma bk_106_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 (0 - 1) xs.toFinset) bk_106_init := trivial
def nodes_106_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_0 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_init 0 nodes_106_0 = true := by decide +kernel
def bk_106_0 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_0
set_option maxRecDepth 500000 in
lemma bk_106_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 0 xs.toFinset) bk_106_0 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_init_ok chk_106_0
def nodes_106_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_1 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_0 1 nodes_106_1 = true := by decide +kernel
def bk_106_1 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_1
set_option maxRecDepth 500000 in
lemma bk_106_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 1 xs.toFinset) bk_106_1 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_0_ok chk_106_1
def nodes_106_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_2 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_1 2 nodes_106_2 = true := by decide +kernel
def bk_106_2 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_2
set_option maxRecDepth 500000 in
lemma bk_106_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 2 xs.toFinset) bk_106_2 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_1_ok chk_106_2
def nodes_106_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_3 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_2 3 nodes_106_3 = true := by decide +kernel
def bk_106_3 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_3
set_option maxRecDepth 500000 in
lemma bk_106_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 3 xs.toFinset) bk_106_3 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_2_ok chk_106_3
def nodes_106_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_4 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_3 4 nodes_106_4 = true := by decide +kernel
def bk_106_4 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_4
set_option maxRecDepth 500000 in
lemma bk_106_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 4 xs.toFinset) bk_106_4 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_3_ok chk_106_4
def nodes_106_5 : List NodeSpec := [([186,111,0,1,3,5],[],[]),([236,145,0,1,4,5],[],[]),([36,29,0,1,4,5],[],[]),([36,30,0,1,2,5],[],[]),([102,29,0,1,4,5],[],[]),([102,30,0,1,2,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_5 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_4 5 nodes_106_5 = true := by decide +kernel
def bk_106_5 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_5
set_option maxRecDepth 500000 in
lemma bk_106_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 5 xs.toFinset) bk_106_5 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_4_ok chk_106_5
def nodes_106_6 : List NodeSpec := [([23,9,1,3,4,5,6],[],[]),([24,9,0,1,3,5,6],[],[]),([29,9,0,1,3,4,5],[],[]),([30,9,0,1,2,3,5],[],[]),([65,63,1,3,4,5,6],[],[]),([61,67,63,0,3,4,6],[],[]),([65,69,1,2,4,5,6],[],[]),([67,70,69,0,2,4,6],[],[]),([61,67,69,0,2,4,6],[],[]),([61,67,71,0,2,3,6],[],[]),([65,71,1,2,3,5,6],[],[]),([91,67,0,2,3,4,6],[],[]),([94,0,2,3,4,5,6],[],[]),([98,97,0,2,3,4,6],[],[]),([100,98,0,2,3,4,6],[],[]),([106,102,0,1,2,4,5],[],[]),([107,102,0,1,2,4,5],[],[]),([29,102,0,1,4,5],[],[]),([29,102,0,1,2,4,5],[],[]),([30,102,0,1,2,5],[],[]),([30,102,0,1,2,4,5],[],[]),([108,102,0,1,2,4,5],[8],[]),([29,102,16,0,1,4,5],[],[]),([30,102,16,0,1,2,5],[8],[]),([26,181,0,1,3,4,5],[0],[]),([182,111,0,1,3,4,5],[],[]),([184,111,0,1,3,4,5],[],[]),([185,111,0,1,3,4,5],[],[0]),([29,111,0,1,3,4,5],[],[]),([30,111,0,1,2,3,5],[],[]),([67,44,154,0,2,4,6],[],[]),([107,96,1,2,3,4,5],[],[]),([29,96,0,1,3,4,5],[],[]),([30,96,0,1,2,3,5],[],[]),([235,145,0,1,2,4,5],[],[0]),([26,39,145,0,1,4,5],[],[]),([238,0,1,2,3,4,5],[],[]),([107,145,1,2,3,4,5],[],[]),([29,145,0,1,3,4,5],[],[0]),([30,145,0,1,2,3,5],[],[0]),([36,28,0,1,2,4,5],[229],[]),([239,0,1,2,3,4,5],[],[]),([240,145,1,2,3,4,5],[],[]),([264,0,1,2,3,4,5],[],[]),([107,149,1,2,3,4,5],[],[]),([29,149,0,1,3,4,5],[],[0]),([30,149,0,1,2,3,5],[],[0]),([102,28,0,1,2,4,5],[125],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_6 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_5 6 nodes_106_6 = true := by decide +kernel
def bk_106_6 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_6
set_option maxRecDepth 500000 in
lemma bk_106_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 6 xs.toFinset) bk_106_6 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_5_ok chk_106_6
def nodes_106_7 : List NodeSpec := [([9,0,1,2,3,4,5,6],[],[]),([10,0,1,2,3,4,5,6],[0,1,2],[]),([12,0,1,2,3,4,5,6],[0,1],[]),([13,0,1,2,3,4,5,6],[0,1],[]),([14,0,1,2,3,4,5,6],[10,11],[]),([15,0,1,2,3,4,5,6],[],[]),([16,9,0,1,3,4,5,6],[12],[]),([17,9,0,1,3,4,5,6],[],[]),([18,9,0,1,2,3,4,5],[],[]),([19,9,0,1,2,3,4,5],[],[]),([20,9,0,1,3,4,5,6],[3],[]),([21,9,0,1,3,4,5,6],[],[]),([22,9,0,1,3,4,5,6],[3],[0]),([25,9,0,1,3,4,5,6],[3],[]),([26,9,0,1,2,3,4,5],[],[]),([27,9,0,1,2,3,4,5],[],[]),([28,9,0,1,2,3,4,5],[],[0]),([31,9,0,1,2,3,4,5],[],[]),([32,9,0,1,2,3,4,5],[],[]),([33,9,0,1,2,3,4,5],[],[]),([35,0,1,2,3,4,5,6],[1,0],[]),([37,0,1,2,3,4,5,6],[1,0],[]),([38,36,0,1,2,4,5,6],[12,18],[]),([39,36,0,1,2,4,5,6],[3,18,17],[]),([41,0,1,3,4,5,6],[22,4,23,24],[]),([42,0,1,2,4,5,6],[25,26],[]),([42,0,1,2,3,4,5,6],[0,1,25,26],[]),([43,0,1,2,3,5,6],[5,4,22,27,28],[]),([44,40,0,2,3,4,5,6],[8],[]),([46,0,1,2,3,4,5,6],[0,1],[]),([47,45,0,2,3,4,5,6],[],[]),([44,45,0,2,3,4,5,6],[],[]),([50,7,0,2,3,4,5,6],[],[]),([52,7,0,2,3,4,5,6],[],[]),([53,7,0,2,3,4,5,6],[37],[]),([54,7,0,2,3,4,5,6],[],[]),([55,7,0,2,3,4,5,6],[],[]),([39,44,7,0,2,4,5,6],[17],[]),([57,0,1,2,3,4,5,6],[],[]),([60,0,1,2,3,4,5,6],[],[]),([64,63,0,1,3,4,5,6],[12,47,48,41],[0]),([66,63,0,1,3,4,5,6],[],[]),([67,63,0,3,4,5,6],[4,49,50,51,13,52],[0]),([61,63,0,1,3,4,5,6],[47,48],[0]),([64,0,1,2,3,4,5,6],[12,0,1,41],[]),([67,63,0,2,3,4,5,6],[51,50,49],[]),([39,63,0,1,3,4,5,6],[12,47,48,57],[0]),([58,63,0,1,3,4,5,6],[12],[]),([64,69,0,1,2,4,5,6],[12,47,48,41],[0]),([70,69,0,1,2,4,5,6],[47,48],[0]),([67,69,0,2,4,5,6],[4,60,61,62,13,51,52],[0]),([58,69,0,1,2,4,5,6],[],[]),([67,69,0,2,3,4,5,6],[10,60,61,62],[0]),([39,69,0,1,2,4,5,6],[12,47,48,41],[0]),([61,69,0,1,2,4,5,6],[12,47,48],[0]),([72,71,0,1,2,3,5,6],[48,47],[]),([73,71,0,1,2,3,5,6],[13,4,47,48,41],[]),([74,71,0,1,2,3,5,6],[52],[]),([67,71,0,2,3,5,6],[4,52,67,51,68,13],[0]),([39,71,0,1,2,3,5,6],[12,47,48,41],[0]),([58,71,0,1,2,3,5,6],[],[]),([61,71,0,1,2,3,5,6],[47,48],[0]),([76,75,0,1,2,3,4,6],[47,48],[]),([39,75,0,1,2,3,4,6],[47,48,41],[]),([76,0,1,2,3,4,5,6],[12,0,1],[]),([61,67,62,0,2,3,4,6],[45],[0]),([65,62,1,2,3,4,5,6],[],[0]),([81,0,1,2,3,4,5,6],[0,1],[]),([82,0,1,2,3,5,6],[52,22,91,92],[]),([65,77,1,2,3,4,5,6],[3],[]),([85,0,1,2,3,4,5,6],[0,1],[]),([86,0,1,2,3,4,5,6],[0,1,103],[]),([67,84,0,2,3,4,5,6],[10],[]),([87,84,0,2,3,4,5,6],[],[]),([39,84,0,1,3,4,5,6],[12,57],[]),([56,84,0,1,3,4,5,6],[57],[]),([67,88,0,2,3,4,5,6],[],[]),([87,88,0,2,3,4,5,6],[],[]),([39,88,0,1,2,4,5,6],[12,41],[]),([90,0,1,2,3,4,5,6],[0,1],[]),([59,67,83,0,2,3,4,6],[],[0]),([61,67,83,0,2,3,4,6],[10],[]),([92,0,1,2,3,4,5,6],[0,1],[]),([91,0,1,2,3,4,5,6],[0,1],[0]),([93,8,0,2,3,4,5,6],[],[0]),([49,93,16,0,3,4,5,6],[],[]),([96,16,1,2,3,4,5,6],[12],[]),([97,16,0,1,2,3,4,6],[13,96,97],[0]),([98,95,0,2,3,4,5,6],[],[0]),([99,0,1,2,3,4,5,6],[0,1],[]),([51,98,0,2,3,4,5,6],[],[0]),([87,98,0,2,3,4,5,6],[],[]),([102,101,0,1,2,4,5,6],[12,122],[]),([103,0,1,2,3,4,5,6],[0,1],[]),([104,0,1,2,3,4,5,6],[1,0],[]),([38,102,0,1,2,4,5,6],[12,122],[]),([39,102,0,1,2,4,5,6],[12,122,123],[]),([105,102,0,1,2,4,5,6],[9,122,123],[]),([28,102,0,1,2,4,5],[125],[0]),([39,102,16,0,1,4,5,6],[123],[]),([28,102,16,0,1,2,4,5],[125],[0]),([110,0,1,2,3,4,5,6],[0,1,126],[]),([111,16,0,1,3,4,5,6],[12,127],[]),([113,0,1,2,3,4,5,6],[0,1],[]),([39,38,16,0,1,4,5,6],[12,84],[]),([49,48,16,1,3,4,5,6],[4],[]),([39,48,16,1,3,4,5,6],[22],[]),([39,114,16,1,3,4,5,6],[],[]),([50,16,0,1,3,4,5,6],[],[]),([87,49,16,0,3,4,5,6],[13],[]),([116,16,0,1,3,4,5,6],[],[]),([117,16,0,1,4,5,6],[57,133,52,22],[]),([117,16,0,1,3,4,5,6],[133,57],[]),([100,16,0,1,2,3,4,6],[13,96,97],[0]),([118,0,1,2,3,4,5,6],[1,0],[]),([119,0,1,2,3,4,5,6],[1,0],[]),([55,16,0,1,3,4,5,6],[12],[]),([39,44,16,0,1,4,5,6],[4,88],[]),([120,0,1,2,3,4,5,6],[1,0],[]),([121,0,1,2,3,4,5,6],[3,13,1,0],[]),([122,16,0,1,2,3,5,6],[135,136],[]),([123,0,1,2,3,4,5,6],[1,0],[]),([124,0,1,2,3,4,5,6],[13],[]),([125,16,0,1,3,4,5,6],[12,96],[]),([61,39,16,0,1,4,5,6],[84,22],[]),([101,0,1,2,3,4,5,6],[0,1],[]),([38,133,0,1,2,4,5,6],[12],[]),([39,38,17,0,1,4,5,6],[12,84],[]),([134,17,1,2,3,4,5,6],[3],[]),([16,39,0,1,3,4,5,6],[12,57],[]),([137,0,1,2,3,4,5,6],[0,1,152],[]),([51,136,0,2,3,4,5,6],[],[]),([44,136,0,2,3,4,5,6],[],[]),([39,138,0,1,2,4,5,6],[12,41],[]),([140,0,1,2,3,4,5,6],[0,1],[]),([96,135,1,2,3,4,5,6],[],[]),([100,135,0,1,2,3,4,6],[97,96],[]),([141,0,1,2,3,4,5,6],[0,1],[]),([142,0,1,2,3,4,5,6],[13],[]),([143,135,0,1,3,4,5,6],[11,22],[]),([145,38,1,2,3,4,5,6],[12],[]),([147,0,1,2,3,4,5,6],[],[]),([87,146,0,2,3,4,5,6],[],[]),([149,38,1,2,3,4,5,6],[12],[]),([152,0,1,3,4,5,6],[162,22,163],[]),([153,38,0,1,3,4,5,6],[115,57],[]),([152,38,0,1,3,4,5,6],[163,162],[]),([154,38,0,1,2,4,5,6],[12],[]),([157,0,1,2,3,4,5,6],[0,1],[]),([158,38,1,2,3,4,5,6],[13],[]),([159,38,0,1,2,4,5,6],[12],[]),([160,0,1,2,3,4,5,6],[0,1],[]),([117,38,0,1,2,4,5,6],[12,115,57],[]),([161,38,0,1,2,3,5,6],[115,57],[]),([162,0,1,2,3,4,5,6],[0,1],[]),([53,38,0,1,2,4,5,6],[12,97],[]),([100,38,0,1,2,3,4,6],[97,96],[]),([54,38,0,1,2,4,5,6],[],[]),([87,47,38,0,2,4,5,6],[13],[]),([163,0,1,2,3,4,5,6],[3,0,1],[]),([122,38,0,1,2,3,5,6],[136,135],[]),([164,0,1,2,3,4,5,6],[13,0,1],[]),([165,38,0,1,2,4,5,6],[12],[]),([166,0,1,2,3,4,5,6],[0,1],[]),([167,38,0,1,2,4,5,6],[12],[]),([170,0,1,2,3,4,5,6],[],[]),([51,169,0,2,3,4,5,6],[],[]),([173,0,1,2,3,4,5,6],[1,0],[]),([158,168,1,2,3,4,5,6],[],[]),([174,0,1,2,3,4,5,6],[],[]),([100,168,0,1,2,3,4,6],[97,96],[]),([175,0,1,2,3,4,5,6],[13],[]),([176,0,1,2,3,4,5,6],[0,1],[]),([179,0,1,2,3,4,5,6],[13],[]),([180,0,1,2,3,4,5,6],[0,1],[]),([61,178,0,1,2,3,4,6],[],[]),([181,0,1,2,3,4,5,6],[0,1],[0]),([19,111,0,1,2,3,4,5],[],[0]),([51,111,0,1,3,4,5,6],[3],[]),([183,111,0,1,3,4,5,6],[11,127],[]),([26,111,0,1,3,4,5],[127,22,0,75],[0]),([28,111,0,1,2,3,4,5],[],[0]),([187,0,1,2,3,4,5,6],[1,0],[]),([188,0,1,2,3,4,5,6],[12,0,1],[]),([189,0,1,2,3,4,5,6],[1,0],[]),([44,154,0,1,2,4,5,6],[3],[0]),([67,154,0,1,2,3,4,6],[],[0]),([190,154,0,1,2,3,4,6],[],[]),([105,154,0,1,2,4,5,6],[9,164],[]),([191,0,1,2,3,4,5,6],[13,22],[]),([134,48,1,2,3,4,5,6],[3],[]),([192,0,1,2,3,4,5,6],[13],[]),([67,44,48,0,2,3,4,6],[],[0]),([193,48,0,1,2,3,4,6],[],[]),([195,0,1,2,3,4,5,6],[13],[]),([196,0,1,2,3,4,5,6],[0,1],[]),([51,194,0,2,3,4,5,6],[11],[]),([44,194,0,2,3,4,5,6],[],[]),([198,0,1,2,3,4,5,6],[0,1],[]),([39,197,0,1,3,4,5,6],[12,57],[]),([39,199,0,1,2,4,5,6],[12,41],[]),([201,200,0,1,2,3,5,6],[47,48,41],[]),([51,200,0,1,2,3,5,6],[180,11],[]),([44,200,0,1,2,3,5,6],[47,48],[]),([39,200,0,1,2,3,5,6],[47,48,41],[]),([202,0,1,2,3,4,5,6],[13],[]),([203,0,1,2,3,4,5,6],[0,1],[]),([206,1,2,3,4,5,6],[192,4,193],[]),([87,205,0,2,3,4,5,6],[112],[]),([207,0,1,2,3,4,5,6],[1,0],[]),([67,50,0,2,3,4,5,6],[],[]),([209,0,1,2,3,4,5,6],[0,1],[]),([210,0,1,2,3,5,6],[5,4,22,197,198],[]),([212,0,1,2,3,4,5,6],[13],[]),([213,0,1,2,3,4,5,6],[0,1],[]),([214,49,0,2,3,4,5,6],[51],[]),([143,49,0,1,3,4,5,6],[13],[]),([215,0,1,2,3,4,5,6],[0,1,202],[]),([160,117,0,1,2,4,5,6],[115,57],[]),([217,0,1,2,3,4,5,6],[0,1],[]),([218,0,1,2,3,4,5,6],[],[]),([219,0,1,2,3,4,5,6],[10,11],[]),([220,96,1,2,3,4,5,6],[13],[]),([221,96,1,2,3,4,5,6],[],[]),([18,96,0,1,2,3,4,5],[],[]),([19,96,0,1,2,3,4,5],[],[]),([26,96,0,1,2,3,4,5],[],[]),([27,96,0,1,2,3,4,5],[],[]),([28,96,0,1,2,3,4,5],[],[0]),([31,96,0,1,2,3,4,5],[],[]),([32,96,0,1,2,3,4,5],[],[]),([33,96,0,1,2,3,4,5],[],[]),([67,53,0,2,3,4,5,6],[10,210],[]),([39,53,0,1,2,4,5,6],[12,97,89],[]),([222,100,0,1,2,3,4,6],[96,97],[]),([223,100,0,1,2,3,4,6],[13,44,96,97],[]),([224,100,0,1,2,3,4,6],[97,96],[]),([39,100,0,1,2,3,4,6],[97,96,89],[]),([223,0,1,2,3,4,5,6],[3,13,1,0],[]),([224,0,1,2,3,4,5,6],[13,0,1],[]),([225,51,0,2,3,4,5,6],[4],[]),([226,0,1,2,3,4,5,6],[0,1],[]),([67,54,0,2,3,4,5,6],[10],[]),([228,0,1,2,3,5,6],[5,4,22,221,222],[]),([230,0,1,2,3,4,5,6],[13],[]),([59,67,47,0,2,3,4,6],[],[]),([214,47,0,2,3,4,5,6],[89],[]),([231,0,1,2,3,4,5,6],[0,1],[]),([36,0,1,2,3,4,5,6],[0,1,229],[]),([232,0,1,2,3,4,5,6],[1,0],[]),([233,0,1,2,3,4,5,6],[0,1],[]),([234,145,0,1,2,3,4,5],[0,97],[0]),([237,145,0,1,2,3,4,5],[1,96],[]),([168,145,1,2,3,4,5,6],[],[]),([220,145,1,2,3,4,5,6],[13],[]),([221,145,1,2,3,4,5,6],[],[]),([18,145,0,1,2,3,4,5],[1,0],[0]),([19,145,0,1,2,3,4,5],[0,1],[]),([39,145,0,1,2,4,5,6],[],[0]),([183,145,0,1,2,4,5,6],[],[]),([26,145,0,1,2,3,4,5],[1,115],[0]),([27,145,0,1,2,3,4,5],[0,57],[]),([28,145,0,1,2,3,4,5],[8],[0]),([31,145,0,1,2,3,4,5],[8],[0]),([32,145,0,1,2,3,4,5],[1,230],[]),([33,145,0,1,2,3,4,5],[0,231],[]),([67,55,0,2,3,4,5,6],[51],[]),([242,0,1,2,3,4,5,6],[3],[]),([225,44,0,2,3,4,5,6],[4],[]),([122,67,44,0,2,3,5,6],[],[]),([39,67,44,0,2,4,5,6],[224],[]),([61,225,0,1,2,3,4,6],[10],[]),([244,0,1,2,3,4,5,6],[13,0,1],[]),([39,243,0,1,3,4,5,6],[3,57],[]),([245,0,1,2,3,4,5,6],[3,1,0],[]),([246,0,1,2,3,4,5,6],[1,0],[]),([39,193,0,1,2,4,5,6],[3,224],[]),([122,193,0,1,2,3,5,6],[136,135],[]),([247,122,0,1,2,3,5,6],[136,135,245],[]),([39,122,0,1,2,3,5,6],[136,135,245],[]),([248,67,0,1,2,3,4,6],[13],[]),([167,67,0,1,2,3,4,6],[51],[]),([249,67,0,1,2,3,4,6],[13],[]),([250,0,1,2,3,4,5,6],[],[]),([251,0,1,2,3,4,5,6],[0,1,249],[]),([252,0,1,2,3,4,5,6],[0,1,89],[]),([171,39,0,1,3,4,5,6],[12,57],[]),([254,0,1,2,3,4,5,6],[10,11,0,1],[]),([220,65,1,2,3,4,5,6],[9],[]),([221,65,1,2,3,4,5,6],[],[]),([255,39,1,2,3,4,5,6],[47,48,41],[]),([206,39,1,2,3,4,5,6],[192,193],[]),([55,39,0,1,3,4,5,6],[12,57],[]),([257,39,0,1,2,3,4,6],[97,96,89],[]),([260,0,1,2,3,4,5,6],[1,0],[]),([262,0,1,2,3,4,5,6],[],[]),([249,39,0,1,2,4,5,6],[45],[]),([102,0,1,2,3,4,5,6],[0,1,125],[]),([263,149,0,1,2,3,4,5],[1,57,41],[]),([168,149,1,2,3,4,5,6],[],[]),([19,149,0,1,2,3,4,5],[0,1,41],[]),([28,149,0,1,2,3,4,5],[8],[0]),([266,0,1,2,3,4,5,6],[0,1,261],[]),([268,0,1,2,3,4,5,6],[0,1],[]),([270,0,1,2,3,4,5,6],[13],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_7 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_6 7 nodes_106_7 = true := by decide +kernel
def bk_106_7 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_7
set_option maxRecDepth 500000 in
lemma bk_106_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 7 xs.toFinset) bk_106_7 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_6_ok chk_106_7
def nodes_106_8 : List NodeSpec := [([8,0,1,2,3,4,5,6],[3,4,5,6,7,8,9,10,11,0,1],[0]),([11,7,0,1,2,3,4,5,6],[3,12,13,14,15],[0]),([9,0,1,2,3,4,5,6],[13,12,3,8,9,11,10,1,0],[0]),([9,7,0,1,2,3,4,5,6],[3,16,12,13],[]),([34,0,1,2,3,4,5,6],[3,17,4,5,16,9,10,11,0,18],[0]),([36,0,1,2,3,4,5,6],[18,19,13,12,3,1,0,17,16,11,10,20,21],[0]),([36,7,0,1,2,3,4,5,6],[3,8,12,13,15,14,21],[]),([40,0,1,2,3,4,5,6],[3,22,4,5,16,8,9,0,1,29,30,31],[0]),([45,0,1,2,3,4,5,6],[11,22,32,13,12,33,29,34,30,16,8,9,0,1],[0]),([45,7,0,1,2,3,4,5,6],[3,10,33],[]),([16,7,0,1,2,3,4,5,6],[3,13,14,15,16,4],[0]),([17,7,0,1,2,3,4,5,6],[3,13,15,14,16,4],[0]),([38,7,0,1,2,3,4,5,6],[3,13,15,14,8,17,4],[0]),([48,7,0,1,2,3,4,5,6],[3,13,10,11],[]),([49,7,0,2,3,4,5,6],[3,12,4,5,13,35,36,16,22],[0]),([51,7,0,2,3,4,5,6],[13,38,39,40,16,22,12,3],[0]),([47,7,0,2,3,4,5,6],[3,12,4,5,17,13,8,18],[0]),([44,7,0,2,3,4,5,6],[13,17,41,42,18,3],[0]),([39,7,0,1,2,3,4,5,6],[3,43,13,15,14,17],[0]),([56,7,0,1,2,3,4,5,6],[3,16,13,15,14,17],[0]),([58,7,0,1,2,3,4,5,6],[3,44,11],[]),([59,7,0,1,2,3,4,5,6],[3,16,13,15,14],[0]),([61,7,0,1,2,3,4,5,6],[3,45,11,15,14],[]),([63,0,1,3,4,5,6],[12,13,41,53,51,54,55,56],[0]),([63,0,1,2,3,4,5,6],[51,12,13,53,54,3,1,0,41,56,8,11,10,55],[0]),([68,0,1,3,4,5,6],[12,13,16,58,22,44,59,48,57],[]),([69,0,1,2,4,5,6],[12,13,41,63,51,64,60,65],[0]),([69,0,1,2,3,4,5,6],[41,12,13,63,3,16,11,10,0,1,51,66,60,64,65],[0]),([71,0,1,2,3,5,6],[12,13,41,51,69,70,71,72],[0]),([75,0,1,2,3,4,6],[12,13,41,11,51,69,47,73,74,22,32,75,76],[0]),([75,0,1,2,3,4,5,6],[11,12,13,22,32,3,41,77,16,8,9,0,1,78,73],[0]),([67,62,0,2,3,4,5,6],[4,52,78,10,51,79,13],[0]),([39,62,0,1,2,3,4,5,6],[43,12,47,48,58,44,80,41],[0]),([58,62,0,1,2,3,4,5,6],[11,44,81,12,58,82],[0]),([61,62,0,1,2,3,4,5,6],[45,11,12,47,48,22,32,80],[0]),([7,0,1,2,3,4,5,6],[3,46,12,16],[]),([78,0,1,2,3,4,5,6],[4,51,12,3,52,13,87,88],[]),([79,0,1,2,3,4,5,6],[4,89,12,3,90,16,0,1,52],[]),([80,0,1,2,3,4,5,6],[4,22,12,52,3,9,0,1,16,8,13,93,94,95],[0]),([16,77,0,1,2,3,4,5,6],[4,13,96,97],[]),([38,77,0,1,2,3,4,5,6],[4,13,97,96],[]),([48,77,0,1,2,3,4,5,6],[4,13,98],[]),([49,77,0,2,3,4,5,6],[4,51,13,52,99,88],[]),([47,77,0,2,3,4,5,6],[4,89,90,52],[]),([39,77,0,1,2,3,4,5,6],[4,13,51,97,96,89],[0]),([58,77,0,1,2,3,4,5,6],[13,4],[]),([61,77,0,1,2,3,4,5,6],[13,4,97,96,10,11],[]),([84,0,1,2,3,4,5,6],[12,104,105,3,1,106,13,8,11,10,0],[0]),([88,0,1,2,3,4,5,6],[41,12,3,107,13,16,11,10,0,1,66],[0]),([89,0,1,2,3,4,5,6],[12,11,32,3,22,13,16,8,9,0,1,108,109,110],[0]),([67,83,0,2,3,4,5,6],[3,4,5,10,108,111,109,13],[0]),([87,83,0,2,3,4,5,6],[112,13,113,114,109,3],[0]),([39,83,0,1,2,3,4,5,6],[43,12,47,48,80,41],[0]),([56,83,0,1,2,3,4,5,6],[12,16,47,48,115,57,41],[0]),([58,83,0,1,2,3,4,5,6],[12,44,11,82,57],[]),([59,83,0,1,2,3,4,5,6],[12,16,47,48,115,57],[0]),([61,83,0,1,2,3,4,5,6],[45,12,11,47,48,80],[0]),([8,16,0,1,2,3,4,5,6],[13,51,3,6,7],[0]),([93,16,0,1,2,3,4,5,6],[3,12,4,57,119,13,96,97],[0]),([95,16,0,1,2,3,4,5,6],[3,4,44,13,96,97],[0]),([98,0,1,2,3,4,5,6],[3,4,5,12,0,1,120,121,13,8,9,10,11],[0]),([98,16,0,1,2,3,4,5,6],[4,13,12,119,57,120,121],[0]),([101,0,1,2,3,4,5,6],[123,124,43,122,3,13,41,11,10,0],[0]),([101,16,0,1,2,3,4,5,6],[123,8,43,41,119,57,122],[0]),([102,0,1,2,3,4,5,6],[123,16,12,122,3,13,9,11,10,0],[0]),([102,16,0,1,2,3,4,5,6],[123,8,12,16,119,57,122],[0]),([109,0,1,2,3,4,5,6],[11,44,32,127,128,13,3,8,9,0,1],[0]),([109,16,0,1,2,3,4,5,6],[44,10,11,127,128],[0]),([112,0,1,2,3,4,5,6],[11,44,16,12,32,3,13,0,1,127,128,8,9],[0]),([112,16,0,1,2,3,4,5,6],[10,16,12,119,57,11,44,127,128,22],[]),([38,16,0,1,2,3,4,5,6],[123,16,41,119,80],[0]),([48,16,1,2,3,4,5,6],[22,16,75,10,44,127,128,12],[0]),([48,16,0,1,2,3,4,5,6],[11,12,16,10,129,82,127,128],[0]),([114,16,1,2,3,4,5,6],[12,44,75,127,128,4],[0]),([49,16,0,1,3,4,5,6],[4,12,13,52,130,131,16],[0]),([49,16,0,1,2,3,4,5,6],[3,57,12,13,51,132,130,131],[]),([115,16,0,1,3,4,5,6],[4,52,57,134,16,22],[0]),([51,16,0,1,2,3,4,5,6],[13,12,3,4,44,96,97],[0]),([47,16,0,1,2,3,4,5,6],[89,3,4,119,57,80],[]),([44,16,0,1,2,3,4,5,6],[13,16,119,57,96,97],[0]),([67,16,0,1,2,3,4,5,6],[3,58,119,57,13,10,11,129,82,22,4],[0]),([87,16,0,1,2,3,4,5,6],[13,16,96,97],[0]),([39,16,0,1,3,4,5,6],[122,43,12,123,8,137,4,16],[0]),([39,16,0,1,2,3,4,5,6],[123,12,43,119,80,16,122],[0]),([56,16,0,1,3,4,5,6],[16,123,41,58,122,22,4],[]),([61,16,0,1,2,3,4,5,6],[45,11,119,57,80,22],[0]),([127,0,2,3,4,5,6],[12,16,58,3,51,22,44,140,48,57],[]),([127,0,1,2,3,4,5,6],[3,51,12,16,5,140,57],[]),([128,0,2,3,4,5,6],[12,13,16,58,22,44,141,48,57],[]),([129,0,1,2,4,5,6],[12,51,58,16,4,22,44,142,48,57],[]),([129,0,1,2,3,4,5,6],[12,16,58,143,1,0,142,3,13,11,10,4,51,22,44,48,57],[]),([130,0,1,2,3,5,6],[12,51,58,4,16,22,44,144,48,57],[]),([131,0,1,2,3,4,6],[12,51,16,58,4,11,44,145,48,57],[]),([16,0,1,2,3,4,5,6],[138,16,12,3,13],[]),([132,0,1,2,3,4,5,6],[3,51,4,12,147,57,13],[]),([133,0,1,2,3,4,5,6],[43,12,58,3,13,11,10,0,1,148,51,22],[0]),([38,17,0,1,2,3,4,5,6],[16,8,41,115,57,80],[0]),([49,17,0,1,3,4,5,6],[4,16,52,51,149,57],[]),([47,17,0,1,2,3,4,5,6],[89,3,4,12,115,57,80],[0]),([39,17,0,1,3,4,5,6],[41,16,58,150,43,4,84,148,51,22],[0]),([136,0,1,2,3,4,5,6],[12,3,5,153,154,13,8,9,10,11,0,1],[0]),([138,0,1,2,3,4,5,6],[41,12,155,3,13,16,11,10,0,1,4,66],[0]),([139,0,1,2,3,4,5,6],[11,12,22,32,3,13,16,8,9,0,1,4,44,156,127],[0]),([48,135,1,2,3,4,5,6],[22,12,75,4,44,156,127],[]),([51,135,0,1,2,3,4,5,6],[12,13,44,97,96],[0]),([44,135,0,1,2,3,4,5,6],[12,13,47,48,97,96],[0]),([87,135,0,1,2,3,4,5,6],[12,13,112,97,96],[0]),([39,135,0,1,2,3,4,5,6],[12,8,43,47,48,80,41],[0]),([61,135,0,1,2,3,4,5,6],[45,12,11,16,47,48,80,22],[0]),([34,38,0,1,2,3,4,5,6],[41,13,89,80,84,18,17],[0]),([144,38,0,1,2,3,4,5,6],[3,4,80,84,13,41,97,96],[0]),([146,0,1,2,3,4,5,6],[3,4,5,41,12,16,13,9,10,11,0,1,66],[0]),([101,38,0,1,2,3,4,5,6],[41,16,43,80,84,122,123],[0]),([148,38,0,1,2,3,4,5,6],[80,84,16,41,115,57],[0]),([150,0,1,2,3,4,5,6],[41,8,12,160,3,13,161,9,10,11,1,0,66],[0]),([151,0,1,2,3,4,5,6],[11,164,22,45,16,32,13,3,9,0,165,166],[0]),([151,38,0,1,2,3,4,5,6],[41,10,45,80,84,165,164],[0]),([155,0,1,2,3,4,5,6],[11,41,22,8,12,32,3,13,16,9,0,1],[]),([48,38,0,1,2,3,4,5,6],[11,8,10,82,129,167],[0]),([49,38,0,1,2,3,4,5,6],[3,51,4,132,57],[]),([156,38,0,1,2,3,4,5,6],[41,13,80,97,96],[0]),([115,38,0,1,2,3,4,5,6],[41,3,168,80,115,57],[0]),([51,38,0,1,2,3,4,5,6],[13,41,166,97,96],[0]),([47,38,0,1,2,4,5,6],[4,12,13,52,80,84,8,41],[0]),([67,38,0,1,2,3,4,5,6],[3,41,168,80,13,11,10,82,129,4],[0]),([87,38,0,1,2,3,4,5,6],[13,41,97,96],[0]),([39,38,0,1,2,4,5,6],[80,84,12,16,43,169,4,8,51,41,22],[0]),([58,38,0,1,2,3,4,5,6],[11,44,82,57],[]),([59,38,0,1,2,3,4,5,6],[41,16,80,115,57],[0]),([169,0,1,2,3,4,5,6],[12,3,170,5,16,13,9,10,11,171],[0]),([171,0,1,2,3,4,5,6],[172,12,173,3,13,11,10,174,4,0],[]),([172,0,1,2,3,4,5,6],[11,12,32,22,175,3,13,176,16,8,9,0,1],[]),([156,168,0,1,2,3,4,5,6],[12,13,48,47,97,96],[0]),([51,168,0,1,2,3,4,5,6],[12,13,175,97,96],[0]),([87,168,0,1,2,3,4,5,6],[12,13,112,97,96],[0]),([58,168,0,1,2,3,4,5,6],[12,44,11,82,57],[]),([59,168,0,1,2,3,4,5,6],[12,16,47,48,115,57],[0]),([177,48,0,1,2,3,4,5,6],[11,3,12,4],[]),([178,0,1,2,3,4,5,6],[3,4,5,178,12,179,16,8,9,13,0,1,11],[0]),([178,48,0,1,2,3,4,5,6],[4,13,12,11],[]),([111,0,1,2,3,4,5,6],[22,75,10,12,11,127,3,13,8,1,0],[0]),([154,0,1,2,3,4,5,6],[165,10,12,11,164,1,0,3,13,16,9],[0]),([154,48,0,1,2,3,4,5,6],[11,8,12,10,82,129],[]),([49,48,0,1,2,3,4,5,6],[3,51,4],[0]),([51,48,0,1,2,3,4,5,6],[13,11,22,10,16],[0]),([47,48,0,1,2,3,4,5,6],[3,89,4,12,82,129],[0]),([44,48,0,1,2,3,4,5,6],[13,11,10,82,129,8],[0]),([67,48,0,1,2,3,4,6],[4,22,180,12,13,82,181],[0]),([39,48,0,1,2,3,4,5,6],[11,43,22,10,82,129,167],[0]),([58,48,0,1,2,3,4,6],[11,44,12,32,16,10,127,82,4],[]),([61,48,0,1,2,3,4,6],[11,22,32,12,8,167,10,4,69,82],[0]),([194,0,1,2,3,4,5,6],[12,3,5,11,183,184,16,8,9,13,0,1],[0]),([197,0,1,2,3,4,5,6],[22,12,75,3,13,8,1,0,4,185,127],[0]),([199,0,1,2,3,4,5,6],[41,12,186,3,13,16,0,1,4,66],[0]),([200,0,1,2,3,5,6],[12,75,41,4,69,187,136,52],[0]),([51,114,0,1,2,3,4,5,6],[12,13,10,11,188,97,96],[0]),([44,114,0,1,2,3,4,5,6],[12,13,47,48,188,97,96],[0]),([39,114,0,1,2,3,4,5,6],[43,12,47,48,58,80,41],[0]),([204,0,1,2,3,4,5,6],[51,4,3,12,13,190,88,191],[]),([205,0,1,2,3,4,5,6],[3,4,5,194,12,89,0,51,9,10,11,1,195],[0]),([50,0,1,2,3,4,5,6],[51,196,0,1,88,195,12,3,9,10,11],[0]),([208,0,1,2,3,4,5,6],[3,22,4,5,9,0,1,12,8,199,127],[0]),([211,0,1,2,3,4,5,6],[51,32,88,199,12,8,9,0,1],[0]),([67,49,0,2,3,4,5,6],[3,4,5,16,22,13,51,10,44,199,127],[0]),([87,49,0,2,3,4,5,6],[51,13,75,88,199,3,112],[0]),([39,49,0,1,2,3,4,5,6],[3,13,51,132,57,194],[]),([61,49,0,1,2,3,4,5,6],[51,3,132,57,22],[0]),([158,0,1,2,3,4,5,6],[13,58,16,57,1,203,12,8,11,10,22,0],[0]),([159,0,1,2,3,4,5,6],[89,16,58,12,11,10,0,1,90,22],[0]),([216,0,1,2,3,4,5,6],[4,3,12,52,16,13,1,0,8,11,10,22,205,57],[0]),([49,0,1,2,3,4,5,6],[3,51,4,13,5,206,12],[]),([117,0,1,2,4,5,6],[43,4,58,51,22,44,207,57],[0]),([117,0,1,2,3,4,5,6],[43,58,12,3,13,11,10,0,1,4,148,51,22,44,207,57],[0]),([161,0,1,2,3,5,6],[52,16,43,58,22,44,57,208,51],[0]),([96,0,1,2,3,4,5,6],[13,12,8,9,11,10,1,0,3],[0]),([53,0,1,2,3,4,5,6],[89,211,12,90,3,16,11,10,0,1,212],[0]),([100,0,1,2,3,4,6],[13,89,11,213,51,188,214,215,22,32],[0]),([100,0,1,2,3,4,5,6],[11,44,22,32,13,0,1,127,216,12,16,8,9],[0]),([67,51,0,2,3,4,5,6],[22,13,75,44,127,216,4,10],[0]),([39,51,0,1,2,3,4,5,6],[13,8,3,43,97,96,44,89],[0]),([61,51,0,1,2,3,4,5,6],[13,45,11,97,96,22],[]),([134,0,1,2,3,4,5,6],[89,4,3,12,90,1,0],[0]),([54,0,1,2,3,4,5,6],[89,220,90,12,3,9,10,11,1,0],[0]),([227,0,1,2,3,4,5,6],[3,223,4,22,5,9,12,16,0],[0]),([229,0,1,2,3,4,5,6],[11,32,89,22,13,3,12,16,8,9,0,1,90],[0]),([67,47,0,2,3,4,5,6],[3,4,5,8,224,13,225,10,226],[0]),([87,47,0,2,3,4,5,6],[89,13,227,90,3,112],[0]),([58,47,0,1,2,3,4,5,6],[3,44,11,82,57],[]),([59,47,0,1,2,3,4,5,6],[89,3,80,115,57],[0]),([145,0,1,2,3,4,5,6],[13,1,0,16,12,9,11,10,3],[0]),([55,0,1,2,3,4,5,6],[51,232,233,12,1,0,88,3,16,11,10,234],[0]),([241,0,1,2,3,4,5,6],[11,22,235,13,32,236,12,16,8,9,0,1,237],[0]),([67,44,0,2,3,4,5,6],[238,226,13,45,224,4,51],[0]),([39,44,0,1,2,4,5,6],[51,16,80,88,239,43,8,22,84],[0]),([58,44,0,1,2,3,4,5,6],[13,44,11,82,57],[]),([225,0,1,2,3,4,5,6],[4,3,52,241,10,1,0,242,16,8,13,11],[0]),([243,0,1,2,3,4,5,6],[22,75,12,3,13,1,0,127,243,8,4,44],[0]),([193,0,1,2,3,4,5,6],[244,226,3,13,1,0,224,12,16,4],[0]),([193,67,0,1,2,3,4,5,6],[3,13,8,10,82,129,244,226,224,11],[0]),([122,0,1,2,3,5,6],[52,75,245,246,136,247],[0]),([122,67,0,1,2,3,5,6],[5,22,4,136,245,246,9],[0]),([39,67,0,1,2,3,4,5,6],[43,3,13,10,11,82,129,58,80,224,22],[0]),([59,67,0,1,2,3,4,6],[51,32,13,88,82],[0]),([61,67,0,1,2,3,4,6],[11,32,224,13,8,22,10,82,51],[0]),([214,0,1,2,3,4,5,6],[13,250,112,251,252,16,8,1,0],[0]),([125,0,1,2,3,4,5,6],[51,75,88,12,253,8,1,0,89,254],[0]),([165,0,1,2,3,4,5,6],[89,255,12,90,16,0,1],[0]),([39,87,0,1,2,3,4,5,6],[13,43,51,97,96,89],[0]),([101,39,0,1,2,3,4,5,6],[43,123,12,41,80,57,122],[0]),([253,39,0,1,2,3,4,5,6],[80,57,12,43,47,48,41],[0]),([65,0,1,2,3,4,5,6],[43,148,13,3,9,10,11,1,0],[0]),([205,39,0,1,2,3,4,5,6],[43,194,13,89,51,80,57,195],[0]),([256,39,0,1,2,3,4,5,6],[3,44,80,57,13,43,97,96,89],[0]),([258,0,1,2,3,4,5,6],[3,4,5,43,13,16,12,8,9,10,11,0,1],[]),([259,0,1,2,3,4,5,6],[11,32,22,44,0,1,127,257,12,13,3,9],[0]),([259,39,0,1,2,3,4,5,6],[44,10,45,80,57,11,257,127,258],[]),([261,0,1,2,3,4,5,6],[11,32,43,16,8,12,13,3,9,0,1,148,44],[0]),([61,39,0,1,2,4,5,6],[22,75,16,10,44,80,84,51,8],[0]),([149,0,1,2,3,4,5,6],[16,58,57,1,3,13,12,11,10,22,0],[0]),([265,0,1,2,3,4,5,6],[3,51,4,16,5,260,12,13],[]),([248,0,1,2,3,4,5,6],[16,58,57,11,262,1,3,13,8,12,0],[0]),([267,0,1,2,3,4,5,6],[3,51,16,4,5,12,263,57],[]),([167,0,1,2,3,4,5,6],[43,58,12,11,3,13,8,0,1,148,51,44],[0]),([249,0,1,2,3,4,5,6],[45,11,3,13,264,265,16,9,1,0],[0]),([269,0,1,2,3,4,5,6],[3,4,5,45,13,12,16,10,9,8,0,1,265],[0]),([143,0,1,2,3,4,5,6],[45,22,265,12,1,0,75],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_8 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_7 8 nodes_106_8 = true := by decide +kernel
def bk_106_8 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_8
set_option maxRecDepth 500000 in
lemma bk_106_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 8 xs.toFinset) bk_106_8 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_7_ok chk_106_8
def nodes_106_9 : List NodeSpec := [([7,0,1,2,3,4,5,6],[46,17,3,13,12,14,29,15,16,8,10,0],[0]),([62,0,1,2,3,4,5,6],[12,13,83,41,51,84,85,77,10,0,86,16],[0]),([77,0,1,2,3,4,5,6],[13,100,89,12,51,101,93,102,16,8,9,10,0,1],[0]),([83,0,1,2,3,4,5,6],[12,116,41,13,3,117,108,0,1,118,16,8,9,10],[0]),([16,0,1,2,3,4,5,6],[123,138,16,12,139,44,119,13,8,10,1,0],[0]),([126,0,1,2,3,4,5,6],[12,16,58,44,84,4,51,146,0,48,13,9,10,57],[0]),([17,0,1,2,3,4,5,6],[16,58,44,43,12,51,57,0,1,151,13,8,9,10],[0]),([135,0,1,2,3,4,5,6],[12,157,41,16,4,44,47,0,1,158,159,13,8,9,10],[0]),([38,0,1,2,3,4,5,6],[41,168,8,80,166,12,1,0,84,13,16,10],[0]),([168,0,1,2,3,4,5,6],[12,84,177,4,175,13,16,9,10,0,80],[0]),([48,0,1,2,3,4,5,6],[10,180,167,22,11,82,12,182,13,16,8,0],[0]),([114,0,1,2,3,4,5,6],[12,180,41,4,22,9,0,1,47,189,82,13,16,8],[0]),([49,0,1,2,3,4,5,6],[200,3,4,16,13,194,51,201,44,132,12,8,10,1,0],[0]),([156,0,1,2,3,4,5,6],[13,16,58,44,89,57,1,0,204,12,8],[0]),([115,0,1,2,3,4,5,6],[16,58,44,13,3,43,84,4,57,9,0,209,12,10],[0]),([51,0,1,2,3,4,5,6],[13,217,89,16,218,44,219,10,12,8,9,0,1],[0]),([47,0,1,2,3,4,5,6],[89,3,228,8,4,80,13,1,0,84,225,12,16,10],[0]),([44,0,1,2,3,4,5,6],[13,84,240,51,235,80,12,16,9,10,0],[0]),([67,0,1,2,3,4,5,6],[10,180,3,224,4,22,82,13,248,0,12,16,8,1],[0]),([87,0,1,2,3,4,5,6],[13,180,89,51,256,82,12,16,8,9,0,1],[0]),([39,0,1,2,3,4,5,6],[43,259,80,44,8,16,84,1,0,12,13,10],[0]),([56,0,1,2,3,4,5,6],[16,84,58,44,51,12,13,9,10,0,80],[0]),([58,0,1,2,3,4,5,6],[44,11,180,81,127,12,82,13,8,1,0],[0]),([59,0,1,2,3,4,5,6],[16,58,10,43,51,57,0,1,82,12,13,8,9],[0]),([61,0,1,2,3,4,5,6],[45,180,11,80,10,8,22,1,0,84,12,13,16],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_9 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_8 9 nodes_106_9 = true := by decide +kernel
def bk_106_9 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_9
set_option maxRecDepth 500000 in
lemma bk_106_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 9 xs.toFinset) bk_106_9 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_8_ok chk_106_9
def nodes_106_10 : List NodeSpec := [([0,1,2,3,4,5,6],[84,9,1,10,0],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_106_10 : checkNodesBT W_106 G_106 fmask_106 P_106 autos_106 bk_106_9 10 nodes_106_10 = true := by decide +kernel
def bk_106_10 : BT (List (List Nat)) := buildBucketsBT W_106 nodes_106_10
set_option maxRecDepth 500000 in
lemma bk_106_10_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_106 10 xs.toFinset) bk_106_10 :=
  buildBucketsBT_sound (by decide) gp_106 W_106_ok P_106_ok autos_106_ok bk_106_9_ok chk_106_10
set_option maxRecDepth 500000 in
lemma root_106_ok : forestRootCheck R_106 G_106 [(VAR 0,28,29),(VAR 1,28,30),(VAR 2,25,29),(VAR 3,21,29),(VAR 4,13,29),(VAR 5,3,35),(VAR 6,21,85)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_106_in : bucketContainsBT bk_106_10 R_106 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_106 : Lower R_106 G_106 11 := lower_of_forestBT root_106_ok bk_106_10_ok root_106_in
def G_107 : Nat := 0xffffe000e0c0e000cc00c00000000000
def R_107 : List Nat := varsOf 127
lemma low_107_ok : carryOK [(4,5),(3,5),(2,3),(1,5),(0,6)] R_107 G_107 R_106 G_106 = true := by decide +kernel
lemma low_107 : Lower R_107 G_107 11 := carry_of low_107_ok low_106
lemma low_root : Lower (varsOf 127) 340281717953388960392060468406119301120 11 := by
  have e : G_107 = 340281717953388960392060468406119301120 := by decide +kernel
  have h : Lower (varsOf 127) G_107 11 := low_107
  rw [e] at h; exact h
def wit : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩]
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
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953388960392060468406119301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953388960392060468406119301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨⟨wit, wo⟩, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · intro s hs
    exact exact_lower7 340281717953388960392060468406119301120 (by decide) (by decide) (by decide) 11 low_root s hs
end PEqualNP.Outside.V_meta_109511__k11
theorem PEqualNP.Outside.V_meta_109511__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953388960392060468406119301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953388960392060468406119301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := PEqualNP.Outside.V_meta_109511__k11.finish
