import Mathlib
import PEqualNP.Defs
-- The generic lemmas below come from the merged file PEqualNP/Outside/V_meta_76609__k9.lean.
namespace PEqualNP.Outside.V_meta_114236__k11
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
def G_1 : Nat := 0xeeaacc88eeaacc88eeaacc88eeaacc88
def R_1 : List Nat := varsOf 27
lemma low_1_ok : carryOK [(3,4),(2,3)] R_1 G_1 R_0 G_0 = true := by decide +kernel
lemma low_1 : Lower R_1 G_1 4 := carry_of low_1_ok low_0
def G_2 : Nat := 0xeaaac888eaaac888eaaac888eaaac888
def R_2 : List Nat := varsOf 31
lemma low_2_ok : liftCheck 0 4 R_2 G_2 R_1 G_1 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_2 : Lower R_2 G_2 5 := lift_of low_2_ok low_1
def G_3 : Nat := 0xfcccccccf0c0c0c0fcccccccf0c0c0c0
def R_3 : List Nat := varsOf 62
lemma low_3_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_3 G_3 R_2 G_2 = true := by decide +kernel
lemma low_3 : Lower R_3 G_3 5 := carry_of low_3_ok low_2
def G_4 : Nat := 0xa8888888a0808080a8888888a0808080
def R_4 : List Nat := varsOf 63
lemma low_4_ok : liftCheck 0 1 R_4 G_4 R_3 G_3 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_4 : Lower R_4 G_4 6 := lift_of low_4_ok low_3
def G_5 : Nat := 0xeaeae0e0eaeae0e0eaeae0e0eaeae0e0
def R_5 : List Nat := varsOf 23
lemma low_5_ok : carryOK [(3,4),(1,2)] R_5 G_5 R_0 G_0 = true := by decide +kernel
lemma low_5 : Lower R_5 G_5 4 := carry_of low_5_ok low_0
def G_6 : Nat := 0xeac8e0c0eac8e0c0eac8e0c0eac8e0c0
def R_6 : List Nat := varsOf 31
lemma low_6_ok : liftCheck 0 8 R_6 G_6 R_5 G_5 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_6 : Lower R_6 G_6 5 := lift_of low_6_ok low_5
def G_7 : Nat := 0xfcccf0c0fc00f000fcccf0c0fc00f000
def R_7 : List Nat := varsOf 62
lemma low_7_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_7 G_7 R_6 G_6 = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 5 := carry_of low_7_ok low_6
def G_8 : Nat := 0xfeeefaeafeaafaaafeeefaeafeaafaaa
def R_8 : List Nat := varsOf 63
lemma low_8_ok : liftCheck 1 0 R_8 G_8 R_7 G_7 [(VAR 0,0,1)] = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 6 := lift_of low_8_ok low_7
def G_9 : Nat := 0xfcccf0c0fcccf0c0fcccf0c0fcccf0c0
def R_9 : List Nat := varsOf 30
lemma low_9_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_9 G_9 R_0 G_0 = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 4 := carry_of low_9_ok low_0
def G_10 : Nat := 0xfaaafa00faaafa00faaafa00faaafa00
def R_10 : List Nat := varsOf 29
lemma low_10_ok : carryOK [(3,4),(1,3)] R_10 G_10 R_0 G_0 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 4 := carry_of low_10_ok low_0
def G_11 : Nat := 0xeeeeaa00eeeeaa00eeeeaa00eeeeaa00
def R_11 : List Nat := varsOf 27
lemma low_11_ok : carryOK [(2,4),(1,4)] R_11 G_11 R_0 G_0 = true := by decide +kernel
lemma low_11 : Lower R_11 G_11 4 := carry_of low_11_ok low_0
def G_12 : Nat := 0xeeeec0c0eeeec0c0eeeec0c0eeeec0c0
def R_12 : List Nat := varsOf 23
lemma low_12_ok : carryOK [(3,4),(2,4),(1,4),(0,1)] R_12 G_12 R_0 G_0 = true := by decide +kernel
lemma low_12 : Lower R_12 G_12 4 := carry_of low_12_ok low_0
def G_13 : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def R_13 : List Nat := varsOf 15
lemma low_13_ok : carryOK [(1,3),(0,2)] R_13 G_13 R_0 G_0 = true := by decide +kernel
lemma low_13 : Lower R_13 G_13 4 := carry_of low_13_ok low_0
def G_14 : Nat := 0xfeeefac0feeefac0feeefac0feeefac0
def R_14 : List Nat := varsOf 31
def pos_14 : List Nat := [6,9,6,7,11,12,6,12,9,17,17,6,9,18,12,12,7,21,12,26,18,11,26,21,28,28]
def neg_14 : List Nat := [4,8,5,5,10,8,2,4,1,1,0,3,3,2,24,20,3,20,5,10,16,3,24,5,24,20]
def fmask_14 : Nat := fullMask 26
def base_14 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xa3171a,0xa51b0c),(0xcccccccccccccccccccccccccccccccc,0x79285d,0x293850),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x387c8ed,0x286808d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x36cd1b2,0x1484032),(0xffff0000ffff0000ffff0000ffff0000,0x3da2600,0x352c000)]
def steps_14 : List (Nat × Nat × Nat) := [(1,0,1),(2,5,4),(1,0,3)]
def W_14 : BT Decor := buildWiresBT 3 base_14 steps_14
def autosL_14 : List (List (Nat × Nat)) := [[],[(3,4),(1,2)],[(2,3),(0,1)],[(3,4),(2,3),(1,3),(0,1)],[(1,4),(0,2)],[(3,4),(2,4),(1,4),(0,3)]]
def autos_14 : BT (List (Nat × Nat)) := btOfList 3 autosL_14
def slicesL_14 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,4),some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def slices_14 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_14
def ps_14 : List PoolSpec := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[])]
def P_14 : BT (Option BoundPool) := buildPoolsBT 3 W_14 R_14 slices_14 ps_14
set_option maxRecDepth 500000 in
lemma gp_14 : goodPairs G_14 pos_14 neg_14 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_14_ok : ∀ x ∈ base_14, faithful pos_14 neg_14 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_14_ok : btAll (fun x => faithful pos_14 neg_14 x ∧ x.1 < 2^128) W_14 := buildWiresBT_faithful base_14_ok
set_option maxRecDepth 500000 in
lemma autos_14_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_14 = G_14) autos_14 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_14_0_ok : sliceDirectCheck 1 0 0 R_14 G_14 R_9 G_9 = true := by decide +kernel
lemma sl_14_0 : Slice R_14 G_14 (subcubeFast 1 0) 4 := slice_fast_direct sl_14_0_ok low_9
lemma sl_14_1_ok : sliceDirectCheck 2 0 0 R_14 G_14 R_10 G_10 = true := by decide +kernel
lemma sl_14_1 : Slice R_14 G_14 (subcubeFast 2 0) 4 := slice_fast_direct sl_14_1_ok low_10
lemma sl_14_2_ok : sliceDirectCheck 4 0 0 R_14 G_14 R_11 G_11 = true := by decide +kernel
lemma sl_14_2 : Slice R_14 G_14 (subcubeFast 4 0) 4 := slice_fast_direct sl_14_2_ok low_11
lemma sl_14_3_ok : sliceDirectCheck 8 0 0 R_14 G_14 R_12 G_12 = true := by decide +kernel
lemma sl_14_3 : Slice R_14 G_14 (subcubeFast 8 0) 4 := slice_fast_direct sl_14_3_ok low_12
lemma sl_14_4_ok : sliceDirectCheck 16 0 0 R_14 G_14 R_13 G_13 = true := by decide +kernel
lemma sl_14_4 : Slice R_14 G_14 (subcubeFast 16 0) 4 := slice_fast_direct sl_14_4_ok low_13
set_option maxRecDepth 500000 in
lemma slices_14_ok : btAll (fun o => ∀ p, o = some p → Slice R_14 G_14 p.1 p.2) slices_14 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_14 G_14 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_14_0) (forall_cons (fun _ h => by cases h; exact sl_14_1) (forall_cons (fun _ h => by cases h; exact sl_14_2) (forall_cons (fun _ h => by cases h; exact sl_14_3) (forall_cons (fun _ h => by cases h; exact sl_14_4) (fun _ h => (List.not_mem_nil h).elim))))))
set_option maxRecDepth 500000 in
lemma P_14_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_14 G_14 c) P_14 := buildPoolsBT_sound slices_14_ok
def bk_14_init : BT (List (List Nat)) := BT.empty
lemma bk_14_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 (0 - 1) xs.toFinset) bk_14_init := trivial
def nodes_14_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_0 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_init 0 nodes_14_0 = true := by decide +kernel
def bk_14_0 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_0
set_option maxRecDepth 500000 in
lemma bk_14_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 0 xs.toFinset) bk_14_0 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_init_ok chk_14_0
def nodes_14_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_1 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_0 1 nodes_14_1 = true := by decide +kernel
def bk_14_1 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_1
set_option maxRecDepth 500000 in
lemma bk_14_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 1 xs.toFinset) bk_14_1 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_0_ok chk_14_1
def nodes_14_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_2 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_1 2 nodes_14_2 = true := by decide +kernel
def bk_14_2 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_2
set_option maxRecDepth 500000 in
lemma bk_14_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 2 xs.toFinset) bk_14_2 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_1_ok chk_14_2
def nodes_14_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_3 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_2 3 nodes_14_3 = true := by decide +kernel
def bk_14_3 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_3
set_option maxRecDepth 500000 in
lemma bk_14_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 3 xs.toFinset) bk_14_3 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_2_ok chk_14_3
def nodes_14_4 : List NodeSpec := [([6,0,1,2,3],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_4 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_3 4 nodes_14_4 = true := by decide +kernel
def bk_14_4 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_4
set_option maxRecDepth 500000 in
lemma bk_14_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 4 xs.toFinset) bk_14_4 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_3_ok chk_14_4
def nodes_14_5 : List NodeSpec := [([5,0,1,2,3,4],[0],[0]),([7,0,1,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_5 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_4 5 nodes_14_5 = true := by decide +kernel
def bk_14_5 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_5
set_option maxRecDepth 500000 in
lemma bk_14_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 5 xs.toFinset) bk_14_5 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_4_ok chk_14_5
def nodes_14_6 : List NodeSpec := [([0,1,2,3,4],[1,2,3,4,0],[0,1,2,3,4,5])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_14_6 : checkNodesBT W_14 G_14 fmask_14 P_14 autos_14 bk_14_5 6 nodes_14_6 = true := by decide +kernel
def bk_14_6 : BT (List (List Nat)) := buildBucketsBT W_14 nodes_14_6
set_option maxRecDepth 500000 in
lemma bk_14_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_14 6 xs.toFinset) bk_14_6 :=
  buildBucketsBT_sound (by decide) gp_14 W_14_ok P_14_ok autos_14_ok bk_14_5_ok chk_14_6
set_option maxRecDepth 500000 in
lemma root_14_ok : forestRootCheck R_14 G_14 [(VAR 0,8,9),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,1,9),(VAR 4,1,17)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_14_in : bucketContainsBT bk_14_6 R_14 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_14 : Lower R_14 G_14 7 := lower_of_forestBT root_14_ok bk_14_6_ok root_14_in
def G_15 : Nat := 0xfefeeeeefafac0c0fefeeeeefafac0c0
def R_15 : List Nat := varsOf 55
lemma low_15_ok : carryOK [(4,5),(3,4)] R_15 G_15 R_14 G_14 = true := by decide +kernel
lemma low_15 : Lower R_15 G_15 7 := carry_of low_15_ok low_14
def G_16 : Nat := 0xfeeeeeeefaaac080feeeeeeefaaac080
def R_16 : List Nat := varsOf 63
lemma low_16_ok : liftCheck 0 8 R_16 G_16 R_15 G_15 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_16 : Lower R_16 G_16 8 := lift_of low_16_ok low_15
def G_17 : Nat := 0xfeeefaeafeeefaeafeeefaeafeeefaea
def R_17 : List Nat := varsOf 31
lemma low_17_ok : liftCheck 1 0 R_17 G_17 R_9 G_9 [(VAR 0,0,1)] = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 5 := lift_of low_17_ok low_9
def G_18 : Nat := 0xfaaaaaaaf0a0a0a0faaaaaaaf0a0a0a0
def R_18 : List Nat := varsOf 61
lemma low_18_ok : carryOK [(4,5),(3,4),(2,3),(1,2)] R_18 G_18 R_2 G_2 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 5 := carry_of low_18_ok low_2
def G_19 : Nat := 0xeaaaaaaac0808080eaaaaaaac0808080
def R_19 : List Nat := varsOf 63
lemma low_19_ok : liftCheck 0 2 R_19 G_19 R_18 G_18 [(VAR 1,5,7)] = true := by decide +kernel
lemma low_19 : Lower R_19 G_19 6 := lift_of low_19_ok low_18
def G_20 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def R_20 : List Nat := varsOf 7
def pos_20 : List Nat := [5,6,3,3,6,5]
def neg_20 : List Nat := [4,4,1,2,2,1]
def fmask_20 : Nat := fullMask 6
def base_20 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2d,0x24),(0xcccccccccccccccccccccccccccccccc,0x1e,0x18),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33,0x3)]
def steps_20 : List (Nat × Nat × Nat) := []
def W_20 : BT Decor := buildWiresBT 2 base_20 steps_20
def autosL_20 : List (List (Nat × Nat)) := []
def autos_20 : BT (List (Nat × Nat)) := btOfList 1 autosL_20
def slicesL_20 : List (Option (Nat × Nat)) := []
def slices_20 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_20
def ps_20 : List PoolSpec := []
def P_20 : BT (Option BoundPool) := buildPoolsBT 1 W_20 R_20 slices_20 ps_20
set_option maxRecDepth 500000 in
lemma gp_20 : goodPairs G_20 pos_20 neg_20 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_20_ok : ∀ x ∈ base_20, faithful pos_20 neg_20 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_20_ok : btAll (fun x => faithful pos_20 neg_20 x ∧ x.1 < 2^128) W_20 := buildWiresBT_faithful base_20_ok
set_option maxRecDepth 500000 in
lemma autos_20_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_20 = G_20) autos_20 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_20_ok : btAll (fun o => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) slices_20 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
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
def nodes_20_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_20_3 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_2 3 nodes_20_3 = true := by decide +kernel
def bk_20_3 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_3
set_option maxRecDepth 500000 in
lemma bk_20_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 3 xs.toFinset) bk_20_3 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_2_ok chk_20_3
set_option maxRecDepth 500000 in
lemma root_20_ok : forestRootCheck R_20 G_20 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_20_in : bucketContainsBT bk_20_3 R_20 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_20 : Lower R_20 G_20 4 := lower_of_forestBT root_20_ok bk_20_3_ok root_20_in
def G_21 : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def R_21 : List Nat := varsOf 15
lemma low_21_ok : liftCheck 8 0 R_21 G_21 R_20 G_20 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_21 : Lower R_21 G_21 5 := lift_of low_21_ok low_20
def G_22 : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8
def R_22 : List Nat := varsOf 23
lemma low_22_ok : carryOK [(3,4)] R_22 G_22 R_21 G_21 = true := by decide +kernel
lemma low_22 : Lower R_22 G_22 5 := carry_of low_22_ok low_21
def G_23 : Nat := 0xeac8e8c8eac8e8c8eac8e8c8eac8e8c8
def R_23 : List Nat := varsOf 31
lemma low_23_ok : liftCheck 0 8 R_23 G_23 R_22 G_22 [(VAR 3,5,13)] = true := by decide +kernel
lemma low_23 : Lower R_23 G_23 6 := lift_of low_23_ok low_22
def G_24 : Nat := 0xeaeae8e8e0e0e0e0eaeae8e8e0e0e0e0
def R_24 : List Nat := varsOf 55
lemma low_24_ok : carryOK [(3,5),(1,2)] R_24 G_24 R_23 G_23 = true := by decide +kernel
lemma low_24 : Lower R_24 G_24 6 := carry_of low_24_ok low_23
def G_25 : Nat := 0xeeeaece8eee0ece0eeeaece8eee0ece0
def R_25 : List Nat := varsOf 63
lemma low_25_ok : liftCheck 8 0 R_25 G_25 R_24 G_24 [(VAR 3,2,10)] = true := by decide +kernel
lemma low_25 : Lower R_25 G_25 7 := lift_of low_25_ok low_24
def G_26 : Nat := 0xfaaaf0a0faaaf0a0faaaf0a0faaaf0a0
def R_26 : List Nat := varsOf 29
lemma low_26_ok : carryOK [(3,4),(2,3),(1,2)] R_26 G_26 R_0 G_0 = true := by decide +kernel
lemma low_26 : Lower R_26 G_26 4 := carry_of low_26_ok low_0
def G_27 : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def R_27 : List Nat := varsOf 31
lemma low_27_ok : liftCheck 0 2 R_27 G_27 R_26 G_26 [(VAR 1,5,7)] = true := by decide +kernel
lemma low_27 : Lower R_27 G_27 5 := lift_of low_27_ok low_26
def G_28 : Nat := 0xeeaacc88ee88cc88eeaacc88ee88cc88
def R_28 : List Nat := varsOf 59
lemma low_28_ok : carryOK [(4,5),(3,4),(2,3)] R_28 G_28 R_23 G_23 = true := by decide +kernel
lemma low_28 : Lower R_28 G_28 6 := carry_of low_28_ok low_23
def G_29 : Nat := 0xeaaac888e888c888eaaac888e888c888
def R_29 : List Nat := varsOf 63
lemma low_29_ok : liftCheck 0 4 R_29 G_29 R_28 G_28 [(VAR 2,10,14)] = true := by decide +kernel
lemma low_29 : Lower R_29 G_29 7 := lift_of low_29_ok low_28
def G_30 : Nat := 0xeeaaee00eeaaee00eeaaee00eeaaee00
def R_30 : List Nat := varsOf 27
lemma low_30_ok : carryOK [(3,4),(2,3),(1,3)] R_30 G_30 R_0 G_0 = true := by decide +kernel
lemma low_30 : Lower R_30 G_30 4 := carry_of low_30_ok low_0
def G_31 : Nat := 0xeeeaeee0eeeaeee0eeeaeee0eeeaeee0
def R_31 : List Nat := varsOf 31
lemma low_31_ok : liftCheck 4 0 R_31 G_31 R_30 G_30 [(VAR 2,1,5)] = true := by decide +kernel
lemma low_31 : Lower R_31 G_31 5 := lift_of low_31_ok low_30
def G_32 : Nat := 0xffffffffffc0f0c0ffffffffffc0f0c0
def R_32 : List Nat := varsOf 62
lemma low_32_ok : carryOK [(3,4),(2,3),(1,2),(0,5)] R_32 G_32 R_17 G_17 = true := by decide +kernel
lemma low_32 : Lower R_32 G_32 5 := carry_of low_32_ok low_17
def G_33 : Nat := 0xeeaaaaaaee000000eeaaaaaaee000000
def R_33 : List Nat := varsOf 59
lemma low_33_ok : carryOK [(4,5),(2,4),(1,3)] R_33 G_33 R_27 G_27 = true := by decide +kernel
lemma low_33 : Lower R_33 G_33 5 := carry_of low_33_ok low_27
def G_34 : Nat := 0xeeeeeaeaeeeee0e0eeeeeaeaeeeee0e0
def R_34 : List Nat := varsOf 55
lemma low_34_ok : carryOK [(4,5),(3,4)] R_34 G_34 R_31 G_31 = true := by decide +kernel
lemma low_34 : Lower R_34 G_34 5 := carry_of low_34_ok low_31
def G_35 : Nat := 0xeeeaeaeaeec0e0c0eeeaeaeaeec0e0c0
def R_35 : List Nat := varsOf 63
def pos_35 : List Nat := [6,13,6,7,35,6,7,26,13,26,13,25,25,33,13,26,6,35,38,6,22,6,37,38,26,41,58,26,49,58]
def neg_35 : List Nat := [4,12,5,5,34,2,3,18,5,10,28,9,24,1,9,24,36,3,36,18,18,34,5,34,50,9,50,42,17,42]
def fmask_35 : Nat := fullMask 30
def base_35 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x12427d5a,0x1242694c),(0xcccccccccccccccccccccccccccccccc,0x2dbf82fd,0x2dba02f0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xfd456f,0x45050f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x2f00df82,0x2a00de02),(0xffff0000ffff0000ffff0000ffff0000,0x3d109a80,0x15189480),(0xffffffff00000000ffffffff00000000,0x36c62010,0x2da50010)]
def steps_35 : List (Nat × Nat × Nat) := []
def W_35 : BT Decor := buildWiresBT 3 base_35 steps_35
def autosL_35 : List (List (Nat × Nat)) := []
def autos_35 : BT (List (Nat × Nat)) := btOfList 1 autosL_35
def slicesL_35 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 4 0,5),some (subcubeFast 0 8,5)]
def slices_35 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_35
def ps_35 : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def P_35 : BT (Option BoundPool) := buildPoolsBT 2 W_35 R_35 slices_35 ps_35
set_option maxRecDepth 500000 in
lemma gp_35 : goodPairs G_35 pos_35 neg_35 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_35_ok : ∀ x ∈ base_35, faithful pos_35 neg_35 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_35_ok : btAll (fun x => faithful pos_35 neg_35 x ∧ x.1 < 2^128) W_35 := buildWiresBT_faithful base_35_ok
set_option maxRecDepth 500000 in
lemma autos_35_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_35 = G_35) autos_35 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_35_0_ok : sliceDirectCheck 0 1 0 R_35 G_35 R_32 G_32 = true := by decide +kernel
lemma sl_35_0 : Slice R_35 G_35 (subcubeFast 0 1) 5 := slice_fast_direct sl_35_0_ok low_32
lemma sl_35_1_ok : sliceDirectCheck 4 0 0 R_35 G_35 R_33 G_33 = true := by decide +kernel
lemma sl_35_1 : Slice R_35 G_35 (subcubeFast 4 0) 5 := slice_fast_direct sl_35_1_ok low_33
lemma sl_35_2_ok : sliceDirectCheck 0 8 0 R_35 G_35 R_34 G_34 = true := by decide +kernel
lemma sl_35_2 : Slice R_35 G_35 (subcubeFast 0 8) 5 := slice_fast_direct sl_35_2_ok low_34
set_option maxRecDepth 500000 in
lemma slices_35_ok : btAll (fun o => ∀ p, o = some p → Slice R_35 G_35 p.1 p.2) slices_35 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_35 G_35 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_35_0) (forall_cons (fun _ h => by cases h; exact sl_35_1) (forall_cons (fun _ h => by cases h; exact sl_35_2) (fun _ h => (List.not_mem_nil h).elim))))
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
def nodes_35_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_4 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_3 4 nodes_35_4 = true := by decide +kernel
def bk_35_4 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_4
set_option maxRecDepth 500000 in
lemma bk_35_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 4 xs.toFinset) bk_35_4 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_3_ok chk_35_4
def nodes_35_5 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_5 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_4 5 nodes_35_5 = true := by decide +kernel
def bk_35_5 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_5
set_option maxRecDepth 500000 in
lemma bk_35_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 5 xs.toFinset) bk_35_5 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_4_ok chk_35_5
def nodes_35_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_35_6 : checkNodesBT W_35 G_35 fmask_35 P_35 autos_35 bk_35_5 6 nodes_35_6 = true := by decide +kernel
def bk_35_6 : BT (List (List Nat)) := buildBucketsBT W_35 nodes_35_6
set_option maxRecDepth 500000 in
lemma bk_35_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_35 6 xs.toFinset) bk_35_6 :=
  buildBucketsBT_sound (by decide) gp_35 W_35_ok P_35_ok autos_35_ok bk_35_5_ok chk_35_6
set_option maxRecDepth 500000 in
lemma root_35_ok : forestRootCheck R_35 G_35 [(VAR 0,12,13),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,5,13),(VAR 4,9,25),(VAR 5,1,33)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_35_in : bucketContainsBT bk_35_6 R_35 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_35 : Lower R_35 G_35 7 := lower_of_forestBT root_35_ok bk_35_6_ok root_35_in
def G_36 : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def R_36 : List Nat := varsOf 15
lemma low_36_ok : liftCheck 0 8 R_36 G_36 R_20 G_20 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_36 : Lower R_36 G_36 5 := lift_of low_36_ok low_20
def G_37 : Nat := 0xe8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8
def R_37 : List Nat := varsOf 23
lemma low_37_ok : carryOK [(3,4),(0,1)] R_37 G_37 R_36 G_36 = true := by decide +kernel
lemma low_37 : Lower R_37 G_37 5 := carry_of low_37_ok low_36
def G_38 : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def R_38 : List Nat := varsOf 31
lemma low_38_ok : liftCheck 8 0 R_38 G_38 R_37 G_37 [(VAR 3,1,9)] = true := by decide +kernel
lemma low_38 : Lower R_38 G_38 6 := lift_of low_38_ok low_37
def G_39 : Nat := 0xffc0fcc0ffc0ccc0ffc0fcc0ffc0ccc0
def R_39 : List Nat := varsOf 62
lemma low_39_ok : carryOK [(4,5),(3,4),(0,3)] R_39 G_39 R_38 G_38 = true := by decide +kernel
lemma low_39 : Lower R_39 G_39 6 := carry_of low_39_ok low_38
def G_40 : Nat := 0xeac0e8c0eac0c8c0eac0e8c0eac0c8c0
def R_40 : List Nat := varsOf 63
lemma low_40_ok : liftCheck 0 1 R_40 G_40 R_39 G_39 [(VAR 0,10,11)] = true := by decide +kernel
lemma low_40 : Lower R_40 G_40 7 := lift_of low_40_ok low_39
def G_41 : Nat := 0xa888a080a888a080a888a080a888a080
def R_41 : List Nat := varsOf 31
lemma low_41_ok : liftCheck 0 1 R_41 G_41 R_9 G_9 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_41 : Lower R_41 G_41 5 := lift_of low_41_ok low_9
def G_42 : Nat := 0xccc0c0c0cc00c000ccc0c0c0cc00c000
def R_42 : List Nat := varsOf 62
lemma low_42_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,1)] R_42 G_42 R_41 G_41 = true := by decide +kernel
lemma low_42 : Lower R_42 G_42 5 := carry_of low_42_ok low_41
def G_43 : Nat := 0xfffafafaffaaf000fffafafaffaaf000
def R_43 : List Nat := varsOf 61
lemma low_43_ok : carryOK [(4,5),(3,4),(2,3),(1,2)] R_43 G_43 R_14 G_14 = true := by decide +kernel
lemma low_43 : Lower R_43 G_43 7 := carry_of low_43_ok low_14
def G_44 : Nat := 0xfff0f0f0ff00f000fff0f0f0ff00f000
def R_44 : List Nat := varsOf 60
lemma low_44_ok : carryOK [(3,5),(2,4),(1,3),(0,2)] R_44 G_44 R_0 G_0 = true := by decide +kernel
lemma low_44 : Lower R_44 G_44 4 := carry_of low_44_ok low_0
def G_45 : Nat := 0xeeaaaaaaeeaa0000eeaaaaaaeeaa0000
def R_45 : List Nat := varsOf 59
lemma low_45_ok : carryOK [(4,5),(3,4),(2,3),(1,4)] R_45 G_45 R_2 G_2 = true := by decide +kernel
lemma low_45 : Lower R_45 G_45 5 := carry_of low_45_ok low_2
def G_46 : Nat := 0xeeeeeeeeeeaaee00eeeeeeeeeeaaee00
def R_46 : List Nat := varsOf 59
lemma low_46_ok : carryOK [(3,5),(2,3)] R_46 G_46 R_31 G_31 = true := by decide +kernel
lemma low_46 : Lower R_46 G_46 5 := carry_of low_46_ok low_31
def G_47 : Nat := 0xffaaaaaaffaa0000ffaaaaaaffaa0000
def R_47 : List Nat := varsOf 57
lemma low_47_ok : carryOK [(3,5),(2,3),(1,4)] R_47 G_47 R_0 G_0 = true := by decide +kernel
lemma low_47 : Lower R_47 G_47 4 := carry_of low_47_ok low_0
def G_48 : Nat := 0xeaeaeaeaaaaa0000eaeaeaeaaaaa0000
def R_48 : List Nat := varsOf 55
lemma low_48_ok : carryOK [(3,5),(1,5)] R_48 G_48 R_2 G_2 = true := by decide +kernel
lemma low_48 : Lower R_48 G_48 5 := carry_of low_48_ok low_2
def G_49 : Nat := 0xfafafafaaaaa0000fafafafaaaaa0000
def R_49 : List Nat := varsOf 53
lemma low_49_ok : carryOK [(3,4),(1,5)] R_49 G_49 R_0 G_0 = true := by decide +kernel
lemma low_49 : Lower R_49 G_49 4 := carry_of low_49_ok low_0
def G_50 : Nat := 0xeeeeeeeeaaaa0000eeeeeeeeaaaa0000
def R_50 : List Nat := varsOf 51
lemma low_50_ok : carryOK [(3,4),(2,5),(1,5)] R_50 G_50 R_0 G_0 = true := by decide +kernel
lemma low_50 : Lower R_50 G_50 4 := carry_of low_50_ok low_0
def G_51 : Nat := 0xeeeeaaaaeeee0000eeeeaaaaeeee0000
def R_51 : List Nat := varsOf 51
lemma low_51_ok : carryOK [(3,5),(2,4),(1,4)] R_51 G_51 R_0 G_0 = true := by decide +kernel
lemma low_51 : Lower R_51 G_51 4 := carry_of low_51_ok low_0
def G_52 : Nat := 0xeaeaeaeae000e000eaeaeaeae000e000
def R_52 : List Nat := varsOf 47
lemma low_52_ok : carryOK [(4,5),(3,5),(2,5),(1,2),(0,2)] R_52 G_52 R_6 G_6 = true := by decide +kernel
lemma low_52 : Lower R_52 G_52 5 := carry_of low_52_ok low_6
def G_53 : Nat := 0xfafafafaf000f000fafafafaf000f000
def R_53 : List Nat := varsOf 45
lemma low_53_ok : carryOK [(1,5),(0,2)] R_53 G_53 R_0 G_0 = true := by decide +kernel
lemma low_53 : Lower R_53 G_53 4 := carry_of low_53_ok low_0
def G_54 : Nat := 0xeaeaeaeae0e0e0e0eaeaeaeae0e0e0e0
def R_54 : List Nat := varsOf 39
lemma low_54_ok : carryOK [(3,5),(1,2)] R_54 G_54 R_0 G_0 = true := by decide +kernel
lemma low_54 : Lower R_54 G_54 4 := carry_of low_54_ok low_0
def G_55 : Nat := 0xeeaae000eeaae000eeaae000eeaae000
def R_55 : List Nat := varsOf 31
lemma low_55_ok : carryOK [(2,4),(1,3),(0,3)] R_55 G_55 R_6 G_6 = true := by decide +kernel
lemma low_55 : Lower R_55 G_55 5 := carry_of low_55_ok low_6
def G_56 : Nat := 0xffaaf000ffaaf000ffaaf000ffaaf000
def R_56 : List Nat := varsOf 29
lemma low_56_ok : carryOK [(2,3),(1,4),(0,3)] R_56 G_56 R_0 G_0 = true := by decide +kernel
lemma low_56 : Lower R_56 G_56 4 := carry_of low_56_ok low_0
def G_57 : Nat := 0xeeeaeaeaeeaae000eeeaeaeaeeaae000
def R_57 : List Nat := varsOf 63
def pos_57 : List Nat := [13,14,17,19,13,26,17,13,33,21,17,26,26,33,26,13,17,33,13,26,26,14,14,14,38,26,26,33,38,14,38,54,54,33,17,13,13,17,33,14,26,21,21,41,21,30,30,37,58,37,58,58,49,49,37,25,23,15,38,35,17,17,21,26,19,25,23,25,25,46,23,26,35,49]
def neg_57 : List Nat := [12,12,18,18,9,24,16,44,0,22,1,8,56,1,18,1,5,5,5,50,42,10,6,28,6,28,10,9,22,8,36,22,50,34,20,8,28,0,32,22,22,1,5,9,20,28,22,36,50,1,56,42,48,1,5,24,22,11,34,34,9,50,7,9,3,9,5,8,1,42,7,11,3,50]
def fmask_57 : Nat := fullMask 74
def base_57 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x35f7bf29e7e0807a7dd,0x1d7d2620e000807a410),(0xcccccccccccccccccccccccccccccccc,0x1e58f0d6181f7f8582a,0x3e16f0941839578420c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x644742f699f1e48293,0x444140f594d3c70283),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xba828d699826fcd8b3,0xaa928c28182eb018b3),(0xffff0000ffff0000ffff0000ffff0000,0x2dff1bd772586195e6c,0x200219571959288526c),(0xffffffff00000000ffffffff00000000,0x3200c7f8843d9022100,0x2202c1d804340181080)]
def steps_57 : List (Nat × Nat × Nat) := [(3,0,1),(0,6,2),(1,7,0),(1,7,4),(3,7,4),(2,6,2),(1,11,5),(3,11,5),(0,6,4),(1,14,0),(2,6,4),(1,0,2),(0,17,5),(2,17,5),(3,0,2),(1,20,4),(3,20,4),(1,0,4),(3,0,4),(0,2,3),(1,25,4),(3,25,4),(1,2,3),(0,28,6),(2,2,3),(0,2,4),(1,2,4),(0,32,6),(0,32,3),(2,32,3),(2,2,4),(3,2,4),(1,37,5),(3,37,5),(0,2,5),(1,40,3),(3,40,3),(1,40,4),(3,40,4),(1,2,5),(2,2,5),(3,2,5),(0,4,5),(1,4,5),(2,4,5),(1,50,2),(3,50,2),(0,0,2),(3,53,1),(1,53,4),(1,53,5),(2,17,4),(2,0,2),(3,58,1),(1,58,3),(3,58,3),(1,58,4),(0,21,1),(1,20,5),(0,0,4),(3,65,1),(1,65,2),(3,65,2),(1,65,3),(3,65,3),(1,65,5),(0,32,1),(3,65,5),(1,23,5),(2,23,5),(2,0,4),(3,76,1),(1,76,5),(0,3,4),(1,79,2),(2,3,4),(1,24,5),(1,25,0),(2,28,0),(0,28,1),(1,85,0),(1,31,0),(1,31,5),(2,32,0),(1,72,0),(1,36,0),(1,36,5),(1,37,0),(1,40,0),(2,45,0),(2,45,4),(1,47,0),(1,47,4),(1,48,0),(2,49,0),(1,50,0)]
def W_57 : BT Decor := buildWiresBT 7 base_57 steps_57
def autosL_57 : List (List (Nat × Nat)) := [[],[(4,5),(2,3)]]
def autos_57 : BT (List (Nat × Nat)) := btOfList 1 autosL_57
def slicesL_57 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,5),some (subcubeFast 0 2,7),some (subcubeFast 1 2,4),some (subcubeFast 4 0,5),some (subcubeFast 0 4,5),some (subcubeFast 4 2,4),some (subcubeFast 8 0,5),some (subcubeFast 0 8,5),some (subcubeFast 8 2,4),some (subcubeFast 8 4,4),some (subcubeFast 4 8,4),some (subcubeFast 16 0,5),some (subcubeFast 16 2,4),some (subcubeFast 16 8,4),some (subcubeFast 32 0,5),some (subcubeFast 32 2,4),some (subcubeFast 32 4,4)]
def slices_57 : BT (Option (Nat × Nat)) := btOfList 5 slicesL_57
def ps_57 : List PoolSpec := [(5,[]),(12,[]),(2,[]),(1,[]),(0,[]),(3,[]),(7,[]),(6,[]),(11,[]),(14,[]),(4,[]),(15,[]),(9,[]),(1,[(1,0,2),(2,17,5)]),(1,[(1,0,2)]),(16,[]),(10,[]),(13,[]),(1,[(1,0,4)]),(1,[(1,2,3)]),(8,[]),(1,[(1,2,4),(2,32,3)]),(1,[(1,2,4)]),(1,[(1,2,5)]),(1,[(1,4,5),(2,49,0)]),(1,[(1,4,5)])]
def P_57 : BT (Option BoundPool) := buildPoolsBT 5 W_57 R_57 slices_57 ps_57
set_option maxRecDepth 500000 in
lemma gp_57 : goodPairs G_57 pos_57 neg_57 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_57_ok : ∀ x ∈ base_57, faithful pos_57 neg_57 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_57_ok : btAll (fun x => faithful pos_57 neg_57 x ∧ x.1 < 2^128) W_57 := buildWiresBT_faithful base_57_ok
set_option maxRecDepth 500000 in
lemma autos_57_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_57 = G_57) autos_57 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_57_0_ok : sliceDirectCheck 1 0 0 R_57 G_57 R_42 G_42 = true := by decide +kernel
lemma sl_57_0 : Slice R_57 G_57 (subcubeFast 1 0) 5 := slice_fast_direct sl_57_0_ok low_42
lemma sl_57_1_ok : sliceDirectCheck 0 2 0 R_57 G_57 R_43 G_43 = true := by decide +kernel
lemma sl_57_1 : Slice R_57 G_57 (subcubeFast 0 2) 7 := slice_fast_direct sl_57_1_ok low_43
lemma sl_57_2_ok : sliceDirectCheck 1 2 0 R_57 G_57 R_44 G_44 = true := by decide +kernel
lemma sl_57_2 : Slice R_57 G_57 (subcubeFast 1 2) 4 := slice_fast_direct sl_57_2_ok low_44
lemma sl_57_3_ok : sliceDirectCheck 4 0 0 R_57 G_57 R_45 G_45 = true := by decide +kernel
lemma sl_57_3 : Slice R_57 G_57 (subcubeFast 4 0) 5 := slice_fast_direct sl_57_3_ok low_45
lemma sl_57_4_ok : sliceDirectCheck 0 4 0 R_57 G_57 R_46 G_46 = true := by decide +kernel
lemma sl_57_4 : Slice R_57 G_57 (subcubeFast 0 4) 5 := slice_fast_direct sl_57_4_ok low_46
lemma sl_57_5_ok : sliceDirectCheck 4 2 0 R_57 G_57 R_47 G_47 = true := by decide +kernel
lemma sl_57_5 : Slice R_57 G_57 (subcubeFast 4 2) 4 := slice_fast_direct sl_57_5_ok low_47
lemma sl_57_6_ok : sliceDirectCheck 8 0 0 R_57 G_57 R_48 G_48 = true := by decide +kernel
lemma sl_57_6 : Slice R_57 G_57 (subcubeFast 8 0) 5 := slice_fast_direct sl_57_6_ok low_48
lemma sl_57_7_ok : sliceDirectCheck 0 8 0 R_57 G_57 R_34 G_34 = true := by decide +kernel
lemma sl_57_7 : Slice R_57 G_57 (subcubeFast 0 8) 5 := slice_fast_direct sl_57_7_ok low_34
lemma sl_57_8_ok : sliceDirectCheck 8 2 0 R_57 G_57 R_49 G_49 = true := by decide +kernel
lemma sl_57_8 : Slice R_57 G_57 (subcubeFast 8 2) 4 := slice_fast_direct sl_57_8_ok low_49
lemma sl_57_9_ok : sliceDirectCheck 8 4 0 R_57 G_57 R_50 G_50 = true := by decide +kernel
lemma sl_57_9 : Slice R_57 G_57 (subcubeFast 8 4) 4 := slice_fast_direct sl_57_9_ok low_50
lemma sl_57_10_ok : sliceDirectCheck 4 8 0 R_57 G_57 R_51 G_51 = true := by decide +kernel
lemma sl_57_10 : Slice R_57 G_57 (subcubeFast 4 8) 4 := slice_fast_direct sl_57_10_ok low_51
lemma sl_57_11_ok : sliceDirectCheck 16 0 0 R_57 G_57 R_52 G_52 = true := by decide +kernel
lemma sl_57_11 : Slice R_57 G_57 (subcubeFast 16 0) 5 := slice_fast_direct sl_57_11_ok low_52
lemma sl_57_12_ok : sliceDirectCheck 16 2 0 R_57 G_57 R_53 G_53 = true := by decide +kernel
lemma sl_57_12 : Slice R_57 G_57 (subcubeFast 16 2) 4 := slice_fast_direct sl_57_12_ok low_53
lemma sl_57_13_ok : sliceDirectCheck 16 8 0 R_57 G_57 R_54 G_54 = true := by decide +kernel
lemma sl_57_13 : Slice R_57 G_57 (subcubeFast 16 8) 4 := slice_fast_direct sl_57_13_ok low_54
lemma sl_57_14_ok : sliceDirectCheck 32 0 0 R_57 G_57 R_55 G_55 = true := by decide +kernel
lemma sl_57_14 : Slice R_57 G_57 (subcubeFast 32 0) 5 := slice_fast_direct sl_57_14_ok low_55
lemma sl_57_15_ok : sliceDirectCheck 32 2 0 R_57 G_57 R_56 G_56 = true := by decide +kernel
lemma sl_57_15 : Slice R_57 G_57 (subcubeFast 32 2) 4 := slice_fast_direct sl_57_15_ok low_56
lemma sl_57_16_ok : sliceDirectCheck 32 4 0 R_57 G_57 R_30 G_30 = true := by decide +kernel
lemma sl_57_16 : Slice R_57 G_57 (subcubeFast 32 4) 4 := slice_fast_direct sl_57_16_ok low_30
set_option maxRecDepth 500000 in
lemma slices_57_ok : btAll (fun o => ∀ p, o = some p → Slice R_57 G_57 p.1 p.2) slices_57 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_57 G_57 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_57_0) (forall_cons (fun _ h => by cases h; exact sl_57_1) (forall_cons (fun _ h => by cases h; exact sl_57_2) (forall_cons (fun _ h => by cases h; exact sl_57_3) (forall_cons (fun _ h => by cases h; exact sl_57_4) (forall_cons (fun _ h => by cases h; exact sl_57_5) (forall_cons (fun _ h => by cases h; exact sl_57_6) (forall_cons (fun _ h => by cases h; exact sl_57_7) (forall_cons (fun _ h => by cases h; exact sl_57_8) (forall_cons (fun _ h => by cases h; exact sl_57_9) (forall_cons (fun _ h => by cases h; exact sl_57_10) (forall_cons (fun _ h => by cases h; exact sl_57_11) (forall_cons (fun _ h => by cases h; exact sl_57_12) (forall_cons (fun _ h => by cases h; exact sl_57_13) (forall_cons (fun _ h => by cases h; exact sl_57_14) (forall_cons (fun _ h => by cases h; exact sl_57_15) (forall_cons (fun _ h => by cases h; exact sl_57_16) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))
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
def nodes_57_4 : List NodeSpec := [([72,71,0,2,3],[],[]),([34,71,0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_4 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_3 4 nodes_57_4 = true := by decide +kernel
def bk_57_4 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_4
set_option maxRecDepth 500000 in
lemma bk_57_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 4 xs.toFinset) bk_57_4 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_3_ok chk_57_4
def nodes_57_5 : List NodeSpec := [([8,6,2,3,4,5],[],[]),([9,6,0,2,3,5],[],[]),([10,6,0,2,3,5],[],[]),([12,6,0,2,3,4],[],[]),([13,6,0,2,3,4],[],[]),([15,6,2,3,4,5],[],[]),([18,6,0,2,3,4],[],[]),([19,6,0,2,3,4],[],[]),([21,6,0,2,3,5],[],[]),([22,6,0,2,3,5],[],[]),([26,6,0,2,3,5],[],[]),([27,6,0,2,3,5],[],[]),([29,0,2,3,4,5],[],[]),([33,0,2,3,4,5],[],[]),([34,6,0,2,4,5],[],[]),([35,6,0,2,4,5],[],[]),([38,6,0,2,3,4],[],[]),([39,6,0,2,3,4],[],[]),([41,6,0,2,4,5],[],[]),([42,6,0,2,4,5],[],[]),([43,6,0,2,3,5],[],[]),([44,6,0,2,3,5],[],[]),([51,6,0,3,4,5],[],[]),([52,6,0,3,4,5],[],[]),([36,18,0,1,3,4],[],[]),([63,21,0,2,3,5],[],[]),([63,0,2,3,4,5],[],[]),([34,20,0,1,4,5],[],[]),([32,71,0,1,2,3],[],[0]),([72,65,0,2,3,5],[],[0]),([34,65,0,1,2,5],[16],[0]),([72,76,0,2,3,5],[],[]),([34,76,0,1,2,5],[],[]),([80,76,0,1,3,5],[],[]),([86,0,2,3,4,5],[],[]),([90,0,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_5 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_4 5 nodes_57_5 = true := by decide +kernel
def bk_57_5 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_5
set_option maxRecDepth 500000 in
lemma bk_57_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 5 xs.toFinset) bk_57_5 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_4_ok chk_57_5
def nodes_57_6 : List NodeSpec := [([7,6,0,2,3,4,5],[],[0]),([11,6,0,2,3,4,5],[0],[0]),([14,6,0,2,3,4,5],[],[0]),([16,6,0,2,3,4,5],[1],[]),([17,6,0,2,3,4,5],[],[0]),([20,6,0,2,3,4,5],[],[0]),([23,6,0,2,3,4,5],[],[]),([24,6,0,2,3,4,5],[],[]),([25,6,0,2,3,4,5],[],[0,1]),([28,6,0,2,3,4,5],[2],[0]),([30,6,0,2,3,4,5],[],[]),([31,6,0,2,3,4,5],[],[]),([32,6,0,2,3,4,5],[2],[0]),([36,6,0,2,3,4,5],[],[]),([37,6,0,2,3,4,5],[],[0]),([40,6,0,2,3,4,5],[],[0]),([45,6,0,2,3,4,5],[],[]),([46,6,0,2,3,4,5],[],[]),([47,6,0,2,3,4,5],[],[]),([48,6,0,2,3,4,5],[],[]),([49,6,0,2,3,4,5],[],[]),([50,6,0,2,3,4,5],[],[0]),([54,0,2,3,4,5],[4],[]),([55,0,1,2,3,4,5],[],[]),([56,0,1,2,3,4,5],[],[]),([57,0,1,2,3,4,5],[],[]),([18,0,1,2,3,4],[9,10,11,12],[0]),([19,0,1,2,3,4],[13],[0]),([36,17,0,1,3,4,5],[],[0]),([59,0,2,3,4,5],[4],[]),([60,0,1,2,4,5],[4],[]),([61,0,1,2,4,5],[4,7,2],[]),([62,0,1,2,3,4,5],[],[]),([21,0,1,2,3,5],[0],[0]),([21,0,1,2,3,4,5],[3],[0]),([22,0,1,2,3,5],[8,0],[0]),([64,0,1,2,3,4,5],[],[]),([32,20,0,1,3,4,5],[8],[0]),([45,20,0,1,3,4,5],[],[]),([66,0,2,3,4,5],[4],[]),([67,0,1,3,4,5],[4],[]),([68,0,1,3,4,5],[5,4],[]),([69,0,1,2,4,5],[6,4,16],[]),([70,0,1,2,4,5],[4],[]),([71,0,1,2,3,4],[4,2,8,17],[0]),([71,0,1,2,3,4,5],[],[]),([73,0,1,2,3,4],[4],[]),([32,65,0,1,2,3,5],[5,16],[0]),([74,0,1,2,3,4,5],[],[]),([75,0,1,2,3,4,5],[],[]),([49,23,0,1,2,3,5],[4],[]),([50,23,0,1,2,3,5],[],[]),([77,0,2,3,4,5],[4],[]),([23,0,1,2,3,4,5],[],[]),([78,0,1,2,3,4,5],[],[]),([32,76,0,1,2,3,5],[5],[0]),([37,76,0,1,2,3,5],[],[]),([79,76,0,1,2,3,5],[],[0]),([81,76,0,1,2,3,5],[6],[]),([82,0,1,2,3,4,5],[],[]),([49,24,0,1,2,3,5],[],[]),([83,0,1,2,3,4,5],[0],[]),([26,0,1,2,3,5],[16,7,0,12],[0]),([26,0,1,2,3,4,5],[10,16],[]),([27,0,1,2,3,5],[0],[0]),([84,0,1,2,3,4,5],[3],[0]),([85,0,2,3,4,5],[10,6,16,12],[0]),([87,0,1,2,3,4,5],[],[]),([88,0,1,2,3,4,5],[],[]),([89,0,1,2,3,4,5],[3,5],[0]),([72,0,2,3,4,5],[15],[0]),([34,0,1,2,4,5],[7,10,15,20],[0]),([35,0,1,2,4,5],[21],[0]),([91,0,1,2,3,4,5],[0],[]),([92,0,1,2,3,4,5],[5],[]),([47,36,0,1,3,4,5],[],[]),([93,0,1,2,3,4,5],[5],[]),([38,0,1,2,3,4],[1],[0]),([39,0,1,2,3,4],[17,12,9,1],[0]),([94,0,1,2,3,4,5],[10,0],[]),([41,0,1,2,4,5],[6,0,9,17],[0,1]),([42,0,1,2,4,5],[0],[0]),([43,0,1,2,3,5],[0],[0]),([43,0,1,2,3,4,5],[],[]),([44,0,1,2,3,5],[8,0],[0]),([49,40,0,1,2,3,4],[17,15],[]),([95,0,1,2,3,4,5],[],[]),([96,0,1,2,3,4,5],[],[]),([49,46,0,1,2,3,4],[10],[]),([97,0,1,2,3,4,5],[],[]),([98,0,1,2,3,4,5],[],[]),([99,0,1,2,3,4,5],[],[]),([100,0,1,2,3,4,5],[24],[]),([101,0,1,2,3,4,5],[],[]),([51,0,1,3,4,5],[1],[0]),([52,0,1,3,4,5],[5,8,0],[0]),([49,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_6 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_5 6 nodes_57_6 = true := by decide +kernel
def bk_57_6 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_6
set_option maxRecDepth 500000 in
lemma bk_57_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 6 xs.toFinset) bk_57_6 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_5_ok chk_57_6
def nodes_57_7 : List NodeSpec := [([6,0,2,3,4,5],[2,3],[0,1]),([53,0,1,2,3,4,5],[4,2,3,5,6,7,8,9],[0]),([17,0,1,2,3,4,5],[10,14,5,4,7,15,6,8,9,12],[0]),([58,0,1,2,3,4,5],[4,2,3,10,15,6,7,8],[0]),([20,0,1,2,3,4,5],[5,0,10,3,6,7,8,9,4,16],[0]),([65,0,1,2,3,4,5],[4,8,2,3,10,5,6,7,9,17],[0]),([23,0,1,2,3,4,5],[18,8,4,5,10,7,6,9],[0]),([76,0,1,2,3,4,5],[4,2,3,10,5,6,7,9,8],[0]),([24,0,1,2,3,4,5],[8,1,3,10,5,6,7,9,4],[0]),([25,0,1,2,3,4,5],[5,0,12,4,16,3,10,8,9],[0,1]),([28,0,1,2,3,4,5],[10,19,17,4,15,5,8,9],[0]),([30,0,1,2,3,4,5],[12,5,4,0,6],[0]),([31,0,1,2,3,4,5],[5,4,0,3,6,7,10,9,8],[0]),([32,0,1,2,3,4,5],[10,22,15,12,4,7,6,5,9,8],[0]),([36,0,1,2,3,4,5],[5,0,4,3,6,7,10,9,16,8],[0]),([37,0,1,2,3,4,5],[10,1,15,4,3,6,7,12],[0]),([40,0,1,2,3,4,5],[5,9,4,0,3,6,7,8,10,16,15],[0,1]),([45,0,1,2,3,4,5],[10,23,4,12,7,6,8,5,9],[0]),([46,0,1,2,3,4,5],[15,5,4,0],[0,1]),([47,0,1,2,3,4,5],[10,11,4,12,3,6,7,8],[0]),([48,0,1,2,3,4,5],[8,4,1,9,3,10,5,6,7],[0]),([49,0,1,2,3,4,5],[25,9,8,4,5,10,7,6,15,17],[0,1]),([50,0,1,2,3,4,5],[8,1,4,15,3,10,5,6,7,17],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_7 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_6 7 nodes_57_7 = true := by decide +kernel
def bk_57_7 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_7
set_option maxRecDepth 500000 in
lemma bk_57_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 7 xs.toFinset) bk_57_7 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_6_ok chk_57_7
def nodes_57_8 : List NodeSpec := [([0,1,2,3,4,5],[3],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_57_8 : checkNodesBT W_57 G_57 fmask_57 P_57 autos_57 bk_57_7 8 nodes_57_8 = true := by decide +kernel
def bk_57_8 : BT (List (List Nat)) := buildBucketsBT W_57 nodes_57_8
set_option maxRecDepth 500000 in
lemma bk_57_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_57 8 xs.toFinset) bk_57_8 :=
  buildBucketsBT_sound (by decide) gp_57 W_57_ok P_57_ok autos_57_ok bk_57_7_ok chk_57_8
set_option maxRecDepth 500000 in
lemma root_57_ok : forestRootCheck R_57 G_57 [(VAR 0,12,13),(VAR 1,12,14),(VAR 2,9,13),(VAR 3,5,13),(VAR 4,1,17),(VAR 5,1,33)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_57_in : bucketContainsBT bk_57_8 R_57 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_57 : Lower R_57 G_57 9 := lower_of_forestBT root_57_ok bk_57_8_ok root_57_in
def G_58 : Nat := 0xee88aa88ee88aa88ee88aa88ee88aa88
def R_58 : List Nat := varsOf 27
lemma low_58_ok : carryOK [(3,4),(2,3)] R_58 G_58 R_36 G_36 = true := by decide +kernel
lemma low_58 : Lower R_58 G_58 5 := carry_of low_58_ok low_36
def G_59 : Nat := 0xe888a888e888a888e888a888e888a888
def R_59 : List Nat := varsOf 31
lemma low_59_ok : liftCheck 0 4 R_59 G_59 R_58 G_58 [(VAR 2,9,13)] = true := by decide +kernel
lemma low_59 : Lower R_59 G_59 6 := lift_of low_59_ok low_58
def G_60 : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def R_60 : List Nat := varsOf 15
lemma low_60_ok : carryOK [(1,2)] R_60 G_60 R_0 G_0 = true := by decide +kernel
lemma low_60 : Lower R_60 G_60 4 := carry_of low_60_ok low_0
def G_61 : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def R_61 : List Nat := varsOf 31
lemma low_61_ok : liftCheck 16 0 R_61 G_61 R_60 G_60 [(VAR 4,10,26)] = true := by decide +kernel
lemma low_61 : Lower R_61 G_61 5 := lift_of low_61_ok low_60
def G_62 : Nat := 0xeac8eac0eac8eac0eac8eac0eac8eac0
def R_62 : List Nat := varsOf 31
lemma low_62_ok : liftCheck 0 16 R_62 G_62 R_0 G_0 [(VAR 4,3,19)] = true := by decide +kernel
lemma low_62 : Lower R_62 G_62 5 := lift_of low_62_ok low_0
def G_63 : Nat := 0xffccf0c0ffc0f0c0ffccf0c0ffc0f0c0
def R_63 : List Nat := varsOf 62
lemma low_63_ok : carryOK [(4,5),(3,4),(2,3),(1,4),(0,2)] R_63 G_63 R_61 G_61 = true := by decide +kernel
lemma low_63 : Lower R_63 G_63 5 := carry_of low_63_ok low_61
def G_64 : Nat := 0xeac8eac8eac0eac0eac8eac8eac0eac0
def R_64 : List Nat := varsOf 47
lemma low_64_ok : carryOK [(4,5)] R_64 G_64 R_62 G_62 = true := by decide +kernel
lemma low_64 : Lower R_64 G_64 5 := carry_of low_64_ok low_62
def G_65 : Nat := 0xeac0e0c0eac0e0c0eac0e0c0eac0e0c0
def R_65 : List Nat := varsOf 31
lemma low_65_ok : carryOK [(3,4),(2,3),(1,2),(0,2)] R_65 G_65 R_27 G_27 = true := by decide +kernel
lemma low_65 : Lower R_65 G_65 5 := carry_of low_65_ok low_27
def G_66 : Nat := 0xeac8e0c0eac0e0c0eac8e0c0eac0e0c0
def R_66 : List Nat := varsOf 63
def pos_66 : List Nat := [6,13,6,7,27,6,7,51,13,25,51,13,51,6,27,14,27,6,22,51,6,13,38,51,45]
def neg_66 : List Nat := [4,12,5,5,26,2,3,50,5,9,19,9,49,12,19,12,11,18,18,3,34,37,34,35,37]
def fmask_66 : Nat := fullMask 25
def base_66 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1a95fda,0x1a95f4c),(0xcccccccccccccccccccccccccccccccc,0xdff4fd,0xdf44f0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x176a96f,0x120a10f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x121cb12,0x1aa12),(0xffff0000ffff0000ffff0000ffff0000,0x8d5690,0x65490),(0xffffffff00000000ffffffff00000000,0x1c81480,0x1f01080)]
def steps_66 : List (Nat × Nat × Nat) := [(3,2,4)]
def W_66 : BT Decor := buildWiresBT 3 base_66 steps_66
def autosL_66 : List (List (Nat × Nat)) := [[]]
def autos_66 : BT (List (Nat × Nat)) := btOfList 1 autosL_66
def slicesL_66 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 16,5),some (subcubeFast 32 0,5),some (subcubeFast 0 32,5)]
def slices_66 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_66
def ps_66 : List PoolSpec := [(0,[]),(2,[]),(3,[]),(1,[])]
def P_66 : BT (Option BoundPool) := buildPoolsBT 2 W_66 R_66 slices_66 ps_66
set_option maxRecDepth 500000 in
lemma gp_66 : goodPairs G_66 pos_66 neg_66 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_66_ok : ∀ x ∈ base_66, faithful pos_66 neg_66 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_66_ok : btAll (fun x => faithful pos_66 neg_66 x ∧ x.1 < 2^128) W_66 := buildWiresBT_faithful base_66_ok
set_option maxRecDepth 500000 in
lemma autos_66_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_66 = G_66) autos_66 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_66_0_ok : sliceDirectCheck 0 1 0 R_66 G_66 R_63 G_63 = true := by decide +kernel
lemma sl_66_0 : Slice R_66 G_66 (subcubeFast 0 1) 5 := slice_fast_direct sl_66_0_ok low_63
lemma sl_66_1_ok : sliceDirectCheck 0 16 0 R_66 G_66 R_64 G_64 = true := by decide +kernel
lemma sl_66_1 : Slice R_66 G_66 (subcubeFast 0 16) 5 := slice_fast_direct sl_66_1_ok low_64
lemma sl_66_2_ok : sliceDirectCheck 32 0 0 R_66 G_66 R_65 G_65 = true := by decide +kernel
lemma sl_66_2 : Slice R_66 G_66 (subcubeFast 32 0) 5 := slice_fast_direct sl_66_2_ok low_65
lemma sl_66_3_ok : sliceDirectCheck 0 32 0 R_66 G_66 R_6 G_6 = true := by decide +kernel
lemma sl_66_3 : Slice R_66 G_66 (subcubeFast 0 32) 5 := slice_fast_direct sl_66_3_ok low_6
set_option maxRecDepth 500000 in
lemma slices_66_ok : btAll (fun o => ∀ p, o = some p → Slice R_66 G_66 p.1 p.2) slices_66 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_66 G_66 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_66_0) (forall_cons (fun _ h => by cases h; exact sl_66_1) (forall_cons (fun _ h => by cases h; exact sl_66_2) (forall_cons (fun _ h => by cases h; exact sl_66_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_66_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_66 G_66 c) P_66 := buildPoolsBT_sound slices_66_ok
def bk_66_init : BT (List (List Nat)) := BT.empty
lemma bk_66_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 (0 - 1) xs.toFinset) bk_66_init := trivial
def nodes_66_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_0 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_init 0 nodes_66_0 = true := by decide +kernel
def bk_66_0 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_0
set_option maxRecDepth 500000 in
lemma bk_66_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 0 xs.toFinset) bk_66_0 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_init_ok chk_66_0
def nodes_66_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_1 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_0 1 nodes_66_1 = true := by decide +kernel
def bk_66_1 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_1
set_option maxRecDepth 500000 in
lemma bk_66_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 1 xs.toFinset) bk_66_1 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_0_ok chk_66_1
def nodes_66_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_2 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_1 2 nodes_66_2 = true := by decide +kernel
def bk_66_2 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_2
set_option maxRecDepth 500000 in
lemma bk_66_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 2 xs.toFinset) bk_66_2 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_1_ok chk_66_2
def nodes_66_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_3 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_2 3 nodes_66_3 = true := by decide +kernel
def bk_66_3 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_3
set_option maxRecDepth 500000 in
lemma bk_66_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 3 xs.toFinset) bk_66_3 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_2_ok chk_66_3
def nodes_66_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_4 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_3 4 nodes_66_4 = true := by decide +kernel
def bk_66_4 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_4
set_option maxRecDepth 500000 in
lemma bk_66_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 4 xs.toFinset) bk_66_4 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_3_ok chk_66_4
def nodes_66_5 : List NodeSpec := [([6,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_5 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_4 5 nodes_66_5 = true := by decide +kernel
def bk_66_5 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_5
set_option maxRecDepth 500000 in
lemma bk_66_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 5 xs.toFinset) bk_66_5 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_4_ok chk_66_5
def nodes_66_6 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_66_6 : checkNodesBT W_66 G_66 fmask_66 P_66 autos_66 bk_66_5 6 nodes_66_6 = true := by decide +kernel
def bk_66_6 : BT (List (List Nat)) := buildBucketsBT W_66 nodes_66_6
set_option maxRecDepth 500000 in
lemma bk_66_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_66 6 xs.toFinset) bk_66_6 :=
  buildBucketsBT_sound (by decide) gp_66 W_66_ok P_66_ok autos_66_ok bk_66_5_ok chk_66_6
set_option maxRecDepth 500000 in
lemma root_66_ok : forestRootCheck R_66 G_66 [(VAR 0,12,13),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,5,13),(VAR 4,9,25),(VAR 5,19,51)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_66_in : bucketContainsBT bk_66_6 R_66 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_66 : Lower R_66 G_66 7 := lower_of_forestBT root_66_ok bk_66_6_ok root_66_in
def G_67 : Nat := 0xeeeeaa88eeeeaa88eeeeaa88eeeeaa88
def R_67 : List Nat := varsOf 27
lemma low_67_ok : carryOK [(2,4)] R_67 G_67 R_21 G_21 = true := by decide +kernel
lemma low_67 : Lower R_67 G_67 5 := carry_of low_67_ok low_21
def G_68 : Nat := 0xfeeefac8feeefac8feeefac8feeefac8
def R_68 : List Nat := varsOf 31
lemma low_68_ok : liftCheck 4 0 R_68 G_68 R_67 G_67 [(VAR 2,2,6)] = true := by decide +kernel
lemma low_68 : Lower R_68 G_68 6 := lift_of low_68_ok low_67
def G_69 : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def R_69 : List Nat := varsOf 31
lemma low_69_ok : liftCheck 8 0 R_69 G_69 R_22 G_22 [(VAR 3,2,10)] = true := by decide +kernel
lemma low_69 : Lower R_69 G_69 6 := lift_of low_69_ok low_22
def G_70 : Nat := 0xeeaaee88eeaaee88eeaaee88eeaaee88
def R_70 : List Nat := varsOf 27
lemma low_70_ok : carryOK [(3,4),(2,3)] R_70 G_70 R_21 G_21 = true := by decide +kernel
lemma low_70 : Lower R_70 G_70 5 := carry_of low_70_ok low_21
def G_71 : Nat := 0xeaaae888eaaae888eaaae888eaaae888
def R_71 : List Nat := varsOf 31
lemma low_71_ok : liftCheck 0 4 R_71 G_71 R_70 G_70 [(VAR 2,9,13)] = true := by decide +kernel
lemma low_71 : Lower R_71 G_71 6 := lift_of low_71_ok low_70
def G_72 : Nat := 0xeeeaece0eeeaece0eeeaece0eeeaece0
def R_72 : List Nat := varsOf 31
lemma low_72_ok : liftCheck 8 0 R_72 G_72 R_5 G_5 [(VAR 3,2,10)] = true := by decide +kernel
lemma low_72 : Lower R_72 G_72 5 := lift_of low_72_ok low_5
def G_73 : Nat := 0xffc0fcc0ffc0fcc0ffc0fcc0ffc0fcc0
def R_73 : List Nat := varsOf 30
lemma low_73_ok : carryOK [(3,4),(0,3)] R_73 G_73 R_21 G_21 = true := by decide +kernel
lemma low_73 : Lower R_73 G_73 5 := carry_of low_73_ok low_21
def G_74 : Nat := 0xeac0e8c0eac0e8c0eac0e8c0eac0e8c0
def R_74 : List Nat := varsOf 31
lemma low_74_ok : liftCheck 0 1 R_74 G_74 R_73 G_73 [(VAR 0,10,11)] = true := by decide +kernel
lemma low_74 : Lower R_74 G_74 6 := lift_of low_74_ok low_73
def G_75 : Nat := 0xfffafafaffaaf0a0fffafafaffaaf0a0
def R_75 : List Nat := varsOf 61
lemma low_75_ok : carryOK [(4,5),(3,4),(2,3),(1,2)] R_75 G_75 R_68 G_68 = true := by decide +kernel
lemma low_75 : Lower R_75 G_75 6 := carry_of low_75_ok low_68
def G_76 : Nat := 0xeeeeeeeeeeaacc88eeeeeeeeeeaacc88
def R_76 : List Nat := varsOf 59
lemma low_76_ok : carryOK [(2,5)] R_76 G_76 R_69 G_69 = true := by decide +kernel
lemma low_76 : Lower R_76 G_76 6 := carry_of low_76_ok low_69
def G_77 : Nat := 0xeaeaeaeaaaaa8080eaeaeaeaaaaa8080
def R_77 : List Nat := varsOf 55
lemma low_77_ok : carryOK [(3,5),(1,5)] R_77 G_77 R_71 G_71 = true := by decide +kernel
lemma low_77 : Lower R_77 G_77 6 := carry_of low_77_ok low_71
def G_78 : Nat := 0xeeeeeaeaeeeec0c0eeeeeaeaeeeec0c0
def R_78 : List Nat := varsOf 55
lemma low_78_ok : carryOK [(4,5),(3,4),(2,4)] R_78 G_78 R_72 G_72 = true := by decide +kernel
lemma low_78 : Lower R_78 G_78 5 := carry_of low_78_ok low_72
def G_79 : Nat := 0xeaeaeaeac080c080eaeaeaeac080c080
def R_79 : List Nat := varsOf 47
lemma low_79_ok : carryOK [(4,5),(3,5),(2,5),(0,1)] R_79 G_79 R_74 G_74 = true := by decide +kernel
lemma low_79 : Lower R_79 G_79 6 := carry_of low_79_ok low_74
def G_80 : Nat := 0xeeaac080eeaac080eeaac080eeaac080
def R_80 : List Nat := varsOf 31
lemma low_80_ok : carryOK [(2,4),(0,1)] R_80 G_80 R_6 G_6 = true := by decide +kernel
lemma low_80 : Lower R_80 G_80 5 := carry_of low_80_ok low_6
def G_81 : Nat := 0xeeeaeaeaeeaac080eeeaeaeaeeaac080
def R_81 : List Nat := varsOf 63
def pos_81 : List Nat := [14,17,7,7,14,7,14,17,38,26,38,17,38,26,33,58,35,21,26,26,17,21,54,26,54,58,25,33,17,41]
def neg_81 : List Nat := [12,16,5,6,10,3,6,24,36,18,34,1,6,50,1,50,42,28,10,24,5,5,50,42,22,42,24,32,48,9]
def fmask_81 : Nat := fullMask 30
def base_81 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3c3348ae,0x20304824),(0xcccccccccccccccccccccccccccccccc,0x3cdb77d,0x3c5b678),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x162157d,0x132114d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x268ca251,0x268f0091),(0xffff0000ffff0000ffff0000ffff0000,0x17feaa82,0x154aa282),(0xffffffff00000000ffffffff00000000,0x2b41d500,0x1ac1a500)]
def steps_81 : List (Nat × Nat × Nat) := [(1,0,3),(1,0,5)]
def W_81 : BT Decor := buildWiresBT 3 base_81 steps_81
def autosL_81 : List (List (Nat × Nat)) := [[]]
def autos_81 : BT (List (Nat × Nat)) := btOfList 1 autosL_81
def slicesL_81 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,5),some (subcubeFast 0 2,6),some (subcubeFast 1 2,4),some (subcubeFast 0 4,6),some (subcubeFast 8 0,6),some (subcubeFast 0 8,5),some (subcubeFast 16 0,6),some (subcubeFast 32 0,5)]
def slices_81 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_81
def ps_81 : List PoolSpec := [(2,[]),(4,[]),(5,[]),(1,[]),(3,[]),(0,[]),(6,[]),(7,[])]
def P_81 : BT (Option BoundPool) := buildPoolsBT 3 W_81 R_81 slices_81 ps_81
set_option maxRecDepth 500000 in
lemma gp_81 : goodPairs G_81 pos_81 neg_81 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_81_ok : ∀ x ∈ base_81, faithful pos_81 neg_81 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_81_ok : btAll (fun x => faithful pos_81 neg_81 x ∧ x.1 < 2^128) W_81 := buildWiresBT_faithful base_81_ok
set_option maxRecDepth 500000 in
lemma autos_81_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_81 = G_81) autos_81 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_81_0_ok : sliceDirectCheck 1 0 0 R_81 G_81 R_42 G_42 = true := by decide +kernel
lemma sl_81_0 : Slice R_81 G_81 (subcubeFast 1 0) 5 := slice_fast_direct sl_81_0_ok low_42
lemma sl_81_1_ok : sliceDirectCheck 0 2 0 R_81 G_81 R_75 G_75 = true := by decide +kernel
lemma sl_81_1 : Slice R_81 G_81 (subcubeFast 0 2) 6 := slice_fast_direct sl_81_1_ok low_75
lemma sl_81_2_ok : sliceDirectCheck 1 2 0 R_81 G_81 R_44 G_44 = true := by decide +kernel
lemma sl_81_2 : Slice R_81 G_81 (subcubeFast 1 2) 4 := slice_fast_direct sl_81_2_ok low_44
lemma sl_81_3_ok : sliceDirectCheck 0 4 0 R_81 G_81 R_76 G_76 = true := by decide +kernel
lemma sl_81_3 : Slice R_81 G_81 (subcubeFast 0 4) 6 := slice_fast_direct sl_81_3_ok low_76
lemma sl_81_4_ok : sliceDirectCheck 8 0 0 R_81 G_81 R_77 G_77 = true := by decide +kernel
lemma sl_81_4 : Slice R_81 G_81 (subcubeFast 8 0) 6 := slice_fast_direct sl_81_4_ok low_77
lemma sl_81_5_ok : sliceDirectCheck 0 8 0 R_81 G_81 R_78 G_78 = true := by decide +kernel
lemma sl_81_5 : Slice R_81 G_81 (subcubeFast 0 8) 5 := slice_fast_direct sl_81_5_ok low_78
lemma sl_81_6_ok : sliceDirectCheck 16 0 0 R_81 G_81 R_79 G_79 = true := by decide +kernel
lemma sl_81_6 : Slice R_81 G_81 (subcubeFast 16 0) 6 := slice_fast_direct sl_81_6_ok low_79
lemma sl_81_7_ok : sliceDirectCheck 32 0 0 R_81 G_81 R_80 G_80 = true := by decide +kernel
lemma sl_81_7 : Slice R_81 G_81 (subcubeFast 32 0) 5 := slice_fast_direct sl_81_7_ok low_80
set_option maxRecDepth 500000 in
lemma slices_81_ok : btAll (fun o => ∀ p, o = some p → Slice R_81 G_81 p.1 p.2) slices_81 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_81 G_81 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_81_0) (forall_cons (fun _ h => by cases h; exact sl_81_1) (forall_cons (fun _ h => by cases h; exact sl_81_2) (forall_cons (fun _ h => by cases h; exact sl_81_3) (forall_cons (fun _ h => by cases h; exact sl_81_4) (forall_cons (fun _ h => by cases h; exact sl_81_5) (forall_cons (fun _ h => by cases h; exact sl_81_6) (forall_cons (fun _ h => by cases h; exact sl_81_7) (fun _ h => (List.not_mem_nil h).elim)))))))))
set_option maxRecDepth 500000 in
lemma P_81_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_81 G_81 c) P_81 := buildPoolsBT_sound slices_81_ok
def bk_81_init : BT (List (List Nat)) := BT.empty
lemma bk_81_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 (0 - 1) xs.toFinset) bk_81_init := trivial
def nodes_81_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_0 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_init 0 nodes_81_0 = true := by decide +kernel
def bk_81_0 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_0
set_option maxRecDepth 500000 in
lemma bk_81_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 0 xs.toFinset) bk_81_0 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_init_ok chk_81_0
def nodes_81_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_1 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_0 1 nodes_81_1 = true := by decide +kernel
def bk_81_1 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_1
set_option maxRecDepth 500000 in
lemma bk_81_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 1 xs.toFinset) bk_81_1 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_0_ok chk_81_1
def nodes_81_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_2 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_1 2 nodes_81_2 = true := by decide +kernel
def bk_81_2 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_2
set_option maxRecDepth 500000 in
lemma bk_81_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 2 xs.toFinset) bk_81_2 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_1_ok chk_81_2
def nodes_81_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_3 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_2 3 nodes_81_3 = true := by decide +kernel
def bk_81_3 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_3
set_option maxRecDepth 500000 in
lemma bk_81_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 3 xs.toFinset) bk_81_3 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_2_ok chk_81_3
def nodes_81_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_4 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_3 4 nodes_81_4 = true := by decide +kernel
def bk_81_4 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_4
set_option maxRecDepth 500000 in
lemma bk_81_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 4 xs.toFinset) bk_81_4 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_3_ok chk_81_4
def nodes_81_5 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_5 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_4 5 nodes_81_5 = true := by decide +kernel
def bk_81_5 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_5
set_option maxRecDepth 500000 in
lemma bk_81_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 5 xs.toFinset) bk_81_5 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_4_ok chk_81_5
def nodes_81_6 : List NodeSpec := [([6,0,1,2,4,5],[0,1,2],[]),([7,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_6 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_5 6 nodes_81_6 = true := by decide +kernel
def bk_81_6 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_6
set_option maxRecDepth 500000 in
lemma bk_81_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 6 xs.toFinset) bk_81_6 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_5_ok chk_81_6
def nodes_81_7 : List NodeSpec := [([0,1,2,3,4,5],[3,4,1,5,6,7],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_81_7 : checkNodesBT W_81 G_81 fmask_81 P_81 autos_81 bk_81_6 7 nodes_81_7 = true := by decide +kernel
def bk_81_7 : BT (List (List Nat)) := buildBucketsBT W_81 nodes_81_7
set_option maxRecDepth 500000 in
lemma bk_81_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_81 7 xs.toFinset) bk_81_7 :=
  buildBucketsBT_sound (by decide) gp_81 W_81_ok P_81_ok autos_81_ok bk_81_6_ok chk_81_7
set_option maxRecDepth 500000 in
lemma root_81_ok : forestRootCheck R_81 G_81 [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,6,14),(VAR 4,1,17),(VAR 5,1,33)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_81_in : bucketContainsBT bk_81_7 R_81 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_81 : Lower R_81 G_81 8 := lower_of_forestBT root_81_ok bk_81_7_ok root_81_in
def G_82 : Nat := 0xfafaf0f0fa000000fafaf0f0fa000000
def R_82 : List Nat := varsOf 61
lemma low_82_ok : carryOK [(3,4),(2,5),(1,2),(0,4)] R_82 G_82 R_6 G_6 = true := by decide +kernel
lemma low_82 : Lower R_82 G_82 5 := carry_of low_82_ok low_6
def G_83 : Nat := 0xfffff0f0ff000000fffff0f0ff000000
def R_83 : List Nat := varsOf 60
lemma low_83_ok : carryOK [(1,5),(0,4)] R_83 G_83 R_0 G_0 = true := by decide +kernel
lemma low_83 : Lower R_83 G_83 4 := carry_of low_83_ok low_0
def G_84 : Nat := 0xffccffccff000000ffccffccff000000
def R_84 : List Nat := varsOf 58
lemma low_84_ok : carryOK [(3,4),(2,5),(1,5),(0,3)] R_84 G_84 R_0 G_0 = true := by decide +kernel
lemma low_84 : Lower R_84 G_84 4 := carry_of low_84_ok low_0
def G_85 : Nat := 0xeaeae0e0eaea0000eaeae0e0eaea0000
def R_85 : List Nat := varsOf 55
lemma low_85_ok : carryOK [(4,5),(3,4),(2,4),(1,2),(0,2)] R_85 G_85 R_6 G_6 = true := by decide +kernel
lemma low_85 : Lower R_85 G_85 5 := carry_of low_85_ok low_6
def G_86 : Nat := 0xfafaf0f0fafa0000fafaf0f0fafa0000
def R_86 : List Nat := varsOf 53
lemma low_86_ok : carryOK [(3,5),(1,4),(0,2)] R_86 G_86 R_0 G_0 = true := by decide +kernel
lemma low_86 : Lower R_86 G_86 4 := carry_of low_86_ok low_0
def G_87 : Nat := 0xeac8eac8ea00ea00eac8eac8ea00ea00
def R_87 : List Nat := varsOf 47
lemma low_87_ok : carryOK [(4,5),(2,3),(0,1)] R_87 G_87 R_6 G_6 = true := by decide +kernel
lemma low_87 : Lower R_87 G_87 5 := carry_of low_87_ok low_6
def G_88 : Nat := 0xeecceeccee00ee00eecceeccee00ee00
def R_88 : List Nat := varsOf 43
lemma low_88_ok : carryOK [(3,5),(2,3),(1,3),(0,1)] R_88 G_88 R_0 G_0 = true := by decide +kernel
lemma low_88 : Lower R_88 G_88 4 := carry_of low_88_ok low_0
def G_89 : Nat := 0xeac8e0c0ea000000eac8e0c0ea000000
def R_89 : List Nat := varsOf 63
def pos_89 : List Nat := [25,30,25,39,27,30,25,39,29,30,51,45,30,25,45,25,38,25,45,30,51,45,25,51,25,51]
def neg_89 : List Nat := [24,28,26,37,26,26,28,35,28,22,50,41,14,8,37,41,6,9,13,23,35,44,56,49,17,19]
def fmask_89 : Nat := fullMask 26
def base_89 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f6eddd,0x39ec888),(0xcccccccccccccccccccccccccccccccc,0x29916ba,0x21916b4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2d5baa,0x2d534a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x16efb77,0x66b977),(0xffff0000ffff0000ffff0000ffff0000,0x3dab777,0x3c80777),(0xffffffff00000000ffffffff00000000,0x2b54c88,0xf0cc88)]
def steps_89 : List (Nat × Nat × Nat) := [(0,0,3),(3,6,1),(0,0,5)]
def W_89 : BT Decor := buildWiresBT 4 base_89 steps_89
def autosL_89 : List (List (Nat × Nat)) := [[],[(3,4),(1,2)],[(4,5),(2,3),(0,1)],[(4,5),(3,5),(2,3),(1,3),(0,1)],[(4,5),(3,4),(2,4),(1,2),(0,2)],[(3,5),(1,4),(0,2)],[(3,4),(2,5),(1,5),(0,3)]]
def autos_89 : BT (List (Nat × Nat)) := btOfList 3 autosL_89
def slicesL_89 : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,5),some (subcubeFast 0 3,4),some (subcubeFast 0 5,4),some (subcubeFast 0 8,5),some (subcubeFast 0 10,4),some (subcubeFast 0 16,5),some (subcubeFast 0 20,4),some (subcubeFast 0 32,5),some (subcubeFast 0 40,4),some (subcubeFast 0 48,4)]
def slices_89 : BT (Option (Nat × Nat)) := btOfList 4 slicesL_89
def ps_89 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(7,[]),(4,[]),(6,[]),(8,[]),(9,[])]
def P_89 : BT (Option BoundPool) := buildPoolsBT 4 W_89 R_89 slices_89 ps_89
set_option maxRecDepth 500000 in
lemma gp_89 : goodPairs G_89 pos_89 neg_89 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_89_ok : ∀ x ∈ base_89, faithful pos_89 neg_89 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_89_ok : btAll (fun x => faithful pos_89 neg_89 x ∧ x.1 < 2^128) W_89 := buildWiresBT_faithful base_89_ok
set_option maxRecDepth 500000 in
lemma autos_89_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_89 = G_89) autos_89 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_89_0_ok : sliceDirectCheck 0 2 0 R_89 G_89 R_82 G_82 = true := by decide +kernel
lemma sl_89_0 : Slice R_89 G_89 (subcubeFast 0 2) 5 := slice_fast_direct sl_89_0_ok low_82
lemma sl_89_1_ok : sliceDirectCheck 0 3 0 R_89 G_89 R_83 G_83 = true := by decide +kernel
lemma sl_89_1 : Slice R_89 G_89 (subcubeFast 0 3) 4 := slice_fast_direct sl_89_1_ok low_83
lemma sl_89_2_ok : sliceDirectCheck 0 5 0 R_89 G_89 R_84 G_84 = true := by decide +kernel
lemma sl_89_2 : Slice R_89 G_89 (subcubeFast 0 5) 4 := slice_fast_direct sl_89_2_ok low_84
lemma sl_89_3_ok : sliceDirectCheck 0 8 0 R_89 G_89 R_85 G_85 = true := by decide +kernel
lemma sl_89_3 : Slice R_89 G_89 (subcubeFast 0 8) 5 := slice_fast_direct sl_89_3_ok low_85
lemma sl_89_4_ok : sliceDirectCheck 0 10 0 R_89 G_89 R_86 G_86 = true := by decide +kernel
lemma sl_89_4 : Slice R_89 G_89 (subcubeFast 0 10) 4 := slice_fast_direct sl_89_4_ok low_86
lemma sl_89_5_ok : sliceDirectCheck 0 16 0 R_89 G_89 R_87 G_87 = true := by decide +kernel
lemma sl_89_5 : Slice R_89 G_89 (subcubeFast 0 16) 5 := slice_fast_direct sl_89_5_ok low_87
lemma sl_89_6_ok : sliceDirectCheck 0 20 0 R_89 G_89 R_88 G_88 = true := by decide +kernel
lemma sl_89_6 : Slice R_89 G_89 (subcubeFast 0 20) 4 := slice_fast_direct sl_89_6_ok low_88
lemma sl_89_7_ok : sliceDirectCheck 0 32 0 R_89 G_89 R_6 G_6 = true := by decide +kernel
lemma sl_89_7 : Slice R_89 G_89 (subcubeFast 0 32) 5 := slice_fast_direct sl_89_7_ok low_6
lemma sl_89_8_ok : sliceDirectCheck 0 40 0 R_89 G_89 R_5 G_5 = true := by decide +kernel
lemma sl_89_8 : Slice R_89 G_89 (subcubeFast 0 40) 4 := slice_fast_direct sl_89_8_ok low_5
lemma sl_89_9_ok : sliceDirectCheck 0 48 0 R_89 G_89 R_0 G_0 = true := by decide +kernel
lemma sl_89_9 : Slice R_89 G_89 (subcubeFast 0 48) 4 := slice_fast_direct sl_89_9_ok low_0
set_option maxRecDepth 500000 in
lemma slices_89_ok : btAll (fun o => ∀ p, o = some p → Slice R_89 G_89 p.1 p.2) slices_89 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_89 G_89 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_89_0) (forall_cons (fun _ h => by cases h; exact sl_89_1) (forall_cons (fun _ h => by cases h; exact sl_89_2) (forall_cons (fun _ h => by cases h; exact sl_89_3) (forall_cons (fun _ h => by cases h; exact sl_89_4) (forall_cons (fun _ h => by cases h; exact sl_89_5) (forall_cons (fun _ h => by cases h; exact sl_89_6) (forall_cons (fun _ h => by cases h; exact sl_89_7) (forall_cons (fun _ h => by cases h; exact sl_89_8) (forall_cons (fun _ h => by cases h; exact sl_89_9) (fun _ h => (List.not_mem_nil h).elim)))))))))))
set_option maxRecDepth 500000 in
lemma P_89_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_89 G_89 c) P_89 := buildPoolsBT_sound slices_89_ok
def bk_89_init : BT (List (List Nat)) := BT.empty
lemma bk_89_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 (0 - 1) xs.toFinset) bk_89_init := trivial
def nodes_89_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_0 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_init 0 nodes_89_0 = true := by decide +kernel
def bk_89_0 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_0
set_option maxRecDepth 500000 in
lemma bk_89_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 0 xs.toFinset) bk_89_0 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_init_ok chk_89_0
def nodes_89_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_1 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_0 1 nodes_89_1 = true := by decide +kernel
def bk_89_1 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_1
set_option maxRecDepth 500000 in
lemma bk_89_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 1 xs.toFinset) bk_89_1 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_0_ok chk_89_1
def nodes_89_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_2 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_1 2 nodes_89_2 = true := by decide +kernel
def bk_89_2 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_2
set_option maxRecDepth 500000 in
lemma bk_89_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 2 xs.toFinset) bk_89_2 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_1_ok chk_89_2
def nodes_89_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_3 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_2 3 nodes_89_3 = true := by decide +kernel
def bk_89_3 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_3
set_option maxRecDepth 500000 in
lemma bk_89_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 3 xs.toFinset) bk_89_3 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_2_ok chk_89_3
def nodes_89_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_4 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_3 4 nodes_89_4 = true := by decide +kernel
def bk_89_4 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_4
set_option maxRecDepth 500000 in
lemma bk_89_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 4 xs.toFinset) bk_89_4 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_3_ok chk_89_4
def nodes_89_5 : List NodeSpec := [([7,0,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_5 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_4 5 nodes_89_5 = true := by decide +kernel
def bk_89_5 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_5
set_option maxRecDepth 500000 in
lemma bk_89_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 5 xs.toFinset) bk_89_5 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_4_ok chk_89_5
def nodes_89_6 : List NodeSpec := [([6,0,1,2,3,4,5],[0],[0]),([8,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_6 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_5 6 nodes_89_6 = true := by decide +kernel
def bk_89_6 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_6
set_option maxRecDepth 500000 in
lemma bk_89_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 6 xs.toFinset) bk_89_6 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_5_ok chk_89_6
def nodes_89_7 : List NodeSpec := [([0,1,2,3,4,5],[1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_89_7 : checkNodesBT W_89 G_89 fmask_89 P_89 autos_89 bk_89_6 7 nodes_89_7 = true := by decide +kernel
def bk_89_7 : BT (List (List Nat)) := buildBucketsBT W_89 nodes_89_7
set_option maxRecDepth 500000 in
lemma bk_89_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_89 7 xs.toFinset) bk_89_7 :=
  buildBucketsBT_sound (by decide) gp_89 W_89_ok P_89_ok autos_89_ok bk_89_6_ok chk_89_7
set_option maxRecDepth 500000 in
lemma root_89_ok : forestRootCheck R_89 G_89 [(VAR 0,24,25),(VAR 1,28,30),(VAR 2,26,30),(VAR 3,17,25),(VAR 4,9,25),(VAR 5,6,38)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_89_in : bucketContainsBT bk_89_7 R_89 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_89 : Lower R_89 G_89 8 := lower_of_forestBT root_89_ok bk_89_7_ok root_89_in
def G_90 : Nat := 0xccc0c0c0c0c0c0c0cc00c000c000c000
def R_90 : List Nat := varsOf 126
lemma low_90_ok : carryOK [(5,6),(4,5),(3,4),(2,3),(1,2),(0,1)] R_90 G_90 R_4 G_4 = true := by decide +kernel
lemma low_90 : Lower R_90 G_90 6 := carry_of low_90_ok low_4
def G_91 : Nat := 0xffffffffffffffffffffc0c0f000c000
def R_91 : List Nat := varsOf 126
lemma low_91_ok : carryOK [(3,5),(2,4),(1,2),(0,6)] R_91 G_91 R_8 G_8 = true := by decide +kernel
lemma low_91 : Lower R_91 G_91 6 := carry_of low_91_ok low_8
def G_92 : Nat := 0xfffafafafafafafaffaaf0a0f000f000
def R_92 : List Nat := varsOf 125
lemma low_92_ok : carryOK [(5,6),(3,4),(2,5),(1,2),(0,2)] R_92 G_92 R_16 G_16 = true := by decide +kernel
lemma low_92 : Lower R_92 G_92 8 := carry_of low_92_ok low_16
def G_93 : Nat := 0xfff0f0f0f0f0f0f0ff00f000f000f000
def R_93 : List Nat := varsOf 124
lemma low_93_ok : carryOK [(4,6),(3,5),(2,4),(1,3),(0,2)] R_93 G_93 R_2 G_2 = true := by decide +kernel
lemma low_93 : Lower R_93 G_93 5 := carry_of low_93_ok low_2
def G_94 : Nat := 0xfffffffffffffffffffff0f0f000f000
def R_94 : List Nat := varsOf 124
lemma low_94_ok : carryOK [(3,4),(2,5),(1,2),(0,6)] R_94 G_94 R_17 G_17 = true := by decide +kernel
lemma low_94 : Lower R_94 G_94 5 := carry_of low_94_ok low_17
def G_95 : Nat := 0xeeaaaaaaaaaaaaaaeeaa000000000000
def R_95 : List Nat := varsOf 123
lemma low_95_ok : carryOK [(5,6),(2,5),(1,4)] R_95 G_95 R_19 G_19 = true := by decide +kernel
lemma low_95 : Lower R_95 G_95 6 := carry_of low_95_ok low_19
def G_96 : Nat := 0xeeeeeeeeeeeeeeeeeeaacc88ee00cc00
def R_96 : List Nat := varsOf 123
lemma low_96_ok : carryOK [(2,6)] R_96 G_96 R_25 G_25 = true := by decide +kernel
lemma low_96 : Lower R_96 G_96 7 := carry_of low_96_ok low_25
def G_97 : Nat := 0xffaaaaaaaaaaaaaaffaa000000000000
def R_97 : List Nat := varsOf 121
lemma low_97_ok : carryOK [(4,6),(2,5),(1,4)] R_97 G_97 R_27 G_27 = true := by decide +kernel
lemma low_97 : Lower R_97 G_97 5 := carry_of low_97_ok low_27
def G_98 : Nat := 0xeaeaeaeaeaeaeaeaaaaa808000000000
def R_98 : List Nat := varsOf 119
lemma low_98_ok : carryOK [(4,5),(3,6),(1,6)] R_98 G_98 R_29 G_29 = true := by decide +kernel
lemma low_98 : Lower R_98 G_98 7 := carry_of low_98_ok low_29
def G_99 : Nat := 0xeeeeeaeaeaeaeaeaeeeec0c0e0e0c0c0
def R_99 : List Nat := varsOf 119
lemma low_99_ok : carryOK [(5,6),(4,5),(3,4)] R_99 G_99 R_35 G_35 = true := by decide +kernel
lemma low_99 : Lower R_99 G_99 7 := carry_of low_99_ok low_35
def G_100 : Nat := 0xffffffffffffffffffffc0c0f0f0c0c0
def R_100 : List Nat := varsOf 118
lemma low_100_ok : carryOK [(3,5),(2,4),(1,2),(0,6)] R_100 G_100 R_17 G_17 = true := by decide +kernel
lemma low_100 : Lower R_100 G_100 5 := carry_of low_100_ok low_17
def G_101 : Nat := 0xfafafafafafafafaaaaaa0a000000000
def R_101 : List Nat := varsOf 117
lemma low_101_ok : carryOK [(3,5),(1,6)] R_101 G_101 R_23 G_23 = true := by decide +kernel
lemma low_101 : Lower R_101 G_101 6 := carry_of low_101_ok low_23
def G_102 : Nat := 0xeeeeeeeeeeeeeeeeaaaa888800000000
def R_102 : List Nat := varsOf 115
lemma low_102_ok : carryOK [(3,5),(2,6),(1,6)] R_102 G_102 R_23 G_23 = true := by decide +kernel
lemma low_102 : Lower R_102 G_102 6 := carry_of low_102_ok low_23
def G_103 : Nat := 0xeeeeaaaaaaaaaaaaeeee000000000000
def R_103 : List Nat := varsOf 115
lemma low_103_ok : carryOK [(4,6),(3,4),(2,5),(1,4)] R_103 G_103 R_27 G_27 = true := by decide +kernel
lemma low_103 : Lower R_103 G_103 5 := carry_of low_103_ok low_27
def G_104 : Nat := 0xeaeaeaeaeaeaeaeac080c080c000c000
def R_104 : List Nat := varsOf 111
lemma low_104_ok : carryOK [(4,6),(3,6),(2,6),(1,6),(0,1)] R_104 G_104 R_40 G_40 = true := by decide +kernel
lemma low_104 : Lower R_104 G_104 7 := carry_of low_104_ok low_40
def G_105 : Nat := 0xeeeaeeeaeaeaeaeaeeaaeeaae000e000
def R_105 : List Nat := varsOf 111
lemma low_105_ok : carryOK [(5,6),(4,5)] R_105 G_105 R_57 G_57 = true := by decide +kernel
lemma low_105 : Lower R_105 G_105 9 := carry_of low_105_ok low_57
def G_106 : Nat := 0xccc0ccc0c0c0c0c0cc00cc00c000c000
def R_106 : List Nat := varsOf 110
lemma low_106_ok : carryOK [(4,6),(3,5),(2,3),(1,2),(0,1)] R_106 G_106 R_41 G_41 = true := by decide +kernel
lemma low_106 : Lower R_106 G_106 5 := carry_of low_106_ok low_41
def G_107 : Nat := 0xfafafafafafafafaf0a0f0a0f000f000
def R_107 : List Nat := varsOf 109
lemma low_107_ok : carryOK [(4,5),(1,6),(0,2)] R_107 G_107 R_38 G_38 = true := by decide +kernel
lemma low_107 : Lower R_107 G_107 6 := carry_of low_107_ok low_38
def G_108 : Nat := 0xfffafffafafafafaffaaffaaf000f000
def R_108 : List Nat := varsOf 109
lemma low_108_ok : carryOK [(4,6),(3,5),(2,3),(1,2)] R_108 G_108 R_14 G_14 = true := by decide +kernel
lemma low_108 : Lower R_108 G_108 7 := carry_of low_108_ok low_14
def G_109 : Nat := 0xfff0fff0f0f0f0f0ff00ff00f000f000
def R_109 : List Nat := varsOf 108
lemma low_109_ok : carryOK [(3,6),(2,5),(1,3),(0,2)] R_109 G_109 R_0 G_0 = true := by decide +kernel
lemma low_109 : Lower R_109 G_109 4 := carry_of low_109_ok low_0
def G_110 : Nat := 0xeeeeeeeeeeeeeeeecc88cc88cc00cc00
def R_110 : List Nat := varsOf 107
lemma low_110_ok : carryOK [(4,5),(2,6),(1,6),(0,1)] R_110 G_110 R_38 G_38 = true := by decide +kernel
lemma low_110 : Lower R_110 G_110 6 := carry_of low_110_ok low_38
def G_111 : Nat := 0xeeaaeeaaaaaaaaaaeeaaeeaa00000000
def R_111 : List Nat := varsOf 107
lemma low_111_ok : carryOK [(4,6),(3,5),(2,3),(1,5)] R_111 G_111 R_2 G_2 = true := by decide +kernel
lemma low_111 : Lower R_111 G_111 5 := carry_of low_111_ok low_2
def G_112 : Nat := 0xeaeaeaeaeaeaeaea8080808000000000
def R_112 : List Nat := varsOf 103
lemma low_112_ok : carryOK [(4,5),(3,6),(1,6),(0,6)] R_112 G_112 R_59 G_59 = true := by decide +kernel
lemma low_112 : Lower R_112 G_112 6 := carry_of low_112_ok low_59
def G_113 : Nat := 0xeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0
def R_113 : List Nat := varsOf 103
lemma low_113_ok : carryOK [(4,6),(3,5)] R_113 G_113 R_31 G_31 = true := by decide +kernel
lemma low_113 : Lower R_113 G_113 5 := carry_of low_113_ok low_31
def G_114 : Nat := 0xeaeaeaeaeaeaeaeae000c000e000c000
def R_114 : List Nat := varsOf 95
lemma low_114_ok : carryOK [(5,6),(4,6),(3,6),(2,6),(1,2),(0,2)] R_114 G_114 R_66 G_66 = true := by decide +kernel
lemma low_114 : Lower R_114 G_114 7 := carry_of low_114_ok low_66
def G_115 : Nat := 0xeeeaeaeaeeeaeaeaeeaac080eeaac080
def R_115 : List Nat := varsOf 95
lemma low_115_ok : carryOK [(5,6)] R_115 G_115 R_81 G_81 = true := by decide +kernel
lemma low_115 : Lower R_115 G_115 8 := carry_of low_115_ok low_81
def G_116 : Nat := 0xccc0c0c0ccc0c0c0cc00c000cc00c000
def R_116 : List Nat := varsOf 94
lemma low_116_ok : carryOK [(4,6),(3,4),(2,3),(1,2),(0,1)] R_116 G_116 R_41 G_41 = true := by decide +kernel
lemma low_116 : Lower R_116 G_116 5 := carry_of low_116_ok low_41
def G_117 : Nat := 0xfafafafafafafafaf000f000f000f000
def R_117 : List Nat := varsOf 77
lemma low_117_ok : carryOK [(1,6),(0,2)] R_117 G_117 R_0 G_0 = true := by decide +kernel
lemma low_117 : Lower R_117 G_117 4 := carry_of low_117_ok low_0
def G_118 : Nat := 0xfffafafafffafafaffaaf0a0ffaaf0a0
def R_118 : List Nat := varsOf 93
lemma low_118_ok : carryOK [(4,6),(3,4),(2,3),(1,2)] R_118 G_118 R_68 G_68 = true := by decide +kernel
lemma low_118 : Lower R_118 G_118 6 := carry_of low_118_ok low_68
def G_119 : Nat := 0xfff0f0f0fff0f0f0ff00f000ff00f000
def R_119 : List Nat := varsOf 92
lemma low_119_ok : carryOK [(3,6),(2,4),(1,3),(0,2)] R_119 G_119 R_0 G_0 = true := by decide +kernel
lemma low_119 : Lower R_119 G_119 4 := carry_of low_119_ok low_0
def G_120 : Nat := 0xeeeeeeeeeeeeeeeeee00cc00ee00cc00
def R_120 : List Nat := varsOf 91
lemma low_120_ok : carryOK [(2,6),(0,1)] R_120 G_120 R_61 G_61 = true := by decide +kernel
lemma low_120 : Lower R_120 G_120 5 := carry_of low_120_ok low_61
def G_121 : Nat := 0xeeaaaaaaeeaaaaaaeeaa0000eeaa0000
def R_121 : List Nat := varsOf 91
lemma low_121_ok : carryOK [(4,6),(3,4),(2,3),(1,4)] R_121 G_121 R_2 G_2 = true := by decide +kernel
lemma low_121 : Lower R_121 G_121 5 := carry_of low_121_ok low_2
def G_122 : Nat := 0xeeeeeeeeeeeeeeeeeeaacc88eeaacc88
def R_122 : List Nat := varsOf 91
lemma low_122_ok : carryOK [(2,6)] R_122 G_122 R_69 G_69 = true := by decide +kernel
lemma low_122 : Lower R_122 G_122 6 := carry_of low_122_ok low_69
def G_123 : Nat := 0xffaaaaaaffaaaaaaffaa0000ffaa0000
def R_123 : List Nat := varsOf 89
lemma low_123_ok : carryOK [(3,6),(2,3),(1,4)] R_123 G_123 R_0 G_0 = true := by decide +kernel
lemma low_123 : Lower R_123 G_123 4 := carry_of low_123_ok low_0
def G_124 : Nat := 0xeaeaeaeaeaeaeaeae0e0c0c0e0e0c0c0
def R_124 : List Nat := varsOf 87
lemma low_124_ok : carryOK [(3,6),(1,2)] R_124 G_124 R_62 G_62 = true := by decide +kernel
lemma low_124 : Lower R_124 G_124 5 := carry_of low_124_ok low_62
def G_125 : Nat := 0xeaeaeaeaeaeaeaeaaaaa8080aaaa8080
def R_125 : List Nat := varsOf 87
lemma low_125_ok : carryOK [(3,6),(1,6)] R_125 G_125 R_71 G_71 = true := by decide +kernel
lemma low_125 : Lower R_125 G_125 6 := carry_of low_125_ok low_71
def G_126 : Nat := 0xeeeeeaeaeeeeeaeaeeeec0c0eeeec0c0
def R_126 : List Nat := varsOf 87
lemma low_126_ok : carryOK [(4,6),(3,4),(2,4)] R_126 G_126 R_72 G_72 = true := by decide +kernel
lemma low_126 : Lower R_126 G_126 5 := carry_of low_126_ok low_72
def G_127 : Nat := 0xfafafafafafafafaaaaaa0a0aaaaa0a0
def R_127 : List Nat := varsOf 85
lemma low_127_ok : carryOK [(3,4),(2,6),(1,2)] R_127 G_127 R_21 G_21 = true := by decide +kernel
lemma low_127 : Lower R_127 G_127 5 := carry_of low_127_ok low_21
def G_128 : Nat := 0xeeeeeeeeeeeeeeeeaaaa8888aaaa8888
def R_128 : List Nat := varsOf 83
lemma low_128_ok : carryOK [(3,4),(2,6)] R_128 G_128 R_21 G_21 = true := by decide +kernel
lemma low_128 : Lower R_128 G_128 5 := carry_of low_128_ok low_21
def G_129 : Nat := 0xeaeaeaeaeaeaeaeac000c000c000c000
def R_129 : List Nat := varsOf 79
lemma low_129_ok : carryOK [(4,6),(0,6)] R_129 G_129 R_27 G_27 = true := by decide +kernel
lemma low_129 : Lower R_129 G_129 5 := carry_of low_129_ok low_27
def G_130 : Nat := 0xeaeaeaeaeaeaeaeae000e000e000e000
def R_130 : List Nat := varsOf 79
lemma low_130_ok : carryOK [(4,6),(3,6),(2,6),(1,2),(0,2)] R_130 G_130 R_6 G_6 = true := by decide +kernel
lemma low_130 : Lower R_130 G_130 5 := carry_of low_130_ok low_6
def G_131 : Nat := 0xeaeaeaeaeaeaeaeac080c080c080c080
def R_131 : List Nat := varsOf 79
lemma low_131_ok : carryOK [(4,6),(3,6),(2,6),(0,1)] R_131 G_131 R_74 G_74 = true := by decide +kernel
lemma low_131 : Lower R_131 G_131 6 := carry_of low_131_ok low_74
def G_132 : Nat := 0xeeaac080e000c000eeaac080e000c000
def R_132 : List Nat := varsOf 63
lemma low_132_ok : carryOK [(4,5),(3,4),(2,3)] R_132 G_132 R_89 G_89 = true := by decide +kernel
lemma low_132 : Lower R_132 G_132 8 := carry_of low_132_ok low_89
def G_133 : Nat := 0xffffc0c0f000c000ffffc0c0f000c000
def R_133 : List Nat := varsOf 62
lemma low_133_ok : carryOK [(3,4),(2,5),(1,4),(0,2)] R_133 G_133 R_6 G_6 = true := by decide +kernel
lemma low_133 : Lower R_133 G_133 5 := carry_of low_133_ok low_6
def G_134 : Nat := 0xffaaf0a0f000f000ffaaf0a0f000f000
def R_134 : List Nat := varsOf 61
lemma low_134_ok : carryOK [(4,5),(3,4),(2,3),(1,2),(0,5)] R_134 G_134 R_6 G_6 = true := by decide +kernel
lemma low_134 : Lower R_134 G_134 5 := carry_of low_134_ok low_6
def G_135 : Nat := 0xfffff0f0f000f000fffff0f0f000f000
def R_135 : List Nat := varsOf 60
lemma low_135_ok : carryOK [(2,4),(1,5),(0,2)] R_135 G_135 R_0 G_0 = true := by decide +kernel
lemma low_135 : Lower R_135 G_135 4 := carry_of low_135_ok low_0
def G_136 : Nat := 0xeeaacc88ee00cc00eeaacc88ee00cc00
def R_136 : List Nat := varsOf 59
lemma low_136_ok : carryOK [(4,5),(3,4),(2,3)] R_136 G_136 R_6 G_6 = true := by decide +kernel
lemma low_136 : Lower R_136 G_136 5 := carry_of low_136_ok low_6
def G_137 : Nat := 0xeeeec0c0e0e0c0c0eeeec0c0e0e0c0c0
def R_137 : List Nat := varsOf 55
lemma low_137_ok : carryOK [(4,5),(3,4),(0,4)] R_137 G_137 R_6 G_6 = true := by decide +kernel
lemma low_137 : Lower R_137 G_137 5 := carry_of low_137_ok low_6
def G_138 : Nat := 0xffffc0c0f0f0c0c0ffffc0c0f0f0c0c0
def R_138 : List Nat := varsOf 54
lemma low_138_ok : carryOK [(3,4),(2,5),(1,4),(0,2)] R_138 G_138 R_0 G_0 = true := by decide +kernel
lemma low_138 : Lower R_138 G_138 4 := carry_of low_138_ok low_0
def G_139 : Nat := 0xeeeaeaeaeaeaeaeaeeaac080e000c000
def R_139 : List Nat := varsOf 127
def pos_139 : List Nat := [14,29,39,15,14,15,58,14,15,70,14,29,58,39,58,65,70,15,39,49,51,65,67,49,65,39,58,29,70,58,73,122,58,81,122,58,97,122,71,51,29,49,46,53,31,67,75,83,99,39,53,53,14,46,46,101,51,14,39,14,69,29,97,122,30,86,102,15,58,70,70,58,14,15,57,69,77,85,29,39,65,30,46,49,29,30,78,86,102,69,29,30,70,58,70,57,14,73,89,105,15,29,49,65,75,86,102,39,57,73,39,47,47,97,65,15,118,118,39,65,81,99,77,101,105,14,71,71,67,69,55,91,107,91,107,14,61,109,59,14,46,73]
def neg_139 : List Nat := [12,28,38,13,13,11,56,10,7,68,6,13,42,7,26,1,6,12,37,35,35,3,3,48,64,35,50,25,66,114,9,114,106,17,106,90,33,90,7,50,21,17,42,21,27,66,11,19,35,43,52,37,2,44,38,37,19,42,3,74,1,23,1,120,26,22,38,28,60,82,4,24,11,10,56,68,13,21,24,34,68,27,43,112,27,24,74,82,98,64,92,28,114,27,2,25,7,72,25,41,6,20,56,72,74,84,100,36,48,64,5,45,43,96,96,45,114,54,6,0,80,98,76,100,104,38,6,3,1,13,54,90,106,27,43,4,60,45,43,76,6,1]
def fmask_139 : Nat := fullMask 142
def base_139 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x277fdfcff9fe8619fe08758ffbd24bfea92e,0x26638009c00da0163100758bdb524a7ca938),(0xcccccccccccccccccccccccccccccccc,0x1cfde279cf1179e683ff8f73f4edb65777fd,0x147ce271011171d683272f53f4edb67975a4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1b86ec79ce315ff6fb6f3efe1d401a072fbf,0x1b866c68ce310c01385e20ec094000072f1f),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x3ff83409b13fac765799aa70552dec025dfb,0xf7a140981ceac7657998a22542d480258fb),(0xffff0000ffff0000ffff0000ffff0000,0x52c01301264acba6493a10c9bafac985842,0x12c01301264bcba64bba1049baaac804042),(0xffffffff00000000ffffffff00000000,0x17541a73dc48a10c8494c5ef0ebda69c7044,0x7543a3f9c48110c841482ef0495a69c1044),(0xffffffffffffffff0000000000000000,0x227bdfb6278e53c13866d081e076d1618200,0x8181f16278217c908208800202db1000200)]
def steps_139 : List (Nat × Nat × Nat) := [(0,0,1),(3,7,1),(0,7,2),(1,9,6),(3,7,2),(1,7,6),(2,7,6),(1,2,3),(0,14,1),(2,2,3),(0,2,5),(3,2,5),(1,2,6),(2,2,6),(1,3,6),(0,21,1),(2,5,6),(0,8,2),(3,8,2),(1,25,6),(1,8,6),(2,8,6),(0,1,2),(1,29,0),(3,29,0),(3,29,4),(1,29,6),(2,29,6),(2,1,6),(3,18,1),(0,19,1),(0,0,2),(3,38,1),(2,39,6),(3,38,2),(1,38,6),(0,42,1),(2,1,2),(2,38,6),(1,0,2),(2,46,38),(1,0,6),(0,46,1),(2,46,6),(2,0,2),(3,51,1),(2,52,6),(1,51,3),(3,51,3),(1,51,6),(2,48,51),(3,41,1),(1,41,4),(1,41,5),(3,41,5),(3,41,4),(1,41,6),(2,41,6),(0,0,5),(0,0,3),(1,66,6),(1,0,3),(2,68,66),(0,68,1),(0,68,2),(1,71,6),(0,68,4),(0,68,5),(0,2,3),(1,75,74),(1,75,6),(2,3,6),(2,68,6),(2,0,3),(3,80,1),(2,81,6),(3,80,2),(1,83,6),(1,80,6),(0,1,3),(3,0,3),(1,87,6),(3,65,1),(2,89,6),(3,65,2),(1,65,3),(3,65,3),(1,65,6),(0,94,1),(1,29,65),(1,35,0),(3,0,5),(3,98,1),(3,98,2),(1,98,6),(0,48,1),(0,48,2),(2,0,6),(2,48,2),(0,48,5),(3,29,48),(3,86,48),(0,1,5),(3,75,48),(3,75,5),(3,2,3),(0,3,5),(3,104,1),(3,104,2),(1,44,6),(1,86,6),(1,112,6),(1,18,6),(3,20,1),(1,113,6),(0,21,2),(2,30,6),(1,31,6),(1,44,0),(3,44,0),(1,126,6),(1,86,0),(3,86,0),(1,129,6),(2,1,3),(3,35,0),(2,35,2),(3,35,2),(2,35,3),(0,35,5),(0,14,35),(1,75,0),(3,75,0),(1,139,6),(0,14,0),(2,14,0),(0,15,0),(3,15,0),(1,15,6),(2,14,6),(1,112,0),(3,112,0),(1,148,6),(1,18,0),(3,18,0),(1,151,6),(0,19,0),(2,19,0),(1,20,0),(3,20,0),(3,156,1),(1,113,0),(3,113,0),(3,3,5),(0,21,0),(2,21,0),(1,78,0),(3,78,0),(1,23,0),(3,23,0),(3,23,1),(3,23,2)]
def W_139 : BT Decor := buildWiresBT 8 base_139 steps_139
def autosL_139 : List (List (Nat × Nat)) := [[]]
def autos_139 : BT (List (Nat × Nat)) := btOfList 1 autosL_139
def slicesL_139 : List (Option (Nat × Nat)) := [some (subcubeFast 1 0,6),some (subcubeFast 0 1,6),some (subcubeFast 0 2,8),some (subcubeFast 1 2,5),some (subcubeFast 0 3,5),some (subcubeFast 4 0,6),some (subcubeFast 0 4,7),some (subcubeFast 4 2,5),some (subcubeFast 8 0,7),some (subcubeFast 0 8,7),some (subcubeFast 0 9,5),some (subcubeFast 8 2,6),some (subcubeFast 8 4,6),some (subcubeFast 4 8,5),some (subcubeFast 16 0,7),some (subcubeFast 0 16,9),some (subcubeFast 1 16,5),some (subcubeFast 16 2,6),some (subcubeFast 0 18,7),some (subcubeFast 1 18,4),some (subcubeFast 16 4,6),some (subcubeFast 4 16,5),some (subcubeFast 24 0,6),some (subcubeFast 0 24,5),some (subcubeFast 32 0,7),some (subcubeFast 0 32,8),some (subcubeFast 1 32,5),some (subcubeFast 32 2,4),some (subcubeFast 0 34,6),some (subcubeFast 1 34,4),some (subcubeFast 32 4,5),some (subcubeFast 4 32,5),some (subcubeFast 0 36,6),some (subcubeFast 4 34,4),some (subcubeFast 32 8,5),some (subcubeFast 8 32,6),some (subcubeFast 0 40,5),some (subcubeFast 8 34,5),some (subcubeFast 8 36,5),some (subcubeFast 48 0,5),some (subcubeFast 32 16,5),some (subcubeFast 16 32,6),some (subcubeFast 48 2,4),some (subcubeFast 64 0,8),some (subcubeFast 64 1,5),some (subcubeFast 64 2,5),some (subcubeFast 64 3,4),some (subcubeFast 64 4,5),some (subcubeFast 64 8,5),some (subcubeFast 64 9,4),some (subcubeFast 64 32,5),some (subcubeFast 64 36,4),some (subcubeFast 64 40,4)]
def slices_139 : BT (Option (Nat × Nat)) := btOfList 6 slicesL_139
def ps_139 : List PoolSpec := [(2,[]),(0,[]),(4,[]),(15,[]),(14,[]),(3,[]),(9,[]),(8,[]),(25,[]),(24,[]),(43,[]),(46,[]),(1,[]),(5,[]),(6,[]),(11,[]),(17,[]),(16,[]),(26,[]),(37,[]),(44,[]),(10,[]),(18,[(1,29,0)]),(20,[]),(18,[]),(30,[]),(28,[]),(45,[]),(43,[(0,0,2)]),(47,[]),(12,[]),(19,[]),(29,[]),(50,[]),(13,[]),(32,[]),(15,[(0,0,2)]),(31,[]),(39,[]),(22,[]),(41,[]),(21,[]),(38,[]),(7,[]),(40,[]),(33,[]),(35,[]),(34,[]),(36,[]),(23,[]),(25,[(1,0,3)]),(48,[]),(25,[(1,65,3)]),(43,[(0,0,5),(3,65,3)]),(25,[(1,65,6)]),(43,[(0,0,5)]),(43,[(0,48,2)]),(15,[(1,0,6)]),(25,[(1,0,6)]),(15,[(1,3,6),(2,0,6)]),(49,[]),(15,[(2,0,6)]),(18,[(1,29,0),(2,30,6)]),(43,[(0,1,2),(3,29,4)]),(43,[(0,1,2)]),(2,[(1,29,6)]),(18,[(1,29,6)]),(18,[(1,2,6)]),(43,[(0,1,3),(3,86,0)]),(43,[(0,1,3)]),(43,[(0,1,5)]),(43,[(0,2,3),(3,75,5)]),(43,[(0,2,3)]),(51,[]),(42,[]),(27,[]),(43,[(0,19,0)]),(2,[(1,2,6)]),(43,[(0,19,1)]),(52,[]),(43,[(0,21,1)]),(43,[(0,21,2)]),(15,[(1,3,6)])]
def P_139 : BT (Option BoundPool) := buildPoolsBT 7 W_139 R_139 slices_139 ps_139
set_option maxRecDepth 500000 in
lemma gp_139 : goodPairs G_139 pos_139 neg_139 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_139_ok : ∀ x ∈ base_139, faithful pos_139 neg_139 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_139_ok : btAll (fun x => faithful pos_139 neg_139 x ∧ x.1 < 2^128) W_139 := buildWiresBT_faithful base_139_ok
set_option maxRecDepth 500000 in
lemma autos_139_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_139 = G_139) autos_139 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_139_0_ok : sliceDirectCheck 1 0 0 R_139 G_139 R_90 G_90 = true := by decide +kernel
lemma sl_139_0 : Slice R_139 G_139 (subcubeFast 1 0) 6 := slice_fast_direct sl_139_0_ok low_90
lemma sl_139_1_ok : sliceDirectCheck 0 1 0 R_139 G_139 R_91 G_91 = true := by decide +kernel
lemma sl_139_1 : Slice R_139 G_139 (subcubeFast 0 1) 6 := slice_fast_direct sl_139_1_ok low_91
lemma sl_139_2_ok : sliceDirectCheck 0 2 0 R_139 G_139 R_92 G_92 = true := by decide +kernel
lemma sl_139_2 : Slice R_139 G_139 (subcubeFast 0 2) 8 := slice_fast_direct sl_139_2_ok low_92
lemma sl_139_3_ok : sliceDirectCheck 1 2 0 R_139 G_139 R_93 G_93 = true := by decide +kernel
lemma sl_139_3 : Slice R_139 G_139 (subcubeFast 1 2) 5 := slice_fast_direct sl_139_3_ok low_93
lemma sl_139_4_ok : sliceDirectCheck 0 3 0 R_139 G_139 R_94 G_94 = true := by decide +kernel
lemma sl_139_4 : Slice R_139 G_139 (subcubeFast 0 3) 5 := slice_fast_direct sl_139_4_ok low_94
lemma sl_139_5_ok : sliceDirectCheck 4 0 0 R_139 G_139 R_95 G_95 = true := by decide +kernel
lemma sl_139_5 : Slice R_139 G_139 (subcubeFast 4 0) 6 := slice_fast_direct sl_139_5_ok low_95
lemma sl_139_6_ok : sliceDirectCheck 0 4 0 R_139 G_139 R_96 G_96 = true := by decide +kernel
lemma sl_139_6 : Slice R_139 G_139 (subcubeFast 0 4) 7 := slice_fast_direct sl_139_6_ok low_96
lemma sl_139_7_ok : sliceDirectCheck 4 2 0 R_139 G_139 R_97 G_97 = true := by decide +kernel
lemma sl_139_7 : Slice R_139 G_139 (subcubeFast 4 2) 5 := slice_fast_direct sl_139_7_ok low_97
lemma sl_139_8_ok : sliceDirectCheck 8 0 0 R_139 G_139 R_98 G_98 = true := by decide +kernel
lemma sl_139_8 : Slice R_139 G_139 (subcubeFast 8 0) 7 := slice_fast_direct sl_139_8_ok low_98
lemma sl_139_9_ok : sliceDirectCheck 0 8 0 R_139 G_139 R_99 G_99 = true := by decide +kernel
lemma sl_139_9 : Slice R_139 G_139 (subcubeFast 0 8) 7 := slice_fast_direct sl_139_9_ok low_99
lemma sl_139_10_ok : sliceDirectCheck 0 9 0 R_139 G_139 R_100 G_100 = true := by decide +kernel
lemma sl_139_10 : Slice R_139 G_139 (subcubeFast 0 9) 5 := slice_fast_direct sl_139_10_ok low_100
lemma sl_139_11_ok : sliceDirectCheck 8 2 0 R_139 G_139 R_101 G_101 = true := by decide +kernel
lemma sl_139_11 : Slice R_139 G_139 (subcubeFast 8 2) 6 := slice_fast_direct sl_139_11_ok low_101
lemma sl_139_12_ok : sliceDirectCheck 8 4 0 R_139 G_139 R_102 G_102 = true := by decide +kernel
lemma sl_139_12 : Slice R_139 G_139 (subcubeFast 8 4) 6 := slice_fast_direct sl_139_12_ok low_102
lemma sl_139_13_ok : sliceDirectCheck 4 8 0 R_139 G_139 R_103 G_103 = true := by decide +kernel
lemma sl_139_13 : Slice R_139 G_139 (subcubeFast 4 8) 5 := slice_fast_direct sl_139_13_ok low_103
lemma sl_139_14_ok : sliceDirectCheck 16 0 0 R_139 G_139 R_104 G_104 = true := by decide +kernel
lemma sl_139_14 : Slice R_139 G_139 (subcubeFast 16 0) 7 := slice_fast_direct sl_139_14_ok low_104
lemma sl_139_15_ok : sliceDirectCheck 0 16 0 R_139 G_139 R_105 G_105 = true := by decide +kernel
lemma sl_139_15 : Slice R_139 G_139 (subcubeFast 0 16) 9 := slice_fast_direct sl_139_15_ok low_105
lemma sl_139_16_ok : sliceDirectCheck 1 16 0 R_139 G_139 R_106 G_106 = true := by decide +kernel
lemma sl_139_16 : Slice R_139 G_139 (subcubeFast 1 16) 5 := slice_fast_direct sl_139_16_ok low_106
lemma sl_139_17_ok : sliceDirectCheck 16 2 0 R_139 G_139 R_107 G_107 = true := by decide +kernel
lemma sl_139_17 : Slice R_139 G_139 (subcubeFast 16 2) 6 := slice_fast_direct sl_139_17_ok low_107
lemma sl_139_18_ok : sliceDirectCheck 0 18 0 R_139 G_139 R_108 G_108 = true := by decide +kernel
lemma sl_139_18 : Slice R_139 G_139 (subcubeFast 0 18) 7 := slice_fast_direct sl_139_18_ok low_108
lemma sl_139_19_ok : sliceDirectCheck 1 18 0 R_139 G_139 R_109 G_109 = true := by decide +kernel
lemma sl_139_19 : Slice R_139 G_139 (subcubeFast 1 18) 4 := slice_fast_direct sl_139_19_ok low_109
lemma sl_139_20_ok : sliceDirectCheck 16 4 0 R_139 G_139 R_110 G_110 = true := by decide +kernel
lemma sl_139_20 : Slice R_139 G_139 (subcubeFast 16 4) 6 := slice_fast_direct sl_139_20_ok low_110
lemma sl_139_21_ok : sliceDirectCheck 4 16 0 R_139 G_139 R_111 G_111 = true := by decide +kernel
lemma sl_139_21 : Slice R_139 G_139 (subcubeFast 4 16) 5 := slice_fast_direct sl_139_21_ok low_111
lemma sl_139_22_ok : sliceDirectCheck 24 0 0 R_139 G_139 R_112 G_112 = true := by decide +kernel
lemma sl_139_22 : Slice R_139 G_139 (subcubeFast 24 0) 6 := slice_fast_direct sl_139_22_ok low_112
lemma sl_139_23_ok : sliceDirectCheck 0 24 0 R_139 G_139 R_113 G_113 = true := by decide +kernel
lemma sl_139_23 : Slice R_139 G_139 (subcubeFast 0 24) 5 := slice_fast_direct sl_139_23_ok low_113
lemma sl_139_24_ok : sliceDirectCheck 32 0 0 R_139 G_139 R_114 G_114 = true := by decide +kernel
lemma sl_139_24 : Slice R_139 G_139 (subcubeFast 32 0) 7 := slice_fast_direct sl_139_24_ok low_114
lemma sl_139_25_ok : sliceDirectCheck 0 32 0 R_139 G_139 R_115 G_115 = true := by decide +kernel
lemma sl_139_25 : Slice R_139 G_139 (subcubeFast 0 32) 8 := slice_fast_direct sl_139_25_ok low_115
lemma sl_139_26_ok : sliceDirectCheck 1 32 0 R_139 G_139 R_116 G_116 = true := by decide +kernel
lemma sl_139_26 : Slice R_139 G_139 (subcubeFast 1 32) 5 := slice_fast_direct sl_139_26_ok low_116
lemma sl_139_27_ok : sliceDirectCheck 32 2 16 R_139 G_139 R_117 G_117 = true := by decide +kernel
lemma sl_139_27 : Slice R_139 G_139 (subcubeFast 32 2) 4 := slice_fast_direct sl_139_27_ok low_117
lemma sl_139_28_ok : sliceDirectCheck 0 34 0 R_139 G_139 R_118 G_118 = true := by decide +kernel
lemma sl_139_28 : Slice R_139 G_139 (subcubeFast 0 34) 6 := slice_fast_direct sl_139_28_ok low_118
lemma sl_139_29_ok : sliceDirectCheck 1 34 0 R_139 G_139 R_119 G_119 = true := by decide +kernel
lemma sl_139_29 : Slice R_139 G_139 (subcubeFast 1 34) 4 := slice_fast_direct sl_139_29_ok low_119
lemma sl_139_30_ok : sliceDirectCheck 32 4 0 R_139 G_139 R_120 G_120 = true := by decide +kernel
lemma sl_139_30 : Slice R_139 G_139 (subcubeFast 32 4) 5 := slice_fast_direct sl_139_30_ok low_120
lemma sl_139_31_ok : sliceDirectCheck 4 32 0 R_139 G_139 R_121 G_121 = true := by decide +kernel
lemma sl_139_31 : Slice R_139 G_139 (subcubeFast 4 32) 5 := slice_fast_direct sl_139_31_ok low_121
lemma sl_139_32_ok : sliceDirectCheck 0 36 0 R_139 G_139 R_122 G_122 = true := by decide +kernel
lemma sl_139_32 : Slice R_139 G_139 (subcubeFast 0 36) 6 := slice_fast_direct sl_139_32_ok low_122
lemma sl_139_33_ok : sliceDirectCheck 4 34 0 R_139 G_139 R_123 G_123 = true := by decide +kernel
lemma sl_139_33 : Slice R_139 G_139 (subcubeFast 4 34) 4 := slice_fast_direct sl_139_33_ok low_123
lemma sl_139_34_ok : sliceDirectCheck 32 8 0 R_139 G_139 R_124 G_124 = true := by decide +kernel
lemma sl_139_34 : Slice R_139 G_139 (subcubeFast 32 8) 5 := slice_fast_direct sl_139_34_ok low_124
lemma sl_139_35_ok : sliceDirectCheck 8 32 0 R_139 G_139 R_125 G_125 = true := by decide +kernel
lemma sl_139_35 : Slice R_139 G_139 (subcubeFast 8 32) 6 := slice_fast_direct sl_139_35_ok low_125
lemma sl_139_36_ok : sliceDirectCheck 0 40 0 R_139 G_139 R_126 G_126 = true := by decide +kernel
lemma sl_139_36 : Slice R_139 G_139 (subcubeFast 0 40) 5 := slice_fast_direct sl_139_36_ok low_126
lemma sl_139_37_ok : sliceDirectCheck 8 34 0 R_139 G_139 R_127 G_127 = true := by decide +kernel
lemma sl_139_37 : Slice R_139 G_139 (subcubeFast 8 34) 5 := slice_fast_direct sl_139_37_ok low_127
lemma sl_139_38_ok : sliceDirectCheck 8 36 0 R_139 G_139 R_128 G_128 = true := by decide +kernel
lemma sl_139_38 : Slice R_139 G_139 (subcubeFast 8 36) 5 := slice_fast_direct sl_139_38_ok low_128
lemma sl_139_39_ok : sliceDirectCheck 48 0 0 R_139 G_139 R_129 G_129 = true := by decide +kernel
lemma sl_139_39 : Slice R_139 G_139 (subcubeFast 48 0) 5 := slice_fast_direct sl_139_39_ok low_129
lemma sl_139_40_ok : sliceDirectCheck 32 16 0 R_139 G_139 R_130 G_130 = true := by decide +kernel
lemma sl_139_40 : Slice R_139 G_139 (subcubeFast 32 16) 5 := slice_fast_direct sl_139_40_ok low_130
lemma sl_139_41_ok : sliceDirectCheck 16 32 0 R_139 G_139 R_131 G_131 = true := by decide +kernel
lemma sl_139_41 : Slice R_139 G_139 (subcubeFast 16 32) 6 := slice_fast_direct sl_139_41_ok low_131
lemma sl_139_42_ok : sliceDirectCheck 48 2 0 R_139 G_139 R_117 G_117 = true := by decide +kernel
lemma sl_139_42 : Slice R_139 G_139 (subcubeFast 48 2) 4 := slice_fast_direct sl_139_42_ok low_117
lemma sl_139_43_ok : sliceDirectCheck 64 0 0 R_139 G_139 R_132 G_132 = true := by decide +kernel
lemma sl_139_43 : Slice R_139 G_139 (subcubeFast 64 0) 8 := slice_fast_direct sl_139_43_ok low_132
lemma sl_139_44_ok : sliceDirectCheck 64 1 0 R_139 G_139 R_133 G_133 = true := by decide +kernel
lemma sl_139_44 : Slice R_139 G_139 (subcubeFast 64 1) 5 := slice_fast_direct sl_139_44_ok low_133
lemma sl_139_45_ok : sliceDirectCheck 64 2 0 R_139 G_139 R_134 G_134 = true := by decide +kernel
lemma sl_139_45 : Slice R_139 G_139 (subcubeFast 64 2) 5 := slice_fast_direct sl_139_45_ok low_134
lemma sl_139_46_ok : sliceDirectCheck 64 3 0 R_139 G_139 R_135 G_135 = true := by decide +kernel
lemma sl_139_46 : Slice R_139 G_139 (subcubeFast 64 3) 4 := slice_fast_direct sl_139_46_ok low_135
lemma sl_139_47_ok : sliceDirectCheck 64 4 0 R_139 G_139 R_136 G_136 = true := by decide +kernel
lemma sl_139_47 : Slice R_139 G_139 (subcubeFast 64 4) 5 := slice_fast_direct sl_139_47_ok low_136
lemma sl_139_48_ok : sliceDirectCheck 64 8 0 R_139 G_139 R_137 G_137 = true := by decide +kernel
lemma sl_139_48 : Slice R_139 G_139 (subcubeFast 64 8) 5 := slice_fast_direct sl_139_48_ok low_137
lemma sl_139_49_ok : sliceDirectCheck 64 9 0 R_139 G_139 R_138 G_138 = true := by decide +kernel
lemma sl_139_49 : Slice R_139 G_139 (subcubeFast 64 9) 4 := slice_fast_direct sl_139_49_ok low_138
lemma sl_139_50_ok : sliceDirectCheck 64 32 0 R_139 G_139 R_80 G_80 = true := by decide +kernel
lemma sl_139_50 : Slice R_139 G_139 (subcubeFast 64 32) 5 := slice_fast_direct sl_139_50_ok low_80
lemma sl_139_51_ok : sliceDirectCheck 64 36 0 R_139 G_139 R_1 G_1 = true := by decide +kernel
lemma sl_139_51 : Slice R_139 G_139 (subcubeFast 64 36) 4 := slice_fast_direct sl_139_51_ok low_1
lemma sl_139_52_ok : sliceDirectCheck 64 40 0 R_139 G_139 R_12 G_12 = true := by decide +kernel
lemma sl_139_52 : Slice R_139 G_139 (subcubeFast 64 40) 4 := slice_fast_direct sl_139_52_ok low_12
set_option maxRecDepth 500000 in
lemma slices_139_ok : btAll (fun o => ∀ p, o = some p → Slice R_139 G_139 p.1 p.2) slices_139 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_139 G_139 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_139_0) (forall_cons (fun _ h => by cases h; exact sl_139_1) (forall_cons (fun _ h => by cases h; exact sl_139_2) (forall_cons (fun _ h => by cases h; exact sl_139_3) (forall_cons (fun _ h => by cases h; exact sl_139_4) (forall_cons (fun _ h => by cases h; exact sl_139_5) (forall_cons (fun _ h => by cases h; exact sl_139_6) (forall_cons (fun _ h => by cases h; exact sl_139_7) (forall_cons (fun _ h => by cases h; exact sl_139_8) (forall_cons (fun _ h => by cases h; exact sl_139_9) (forall_cons (fun _ h => by cases h; exact sl_139_10) (forall_cons (fun _ h => by cases h; exact sl_139_11) (forall_cons (fun _ h => by cases h; exact sl_139_12) (forall_cons (fun _ h => by cases h; exact sl_139_13) (forall_cons (fun _ h => by cases h; exact sl_139_14) (forall_cons (fun _ h => by cases h; exact sl_139_15) (forall_cons (fun _ h => by cases h; exact sl_139_16) (forall_cons (fun _ h => by cases h; exact sl_139_17) (forall_cons (fun _ h => by cases h; exact sl_139_18) (forall_cons (fun _ h => by cases h; exact sl_139_19) (forall_cons (fun _ h => by cases h; exact sl_139_20) (forall_cons (fun _ h => by cases h; exact sl_139_21) (forall_cons (fun _ h => by cases h; exact sl_139_22) (forall_cons (fun _ h => by cases h; exact sl_139_23) (forall_cons (fun _ h => by cases h; exact sl_139_24) (forall_cons (fun _ h => by cases h; exact sl_139_25) (forall_cons (fun _ h => by cases h; exact sl_139_26) (forall_cons (fun _ h => by cases h; exact sl_139_27) (forall_cons (fun _ h => by cases h; exact sl_139_28) (forall_cons (fun _ h => by cases h; exact sl_139_29) (forall_cons (fun _ h => by cases h; exact sl_139_30) (forall_cons (fun _ h => by cases h; exact sl_139_31) (forall_cons (fun _ h => by cases h; exact sl_139_32) (forall_cons (fun _ h => by cases h; exact sl_139_33) (forall_cons (fun _ h => by cases h; exact sl_139_34) (forall_cons (fun _ h => by cases h; exact sl_139_35) (forall_cons (fun _ h => by cases h; exact sl_139_36) (forall_cons (fun _ h => by cases h; exact sl_139_37) (forall_cons (fun _ h => by cases h; exact sl_139_38) (forall_cons (fun _ h => by cases h; exact sl_139_39) (forall_cons (fun _ h => by cases h; exact sl_139_40) (forall_cons (fun _ h => by cases h; exact sl_139_41) (forall_cons (fun _ h => by cases h; exact sl_139_42) (forall_cons (fun _ h => by cases h; exact sl_139_43) (forall_cons (fun _ h => by cases h; exact sl_139_44) (forall_cons (fun _ h => by cases h; exact sl_139_45) (forall_cons (fun _ h => by cases h; exact sl_139_46) (forall_cons (fun _ h => by cases h; exact sl_139_47) (forall_cons (fun _ h => by cases h; exact sl_139_48) (forall_cons (fun _ h => by cases h; exact sl_139_49) (forall_cons (fun _ h => by cases h; exact sl_139_50) (forall_cons (fun _ h => by cases h; exact sl_139_51) (forall_cons (fun _ h => by cases h; exact sl_139_52) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_139_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_139 G_139 c) P_139 := buildPoolsBT_sound slices_139_ok
def bk_139_init : BT (List (List Nat)) := BT.empty
lemma bk_139_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 (0 - 1) xs.toFinset) bk_139_init := trivial
def nodes_139_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_0 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_init 0 nodes_139_0 = true := by decide +kernel
def bk_139_0 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_0
set_option maxRecDepth 500000 in
lemma bk_139_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 0 xs.toFinset) bk_139_0 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_init_ok chk_139_0
def nodes_139_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_1 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_0 1 nodes_139_1 = true := by decide +kernel
def bk_139_1 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_1
set_option maxRecDepth 500000 in
lemma bk_139_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 1 xs.toFinset) bk_139_1 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_0_ok chk_139_1
def nodes_139_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_2 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_1 2 nodes_139_2 = true := by decide +kernel
def bk_139_2 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_2
set_option maxRecDepth 500000 in
lemma bk_139_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 2 xs.toFinset) bk_139_2 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_1_ok chk_139_2
def nodes_139_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_3 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_2 3 nodes_139_3 = true := by decide +kernel
def bk_139_3 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_3
set_option maxRecDepth 500000 in
lemma bk_139_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 3 xs.toFinset) bk_139_3 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_2_ok chk_139_3
def nodes_139_4 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_4 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_3 4 nodes_139_4 = true := by decide +kernel
def bk_139_4 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_4
set_option maxRecDepth 500000 in
lemma bk_139_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 4 xs.toFinset) bk_139_4 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_3_ok chk_139_4
def nodes_139_5 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_5 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_4 5 nodes_139_5 = true := by decide +kernel
def bk_139_5 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_5
set_option maxRecDepth 500000 in
lemma bk_139_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 5 xs.toFinset) bk_139_5 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_4_ok chk_139_5
def nodes_139_6 : List NodeSpec := [([76,0,1,2,4,6],[48,34,32],[]),([77,74,0,1,2,4,6],[],[]),([32,123,0,1,2,3,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_6 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_5 6 nodes_139_6 = true := by decide +kernel
def bk_139_6 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_6
set_option maxRecDepth 500000 in
lemma bk_139_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 6 xs.toFinset) bk_139_6 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_5_ok chk_139_6
def nodes_139_7 : List NodeSpec := [([10,0,1,2,3,4,5,6],[],[]),([15,7,0,2,3,4,5,6],[12],[]),([22,7,0,2,3,4,5,6],[12],[]),([26,0,1,2,3,4,5,6],[],[]),([20,27,0,1,2,3,4,5],[12],[]),([30,29,8,2,3,4,5,6],[22],[]),([31,29,8,2,3,4,5,6],[],[]),([32,29,8,0,2,3,5,6],[17,23],[]),([33,8,0,2,3,4,5,6],[],[]),([34,8,0,2,3,4,5,6],[1,17],[]),([19,29,8,0,3,4,5,6],[],[]),([20,29,8,0,3,4,5,6],[],[]),([36,8,0,2,3,4,5,6],[1,17],[]),([37,8,0,2,3,4,5,6],[1],[]),([40,0,1,2,3,4,5,6],[],[]),([35,39,0,2,3,4,5,6],[1],[]),([43,0,1,2,3,4,5,6],[],[]),([29,42,0,1,3,4,5,6],[],[]),([44,42,0,1,3,4,5,6],[],[]),([47,0,1,3,4,5,6],[],[]),([53,52,0,2,3,4,5,6],[],[]),([48,52,0,2,3,4,5,6],[],[]),([53,0,1,2,3,4,5,6],[],[]),([35,52,0,2,3,4,5,6],[1],[]),([35,54,0,1,2,4,5,6],[],[]),([48,55,0,1,2,4,5,6],[],[]),([29,56,0,1,3,4,5,6],[],[]),([57,0,1,2,3,4,5,6],[],[]),([60,59,0,1,2,3,6],[],[]),([61,59,0,1,2,3,6],[],[]),([61,62,0,1,2,3,6],[],[]),([69,0,1,2,4,5,6],[],[]),([72,0,1,2,3,4,5,6],[12],[]),([75,74,0,1,2,4,6],[34,25],[0]),([78,74,0,1,2,4,6],[48,34],[]),([77,68,0,1,2,4,5,6],[39],[0]),([82,0,1,2,3,4,5,6],[1],[]),([35,81,0,2,3,4,5,6],[1],[]),([84,0,1,2,3,4,5,6],[],[]),([86,85,0,1,2,4,5,6],[],[]),([90,0,1,2,3,4,5,6],[1],[]),([29,89,0,2,3,4,5,6],[1,17],[]),([35,89,0,2,3,4,5,6],[1],[]),([35,92,0,1,2,4,5,6],[21,1],[]),([48,93,0,1,2,4,5,6],[],[]),([95,0,1,2,3,4,5,6],[],[]),([96,0,1,2,3,4,5,6],[],[]),([30,65,1,2,3,4,5,6],[21],[]),([97,65,1,2,3,4,5,6],[21],[]),([20,101,0,1,2,3,4,5],[12],[]),([86,102,0,2,3,4,5,6],[12],[]),([104,103,0,1,2,3,4,5],[],[]),([107,0,1,2,3,4,5,6],[],[]),([31,48,1,2,3,4,5,6],[],[]),([32,48,0,1,2,3,5,6],[],[]),([108,0,1,2,3,4,5,6],[],[]),([110,0,1,2,3,4,5,6],[],[]),([111,48,0,1,2,3,4,6],[],[]),([29,114,0,2,3,4,5,6],[1,17],[]),([32,104,0,1,2,3,5,6],[],[]),([34,104,0,1,2,3,4,5],[12],[]),([20,29,104,0,1,3,4,5],[20],[]),([116,104,0,1,2,3,4,5],[12],[]),([20,44,104,0,1,3,4,5],[],[]),([117,104,0,1,2,3,4,5],[12],[]),([21,86,104,0,1,2,4,5],[],[]),([111,104,0,1,2,3,4,6],[],[]),([77,104,0,1,2,3,4,5],[12],[]),([118,104,0,1,2,3,4,5],[12],[]),([21,112,104,0,1,2,4,5],[],[]),([119,104,0,1,2,3,4,5],[12],[]),([120,104,0,1,2,3,4,5],[],[]),([121,104,0,1,2,3,4,5],[12],[]),([21,113,104,0,1,2,4,5],[],[]),([22,104,0,1,2,3,4,5],[],[]),([122,104,0,1,2,3,4,5],[21],[]),([123,0,1,2,3,4,5],[],[]),([123,29,0,1,2,3,4,5],[62],[0]),([32,30,0,1,2,3,5,6],[13,63],[0]),([124,0,1,2,3,4,5,6],[],[]),([32,31,0,1,2,3,5,6],[23],[]),([33,32,0,1,2,3,5,6],[],[]),([127,0,1,2,3,4,5,6],[],[]),([130,0,1,2,3,4,5,6],[1],[]),([33,35,0,1,2,3,4,5],[1],[]),([37,35,0,2,3,4,5,6],[1],[]),([22,35,0,2,3,4,5,6],[1],[]),([137,0,1,2,3,4,5,6],[],[]),([15,35,0,2,3,4,5,6],[14],[]),([140,0,1,2,3,4,5,6],[],[]),([143,15,0,2,3,4,5,6],[],[]),([144,15,0,2,3,4,5,6],[],[]),([145,15,0,2,3,4,5,6],[],[]),([137,15,0,2,3,4,5,6],[],[]),([145,0,1,2,3,4,5,6],[14],[]),([149,0,1,2,3,4,5,6],[],[]),([152,0,1,2,3,4,5,6],[],[]),([157,0,2,3,4,5,6],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_7 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_6 7 nodes_139_7 = true := by decide +kernel
def bk_139_7 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_7
set_option maxRecDepth 500000 in
lemma bk_139_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 7 xs.toFinset) bk_139_7 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_6_ok chk_139_7
def nodes_139_8 : List NodeSpec := [([8,7,0,2,3,4,5,6],[0,1,2],[]),([9,0,1,2,3,4,5,6],[1,3,4,5,2,6,7,8,9,10],[0]),([11,0,1,2,3,4,5,6],[2,1,11,12,0,6,7,3,4,8,9],[]),([12,0,1,2,3,4,5,6],[2,1,12,13,14,7,6,4,3,9,8],[]),([13,0,1,2,3,4,5,6],[1,5,14,13,6,7,3,4,8,9,2],[]),([14,7,0,1,2,3,4,5,6],[2,1],[0]),([16,7,0,1,2,3,4,5,6],[1,2,6,7],[]),([17,7,0,1,2,3,4,5,6],[1,2],[]),([18,7,0,1,2,3,4,5,6],[1,2],[]),([19,7,0,1,2,3,4,5,6],[1,2,14,11],[]),([20,7,0,1,2,3,4,5,6],[1,2,14,13],[]),([21,7,0,1,2,3,4,5,6],[2,1,6,7],[0]),([23,7,0,1,2,3,4,5,6],[1,2,8,9],[]),([24,0,1,2,3,4,5,6],[12,20,3,4,8,9,2,5,6,7],[]),([25,0,1,2,3,4,5,6],[5,12,1,0,6,7,3,4,8,9,10],[0]),([27,0,1,2,3,4,5,6],[5,12,1,20,13,14,7,6,4,3,9,8,21],[0]),([28,0,1,2,3,4,5,6],[12,2,14,13,6,7,3,4,8,9,5],[]),([29,8,0,2,3,4,5,6],[5,24,14,15,25,26],[0]),([35,8,0,2,3,4,5,6],[5,10,20,11,27,17],[0]),([17,8,0,1,2,3,4,5,6],[12,5],[]),([18,8,0,1,2,3,4,5,6],[5,12,8,9],[0]),([19,8,0,1,2,3,4,5,6],[5,12,20],[0]),([20,8,0,1,2,3,4,5,6],[5,12,13,14,10],[0]),([23,8,0,1,2,3,4,5,6],[12,5,9,8],[]),([39,0,1,2,3,4,5,6],[5,1,12,0,7,6,4,3,9,8,10,13,17],[0]),([41,38,0,1,3,4,5,6],[12,1,0,5,20],[]),([41,0,1,2,3,4,5,6],[12,20,3,4,8,9,0,2,1,6,7,13],[]),([42,0,1,2,3,4,5,6],[1,12,13,0,14,7,6,4,3,9,8,20],[0]),([42,38,0,1,2,3,4,5,6],[1,10,20],[]),([45,0,1,2,3,4,5,6],[1,5,0,13,6,7,3,4,8,9,28],[]),([46,38,0,1,3,4,5,6],[12,1,5,20],[0]),([48,38,0,1,2,3,4,5,6],[29],[]),([29,38,0,1,3,4,5,6],[5,0,13,15,16,26,30,31,32],[0]),([44,38,0,1,3,4,5,6],[2,5,13,15,16,26],[0]),([35,38,0,1,2,3,4,5,6],[1,27],[0]),([23,38,0,1,2,3,4,5,6],[1,33,9],[]),([49,0,1,2,3,4,5,6],[2,12,1,11,0,7,6,4,3,9,8,10,14,30,23,25],[]),([50,0,1,2,3,4,5],[20,14,30,11,23,25,35],[]),([50,0,1,2,3,4,5,6],[11,12,1,14,23,35,13,7,6,4,3,9,8,21,30],[]),([20,46,0,1,3,4,5,6],[29,11,1,13,10],[]),([38,0,1,2,3,4,5,6],[1,5,36,0,12,6,7,3,4,8,9],[]),([52,0,2,3,4,5,6],[14,30,1,5,31,32,29,23,25],[0]),([52,0,1,2,3,4,5,6],[5,1,12,0,14,30,31,32,7,6,4,3,9,8,10,29],[0]),([54,0,1,2,4,5,6],[6,14,1,5,21,31,32,29,23,25],[0]),([55,0,1,2,4,5,6],[7,14,1,5,17,18,29,15,23,25],[0]),([56,0,1,2,3,4,5,6],[29,1,12,0,6,7,3,4,8,9,20],[0]),([41,51,0,1,3,4,5,6],[12,1,5,20],[0]),([48,51,0,1,2,3,4,5,6],[2,21],[0]),([29,51,0,1,3,4,5,6],[14,31,2,15,23,0,26,30,32],[0]),([35,51,0,1,2,3,4,5,6],[1,27,15],[0]),([58,0,1,2,3,4,5,6],[2,12,1,11,0,7,6,4,3,9,8,10,13],[]),([59,41,0,1,2,3,5,6],[12,23,20,2,13,21,37,4],[0]),([62,0,1,2,3,5,6],[4,2,13,23,21,38,37,20,16,39],[]),([62,41,0,1,2,3,5,6],[12,23,2,21,40,37,20,3],[0]),([60,41,0,1,2,3,4,6],[37,20,12,2,21,41,9,40],[0]),([61,0,1,2,3,4,6],[9,2,13,25,21,38,41,20,42,11],[]),([61,41,0,1,2,3,4,6],[37,20,12,2,21,41,8],[0]),([63,0,1,2,3,4,5,6],[20,12,1,11,0,14,6,7,3,4,8,9,13,21],[]),([64,0,1,2,3,4,5,6],[12,3,4,8,9,0,2,13,6,7,20],[]),([65,41,0,1,2,3,4,5,6],[35,38,21,30,17],[]),([19,41,0,1,3,4,5,6],[20,14,11],[]),([20,41,0,1,3,4,5,6],[13,10,14,20,1,43],[]),([23,41,0,1,2,3,4,5,6],[12,33,9,44,38],[]),([67,0,1,2,3,4,5,6],[15,1,21,12,13,14,4,3,9,8],[]),([68,66,0,1,2,4,5,6],[12,1,21,5],[0]),([70,0,1,2,3,4,5,6],[2,12,11,1,13,34,15,6,14,0,4,3,9,8,10],[]),([71,0,1,2,3,4,5,6],[13,12,1,6,43,0,3,4,8,9,10,30],[0]),([73,0,1,2,3,5,6],[4,2,34,23,6,47,48,20,16,39],[]),([74,0,1,2,3,4,6],[9,2,34,6,25,38,49,20,11],[0]),([79,0,1,2,3,4,5,6],[11,12,1,34,13,14,7,4,3,9,8],[]),([75,68,0,1,2,4,5,6],[6,7,15,50,23,1,14,25],[0]),([78,68,0,1,2,4,5,6],[6,7,30,39,1,18,15,46,10],[0]),([81,0,1,2,3,4,5,6],[5,1,12,13,34,14,0,4,3,9,8,10,17,32],[0]),([83,0,1,2,3,4,5,6],[13,1,43,6,30,12,8,9,0,3,4,10],[0]),([85,0,1,2,3,4,5,6],[51,1,12,0,14,13,3,4,8,9,20],[0]),([87,80,0,1,2,4,5,6],[12,1,5,30,18,20],[0]),([86,80,0,1,2,4,5,6],[2,5,7,43,16,26,30],[0]),([35,80,0,1,2,3,4,5,6],[1,27,21],[0]),([88,0,1,2,3,4,5],[15,20,30,2,39,46],[]),([88,0,1,2,3,4,5,6],[15,20,12,1,13,14,4,3,9,8,30,39,46],[]),([21,87,0,1,2,4,5,6],[7,6,30,10,21,1,18,15,39,47],[]),([89,0,1,2,3,4,5,6],[5,1,12,13,9,14,7,6,4,3,0,10,17,31],[0]),([91,0,1,2,3,4,5,6],[13,1,9,25,12,43,0,6,7,3,4,14,41],[]),([92,0,1,2,4,5,6],[6,1,25,5,21,34,9,31,51,52,38],[0]),([93,0,1,2,4,5,6],[7,30,1,5,9,17,53,15,39],[0]),([94,0,1,2,3,4,5,6],[9,1,54,12,0,13,14,7,6,4,3,17,20],[0]),([48,65,0,1,2,3,4,5,6],[33,21],[0]),([29,65,0,1,2,3,4,5,6],[1,13,38,17,8,0,14,34,15,25,26],[0]),([35,65,0,1,2,3,4,5,6],[1,27,15],[0]),([20,65,0,1,2,3,4,5,6],[1,29,13,8,9,34,30],[]),([99,0,1,2,3,4,5,6],[2,12,18,1,13,14,7,6,4,3,0,9],[]),([100,0,1,2,3,4,5,6],[13,12,1,43,9,25,0,6,7,3,4,14],[]),([101,0,1,2,3,4,5,6],[32,12,1,20,13,14,7,6,4,3,21],[0]),([29,98,0,1,2,3,4,5,6],[12,18,25,44,38,14,13],[]),([20,98,0,1,2,3,4,5,6],[12,18,10],[0]),([102,0,1,2,3,4,5,6],[2,12,1,13,14,7,6,4,3,9,8,0,11],[0]),([103,0,1,2,3,4,5,6],[13,12,56,1,43,0,6,7,3,4,8,9,34],[0]),([103,48,0,1,2,3,4,5,6],[12,14],[0]),([105,48,0,1,2,3,4,5,6],[12,13],[]),([106,48,0,1,2,3,4,5,6],[12,8],[]),([104,48,0,1,2,3,4,5],[12,1,0,5,21],[0]),([29,48,0,1,2,3,4,5,6],[13,12,57,14],[0]),([44,48,0,1,2,3,4,5,6],[14,43,12],[]),([86,48,0,1,2,3,4,5,6],[7,12,0,6],[0]),([109,48,0,1,2,3,4,5,6],[9,26,12],[]),([75,48,0,1,2,3,4,5,6],[13,12,58,14],[0]),([112,48,0,1,2,3,4,5,6],[14,34,12],[]),([17,48,0,1,2,3,4,5,6],[13,12,35],[]),([18,48,0,1,2,3,4,5,6],[14,37,12,9],[]),([113,48,0,1,2,3,4,5,6],[7,48,12,9],[]),([114,0,1,2,3,4,5,6],[5,1,12,13,14,7,6,4,3,9,8,0,17,20],[0]),([115,0,1,2,3,4,5,6],[13,1,12,20,3,4,8,9,0,43,6,7],[]),([29,104,0,1,2,3,4,5,6],[20,1,5,17,0],[0]),([44,104,0,1,2,3,4,5,6],[1,43,14,10],[0]),([86,104,0,1,2,3,4,5,6],[20,1,5],[0]),([35,104,0,1,2,3,4,5],[5,0,11,27,10,21],[0]),([75,104,0,1,2,3,4,5,6],[20,1,18,6,7],[0]),([112,104,0,1,2,3,4,5,6],[1,34,14,10],[0]),([17,104,0,1,2,3,4,5,6],[1,35,13],[]),([18,104,0,1,2,3,4,5,6],[1,37,14,10,9],[0]),([20,104,0,1,2,3,4,5],[20,14,29,21],[0]),([113,104,0,1,2,3,4,5,6],[1,48,7,10,9],[0]),([21,104,0,1,2,3,4,5],[21,20,7,12,10,59],[0]),([30,0,1,2,3,4,5,6],[12,20,2,0,10,1,7,6,4,3,9,8,13,21],[0]),([30,29,0,1,2,3,4,5,6],[13,0,14,1,64,22],[0]),([31,0,1,2,3,4,5,6],[1,12,14,0,6,7,3,4,8,9,10,5,13,34,18],[0]),([31,29,0,1,2,3,4,5,6],[0,14,13,12,1,17],[0]),([32,0,1,2,3,5,6],[4,16,39,13,23,38,37,63],[0]),([32,29,0,1,2,3,5,6],[13,16,34,37,23,3,63],[0]),([33,0,1,2,3,4,5,6],[14,0,13,65,1,12,7,6,4,3,9,8,34],[0]),([33,29,0,1,2,3,4,5,6],[13,10,14,0,66],[0]),([34,0,1,2,3,4,5,6],[13,1,12,43,3,4,64,6,7,8,9],[0]),([109,29,0,2,3,4,5,6],[26,25,14,8,37,24],[]),([19,29,0,1,3,4,5,6],[14,67,27,20,5,15,16,26,13,23,30,25],[0]),([20,29,0,1,3,4,5,6],[13,0,43,14,20,5,15,16,26,64,30,23,37],[0]),([23,29,0,1,2,3,4,5,6],[13,33,9,14,44,38,25,26],[]),([125,0,1,2,3,4,5,6],[12,2,20,0,4,3,9,8,14,1,7,6,10],[]),([126,0,1,2,3,4,5,6],[1,12,5,0,6,7,3,4,8,9,10,14],[0]),([116,0,1,2,3,4,5,6],[43,1,12,7,6,4,3,9,8,14,29],[0]),([20,44,0,1,3,4,5,6],[43,14,5,15,16,26,29],[0]),([128,0,1,2,3,4,5,6],[12,30,2,20,0,4,3,9,8,13,14,1,10,21],[]),([129,0,1,2,3,4,5,6],[1,12,5,30,14,13,0,3,4,8,9,10,68],[0]),([117,0,1,2,3,4,5,6],[7,6,0,69,1,12,13,14,4,3,9,8,15,30,39],[0]),([21,86,0,1,2,4,5,6],[6,7,30,5,43,16,26,21,39,47,10,69],[0]),([97,0,1,2,3,4,5,6],[12,2,0,13,14,7,6,4,3,9,8,1,21,20],[0]),([132,0,1,2,3,4,5,6],[1,11,12,10,14,13,6,7,3,4,8,9,0,5],[]),([34,35,0,1,2,3,4,5,6],[27,14,29,24,16],[0]),([133,35,0,1,2,3,4,5,6],[13,43,14,27],[0]),([134,0,1,2,3,4,5,6],[13,11,43,1,12,0,6,7,3,4,8,9,14],[]),([135,35,0,1,2,3,4,5,6],[15,7,6],[0]),([136,35,0,1,2,3,4,5,6],[26,8,33,9],[]),([14,35,0,1,2,3,4,5,6],[14,27],[0]),([16,35,0,1,2,3,4,5,6],[13,30],[]),([17,35,0,1,2,3,4,5,6],[13,35],[]),([18,35,0,1,2,3,4,5,6],[14,37],[]),([138,0,1,2,3,4,5,6],[12,2,13,1,14,4,3,9,8,10,20,7],[]),([139,0,1,2,3,4,5,6],[1,5,12,13,14,0,3,4,8,9,10,7],[0]),([111,0,1,2,3,4,6],[15,9,39,13,30,71],[0]),([77,0,1,2,3,4,5,6],[15,13,1,12,14,4,3,9,8,72,39,30,46],[0]),([141,0,1,2,3,4,5,6],[1,21,14,6,0,5],[]),([142,0,1,2,3,4,5,6],[12,14,6,20,0,2,3,4,8,9],[]),([15,0,2,3,4,5,6],[21,14,23,6,25,35,29,60,30],[0]),([15,0,1,2,3,4,5,6],[14,6,15,1,12,0,4,3,9,8,10,21,23,25,35,29],[0]),([146,0,1,2,3,4,5,6],[29,1,12,0,60,7,13,4,3,9,8],[0]),([147,0,1,2,3,4,5,6],[12,14,7,2,1,4,3,9,8,20,10],[]),([148,0,1,2,3,4,5,6],[1,5,14,7,0,12,3,4,8,9,10],[0]),([118,0,1,2,3,4,5,6],[15,14,34,1,12,13,4,3,9,8,29],[0]),([21,112,0,1,2,4,5,6],[7,6,15,34,13,21,29],[0]),([150,0,1,2,3,4,5,6],[12,9,2,1,14,4,3,20,7,6,10],[]),([151,0,1,2,3,4,5,6],[1,14,9,0,5,6,7,3,4,12,10],[0]),([36,0,1,2,3,4,5,6],[14,9,74,37,4,3,1,12,7,6,75,0,13,30],[0]),([119,0,1,2,3,4,5,6],[45,1,12,29,7,6,4,3,14,23],[0]),([153,0,1,2,3,4,5,6],[1,14,5,76,0,6,7,3,4,8,9,17,18],[]),([154,0,1,2,3,4,5,6],[12,14,20,0,2,6,7,3,4,8,9,23,25],[]),([37,0,1,2,3,4,5,6],[14,77,1,12,7,6,4,3,9,8,0,13,30,23,25,78],[0]),([155,0,1,2,3,4,5,6],[12,2,13,1,14,7,6,4,3,9,8,20],[]),([156,0,1,2,3,4,5,6],[1,5,0,12,10,6,7,3,4,8,9,14,13,29],[0]),([120,0,1,2,3,4,5,6],[43,13,0,1,12,7,29,6,4,3,9,8,14],[0]),([158,0,1,2,3,4,5,6],[12,7,20,2,4,3,6,9,13,14,1,10,21],[]),([159,0,1,2,3,4,5,6],[1,79,12,7,0,5,14,13,3,4,6],[]),([121,0,1,2,3,4,5,6],[15,9,1,12,13,14,4,3,6,79,39],[0]),([21,113,0,1,2,4,5,6],[6,7,48,30,47,8,21,15,39,79],[0]),([161,0,1,2,3,4,5,6],[1,21,6,5,0,14,13],[]),([162,0,1,2,3,4,5,6],[12,6,7,0,2,14,13,3,4,8,9,1,47,20],[]),([22,0,1,2,3,4,5,6],[6,15,1,12,13,14,4,3,9,8,0,7,80,34,49,47],[0]),([122,0,1,2,3,4,5,6],[13,6,30,43,1,12,8,9,0,3,4,7,14,81],[0]),([163,0,1,2,3,4,5,6],[12,2,7,13,14,4,3,9,8,1,6,39,20],[]),([164,0,1,2,3,4,5,6],[1,7,5,12,0,14,13,3,4,8,9,6,17,51],[]),([165,0,1,2,3,4,5,6],[12,9,2,13,14,7,6,4,3,1,8,20],[]),([166,0,1,2,3,4,5,6],[1,9,33,5,12,0,14,13,6,7,3,4,8],[]),([167,0,1,2,3,4,5,6],[9,1,12,13,14,7,6,4,3,0,8,26,33],[]),([168,0,1,2,3,4,5,6],[13,9,1,12,43,14,41,0,6,7,3,4,8,25],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_8 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_7 8 nodes_139_8 = true := by decide +kernel
def bk_139_8 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_8
set_option maxRecDepth 500000 in
lemma bk_139_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 8 xs.toFinset) bk_139_8 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_7_ok chk_139_8
def nodes_139_9 : List NodeSpec := [([7,0,1,2,3,4,5,6],[0,1,2,15,16,17,18,11,14,7,6,4,3,9,8,10,19],[0]),([8,0,1,2,3,4,5,6],[0,12,5,24,15,21,26,20,14,7,6,4,3,9,8,10],[0]),([38,0,1,2,3,4,5,6],[1,14,5,13,34,17,18,28,30,0,7,6,4,3,9,8,10,23,31,32],[0]),([46,0,1,2,3,4,5,6],[14,2,23,21,25,35,20,10,30,0,7,6,4,3,9,8,11],[0]),([51,0,1,2,3,4,5,6],[14,30,1,5,17,18,29,0,23,6,7,3,4,8,9,10,31,32,25],[0]),([41,0,1,2,3,4,5,6],[12,14,2,13,21,41,37,20,23,3,8,30,0,7,6,4,9,10,45,11],[0]),([66,0,1,2,3,4,5,6],[7,15,30,39,1,21,46,6,0,14,3,4,8,9,10],[0]),([68,0,1,2,3,4,5,6],[6,2,7,34,30,39,49,47,46,20,0,3,8,14,4,9,10,11,50],[0]),([80,0,1,2,3,4,5,6],[6,7,1,5,21,34,30,31,32,51,39,0,14,3,4,8,9,10,47],[0]),([87,0,1,2,3,4,5,6],[7,15,30,39,46,20,10,6,0,14,3,4,8,9],[0]),([65,0,1,2,3,4,5,6],[9,1,5,25,47,46,8,17,55,38,0,14,6,7,3,4,10,31],[0]),([98,0,1,2,3,4,5,6],[9,2,18,25,46,21,38,44,8,20,0,14,6,7,3,4,10,11],[0]),([48,0,1,2,3,4,5,6],[2,10,57,21,58,0,14,7,6,4,9,8],[0]),([104,0,1,2,3,4,5,6],[10,1,20,5,60,31,32,61,0,14,7,6,4,3,9,8],[0]),([29,0,1,2,3,4,5,6],[0,13,24,14,34,26,15,64,3,7,6,4,9,8,10,37,30],[0]),([44,0,1,2,3,4,5,6],[14,0,15,30,16,24,26,25,29,6,7,3,4,8,9,10],[0]),([86,0,1,2,3,4,5,6],[7,0,30,46,16,24,69,14,3,4,8,9,10],[0]),([131,0,1,2,3,4,5,6],[6,15,34,21,30,16,24,47,26,51,60],[]),([109,0,1,2,3,4,5,6],[9,26,32,25,45,24,47,15,70],[0]),([35,0,1,2,3,4,5,6],[11,10,15,24,16,26,14,7,6,4,3,9,8,19],[0]),([75,0,1,2,3,4,5,6],[7,15,14,46,13,23,41,8,72,0,6,3,4,9,10],[0]),([14,0,1,2,3,4,5,6],[14,6,23,21,15,25,35,0,29,4,3,9,8,10,60,30],[0]),([16,0,1,2,3,4,5,6],[6,30,43,21,23,41,47,37,51,60],[0]),([112,0,1,2,3,4,5,6],[14,15,23,25,35,29,0,3,4,8,9,10],[0]),([17,0,1,2,3,4,5,6],[9,35,43,30,34,23,41,73],[0]),([18,0,1,2,3,4,5,6],[14,9,30,23,26,29,8,0,6,7,3,4,10],[0]),([19,0,1,2,3,4,5,6],[14,10,30,23,77,25,35,0,7,6,4,3,9,8],[0]),([20,0,1,2,3,4,5,6],[29,13,10,43,30,34,23,41,37,0,7,6,4,3,9,8,14,45],[0]),([113,0,1,2,3,4,5,6],[7,15,30,39,9,8,79,0,14,3,4,6,10],[0]),([160,0,1,2,3,4,5,6],[6,46,19,34,30,21,39,49,51,60],[]),([21,0,1,2,3,4,5,6],[6,21,15,34,30,39,49,10,47,46,0,14,4,3,9,8,7,82],[0]),([78,0,1,2,3,4,5,6],[7,15,30,39,46,10,0,14,3,4,8,9,6],[0]),([23,0,1,2,3,4,5,6],[9,26,25,46,47,10,8,38,44,0,14,6,7,3,4],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_9 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_8 9 nodes_139_9 = true := by decide +kernel
def bk_139_9 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_9
set_option maxRecDepth 500000 in
lemma bk_139_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 9 xs.toFinset) bk_139_9 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_8_ok chk_139_9
def nodes_139_10 : List NodeSpec := [([0,1,2,3,4,5,6],[3,0,8,10],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_139_10 : checkNodesBT W_139 G_139 fmask_139 P_139 autos_139 bk_139_9 10 nodes_139_10 = true := by decide +kernel
def bk_139_10 : BT (List (List Nat)) := buildBucketsBT W_139 nodes_139_10
set_option maxRecDepth 500000 in
lemma bk_139_10_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_139 10 xs.toFinset) bk_139_10 :=
  buildBucketsBT_sound (by decide) gp_139 W_139_ok P_139_ok autos_139_ok bk_139_9_ok chk_139_10
set_option maxRecDepth 500000 in
lemma root_139_ok : forestRootCheck R_139 G_139 [(VAR 0,28,29),(VAR 1,12,14),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,13,29),(VAR 5,7,39),(VAR 6,1,65)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_139_in : bucketContainsBT bk_139_10 R_139 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_139 : Lower R_139 G_139 11 := lower_of_forestBT root_139_ok bk_139_10_ok root_139_in
def G_140 : Nat := 0xffffffffeea0e0a0ff800000cc800000
def R_140 : List Nat := varsOf 127
lemma low_140_ok : carryOK [(5,6),(3,4),(2,3),(1,4),(0,6)] R_140 G_140 R_139 G_139 = true := by decide +kernel
lemma low_140 : Lower R_140 G_140 11 := carry_of low_140_ok low_139
lemma low_root : Lower (varsOf 127) 340282366915562222197710666736852795392 11 := by
  have e : G_140 = 340282366915562222197710666736852795392 := by decide +kernel
  have h : Lower (varsOf 127) G_140 11 := low_140
  rw [e] at h; exact h
def wit : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 14]⟩]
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
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915562222197710666736852795392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915562222197710666736852795392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨⟨wit, wo⟩, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · intro s hs
    exact exact_lower7 340282366915562222197710666736852795392 (by decide) (by decide) (by decide) 11 low_root s hs
end PEqualNP.Outside.V_meta_114236__k11
theorem PEqualNP.Outside.V_meta_114236__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915562222197710666736852795392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915562222197710666736852795392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := PEqualNP.Outside.V_meta_114236__k11.finish
