import Mathlib
import PEqualNP.Defs
-- The generic lemmas below come from the merged file PEqualNP/Outside/V_meta_76609__k9.lean.
namespace PEqualNP.Outside.V_meta_112441__k11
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
def G_1 : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def R_1 : List Nat := varsOf 15
lemma low_1_ok : carryOK [(1,2)] R_1 G_1 R_0 G_0 = true := by decide +kernel
lemma low_1 : Lower R_1 G_1 4 := carry_of low_1_ok low_0
def G_2 : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def R_2 : List Nat := varsOf 31
lemma low_2_ok : liftCheck 16 0 R_2 G_2 R_1 G_1 [(VAR 4,10,26)] = true := by decide +kernel
lemma low_2 : Lower R_2 G_2 5 := lift_of low_2_ok low_1
def G_3 : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def R_3 : List Nat := varsOf 31
def pos_3 : List Nat := [6,9,11,7,6,7,9,11,21,6,6,21,21,6,21,9,21,26,25,26,7,13,6,26,7,21,9,9,25,22,14]
def neg_3 : List Nat := [4,8,10,5,2,3,1,3,5,20,5,20,3,10,1,17,17,18,8,10,4,5,3,24,2,28,0,24,17,18,10]
def fmask_3 : Nat := fullMask 31
def base_3 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1f35d9ee,0x1061d5e8),(0xcccccccccccccccccccccccccccccccc,0x61da26bd,0x614a30b4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x63717f39,0x2300f09),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x5cae80c6,0x4a8c2006),(0xffff0000ffff0000ffff0000ffff0000,0x328f5900,0x3a838a00)]
def steps_3 : List (Nat × Nat × Nat) := [(0,0,1),(1,5,4),(3,5,4),(1,0,1),(0,8,2),(2,8,2),(0,8,4),(2,8,4),(2,0,1),(0,0,2),(1,0,2),(2,0,2),(1,16,1),(3,16,1),(1,16,4),(3,16,4),(0,0,3),(1,21,1),(3,21,1),(1,21,4),(3,21,4),(1,0,3),(0,26,4),(2,26,4),(2,0,3),(0,0,4),(1,30,1),(3,30,1),(1,0,4),(0,33,3),(2,33,3),(2,0,4),(3,0,4)]
def W_3 : BT Decor := buildWiresBT 6 base_3 steps_3
def autosL_3 : List (List (Nat × Nat)) := [[],[(2,3),(0,1)],[(1,3),(0,2)],[(1,2),(0,3)]]
def autos_3 : BT (List (Nat × Nat)) := btOfList 2 autosL_3
def slicesL_3 : List (Option (Nat × Nat)) := []
def slices_3 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_3
def ps_3 : List PoolSpec := []
def P_3 : BT (Option BoundPool) := buildPoolsBT 1 W_3 R_3 slices_3 ps_3
set_option maxRecDepth 500000 in
lemma gp_3 : goodPairs G_3 pos_3 neg_3 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_3_ok : ∀ x ∈ base_3, faithful pos_3 neg_3 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_3_ok : btAll (fun x => faithful pos_3 neg_3 x ∧ x.1 < 2^128) W_3 := buildWiresBT_faithful base_3_ok
set_option maxRecDepth 500000 in
lemma autos_3_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_3 = G_3) autos_3 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_3_ok : btAll (fun o => ∀ p, o = some p → Slice R_3 G_3 p.1 p.2) slices_3 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_3 G_3 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_3_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_3 G_3 c) P_3 := buildPoolsBT_sound slices_3_ok
def bk_3_init : BT (List (List Nat)) := BT.empty
lemma bk_3_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 (0 - 1) xs.toFinset) bk_3_init := trivial
def nodes_3_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_0 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_init 0 nodes_3_0 = true := by decide +kernel
def bk_3_0 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_0
set_option maxRecDepth 500000 in
lemma bk_3_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 0 xs.toFinset) bk_3_0 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_init_ok chk_3_0
def nodes_3_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_1 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_0 1 nodes_3_1 = true := by decide +kernel
def bk_3_1 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_1
set_option maxRecDepth 500000 in
lemma bk_3_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 1 xs.toFinset) bk_3_1 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_0_ok chk_3_1
def nodes_3_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_2 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_1 2 nodes_3_2 = true := by decide +kernel
def bk_3_2 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_2
set_option maxRecDepth 500000 in
lemma bk_3_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 2 xs.toFinset) bk_3_2 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_1_ok chk_3_2
def nodes_3_3 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_3 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_2 3 nodes_3_3 = true := by decide +kernel
def bk_3_3 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_3
set_option maxRecDepth 500000 in
lemma bk_3_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 3 xs.toFinset) bk_3_3 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_2_ok chk_3_3
def nodes_3_4 : List NodeSpec := [([6,0,1,2,3],[],[]),([7,0,1,2,3],[],[]),([9,0,1,3,4],[],[]),([10,0,1,3,4],[],[]),([11,0,1,2,3],[],[]),([12,0,1,2,3],[],[]),([17,0,2,3,4],[],[]),([18,0,2,3,4],[],[]),([19,0,1,2,3],[],[]),([20,0,1,2,3],[],[]),([22,0,2,3,4],[],[]),([23,0,2,3,4],[],[]),([24,0,1,2,3],[],[]),([25,0,1,2,3],[],[]),([27,0,1,2,3],[],[]),([28,0,1,2,3],[],[]),([31,0,2,3,4],[],[]),([32,0,2,3,4],[],[]),([34,0,1,2,4],[],[]),([35,0,1,2,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_4 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_3 4 nodes_3_4 = true := by decide +kernel
def bk_3_4 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_4
set_option maxRecDepth 500000 in
lemma bk_3_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 4 xs.toFinset) bk_3_4 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_3_ok chk_3_4
def nodes_3_5 : List NodeSpec := [([5,0,1,2,3,4],[],[0]),([8,0,1,2,3,4],[],[0,1]),([13,0,1,2,3,4],[],[]),([14,0,1,2,3,4],[],[]),([15,0,1,2,3,4],[],[]),([16,0,1,2,3,4],[],[0]),([21,0,1,2,3,4],[],[0,3]),([26,0,1,2,3,4],[],[0]),([29,0,1,2,3,4],[],[]),([30,0,1,2,3,4],[],[0]),([33,0,1,2,3,4],[],[0]),([36,0,1,2,3,4],[],[]),([37,0,1,2,3,4],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_5 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_4 5 nodes_3_5 = true := by decide +kernel
def bk_3_5 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_5
set_option maxRecDepth 500000 in
lemma bk_3_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 5 xs.toFinset) bk_3_5 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_4_ok chk_3_5
def nodes_3_6 : List NodeSpec := [([0,1,2,3,4],[],[0,1,2,3])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_3_6 : checkNodesBT W_3 G_3 fmask_3 P_3 autos_3 bk_3_5 6 nodes_3_6 = true := by decide +kernel
def bk_3_6 : BT (List (List Nat)) := buildBucketsBT W_3 nodes_3_6
set_option maxRecDepth 500000 in
lemma bk_3_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_3 6 xs.toFinset) bk_3_6 :=
  buildBucketsBT_sound (by decide) gp_3 W_3_ok P_3_ok autos_3_ok bk_3_5_ok chk_3_6
set_option maxRecDepth 500000 in
lemma root_3_ok : forestRootCheck R_3 G_3 [(VAR 0,8,9),(VAR 1,4,6),(VAR 2,2,6),(VAR 3,1,9),(VAR 4,5,21)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_3_in : bucketContainsBT bk_3_6 R_3 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_3 : Lower R_3 G_3 7 := lower_of_forestBT root_3_ok bk_3_6_ok root_3_in
def G_4 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def R_4 : List Nat := varsOf 7
def pos_4 : List Nat := [5,6,3,3,6,5]
def neg_4 : List Nat := [4,4,1,2,2,1]
def fmask_4 : Nat := fullMask 6
def base_4 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x2d,0x24),(0xcccccccccccccccccccccccccccccccc,0x1e,0x18),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33,0x3)]
def steps_4 : List (Nat × Nat × Nat) := []
def W_4 : BT Decor := buildWiresBT 2 base_4 steps_4
def autosL_4 : List (List (Nat × Nat)) := []
def autos_4 : BT (List (Nat × Nat)) := btOfList 1 autosL_4
def slicesL_4 : List (Option (Nat × Nat)) := []
def slices_4 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_4
def ps_4 : List PoolSpec := []
def P_4 : BT (Option BoundPool) := buildPoolsBT 1 W_4 R_4 slices_4 ps_4
set_option maxRecDepth 500000 in
lemma gp_4 : goodPairs G_4 pos_4 neg_4 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_4_ok : ∀ x ∈ base_4, faithful pos_4 neg_4 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_4_ok : btAll (fun x => faithful pos_4 neg_4 x ∧ x.1 < 2^128) W_4 := buildWiresBT_faithful base_4_ok
set_option maxRecDepth 500000 in
lemma autos_4_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_4 = G_4) autos_4 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_4_ok : btAll (fun o => ∀ p, o = some p → Slice R_4 G_4 p.1 p.2) slices_4 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_4 G_4 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_4_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_4 G_4 c) P_4 := buildPoolsBT_sound slices_4_ok
def bk_4_init : BT (List (List Nat)) := BT.empty
lemma bk_4_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_4 (0 - 1) xs.toFinset) bk_4_init := trivial
def nodes_4_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_4_0 : checkNodesBT W_4 G_4 fmask_4 P_4 autos_4 bk_4_init 0 nodes_4_0 = true := by decide +kernel
def bk_4_0 : BT (List (List Nat)) := buildBucketsBT W_4 nodes_4_0
set_option maxRecDepth 500000 in
lemma bk_4_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_4 0 xs.toFinset) bk_4_0 :=
  buildBucketsBT_sound (by decide) gp_4 W_4_ok P_4_ok autos_4_ok bk_4_init_ok chk_4_0
def nodes_4_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_4_1 : checkNodesBT W_4 G_4 fmask_4 P_4 autos_4 bk_4_0 1 nodes_4_1 = true := by decide +kernel
def bk_4_1 : BT (List (List Nat)) := buildBucketsBT W_4 nodes_4_1
set_option maxRecDepth 500000 in
lemma bk_4_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_4 1 xs.toFinset) bk_4_1 :=
  buildBucketsBT_sound (by decide) gp_4 W_4_ok P_4_ok autos_4_ok bk_4_0_ok chk_4_1
def nodes_4_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_4_2 : checkNodesBT W_4 G_4 fmask_4 P_4 autos_4 bk_4_1 2 nodes_4_2 = true := by decide +kernel
def bk_4_2 : BT (List (List Nat)) := buildBucketsBT W_4 nodes_4_2
set_option maxRecDepth 500000 in
lemma bk_4_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_4 2 xs.toFinset) bk_4_2 :=
  buildBucketsBT_sound (by decide) gp_4 W_4_ok P_4_ok autos_4_ok bk_4_1_ok chk_4_2
def nodes_4_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_4_3 : checkNodesBT W_4 G_4 fmask_4 P_4 autos_4 bk_4_2 3 nodes_4_3 = true := by decide +kernel
def bk_4_3 : BT (List (List Nat)) := buildBucketsBT W_4 nodes_4_3
set_option maxRecDepth 500000 in
lemma bk_4_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_4 3 xs.toFinset) bk_4_3 :=
  buildBucketsBT_sound (by decide) gp_4 W_4_ok P_4_ok autos_4_ok bk_4_2_ok chk_4_3
set_option maxRecDepth 500000 in
lemma root_4_ok : forestRootCheck R_4 G_4 [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_4_in : bucketContainsBT bk_4_3 R_4 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_4 : Lower R_4 G_4 4 := lower_of_forestBT root_4_ok bk_4_3_ok root_4_in
def G_5 : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def R_5 : List Nat := varsOf 15
lemma low_5_ok : liftCheck 0 8 R_5 G_5 R_4 G_4 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_5 : Lower R_5 G_5 5 := lift_of low_5_ok low_4
def G_6 : Nat := 0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc0
def R_6 : List Nat := varsOf 30
lemma low_6_ok : carryOK [(3,4),(2,3),(1,2),(0,1)] R_6 G_6 R_5 G_5 = true := by decide +kernel
lemma low_6 : Lower R_6 G_6 5 := carry_of low_6_ok low_5
def G_7 : Nat := 0xa8808880a8808880a8808880a8808880
def R_7 : List Nat := varsOf 31
lemma low_7_ok : liftCheck 0 1 R_7 G_7 R_6 G_6 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 6 := lift_of low_7_ok low_6
def G_8 : Nat := 0xe8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8
def R_8 : List Nat := varsOf 23
lemma low_8_ok : carryOK [(3,4)] R_8 G_8 R_5 G_5 = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 5 := carry_of low_8_ok low_5
def G_9 : Nat := 0xe8e8e8a8e8e8e8a8e8e8e8a8e8e8e8a8
def R_9 : List Nat := varsOf 31
lemma low_9_ok : liftCheck 8 0 R_9 G_9 R_8 G_8 [(VAR 3,6,14)] = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 6 := lift_of low_9_ok low_8
def G_10 : Nat := 0xe8e8c8c8e8e8c8c8e8e8c8c8e8e8c8c8
def R_10 : List Nat := varsOf 23
lemma low_10_ok : carryOK [(3,4),(0,1)] R_10 G_10 R_5 G_5 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 5 := carry_of low_10_ok low_5
def G_11 : Nat := 0xe8a8c800e8a8c800e8a8c800e8a8c800
def R_11 : List Nat := varsOf 31
lemma low_11_ok : liftCheck 0 8 R_11 G_11 R_10 G_10 [(VAR 3,3,11)] = true := by decide +kernel
lemma low_11 : Lower R_11 G_11 6 := lift_of low_11_ok low_10
def G_12 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def R_12 : List Nat := varsOf 14
lemma low_12_ok : carryOK [(2,3),(1,2),(0,1)] R_12 G_12 R_4 G_4 = true := by decide +kernel
lemma low_12 : Lower R_12 G_12 4 := carry_of low_12_ok low_4
def G_13 : Nat := 0xa880a880a880a880a880a880a880a880
def R_13 : List Nat := varsOf 15
lemma low_13_ok : liftCheck 0 1 R_13 G_13 R_12 G_12 [(VAR 0,6,7)] = true := by decide +kernel
lemma low_13 : Lower R_13 G_13 5 := lift_of low_13_ok low_12
def G_14 : Nat := 0xe8e80000e8e80000e8e80000e8e80000
def R_14 : List Nat := varsOf 23
lemma low_14_ok : carryOK [(3,4),(0,4)] R_14 G_14 R_13 G_13 = true := by decide +kernel
lemma low_14 : Lower R_14 G_14 5 := carry_of low_14_ok low_13
def G_15 : Nat := 0xe8e8e800e8e8e800e8e8e800e8e8e800
def R_15 : List Nat := varsOf 31
lemma low_15_ok : liftCheck 8 0 R_15 G_15 R_14 G_14 [(VAR 3,3,11)] = true := by decide +kernel
lemma low_15 : Lower R_15 G_15 6 := lift_of low_15_ok low_14
def G_16 : Nat := 0xfcfcfc00fcfccc00fcfcfc00fcfccc00
def R_16 : List Nat := varsOf 62
lemma low_16_ok : carryOK [(4,5),(2,4),(1,2),(0,1)] R_16 G_16 R_2 G_2 = true := by decide +kernel
lemma low_16 : Lower R_16 G_16 5 := carry_of low_16_ok low_2
def G_17 : Nat := 0xfafafa00faaafa00fafafa00faaafa00
def R_17 : List Nat := varsOf 61
lemma low_17_ok : carryOK [(4,5),(3,4),(2,3),(1,2)] R_17 G_17 R_2 G_2 = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 5 := carry_of low_17_ok low_2
def G_18 : Nat := 0xeeeeee00eeaacc00eeeeee00eeaacc00
def R_18 : List Nat := varsOf 59
lemma low_18_ok : carryOK [(4,5),(3,4),(2,3)] R_18 G_18 R_3 G_3 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 7 := carry_of low_18_ok low_3
def G_19 : Nat := 0xe8e80000a8a80000e8e80000a8a80000
def R_19 : List Nat := varsOf 55
lemma low_19_ok : carryOK [(4,5),(3,4),(1,4),(0,4)] R_19 G_19 R_7 G_7 = true := by decide +kernel
lemma low_19 : Lower R_19 G_19 6 := carry_of low_19_ok low_7
def G_20 : Nat := 0xe8e8e8e8e8e8c8c8e8e8e8e8e8e8c8c8
def R_20 : List Nat := varsOf 55
lemma low_20_ok : carryOK [(4,5),(3,4),(0,1)] R_20 G_20 R_9 G_9 = true := by decide +kernel
lemma low_20 : Lower R_20 G_20 6 := carry_of low_20_ok low_9
def G_21 : Nat := 0xe800e800c800c800e800e800c800c800
def R_21 : List Nat := varsOf 47
lemma low_21_ok : carryOK [(4,5),(0,3)] R_21 G_21 R_7 G_7 = true := by decide +kernel
lemma low_21 : Lower R_21 G_21 6 := carry_of low_21_ok low_7
def G_22 : Nat := 0xe8e8e8e8e8a8e8a8e8e8e8e8e8a8e8a8
def R_22 : List Nat := varsOf 47
lemma low_22_ok : carryOK [(4,5)] R_22 G_22 R_9 G_9 = true := by decide +kernel
lemma low_22 : Lower R_22 G_22 6 := carry_of low_22_ok low_9
def G_23 : Nat := 0xe8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8
def R_23 : List Nat := varsOf 39
lemma low_23_ok : carryOK [(3,5),(0,1)] R_23 G_23 R_5 G_5 = true := by decide +kernel
lemma low_23 : Lower R_23 G_23 5 := carry_of low_23_ok low_5
def G_24 : Nat := 0xe8e8e8e8a8a8a8a8e8e8e8e8a8a8a8a8
def R_24 : List Nat := varsOf 39
lemma low_24_ok : carryOK [(3,5)] R_24 G_24 R_5 G_5 = true := by decide +kernel
lemma low_24 : Lower R_24 G_24 5 := carry_of low_24_ok low_5
def G_25 : Nat := 0xfcfccc00fcfccc00fcfccc00fcfccc00
def R_25 : List Nat := varsOf 30
lemma low_25_ok : carryOK [(1,4),(0,1)] R_25 G_25 R_0 G_0 = true := by decide +kernel
lemma low_25 : Lower R_25 G_25 4 := carry_of low_25_ok low_0
def G_26 : Nat := 0xfaaafa00faaafa00faaafa00faaafa00
def R_26 : List Nat := varsOf 29
lemma low_26_ok : carryOK [(3,4),(1,3)] R_26 G_26 R_0 G_0 = true := by decide +kernel
lemma low_26 : Lower R_26 G_26 4 := carry_of low_26_ok low_0
def G_27 : Nat := 0xe800e800e800e800e800e800e800e800
def R_27 : List Nat := varsOf 15
lemma low_27_ok : carryOK [(0,3)] R_27 G_27 R_13 G_13 = true := by decide +kernel
lemma low_27 : Lower R_27 G_27 5 := carry_of low_27_ok low_13
def G_28 : Nat := 0xe8e8e800e8a8c800e8e8e800e8a8c800
def R_28 : List Nat := varsOf 63
def pos_28 : List Nat := [14,21,11,14,14,21,23,14,11,19,23,45,21,11,11,43,45,21,14,45,45,14,19,29,45,54,14,11,11,11,45,43,54,45,46,29,30,51,54,15,11,11,15,15,14,15,11,15,15,43,21,21,53,19,19,14,14,43,19,54,11,11,19,46,29,27,27,11,43,51,19,11,19,19,19,43,21,21,21,29,45,21,11,30,54,46,53,27,21,14,47,54,14,30,14,21,53,21,51,43,30,19,21,46,54,30,43,46,51,53,19,27,51,51,47,46,55]
def neg_28 : List Nat := [12,20,10,13,10,17,22,6,3,3,7,12,52,8,42,10,37,5,44,13,8,22,35,28,44,22,28,9,12,40,9,42,52,41,10,13,22,35,38,13,13,41,12,10,7,9,7,3,7,35,16,25,17,18,17,2,42,41,26,50,2,26,2,38,25,25,3,35,3,50,22,1,25,49,16,40,22,18,28,20,60,4,44,28,39,44,52,26,37,8,9,60,4,12,26,1,37,7,3,9,26,7,49,42,58,10,34,39,49,49,1,10,34,18,13,12,22]
def fmask_28 : Nat := fullMask 117
def base_28 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x17f46f85c7ffff767fefaaf9dbff66,0x4786f8510039f025bf3aa484b0728),(0xcccccccccccccccccccccccccccccccc,0x1fdfbc7ebc0ffeffe3fff5be64e7dd,0x138fb64090307cfda3d8748260c7d4),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1c2bd3ff7bf001899dbcdf47bf1cfb,0x1c0823397fd040800155d917af1ccb),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc8e9876ad889fb383ff9efdbde99d,0xc83986ead490327082f8efd9ce81d),(0xffff0000ffff0000ffff0000ffff0000,0x13f377a9daf7674c7c007902c21662,0x12315048c9f7632c7c001106a01062),(0xffffffff00000000ffffffff00000000,0x1f3d8d0c7108308a120067c3198800,0x13dc109750a288b020263a1455000)]
def steps_28 : List (Nat × Nat × Nat) := [(0,0,1),(3,6,0),(3,7,2),(3,6,1),(1,6,2),(1,6,5),(3,6,2),(0,1,2),(2,2,5),(0,6,2),(3,15,0),(1,15,5),(0,12,5),(2,12,5),(3,15,5),(3,6,5),(2,11,15),(1,21,15),(0,6,3),(3,24,10),(3,24,0),(1,24,4),(3,24,4),(1,24,5),(3,24,5),(1,6,3),(2,6,3),(3,32,10),(3,32,1),(1,32,5),(3,32,5),(3,6,3),(0,6,5),(3,38,10),(3,38,0),(1,0,1),(0,41,10),(2,6,5),(3,43,10),(2,41,6),(0,12,0),(1,46,1),(2,12,0),(3,12,0),(1,49,5),(3,49,5),(0,12,3),(1,12,3),(0,53,5),(2,53,5),(2,12,3),(3,12,3),(1,57,4),(3,57,4),(1,57,5),(3,57,5),(1,12,5),(3,12,5),(0,41,12),(2,41,12),(0,41,3),(2,41,3),(0,41,5),(2,41,5),(0,0,3),(1,0,3),(2,0,3),(1,72,5),(3,72,5),(3,0,3),(1,75,4),(3,75,4),(1,75,5),(3,75,5),(0,0,4),(1,80,3),(3,80,3),(1,80,5),(3,80,5),(1,0,4),(0,85,5),(2,85,5),(2,0,4),(3,0,4),(0,0,5),(1,0,5),(0,91,4),(2,91,4),(2,0,5),(3,0,5),(0,3,4),(1,96,5),(3,96,5),(1,3,4),(0,99,12),(2,99,12),(0,99,0),(2,99,0),(0,99,5),(2,99,5),(2,3,4),(0,3,5),(1,107,4),(3,107,4),(1,3,5),(2,3,5),(3,3,5),(0,12,1),(1,48,6),(1,18,6),(1,19,6),(3,18,2),(3,19,2),(0,0,2),(0,2,3),(2,2,3),(0,2,5),(3,24,1),(3,24,2),(2,31,24),(3,32,0),(3,32,2),(3,38,2),(2,11,38),(0,41,11),(0,41,2),(3,1,2),(3,43,2),(2,45,2),(2,45,5),(2,131,5),(3,119,1),(1,132,6),(1,70,1),(2,71,6),(1,72,1),(1,75,6),(1,80,1),(2,85,6),(1,88,1),(1,89,6),(1,90,1),(1,95,6),(1,120,6),(3,120,6),(1,121,6),(3,121,6),(3,122,6),(3,14,6),(2,97,6),(0,99,6),(3,156,2),(2,99,6),(0,99,2),(1,159,6),(0,110,6),(3,161,2),(2,110,6),(0,110,1),(2,110,1),(0,131,3),(3,166,0),(1,131,3),(2,168,5),(2,131,3),(3,170,1),(3,131,3),(1,172,4),(3,172,4),(1,172,5),(0,131,5),(1,131,5),(0,99,131),(2,99,131),(3,136,41),(3,176,2),(2,41,2),(3,41,2),(0,41,4),(3,69,2),(3,119,41),(3,70,41),(3,72,41),(3,80,41),(3,88,41),(3,120,41),(3,121,41),(3,122,41),(1,14,41),(0,97,41),(0,99,41),(3,159,41),(0,110,41),(1,0,2),(2,199,46),(0,199,1),(1,7,2),(2,202,5),(2,0,2),(1,7,3),(3,7,3),(1,206,4),(3,206,4),(1,206,5),(1,7,4),(2,210,5),(3,7,4),(0,199,3),(2,199,3),(0,199,4),(2,199,4),(2,199,5),(3,132,199),(3,204,1),(1,204,5),(1,48,7),(3,80,1),(3,88,1),(1,13,7),(2,1,2),(1,225,5),(0,1,3),(1,227,4),(3,227,4),(1,227,5),(2,1,3),(0,1,4),(2,1,4),(1,233,5),(1,120,7),(1,120,0),(1,2,3),(2,237,7),(0,237,1),(2,237,5),(1,121,7),(3,2,3),(1,242,7),(3,242,1),(1,242,4),(3,242,4),(1,242,5),(0,2,4),(1,248,7),(1,2,4),(2,250,7),(0,250,1),(2,250,5),(2,2,4),(1,254,7),(1,254,0),(3,254,0),(3,2,4),(1,258,7),(3,258,1),(1,258,3),(3,258,3),(1,258,5),(1,2,5),(2,264,7),(0,264,1),(1,14,7),(3,14,7),(2,99,7),(0,99,1),(2,99,2),(3,3,4),(2,110,7),(1,4,5),(2,274,7),(2,4,5),(2,47,15),(3,48,1),(3,14,47),(0,47,3),(2,47,3),(0,47,4),(2,47,4),(0,47,5),(2,47,5),(3,1,3),(1,1,4),(1,1,5),(0,288,3),(2,1,5),(0,119,3),(3,291,2),(1,119,3),(2,293,291),(2,119,3),(3,295,0),(1,295,1),(3,295,1),(3,295,2),(1,295,5),(3,295,5),(3,119,3),(1,302,4),(3,302,4),(1,302,5),(3,302,5),(0,119,4),(3,307,0),(1,307,1),(3,307,1),(3,307,2),(1,307,3),(3,307,3),(1,307,5),(3,307,5),(1,119,4),(2,316,307),(0,316,5),(2,316,5),(2,119,4),(3,320,2),(3,119,4),(0,119,5),(3,323,0),(1,323,1),(1,119,5),(3,323,1),(3,323,2),(2,326,323),(2,119,5),(3,330,0),(3,119,5),(2,71,119),(1,75,119),(2,85,119),(1,89,119),(2,91,119),(1,95,119),(1,227,119),(3,227,119),(0,230,2),(3,227,5),(1,1,3),(0,343,119),(2,343,119),(0,343,0),(2,343,0),(0,343,2),(0,343,5),(2,343,5),(1,231,119),(3,231,119),(1,286,119),(3,286,119),(1,286,0),(3,286,0),(3,286,2),(1,232,119),(3,232,119),(0,287,119),(2,287,119),(0,287,0),(2,287,0),(0,287,2),(1,233,119),(3,233,119),(3,233,5),(3,1,4),(1,368,119),(3,368,119),(1,368,0),(3,368,0),(3,368,2),(1,368,3),(3,368,3),(1,368,5),(3,368,5),(0,1,5),(1,378,119),(3,378,119),(0,288,119),(2,288,119),(0,288,0),(2,288,0),(0,288,2),(2,288,3),(3,1,5),(1,387,119),(3,387,119),(1,387,0),(3,387,0),(3,387,2),(0,99,119),(2,99,119),(2,99,1),(0,110,119),(2,110,119),(0,110,2),(0,4,5),(1,399,3),(3,399,3),(0,274,119),(3,402,1),(2,274,119),(3,4,5),(1,48,1),(1,278,5),(3,278,5),(1,48,3),(2,409,5),(3,48,3),(1,48,4),(3,48,4),(1,413,3),(3,413,3),(1,413,5),(0,416,2),(1,70,48),(1,72,48),(1,80,48),(1,88,48),(1,227,48),(3,227,2),(2,343,48),(1,231,48),(3,231,2),(1,286,48),(1,232,48),(3,232,2),(2,287,48),(1,233,48),(3,233,2),(1,368,48),(0,376,2),(2,288,48),(3,290,2),(2,99,48),(2,110,48),(2,274,48),(0,274,2),(0,139,2),(3,123,2),(3,292,1),(2,71,70),(0,71,1),(0,71,2),(3,445,2),(2,71,1),(3,448,2),(3,446,1),(0,141,2),(3,34,2),(1,1,2),(0,453,0),(3,299,1),(3,75,1),(3,75,2),(3,120,1),(1,75,1),(0,459,2),(3,456,2),(3,457,1),(0,457,5),(0,78,2),(1,122,75),(0,143,2),(3,222,2),(3,311,1),(0,311,5),(2,85,80),(0,85,1),(0,85,2),(3,254,1),(1,122,80),(3,471,2),(2,85,1),(3,476,2),(3,472,1),(0,145,2),(3,223,2),(3,321,1),(3,89,1),(3,89,2),(3,248,1),(1,89,1),(0,485,2),(3,482,2),(3,482,5),(1,122,482),(3,483,1),(0,147,2),(0,91,1),(3,14,147),(3,14,1),(3,90,1),(3,328,1),(0,91,328),(0,91,2),(2,91,90),(1,290,90),(0,500,2),(3,492,2),(1,122,492),(2,91,1),(3,504,2),(3,498,1),(1,122,1),(1,94,1),(0,508,2),(3,94,1),(3,510,2),(3,94,2),(3,512,1),(3,95,1),(3,95,2),(3,122,1),(1,95,1),(0,517,2),(3,515,1),(0,236,1),(3,167,1),(3,167,5),(1,122,167),(1,120,1),(0,524,0),(3,458,0),(1,121,0),(0,527,1),(3,296,1),(1,121,1),(0,530,0),(3,171,0),(1,122,0),(0,533,1),(0,533,4),(0,507,3),(1,536,535),(1,14,0),(0,538,1),(2,538,1),(1,14,1),(1,331,1),(3,331,1),(0,97,2),(1,102,1),(0,545,2),(2,102,1),(3,102,1),(3,102,2),(1,103,1),(3,103,1),(3,551,2),(3,103,2),(1,159,0),(0,554,1),(2,554,1),(2,159,0),(3,159,0),(0,110,0),(3,559,1),(3,559,2),(2,110,0),(3,562,1),(3,563,2),(3,562,2),(3,164,0),(3,164,2),(3,165,0),(3,165,2),(3,398,0),(3,398,1)]
def W_28 : BT Decor := buildWiresBT 10 base_28 steps_28
def autosL_28 : List (List (Nat × Nat)) := [[],[(3,4),(0,1)]]
def autos_28 : BT (List (Nat × Nat)) := btOfList 1 autosL_28
def slicesL_28 : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 2,5),some (subcubeFast 0 4,7),some (subcubeFast 8 0,6),some (subcubeFast 0 8,6),some (subcubeFast 16 0,6),some (subcubeFast 0 16,6),some (subcubeFast 16 8,5),some (subcubeFast 8 16,5),some (subcubeFast 0 24,4),some (subcubeFast 32 0,6),some (subcubeFast 0 32,6),some (subcubeFast 32 1,4),some (subcubeFast 32 2,4),some (subcubeFast 32 8,5),some (subcubeFast 8 32,5),some (subcubeFast 0 40,4),some (subcubeFast 32 16,5),some (subcubeFast 16 32,5),some (subcubeFast 0 48,4),some (subcubeFast 32 24,4),some (subcubeFast 16 40,4),some (subcubeFast 8 48,4)]
def slices_28 : BT (Option (Nat × Nat)) := btOfList 5 slicesL_28
def ps_28 : List PoolSpec := [(1,[]),(2,[]),(2,[(0,0,1)]),(11,[]),(13,[]),(4,[]),(3,[]),(6,[]),(5,[]),(10,[]),(0,[]),(2,[(0,0,1),(1,15,5)]),(2,[(0,0,1),(3,15,5)]),(2,[(0,0,1),(1,6,5)]),(2,[(0,0,1),(3,6,5)]),(2,[(0,0,1),(0,12,5)]),(2,[(0,0,1),(2,12,5)]),(15,[]),(9,[]),(17,[]),(16,[]),(14,[]),(18,[]),(19,[]),(12,[]),(2,[(1,0,1),(0,41,3)]),(2,[(1,0,1),(2,41,3)]),(2,[(1,0,1),(0,41,5)]),(2,[(1,0,1),(2,41,5)]),(2,[(1,0,1)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3),(1,72,1)]),(2,[(2,0,3),(1,72,5)]),(2,[(2,0,3),(3,72,5)]),(2,[(2,0,3)]),(2,[(3,0,3),(1,75,4)]),(2,[(3,0,3),(3,75,4)]),(2,[(3,0,3),(1,75,5)]),(2,[(3,0,3),(3,75,5)]),(2,[(3,0,3)]),(2,[(0,0,4),(1,80,1)]),(2,[(0,0,4),(1,80,3)]),(8,[]),(2,[(0,0,4),(3,80,3)]),(20,[]),(2,[(0,0,4),(1,80,5)]),(2,[(0,0,4),(3,80,5)]),(2,[(0,0,4)]),(2,[(1,0,4),(0,85,5)]),(2,[(1,0,4),(2,85,5)]),(2,[(1,0,4)]),(2,[(2,0,4)]),(2,[(3,0,4)]),(2,[(0,0,5),(1,90,1)]),(2,[(0,0,5)]),(2,[(1,0,5),(0,91,4)]),(2,[(1,0,5),(2,91,4)]),(2,[(1,0,5)]),(2,[(2,0,5)]),(2,[(3,0,5)]),(2,[(0,3,4),(1,96,5)]),(2,[(0,3,4),(3,96,5)]),(2,[(0,3,4)]),(2,[(1,3,4),(0,99,0)]),(7,[]),(2,[(1,3,4),(2,99,0)]),(2,[(1,3,4),(0,99,5)]),(2,[(1,3,4),(2,99,5)]),(2,[(1,3,4)]),(2,[(2,3,4)]),(2,[(0,3,5),(1,107,4)]),(2,[(0,3,5),(3,107,4)]),(2,[(0,3,5)]),(2,[(1,3,5),(0,110,1)]),(2,[(1,3,5),(2,110,1)]),(2,[(1,3,5)]),(2,[(2,3,5)]),(2,[(3,3,5)]),(2,[(1,0,1),(2,131,5)]),(22,[]),(21,[]),(2,[(1,0,1),(0,131,5)]),(2,[(3,119,1)]),(2,[(1,48,1)]),(2,[(3,48,1)]),(2,[(0,119,3)]),(2,[(2,119,3)]),(2,[(0,0,4),(3,80,1)]),(2,[(0,119,4)]),(2,[(3,48,4),(1,413,5)]),(2,[(2,119,4)]),(2,[(0,0,5),(3,90,1)]),(2,[(0,119,5)]),(2,[(1,120,0)]),(2,[(1,120,1)]),(2,[(3,120,1)]),(2,[(1,121,0)]),(2,[(1,121,1)]),(2,[(1,122,0)]),(2,[(1,14,0)])]
def P_28 : BT (Option BoundPool) := buildPoolsBT 7 W_28 R_28 slices_28 ps_28
set_option maxRecDepth 500000 in
lemma gp_28 : goodPairs G_28 pos_28 neg_28 := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma base_28_ok : ∀ x ∈ base_28, faithful pos_28 neg_28 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_28_ok : btAll (fun x => faithful pos_28 neg_28 x ∧ x.1 < 2^128) W_28 := buildWiresBT_faithful base_28_ok
set_option maxRecDepth 500000 in
lemma autos_28_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_28 = G_28) autos_28 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_28_0_ok : sliceDirectCheck 0 1 0 R_28 G_28 R_16 G_16 = true := by decide +kernel
lemma sl_28_0 : Slice R_28 G_28 (subcubeFast 0 1) 5 := slice_fast_direct sl_28_0_ok low_16
lemma sl_28_1_ok : sliceDirectCheck 0 2 0 R_28 G_28 R_17 G_17 = true := by decide +kernel
lemma sl_28_1 : Slice R_28 G_28 (subcubeFast 0 2) 5 := slice_fast_direct sl_28_1_ok low_17
lemma sl_28_2_ok : sliceDirectCheck 0 4 0 R_28 G_28 R_18 G_18 = true := by decide +kernel
lemma sl_28_2 : Slice R_28 G_28 (subcubeFast 0 4) 7 := slice_fast_direct sl_28_2_ok low_18
lemma sl_28_3_ok : sliceDirectCheck 8 0 0 R_28 G_28 R_19 G_19 = true := by decide +kernel
lemma sl_28_3 : Slice R_28 G_28 (subcubeFast 8 0) 6 := slice_fast_direct sl_28_3_ok low_19
lemma sl_28_4_ok : sliceDirectCheck 0 8 0 R_28 G_28 R_20 G_20 = true := by decide +kernel
lemma sl_28_4 : Slice R_28 G_28 (subcubeFast 0 8) 6 := slice_fast_direct sl_28_4_ok low_20
lemma sl_28_5_ok : sliceDirectCheck 16 0 0 R_28 G_28 R_21 G_21 = true := by decide +kernel
lemma sl_28_5 : Slice R_28 G_28 (subcubeFast 16 0) 6 := slice_fast_direct sl_28_5_ok low_21
lemma sl_28_6_ok : sliceDirectCheck 0 16 0 R_28 G_28 R_22 G_22 = true := by decide +kernel
lemma sl_28_6 : Slice R_28 G_28 (subcubeFast 0 16) 6 := slice_fast_direct sl_28_6_ok low_22
lemma sl_28_7_ok : sliceDirectCheck 16 8 0 R_28 G_28 R_23 G_23 = true := by decide +kernel
lemma sl_28_7 : Slice R_28 G_28 (subcubeFast 16 8) 5 := slice_fast_direct sl_28_7_ok low_23
lemma sl_28_8_ok : sliceDirectCheck 8 16 0 R_28 G_28 R_24 G_24 = true := by decide +kernel
lemma sl_28_8 : Slice R_28 G_28 (subcubeFast 8 16) 5 := slice_fast_direct sl_28_8_ok low_24
lemma sl_28_9_ok : sliceDirectCheck 0 24 32 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_9 : Slice R_28 G_28 (subcubeFast 0 24) 4 := slice_fast_direct sl_28_9_ok low_4
lemma sl_28_10_ok : sliceDirectCheck 32 0 0 R_28 G_28 R_11 G_11 = true := by decide +kernel
lemma sl_28_10 : Slice R_28 G_28 (subcubeFast 32 0) 6 := slice_fast_direct sl_28_10_ok low_11
lemma sl_28_11_ok : sliceDirectCheck 0 32 0 R_28 G_28 R_15 G_15 = true := by decide +kernel
lemma sl_28_11 : Slice R_28 G_28 (subcubeFast 0 32) 6 := slice_fast_direct sl_28_11_ok low_15
lemma sl_28_12_ok : sliceDirectCheck 32 1 0 R_28 G_28 R_25 G_25 = true := by decide +kernel
lemma sl_28_12 : Slice R_28 G_28 (subcubeFast 32 1) 4 := slice_fast_direct sl_28_12_ok low_25
lemma sl_28_13_ok : sliceDirectCheck 32 2 0 R_28 G_28 R_26 G_26 = true := by decide +kernel
lemma sl_28_13 : Slice R_28 G_28 (subcubeFast 32 2) 4 := slice_fast_direct sl_28_13_ok low_26
lemma sl_28_14_ok : sliceDirectCheck 32 8 0 R_28 G_28 R_10 G_10 = true := by decide +kernel
lemma sl_28_14 : Slice R_28 G_28 (subcubeFast 32 8) 5 := slice_fast_direct sl_28_14_ok low_10
lemma sl_28_15_ok : sliceDirectCheck 8 32 0 R_28 G_28 R_14 G_14 = true := by decide +kernel
lemma sl_28_15 : Slice R_28 G_28 (subcubeFast 8 32) 5 := slice_fast_direct sl_28_15_ok low_14
lemma sl_28_16_ok : sliceDirectCheck 0 40 16 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_16 : Slice R_28 G_28 (subcubeFast 0 40) 4 := slice_fast_direct sl_28_16_ok low_4
lemma sl_28_17_ok : sliceDirectCheck 32 16 0 R_28 G_28 R_5 G_5 = true := by decide +kernel
lemma sl_28_17 : Slice R_28 G_28 (subcubeFast 32 16) 5 := slice_fast_direct sl_28_17_ok low_5
lemma sl_28_18_ok : sliceDirectCheck 16 32 0 R_28 G_28 R_27 G_27 = true := by decide +kernel
lemma sl_28_18 : Slice R_28 G_28 (subcubeFast 16 32) 5 := slice_fast_direct sl_28_18_ok low_27
lemma sl_28_19_ok : sliceDirectCheck 0 48 8 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_19 : Slice R_28 G_28 (subcubeFast 0 48) 4 := slice_fast_direct sl_28_19_ok low_4
lemma sl_28_20_ok : sliceDirectCheck 32 24 0 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_20 : Slice R_28 G_28 (subcubeFast 32 24) 4 := slice_fast_direct sl_28_20_ok low_4
lemma sl_28_21_ok : sliceDirectCheck 16 40 0 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_21 : Slice R_28 G_28 (subcubeFast 16 40) 4 := slice_fast_direct sl_28_21_ok low_4
lemma sl_28_22_ok : sliceDirectCheck 8 48 0 R_28 G_28 R_4 G_4 = true := by decide +kernel
lemma sl_28_22 : Slice R_28 G_28 (subcubeFast 8 48) 4 := slice_fast_direct sl_28_22_ok low_4
set_option maxRecDepth 500000 in
lemma slices_28_ok : btAll (fun o => ∀ p, o = some p → Slice R_28 G_28 p.1 p.2) slices_28 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_28 G_28 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_28_0) (forall_cons (fun _ h => by cases h; exact sl_28_1) (forall_cons (fun _ h => by cases h; exact sl_28_2) (forall_cons (fun _ h => by cases h; exact sl_28_3) (forall_cons (fun _ h => by cases h; exact sl_28_4) (forall_cons (fun _ h => by cases h; exact sl_28_5) (forall_cons (fun _ h => by cases h; exact sl_28_6) (forall_cons (fun _ h => by cases h; exact sl_28_7) (forall_cons (fun _ h => by cases h; exact sl_28_8) (forall_cons (fun _ h => by cases h; exact sl_28_9) (forall_cons (fun _ h => by cases h; exact sl_28_10) (forall_cons (fun _ h => by cases h; exact sl_28_11) (forall_cons (fun _ h => by cases h; exact sl_28_12) (forall_cons (fun _ h => by cases h; exact sl_28_13) (forall_cons (fun _ h => by cases h; exact sl_28_14) (forall_cons (fun _ h => by cases h; exact sl_28_15) (forall_cons (fun _ h => by cases h; exact sl_28_16) (forall_cons (fun _ h => by cases h; exact sl_28_17) (forall_cons (fun _ h => by cases h; exact sl_28_18) (forall_cons (fun _ h => by cases h; exact sl_28_19) (forall_cons (fun _ h => by cases h; exact sl_28_20) (forall_cons (fun _ h => by cases h; exact sl_28_21) (forall_cons (fun _ h => by cases h; exact sl_28_22) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_28_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_28 G_28 c) P_28 := buildPoolsBT_sound slices_28_ok
def bk_28_init : BT (List (List Nat)) := BT.empty
lemma bk_28_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 (0 - 1) xs.toFinset) bk_28_init := trivial
def nodes_28_0 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_0 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_init 0 nodes_28_0 = true := by decide +kernel
def bk_28_0 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_0
set_option maxRecDepth 500000 in
lemma bk_28_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 0 xs.toFinset) bk_28_0 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_init_ok chk_28_0
def nodes_28_1 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_1 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_0 1 nodes_28_1 = true := by decide +kernel
def bk_28_1 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_1
set_option maxRecDepth 500000 in
lemma bk_28_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 1 xs.toFinset) bk_28_1 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_0_ok chk_28_1
def nodes_28_2 : List NodeSpec := []
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_2 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_1 2 nodes_28_2 = true := by decide +kernel
def bk_28_2 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_2
set_option maxRecDepth 500000 in
lemma bk_28_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 2 xs.toFinset) bk_28_2 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_1_ok chk_28_2
def nodes_28_3 : List NodeSpec := [([537,0,1,2],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_3 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_2 3 nodes_28_3 = true := by decide +kernel
def bk_28_3 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_3
set_option maxRecDepth 500000 in
lemma bk_28_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 3 xs.toFinset) bk_28_3 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_2_ok chk_28_3
def nodes_28_4 : List NodeSpec := [([42,11,0,3,4],[],[]),([132,114,11,3,4],[],[]),([132,48,115,3,4],[],[]),([132,48,116,3,4],[],[]),([536,535,0,1,2],[],[0])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_4 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_3 4 nodes_28_4 = true := by decide +kernel
def bk_28_4 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_4
set_option maxRecDepth 500000 in
lemma bk_28_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 4 xs.toFinset) bk_28_4 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_3_ok chk_28_4
def nodes_28_5 : List NodeSpec := [([11,10,7,1,3,4],[],[]),([17,16,1,2,3,4],[],[]),([18,12,0,1,3,4],[],[]),([19,12,0,1,3,4],[],[]),([17,12,0,1,3,4],[],[]),([20,12,0,1,3,4],[],[]),([11,16,1,2,3,4],[],[]),([11,12,0,1,3,4],[],[]),([21,12,0,1,3,4],[],[]),([22,0,1,2,3,4],[],[]),([23,0,1,2,3,4],[],[]),([25,0,1,3,4,5],[],[]),([26,10,1,3,4,5],[],[]),([27,10,0,1,3,5],[],[]),([28,10,0,1,3,5],[],[]),([29,10,0,1,3,4],[],[]),([30,10,0,1,3,4],[],[]),([33,0,1,3,4,5],[],[]),([34,10,0,3,4,5],[],[]),([35,10,0,1,3,4],[],[]),([36,10,0,1,3,4],[],[]),([39,0,1,3,4,5],[],[]),([40,10,1,3,4,5],[],[]),([21,10,0,1,3,4],[],[]),([41,11,10,0,3,4],[],[0]),([44,0,1,3,4,5],[],[]),([11,10,0,1,3,4],[],[]),([42,6,0,3,4,5],[],[0]),([45,10,0,3,4,5],[],[]),([47,12,0,3,4,5],[],[]),([50,12,0,1,3,4],[],[]),([51,12,0,1,3,4],[],[]),([54,12,0,1,3,4],[],[]),([55,12,0,1,3,4],[],[]),([58,12,0,1,3,5],[],[]),([59,12,0,1,3,5],[],[]),([60,12,0,1,3,4],[],[]),([61,12,0,1,3,4],[],[]),([19,18,0,1,3,4],[],[]),([64,0,1,3,4,5],[],[]),([65,0,1,3,4,5],[],[]),([66,12,0,1,4,5],[],[]),([67,12,0,1,4,5],[],[]),([68,12,0,1,3,4],[],[]),([69,12,0,1,3,4],[],[]),([73,12,0,1,3,4],[],[]),([74,12,0,1,3,4],[],[]),([76,12,0,1,3,5],[],[]),([77,12,0,1,3,5],[],[]),([78,12,0,1,3,4],[],[]),([79,12,0,1,3,4],[],[]),([81,12,0,1,4,5],[],[]),([82,12,0,1,4,5],[],[]),([83,12,0,1,3,4],[],[]),([84,12,0,1,3,4],[],[]),([86,12,0,1,3,4],[],[]),([87,12,0,1,3,4],[],[]),([92,12,0,1,3,5],[],[]),([93,12,0,1,3,5],[],[]),([97,12,0,1,3,4],[],[]),([98,12,0,1,3,4],[],[]),([100,0,1,3,4,5],[],[]),([101,0,1,3,4,5],[],[]),([102,12,1,3,4,5],[],[]),([103,12,1,3,4,5],[],[]),([104,12,0,1,3,4],[],[]),([105,12,0,1,3,4],[],[]),([108,12,0,1,3,5],[],[]),([109,12,0,1,3,5],[],[]),([113,46,6,3,4,5],[],[]),([114,12,1,3,4,5],[],[]),([115,12,0,1,3,4],[],[]),([116,12,0,1,3,4],[],[]),([27,12,0,1,3,5],[],[]),([28,12,0,1,3,5],[],[]),([29,12,0,1,3,4],[],[]),([30,12,0,1,3,4],[],[]),([35,12,0,1,3,4],[],[]),([36,12,0,1,3,4],[],[]),([64,6,0,3,4,5],[],[]),([45,12,0,3,4,5],[],[]),([117,12,0,1,3,4],[],[]),([118,12,0,1,3,4],[],[]),([115,0,1,2,3,4],[],[]),([116,0,1,2,3,4],[],[]),([12,0,1,3,4,5],[],[]),([21,124,0,1,3,4],[],[]),([21,28,0,1,2,3],[],[]),([125,0,1,2,4,5],[],[]),([11,128,0,1,3,4],[],[]),([129,0,1,2,3,4],[],[]),([130,0,1,2,3,4],[],[]),([131,11,0,1,3,4],[],[]),([47,11,0,2,3,4],[],[]),([45,11,0,2,3,4],[],[]),([131,11,6,0,3,4],[],[0]),([13,119,11,6,3,4],[13],[]),([114,11,1,2,3,4],[],[0]),([132,48,11,6,3,4],[],[1,0]),([21,133,0,1,3,4],[],[]),([13,119,21,6,3,4],[],[]),([132,48,21,6,3,4],[],[]),([64,45,0,3,4,5],[],[]),([134,45,0,3,4,5],[],[]),([135,45,0,2,3,4],[],[]),([14,45,0,2,3,4],[],[]),([119,131,6,3,4,5],[],[]),([136,131,6,0,3,4],[],[]),([14,131,6,0,3,4],[],[]),([42,0,1,3,4,5],[],[]),([132,114,48,3,4,5],[],[]),([132,114,6,3,4,5],[],[0]),([138,48,1,3,4,5],[],[]),([10,115,0,1,3,4],[],[]),([19,115,0,1,3,4],[],[]),([119,115,1,2,3,4],[],[]),([48,115,1,2,3,4],[],[0]),([14,115,0,1,3,4],[],[]),([116,122,0,1,3,4],[],[]),([10,116,0,1,3,4],[],[]),([18,116,0,1,3,4],[],[]),([119,116,1,2,3,4],[],[]),([48,116,1,2,3,4],[],[0]),([155,0,1,2,3,4],[],[]),([157,0,1,3,4,5],[],[]),([160,0,1,3,4,5],[],[]),([162,0,1,3,4,5],[],[]),([136,131,9,1,3,4],[],[]),([14,131,9,1,3,4],[],[]),([167,131,1,3,4,5],[],[]),([169,131,0,1,3,4],[],[]),([171,131,0,3,4,5],[],[]),([173,131,0,1,3,5],[],[]),([174,131,0,1,3,5],[],[]),([175,131,0,1,3,4],[],[]),([136,131,0,1,3,4],[],[]),([73,131,0,1,3,4],[],[]),([81,131,0,1,4,5],[],[]),([82,131,0,1,4,5],[],[]),([83,131,0,1,3,4],[],[]),([97,131,0,1,3,4],[],[]),([178,0,1,3,4,5],[],[]),([179,0,1,3,4,5],[],[]),([102,131,1,3,4,5],[],[]),([105,131,0,1,3,4],[],[]),([180,131,0,1,3,4],[],[]),([66,136,131,0,1,4],[],[]),([67,136,131,0,1,4],[],[]),([181,131,0,1,3,4],[],[]),([180,0,1,2,3,4],[],[]),([14,66,131,0,1,4],[],[]),([14,67,131,0,1,4],[],[]),([14,184,66,0,1,2],[],[]),([181,66,0,1,2,4],[],[]),([180,66,0,1,2,4],[],[]),([180,67,0,1,2,4],[],[]),([182,180,0,1,3,4],[],[]),([195,0,1,2,3,4],[],[]),([197,0,1,3,4,5],[],[]),([200,0,1,3,4,5],[],[]),([201,46,0,3,4,5],[],[]),([64,7,0,3,4,5],[],[]),([6,13,119,3,4,5],[],[]),([218,7,0,3,4,5],[],[]),([132,221,0,3,4,5],[],[]),([6,132,48,3,4,5],[],[]),([47,17,0,2,3,4],[],[]),([277,0,2,3,4,5],[],[]),([201,47,0,3,4,5],[1],[]),([278,47,0,3,4,5],[],[]),([14,13,47,0,3,4],[1],[]),([228,47,0,2,3,5],[65],[]),([230,47,0,2,3,4],[],[]),([234,47,0,2,3,4],[],[]),([279,0,1,2,3,4],[],[]),([131,14,0,1,3,4],[],[]),([228,137,0,2,3,5],[],[]),([230,137,0,2,3,4],[],[]),([234,137,0,2,3,4],[],[]),([289,137,0,2,4,5],[],[]),([294,0,1,2,4,5],[],[]),([317,0,1,2,3,5],[],[]),([326,325,0,2,3,4],[],[]),([329,0,1,2,3,4],[],[]),([341,119,0,1,3,4],[],[]),([403,0,2,3,4,5],[],[]),([417,48,0,1,3,4],[],[]),([434,48,0,1,3,4],[],[]),([454,34,2,3,4,5],[],[]),([122,461,0,1,3,4],[],[]),([489,0,1,2,3,4],[],[]),([14,491,0,1,3,4],[],[]),([492,147,0,2,3,4],[17],[]),([92,147,0,1,2,3],[17],[]),([493,0,1,2,3,4],[],[]),([494,147,0,2,3,4],[17],[]),([497,0,1,2,3,4],[],[]),([498,328,0,1,3,4],[],[]),([92,328,0,1,2,3],[],[]),([501,0,1,2,3,4],[],[]),([122,502,0,1,3,4],[],[]),([503,0,1,2,3,4],[],[]),([392,498,0,1,3,4],[],[]),([392,92,0,1,2,3],[],[]),([507,92,0,1,2,3],[17],[]),([523,0,1,2,3,4],[],[]),([507,535,0,1,2,3],[],[0]),([494,542,0,2,3,4],[17],[]),([157,102,1,3,4,5],[],[]),([546,102,1,3,4,5],[],[]),([552,103,1,3,4,5],[],[]),([552,0,1,3,4,5],[],[]),([555,159,0,3,4,5],[],[]),([556,159,0,3,4,5],[],[]),([564,0,1,3,4,5],[],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_5 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_4 5 nodes_28_5 = true := by decide +kernel
def bk_28_5 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_5
set_option maxRecDepth 500000 in
lemma bk_28_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 5 xs.toFinset) bk_28_5 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_4_ok chk_28_5
def nodes_28_6 : List NodeSpec := [([8,6,1,2,3,4,5],[0],[]),([9,7,6,2,3,4,5],[],[]),([10,7,6,1,3,4,5],[1],[0]),([12,7,6,1,3,4,5],[2],[]),([11,7,6,1,2,3,4],[3],[0]),([13,7,6,2,3,4,5],[0],[]),([14,7,6,1,2,3,4],[1],[]),([6,0,1,2,3,4,5],[2,1],[]),([8,0,1,2,3,4,5],[],[]),([13,7,0,2,3,4,5],[],[]),([14,7,0,1,2,3,4],[],[]),([10,7,0,1,3,4,5],[],[]),([12,7,0,1,3,4,5],[],[]),([11,7,0,1,2,3,4],[],[]),([16,15,1,2,3,4,5],[10],[0]),([16,0,1,2,3,4,5],[],[]),([12,0,1,3,4,5],[],[0]),([12,15,0,1,3,4,5],[10],[0]),([17,15,0,1,2,3,4],[9],[0,1]),([20,15,0,1,2,3,4],[3],[0]),([16,6,1,2,3,4,5],[10],[0]),([12,6,0,1,3,4,5],[1],[0]),([17,6,0,1,2,3,4],[3,9,11],[0]),([20,6,0,1,2,3,4],[3,9,12],[0]),([11,15,0,1,2,3,4],[],[0,1]),([21,15,0,1,2,3,4],[],[0]),([24,10,0,1,3,4,5],[],[0]),([31,10,0,1,3,4,5],[],[]),([32,10,0,1,3,4,5],[],[0]),([37,10,0,1,3,4,5],[],[]),([38,10,0,1,3,4,5],[],[0,1]),([11,10,0,1,3,4],[13],[0,1]),([11,10,6,0,1,3,4],[],[0,1]),([11,10,0,1,3,4,5],[],[]),([43,10,0,1,3,4,5],[],[0]),([21,10,0,1,3,4],[14],[]),([21,10,6,0,1,3,4],[],[0]),([21,10,0,1,3,4,5],[],[]),([41,10,6,0,3,4,5],[],[0]),([46,12,0,1,3,4,5],[],[0]),([48,12,0,1,3,4,5],[],[]),([49,12,0,1,3,4,5],[],[0]),([52,12,0,1,3,4,5],[],[]),([53,12,0,1,3,4,5],[],[0]),([56,12,0,1,3,4,5],[],[]),([57,12,0,1,3,4,5],[],[0]),([18,12,0,1,3,4],[],[0]),([18,12,0,1,3,4,5],[],[0]),([62,12,0,1,3,4,5],[],[0]),([19,12,0,1,3,4],[],[0]),([19,12,0,1,3,4,5],[],[0]),([63,12,0,1,3,4,5],[],[0]),([41,12,0,1,3,4,5],[],[0,1]),([70,12,0,1,3,4,5],[],[]),([71,12,0,1,3,4,5],[],[]),([72,12,0,1,3,4,5],[],[0]),([75,12,0,1,3,4,5],[],[0]),([80,12,0,1,3,4,5],[],[0]),([85,12,0,1,3,4,5],[],[0]),([88,12,0,1,3,4,5],[],[]),([89,12,0,1,3,4,5],[],[]),([90,12,0,1,3,4,5],[],[]),([91,12,0,1,3,4,5],[],[0]),([94,12,0,1,3,4,5],[],[]),([95,12,0,1,3,4,5],[],[]),([96,12,0,1,3,4,5],[],[0]),([99,12,0,1,3,4,5],[],[0,1]),([106,12,0,1,3,4,5],[],[]),([107,12,0,1,3,4,5],[],[0]),([110,12,0,1,3,4,5],[],[]),([111,12,0,1,3,4,5],[],[]),([112,12,0,1,3,4,5],[],[]),([46,12,6,1,3,4,5],[2],[0]),([48,12,6,1,3,4,5],[1,2],[0]),([18,12,6,0,1,3,4],[15],[0]),([19,12,6,0,1,3,4],[16],[0]),([24,12,0,1,3,4,5],[],[0]),([31,12,0,1,3,4,5],[],[]),([32,12,0,1,3,4,5],[],[0]),([37,12,0,1,3,4,5],[],[]),([38,12,0,1,3,4,5],[],[0]),([11,12,0,1,3,4],[],[0]),([11,12,6,0,1,3,4],[13],[0]),([11,12,0,1,3,4,5],[],[]),([43,12,0,1,3,4,5],[],[0]),([21,12,0,1,3,4],[],[0]),([21,12,6,0,1,3,4],[14],[0]),([21,12,0,1,3,4,5],[],[]),([41,12,6,0,3,4,5],[],[0]),([18,12,0,1,2,3,4],[3],[0]),([19,12,0,1,2,3,4],[9],[0]),([119,12,0,1,3,4,5],[10],[0]),([120,12,0,1,3,4,5],[5],[]),([121,12,0,1,3,4,5],[6],[]),([122,12,0,1,3,4],[3],[0]),([122,12,0,1,3,4,5],[3],[]),([14,12,0,1,3,4],[9],[0]),([14,12,0,1,3,4,5],[9],[]),([18,6,0,1,2,3,4],[15],[0]),([19,6,0,1,2,3,4],[16],[0]),([11,12,0,1,2,3,4],[9,3],[0]),([21,12,0,1,2,3,4],[9,3],[0]),([119,12,6,1,3,4,5],[2,10],[]),([122,12,6,0,1,3,4],[1],[0]),([14,12,6,0,1,3,4],[1],[0]),([26,6,1,2,3,4,5],[10],[0]),([123,6,0,2,3,4,5],[10],[]),([124,6,0,1,3,4,5],[1,17],[0]),([27,6,0,1,2,3,5],[18,6,17,19],[0]),([28,6,0,1,2,3,5],[17],[0]),([29,6,0,1,2,3,4],[3,9],[0]),([30,6,0,1,2,3,4],[3,9],[0]),([31,24,0,1,2,4,5],[18],[0]),([21,24,0,1,2,3,4],[20,14,19],[0]),([126,6,1,2,3,4,5],[10],[]),([34,6,0,2,3,4,5],[10],[0]),([127,6,0,1,3,4,5],[1,20,21],[0]),([35,6,0,1,2,3,4],[3,9],[0]),([36,6,0,1,2,3,4],[3,9],[0]),([37,32,0,1,2,4,5],[],[0]),([21,37,0,1,2,3,4],[],[]),([40,6,1,2,3,4,5],[10],[0]),([128,6,0,1,3,4,5],[1,9],[0]),([21,6,0,1,2,3,4],[3,14],[0]),([11,38,0,1,2,3,4],[13],[0]),([118,0,1,2,3,4],[3],[]),([6,11,0,1,2,3,4],[9,13],[0]),([41,11,0,1,2,3,4],[3,13,17,20,22,23],[0]),([119,11,0,1,2,3,4],[13],[0,1]),([48,11,0,1,2,3,4],[],[]),([21,11,0,1,2,3,4],[],[]),([118,6,0,1,2,3,4],[16,9],[0]),([41,11,6,0,2,3,4],[],[0]),([119,11,6,1,2,3,4],[13],[0]),([48,11,6,1,2,3,4],[13],[0]),([133,6,0,1,3,4,5],[1,3],[0]),([21,43,0,1,2,3,4],[14],[0]),([117,0,1,2,3,4],[9],[]),([119,21,0,1,2,3,4],[],[]),([117,6,0,1,2,3,4],[15,3],[0]),([119,21,6,1,2,3,4],[4],[0]),([48,21,6,1,2,3,4],[14],[0]),([45,0,2,3,4,5],[24],[0]),([45,6,0,2,3,4,5],[24],[0]),([131,6,0,3,4,5],[10,24,0],[0]),([131,6,0,2,3,4,5],[10,24],[0]),([119,41,6,2,3,4,5],[],[0]),([14,41,6,0,2,3,4],[],[0]),([45,0,1,2,3,4,5],[1,9,3],[0]),([131,6,0,1,3,4,5],[24,0],[0]),([66,6,0,1,2,4,5],[25,17,24],[0]),([67,6,0,1,2,4,5],[26,20,24],[0]),([68,6,0,1,2,3,4],[9,27],[0]),([69,6,0,1,2,3,4],[24,3,28],[0]),([47,119,6,2,3,4,5],[],[0]),([137,119,6,2,3,4,5],[10],[]),([48,119,6,1,3,4,5],[10,1],[]),([13,119,6,3,4,5],[1,10,0,2],[1,0]),([13,119,6,1,3,4,5],[0],[]),([47,6,0,2,3,4,5],[10],[0]),([114,48,1,2,3,4,5],[10,1],[0]),([114,6,1,2,3,4,5],[],[0]),([132,48,6,3,4,5],[],[1,0]),([132,48,6,1,3,4,5],[],[0]),([114,0,1,2,3,4,5],[10,1],[1]),([139,6,0,2,3,4,5],[],[]),([140,0,1,2,3,4,5],[],[]),([141,6,0,2,3,4,5],[32],[]),([73,6,0,1,2,3,4],[3,4,33],[0]),([74,6,0,1,2,3,4],[20,9,34],[0]),([142,0,1,2,3,4,5],[3,9],[]),([76,6,0,1,2,3,5],[36,17,24],[0]),([77,6,0,1,2,3,5],[37,17,24],[0]),([78,6,0,1,2,3,4],[3,24,38],[0]),([79,6,0,1,2,3,4],[17,9,39],[0]),([143,6,0,2,3,4,5],[41],[]),([81,6,0,1,2,4,5],[42,43,8,20,21],[0]),([82,6,0,1,2,4,5],[44,17,45],[0]),([83,6,0,1,2,3,4],[3,4,46],[0]),([84,6,0,1,2,3,4],[22,9,47],[0]),([144,0,1,2,3,4,5],[9,3],[]),([86,6,0,1,2,3,4],[22,9,49],[0]),([87,6,0,1,2,3,4],[24,3,50],[0]),([145,6,0,2,3,4,5],[],[]),([146,0,1,2,3,4,5],[],[]),([147,6,0,2,3,4,5],[54,9],[]),([92,6,0,1,2,3,5],[56,3,24],[0]),([93,6,0,1,2,3,5],[57,3,24],[0]),([148,0,1,2,3,4,5],[3],[]),([149,0,1,2,3,4,5],[1],[]),([150,0,1,2,3,4,5],[1,5,3,9],[]),([151,0,1,2,3,4,5],[1],[]),([152,0,1,2,3,4,5],[1,6,3,9],[]),([115,0,1,2,3,4],[3,24,4],[0,1]),([115,122,0,1,2,3,4],[1,3],[0]),([115,6,0,1,2,3,4],[9,4,24],[0]),([153,122,0,1,2,3,4],[1,3],[0]),([14,122,6,0,1,3,4],[3,9],[0]),([115,0,1,2,3,4,5],[1,3],[0]),([153,0,1,2,3,4,5],[1,3],[]),([116,0,1,2,3,4],[9],[0,1]),([116,14,0,1,2,3,4],[1,9],[0]),([116,6,0,1,2,3,4],[3],[0]),([154,14,0,1,2,3,4],[1,9],[0]),([116,0,1,2,3,4,5],[1,9],[0]),([154,0,1,2,3,4,5],[1,9],[]),([97,6,0,1,2,3,4],[18,61],[0]),([98,6,0,1,2,3,4],[17,18,62],[0]),([156,0,1,2,3,4,5],[1,5,6,3,9],[0]),([158,0,1,2,3,4,5],[10,0,1,9,3],[0]),([102,6,1,2,3,4,5],[0,64,43,65,20,21],[0]),([103,6,1,2,3,4,5],[66,20,24],[0]),([159,6,0,1,3,4,5],[20,21],[0]),([104,6,0,1,2,3,4],[20,9,67],[0]),([105,6,0,1,2,3,4],[21,3,68],[0]),([108,6,0,1,2,3,5],[71,17,9],[0]),([109,6,0,1,2,3,5],[72,17,9],[0]),([161,0,1,2,3,4,5],[1,6,9],[0]),([163,0,1,2,3,4,5],[9],[]),([164,6,0,2,3,4,5],[10,74],[]),([165,6,0,2,3,4,5],[75,3],[]),([131,9,1,3,4,5],[24,0],[0]),([131,9,1,2,3,4,5],[24],[0]),([14,9,41,1,2,3,4],[1],[0]),([119,131,0,1,3,4,5],[],[0]),([166,131,0,1,3,4,5],[10],[0]),([168,131,0,1,3,4,5],[24],[0]),([170,131,0,1,3,4,5],[0],[0]),([172,131,0,1,3,4,5],[24],[0]),([176,131,0,1,3,4],[24,4],[0]),([177,131,0,1,3,4,5],[],[0]),([136,131,0,1,3,4],[24],[0,1]),([136,131,0,1,3,4,5],[24],[]),([70,131,0,1,3,4,5],[],[]),([72,131,0,1,3,4,5],[24],[0]),([80,131,0,1,3,4,5],[24],[0]),([88,131,0,1,3,4,5],[],[]),([96,131,0,1,3,4,5],[24],[0]),([99,131,0,1,3,4,5],[10,0,24],[0,1]),([106,131,0,1,3,4,5],[],[]),([110,131,0,1,3,4,5],[],[]),([111,131,0,1,3,4,5],[],[]),([136,131,41,0,1,3,4],[79],[0,1]),([66,131,0,1,4,5],[24,0],[0]),([66,131,0,1,3,4,5],[],[]),([67,131,0,1,4,5],[24,0],[0]),([67,131,0,1,3,4,5],[],[]),([68,131,0,1,3,4],[24,0],[0]),([69,131,0,1,3,4],[24,0],[0]),([176,131,0,1,2,3,4],[3],[0]),([136,131,0,1,2,3,4],[9,24],[]),([120,131,0,1,3,4,5],[10],[0]),([121,131,0,1,3,4,5],[10,0],[0]),([122,131,0,1,3,4],[24,4],[0]),([14,131,0,1,3,4],[9,24],[0,1]),([14,131,0,1,3,4,5],[10,9],[]),([136,41,0,1,2,3,4],[79,17,20,22,23],[0]),([66,131,0,1,2,4,5],[24,17],[0]),([67,131,0,1,2,4,5],[24,20],[0]),([68,131,0,1,2,3,4],[9,3,24],[0]),([69,131,0,1,2,3,4],[3,9,24],[0]),([14,131,41,0,1,3,4],[1],[0,1]),([131,0,1,3,4,5],[24,0],[0]),([66,182,0,1,4,5],[25],[]),([66,182,0,1,3,4,5],[],[]),([67,182,0,1,4,5],[26],[]),([67,182,0,1,3,4,5],[],[]),([68,182,0,1,3,4],[27],[]),([69,182,0,1,3,4],[24,28],[]),([119,66,0,1,2,4,5],[],[]),([13,66,0,1,2,4,5],[],[]),([122,66,0,1,2,4],[24,17],[]),([67,66,0,1,2,4,5],[],[]),([184,66,0,1,2,5],[10,0,24],[0]),([184,66,0,1,2,4,5],[],[]),([68,66,0,1,2,4],[24],[0]),([14,66,41,0,1,2,4],[17,21,25,80],[0]),([68,66,0,1,2,3,4],[],[]),([119,67,0,1,2,4,5],[],[]),([13,67,0,1,2,4,5],[],[]),([14,67,41,0,1,2,4],[20,17,26,81,45],[0]),([181,0,1,2,3,4],[9],[]),([119,68,0,1,2,3,4],[],[]),([181,41,0,1,2,3,4],[82,3,21,19],[0,1]),([185,0,1,2,3,4],[3],[]),([119,69,0,1,2,3,4],[],[]),([186,0,1,2,3,4,5],[10],[]),([187,0,1,2,3,4,5],[10],[]),([188,0,1,2,3,4,5],[10,9,3],[]),([73,41,0,1,2,3,4],[21,3,33,17,65,18],[0]),([189,0,1,2,3,4,5],[6,5,10,9,3],[]),([81,41,0,1,2,4,5],[43,5,42,8,21,20],[0]),([82,41,0,1,2,4,5],[65,6,44,43,45,17],[0]),([83,41,0,1,2,3,4],[19,65,3,46,17],[0]),([190,0,1,2,3,4,5],[10],[]),([191,0,1,2,3,4,5],[10],[]),([167,41,1,2,3,4,5],[6],[0]),([192,0,1,2,3,4,5],[10],[]),([171,41,0,2,3,4,5],[5,65,21],[0]),([193,0,1,2,3,4],[24,3],[]),([194,14,0,1,2,3,4],[9,1,17,21,22,19],[0]),([180,0,1,2,3,4],[24,9],[0]),([180,14,0,1,2,3,4],[9,1,24],[]),([180,41,0,1,2,3,4],[3],[0,1]),([180,0,1,2,3,4,5],[10,1,24],[]),([97,41,0,1,2,3,4],[18,61,6,8],[0]),([196,0,1,2,3,4,5],[5,10,1,9,3],[0]),([102,41,1,2,3,4,5],[43,64,5,65,21,20],[0]),([159,41,0,1,3,4,5],[43,5,65,21,20],[0]),([105,41,0,1,2,3,4],[21,43,3,68,65],[0]),([198,0,1,2,3,4,5],[10],[]),([49,0,1,2,3,4,5],[2],[]),([199,46,0,1,3,4,5],[],[0]),([48,46,0,1,3,4,5],[],[0]),([14,46,0,1,2,3,4],[],[]),([203,7,0,1,2,3,4],[],[]),([15,0,1,2,3,4,5],[2],[]),([9,8,1,2,3,4,5],[],[]),([119,8,0,1,3,4,5],[10],[]),([204,8,0,1,3,4,5],[],[0]),([122,8,0,1,2,3,4],[],[]),([14,8,0,1,2,3,4],[],[]),([207,7,0,1,2,3,5],[],[]),([208,7,0,1,2,3,5],[],[]),([209,7,0,1,2,3,4],[],[]),([211,7,0,1,2,3,4],[],[]),([45,7,0,2,3,4,5],[],[0]),([14,9,7,0,2,3,4],[],[0]),([137,7,0,2,3,4,5],[],[]),([6,119,1,2,3,4,5],[0,2],[]),([13,119,7,0,3,4,5],[10],[0]),([201,7,0,2,3,4,5],[1],[0]),([213,7,0,1,2,4,5],[],[]),([214,7,0,1,2,4,5],[],[]),([215,7,0,1,2,3,5],[],[]),([216,7,0,1,2,3,5],[],[]),([217,7,0,1,2,3,4],[],[]),([132,199,7,0,3,4,5],[],[0,1]),([219,7,0,2,3,4,5],[],[]),([220,7,0,1,2,3,4],[],[]),([13,204,7,0,3,4,5],[],[0]),([221,0,1,2,3,4,5],[10,9,3],[0]),([6,48,1,2,3,4,5],[1,2],[]),([132,48,7,0,3,4,5],[],[0]),([123,7,0,2,3,4,5],[],[]),([34,7,0,2,3,4,5],[],[]),([73,7,0,1,2,3,4],[],[]),([76,7,0,1,2,3,5],[],[]),([77,7,0,1,2,3,5],[],[]),([78,7,0,1,2,3,4],[],[]),([222,7,0,2,3,4,5],[],[]),([81,7,0,1,2,4,5],[],[]),([82,7,0,1,2,4,5],[],[]),([83,7,0,1,2,3,4],[],[]),([87,7,0,1,2,3,4],[],[]),([223,7,0,2,3,4,5],[],[]),([92,7,0,1,2,3,5],[24,3],[]),([93,7,0,1,2,3,5],[],[]),([224,13,0,2,3,4,5],[],[]),([224,7,0,2,3,4,5],[10],[]),([122,13,7,0,2,3,4],[],[]),([14,13,7,0,2,3,4],[1],[]),([224,0,1,2,3,4,5],[10,9,3],[]),([226,7,0,1,2,3,4],[],[]),([14,132,7,0,2,3,4],[1],[]),([228,7,0,1,2,3,5],[],[]),([229,7,0,1,2,3,5],[],[]),([230,7,0,1,2,3,4],[],[]),([234,7,0,1,2,3,4],[],[]),([235,0,1,2,3,4,5],[],[]),([236,7,1,2,3,4,5],[],[]),([167,7,1,2,3,4,5],[6],[]),([238,0,1,2,3,4,5],[],[]),([239,7,0,2,3,4,5],[],[]),([240,7,0,1,2,3,4],[],[]),([241,0,1,2,3,4,5],[9,3],[]),([243,0,1,2,3,4,5],[],[]),([244,7,0,2,3,4,5],[],[]),([245,7,0,1,2,3,5],[],[]),([246,7,0,1,2,3,5],[],[]),([247,7,0,1,2,3,4],[],[]),([249,0,1,2,3,4,5],[9,3],[]),([251,0,1,2,3,4,5],[],[]),([252,7,0,2,3,4,5],[],[]),([253,7,0,1,2,3,4],[],[]),([255,0,1,2,3,4,5],[],[]),([256,7,1,2,3,4,5],[],[]),([257,7,1,2,3,4,5],[7],[]),([259,0,1,2,3,4,5],[],[]),([260,7,0,2,3,4,5],[],[]),([261,7,0,1,2,4,5],[],[]),([262,7,0,1,2,4,5],[],[]),([263,7,0,1,2,3,4],[],[]),([6,122,0,1,2,3,4],[2],[]),([265,0,1,2,3,4,5],[],[]),([266,7,0,2,3,4,5],[],[]),([267,14,0,1,2,3,4],[],[]),([268,14,0,1,2,3,4],[],[]),([6,14,0,1,2,3,4],[2],[]),([41,14,0,1,2,3,4],[29,3],[]),([267,0,1,2,3,4,5],[1],[]),([97,7,0,1,2,3,4],[],[]),([269,0,1,2,3,4,5],[10,5,6],[]),([102,7,1,2,3,4,5],[5,43],[]),([103,7,1,2,3,4,5],[],[]),([270,7,0,2,3,4,5],[65],[]),([159,7,0,1,3,4,5],[5,43],[]),([271,7,0,1,3,4,5],[],[]),([105,7,0,1,2,3,4],[],[]),([273,0,1,2,3,4,5],[6],[]),([164,7,0,2,3,4,5],[],[]),([275,0,1,2,3,4,5],[],[]),([16,119,1,2,3,4,5],[10],[]),([17,119,0,1,2,3,4],[],[0,1]),([20,119,0,1,2,3,4],[],[]),([47,15,0,2,3,4,5],[],[0]),([131,0,1,2,3,4,5],[9,3,24,29],[]),([199,47,0,1,3,4,5],[1],[0]),([48,47,0,1,3,4,5],[1],[0]),([13,47,0,2,3,4,5],[1],[0]),([227,47,0,2,3,4,5],[5,65],[0]),([233,47,0,2,3,4,5],[8],[0]),([14,47,0,1,2,3,4],[3,1,17,21,22,19],[0]),([280,119,0,1,2,4,5],[],[]),([281,119,0,1,2,4,5],[],[]),([282,119,0,1,2,3,5],[],[]),([283,119,0,1,2,3,5],[],[]),([284,119,0,1,2,3,4],[],[]),([285,119,0,1,2,3,4],[],[]),([13,47,119,0,3,4,5],[1],[]),([49,119,1,2,3,4,5],[10],[]),([137,46,0,2,3,4,5],[],[0]),([227,137,0,2,3,4,5],[5],[0]),([286,137,0,2,3,4,5],[],[]),([287,137,0,2,3,4,5],[],[]),([233,137,0,2,3,4,5],[8],[0]),([288,137,0,2,3,4,5],[],[0]),([290,137,0,2,3,4,5],[9],[]),([13,137,119,0,3,4,5],[1],[]),([278,119,0,1,3,4,5],[1,10],[0]),([167,119,1,2,3,4,5],[10],[]),([292,119,0,1,3,4,5],[10],[]),([293,291,0,1,2,4,5],[],[0]),([296,119,1,2,3,4,5],[10],[]),([297,119,0,2,3,4,5],[],[]),([298,119,0,2,3,4,5],[],[]),([299,119,0,1,3,4,5],[10],[]),([300,119,0,1,2,3,4],[],[]),([301,119,0,1,2,3,4],[],[]),([302,295,0,1,2,4,5],[],[0]),([303,119,0,1,2,3,5],[],[]),([304,119,0,1,2,3,5],[],[]),([305,119,0,1,2,3,4],[24],[]),([306,119,0,1,2,3,4],[],[]),([308,119,1,2,3,4,5],[10],[]),([309,119,0,2,3,4,5],[],[]),([310,119,0,2,3,4,5],[],[]),([311,119,0,1,3,4,5],[10],[]),([312,119,0,1,2,4,5],[],[]),([313,119,0,1,2,4,5],[],[]),([314,119,0,1,2,3,4],[],[]),([315,119,0,1,2,3,4],[],[]),([316,307,0,1,2,3,5],[],[0]),([318,119,0,1,2,3,4],[],[]),([319,119,0,1,2,3,4],[],[]),([257,119,1,2,3,4,5],[10],[]),([321,119,0,1,3,4,5],[10],[]),([322,320,0,1,2,3,5],[],[0]),([324,119,1,2,3,4,5],[10],[]),([325,119,0,2,3,4,5],[9],[0]),([327,119,0,2,3,4,5],[],[]),([328,119,0,1,3,4,5],[10],[]),([326,323,0,1,2,3,4],[],[0]),([331,119,1,2,3,4,5],[10],[]),([332,330,0,1,2,3,4],[],[0]),([333,0,1,2,3,4,5],[3,9],[]),([73,119,0,1,2,3,4],[33],[]),([74,119,0,1,2,3,4],[],[]),([334,0,1,2,3,4,5],[],[]),([76,119,0,1,2,3,5],[],[]),([77,119,0,1,2,3,5],[],[]),([78,119,0,1,2,3,4],[24],[]),([79,119,0,1,2,3,4],[],[]),([81,119,0,1,2,4,5],[42],[]),([82,119,0,1,2,4,5],[],[]),([83,119,0,1,2,3,4],[46],[]),([84,119,0,1,2,3,4],[],[]),([335,0,1,2,3,4,5],[],[]),([86,119,0,1,2,3,4],[],[]),([87,119,0,1,2,3,4],[],[]),([336,0,1,2,3,4,5],[9,3],[]),([337,0,1,2,3,4,5],[1],[]),([92,119,0,1,2,3,5],[24,3],[]),([93,119,0,1,2,3,5],[],[]),([338,0,1,2,3,4,5],[1],[]),([339,0,1,2,3,4,5],[0],[]),([340,0,1,2,3,4,5],[5],[]),([228,119,0,1,2,3,5],[],[0]),([229,119,0,1,2,3,5],[],[]),([230,119,0,1,2,3,4],[],[0]),([342,119,0,1,2,3,4],[],[]),([344,0,1,2,3,4,5],[],[]),([345,0,1,2,3,4,5],[],[]),([346,119,1,2,3,4,5],[0],[]),([347,119,1,2,3,4,5],[],[]),([348,119,0,1,3,4,5],[10],[]),([349,119,0,1,2,3,4],[],[]),([350,119,0,1,2,3,4],[],[]),([351,0,1,2,3,4,5],[0,8,7,9,3],[]),([352,0,1,2,3,4,5],[],[]),([353,0,1,2,3,4,5],[],[]),([354,0,1,2,3,4,5],[0,3,9],[]),([355,119,1,2,3,4,5],[],[]),([356,119,1,2,3,4,5],[0],[]),([357,119,0,1,3,4,5],[10],[]),([358,0,1,2,3,4,5],[0,9,3],[]),([359,0,1,2,3,4,5],[],[]),([360,0,1,2,3,4,5],[0,3,9],[]),([361,0,1,2,3,4,5],[],[]),([362,119,1,2,3,4,5],[0],[]),([363,119,1,2,3,4,5],[],[]),([364,119,0,1,3,4,5],[10],[]),([365,0,1,2,3,4,5],[0],[]),([366,0,1,2,3,4,5],[8],[]),([234,119,0,1,2,3,4],[],[0]),([367,119,0,1,2,3,4],[],[]),([369,0,1,2,3,4,5],[],[]),([370,0,1,2,3,4,5],[],[]),([371,119,1,2,3,4,5],[],[]),([372,119,1,2,3,4,5],[0],[]),([373,119,0,1,3,4,5],[10],[]),([374,119,0,1,2,4,5],[],[]),([375,119,0,1,2,4,5],[],[]),([376,119,0,1,2,3,4],[],[]),([377,119,0,1,2,3,4],[],[]),([379,0,1,2,3,4,5],[0],[]),([380,0,1,2,3,4,5],[],[]),([381,0,1,2,3,4,5],[0,3],[]),([382,0,1,2,3,4,5],[],[]),([383,119,1,2,3,4,5],[0],[]),([384,119,1,2,3,4,5],[],[]),([385,119,0,1,3,4,5],[10],[]),([289,119,0,1,2,4,5],[0,3,4],[0]),([386,119,0,1,2,4,5],[],[]),([388,0,1,2,3,4,5],[],[]),([389,0,1,2,3,4,5],[9],[]),([390,119,1,2,3,4,5],[],[]),([391,119,1,2,3,4,5],[0],[]),([392,119,0,1,3,4,5],[10],[]),([97,119,0,1,2,3,4],[],[]),([98,119,0,1,2,3,4],[],[]),([393,0,1,2,3,4,5],[5],[]),([394,0,1,2,3,4,5],[10,1,6],[]),([102,119,1,2,3,4,5],[1,43],[]),([103,119,1,2,3,4,5],[],[]),([270,119,0,2,3,4,5],[65,7],[]),([395,119,0,2,3,4,5],[],[]),([159,119,0,1,3,4,5],[10,43],[]),([104,119,0,1,2,3,4],[],[]),([105,119,0,1,2,3,4],[],[]),([108,119,0,1,2,3,5],[17,9],[]),([109,119,0,1,2,3,5],[],[]),([396,0,1,2,3,4,5],[],[]),([397,0,1,2,3,4,5],[6],[]),([398,119,0,1,3,4,5],[10,3],[]),([400,119,0,1,2,4,5],[9,17],[]),([401,119,0,1,2,4,5],[],[]),([402,0,1,2,3,4,5],[0,8],[0]),([404,0,1,2,3,4,5],[],[]),([132,406,48,0,3,4,5],[],[0]),([407,278,0,1,2,3,4],[9],[1]),([408,278,0,1,2,3,4],[3],[1]),([132,278,0,1,3,4,5],[],[1]),([407,48,0,1,2,3,4],[],[]),([132,278,48,0,3,4,5],[85],[]),([410,48,0,1,2,3,4],[],[]),([414,48,0,1,2,4,5],[],[]),([415,48,0,1,2,4,5],[],[]),([416,48,0,1,2,3,4],[],[0]),([418,0,1,2,3,4,5],[10,9,3],[]),([419,0,1,2,3,4,5],[10],[]),([73,48,0,1,2,3,4],[],[]),([420,0,1,2,3,4,5],[10],[]),([81,48,0,1,2,4,5],[],[]),([82,48,0,1,2,4,5],[],[]),([83,48,0,1,2,3,4],[],[0]),([421,0,1,2,3,4,5],[6,5,10,9,3],[]),([422,0,1,2,3,4,5],[],[]),([423,48,0,1,3,4,5],[6],[]),([228,48,0,1,2,3,5],[],[]),([229,48,0,1,2,3,5],[],[]),([230,48,0,1,2,3,4],[],[]),([424,0,1,2,3,4,5],[],[]),([346,48,1,2,3,4,5],[],[]),([350,48,0,1,2,3,4],[],[]),([425,0,1,2,3,4,5],[],[]),([426,48,0,1,3,4,5],[5],[]),([427,0,1,2,3,4,5],[9,3],[]),([356,48,1,2,3,4,5],[],[]),([428,0,1,2,3,4,5],[],[]),([429,48,0,1,3,4,5],[8],[]),([430,0,1,2,3,4,5],[3,9],[]),([362,48,1,2,3,4,5],[],[]),([431,0,1,2,3,4,5],[],[]),([432,48,0,1,3,4,5],[7],[]),([234,48,0,1,2,3,4],[],[]),([433,0,1,2,3,4,5],[],[]),([372,48,1,2,3,4,5],[],[]),([374,48,0,1,2,4,5],[],[]),([375,48,0,1,2,4,5],[],[]),([376,48,0,1,2,3,4],[],[0]),([435,0,1,2,3,4,5],[3],[]),([383,48,1,2,3,4,5],[],[]),([289,48,0,1,2,4,5],[4,3],[]),([386,48,0,1,2,4,5],[],[]),([436,48,0,1,3,4,5],[3],[]),([97,48,0,1,2,3,4],[],[]),([437,0,1,2,3,4,5],[5],[]),([102,48,1,2,3,4,5],[43],[]),([270,48,0,2,3,4,5],[7,65],[]),([395,48,0,2,3,4,5],[],[]),([159,48,0,1,3,4,5],[5,7,65],[]),([105,48,0,1,2,3,4],[],[]),([438,0,1,2,3,4,5],[],[]),([439,0,1,2,3,4,5],[8],[]),([440,48,0,1,3,4,5],[7,3],[]),([441,0,1,2,3,4,5],[9,3],[]),([442,0,1,2,3,4,5],[],[]),([121,123,0,1,2,4,5],[],[]),([122,123,0,1,2,3,4],[],[]),([443,0,1,2,3,4,5],[6,3,9],[]),([231,292,0,1,2,4,5],[],[]),([444,0,1,2,4,5],[17,24],[]),([445,70,0,1,2,4,5],[],[]),([446,70,0,1,2,4,5],[24],[]),([426,70,0,1,2,4,5],[21],[]),([171,70,0,1,2,4,5],[],[]),([447,0,1,2,3,4,5],[9,3],[]),([449,0,1,2,3,4,5],[],[]),([450,0,1,2,3,4,5],[],[]),([451,0,1,2,3,4,5],[0],[]),([452,0,1,2,3,4,5],[5],[]),([453,34,0,2,3,4,5],[5,65],[0]),([225,34,0,2,3,4,5],[5],[]),([120,34,0,1,2,4,5],[],[]),([455,0,1,2,3,4,5],[5,3,9],[]),([227,299,0,1,2,4,5],[4],[]),([227,74,0,1,2,4],[17,4,81,5],[]),([456,72,0,1,2,4,5],[],[]),([457,72,0,1,2,4,5],[],[]),([423,72,0,1,2,4,5],[],[]),([458,72,0,1,2,4,5],[],[]),([460,0,1,2,3,4,5],[],[]),([461,0,1,2,3,4,5],[],[0]),([122,456,0,1,2,3,4],[1],[0]),([462,0,1,2,3,4,5],[3,9],[]),([463,457,0,1,2,3,4],[3,17],[]),([122,77,0,1,2,3],[17,24,22],[]),([464,0,1,2,3,4],[22,3,24,38],[1]),([465,0,1,2,3,4],[3,21,17],[]),([466,0,1,2,3,4,5],[0,4],[]),([467,0,1,2,3,4,5],[8],[]),([254,222,0,1,2,3,5],[],[]),([122,222,0,1,2,3,4],[],[]),([468,0,1,2,3,4,5],[8,3,9],[]),([469,311,0,1,2,3,4],[3,22],[]),([122,82,0,1,2,4],[17],[]),([417,0,1,2,3,4],[90,17,3],[0,1]),([470,0,1,2,3,5],[24,22],[]),([471,80,0,1,2,3,5],[],[]),([472,80,0,1,2,3,5],[24],[]),([86,80,0,1,2,3],[22,24,80],[]),([473,80,0,1,2,3,5],[],[]),([474,0,1,2,3,4],[22,3,19,24],[]),([475,0,1,2,3,4,5],[],[]),([477,0,1,2,3,4,5],[],[]),([478,0,1,2,3,4,5],[3,9],[]),([479,0,1,2,3,4,5],[9,3],[]),([480,0,1,2,3,4,5],[],[]),([248,223,0,1,2,3,5],[],[]),([481,0,1,2,3,4,5],[7,3,9],[]),([482,88,0,1,2,3,5],[24],[]),([483,88,0,1,2,3,5],[],[]),([484,88,0,1,2,3,5],[24],[]),([486,0,1,2,3,4,5],[],[]),([487,0,1,2,3,4,5],[9,3],[]),([488,482,0,1,2,3,4],[3],[]),([122,482,0,1,2,3,4],[9],[0]),([490,0,1,2,3,4,5],[],[]),([491,0,1,2,3,4,5],[0,9],[0]),([91,147,0,1,2,3,4],[17],[0]),([14,147,0,1,2,3,4],[17,21],[0]),([14,495,0,1,2,3,4],[],[]),([496,0,1,2,3,4,5],[9,1],[]),([91,328,0,1,2,3,4],[],[0]),([290,328,0,1,2,3,4],[4],[]),([499,0,1,2,3,4],[24],[0]),([492,90,0,1,2,3,4],[],[0]),([498,90,0,1,2,3,4],[],[0]),([92,90,0,1,2,3],[22,24,17],[0]),([500,0,1,2,3,4],[4],[0]),([494,90,0,1,2,3,4],[],[0]),([502,0,1,2,3,4,5],[3],[0]),([387,492,0,1,2,3,4],[3],[]),([122,492,0,1,2,3,4],[],[0]),([505,0,1,2,3,4,5],[],[]),([506,0,1,2,3,4,5],[1],[]),([387,498,0,1,2,3,4],[],[1,0]),([387,92,0,1,2,3],[22,24,17],[0]),([122,92,0,1,2,3],[22,24,17],[0]),([392,91,0,1,2,3,4],[],[1,0]),([507,91,0,1,2,3,4],[17],[0]),([509,0,1,2,3,4,5],[3,24],[]),([511,0,1,2,3,4,5],[],[]),([513,0,1,2,3,4,5],[3,1],[]),([514,94,0,1,2,3,4],[24],[]),([515,94,0,1,2,3,4],[24],[]),([516,94,0,1,2,3,4],[24],[]),([518,0,1,2,3,4,5],[],[]),([14,517,0,1,2,3,4],[],[]),([14,514,0,1,2,3,4],[4],[]),([519,0,1,2,3,4,5],[1],[]),([331,95,0,1,2,3,4],[1],[]),([520,0,1,2,3,4,5],[10,1,3,9],[]),([521,0,1,2,3,4,5],[6],[]),([522,167,0,1,2,3,4],[3],[]),([48,167,1,2,3,4,5],[],[]),([122,167,0,1,2,3,4],[9],[0]),([525,0,1,2,3,4,5],[1],[]),([526,0,1,2,3,4,5],[],[]),([528,0,1,2,3,4,5],[1],[]),([529,0,1,2,3,4,5],[],[]),([48,296,1,2,3,4,5],[],[]),([531,0,1,2,3,4,5],[0,1,3,9],[]),([532,0,1,2,3,4,5],[5],[]),([132,171,0,2,3,4,5],[],[]),([534,122,0,1,2,3,4],[9,1],[0]),([535,122,0,1,2,3],[22,24,45],[0]),([507,533,0,1,2,3,4],[24],[0,1]),([516,324,0,1,2,3,4],[24],[]),([14,324,0,1,2,3,4],[1,3],[]),([119,324,122,1,2,3,4],[1],[]),([534,0,1,2,3,4,5],[10,1,3],[]),([331,538,0,1,2,3,4],[1],[]),([539,14,0,1,2,3,4],[1,4],[0]),([540,14,0,1,2,3,4],[],[]),([541,538,0,1,2,3,4],[],[0]),([542,14,0,1,2,3,4],[1,17,21],[0]),([543,14,0,1,2,3,4],[],[]),([328,14,0,1,2,3,4],[9],[]),([494,331,0,1,2,3,4],[],[0,1]),([122,331,0,1,2,3,4],[1,9],[]),([119,331,14,1,2,3,4],[1],[]),([48,331,14,1,2,3,4],[],[]),([539,0,1,2,3,4,5],[1,9],[]),([543,0,1,2,3,4,5],[],[]),([48,331,1,2,3,4,5],[],[]),([544,0,1,2,3,4],[18],[]),([156,102,1,2,3,4,5],[43,64,5,65,20,21],[0]),([545,102,1,2,3,4,5],[43,64,5,65,21,20],[0]),([547,102,1,2,3,4,5],[5,43],[]),([548,102,1,2,3,4,5],[43,5],[]),([393,102,1,2,3,4,5],[5,43],[]),([549,102,1,2,3,4,5],[43,5],[]),([548,0,1,2,3,4,5],[5],[]),([549,0,1,2,3,4,5],[5],[]),([550,103,1,2,3,4,5],[],[]),([551,103,1,2,3,4,5],[66,20,24],[0]),([553,103,1,2,3,4,5],[],[]),([551,0,1,2,3,4,5],[10,1,3,9],[0]),([553,0,1,2,3,4,5],[10],[]),([393,159,0,1,3,4,5],[5,43],[]),([554,159,0,1,3,4,5],[43,5,65,21,20],[0]),([557,159,0,1,3,4,5],[7,65],[]),([558,159,0,1,3,4,5],[20,21],[]),([558,0,1,2,3,4,5],[5,3,9],[]),([560,0,1,2,3,4,5],[],[]),([561,0,1,2,3,4,5],[],[]),([563,0,1,2,3,4,5],[1,9],[0]),([565,0,1,2,3,4,5],[3],[]),([566,0,1,2,3,4,5],[],[]),([567,0,1,2,3,4,5],[5,3],[]),([568,0,1,2,3,4,5],[3,9],[]),([569,0,1,2,3,4,5],[0],[]),([570,0,1,2,3,4,5],[3,1],[]),([571,0,1,2,3,4,5],[5,1],[])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_6 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_5 6 nodes_28_6 = true := by decide +kernel
def bk_28_6 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_6
set_option maxRecDepth 500000 in
lemma bk_28_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 6 xs.toFinset) bk_28_6 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_5_ok chk_28_6
def nodes_28_7 : List NodeSpec := [([7,6,1,2,3,4,5],[0,4,1,2],[0]),([7,0,1,2,3,4,5],[0,1,5,6,7,8,3,9,10,4],[0]),([7,6,0,1,2,3,4,5],[10,4],[0]),([15,0,1,2,3,4,5],[2,9,3,6,5,8,7],[0,1]),([15,6,0,1,2,3,4,5],[1,2],[0,1]),([10,6,0,1,3,4,5],[2],[0,1]),([12,0,1,3,4,5],[2],[0,1]),([12,6,0,1,3,4,5],[2,1],[0,1]),([12,0,1,2,3,4,5],[2,0,10,9,3,6,5,8,7],[0,1]),([12,6,0,1,2,3,4,5],[2,1,0,10],[0,1]),([24,6,0,1,2,3,4,5],[5,2,6,17],[0]),([31,6,0,1,2,3,4,5],[6,5,20,21],[0]),([32,6,0,1,2,3,4,5],[6,2,5,20,21],[0]),([37,6,0,1,2,3,4,5],[5,6,17],[0]),([38,6,0,1,2,3,4,5],[3,2,9],[0,1]),([11,0,1,2,3,4],[3,17,22,13],[0,1]),([11,6,0,1,2,3,4],[13,17,20,22,23,9],[0,1]),([11,6,0,1,2,3,4,5],[9,3],[0]),([43,6,0,1,2,3,4,5],[9,4,24,2,3],[0]),([21,0,1,2,3,4],[9,21,24,4,14,19],[0,1]),([21,6,0,1,2,3,4],[4,24,14,21,19,3],[0,1]),([21,6,0,1,2,3,4,5],[3,9],[0]),([41,6,0,2,3,4,5],[10,24,0],[0]),([41,6,0,1,2,3,4,5],[24,2,29,0],[0,1]),([119,6,1,2,3,4,5],[2,1,0],[0,1]),([119,6,0,1,2,3,4,5],[2,0],[0,1]),([48,6,1,2,3,4,5],[2,10,0],[0]),([48,6,0,1,2,3,4,5],[10,1,24],[0,1]),([70,6,0,1,2,3,4,5],[6,5,30,17,21],[0]),([71,6,0,1,2,3,4,5],[31,17,24],[0]),([72,6,0,1,2,3,4,5],[5,6,35,17,21],[0]),([75,6,0,1,2,3,4,5],[40,17,24],[0]),([80,6,0,1,2,3,4,5],[8,7,48,22,19],[0,1]),([85,6,0,1,2,3,4,5],[51,22,24],[0]),([88,6,0,1,2,3,4,5],[7,8,52,22,19],[0,1]),([89,6,0,1,2,3,4,5],[53,22,24],[0]),([90,6,0,1,2,3,4,5],[9,3,55],[0,1]),([91,6,0,1,2,3,4,5],[4,58,3,9,10],[0]),([94,6,0,1,2,3,4,5],[3,9,24,59],[0]),([95,6,0,1,2,3,4,5],[60,3,9],[0]),([120,6,0,1,2,3,4,5],[6,1,5,17,21],[0]),([121,6,0,1,2,3,4,5],[5,1,6,17,21],[0]),([122,6,0,1,2,3,4],[2,4,24,9,17,21,22,19],[0]),([122,6,0,1,2,3,4,5],[9,3,1],[0]),([14,6,0,1,2,3,4],[2,3,17,21,22,19],[0,1]),([14,6,0,1,2,3,4,5],[3,9,1],[0]),([96,6,0,1,2,3,4,5],[6,18,63,17,21],[0]),([99,6,0,1,2,3,4,5],[5,2,69,6,7,8,17,21],[0,1]),([106,6,0,1,2,3,4,5],[6,65,70,17,21],[0]),([107,6,0,1,2,3,4,5],[20,6,73,9],[0]),([110,6,0,1,2,3,4,5],[5,76,3,9],[0]),([111,6,0,1,2,3,4,5],[21,6,77,3],[0]),([112,6,0,1,2,3,4,5],[17,5,78,9],[0]),([9,41,1,2,3,4,5],[10,0,1,24],[0]),([131,0,1,3,4,5],[10,0,24,29,4],[0,1]),([131,41,0,1,3,4,5],[24,29,0,1],[0,1]),([131,0,1,2,3,4,5],[29,10,1,0,9,3,6,5,8,7,24],[0,1]),([131,41,0,1,2,3,4,5],[24,1,29],[0,1]),([182,41,0,1,3,4,5],[10,29,0,24],[0,1]),([183,0,1,2,3,4,5],[10,29,0,5,6,7,8,3,9],[0]),([66,0,1,2,4,5],[6,43,10,0,25,24,17,4],[0]),([66,41,0,1,2,4,5],[10,24,0,43,5,25,17],[0]),([66,41,0,1,2,3,4,5],[10,5,43,17],[0,1]),([67,0,1,2,4,5],[5,65,10,0,26,24,21,4,81],[0]),([67,41,0,1,2,4,5],[10,45,0,65,81,6,26,24],[0]),([67,41,0,1,2,3,4,5],[10,6,65,18,21,20],[0]),([68,0,1,2,3,4],[9,21,10,0,27,19],[0,1]),([68,41,0,1,2,3,4],[24,0,21,19,3,27],[0,1]),([69,0,1,2,3,4],[3,17,10,0,28,22],[0,1]),([69,41,0,1,2,3,4],[24,81,0,17,80,9,28],[0]),([119,41,0,1,2,3,4,5],[1],[0,1]),([70,41,0,1,2,3,4,5],[30,6,5,65,43,21,17],[0]),([72,41,0,1,2,3,4,5],[24,35,6,5,65,43,21,17],[0]),([80,41,0,1,2,3,4,5],[43,65,24,48,19,22],[0]),([88,41,0,1,2,3,4,5],[43,65,52,19,22],[0]),([120,41,0,1,2,3,4,5],[6,10,1,5,65,43,21,17],[0]),([121,41,0,1,2,3,4,5],[5,10,0,1,6,65,43,21,17],[0]),([122,41,0,1,2,3,4],[24,29,9,4,21,19,17,22],[0,1]),([14,41,0,1,2,3,4],[29,81,3,17,24,21,19,80],[0,1]),([14,41,0,1,2,3,4,5],[3,21,10,1,17,22,19,24],[0]),([96,41,0,1,2,3,4,5],[6,18,10,24,63,8,21,17],[0]),([99,41,0,1,2,3,4,5],[10,5,0,29,24,69,6,8,7,21,17],[0,1]),([106,41,0,1,2,3,4,5],[6,65,10,70,7,21,17],[0]),([110,41,0,1,2,3,4,5],[10,5,76,6,65,43,9,3],[0]),([111,41,0,1,2,3,4,5],[6,21,10,77,65,43,3],[0]),([6,0,1,2,3,4,5],[2,0,10,9,3,6,5,8,7],[0]),([41,0,1,2,3,4,5],[10,29,0,6,5,8,7,9,3],[0]),([46,0,1,2,3,4,5],[0,5,6,7,8,3,9,4],[0]),([202,7,0,1,2,3,4,5],[0,4],[0]),([8,0,1,2,3,4,5],[0,10,1,6,5,8,7,9,3],[0]),([8,7,0,1,2,3,4,5],[0,1,10],[0]),([205,7,0,1,2,3,4,5],[0,6],[]),([206,7,0,1,2,3,4,5],[4,5],[0]),([210,7,0,1,2,3,4,5],[4,8],[0]),([212,7,0,1,2,3,4,5],[0,7],[]),([9,7,0,2,3,4,5],[10,24],[0,1]),([9,7,0,1,2,3,4,5],[10],[0]),([119,7,0,1,2,3,4,5],[0,1],[0]),([199,7,0,1,2,3,4,5],[0,4,1],[0]),([204,7,0,1,2,3,4,5],[0,1,4],[0]),([48,7,0,1,2,3,4,5],[10,1],[0]),([70,7,0,1,2,3,4,5],[0,5,6],[0]),([71,7,0,1,2,3,4,5],[],[0]),([72,7,0,1,2,3,4,5],[0,6,5,4],[0]),([75,7,0,1,2,3,4,5],[4],[0]),([80,7,0,1,2,3,4,5],[0,7,8,4],[0]),([85,7,0,1,2,3,4,5],[4],[0]),([88,7,0,1,2,3,4,5],[0,8,7],[0]),([89,7,0,1,2,3,4,5],[],[0]),([91,7,0,1,2,3,4,5],[9,3],[0]),([94,7,0,1,2,3,4,5],[0,9,3,24],[]),([13,7,0,2,3,4,5],[0,10,1],[0,1]),([13,7,0,1,2,3,4,5],[0],[0]),([225,7,0,1,2,3,4,5],[4],[1,0]),([132,7,0,2,3,4,5],[0,1,10,4],[0,1]),([227,7,0,1,2,3,4,5],[4],[1,0]),([231,7,0,1,2,3,4,5],[0],[1]),([232,7,0,1,2,3,4,5],[0],[1]),([233,7,0,1,2,3,4,5],[4],[1,0]),([120,7,0,1,2,3,4,5],[0,6,5],[0]),([237,7,0,1,2,3,4,5],[0,1,4],[0]),([121,7,0,1,2,3,4,5],[0,5,6],[0]),([242,7,0,1,2,3,4,5],[0,1,4],[0]),([248,7,0,1,2,3,4,5],[0,8,7],[0]),([250,7,0,1,2,3,4,5],[0,1,4],[0]),([254,7,0,1,2,3,4,5],[0,7,8],[0]),([258,7,0,1,2,3,4,5],[0,1,4],[0]),([122,7,0,1,2,3,4],[4,9,1,21,17,19,22,24],[0]),([264,7,0,1,2,3,4,5],[0,1],[0]),([14,7,0,1,2,3,4],[3,4,1,17,21,22,19],[0,1]),([14,7,0,1,2,3,4,5],[3,0,9,4],[0]),([96,7,0,1,2,3,4,5],[0,18,6,4],[0]),([99,7,0,1,2,3,4,5],[0,5,4,6,8,7],[0]),([106,7,0,1,2,3,4,5],[0,65,6],[]),([272,7,0,1,2,3,4,5],[0,43,5,8],[]),([110,7,0,1,2,3,4,5],[0,5,9,3],[0]),([111,7,0,1,2,3,4,5],[0,21,6,3],[]),([274,7,0,1,2,3,4,5],[0,7,3,9],[0]),([276,7,0,1,2,3,4,5],[0,19,8,3],[]),([15,119,0,1,2,3,4,5],[0],[0,1]),([47,0,1,2,3,4,5],[0,1,6,5,8,7,9,3,4,10],[0]),([47,119,0,1,2,3,4,5],[1,0],[1,0]),([46,119,0,1,2,3,4,5],[0],[0]),([137,0,1,2,3,4,5],[83,1,10,6,5,8,7,9,3],[1,0]),([137,119,0,1,2,3,4,5],[1,0,83,10],[1,0]),([48,119,0,1,3,4,5],[1,10],[0]),([291,119,0,1,2,3,4,5],[5,6],[0]),([293,119,0,1,2,3,4,5],[6,5],[0]),([295,119,0,1,2,3,4,5],[6,5],[0]),([302,119,0,1,2,3,4,5],[5,6],[0]),([307,119,0,1,2,3,4,5],[7,8],[0]),([316,119,0,1,2,3,4,5],[8,7],[0]),([320,119,0,1,2,3,4,5],[8,7],[0]),([322,119,0,1,2,3,4,5],[7,8],[0]),([323,119,0,1,2,3,4,5],[3,9],[0]),([326,119,0,1,2,3,4,5],[9,3],[0]),([330,119,0,1,2,3,4,5],[9,24,3],[0]),([332,119,0,1,2,3,4,5],[3,9],[0]),([70,119,0,1,2,3,4,5],[6,1,5],[0]),([71,119,0,1,2,3,4,5],[10],[0]),([72,119,0,1,2,3,4,5],[5,1,6,35],[0]),([75,119,0,1,2,3,4,5],[],[0]),([80,119,0,1,2,3,4,5],[8,1,7,48],[0]),([85,119,0,1,2,3,4,5],[],[0]),([88,119,0,1,2,3,4,5],[7,1,8],[0]),([89,119,0,1,2,3,4,5],[10],[0]),([90,119,0,1,2,3,4,5],[9,1,3],[0]),([91,119,0,1,2,3,4,5],[9,3,10],[0]),([94,119,0,1,2,3,4,5],[3,1,9,24],[]),([95,119,0,1,2,3,4,5],[9,3],[0]),([13,119,0,1,3,4,5],[1,10,0],[0,1]),([227,119,0,1,2,3,4,5],[6,5],[0]),([343,119,0,1,2,3,4,5],[0,1],[0]),([231,119,0,1,2,3,4,5],[5,6],[0]),([286,119,0,1,2,3,4,5],[0,1],[0]),([232,119,0,1,2,3,4,5],[8,7],[0]),([287,119,0,1,2,3,4,5],[0,1],[0]),([233,119,0,1,2,3,4,5],[7,8],[0]),([368,119,0,1,2,3,4,5],[0,1],[0]),([378,119,0,1,2,3,4,5],[9,3],[0]),([288,119,0,1,2,3,4,5],[0,1,3,9],[0]),([290,119,0,1,2,3,4,5],[4,3],[0]),([387,119,0,1,2,3,4,5],[0,1,3,9],[0]),([96,119,0,1,2,3,4,5],[6,18],[0]),([99,119,0,1,2,3,4,5],[5,1,6,8,7],[0]),([106,119,0,1,2,3,4,5],[6,65],[]),([272,119,0,1,2,3,4,5],[43,5,8],[]),([107,119,0,1,2,3,4,5],[20,6,9],[0]),([110,119,0,1,2,3,4,5],[5,1,9,3],[0]),([111,119,0,1,2,3,4,5],[21,6,3],[]),([112,119,0,1,2,3,4,5],[17,5,9],[]),([399,119,0,1,2,3,4,5],[23,8,9],[0]),([274,119,0,1,2,3,4,5],[7,3,9],[0]),([276,119,0,1,2,3,4,5],[19,8,3],[]),([405,119,0,1,2,3,4,5],[22,7,9],[]),([406,0,1,2,3,4,5],[0,84,1,6,5,8,7,9,3,10],[0]),([406,48,0,1,2,3,4,5],[10,1],[1,0]),([278,0,1,2,3,4,5],[85,10,9,3,6,5,8,7,0],[0,1]),([278,48,0,1,2,3,4,5],[24,85,0],[0]),([409,48,0,1,2,3,4,5],[24,6],[0]),([411,48,0,1,2,3,4,5],[10,5],[]),([412,48,0,1,2,3,4,5],[10,8],[]),([413,48,0,1,2,3,4,5],[24,7],[0]),([70,48,0,1,2,3,4,5],[10],[0]),([72,48,0,1,2,3,4,5],[24],[0]),([80,48,0,1,2,3,4,5],[24],[0]),([88,48,0,1,2,3,4,5],[10],[0]),([132,48,0,1,3,4,5],[1],[0,1]),([227,48,0,1,2,3,4,5],[10,6,1,24,5],[0]),([343,48,0,1,2,3,4,5],[10,0,24],[0]),([231,48,0,1,2,3,4,5],[10,5,1,6],[0]),([286,48,0,1,2,3,4,5],[10,0],[0]),([232,48,0,1,2,3,4,5],[10,8,1,7],[0]),([287,48,0,1,2,3,4,5],[10,0],[0]),([233,48,0,1,2,3,4,5],[10,7,1,24,8],[0]),([368,48,0,1,2,3,4,5],[10,0,24],[0]),([288,48,0,1,2,3,4,5],[10,0,9,3],[0]),([290,48,0,1,2,3,4,5],[10,4,3,1],[0]),([96,48,0,1,2,3,4,5],[10,18,6,24],[0]),([99,48,0,1,2,3,4,5],[10,5,1,24,6,7,8],[0]),([106,48,0,1,2,3,4,5],[10,65,6],[]),([272,48,0,1,2,3,4,5],[10,43,5,8],[]),([110,48,0,1,2,3,4,5],[10,5,3,9],[0]),([111,48,0,1,2,3,4,5],[10,21,6,3],[]),([274,48,0,1,2,3,4,5],[10,7,1,9,3],[0]),([276,48,0,1,2,3,4,5],[10,19,8,3],[]),([139,0,1,2,3,4,5],[0,5,10,6,9,3,1,8,7,4,17],[0]),([123,0,1,2,3,4,5],[6,5,10,1,8,7,9,3,17],[1,0]),([292,0,1,2,3,4,5],[6,5,86,10,0,8,7,9,3],[1,0]),([71,70,0,1,2,4,5],[10,6,65,24,17],[0]),([231,70,0,1,2,4,5],[5,6,65,10,0,4,21,17],[0]),([121,70,0,1,2,4,5],[5,6,65,10,1,21,17],[0]),([122,70,0,1,2,3,4],[21,17,9,45,4,1,30,19,22],[0]),([445,0,1,2,3,4,5],[81,10,5,9,3,0,1,8,7,21,6],[0,1]),([448,0,1,2,3,4,5],[0,5,10,1,7,8,3,9,65,24,4,81],[0,1]),([446,0,1,2,3,4,5],[10,5,31,1,0,8,7,9,3,65,21],[1,0]),([141,0,1,2,3,4,5],[0,6,10,5,1,8,7,9,3,32,65,4,81],[0]),([34,0,1,2,3,4,5],[5,6,10,1,8,7,9,3,65,21,81],[1,0]),([299,0,1,2,3,4,5],[5,6,21,81,10,9,0,8,7,87,3],[1,0]),([73,0,1,2,3,4],[3,21,65,33],[0,1]),([74,0,1,2,3,4],[81,9,24,4,34],[0,1]),([75,72,0,1,2,4,5],[10,5,65,24,17],[0]),([227,72,0,1,2,4,5],[6,5,65,10,0,4,21,17],[0]),([120,72,0,1,2,4,5],[5,6,65,10,1,21,17],[0]),([459,0,1,2,3,4,5],[0,10,6,1,8,7,9,3,4,17],[0,1]),([456,0,1,2,3,4,5],[6,10,0,1,8,7,9,3,17,43],[0,1]),([457,0,1,2,3,4,5],[10,6,1,9,3,0,8,7,17,40,43],[1,0]),([76,0,1,2,3,5],[7,6,10,36,24,17,19],[0,1]),([77,0,1,2,3,5],[8,6,10,37,24,17],[0,1]),([78,0,1,2,3,4],[3,6,43,10,38],[0,1]),([79,0,1,2,3,4],[9,17,10,43,4,39],[0,1]),([122,75,0,1,2,3,4],[24,17,9,19,45,4,1,40,22],[0]),([143,0,1,2,3,4,5],[0,7,8,10,1,6,5,9,3,41,4,22,65],[0]),([222,0,1,2,3,4,5],[8,7,10,1,6,5,9,3,88,22],[1,0]),([311,0,1,2,3,4,5],[8,7,10,9,3,89,0,6,5,22,65],[1,0]),([81,0,1,2,4,5],[5,8,21,42,45,22],[0,1]),([82,0,1,2,4,5],[6,8,17,44],[0,1]),([83,0,1,2,3,4],[65,3,46],[0,1]),([84,0,1,2,3,4],[9,22,24,65,4,47],[0,1]),([85,80,0,1,2,3,5],[10,8,24,65,22],[0]),([254,80,0,1,2,3,5],[8,7,65,45,10,24,1,22],[0]),([122,80,0,1,2,3,4],[19,22,9,21,45,4,1,48,17],[0]),([471,0,1,2,3,4,5],[10,7,0,1,6,5,9,3,43,8,19,80],[0,1]),([476,0,1,2,3,4,5],[0,7,10,1,5,6,3,9,43,4,80],[0,1]),([472,0,1,2,3,4,5],[10,7,1,19,80,9,0,6,5,3,51],[1,0]),([86,0,1,2,3,4],[80,9,10,4,49],[0,1]),([87,0,1,2,3,4],[3,19,43,10,50],[0,1]),([145,0,1,2,3,4,5],[0,8,7,10,6,5,9,3,43,1,4,80],[0]),([223,0,1,2,3,4,5],[7,8,10,1,6,5,9,3,43,19,80],[1,0]),([321,0,1,2,3,4,5],[7,91,8,10,0,6,5,9,3,43,19],[1,0]),([89,88,0,1,2,3,5],[10,7,24,65,22],[0]),([248,88,0,1,2,3,5],[8,7,65,10,24,1,19,22],[0]),([485,0,1,2,3,4,5],[0,10,8,1,6,5,9,3,4,22],[0,1]),([482,0,1,2,3,4,5],[10,8,9,3,0,1,6,5,22],[0,1]),([483,0,1,2,3,4,5],[10,8,1,53,0,6,5,9,3],[1,0]),([122,89,0,1,2,3,4],[24,22,9,4,1,53,21,17,45],[0]),([147,0,1,2,3,4,5],[0,9,3,10,6,5,1,8,7,54,21,19],[0]),([495,0,1,2,3,4,5],[4,9,3,10,1,6,5,8,7,92],[1,0]),([328,0,1,2,3,4,5],[9,3,93,10,0,6,5,8,7,4,21,19],[1,0]),([91,90,0,1,2,3,4],[10,9,21,19],[0]),([290,90,0,1,2,3,4],[3,9,4,10,21,19],[0]),([14,90,0,1,2,3,4],[9,3,21,19,10,1,55],[0]),([492,0,1,2,3,4,5],[3,10,17,0,1,6,5,8,7,9,22],[0,1]),([504,0,1,2,3,4,5],[0,3,10,1,5,6,7,8,17,4],[0,1]),([498,0,1,2,3,4,5],[3,58,10,1,0,6,5,8,7,17,22],[1,0]),([92,0,1,2,3,5],[8,65,3,10,56],[0,1]),([93,0,1,2,3,5],[7,43,3,10,57,19],[0,1]),([387,91,0,1,2,3,4],[9,3,21,19,24],[1,0]),([122,91,0,1,2,3,4],[3,9,19,21,58,24,4],[0]),([508,0,1,2,3,4,5],[0,3,24,9,10,1,6,5,8,7],[0]),([510,0,1,2,3,4,5],[24,3,9,10,1,5,6,7,8],[0]),([512,0,1,2,3,4,5],[24,3,9,10,59,0,5,6,7,8,22],[0,1]),([95,94,0,1,2,3,4],[10,3,21,19,24],[0]),([122,94,0,1,2,3,4],[3,9,24,21,19,10],[0]),([517,0,1,2,3,4,5],[0,10,9,1,6,5,8,7],[0,1]),([514,0,1,2,3,4,5],[4,10,0,1,6,5,8,7,9,21,19],[0,1]),([515,0,1,2,3,4,5],[9,10,1,60,0,6,5,8,7,21,19],[1,0]),([14,95,0,1,2,3,4],[9,3,21,19,4,1,60],[0]),([236,0,1,2,3,4,5],[10,1,94,5,6,0,8,7,9,3,43],[0]),([167,0,1,2,3,4,5],[6,9,3,0,5,8,7,17,10,1],[0,1]),([524,0,1,2,3,4,5],[0,1,95,10,5,9,3,8,7,6],[0]),([458,0,1,2,3,4,5],[6,96,10,5,8,7,9,3,0,1,43],[0]),([527,0,1,2,3,4,5],[10,1,97,6,8,7,9,3,5,65,0],[0]),([296,0,1,2,3,4,5],[5,0,6,8,7,9,3,65,10,1,21,81],[0,1]),([530,0,1,2,3,4,5],[0,1,98,10,6,8,7,9,3,5,65,4],[0,1]),([171,0,1,2,3,4,5],[5,81,9,3,10,6,8,7,21,0,1],[0,1]),([533,122,0,1,2,3,4],[24,99,19,21,4],[0]),([324,122,0,1,2,3,4],[24,21,19,4,3,1],[0]),([14,122,0,1,3,4],[3,9,21,24,4,19,1],[0]),([533,0,1,2,3,4,5],[10,1,99,9,3,8,7,4,0,6,5,21,19],[0,1]),([324,0,1,2,3,4,5],[9,24,0,3,1,6,5,8,7,4,21,19],[0,1]),([538,14,0,1,2,3,4],[3,100,22,17],[0,1]),([331,14,0,1,2,3,4],[3,22,17,1,9],[0]),([538,0,1,2,3,4,5],[10,22,1,100,9,24,0,6,5,8,7],[0]),([331,0,1,2,3,4,5],[3,22,0,9,6,5,8,7,10,1,17],[0,1]),([97,0,1,2,3,4],[18,61],[0,1]),([98,0,1,2,3,4],[18,24,4,62,17],[0,1]),([102,1,2,3,4,5],[5,43,21,64,65,81],[0,1]),([102,0,1,2,3,4,5],[5,43,21,0,1,9,3,64,65,81],[0,1]),([103,1,2,3,4,5],[5,7,10,66,24,21,65,81],[0,1]),([103,0,1,2,3,4,5],[10,5,65,24,6,0,1,8,3,9,66,81],[0]),([159,0,1,3,4,5],[5,7,21,81,43],[0,1]),([159,0,1,2,3,4,5],[5,21,81,69,9,10,0,1,6,3,7,43],[0,1]),([104,0,1,2,3,4],[81,9,24,4,67,7,43],[0,1]),([105,0,1,2,3,4],[3,21,7,68],[0,1]),([108,0,1,2,3,5],[7,24,6,4,71,17,9,21],[0,1]),([109,0,1,2,3,5],[8,24,6,4,72,9,17],[0,1]),([559,0,1,2,3,4,5],[5,3,0,1,8,7,9,6,65,21],[0]),([562,0,1,2,3,4,5],[10,5,65,3,6,24,0,1,7,8,9],[0]),([164,0,1,2,3,4,5],[5,3,21,6,65,10,1,8,7,9,74],[0,1]),([165,0,1,2,3,4,5],[0,5,3,10,1,7,8,6,9,75,65,4],[0]),([398,0,1,2,3,4,5],[5,21,3,1,76,10,0,8,7,65],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_7 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_6 7 nodes_28_7 = true := by decide +kernel
def bk_28_7 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_7
set_option maxRecDepth 500000 in
lemma bk_28_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 7 xs.toFinset) bk_28_7 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_6_ok chk_28_7
def nodes_28_8 : List NodeSpec := [([6,0,1,2,3,4,5],[2,1,6,5,8,7,9,3],[0,1]),([41,0,1,2,3,4,5],[10,0,24,29,1,6,5,8,7,9,3,4],[0,1]),([7,0,1,2,3,4,5],[0,4,1,6,5,8,7,9,3],[0,1]),([119,0,1,2,3,4,5],[1,6,5,8,7,9,3],[0,1]),([48,0,1,2,3,4,5],[1,10,24,6,5,8,7,9,3],[1,0]),([70,0,1,2,3,4,5],[6,65,30,43,17,21,5,1,7,8,3,9],[0,1]),([71,0,1,2,3,4,5],[5,6,65,10,31,24,21,1,8,7,9,3,81],[0,1]),([72,0,1,2,3,4,5],[5,6,65,21,35,1,7,8,3,9,81],[0,1]),([75,0,1,2,3,4,5],[6,10,65,40,43,24,17,5,1,7,8,3,9],[0,1]),([80,0,1,2,3,4,5],[8,65,48,22,19,7,1,5,6,3,9],[0,1]),([85,0,1,2,3,4,5],[7,8,43,10,51,24,19,1,6,5,9,3,80],[0,1]),([88,0,1,2,3,4,5],[7,8,43,19,52,1,5,6,3,9,80],[0,1]),([89,0,1,2,3,4,5],[8,65,10,53,24,22,7,1,5,6,3,9],[0,1]),([90,0,1,2,3,4,5],[9,21,24,4,19,55,3,1,5,6,7,8],[0,1]),([91,0,1,2,3,4,5],[3,9,17,22,10,58,1,6,5,8,7],[0,1]),([94,0,1,2,3,4,5],[3,9,17,22,24,59,1,5,6,7,8],[0,1]),([95,0,1,2,3,4,5],[9,21,10,4,19,60,3,1,5,6,7,8],[0,1]),([120,0,1,2,3,4,5],[6,1,65,43,21,17,7,8,3,9],[0,1]),([121,0,1,2,3,4,5],[5,1,65,21,7,8,3,9],[0,1]),([122,0,1,2,3,4],[1,9,21,19,45],[0,1]),([122,0,1,2,3,4,5],[9,1,21,24,19,4,5,6,7,8],[0,1]),([14,0,1,2,3,4],[1,3,17,22,81,80],[0,1]),([14,0,1,2,3,4,5],[3,1,17,22,5,6,7,8],[0,1]),([96,0,1,2,3,4,5],[6,45,63,17],[0,1]),([99,0,1,2,3,4,5],[5,43,21,69,65,1,6,9,3,81],[0,1]),([106,0,1,2,3,4,5],[6,65,70,17,21,19],[0,1]),([107,0,1,2,3,4,5],[6,81,24,4,9,73],[0,1]),([110,0,1,2,3,4,5],[5,65,21,76,3,1,8,7,6],[0,1]),([111,0,1,2,3,4,5],[6,21,77,65,43,3],[0,1]),([112,0,1,2,3,4,5],[5,17,65,24,4,78,9],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_8 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_7 8 nodes_28_8 = true := by decide +kernel
def bk_28_8 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_8
set_option maxRecDepth 500000 in
lemma bk_28_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 8 xs.toFinset) bk_28_8 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_7_ok chk_28_8
def nodes_28_9 : List NodeSpec := [([0,1,2,3,4,5],[1],[0,1])]
set_option maxRecDepth 500000 in
set_option maxHeartbeats 4000000 in
lemma chk_28_9 : checkNodesBT W_28 G_28 fmask_28 P_28 autos_28 bk_28_8 9 nodes_28_9 = true := by decide +kernel
def bk_28_9 : BT (List (List Nat)) := buildBucketsBT W_28 nodes_28_9
set_option maxRecDepth 500000 in
lemma bk_28_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_28 9 xs.toFinset) bk_28_9 :=
  buildBucketsBT_sound (by decide) gp_28 W_28_ok P_28_ok autos_28_ok bk_28_8_ok chk_28_9
set_option maxRecDepth 500000 in
lemma root_28_ok : forestRootCheck R_28 G_28 [(VAR 0,10,11),(VAR 1,9,11),(VAR 2,10,14),(VAR 3,3,11),(VAR 4,3,19),(VAR 5,13,45)] = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma root_28_in : bucketContainsBT bk_28_9 R_28 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_28 : Lower R_28 G_28 10 := lower_of_forestBT root_28_ok bk_28_9_ok root_28_in
def G_29 : Nat := 0xe8e8e8e8e8e80000e8e8c8c8e0e00000
def R_29 : List Nat := varsOf 119
lemma low_29_ok : carryOK [(5,6),(4,5),(3,4),(1,2),(0,1)] R_29 G_29 R_28 G_28 = true := by decide +kernel
lemma low_29 : Lower R_29 G_29 10 := carry_of low_29_ok low_28
def G_30 : Nat := 0xe8a8e8a8e8a80000e8a8c888e0a00000
def R_30 : List Nat := varsOf 127
lemma low_30_ok : liftCheck 0 8 R_30 G_30 R_29 G_29 [(VAR 3,22,30)] = true := by decide +kernel
lemma low_30 : Lower R_30 G_30 11 := lift_of low_30_ok low_29
def G_31 : Nat := 0xfff0faf0ffa00000ccc0000000000000
def R_31 : List Nat := varsOf 127
lemma low_31_ok : carryOK [(4,5),(3,4),(2,5),(1,4),(0,6)] R_31 G_31 R_30 G_30 = true := by decide +kernel
lemma low_31 : Lower R_31 G_31 11 := carry_of low_31_ok low_30
lemma low_root : Lower (varsOf 127) 340204379867473928212700254325908176896 11 := by
  have e : G_31 = 340204379867473928212700254325908176896 := by decide +kernel
  have h : Lower (varsOf 127) G_31 11 := low_31
  rw [e] at h; exact h
def wit : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩]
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
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204379867473928212700254325908176896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204379867473928212700254325908176896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨⟨wit, wo⟩, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · intro s hs
    exact exact_lower7 340204379867473928212700254325908176896 (by decide) (by decide) (by decide) 11 low_root s hs
end PEqualNP.Outside.V_meta_112441__k11
theorem PEqualNP.Outside.V_meta_112441__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204379867473928212700254325908176896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204379867473928212700254325908176896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := PEqualNP.Outside.V_meta_112441__k11.finish
