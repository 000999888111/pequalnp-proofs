import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_79877__k15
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
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) (_hw : w < 2^128) (r : Row) :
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
    revert r; interval_cases i <;> interval_cases j <;> decide +kernel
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
    interval_cases i <;> interval_cases j <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> decide +kernel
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
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all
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
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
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
lemma var_testBit (i : Fin 7) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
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
      simp only [choiceVal, h_all_avail, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢;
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
def G : Nat := 0xfee8e880e8808000fee8e880e8808000
def R := varsOf 63
end PEqualNP.Outside.V_meta_79877__k15
namespace PEqualNP.Outside.V_meta_79877__k15.ThresholdLibrary
def G_0 : Nat := 0xfff0fff0f000f000fff0fff0f000f000
def R_0 : List Nat := varsOf 44
def pos_0 : List Nat := [12,12,36,36,40,40,12,36,40]
def neg_0 : List Nat := [8,4,32,4,32,8,32,8,4]
def fmask_0 : Nat := fullMask 9
def base_0 : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcf,0x10a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x173,0xa1),(0xffffffff00000000ffffffff00000000,0x1bc,0x54)]
def steps_0 : List (Nat × Nat × Nat) := []
def W_0 : BT Decor := buildWiresBT 2 base_0 steps_0
def autosL_0 : List (List (Nat × Nat)) := []
def autos_0 : BT (List (Nat × Nat)) := btOfList 1 autosL_0
def slicesL_0 : List (Option (Nat × Nat)) := []
def slices_0 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_0
def ps_0 : List PoolSpec := []
def P_0 : BT (Option BoundPool) := buildPoolsBT 1 W_0 R_0 slices_0 ps_0
lemma gp_0 : goodPairs G_0 pos_0 neg_0 := goodPairs_of (by decide +kernel)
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
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_0_0 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_init 0 nodes_0_0 = true := by decide +kernel
def bk_0_0 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_0
set_option maxRecDepth 500000 in
lemma bk_0_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 0 xs.toFinset) bk_0_0 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_init_ok chk_0_0
def nodes_0_1 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_0_1 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_0 1 nodes_0_1 = true := by decide +kernel
def bk_0_1 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_1
set_option maxRecDepth 500000 in
lemma bk_0_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 1 xs.toFinset) bk_0_1 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_0_ok chk_0_1
def nodes_0_2 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_0_2 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_1 2 nodes_0_2 = true := by decide +kernel
def bk_0_2 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_2
set_option maxRecDepth 500000 in
lemma bk_0_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 2 xs.toFinset) bk_0_2 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_1_ok chk_0_2
def nodes_0_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_0_3 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_2 3 nodes_0_3 = true := by decide +kernel
def bk_0_3 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_3
set_option maxRecDepth 500000 in
lemma bk_0_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 3 xs.toFinset) bk_0_3 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_2_ok chk_0_3
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_0_ok : forestRootCheck R_0 G_0 [(VAR 2,12,8),(VAR 3,12,4),(VAR 5,36,4)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_0_in : bucketContainsBT bk_0_3 R_0 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_0 : Lower R_0 G_0 4 := lower_of_forestBT root_0_ok bk_0_3_ok root_0_in
def G_1 : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def R_1 : List Nat := varsOf 7
lemma low_1_ok : carryOK [(1,4),(0,1),(0,5),(1,3),(0,2)] R_1 G_1 R_0 G_0 = true := by decide +kernel
lemma low_1 : Lower R_1 G_1 4 := carry_of low_1_ok low_0
def G_4 : Nat := 0xeeeeeeee88888888eeeeeeee88888888
def R_4 : List Nat := varsOf 35
lemma low_4_ok : carryOK [(1,3),(0,2)] R_4 G_4 R_0 G_0 = true := by decide +kernel
lemma low_4 : Lower R_4 G_4 4 := carry_of low_4_ok low_0
def G_7 : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0
def R_7 : List Nat := varsOf 37
lemma low_7_ok : carryOK [(1,3),(0,1),(0,2)] R_7 G_7 R_0 G_0 = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 4 := carry_of low_7_ok low_0
def G_8 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def R_8 : List Nat := varsOf 14
lemma low_8_ok : carryOK [(1,4),(1,5),(1,3),(1,2)] R_8 G_8 R_0 G_0 = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 4 := carry_of low_8_ok low_0
def G_9 : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def R_9 : List Nat := varsOf 22
lemma low_9_ok : carryOK [(4,5),(1,3),(1,2)] R_9 G_9 R_0 G_0 = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 4 := carry_of low_9_ok low_0
def G_10 : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def R_10 : List Nat := varsOf 38
lemma low_10_ok : carryOK [(1,3),(1,2)] R_10 G_10 R_0 G_0 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 4 := carry_of low_10_ok low_0
def G_14 : Nat := 0xffccffcccc00cc00ffccffcccc00cc00
def R_14 : List Nat := varsOf 42
lemma low_14_ok : carryOK [(1,2)] R_14 G_14 R_0 G_0 = true := by decide +kernel
lemma low_14 : Lower R_14 G_14 4 := carry_of low_14_ok low_0
def G_16 : Nat := 0xffffaaaaaaaa0000ffffaaaaaaaa0000
def R_16 : List Nat := varsOf 49
lemma low_16_ok : carryOK [(3,4),(0,1),(0,2)] R_16 G_16 R_0 G_0 = true := by decide +kernel
lemma low_16 : Lower R_16 G_16 4 := carry_of low_16_ok low_0
def G_17 : Nat := 0xffffcccccccc0000ffffcccccccc0000
def R_17 : List Nat := varsOf 50
lemma low_17_ok : carryOK [(3,4),(1,2)] R_17 G_17 R_0 G_0 = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 4 := carry_of low_17_ok low_0
def G_18 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000
def R_18 : List Nat := varsOf 52
lemma low_18_ok : carryOK [(3,4)] R_18 G_18 R_0 G_0 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 4 := carry_of low_18_ok low_0
def G_20 : Nat := 0xfcc0fcc0c000c000fcc0fcc0c000c000
def R_20 : List Nat := varsOf 46
def pos_20 : List Nat := [14,14,14,38,38,38,42,42,42,44,44,44,14,14,14,38,38,38,42,42,42,44,44,44]
def neg_20 : List Nat := [12,10,6,36,34,6,40,34,10,40,36,12,34,36,40,10,12,40,6,12,36,6,10,34]
def fmask_20 : Nat := fullMask 24
def base_20 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x1ff1ff,0xe491b6),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe3fe3f,0x3d2c2d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xfc7fc7,0x4bcb43),(0xffffffff00000000ffffffff00000000,0xff8ff8,0x9276d8)]
def steps_20 : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(3,4,2),(0,4,2),(0,1,2),(3,7,3)]
def W_20 : BT Decor := buildWiresBT 4 base_20 steps_20
def autosL_20 : List (List (Nat × Nat)) := [[],[(3,5)],[(1,2)],[(3,5),(1,2)],[(2,3)],[(2,5),(2,3)],[(1,2),(1,3)],[(2,5),(1,2),(1,3)],[(2,5),(1,3)]]
def autos_20 : BT (List (Nat × Nat)) := btOfList 4 autosL_20
def slicesL_20 : List (Option (Nat × Nat)) := [some (subcubeFast 0 8,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def slices_20 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_20
def ps_20 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def P_20 : BT (Option BoundPool) := buildPoolsBT 2 W_20 R_20 slices_20 ps_20
lemma gp_20 : goodPairs G_20 pos_20 neg_20 := goodPairs_of (by decide +kernel)
lemma base_20_ok : ∀ x ∈ base_20, faithful pos_20 neg_20 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_20_ok : btAll (fun x => faithful pos_20 neg_20 x ∧ x.1 < 2^128) W_20 := buildWiresBT_faithful base_20_ok
set_option maxRecDepth 500000 in
lemma autos_20_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_20 = G_20) autos_20 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_20_0_ok : sliceDirectCheck 0 8 0 R_20 G_20 R_10 G_10 = true := by decide +kernel
lemma sl_20_0 : Slice R_20 G_20 (subcubeFast 0 8) 4 := slice_fast_direct sl_20_0_ok low_10
lemma sl_20_1_ok : sliceDirectCheck 0 2 0 R_20 G_20 R_0 G_0 = true := by decide +kernel
lemma sl_20_1 : Slice R_20 G_20 (subcubeFast 0 2) 4 := slice_fast_direct sl_20_1_ok low_0
lemma sl_20_2_ok : sliceDirectCheck 0 4 0 R_20 G_20 R_14 G_14 = true := by decide +kernel
lemma sl_20_2 : Slice R_20 G_20 (subcubeFast 0 4) 4 := slice_fast_direct sl_20_2_ok low_14
lemma sl_20_3_ok : sliceDirectCheck 0 32 0 R_20 G_20 R_8 G_8 = true := by decide +kernel
lemma sl_20_3 : Slice R_20 G_20 (subcubeFast 0 32) 4 := slice_fast_direct sl_20_3_ok low_8
set_option maxRecDepth 500000 in
lemma slices_20_ok : btAll (fun o => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) slices_20 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_20_0) (forall_cons (fun _ h => by cases h; exact sl_20_1) (forall_cons (fun _ h => by cases h; exact sl_20_2) (forall_cons (fun _ h => by cases h; exact sl_20_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_20_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_20 G_20 c) P_20 := buildPoolsBT_sound slices_20_ok
def bk_20_init : BT (List (List Nat)) := BT.empty
lemma bk_20_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 (0 - 1) xs.toFinset) bk_20_init := trivial
def nodes_20_0 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_0 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_init 0 nodes_20_0 = true := by decide +kernel
def bk_20_0 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_0
set_option maxRecDepth 500000 in
lemma bk_20_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 0 xs.toFinset) bk_20_0 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_init_ok chk_20_0
def nodes_20_1 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_1 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_0 1 nodes_20_1 = true := by decide +kernel
def bk_20_1 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_1
set_option maxRecDepth 500000 in
lemma bk_20_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 1 xs.toFinset) bk_20_1 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_0_ok chk_20_1
def nodes_20_2 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_2 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_1 2 nodes_20_2 = true := by decide +kernel
def bk_20_2 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_2
set_option maxRecDepth 500000 in
lemma bk_20_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 2 xs.toFinset) bk_20_2 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_1_ok chk_20_2
def nodes_20_3 : List NodeSpec := [([4,5,8,3],[0,1],[]),([9,0,1,2],[],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_3 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_2 3 nodes_20_3 = true := by decide +kernel
def bk_20_3 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_3
set_option maxRecDepth 500000 in
lemma bk_20_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 3 xs.toFinset) bk_20_3 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_2_ok chk_20_3
def nodes_20_4 : List NodeSpec := [([4,5,1,2,3],[0,2],[0]),([6,0,1,2,3],[],[]),([7,0,1,2,3],[3],[0])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_4 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_3 4 nodes_20_4 = true := by decide +kernel
def bk_20_4 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_4
set_option maxRecDepth 500000 in
lemma bk_20_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 4 xs.toFinset) bk_20_4 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_3_ok chk_20_4
def nodes_20_5 : List NodeSpec := [([4,0,1,2,3],[2,1,0,3],[0,1,2,3])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_5 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_4 5 nodes_20_5 = true := by decide +kernel
def bk_20_5 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_5
set_option maxRecDepth 500000 in
lemma bk_20_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 5 xs.toFinset) bk_20_5 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_4_ok chk_20_5
def nodes_20_6 : List NodeSpec := [([0,1,2,3],[1,2,0,3],[0,4,5,6,7,8])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_20_6 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_5 6 nodes_20_6 = true := by decide +kernel
def bk_20_6 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_6
set_option maxRecDepth 500000 in
lemma bk_20_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 6 xs.toFinset) bk_20_6 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_5_ok chk_20_6
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_20_ok : forestRootCheck R_20 G_20 [(VAR 1,14,12),(VAR 2,14,10),(VAR 3,14,6),(VAR 5,38,6)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_20_in : bucketContainsBT bk_20_6 R_20 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_20 : Lower R_20 G_20 7 := lower_of_forestBT root_20_ok bk_20_6_ok root_20_in
def G_23 : Nat := 0xfffcfffcfcc0fcc0fffcfffcfcc0fcc0
def R_23 : List Nat := varsOf 46
def pos_23 : List Nat := [6,6,10,10,12,12,34,34,36,36,40,40,6,6,10,10,12,12,34,34,36,36,40,40]
def neg_23 : List Nat := [4,2,8,2,8,4,32,2,32,4,32,8,8,32,4,32,2,32,4,8,2,8,2,4]
def fmask_23 : Nat := fullMask 24
def base_23 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0xcf0cf,0x51008a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x333333,0x844221),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc3cc3c,0x281814),(0xffffffff00000000ffffffff00000000,0xfc0fc0,0x2a540)]
def steps_23 : List (Nat × Nat × Nat) := [(1,0,1),(2,4,2),(1,4,2),(1,0,2),(2,6,3),(1,1,2)]
def W_23 : BT Decor := buildWiresBT 4 base_23 steps_23
def autosL_23 : List (List (Nat × Nat)) := [[],[(3,5)],[(1,2)],[(3,5),(1,2)],[(2,3)],[(2,5),(2,3)],[(1,2),(1,3)],[(2,5),(1,2),(1,3)],[(2,5),(1,3)]]
def autos_23 : BT (List (Nat × Nat)) := btOfList 4 autosL_23
def slicesL_23 : List (Option (Nat × Nat)) := [some (subcubeFast 4 0,4),some (subcubeFast 2 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4)]
def slices_23 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_23
def ps_23 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def P_23 : BT (Option BoundPool) := buildPoolsBT 2 W_23 R_23 slices_23 ps_23
lemma gp_23 : goodPairs G_23 pos_23 neg_23 := goodPairs_of (by decide +kernel)
lemma base_23_ok : ∀ x ∈ base_23, faithful pos_23 neg_23 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_23_ok : btAll (fun x => faithful pos_23 neg_23 x ∧ x.1 < 2^128) W_23 := buildWiresBT_faithful base_23_ok
set_option maxRecDepth 500000 in
lemma autos_23_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_23 = G_23) autos_23 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_23_0_ok : sliceDirectCheck 4 0 0 R_23 G_23 R_14 G_14 = true := by decide +kernel
lemma sl_23_0 : Slice R_23 G_23 (subcubeFast 4 0) 4 := slice_fast_direct sl_23_0_ok low_14
lemma sl_23_1_ok : sliceDirectCheck 2 0 0 R_23 G_23 R_0 G_0 = true := by decide +kernel
lemma sl_23_1 : Slice R_23 G_23 (subcubeFast 2 0) 4 := slice_fast_direct sl_23_1_ok low_0
lemma sl_23_2_ok : sliceDirectCheck 32 0 0 R_23 G_23 R_8 G_8 = true := by decide +kernel
lemma sl_23_2 : Slice R_23 G_23 (subcubeFast 32 0) 4 := slice_fast_direct sl_23_2_ok low_8
lemma sl_23_3_ok : sliceDirectCheck 8 0 0 R_23 G_23 R_10 G_10 = true := by decide +kernel
lemma sl_23_3 : Slice R_23 G_23 (subcubeFast 8 0) 4 := slice_fast_direct sl_23_3_ok low_10
set_option maxRecDepth 500000 in
lemma slices_23_ok : btAll (fun o => ∀ p, o = some p → Slice R_23 G_23 p.1 p.2) slices_23 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_23 G_23 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_23_0) (forall_cons (fun _ h => by cases h; exact sl_23_1) (forall_cons (fun _ h => by cases h; exact sl_23_2) (forall_cons (fun _ h => by cases h; exact sl_23_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_23_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_23 G_23 c) P_23 := buildPoolsBT_sound slices_23_ok
def bk_23_init : BT (List (List Nat)) := BT.empty
lemma bk_23_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 (0 - 1) xs.toFinset) bk_23_init := trivial
def nodes_23_0 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_0 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_init 0 nodes_23_0 = true := by decide +kernel
def bk_23_0 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_0
set_option maxRecDepth 500000 in
lemma bk_23_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 0 xs.toFinset) bk_23_0 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_init_ok chk_23_0
def nodes_23_1 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_1 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_0 1 nodes_23_1 = true := by decide +kernel
def bk_23_1 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_1
set_option maxRecDepth 500000 in
lemma bk_23_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 1 xs.toFinset) bk_23_1 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_0_ok chk_23_1
def nodes_23_2 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_2 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_1 2 nodes_23_2 = true := by decide +kernel
def bk_23_2 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_2
set_option maxRecDepth 500000 in
lemma bk_23_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 2 xs.toFinset) bk_23_2 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_1_ok chk_23_2
def nodes_23_3 : List NodeSpec := [([8,0,1,2],[],[]),([4,7,9,3],[0,1],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_3 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_2 3 nodes_23_3 = true := by decide +kernel
def bk_23_3 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_3
set_option maxRecDepth 500000 in
lemma bk_23_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 3 xs.toFinset) bk_23_3 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_2_ok chk_23_3
def nodes_23_4 : List NodeSpec := [([5,0,1,2,3],[],[]),([0,1,2,6,3],[2],[0]),([1,4,2,7,3],[0,3],[0])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_4 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_3 4 nodes_23_4 = true := by decide +kernel
def bk_23_4 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_4
set_option maxRecDepth 500000 in
lemma bk_23_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 4 xs.toFinset) bk_23_4 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_3_ok chk_23_4
def nodes_23_5 : List NodeSpec := [([0,1,4,2,3],[0,1,3,2],[0,1,2,3])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_5 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_4 5 nodes_23_5 = true := by decide +kernel
def bk_23_5 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_5
set_option maxRecDepth 500000 in
lemma bk_23_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 5 xs.toFinset) bk_23_5 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_4_ok chk_23_5
def nodes_23_6 : List NodeSpec := [([0,1,2,3],[0,1,3,2],[0,4,5,6,7,8])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_23_6 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_5 6 nodes_23_6 = true := by decide +kernel
def bk_23_6 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_6
set_option maxRecDepth 500000 in
lemma bk_23_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 6 xs.toFinset) bk_23_6 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_5_ok chk_23_6
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_23_ok : forestRootCheck R_23 G_23 [(VAR 1,6,4),(VAR 2,6,2),(VAR 3,10,2),(VAR 5,34,2)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_23_in : bucketContainsBT bk_23_6 R_23 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_23 : Lower R_23 G_23 7 := lower_of_forestBT root_23_ok bk_23_6_ok root_23_in
def G_25 : Nat := 0xe880e880e880e880e880e880e880e880
def R_25 : List Nat := varsOf 15
lemma low_25_ok : carryOK [(0,4),(0,5),(0,3),(0,2),(0,1)] R_25 G_25 R_20 G_20 = true := by decide +kernel
lemma low_25 : Lower R_25 G_25 7 := carry_of low_25_ok low_20
def G_26 : Nat := 0xe8e88080e8e88080e8e88080e8e88080
def R_26 : List Nat := varsOf 23
lemma low_26_ok : carryOK [(4,5),(0,3),(0,2),(0,1)] R_26 G_26 R_20 G_20 = true := by decide +kernel
lemma low_26 : Lower R_26 G_26 7 := carry_of low_26_ok low_20
def G_27 : Nat := 0xe8e8e8e880808080e8e8e8e880808080
def R_27 : List Nat := varsOf 39
lemma low_27_ok : carryOK [(0,3),(0,2),(0,1)] R_27 G_27 R_20 G_20 = true := by decide +kernel
lemma low_27 : Lower R_27 G_27 7 := carry_of low_27_ok low_20
def G_32 : Nat := 0xeeee888888880000eeee888888880000
def R_32 : List Nat := varsOf 51
lemma low_32_ok : carryOK [(3,4),(0,2),(0,1)] R_32 G_32 R_20 G_20 = true := by decide +kernel
lemma low_32 : Lower R_32 G_32 7 := carry_of low_32_ok low_20
def G_36 : Nat := 0xfaa0faa0a000a000faa0faa0a000a000
def R_36 : List Nat := varsOf 45
lemma low_36_ok : carryOK [(0,1)] R_36 G_36 R_20 G_20 = true := by decide +kernel
lemma low_36 : Lower R_36 G_36 7 := carry_of low_36_ok low_20
def G_38 : Nat := 0xfafaa0a0a0a00000fafaa0a0a0a00000
def R_38 : List Nat := varsOf 53
lemma low_38_ok : carryOK [(3,4),(0,1)] R_38 G_38 R_20 G_20 = true := by decide +kernel
lemma low_38 : Lower R_38 G_38 7 := carry_of low_38_ok low_20
def G_42 : Nat := 0xfcfcc0c0c0c00000fcfcc0c0c0c00000
def R_42 : List Nat := varsOf 54
lemma low_42_ok : carryOK [(3,4)] R_42 G_42 R_20 G_20 = true := by decide +kernel
lemma low_42 : Lower R_42 G_42 7 := carry_of low_42_ok low_20
def G_44 : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def R_44 : List Nat := varsOf 15
lemma low_44_ok : carryOK [(0,4),(0,5),(0,3),(0,2),(0,1)] R_44 G_44 R_23 G_23 = true := by decide +kernel
lemma low_44 : Lower R_44 G_44 7 := carry_of low_44_ok low_23
def G_46 : Nat := 0xfefefefee8e8e8e8fefefefee8e8e8e8
def R_46 : List Nat := varsOf 39
lemma low_46_ok : carryOK [(0,3),(0,2),(0,1)] R_46 G_46 R_23 G_23 = true := by decide +kernel
lemma low_46 : Lower R_46 G_46 7 := carry_of low_46_ok low_23
def G_52 : Nat := 0xfffafffafaa0faa0fffafffafaa0faa0
def R_52 : List Nat := varsOf 45
lemma low_52_ok : carryOK [(0,1)] R_52 G_52 R_23 G_23 = true := by decide +kernel
lemma low_52 : Lower R_52 G_52 7 := carry_of low_52_ok low_23
def G_56 : Nat := 0xe8e8808080800000e8e8808080800000
def R_56 : List Nat := varsOf 55
def pos_56 : List Nat := [23,23,23,23,39,39,39,39,51,51,51,51,53,53,53,53,54,54,54,54,23,23,23,23,23,23,39,39,39,39,39,39,51,51,51,51,51,51,53,53,53,53,53,53,54,54,54,54,54,54]
def neg_56 : List Nat := [22,21,19,7,38,37,35,7,50,49,35,19,52,49,37,21,52,50,38,22,35,37,38,49,50,52,19,21,22,49,50,52,7,21,22,37,38,52,7,19,22,35,38,50,7,19,21,35,37,49]
def fmask_56 : Nat := fullMask 50
def base_56 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffff0ffff,0x3f2cb2cb0eeee),(0xcccccccccccccccccccccccccccccccc,0x3f03fffff0fff,0xbfd5555e0ddd),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3ffc0fffff0ff,0x1557f9a6dd0bb),(0xffff0000ffff0000ffff0000ffff0000,0x3ffff03ffff0f,0x269a6ff8bbb07),(0xffffffff00000000ffffffff00000000,0x3fffffc0ffff0,0x38e38e3f77770)]
def steps_56 : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(3,5,2),(0,2,3),(0,5,2),(2,5,8),(0,1,3),(0,1,2),(0,3,4),(0,0,3),(3,7,3),(3,9,3),(0,9,3),(0,5,3),(3,10,0),(2,2,13),(0,1,4),(3,14,4),(0,0,4),(3,17,4),(0,14,4),(1,17,4),(0,16,4),(3,17,0),(3,16,4),(0,17,4),(0,2,4),(3,15,4),(0,15,4),(3,17,1),(3,30,0)]
def W_56 : BT Decor := buildWiresBT 6 base_56 steps_56
def autosL_56 : List (List (Nat × Nat)) := [[(0,1),(1,4),(0,5)],[(4,5)],[],[(0,1)],[(0,2),(0,1)],[(2,4),(2,5)],[(2,4)],[(2,5),(2,4)],[(2,4),(1,2),(1,5)],[(1,2),(1,4)],[(2,5),(1,2),(1,4)],[(2,4),(1,2),(0,1),(0,5)],[(1,2),(0,1),(0,4)],[(2,5),(1,2),(0,1),(0,4)],[(1,5),(0,4)],[(4,5),(0,1)],[(1,2),(2,5),(1,4)],[(2,5),(0,1),(0,4)],[(1,2)],[(4,5),(1,2)],[(0,4),(0,2),(0,1)],[(0,5),(0,4),(0,2),(0,1)],[(4,5),(0,1),(0,2)],[(1,4),(1,2)],[(1,2),(0,2),(1,5),(0,4)],[(2,5),(1,4)],[(1,5),(1,4),(1,2)],[(1,4)],[(1,2),(2,5),(0,1),(0,4)],[(0,1),(0,4)],[(2,4),(0,1)],[(4,5),(0,2),(0,1)],[(1,5),(1,4)],[(2,5),(2,4),(0,1)],[(0,2),(0,4),(0,1)],[(2,5),(0,2),(0,4),(0,1)],[(1,4),(0,2)],[(0,1),(1,2),(0,4)],[(0,1),(0,2)],[(1,4),(0,1),(0,2)],[(1,2),(1,5),(0,4)],[(1,5),(1,4),(0,1),(0,2)],[(1,5),(1,4),(0,2)],[(0,1),(0,5),(1,4),(0,2)]]
def autos_56 : BT (List (Nat × Nat)) := btOfList 6 autosL_56
def slicesL_56 : List (Option (Nat × Nat)) := [some (subcubeFast 0 6,4),some (subcubeFast 0 3,4),some (subcubeFast 0 48,4),some (subcubeFast 0 32,7),some (subcubeFast 0 1,7),some (subcubeFast 0 20,4),some (subcubeFast 0 18,4),some (subcubeFast 0 5,4),some (subcubeFast 0 16,7),some (subcubeFast 0 4,7),some (subcubeFast 0 2,7),some (subcubeFast 0 33,4),some (subcubeFast 0 17,4)]
def slices_56 : BT (Option (Nat × Nat)) := btOfList 4 slicesL_56
def ps_56 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(3,[(0,0,1),(0,0,2),(0,1,2)]),(4,[(0,5,2),(0,5,3),(0,2,3)]),(4,[(0,5,2),(0,9,3),(3,17,4)]),(8,[]),(9,[(0,0,1),(0,0,3),(0,1,3)]),(3,[(0,0,1),(0,5,2),(3,9,3)]),(4,[(0,2,3),(2,5,8)]),(10,[]),(8,[(0,0,1),(0,0,2)]),(9,[(0,0,1),(0,1,3)]),(4,[(0,1,2)]),(9,[]),(8,[(0,0,1),(0,0,2),(0,1,2)]),(3,[(0,0,1),(3,5,2)]),(9,[(0,0,1),(0,0,3)]),(8,[(0,0,1),(3,5,2)]),(9,[(0,0,1),(3,7,3)]),(8,[(0,0,1),(0,5,2)]),(4,[(0,5,2),(3,9,3)]),(11,[]),(4,[(0,5,2),(0,9,3)]),(3,[(0,0,1),(0,5,2)]),(10,[(0,5,2),(0,0,3)]),(4,[(0,5,2),(0,5,3)]),(10,[(0,5,2),(0,9,3)]),(9,[(0,0,1),(0,9,3)]),(10,[(0,5,2),(3,9,3)]),(9,[(0,0,1),(3,9,3)]),(4,[(0,5,2),(0,2,3)]),(3,[(0,0,1),(0,0,2)]),(10,[(0,0,2)]),(9,[(0,0,1)]),(12,[]),(8,[(0,0,1)]),(4,[(0,2,3)]),(10,[(0,2,3)]),(4,[(0,5,2)]),(10,[(0,5,2)]),(3,[(0,0,1)])]
def P_56 : BT (Option BoundPool) := buildPoolsBT 6 W_56 R_56 slices_56 ps_56
lemma gp_56 : goodPairs G_56 pos_56 neg_56 := goodPairs_of (by decide +kernel)
lemma base_56_ok : ∀ x ∈ base_56, faithful pos_56 neg_56 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_56_ok : btAll (fun x => faithful pos_56 neg_56 x ∧ x.1 < 2^128) W_56 := buildWiresBT_faithful base_56_ok
set_option maxRecDepth 500000 in
lemma autos_56_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_56 = G_56) autos_56 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_56_0_ok : sliceDirectCheck 0 6 0 R_56 G_56 R_16 G_16 = true := by decide +kernel
lemma sl_56_0 : Slice R_56 G_56 (subcubeFast 0 6) 4 := slice_fast_direct sl_56_0_ok low_16
lemma sl_56_1_ok : sliceDirectCheck 0 3 0 R_56 G_56 R_18 G_18 = true := by decide +kernel
lemma sl_56_1 : Slice R_56 G_56 (subcubeFast 0 3) 4 := slice_fast_direct sl_56_1_ok low_18
lemma sl_56_2_ok : sliceDirectCheck 0 48 0 R_56 G_56 R_1 G_1 = true := by decide +kernel
lemma sl_56_2 : Slice R_56 G_56 (subcubeFast 0 48) 4 := slice_fast_direct sl_56_2_ok low_1
lemma sl_56_3_ok : sliceDirectCheck 0 32 0 R_56 G_56 R_26 G_26 = true := by decide +kernel
lemma sl_56_3 : Slice R_56 G_56 (subcubeFast 0 32) 7 := slice_fast_direct sl_56_3_ok low_26
lemma sl_56_4_ok : sliceDirectCheck 0 1 0 R_56 G_56 R_42 G_42 = true := by decide +kernel
lemma sl_56_4 : Slice R_56 G_56 (subcubeFast 0 1) 7 := slice_fast_direct sl_56_4_ok low_42
lemma sl_56_5_ok : sliceDirectCheck 0 20 0 R_56 G_56 R_4 G_4 = true := by decide +kernel
lemma sl_56_5 : Slice R_56 G_56 (subcubeFast 0 20) 4 := slice_fast_direct sl_56_5_ok low_4
lemma sl_56_6_ok : sliceDirectCheck 0 18 0 R_56 G_56 R_7 G_7 = true := by decide +kernel
lemma sl_56_6 : Slice R_56 G_56 (subcubeFast 0 18) 4 := slice_fast_direct sl_56_6_ok low_7
lemma sl_56_7_ok : sliceDirectCheck 0 5 0 R_56 G_56 R_17 G_17 = true := by decide +kernel
lemma sl_56_7 : Slice R_56 G_56 (subcubeFast 0 5) 4 := slice_fast_direct sl_56_7_ok low_17
lemma sl_56_8_ok : sliceDirectCheck 0 16 0 R_56 G_56 R_27 G_27 = true := by decide +kernel
lemma sl_56_8 : Slice R_56 G_56 (subcubeFast 0 16) 7 := slice_fast_direct sl_56_8_ok low_27
lemma sl_56_9_ok : sliceDirectCheck 0 4 0 R_56 G_56 R_32 G_32 = true := by decide +kernel
lemma sl_56_9 : Slice R_56 G_56 (subcubeFast 0 4) 7 := slice_fast_direct sl_56_9_ok low_32
lemma sl_56_10_ok : sliceDirectCheck 0 2 0 R_56 G_56 R_38 G_38 = true := by decide +kernel
lemma sl_56_10 : Slice R_56 G_56 (subcubeFast 0 2) 7 := slice_fast_direct sl_56_10_ok low_38
lemma sl_56_11_ok : sliceDirectCheck 0 33 0 R_56 G_56 R_9 G_9 = true := by decide +kernel
lemma sl_56_11 : Slice R_56 G_56 (subcubeFast 0 33) 4 := slice_fast_direct sl_56_11_ok low_9
lemma sl_56_12_ok : sliceDirectCheck 0 17 0 R_56 G_56 R_10 G_10 = true := by decide +kernel
lemma sl_56_12 : Slice R_56 G_56 (subcubeFast 0 17) 4 := slice_fast_direct sl_56_12_ok low_10
set_option maxRecDepth 500000 in
lemma slices_56_ok : btAll (fun o => ∀ p, o = some p → Slice R_56 G_56 p.1 p.2) slices_56 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_56 G_56 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_56_0) (forall_cons (fun _ h => by cases h; exact sl_56_1) (forall_cons (fun _ h => by cases h; exact sl_56_2) (forall_cons (fun _ h => by cases h; exact sl_56_3) (forall_cons (fun _ h => by cases h; exact sl_56_4) (forall_cons (fun _ h => by cases h; exact sl_56_5) (forall_cons (fun _ h => by cases h; exact sl_56_6) (forall_cons (fun _ h => by cases h; exact sl_56_7) (forall_cons (fun _ h => by cases h; exact sl_56_8) (forall_cons (fun _ h => by cases h; exact sl_56_9) (forall_cons (fun _ h => by cases h; exact sl_56_10) (forall_cons (fun _ h => by cases h; exact sl_56_11) (forall_cons (fun _ h => by cases h; exact sl_56_12) (fun _ h => (List.not_mem_nil h).elim))))))))))))))
set_option maxRecDepth 500000 in
lemma P_56_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_56 G_56 c) P_56 := buildPoolsBT_sound slices_56_ok
def bk_56_init : BT (List (List Nat)) := BT.empty
lemma bk_56_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 (0 - 1) xs.toFinset) bk_56_init := trivial
def nodes_56_0 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_0 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_init 0 nodes_56_0 = true := by decide +kernel
def bk_56_0 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_0
set_option maxRecDepth 500000 in
lemma bk_56_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 0 xs.toFinset) bk_56_0 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_init_ok chk_56_0
def nodes_56_1 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_1 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_0 1 nodes_56_1 = true := by decide +kernel
def bk_56_1 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_1
set_option maxRecDepth 500000 in
lemma bk_56_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 1 xs.toFinset) bk_56_1 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_0_ok chk_56_1
def nodes_56_2 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_2 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_1 2 nodes_56_2 = true := by decide +kernel
def bk_56_2 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_2
set_option maxRecDepth 500000 in
lemma bk_56_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 2 xs.toFinset) bk_56_2 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_1_ok chk_56_2
def nodes_56_3 : List NodeSpec := [([20,7,14,21],[],[]),([20,15,23,1],[],[]),([9,25,11,31],[0],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_3 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_2 3 nodes_56_3 = true := by decide +kernel
def bk_56_3 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_3
set_option maxRecDepth 500000 in
lemma bk_56_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 3 xs.toFinset) bk_56_3 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_2_ok chk_56_3
def nodes_56_4 : List NodeSpec := [([5,6,11,31,13],[],[]),([20,7,14,1,4],[],[0,1,2]),([7,14,21,2,13],[1],[2]),([20,15,0,1,4],[],[2,3]),([9,14,21,2,13],[2],[4]),([15,23,21,2,3],[],[]),([28,34,2,3,4],[],[]),([16,23,21,2,3],[],[]),([15,23,1,2,13],[3],[2]),([9,14,11,31,4],[],[2,3]),([9,25,11,2,4],[0],[2]),([22,9,11,2,4],[],[]),([17,23,21,2,3],[3],[]),([22,7,11,2,4],[],[]),([35,1,2,3,4],[],[]),([28,1,2,3,26],[],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_4 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_3 4 nodes_56_4 = true := by decide +kernel
def bk_56_4 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_4
set_option maxRecDepth 500000 in
lemma bk_56_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 4 xs.toFinset) bk_56_4 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_3_ok chk_56_4
def nodes_56_5 : List NodeSpec := [([5,19,1,2,3,4],[4],[]),([5,6,12,13,3,4],[5,1,6,7,0,8],[5,6,7,8,9,10,11,12,13]),([20,7,0,1,3,4],[],[4,14,0,2,1,15]),([7,14,21,2,3,4],[],[16,17,2]),([22,7,1,2,3,4],[],[2]),([15,23,1,2,3,4],[3],[2]),([9,5,14,1,8,4],[0,7,6,1],[]),([15,0,1,2,13,4],[3],[2,3]),([9,18,0,1,8,4],[0,6,9],[]),([9,5,14,11,2,4],[0,6,7,1],[]),([24,5,0,1,2,3],[10],[]),([9,25,1,2,3,4],[0],[2,1,18,19]),([9,14,11,2,4],[11,0,7,1,12],[1,2,3]),([16,9,14,1,2,4],[11,7,1],[]),([17,0,1,2,3,26],[],[2,3,4,20,21]),([16,23,1,2,3,4],[3,13],[2,18]),([27,0,1,2,3,4],[13],[]),([16,5,14,1,2,4],[11,7],[]),([28,5,1,2,3,4],[4],[]),([7,14,1,2,13,4],[1],[1,17,2]),([9,14,21,2,3,4],[],[1,3,18,22,2]),([24,9,0,1,2,3],[],[]),([29,0,1,2,3,4],[13],[20]),([28,9,1,2,3,4],[4],[23]),([17,23,1,2,3,4],[3],[2,18,23]),([24,17,0,1,2,3],[3],[]),([5,6,11,8,4],[5,1,6,7],[7,10,17,24]),([30,0,1,2,3,4],[],[2,3,4,20,21]),([17,0,1,2,3,4],[3],[21]),([24,0,1,2,3,4],[],[]),([7,14,11,2,4],[5,1,12],[1,25,17]),([9,14,1,2,13,4],[2],[26,3,2,4,18]),([5,6,11,31,3,4],[],[26,27,11,28,24,2]),([32,0,1,2,3,4],[],[]),([33,0,1,2,3,4],[],[4]),([22,9,1,2,3,4],[],[2,18]),([24,0,1,2,3],[],[]),([28,17,1,2,3,4],[4],[2,18,23])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_5 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_4 5 nodes_56_5 = true := by decide +kernel
def bk_56_5 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_5
set_option maxRecDepth 500000 in
lemma bk_56_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 5 xs.toFinset) bk_56_5 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_4_ok chk_56_5
def nodes_56_6 : List NodeSpec := [([10,5,0,1,2,3,4],[14],[2,3]),([5,6,11,2,3,4],[15,4,1,6,7,16,17],[7,27,9,10,12,29,17,2,30]),([5,6,12,3,4],[18,15,19,1,0,20,8,7],[6,7,9,10,12,13,2]),([7,0,1,2,13,3,4],[1,2,0,21],[2,1,25,17,3,15]),([7,14,1,2,3,4],[5,4,1,22,23],[1,25,2]),([15,0,1,2,3,4],[6,4,1,24,3,23],[2,3]),([9,5,14,1,2,3,4],[0,7,6,1],[2]),([16,5,0,1,2,3,4],[19,11,6,0,7,25,26],[20,2,3]),([17,5,0,1,2,3,4],[5,27,28],[2,3]),([9,0,1,2,13,3,4],[2,1,0,29],[2,20,21,1,3,15,4,31]),([9,14,1,2,3,4],[11,0,7,1,25,30,22],[2,1,18]),([9,18,0,1,2,3,4],[25,19,0,31],[20,4,2]),([17,0,1,2,3,4],[28,32,33,25,3],[2,3,4,20]),([16,9,0,1,2,3,4],[11,0,1,7,25],[20,2,3,4]),([16,0,1,2,3,4],[0,4,7,1,25,3,26,34,35,13],[20,2,3,4]),([9,5,0,1,8,3,4],[19,0,7,6,1,25,36],[2,3]),([5,6,1,2,13,3,4],[5,1,6,7,37],[5,23,26,8,27,32,2,17,30,33,24,34,35]),([17,9,0,1,2,3,4],[11,29,25],[2,3,4,20])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_6 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_5 6 nodes_56_6 = true := by decide +kernel
def bk_56_6 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_6
set_option maxRecDepth 500000 in
lemma bk_56_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 6 xs.toFinset) bk_56_6 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_5_ok chk_56_6
def nodes_56_7 : List NodeSpec := [([5,6,1,2,3,4],[38,19,0,4,1,16,37,7,39],[6,7,9,10,2,1,18,19]),([7,0,1,2,3,4],[15,0,4,1,39,11,3,21,23],[2,1,3,15]),([5,0,1,8,2,3,4],[0,40,5,1,39,41,2,42,43,27],[2,36,4,20,6,7,9,18,23,12,37,38,39,33,24,40]),([9,5,0,1,2,3,4],[19,0,7,1,6,27,25,29,44,45,39],[2,1,3,15]),([9,0,1,2,3,4],[0,7,1,11,25,3,29,44,45,39],[2,1,3,15,4,31])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_7 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_6 7 nodes_56_7 = true := by decide +kernel
def bk_56_7 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_7
set_option maxRecDepth 500000 in
lemma bk_56_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 7 xs.toFinset) bk_56_7 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_6_ok chk_56_7
def nodes_56_8 : List NodeSpec := [([5,0,1,2,3,4],[15,4,19,1,39,11,41,3,46],[2,6,7,3,30,33,5])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_8 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_7 8 nodes_56_8 = true := by decide +kernel
def bk_56_8 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_8
set_option maxRecDepth 500000 in
lemma bk_56_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 8 xs.toFinset) bk_56_8 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_7_ok chk_56_8
def nodes_56_9 : List NodeSpec := [([0,1,2,3,4],[4,15,19,11,3],[2,18,23,26,38,39,41,36,42,43])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_56_9 : checkNodesBT W_56 G_56 fmask_56 P_56 autos_56 bk_56_8 9 nodes_56_9 = true := by decide +kernel
def bk_56_9 : BT (List (List Nat)) := buildBucketsBT W_56 nodes_56_9
set_option maxRecDepth 500000 in
lemma bk_56_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_56 9 xs.toFinset) bk_56_9 :=
  buildBucketsBT_sound (by decide) gp_56 W_56_ok P_56_ok autos_56_ok bk_56_8_ok chk_56_9
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_56_ok : forestRootCheck R_56 G_56 [(VAR 0,23,22),(VAR 1,23,21),(VAR 2,23,19),(VAR 4,23,7),(VAR 5,39,7)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_56_in : bucketContainsBT bk_56_9 R_56 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_56 : Lower R_56 G_56 10 := lower_of_forestBT root_56_ok bk_56_9_ok root_56_in
def G_58 : Nat := 0xfee8fee8e880e880fee8fee8e880e880
def R_58 : List Nat := varsOf 47
def pos_58 : List Nat := [7,7,7,11,11,11,13,13,13,14,14,14,35,35,35,37,37,37,38,38,38,41,41,41,42,42,42,44,44,44,7,7,7,7,7,7,7,11,11,11,11,11,11,11,13,13,13,13,13,13,13,14,14,14,14,14,14,14,35,35,35,35,35,35,35,37,37,37,37,37,37,37,38,38,38,38,38,38,38,41,41,41,41,41,41,41,42,42,42,42,42,42,42,44,44,44,44,44,44,44]
def neg_58 : List Nat := [6,5,3,10,9,3,12,9,5,12,10,6,34,33,3,36,33,5,36,34,6,40,33,9,40,34,10,40,36,12,9,10,12,33,34,36,40,5,6,12,33,34,36,40,3,6,10,33,34,36,40,3,5,9,33,34,36,40,5,6,9,10,12,36,40,3,6,9,10,12,34,40,3,5,9,10,12,33,40,3,5,6,10,12,34,36,3,5,6,9,12,33,36,3,5,6,9,10,33,34]
def fmask_58 : Nat := fullMask 100
def base_58 : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3f80fffc07ffffc0e3f1ff,0x56ac1a70a1478912240c361b6),(0xcccccccccccccccccccccccccccccccc,0x1fc07f01fff80fffc71c7e3f,0xaa15689562889724486185c2d),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xfe0007ffe03fff01ff81f8fc7,0xd5ab1224cd1224e930168b43),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xfffff800003ffffe03fe00ff8,0x3060c5cb972244891eda006d8),(0xffffffff00000000ffffffff00000000,0xffffffffffc0000003ffff000,0xc183060c183c78f1e1b6db000)]
def steps_58 : List (Nat × Nat × Nat) := []
def W_58 : BT Decor := buildWiresBT 3 base_58 steps_58
def autosL_58 : List (List (Nat × Nat)) := []
def autos_58 : BT (List (Nat × Nat)) := btOfList 1 autosL_58
def slicesL_58 : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,7),some (subcubeFast 0 1,7),some (subcubeFast 1 0,7),some (subcubeFast 0 2,7),some (subcubeFast 8 0,7),some (subcubeFast 0 8,7),some (subcubeFast 32 0,7),some (subcubeFast 0 32,7)]
def slices_58 : BT (Option (Nat × Nat)) := btOfList 3 slicesL_58
def ps_58 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def P_58 : BT (Option BoundPool) := buildPoolsBT 3 W_58 R_58 slices_58 ps_58
lemma gp_58 : goodPairs G_58 pos_58 neg_58 := goodPairs_of (by decide +kernel)
lemma base_58_ok : ∀ x ∈ base_58, faithful pos_58 neg_58 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_58_ok : btAll (fun x => faithful pos_58 neg_58 x ∧ x.1 < 2^128) W_58 := buildWiresBT_faithful base_58_ok
set_option maxRecDepth 500000 in
lemma autos_58_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_58 = G_58) autos_58 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_58_0_ok : sliceDirectCheck 2 0 0 R_58 G_58 R_36 G_36 = true := by decide +kernel
lemma sl_58_0 : Slice R_58 G_58 (subcubeFast 2 0) 7 := slice_fast_direct sl_58_0_ok low_36
lemma sl_58_1_ok : sliceDirectCheck 0 1 0 R_58 G_58 R_23 G_23 = true := by decide +kernel
lemma sl_58_1 : Slice R_58 G_58 (subcubeFast 0 1) 7 := slice_fast_direct sl_58_1_ok low_23
lemma sl_58_2_ok : sliceDirectCheck 1 0 0 R_58 G_58 R_20 G_20 = true := by decide +kernel
lemma sl_58_2 : Slice R_58 G_58 (subcubeFast 1 0) 7 := slice_fast_direct sl_58_2_ok low_20
lemma sl_58_3_ok : sliceDirectCheck 0 2 0 R_58 G_58 R_52 G_52 = true := by decide +kernel
lemma sl_58_3 : Slice R_58 G_58 (subcubeFast 0 2) 7 := slice_fast_direct sl_58_3_ok low_52
lemma sl_58_4_ok : sliceDirectCheck 8 0 0 R_58 G_58 R_27 G_27 = true := by decide +kernel
lemma sl_58_4 : Slice R_58 G_58 (subcubeFast 8 0) 7 := slice_fast_direct sl_58_4_ok low_27
lemma sl_58_5_ok : sliceDirectCheck 0 8 0 R_58 G_58 R_46 G_46 = true := by decide +kernel
lemma sl_58_5 : Slice R_58 G_58 (subcubeFast 0 8) 7 := slice_fast_direct sl_58_5_ok low_46
lemma sl_58_6_ok : sliceDirectCheck 32 0 0 R_58 G_58 R_25 G_25 = true := by decide +kernel
lemma sl_58_6 : Slice R_58 G_58 (subcubeFast 32 0) 7 := slice_fast_direct sl_58_6_ok low_25
lemma sl_58_7_ok : sliceDirectCheck 0 32 0 R_58 G_58 R_44 G_44 = true := by decide +kernel
lemma sl_58_7 : Slice R_58 G_58 (subcubeFast 0 32) 7 := slice_fast_direct sl_58_7_ok low_44
set_option maxRecDepth 500000 in
lemma slices_58_ok : btAll (fun o => ∀ p, o = some p → Slice R_58 G_58 p.1 p.2) slices_58 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_58 G_58 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_58_0) (forall_cons (fun _ h => by cases h; exact sl_58_1) (forall_cons (fun _ h => by cases h; exact sl_58_2) (forall_cons (fun _ h => by cases h; exact sl_58_3) (forall_cons (fun _ h => by cases h; exact sl_58_4) (forall_cons (fun _ h => by cases h; exact sl_58_5) (forall_cons (fun _ h => by cases h; exact sl_58_6) (forall_cons (fun _ h => by cases h; exact sl_58_7) (fun _ h => (List.not_mem_nil h).elim)))))))))
set_option maxRecDepth 500000 in
lemma P_58_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_58 G_58 c) P_58 := buildPoolsBT_sound slices_58_ok
def bk_58_init : BT (List (List Nat)) := BT.empty
lemma bk_58_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 (0 - 1) xs.toFinset) bk_58_init := trivial
def nodes_58_0 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_0 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_init 0 nodes_58_0 = true := by decide +kernel
def bk_58_0 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_0
set_option maxRecDepth 500000 in
lemma bk_58_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 0 xs.toFinset) bk_58_0 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_init_ok chk_58_0
def nodes_58_1 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_1 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_0 1 nodes_58_1 = true := by decide +kernel
def bk_58_1 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_1
set_option maxRecDepth 500000 in
lemma bk_58_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 1 xs.toFinset) bk_58_1 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_0_ok chk_58_1
def nodes_58_2 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_2 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_1 2 nodes_58_2 = true := by decide +kernel
def bk_58_2 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_2
set_option maxRecDepth 500000 in
lemma bk_58_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 2 xs.toFinset) bk_58_2 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_1_ok chk_58_2
def nodes_58_3 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_3 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_2 3 nodes_58_3 = true := by decide +kernel
def bk_58_3 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_3
set_option maxRecDepth 500000 in
lemma bk_58_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 3 xs.toFinset) bk_58_3 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_2_ok chk_58_3
def nodes_58_4 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_4 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_3 4 nodes_58_4 = true := by decide +kernel
def bk_58_4 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_4
set_option maxRecDepth 500000 in
lemma bk_58_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 4 xs.toFinset) bk_58_4 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_3_ok chk_58_4
def nodes_58_5 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_5 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_4 5 nodes_58_5 = true := by decide +kernel
def bk_58_5 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_5
set_option maxRecDepth 500000 in
lemma bk_58_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 5 xs.toFinset) bk_58_5 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_4_ok chk_58_5
def nodes_58_6 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_6 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_5 6 nodes_58_6 = true := by decide +kernel
def bk_58_6 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_6
set_option maxRecDepth 500000 in
lemma bk_58_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 6 xs.toFinset) bk_58_6 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_5_ok chk_58_6
def nodes_58_7 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_7 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_6 7 nodes_58_7 = true := by decide +kernel
def bk_58_7 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_7
set_option maxRecDepth 500000 in
lemma bk_58_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 7 xs.toFinset) bk_58_7 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_6_ok chk_58_7
def nodes_58_8 : List NodeSpec := []
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_8 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_7 8 nodes_58_8 = true := by decide +kernel
def bk_58_8 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_8
set_option maxRecDepth 500000 in
lemma bk_58_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 8 xs.toFinset) bk_58_8 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_7_ok chk_58_8
def nodes_58_9 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4,5,6,7],[])]
set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in
lemma chk_58_9 : checkNodesBT W_58 G_58 fmask_58 P_58 autos_58 bk_58_8 9 nodes_58_9 = true := by decide +kernel
def bk_58_9 : BT (List (List Nat)) := buildBucketsBT W_58 nodes_58_9
set_option maxRecDepth 500000 in
lemma bk_58_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_58 9 xs.toFinset) bk_58_9 :=
  buildBucketsBT_sound (by decide) gp_58 W_58_ok P_58_ok autos_58_ok bk_58_8_ok chk_58_9
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_58_ok : forestRootCheck R_58 G_58 [(VAR 0,7,6),(VAR 1,7,5),(VAR 2,7,3),(VAR 3,11,3),(VAR 5,35,3)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma root_58_in : bucketContainsBT bk_58_9 R_58 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_58 : Lower R_58 G_58 10 := lower_of_forestBT root_58_ok bk_58_9_ok root_58_in
def G_64 : Nat := 0xfee8e880fee8e880fee8e880fee8e880
def R_64 : List Nat := varsOf 31
lemma low_64_ok : carryOK [(4,5)] R_64 G_64 R_58 G_58 = true := by decide +kernel
lemma low_64 : Lower R_64 G_64 10 := carry_of low_64_ok low_58
lemma floor_13_2 : Lower (varsOf 13) 0xfaa0faa0faa0faa0faa0faa0faa0faa0 4 :=
  carry_of (swaps := [(1,3)]) (by decide +kernel) low_1
lemma floor_19_2 : Lower (varsOf 19) 0xeeee8888eeee8888eeee8888eeee8888 4 :=
  carry_of (swaps := [(2,4)]) (by decide +kernel) low_1
lemma floor_21_2 : Lower (varsOf 21) 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0 4 :=
  carry_of (swaps := [(1,4)]) (by decide +kernel) low_1
lemma floor_35_2 : Lower (varsOf 35) 0xeeeeeeee88888888eeeeeeee88888888 4 :=
  carry_of (swaps := [(2,5)]) (by decide +kernel) low_1
lemma floor_37_2 : Lower (varsOf 37) 0xfafafafaa0a0a0a0fafafafaa0a0a0a0 4 :=
  carry_of (swaps := [(1,5)]) (by decide +kernel) low_1
lemma floor_15_2 : Lower (varsOf 15) 0xfee8fee8fee8fee8fee8fee8fee8fee8 7 := low_44
lemma floor_23_2 : Lower (varsOf 23) 0xfefee8e8fefee8e8fefee8e8fefee8e8 7 :=
  carry_of (swaps := [(3,4)]) (by decide +kernel) low_44
lemma floor_27_2 : Lower (varsOf 27) 0xffeeee88ffeeee88ffeeee88ffeeee88 7 :=
  carry_of (swaps := [(2,4)]) (by decide +kernel) low_44
lemma floor_29_2 : Lower (varsOf 29) 0xfffafaa0fffafaa0fffafaa0fffafaa0 7 :=
  carry_of (swaps := [(1,4)]) (by decide +kernel) low_44
lemma floor_30_2 : Lower (varsOf 30) 0xfffcfcc0fffcfcc0fffcfcc0fffcfcc0 7 :=
  carry_of (swaps := [(0,4)]) (by decide +kernel) low_44
lemma floor_39_2 : Lower (varsOf 39) 0xfefefefee8e8e8e8fefefefee8e8e8e8 7 :=
  carry_of (swaps := [(3,5)]) (by decide +kernel) low_44
lemma floor_43_2 : Lower (varsOf 43) 0xffeeffeeee88ee88ffeeffeeee88ee88 7 :=
  carry_of (swaps := [(2,5)]) (by decide +kernel) low_44
lemma floor_45_2 : Lower (varsOf 45) 0xfffafffafaa0faa0fffafffafaa0faa0 7 :=
  carry_of (swaps := [(1,5)]) (by decide +kernel) low_44
lemma floor_46_2 : Lower (varsOf 46) 0xfffcfffcfcc0fcc0fffcfffcfcc0fcc0 7 :=
  carry_of (swaps := [(0,5)]) (by decide +kernel) low_44
lemma floor_51_2 : Lower (varsOf 51) 0xffffeeeeeeee8888ffffeeeeeeee8888 7 :=
  carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) low_44
lemma floor_53_2 : Lower (varsOf 53) 0xfffffafafafaa0a0fffffafafafaa0a0 7 :=
  carry_of (swaps := [(1,4),(3,5)]) (by decide +kernel) low_44
lemma floor_54_2 : Lower (varsOf 54) 0xfffffcfcfcfcc0c0fffffcfcfcfcc0c0 7 :=
  carry_of (swaps := [(0,4),(3,5)]) (by decide +kernel) low_44
lemma floor_57_2 : Lower (varsOf 57) 0xffffffaaffaaaa00ffffffaaffaaaa00 7 :=
  carry_of (swaps := [(1,4),(2,5)]) (by decide +kernel) low_44
lemma floor_58_2 : Lower (varsOf 58) 0xffffffccffcccc00ffffffccffcccc00 7 :=
  carry_of (swaps := [(0,4),(2,5)]) (by decide +kernel) low_44
lemma floor_60_2 : Lower (varsOf 60) 0xfffffff0fff0f000fffffff0fff0f000 7 :=
  carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) low_44
lemma floor_15_3 : Lower (varsOf 15) 0xe880e880e880e880e880e880e880e880 7 := low_25
lemma floor_23_3 : Lower (varsOf 23) 0xe8e88080e8e88080e8e88080e8e88080 7 :=
  carry_of (swaps := [(3,4)]) (by decide +kernel) low_25
lemma floor_27_3 : Lower (varsOf 27) 0xee888800ee888800ee888800ee888800 7 :=
  carry_of (swaps := [(2,4)]) (by decide +kernel) low_25
lemma floor_29_3 : Lower (varsOf 29) 0xfaa0a000faa0a000faa0a000faa0a000 7 :=
  carry_of (swaps := [(1,4)]) (by decide +kernel) low_25
lemma floor_30_3 : Lower (varsOf 30) 0xfcc0c000fcc0c000fcc0c000fcc0c000 7 :=
  carry_of (swaps := [(0,4)]) (by decide +kernel) low_25
lemma floor_39_3 : Lower (varsOf 39) 0xe8e8e8e880808080e8e8e8e880808080 7 :=
  carry_of (swaps := [(3,5)]) (by decide +kernel) low_25
lemma floor_43_3 : Lower (varsOf 43) 0xee88ee8888008800ee88ee8888008800 7 :=
  carry_of (swaps := [(2,5)]) (by decide +kernel) low_25
lemma floor_45_3 : Lower (varsOf 45) 0xfaa0faa0a000a000faa0faa0a000a000 7 :=
  carry_of (swaps := [(1,5)]) (by decide +kernel) low_25
lemma floor_46_3 : Lower (varsOf 46) 0xfcc0fcc0c000c000fcc0fcc0c000c000 7 :=
  carry_of (swaps := [(0,5)]) (by decide +kernel) low_25
lemma floor_51_3 : Lower (varsOf 51) 0xeeee888888880000eeee888888880000 7 :=
  carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) low_25
lemma floor_53_3 : Lower (varsOf 53) 0xfafaa0a0a0a00000fafaa0a0a0a00000 7 :=
  carry_of (swaps := [(1,4),(3,5)]) (by decide +kernel) low_25
lemma floor_54_3 : Lower (varsOf 54) 0xfcfcc0c0c0c00000fcfcc0c0c0c00000 7 :=
  carry_of (swaps := [(0,4),(3,5)]) (by decide +kernel) low_25
lemma floor_57_3 : Lower (varsOf 57) 0xffaaaa00aa000000ffaaaa00aa000000 7 :=
  carry_of (swaps := [(1,4),(2,5)]) (by decide +kernel) low_25
lemma floor_58_3 : Lower (varsOf 58) 0xffcccc00cc000000ffcccc00cc000000 7 :=
  carry_of (swaps := [(0,4),(2,5)]) (by decide +kernel) low_25
lemma floor_60_3 : Lower (varsOf 60) 0xfff0f000f0000000fff0f000f0000000 7 :=
  carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) low_25
lemma floor_31_3 : Lower (varsOf 31) 0xfee8e880fee8e880fee8e880fee8e880 10 := low_64
lemma floor_47_3 : Lower (varsOf 47) 0xfee8fee8e880e880fee8fee8e880e880 10 :=
  carry_of (swaps := [(4,5)]) (by decide +kernel) low_64
lemma floor_55_3 : Lower (varsOf 55) 0xfefee8e8e8e88080fefee8e8e8e88080 10 :=
  carry_of (swaps := [(3,5)]) (by decide +kernel) low_64
lemma floor_59_3 : Lower (varsOf 59) 0xffeeee88ee888800ffeeee88ee888800 10 :=
  carry_of (swaps := [(2,5)]) (by decide +kernel) low_64
lemma floor_61_3 : Lower (varsOf 61) 0xfffafaa0faa0a000fffafaa0faa0a000 10 :=
  carry_of (swaps := [(1,5)]) (by decide +kernel) low_64
lemma floor_62_3 : Lower (varsOf 62) 0xfffcfcc0fcc0c000fffcfcc0fcc0c000 10 :=
  carry_of (swaps := [(0,5)]) (by decide +kernel) low_64
lemma floor_31_4 : Lower (varsOf 31) 0xe8808000e8808000e8808000e8808000 10 :=
  carry_of (swaps := [(3,5)]) (by decide +kernel) low_56
lemma floor_47_4 : Lower (varsOf 47) 0xe880e88080008000e880e88080008000 10 :=
  carry_of (swaps := [(3,4)]) (by decide +kernel) low_56
lemma floor_55_4 : Lower (varsOf 55) 0xe8e8808080800000e8e8808080800000 10 := low_56
lemma floor_59_4 : Lower (varsOf 59) 0xee88880088000000ee88880088000000 10 :=
  carry_of (swaps := [(2,3)]) (by decide +kernel) low_56
lemma floor_61_4 : Lower (varsOf 61) 0xfaa0a000a0000000faa0a000a0000000 10 :=
  carry_of (swaps := [(1,3)]) (by decide +kernel) low_56
lemma floor_62_4 : Lower (varsOf 62) 0xfcc0c000c0000000fcc0c000c0000000 10 :=
  carry_of (swaps := [(0,3)]) (by decide +kernel) low_56
end PEqualNP.Outside.V_meta_79877__k15.ThresholdLibrary

namespace PEqualNP.Outside.V_meta_79877__k15
lemma cut_0_1 : Slice R G (subcubeFast 0 1) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_62_3
lemma cut_0_2 : Slice R G (subcubeFast 0 2) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_61_3
lemma cut_0_3 : Slice R G (subcubeFast 0 3) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_60_2
lemma cut_0_4 : Slice R G (subcubeFast 0 4) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_59_3
lemma cut_0_5 : Slice R G (subcubeFast 0 5) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_58_2
lemma cut_0_6 : Slice R G (subcubeFast 0 6) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_57_2
lemma cut_0_8 : Slice R G (subcubeFast 0 8) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_55_3
lemma cut_0_9 : Slice R G (subcubeFast 0 9) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_54_2
lemma cut_0_10 : Slice R G (subcubeFast 0 10) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_53_2
lemma cut_0_12 : Slice R G (subcubeFast 0 12) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_51_2
lemma cut_0_16 : Slice R G (subcubeFast 0 16) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_47_3
lemma cut_0_17 : Slice R G (subcubeFast 0 17) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_46_2
lemma cut_0_18 : Slice R G (subcubeFast 0 18) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_45_2
lemma cut_0_20 : Slice R G (subcubeFast 0 20) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_43_2
lemma cut_0_24 : Slice R G (subcubeFast 0 24) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_39_2
lemma cut_0_32 : Slice R G (subcubeFast 0 32) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_31_3
lemma cut_0_33 : Slice R G (subcubeFast 0 33) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_30_2
lemma cut_0_34 : Slice R G (subcubeFast 0 34) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_29_2
lemma cut_0_36 : Slice R G (subcubeFast 0 36) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_27_2
lemma cut_0_40 : Slice R G (subcubeFast 0 40) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_23_2
lemma cut_0_48 : Slice R G (subcubeFast 0 48) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_15_2
lemma cut_1_0 : Slice R G (subcubeFast 1 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_62_4
lemma cut_1_4 : Slice R G (subcubeFast 1 4) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_58_3
lemma cut_1_8 : Slice R G (subcubeFast 1 8) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_54_3
lemma cut_1_16 : Slice R G (subcubeFast 1 16) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_46_3
lemma cut_1_32 : Slice R G (subcubeFast 1 32) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_30_3
lemma cut_2_0 : Slice R G (subcubeFast 2 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_61_4
lemma cut_2_1 : Slice R G (subcubeFast 2 1) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_60_3
lemma cut_2_4 : Slice R G (subcubeFast 2 4) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_57_3
lemma cut_2_8 : Slice R G (subcubeFast 2 8) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_53_3
lemma cut_2_16 : Slice R G (subcubeFast 2 16) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_45_3
lemma cut_2_32 : Slice R G (subcubeFast 2 32) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_29_3
lemma cut_2_40 : Slice R G (subcubeFast 2 40) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_21_2
lemma cut_2_48 : Slice R G (subcubeFast 2 48) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_13_2
lemma cut_4_0 : Slice R G (subcubeFast 4 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_59_4
lemma cut_4_1 : Slice R G (subcubeFast 4 1) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_58_3
lemma cut_4_2 : Slice R G (subcubeFast 4 2) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_57_3
lemma cut_4_8 : Slice R G (subcubeFast 4 8) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_51_3
lemma cut_4_16 : Slice R G (subcubeFast 4 16) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_43_3
lemma cut_4_32 : Slice R G (subcubeFast 4 32) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_27_3
lemma cut_8_0 : Slice R G (subcubeFast 8 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_55_4
lemma cut_8_1 : Slice R G (subcubeFast 8 1) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_54_3
lemma cut_8_2 : Slice R G (subcubeFast 8 2) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_53_3
lemma cut_8_4 : Slice R G (subcubeFast 8 4) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_51_3
lemma cut_8_16 : Slice R G (subcubeFast 8 16) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_39_3
lemma cut_8_32 : Slice R G (subcubeFast 8 32) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_23_3
lemma cut_8_34 : Slice R G (subcubeFast 8 34) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_21_2
lemma cut_16_0 : Slice R G (subcubeFast 16 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_47_4
lemma cut_16_1 : Slice R G (subcubeFast 16 1) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_46_3
lemma cut_16_2 : Slice R G (subcubeFast 16 2) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_45_3
lemma cut_16_4 : Slice R G (subcubeFast 16 4) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_43_3
lemma cut_16_8 : Slice R G (subcubeFast 16 8) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_39_3
lemma cut_16_10 : Slice R G (subcubeFast 16 10) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_37_2
lemma cut_16_12 : Slice R G (subcubeFast 16 12) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_35_2
lemma cut_16_32 : Slice R G (subcubeFast 16 32) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_15_3
lemma cut_32_0 : Slice R G (subcubeFast 32 0) 10 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_31_4
lemma cut_32_1 : Slice R G (subcubeFast 32 1) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_30_3
lemma cut_32_2 : Slice R G (subcubeFast 32 2) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_29_3
lemma cut_32_4 : Slice R G (subcubeFast 32 4) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_27_3
lemma cut_32_8 : Slice R G (subcubeFast 32 8) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_23_3
lemma cut_32_10 : Slice R G (subcubeFast 32 10) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_21_2
lemma cut_32_12 : Slice R G (subcubeFast 32 12) 4 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_19_2
lemma cut_32_16 : Slice R G (subcubeFast 32 16) 7 :=
  slice_fast_direct (zDead := 0) (by decide +kernel) ThresholdLibrary.floor_15_3
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def posF : List Nat := [23,23,29,29,53,15,15,15,15,15,15,23,23,27,27,29,29,30,30,39,39,43,43,45,45,46,46,51,51,51,51,51,53,53,53,54,54,57,57,58,58,60,60,60,60]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def negF : List Nat := [21,22,21,25,37,3,7,11,12,13,14,7,19,11,19,13,28,14,28,7,35,11,35,13,44,14,44,3,19,35,49,50,21,49,52,50,52,49,56,50,56,28,44,52,56]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def fmaskF : Nat := fullMask 45
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def baseF : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x67f9f9ffff,0x2378f8fafd),(0xcccccccccccccccccccccccccccccccc,0x198fe7e7fe3,0x88ba7a7ce2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1e1f079f9fff,0xe15078f8f57),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x1fe007e7e7ec,0x174007a7a788),(0xffff0000ffff0000ffff0000ffff0000,0x1ffff807f81f,0x1bffd005500f),(0xffffffff00000000ffffffff00000000,0x1ffffff80010,0x1dfee5500010)]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def stepsF : List (Nat × Nat × Nat) := [(1,0,1),(1,2,3),(0,6,7),(1,4,5),(0,2,3),(0,4,5),(1,10,11),(3,11,4),(3,10,2),(0,0,1),(1,15,10),(3,15,0),(0,8,9),(0,6,9),(0,6,12),(3,10,9),(1,13,10),(0,7,9),(3,13,7),(1,13,14),(0,16,9),(3,15,9),(1,13,15),(3,15,7),(1,14,15),(3,13,6),(3,14,6),(1,14,17)]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def WF : BT Decor := buildWiresBT 6 baseF stepsF
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def autosLF : List (List (Nat × Nat)) := [[],[(4,5)],[(3,4)],[(3,4),(4,5)],[(2,3)],[(2,3),(3,4)],[(2,3),(3,4),(4,5)],[(2,4)],[(2,4),(4,5)],[(2,4),(3,4)],[(2,4),(3,4),(4,5)],[(2,4),(3,5)],[(2,4),(3,5),(4,5)],[(1,2)],[(1,2),(2,3)],[(1,2),(2,3),(3,4)],[(1,2),(2,3),(3,4),(4,5)],[(0,1)],[(0,1),(1,2)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,3),(3,4)],[(0,1),(1,2),(2,3),(3,4),(4,5)],[(0,2)],[(0,2),(2,3)],[(0,2),(2,3),(3,4)],[(0,2),(2,3),(3,4),(4,5)],[(0,2),(1,2)],[(0,2),(1,2),(2,3)],[(0,2),(1,2),(2,3),(3,4)],[(0,2),(1,2),(2,3),(3,4),(4,5)],[(0,2),(1,3)],[(0,2),(1,3),(3,4)],[(0,2),(1,3),(3,4),(4,5)],[(0,2),(1,3),(2,3)],[(0,2),(1,3),(2,3),(3,4)],[(0,2),(1,3),(2,3),(3,4),(4,5)],[(0,2),(1,3),(2,4)],[(0,2),(1,3),(2,4),(4,5)],[(0,2),(1,3),(2,4),(3,4)],[(0,2),(1,3),(2,4),(3,4),(4,5)],[(0,2),(1,3),(2,4),(3,5)],[(0,2),(1,3),(2,4),(3,5),(4,5)],[(0,4),(1,5)]]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def autosF : BT (List (Nat × Nat)) := btOfList 6 autosLF
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def slicesLF : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,10),some (subcubeFast 0 2,10),some (subcubeFast 0 3,7),some (subcubeFast 0 4,10),some (subcubeFast 0 8,10),some (subcubeFast 0 10,7),some (subcubeFast 0 12,7),some (subcubeFast 0 16,10),some (subcubeFast 0 32,10),some (subcubeFast 0 34,7),some (subcubeFast 0 40,7),some (subcubeFast 0 48,7),some (subcubeFast 1 0,10),some (subcubeFast 2 0,10),some (subcubeFast 2 8,7),some (subcubeFast 2 32,7),some (subcubeFast 2 40,4),some (subcubeFast 2 48,4),some (subcubeFast 4 0,10),some (subcubeFast 8 0,10),some (subcubeFast 8 4,7),some (subcubeFast 8 32,7),some (subcubeFast 8 34,4),some (subcubeFast 16 0,10),some (subcubeFast 16 10,4),some (subcubeFast 16 12,4),some (subcubeFast 32 0,10),some (subcubeFast 32 10,4),some (subcubeFast 32 12,4),some (subcubeFast 32 16,7)]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def slicesF : BT (Option (Nat × Nat)) := btOfList 5 slicesLF
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def psF : List PoolSpec := [(13,[]),(1,[]),(3,[]),(18,[]),(4,[]),(19,[]),(7,[]),(23,[]),(8,[]),(26,[]),(13,[(0,2,3)]),(1,[(0,2,3)]),(19,[(0,0,1),(1,0,1)]),(4,[(0,0,1),(1,0,1)]),(7,[(0,0,1),(1,0,1)]),(23,[(0,0,1),(1,0,1)]),(8,[(0,0,1),(1,0,1)]),(26,[(0,0,1),(1,0,1)]),(13,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(13,[(0,2,3),(1,2,3),(0,6,7)]),(19,[(0,0,1),(1,0,1),(0,6,7)]),(5,[]),(13,[(0,2,3),(1,2,3),(0,6,7),(0,4,5)]),(19,[(0,0,1),(1,0,1),(0,6,7),(0,4,5)]),(26,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7)]),(27,[]),(8,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7)]),(13,[(0,2,3),(1,2,3),(0,6,7),(0,4,5),(1,4,5)]),(19,[(0,0,1),(1,0,1),(0,6,7),(0,4,5),(1,4,5)]),(13,[(0,2,3),(1,2,3),(0,6,7),(0,4,5),(1,4,5),(0,8,9)]),(19,[(0,0,1),(1,0,1),(0,6,7),(0,4,5),(1,4,5),(0,8,9)]),(26,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7),(0,8,9)]),(22,[]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7)]),(13,[(0,2,3),(1,2,3),(0,6,7),(1,4,5)]),(19,[(0,0,1),(1,0,1),(0,6,7),(1,4,5)]),(7,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7)]),(13,[(0,2,3),(1,2,3),(0,6,7),(1,4,5),(0,8,9)]),(19,[(0,0,1),(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7),(0,8,9)]),(7,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7),(0,8,9)]),(8,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,7),(0,8,9)]),(2,[(0,2,3),(1,2,3),(0,6,7)]),(6,[(0,0,1),(1,0,1),(0,6,7)]),(15,[(0,2,3),(1,2,3),(0,6,7)]),(24,[]),(21,[(0,0,1),(1,0,1),(0,6,7)]),(14,[]),(13,[(0,2,3),(1,2,3),(0,4,5)]),(1,[(0,2,3),(1,2,3),(0,4,5)]),(14,[(0,4,5)]),(19,[(0,0,1),(1,0,1),(0,4,5)]),(26,[(0,0,1),(1,0,1),(0,2,3),(1,2,3)]),(8,[(0,0,1),(1,0,1),(0,2,3),(1,2,3)]),(13,[(0,2,3),(1,2,3),(0,4,5),(1,4,5)]),(1,[(0,2,3),(1,2,3),(0,4,5),(1,4,5)]),(14,[(0,4,5),(1,4,5)]),(15,[(0,2,3),(1,2,3)]),(19,[(0,0,1),(1,0,1),(0,4,5),(1,4,5)]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,2,3)]),(13,[(0,2,3),(1,2,3),(1,4,5)]),(1,[(0,2,3),(1,2,3),(1,4,5)]),(14,[(1,4,5)]),(13,[(0,2,3),(1,2,3),(1,4,5),(0,6,9)]),(19,[(0,0,1),(1,0,1),(1,4,5),(0,6,9)]),(16,[]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,2,3),(0,6,9)]),(19,[(0,0,1),(1,0,1),(1,4,5)]),(9,[(0,2,3),(1,2,3)]),(21,[(0,0,1),(1,0,1)]),(10,[(0,0,1),(1,0,1)]),(18,[(0,0,1),(1,0,1)]),(13,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(0,4,5)]),(4,[(0,0,1),(1,0,1),(0,4,5)]),(13,[(0,2,3),(0,4,5),(1,10,11)]),(1,[(0,2,3),(0,4,5),(1,10,11)]),(13,[(0,2,3),(0,4,5),(1,10,11),(0,6,12)]),(18,[(0,0,1),(1,0,1),(0,4,5),(1,10,11),(0,6,12)]),(3,[(0,0,1),(1,0,1),(0,4,5),(1,10,11),(0,6,12)]),(19,[(0,0,1),(1,0,1),(0,4,5),(1,10,11),(0,6,12)]),(4,[(0,0,1),(1,0,1),(0,4,5),(1,10,11),(0,6,12)]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,10,11),(0,6,12)]),(7,[(0,0,1),(1,0,1),(0,2,3),(1,10,11),(0,6,12)]),(26,[(0,0,1),(1,0,1),(0,2,3),(1,10,11),(0,6,12)]),(8,[(0,0,1),(1,0,1),(0,2,3),(1,10,11),(0,6,12)]),(17,[]),(4,[(0,0,1),(1,0,1),(0,4,5),(1,10,11)]),(19,[(0,0,1),(1,0,1),(0,4,5),(1,10,11)]),(11,[(0,0,1),(1,0,1)]),(18,[(0,0,1),(1,0,1),(0,4,5)]),(26,[(0,0,1),(1,0,1),(0,2,3)]),(8,[(0,0,1),(1,0,1),(0,2,3)]),(23,[(0,0,1),(1,0,1),(0,2,3)]),(13,[(0,2,3),(1,4,5)]),(1,[(0,2,3),(1,4,5)]),(13,[(0,2,3),(1,4,5),(0,6,9)]),(9,[]),(4,[(0,0,1),(1,0,1),(1,4,5),(0,6,9)]),(7,[(0,0,1),(1,0,1),(0,6,9)]),(23,[(0,0,1),(1,0,1),(0,6,9)]),(18,[(0,0,1),(1,0,1),(1,4,5),(0,6,9)]),(23,[(0,0,1),(1,0,1),(0,2,3),(0,6,9)]),(15,[(0,2,3)]),(4,[(0,0,1),(1,0,1),(1,4,5)]),(13,[(0,2,3),(1,4,5),(3,10,9)]),(6,[(0,0,1),(1,0,1)]),(1,[(0,2,3),(1,4,5),(3,10,9)]),(18,[(0,0,1),(1,0,1),(1,4,5)]),(3,[(0,0,1),(1,0,1)]),(9,[(0,2,3)]),(13,[(0,2,3),(2,4,5),(1,13,10)]),(1,[(0,2,3),(2,4,5),(1,13,10)]),(18,[(0,0,1),(1,0,1),(2,4,5),(1,13,10)]),(3,[(0,0,1),(1,0,1),(2,4,5),(1,13,10)]),(19,[(0,0,1),(1,0,1),(2,4,5),(1,13,10)]),(4,[(0,0,1),(1,0,1),(2,4,5),(1,13,10)]),(23,[(0,0,1),(1,0,1),(0,2,3),(1,13,10)]),(7,[(0,0,1),(1,0,1),(0,2,3),(1,13,10)]),(8,[(0,0,1),(1,0,1),(0,2,3),(1,13,10)]),(26,[(0,0,1),(1,0,1),(0,2,3),(1,13,10)]),(4,[(0,0,1),(1,0,1),(2,4,5)]),(18,[(0,0,1),(1,0,1),(2,4,5)]),(13,[(1,2,3)]),(1,[(1,2,3)]),(13,[(1,2,3),(0,6,7)]),(18,[(0,0,1),(1,0,1),(0,6,7)]),(3,[(0,0,1),(1,0,1),(0,6,7)]),(4,[(0,0,1),(1,0,1),(0,6,7)]),(13,[(1,2,3),(0,6,7),(1,4,5)]),(18,[(0,0,1),(1,0,1),(0,6,7),(1,4,5)]),(3,[(0,0,1),(1,0,1),(0,6,7),(1,4,5)]),(4,[(0,0,1),(1,0,1),(0,6,7),(1,4,5)]),(23,[(0,0,1),(1,0,1),(1,2,3),(0,6,7)]),(7,[(0,0,1),(1,0,1),(1,2,3),(0,6,7)]),(26,[(0,0,1),(1,0,1),(1,2,3),(0,6,7)]),(8,[(0,0,1),(1,0,1),(1,2,3),(0,6,7)]),(13,[(1,2,3),(0,6,7),(1,4,5),(0,8,9)]),(18,[(0,0,1),(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(3,[(0,0,1),(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(4,[(0,0,1),(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(23,[(0,0,1),(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(7,[(0,0,1),(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(26,[(0,0,1),(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(8,[(0,0,1),(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(2,[(1,2,3),(0,6,7)]),(15,[(1,2,3),(0,6,7)]),(18,[(0,0,1),(1,0,1),(0,6,7),(2,4,5)]),(13,[(1,2,3),(1,4,5)]),(1,[(1,2,3),(1,4,5)]),(15,[(1,2,3)]),(7,[(0,0,1),(1,0,1),(1,2,3)]),(13,[(1,2,3),(1,4,5),(0,7,9)]),(1,[(1,2,3),(1,4,5),(0,7,9)]),(18,[(0,0,1),(1,0,1),(1,4,5),(0,7,9)]),(7,[(0,0,1),(1,0,1),(1,2,3),(0,7,9)]),(23,[(0,0,1),(1,0,1),(1,2,3),(0,7,9)]),(8,[(0,0,1),(1,0,1),(1,2,3)]),(9,[(1,2,3)]),(13,[(1,2,3),(2,4,5),(3,13,7)]),(1,[(1,2,3),(2,4,5),(3,13,7)]),(19,[(0,0,1),(1,0,1),(2,4,5),(3,13,7)]),(4,[(0,0,1),(1,0,1),(2,4,5),(3,13,7)]),(18,[(0,0,1),(1,0,1),(2,4,5),(3,13,7)]),(3,[(0,0,1),(1,0,1),(2,4,5),(3,13,7)]),(26,[(0,0,1),(1,0,1),(1,2,3),(3,13,7)]),(7,[(0,0,1),(1,0,1),(1,2,3),(3,13,7)]),(23,[(0,0,1),(1,0,1),(1,2,3),(3,13,7)]),(8,[(0,0,1),(1,0,1),(1,2,3),(3,13,7)]),(26,[(0,0,1),(1,0,1),(1,2,3)]),(19,[(0,0,1),(1,0,1),(2,4,5)]),(23,[(0,0,1),(1,0,1),(1,2,3)]),(8,[(0,0,1),(1,0,1),(2,2,3)]),(13,[(2,2,3),(2,4,5),(1,13,14)]),(29,[(0,0,1),(1,0,1)]),(1,[(2,2,3),(2,4,5),(1,13,14)]),(15,[(2,2,3)]),(1,[(2,2,3)]),(9,[(2,2,3)]),(26,[(0,0,1),(1,0,1),(2,2,3)]),(23,[(0,0,1),(1,0,1),(2,2,3)]),(12,[]),(19,[(0,0,1)]),(1,[(0,2,3),(1,15,10)]),(13,[(0,2,3),(1,15,10)]),(18,[(0,0,1),(1,15,10)]),(3,[(0,0,1),(1,15,10)]),(12,[(0,2,3),(1,15,10)]),(0,[(0,2,3),(1,15,10)]),(6,[]),(19,[(0,4,5)]),(19,[(0,4,5),(0,0,1)]),(1,[(0,2,3),(1,15,10),(0,4,5)]),(13,[(0,2,3),(1,15,10),(0,4,5)]),(18,[(0,0,1),(1,15,10),(0,4,5)]),(3,[(0,0,1),(1,15,10),(0,4,5)]),(26,[(0,0,1),(0,2,3),(1,15,10)]),(23,[(0,0,1),(0,2,3),(1,15,10)]),(11,[]),(28,[]),(19,[(1,4,5)]),(19,[(1,4,5),(0,0,1)]),(1,[(0,2,3),(1,15,10),(1,4,5)]),(13,[(0,2,3),(1,15,10),(1,4,5)]),(18,[(0,0,1),(1,15,10),(1,4,5)]),(3,[(0,0,1),(1,15,10),(1,4,5)]),(7,[(0,0,1),(0,2,3),(1,15,10)]),(8,[(0,0,1),(0,2,3),(1,15,10)]),(13,[(0,2,3),(1,15,10),(1,4,5),(0,16,9)]),(1,[(0,2,3),(1,15,10),(1,4,5),(0,16,9)]),(18,[(0,0,1),(1,15,10),(1,4,5),(0,16,9)]),(3,[(0,0,1),(1,15,10),(1,4,5),(0,16,9)]),(12,[(0,2,3),(1,15,10),(1,4,5),(0,16,9)]),(0,[(0,2,3),(1,15,10),(1,4,5),(0,16,9)]),(19,[(0,0,1),(1,15,10),(1,4,5),(0,16,9)]),(4,[(0,0,1),(1,15,10),(1,4,5),(0,16,9)]),(23,[(0,0,1),(0,2,3),(1,15,10),(0,16,9)]),(7,[(0,0,1),(0,2,3),(1,15,10),(0,16,9)]),(26,[(0,0,1),(0,2,3),(1,15,10),(0,16,9)]),(8,[(0,0,1),(0,2,3),(1,15,10),(0,16,9)]),(19,[(0,0,1),(1,15,10)]),(29,[]),(25,[]),(1,[(0,2,3),(1,15,10),(2,4,5)]),(13,[(0,2,3),(1,15,10),(2,4,5)]),(1,[(2,4,5)]),(19,[(2,4,5)]),(7,[(0,2,3)]),(23,[(0,2,3)]),(8,[(0,2,3)]),(26,[(0,2,3)]),(12,[(0,2,3)]),(4,[(0,0,1)]),(7,[(0,0,1)]),(23,[(0,0,1)]),(8,[(0,0,1)]),(26,[(0,0,1)]),(18,[(0,0,1)]),(6,[(0,4,5)]),(18,[(0,4,5)]),(11,[(0,2,3)]),(12,[(0,2,3),(0,4,5)]),(19,[(0,0,1),(0,4,5)]),(4,[(0,0,1),(0,4,5)]),(11,[(0,0,1)]),(18,[(0,0,1),(0,4,5)]),(26,[(0,0,1),(0,2,3)]),(8,[(0,0,1),(0,2,3)]),(23,[(0,0,1),(0,2,3)]),(6,[(1,4,5)]),(18,[(1,4,5)]),(1,[(0,2,3),(1,4,5),(3,15,9)]),(8,[(0,0,1),(0,2,3),(3,15,9)]),(0,[(0,2,3),(1,4,5),(3,15,9)]),(12,[(0,2,3),(1,4,5),(3,15,9)]),(13,[(0,2,3),(1,4,5),(3,15,9)]),(19,[(0,0,1),(1,4,5),(3,15,9)]),(15,[]),(2,[]),(18,[(0,0,1),(1,4,5),(3,15,9)]),(23,[(0,0,1),(0,2,3),(3,15,9)]),(7,[(0,0,1),(0,2,3),(3,15,9)]),(26,[(0,0,1),(0,2,3),(3,15,9)]),(12,[(0,2,3),(1,4,5)]),(0,[(0,2,3)]),(19,[(0,0,1),(1,4,5)]),(4,[(0,0,1),(1,4,5)]),(18,[(0,0,1),(1,4,5)]),(3,[(0,0,1)]),(12,[(0,2,3),(2,4,5),(1,13,15)]),(0,[(0,2,3),(2,4,5),(1,13,15)]),(13,[(0,2,3),(2,4,5),(1,13,15)]),(1,[(0,2,3),(2,4,5),(1,13,15)]),(19,[(0,0,1),(2,4,5),(1,13,15)]),(18,[(0,0,1),(2,4,5),(1,13,15)]),(23,[(0,0,1),(0,2,3),(1,13,15)]),(7,[(0,0,1),(0,2,3),(1,13,15)]),(8,[(0,0,1),(0,2,3),(1,13,15)]),(26,[(0,0,1),(0,2,3),(1,13,15)]),(21,[(0,0,1)]),(1,[(0,2,3),(2,4,5)]),(3,[(2,4,5)]),(18,[(2,4,5)]),(12,[(0,2,3),(2,4,5)]),(4,[(0,0,1),(2,4,5)]),(18,[(0,0,1),(2,4,5)]),(1,[(1,2,3),(3,15,7)]),(4,[(0,0,1),(3,15,7)]),(0,[(1,2,3),(3,15,7)]),(12,[(1,2,3),(3,15,7)]),(13,[(1,2,3),(3,15,7)]),(18,[(0,0,1),(3,15,7)]),(3,[(0,0,1),(3,15,7)]),(19,[(0,0,1),(3,15,7)]),(1,[(1,4,5)]),(1,[(1,2,3),(3,15,7),(1,4,5)]),(4,[(1,4,5)]),(4,[(0,0,1),(3,15,7),(1,4,5)]),(0,[(1,2,3),(3,15,7),(1,4,5)]),(12,[(1,2,3),(3,15,7),(1,4,5)]),(13,[(1,4,5)]),(13,[(1,2,3),(3,15,7),(1,4,5)]),(18,[(0,0,1),(3,15,7),(1,4,5)]),(3,[(0,0,1),(3,15,7),(1,4,5)]),(19,[(0,0,1),(3,15,7),(1,4,5)]),(23,[(0,0,1),(1,2,3),(3,15,7)]),(7,[(0,0,1),(1,2,3),(3,15,7)]),(26,[(0,0,1),(1,2,3),(3,15,7)]),(8,[(0,0,1),(1,2,3),(3,15,7)]),(1,[(1,2,3),(3,15,7),(2,4,5)]),(4,[(2,4,5)]),(4,[(0,0,1),(3,15,7),(2,4,5)]),(0,[(1,2,3),(3,15,7),(2,4,5)]),(12,[(1,2,3),(3,15,7),(2,4,5)]),(13,[(2,4,5)]),(13,[(1,2,3),(3,15,7),(2,4,5)]),(18,[(0,0,1),(3,15,7),(2,4,5)]),(3,[(0,0,1),(3,15,7),(2,4,5)]),(19,[(0,0,1),(3,15,7),(2,4,5)]),(7,[(1,2,3)]),(23,[(1,2,3)]),(8,[(1,2,3)]),(26,[(1,2,3)]),(12,[(1,2,3)]),(0,[]),(3,[(1,4,5)]),(12,[(1,2,3),(1,4,5)]),(0,[(1,4,5)]),(0,[(1,2,3)]),(7,[(0,0,1),(1,2,3)]),(3,[(1,4,5),(0,7,9)]),(18,[(1,4,5),(0,7,9)]),(4,[(1,4,5),(0,7,9)]),(19,[(1,4,5),(0,7,9)]),(10,[]),(7,[(1,2,3),(0,7,9)]),(23,[(1,2,3),(0,7,9)]),(12,[(1,2,3),(1,4,5),(0,7,9)]),(18,[(0,0,1),(1,4,5),(0,7,9)]),(7,[(0,0,1),(1,2,3),(0,7,9)]),(23,[(0,0,1),(1,2,3),(0,7,9)]),(8,[(0,0,1),(1,2,3)]),(12,[(1,2,3),(2,4,5),(1,13,15)]),(0,[(1,2,3),(2,4,5),(1,13,15)]),(13,[(1,2,3),(2,4,5),(1,13,15)]),(1,[(1,2,3),(2,4,5),(1,13,15)]),(3,[(0,0,1),(2,4,5),(1,13,15)]),(4,[(0,0,1),(2,4,5),(1,13,15)]),(23,[(0,0,1),(1,2,3),(1,13,15)]),(7,[(0,0,1),(1,2,3),(1,13,15)]),(8,[(0,0,1),(1,2,3),(1,13,15)]),(26,[(0,0,1),(1,2,3),(1,13,15)]),(12,[(2,4,5),(1,13,15)]),(0,[(2,4,5),(1,13,15)]),(1,[(2,4,5),(1,13,15)]),(3,[(2,4,5),(3,13,7)]),(18,[(2,4,5),(3,13,7)]),(4,[(2,4,5),(3,13,7)]),(19,[(2,4,5),(3,13,7)]),(23,[(1,2,3),(3,13,7)]),(12,[(1,2,3),(2,4,5),(3,13,7)]),(19,[(0,0,1),(2,4,5),(3,13,7)]),(4,[(0,0,1),(2,4,5),(3,13,7)]),(18,[(0,0,1),(2,4,5),(3,13,7)]),(3,[(0,0,1),(2,4,5),(3,13,7)]),(26,[(0,0,1),(1,2,3),(3,13,7)]),(7,[(0,0,1),(1,2,3),(3,13,7)]),(23,[(0,0,1),(1,2,3),(3,13,7)]),(8,[(0,0,1),(1,2,3),(3,13,7)]),(10,[(0,0,1)]),(26,[(0,0,1),(1,2,3)]),(1,[(1,2,3),(2,4,5)]),(12,[(1,2,3),(2,4,5)]),(0,[(2,4,5)]),(19,[(0,0,1),(2,4,5)]),(23,[(0,0,1),(1,2,3)]),(12,[(2,2,3),(1,14,15)]),(0,[(2,2,3),(1,14,15)]),(13,[(2,2,3),(1,14,15)]),(1,[(2,2,3),(1,14,15)]),(18,[(0,0,1),(1,14,15)]),(3,[(0,0,1),(1,14,15)]),(4,[(0,0,1),(1,14,15)]),(19,[(0,0,1),(1,14,15)]),(20,[]),(8,[(0,0,1),(2,2,3),(1,14,15)]),(26,[(0,0,1),(2,2,3),(1,14,15)]),(12,[(2,2,3),(1,14,15),(2,4,5)]),(0,[(2,2,3),(1,14,15),(2,4,5)]),(13,[(2,2,3),(1,14,15),(2,4,5)]),(1,[(2,2,3),(1,14,15),(2,4,5)]),(18,[(0,0,1),(1,14,15),(2,4,5)]),(3,[(0,0,1),(1,14,15),(2,4,5)]),(4,[(0,0,1),(1,14,15),(2,4,5)]),(19,[(0,0,1),(1,14,15),(2,4,5)]),(23,[(0,0,1),(2,2,3),(1,14,15)]),(7,[(2,2,3)]),(23,[(2,2,3)]),(8,[(2,2,3)]),(26,[(2,2,3)]),(12,[(2,2,3)]),(8,[(0,0,1),(2,2,3)]),(12,[(2,2,3),(2,4,5),(1,13,14)]),(18,[(0,0,1),(2,4,5),(1,13,14)]),(3,[(0,0,1),(2,4,5),(1,13,14)]),(8,[(0,0,1),(2,2,3),(1,13,14)]),(4,[(0,0,1),(2,4,5),(1,13,14)]),(19,[(0,0,1),(2,4,5),(1,13,14)]),(23,[(0,0,1),(2,2,3),(1,13,14)]),(7,[(0,0,1),(2,2,3),(1,13,14)]),(26,[(0,0,1),(2,2,3),(1,13,14)]),(13,[(2,2,3)]),(0,[(2,2,3)]),(26,[(0,0,1),(2,2,3)]),(12,[(2,4,5)]),(1,[(2,2,3),(2,4,5)]),(12,[(2,2,3),(2,4,5)]),(23,[(0,0,1),(2,2,3)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(12,[(1,2,3),(0,6,7)]),(3,[(1,0,1),(0,6,7)]),(18,[(1,0,1),(0,6,7)]),(0,[(1,2,3),(0,6,7)]),(1,[(1,2,3),(0,6,7)]),(12,[(1,2,3),(0,6,7),(1,4,5)]),(4,[(1,4,5),(1,0,1)]),(3,[(1,0,1),(0,6,7),(1,4,5)]),(18,[(1,0,1),(0,6,7),(1,4,5)]),(7,[(1,0,1),(1,2,3),(0,6,7)]),(8,[(1,0,1),(1,2,3),(0,6,7)]),(12,[(1,2,3),(0,6,7),(1,4,5),(0,8,9)]),(1,[(1,2,3),(0,6,7),(1,4,5),(0,8,9)]),(0,[(1,2,3),(0,6,7),(1,4,5),(0,8,9)]),(18,[(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(3,[(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(19,[(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(4,[(1,0,1),(0,6,7),(1,4,5),(0,8,9)]),(23,[(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(7,[(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(26,[(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(8,[(1,0,1),(1,2,3),(0,6,7),(0,8,9)]),(19,[(1,0,1),(0,6,7)]),(23,[(1,0,1),(1,2,3),(0,6,7)]),(26,[(1,0,1),(1,2,3),(0,6,7)]),(12,[(1,2,3),(0,6,7),(2,4,5)]),(3,[(1,0,1),(0,6,7),(2,4,5)]),(18,[(1,0,1),(0,6,7),(2,4,5)]),(23,[(1,0,1)]),(7,[(1,0,1)]),(26,[(1,0,1)]),(8,[(1,0,1)]),(3,[(1,0,1),(1,4,5)]),(4,[(1,0,1),(1,4,5)]),(7,[(1,0,1),(1,2,3)]),(8,[(1,0,1),(1,2,3)]),(5,[(1,4,5)]),(13,[(1,2,3),(2,4,5),(3,13,6)]),(8,[(1,2,3),(1,0,1)]),(1,[(1,2,3),(2,4,5),(3,13,6)]),(18,[(1,0,1),(2,4,5),(3,13,6)]),(3,[(1,0,1),(2,4,5),(3,13,6)]),(19,[(1,0,1),(2,4,5),(3,13,6)]),(4,[(1,0,1),(2,4,5),(3,13,6)]),(12,[(2,4,5),(3,13,6)]),(0,[(2,4,5),(3,13,6)]),(23,[(1,0,1),(1,2,3),(3,13,6)]),(7,[(1,0,1),(1,2,3),(3,13,6)]),(18,[(1,0,1)]),(19,[(1,0,1)]),(10,[(1,0,1)]),(26,[(1,0,1),(1,2,3)]),(13,[(1,2,3),(2,4,5)]),(3,[(1,0,1),(2,4,5)]),(23,[(1,0,1),(1,2,3)]),(13,[(2,2,3),(3,14,6)]),(1,[(2,2,3),(3,14,6)]),(18,[(1,0,1),(3,14,6)]),(3,[(1,0,1),(3,14,6)]),(12,[(2,2,3),(3,14,6)]),(0,[(2,2,3),(3,14,6)]),(8,[(1,0,1),(2,2,3),(3,14,6)]),(26,[(1,0,1),(2,2,3),(3,14,6)]),(13,[(2,2,3),(3,14,6),(2,4,5)]),(1,[(2,2,3),(3,14,6),(2,4,5)]),(12,[(2,2,3),(3,14,6),(2,4,5)]),(0,[(2,2,3),(3,14,6),(2,4,5)]),(19,[(1,0,1),(3,14,6),(2,4,5)]),(3,[(1,0,1),(3,14,6),(2,4,5)]),(18,[(1,0,1),(3,14,6),(2,4,5)]),(4,[(1,0,1),(3,14,6),(2,4,5)]),(23,[(1,0,1),(2,2,3),(3,14,6)]),(8,[(1,0,1),(2,2,3)]),(0,[(2,2,3),(2,4,5),(1,13,14)]),(18,[(1,0,1),(2,4,5),(1,13,14)]),(3,[(1,0,1),(2,4,5),(1,13,14)]),(8,[(1,0,1),(2,2,3),(1,13,14)]),(4,[(1,0,1),(2,4,5),(1,13,14)]),(19,[(1,0,1),(2,4,5),(1,13,14)]),(23,[(1,0,1),(2,2,3),(1,13,14)]),(7,[(1,0,1),(2,2,3),(1,13,14)]),(26,[(1,0,1),(2,2,3),(1,13,14)]),(19,[(2,4,5),(1,13,14)]),(26,[(1,0,1),(2,2,3)]),(19,[(1,0,1),(2,4,5)]),(13,[(2,2,3),(2,4,5)]),(18,[(1,0,1),(2,4,5)]),(23,[(1,0,1),(2,2,3)]),(4,[(2,0,1)]),(12,[(2,2,3),(1,14,17)]),(0,[(2,2,3),(1,14,17)]),(4,[(2,0,1),(1,14,17)]),(1,[(2,2,3),(1,14,17)]),(13,[(2,2,3),(1,14,17)]),(18,[(2,0,1),(1,14,17)]),(3,[(2,0,1),(1,14,17)]),(19,[(2,0,1),(1,14,17)]),(8,[(2,0,1),(2,2,3),(1,14,17)]),(26,[(2,0,1),(2,2,3),(1,14,17)]),(12,[(2,2,3),(1,14,17),(2,4,5)]),(0,[(2,2,3),(1,14,17),(2,4,5)]),(4,[(2,0,1),(1,14,17),(2,4,5)]),(1,[(2,2,3),(1,14,17),(2,4,5)]),(13,[(2,2,3),(1,14,17),(2,4,5)]),(18,[(2,0,1),(1,14,17),(2,4,5)]),(3,[(2,0,1),(1,14,17),(2,4,5)]),(19,[(2,0,1),(1,14,17),(2,4,5)]),(23,[(2,0,1),(2,2,3),(1,14,17)]),(19,[(2,0,1)]),(7,[(2,0,1)]),(23,[(2,0,1)]),(8,[(2,0,1)]),(26,[(2,0,1)]),(18,[(2,0,1)]),(8,[(2,0,1),(2,2,3)]),(10,[(2,0,1)]),(3,[(2,0,1)]),(26,[(2,0,1),(2,2,3)]),(19,[(2,0,1),(2,4,5)]),(18,[(2,0,1),(2,4,5)]),(23,[(2,0,1),(2,2,3)])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def PF : BT (Option BoundPool) := buildPoolsBT 10 WF R slicesF psF
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma gpF : goodPairs G posF negF := goodPairs_of (by decide +kernel)
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma baseF_ok : ∀ x ∈ baseF, faithful posF negF x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma WF_ok : btAll (fun x => faithful posF negF x ∧ x.1 < 2^128) WF := buildWiresBT_faithful baseF_ok
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma autosF_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G = G) autosF := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma slicesF_ok : btAll (fun o => ∀ p, o = some p → Slice R G p.1 p.2) slicesF :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R G p.1 p.2) (forall_cons (fun _ h => by cases h; exact cut_0_1) (forall_cons (fun _ h => by cases h; exact cut_0_2) (forall_cons (fun _ h => by cases h; exact cut_0_3) (forall_cons (fun _ h => by cases h; exact cut_0_4) (forall_cons (fun _ h => by cases h; exact cut_0_8) (forall_cons (fun _ h => by cases h; exact cut_0_10) (forall_cons (fun _ h => by cases h; exact cut_0_12) (forall_cons (fun _ h => by cases h; exact cut_0_16) (forall_cons (fun _ h => by cases h; exact cut_0_32) (forall_cons (fun _ h => by cases h; exact cut_0_34) (forall_cons (fun _ h => by cases h; exact cut_0_40) (forall_cons (fun _ h => by cases h; exact cut_0_48) (forall_cons (fun _ h => by cases h; exact cut_1_0) (forall_cons (fun _ h => by cases h; exact cut_2_0) (forall_cons (fun _ h => by cases h; exact cut_2_8) (forall_cons (fun _ h => by cases h; exact cut_2_32) (forall_cons (fun _ h => by cases h; exact cut_2_40) (forall_cons (fun _ h => by cases h; exact cut_2_48) (forall_cons (fun _ h => by cases h; exact cut_4_0) (forall_cons (fun _ h => by cases h; exact cut_8_0) (forall_cons (fun _ h => by cases h; exact cut_8_4) (forall_cons (fun _ h => by cases h; exact cut_8_32) (forall_cons (fun _ h => by cases h; exact cut_8_34) (forall_cons (fun _ h => by cases h; exact cut_16_0) (forall_cons (fun _ h => by cases h; exact cut_16_10) (forall_cons (fun _ h => by cases h; exact cut_16_12) (forall_cons (fun _ h => by cases h; exact cut_32_0) (forall_cons (fun _ h => by cases h; exact cut_32_10) (forall_cons (fun _ h => by cases h; exact cut_32_12) (forall_cons (fun _ h => by cases h; exact cut_32_16) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma PF_ok : btAll (fun o => ∀ c, o = some c → ValidPool R G c) PF := buildPoolsBT_sound slicesF_ok
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_init : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G (5 - 1) xs.toFinset) bk_init := trivial
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_5 : List NodeSpec := [([15,18,10,11],[30,31,32],[])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_5 : checkNodesBT WF G fmaskF PF autosF bk_init 5 ns_5 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_5 : BT (List (List Nat)) := buildBucketsBT WF ns_5
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 5 xs.toFinset) bk_5 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_init_ok chk_5
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_6 : List NodeSpec := [([15,8,10,11,9],[28,29,25,26,33],[0]),([15,18,10,4,5],[38,39,40,41,32,42],[0]),([15,18,8,10,4,5],[20,43,38,42,21,44,34,25,39,40,41,32,26],[])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_6 : checkNodesBT WF G fmaskF PF autosF bk_5 6 ns_6 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_6 : BT (List (List Nat)) := buildBucketsBT WF ns_6
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 6 xs.toFinset) bk_6 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_5_ok chk_6
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_7 : List NodeSpec := [([15,8,10,11,4,5],[23,24,25,22,26,27,34],[0]),([15,8,10,4,5,9],[35,36,34,37,25,27,22],[0]),([13,15,8,10,4,5],[27,45,22,46,47],[]),([15,6,10,7,11,9],[55,56,57,58,59,53],[0,11,42]),([15,19,10,7,4,5],[64,65,33,66,67],[0,11]),([15,20,2,3,4,5],[78,79,80,81,82,83,84,85,86],[]),([15,18,2,3,4,5],[138,139,140,39,141,142,143,144,145],[0,11]),([15,18,8,2,3,4,5],[126,146,138,145,127,21,134,136,139,140,39,141,142,143,144,26],[0])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_7 : checkNodesBT WF G fmaskF PF autosF bk_6 7 ns_7 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_7 : BT (List (List Nat)) := buildBucketsBT WF ns_7
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 7 xs.toFinset) bk_7 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_6_ok chk_7
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_8 : List NodeSpec := [([15,8,10,4,5],[20,21,22],[0,1]),([15,6,10,7,11,4,5],[49,50,51,52,53,54,60],[0]),([15,6,10,7,4,5,9],[61,62,63,58,68,60,53],[0,30]),([13,15,6,10,7,4,5],[54,58,19,69,70,13,71,53,60],[0]),([15,6,2,3,4,12,5],[76,77,87,88,89,13,17],[0]),([15,19,10,2,3,4,5],[97,65,98,33,99,100,101,102,103],[0,11]),([21,15,6,2,3,4,5],[0,106,107,1,70,108],[]),([15,6,22,2,3,4,5],[112,113,13,114,16,115,12,116,117,17,118,119,120,121],[]),([15,8,2,3,4,5,9],[130,131,132,36,133,134,135,136,137,22],[0,11]),([13,15,8,2,3,4,5],[137,147,22,46,128,127,148],[0]),([15,6,2,3,23,4,5],[153,154,66,155,12,156,157],[0,30,40]),([15,6,2,3,24,4,5],[160,161,162,163,16,164,12,165,17,166,14,167,168,169],[]),([25,15,6,2,3,4,5],[0,174,71,1,175,176],[]),([0,1,2,26,3,4,5],[209,210,211,212,182,213,5,214,215,216,7,217,9,218,219,220],[40]),([0,1,2,26,16,3,4,5],[188,221,213,214,185,209,210,186,211,212,8,220,198,197,215,216,217,218,219,200],[]),([0,1,18,2,3,4,5],[432,138,433,0,434,3,435,5,436,437,438,7,439,9,440,441,442],[0,30,40]),([0,1,18,8,2,3,4,5],[432,138,126,434,425,433,8,442,423,443,444,445,435,436,437,438,439,440,441,26],[0,30])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_8 : checkNodesBT WF G fmaskF PF autosF bk_7 8 ns_8 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_8 : BT (List (List Nat)) := buildBucketsBT WF ns_8
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 8 xs.toFinset) bk_8 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_7_ok chk_8
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_9 : List NodeSpec := [([15,6,10,7,4,5],[18,19,48,12],[0,1]),([15,6,10,2,3,11,4,5],[73,74,52,75,90,17,15,91,92,93,94],[0,11]),([15,6,10,2,3,4,5,9],[95,96,104,68,105,14,15,109,110,13,94,92],[0,11]),([13,15,6,10,2,3,4,5],[93,104,11,111,70,12,110,72,92,122,14,15,123,94],[0]),([15,8,2,3,4,5],[126,127,128,21,129,22],[0,11,1]),([15,6,2,3,7,4,5,9],[149,150,63,151,109,68,152,110],[0,11]),([13,15,6,2,3,7,4,5],[158,151,125,159,110,72,13,12,71,170,123,171,172,17],[0]),([13,14,15,6,2,3,4,5],[16,173,71,13,177,178,179,110,72,180,171,14,15,123,181],[0]),([0,1,2,16,3,11,4,5],[192,193,194,195,196,197,189,188,198,199,190,200],[40]),([0,1,2,16,3,4,5,9],[202,203,204,205,206,198,207,197,208,188,189,190],[0,40]),([13,0,1,2,16,3,4,5],[208,189,188,184,185,187,186,222,190,223,224,225,226,227],[]),([27,0,1,10,2,3,4,5],[11,252,230,253,254,255,10,256,5,257,258,190,259,3,260,261,231,262,263],[30]),([28,0,1,10,2,3,4,5],[11,270,230,271,10,272,273,5,274,222,258,3,275,231,276,277,278,279],[30]),([29,0,1,2,3,4,5,9],[295,296,297,298,299,300,301,302,303,201,304,305,7,306,6,307,9,308,8,309,259,48,290],[40]),([13,29,0,1,2,3,4,5],[8,309,222,48,259,290,293,292,294,308,226,310,311,312,313,314,315,316,317,227,318,319,7,306],[]),([15,0,1,2,3,23,4,5],[153,154,331,332,333,334,335,259,66,336,337,338,339,183,340,341],[0,30,40]),([28,0,1,2,3,7,4,5],[125,343,322,344,124,345,346,3,275,2,347,5,274,4,348,258,222,323,349,350,351,352,353,354,355],[30]),([15,0,1,2,3,24,4,5],[160,161,356,357,358,359,335,222,360,361,362,363,236,364,183,365,237,366,234,367,368,369],[0]),([13,30,0,1,2,3,4,5],[8,386,222,385,48,378,377,380,381,387,226,388,311,389,315,390,391,227,392,393,394,395,7,396],[]),([25,15,0,1,2,3,4,5],[0,174,222,335,182,403,183,404,236,405,406,233,407,408,237,409,410,411],[0]),([0,1,8,2,3,4,5,9],[426,130,427,428,429,430,431,424,425,22],[0,30,40]),([13,0,1,8,2,3,4,5],[431,424,421,425,126,222,22,46,422,423,446,315,447,448],[0,30]),([0,1,31,2,3,7,4,5],[458,459,460,461,462,463,464,465,466,467,468,222,98],[30]),([13,0,1,32,2,3,4,5],[482,481,480,477,476,222,22,385,478,483,484,485,311,486,315,487,227,488,282,489,490,491,7,492],[]),([25,0,1,6,2,3,4,5],[182,403,325,494,0,174,1,176,335,222,470,495,452,496,497,420,498,499,451,500,501,502,503],[0]),([13,33,0,1,2,3,4,5],[8,518,222,385,22,511,510,514,515,519,315,520,311,521,522,226,523,524,227,525,526,527,7,528],[])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_9 : checkNodesBT WF G fmaskF PF autosF bk_8 9 ns_9 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_9 : BT (List (List Nat)) := buildBucketsBT WF ns_9
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 9 xs.toFinset) bk_9 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_8_ok chk_9
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_10 : List NodeSpec := [([15,6,10,2,3,4,5],[10,11,12,13,14,15,16,17,72],[0,1]),([15,6,2,3,7,4,5],[124,125,48,72,12,110,15,14,17,16],[0,11,1]),([14,15,6,2,3,4,5],[13,48,1,22,12,14,15,16,17,72],[11,0,1]),([0,1,2,16,3,4,5],[183,184,185,186,187,188,189,7,190,6,9,8],[0,1]),([15,0,1,10,2,3,11,4,5],[73,74,239,191,240,241,231,229,242,243,244,245,237,235,246,247,248,249],[0,11,42,30,40]),([15,0,1,10,2,3,4,5,9],[95,96,250,201,251,228,229,230,231,104,264,265,11,266,267,234,235,268,269,233,249,247],[0,30,40]),([13,15,0,1,10,2,3,4,5],[230,248,104,10,265,232,280,183,269,238,247,281,282,283,228,229,284,285,234,235,286,249],[0,30]),([29,0,1,2,3,4,5],[1,287,4,288,289,290,0,291,292,5,293,294,7,48,6,9,8],[11,0,1]),([15,0,1,2,3,7,4,5,9],[149,150,326,251,297,201,63,320,321,322,323,151,327,328,329,295,125,268,266,330,269],[0,11,30,40]),([13,15,0,1,2,3,7,4,5],[322,342,151,124,329,324,269,238,233,183,370,371,372,282,283,320,321,373,374,226,286,375,376,237],[0,30]),([30,0,1,2,3,4,5],[1,377,4,378,0,379,380,5,381,382,383,384,7,385,6,9,8],[11,0,1]),([13,14,15,0,1,2,3,4,5],[236,402,370,233,177,412,413,401,269,238,414,374,415,375,234,235,416,282,283,397,398,417,286,418],[0,11]),([0,1,8,2,3,4,5],[421,126,420,422,423,424,425,7,22,6,9,8],[0,30,40,1]),([0,1,6,2,3,7,4,5,9],[327,149,453,454,328,455,456,329,295,125,457],[0,11,30,42,40]),([13,0,1,6,2,3,7,4,5],[456,329,324,125,124,159,419,469,420,470,471,472,373,473,474,374,475,323,451],[0,30]),([0,1,32,2,3,4,5],[476,420,477,478,479,480,481,7,385,6,8,9],[40,11,0,1]),([13,14,0,1,6,2,3,4,5],[452,493,471,420,413,401,178,412,179,419,469,504,374,415,505,450,449,417,506,507,508,227,400],[0,11]),([33,0,1,2,3,4,5],[0,510,4,511,512,1,513,514,5,515,516,517,7,385,6,9,8],[40,0,1]),([13,14,17,0,1,2,3,4,5],[532,535,536,509,179,178,413,401,537,534,538,374,415,539,530,531,506,282,283,397,398,417,540,541],[42,11,0])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_10 : checkNodesBT WF G fmaskF PF autosF bk_9 10 ns_10 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_10 : BT (List (List Nat)) := buildBucketsBT WF ns_10
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_10_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 10 xs.toFinset) bk_10 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_9_ok chk_10
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_11 : List NodeSpec := [([15,6,2,3,4,5],[0,1],[0,4,2,5,3,6,7,9,8,10,11,12]),([15,0,1,10,2,3,4,5],[10,11,190,5,3,228,229,230,231,232,183,233,234,235,236,237,238],[0,30,1]),([15,0,1,2,3,7,4,5],[124,125,2,3,4,5,48,320,321,322,323,324,325,1,238,183,269,235,234,237,236],[0,30,11,1]),([14,15,0,1,2,3,4,5],[4,233,48,0,325,182,183,234,235,236,237,178,2,3,397,398,399,400,401,238],[0,11,1]),([0,1,6,2,3,7,4,5],[324,124,419,420,325,329,1,125,321,320,323,322,449,450,451,452],[0,30,40,1]),([14,0,1,6,2,3,4,5],[420,325,182,1,0,22,470,450,449,452,451,401,412,469,413,5,398,397,400,399],[0,40,11,1]),([14,17,0,1,2,3,4,5],[4,509,22,1,325,182,529,530,531,532,533,412,2,3,397,398,399,400,401,534],[0,40,1])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_11 : checkNodesBT WF G fmaskF PF autosF bk_10 11 ns_11 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_11 : BT (List (List Nat)) := buildBucketsBT WF ns_11
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_11_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 11 xs.toFinset) bk_11 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_10_ok chk_11
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_12 : List NodeSpec := [([15,0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,182],[0,4,2,5,3,6,7,9,8,10,11,12]),([0,1,6,2,3,4,5],[182,0,325,1,3,2,5,4,7,6,9,8],[0,30,4,31,2,5,32,3,6,36,7,9,37,8,10,40,11,12]),([17,0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,182],[30,0,4,31,2,5,32,3,6,36,9,7,37,10,8,40,11,12])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_12 : checkNodesBT WF G fmaskF PF autosF bk_11 12 ns_12 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_12 : BT (List (List Nat)) := buildBucketsBT WF ns_12
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_12_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 12 xs.toFinset) bk_12 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_11_ok chk_12
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def ns_13 : List NodeSpec := [([0,1,2,3,4,5],[],[0,17,13,18,14,19,15,20,16,21,22,26,23,27,24,28,25,29,30,33,31,34,32,35,36,38,37,39,40,41])]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma chk_13 : checkNodesBT WF G fmaskF PF autosF bk_12 13 ns_13 = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def bk_13 : BT (List (List Nat)) := buildBucketsBT WF ns_13
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma bk_13_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G 13 xs.toFinset) bk_13 :=
  buildBucketsBT_sound (by decide) gpF WF_ok PF_ok autosF_ok bk_12_ok chk_13
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma rootF_ok : forestRootCheck R G [(VAR 0,23,22),(VAR 1,23,21),(VAR 2,29,25),(VAR 3,29,21),(VAR 4,53,37),(VAR 5,39,7)] = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma rootF_in : bucketContainsBT bk_13 R = true := by decide +kernel
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
lemma floorF : Lower R G 14 := lower_of_forestBT rootF_ok bk_13_ok rootF_in
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def wit : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0,1]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0,1]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6,2]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6,2]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7,9]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7,9]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11,3]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12,4]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8,13]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12,4]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10,15]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16,14]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16,14]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17,5]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18,19]⟩]
set_option maxRecDepth 500000 in set_option maxHeartbeats 0 in
def wo : Nat := 20
lemma wit_mono : PEqualNP.MetaComplexity.Monotone2 ⟨wit, wo⟩ := by intro g hg; simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma wit_eval : ∀ r : Row, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput6 r)) = ((4276676736 * 2 ^ 32 + 3900735488) ||| ((4276676736 * 2 ^ 32 + 3900735488) <<< 64)).testBit r.val := by decide +kernel
lemma root_eq : G = ((4276676736 * 2 ^ 32 + 3900735488) ||| ((4276676736 * 2 ^ 32 + 3900735488) <<< 64)) := by decide
lemma low_root : Lower (varsOf 63) ((4276676736 * 2 ^ 32 + 3900735488) ||| ((4276676736 * 2 ^ 32 + 3900735488) <<< 64)) 14 := root_eq ▸ floorF
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def MonoLive (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 2 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ MonoLive T k (insert (bin d a b) U)

lemma monoLive_live {T k S} (h : MonoLive T k S) : Live T k S := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact ⟨U, a, b, d, by omega, rfl, ha, hb, hab, hf, ih tail⟩

lemma monoLive_sep {T k S} (h : MonoLive T k S) {p n : Nat}
    (hp : T.testBit p = true) (hn : T.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hp, hn⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, vp, vn⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [testBit_bin] at vp vn
      have pair : (a.testBit p = true ∧ a.testBit n = false) ∨
          (b.testBit p = true ∧ b.testBit n = false) := by
        revert vp vn
        interval_cases d <;> cases a.testBit p <;> cases a.testBit n <;>
          cases b.testBit p <;> cases b.testBit n <;> decide
      rcases pair with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), vp, vn⟩

def MonoPriced (w : List SWire) (z : Nat) : Prop :=
  simple w z ∨ ∃ d < 2, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b

lemma monoPriced_bin (w : List SWire) {d a b : Nat} (hd : d < 2)
    (pa : simple w a) (pb : simple w b) : MonoPriced w (bin d a b) := by
  by_cases h : a = 0 ∨ b = 0 ∨ a = b
  · rcases bin_eq_cases d a b (by omega) h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨d, hd, a, pa.resolve_left h.1, b, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩

def MonoWire (a : SWire) : Prop := a.1 = false ∨ a.2 = 0

lemma monoBinary_gate (w : List SWire) (join : Bool) (a b : SWire)
    (ha : MonoWire a) (hb : MonoWire b) (pa : simple w a.2) (pb : simple w b.2) :
    let out := if join then swJoin a b else swMeet a b
    MonoWire out ∧ MonoPriced w out.2 := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have p0 : MonoPriced w 0 := Or.inl (Or.inl rfl)
  have px : MonoPriced w x := Or.inl pa
  have py : MonoPriced w y := Or.inl pb
  have pand := monoPriced_bin w (d := 0) (by decide) pa pb
  have por := monoPriced_bin w (d := 1) (by decide) pa pb
  cases s <;> cases t <;> cases join <;>
    simp_all [MonoWire, swJoin, swMeet, swFlip, opIdx, bin]

lemma monoGate_step (w : List SWire) (hw : ∀ u ∈ w, MonoWire u)
    (g : Gate) (hg : g.op = .and ∨ g.op = .or) :
    MonoWire (swGate w g) ∧ MonoPriced w (swGate w g).2 := by
  have arg (i : Nat) : MonoWire (w.getD i swZero) := by
    simp only [List.getD_eq_getElem?_getD]
    cases e : w[i]? with
    | none => exact Or.inl rfl
    | some u => exact hw u (List.mem_of_getElem? e)
  obtain ⟨op, xs⟩ := g
  rcases hg with rfl | rfl
  · rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact ⟨Or.inr rfl, Or.inl (Or.inl rfl)⟩
    · exact ⟨arg i, Or.inl (get_simple w i)⟩
    · exact monoBinary_gate w false _ _ (arg i) (arg j) (get_simple w i) (get_simple w j)
  · rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact ⟨Or.inl rfl, Or.inl (Or.inl rfl)⟩
    · exact ⟨arg i, Or.inl (get_simple w i)⟩
    · exact monoBinary_gate w true _ _ (arg i) (arg j) (get_simple w i) (get_simple w j)

lemma pull_monoLive {T k S w z} (h : MonoLive T k S) (op : MonoPriced w z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + 1 ∧ MonoLive T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero (monoLive_live h) 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : MonoLive T k (insert (bin d a b) U) := by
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
        exact ⟨k + 1, insert a (insert b U), le_rfl,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩

lemma extract_monoLive {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (hw : ∀ u ∈ w, MonoWire u)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.length ∧ MonoLive T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, le_rfl, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    have ⟨hnew, hcost⟩ := monoGate_step w hw g (hm g List.mem_cons_self)
    have hw' : ∀ u ∈ w ++ [swGate w g], MonoWire u := by
      intro u hu
      rcases List.mem_append.mp hu with old | new
      · exact hw u old
      · rw [List.mem_singleton.mp new]; exact hnew
    obtain ⟨k, S, lim, h, sub⟩ := ih _ (fun v hv => hm v (List.mem_cons_of_mem _ hv)) hw' found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_monoLive h hcost sub'
    exact ⟨l, V, cost.trans (Nat.succ_le_succ lim), hl, raw⟩

lemma monotone_root {C : Circuit} (hm : Monotone2 C)
    (he : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (18368186720584761344 : Nat).testBit (tableIndex x)) :
    ∃ k ≤ C.size, MonoLive G k R.toFinset := by
  let seeds : List SWire := R.map fun v => (false, v)
  let final := swExec C.gates seeds
  let out := final.getD C.output swZero
  have shape (g : Gate) (hg : g ∈ C.gates) : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := hm g hg
  have legal (g : Gate) (hg : g ∈ C.gates) : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    ⟨(shape g hg).1.imp_right Or.inl, (shape g hg).2⟩
  have seedval : ∀ r : Row, seeds.map (swRead r.val) = List.ofFn (evalInput6 r) := by decide +kernel
  have tab : ∀ r : Row, (18368186720584761344 : Nat).testBit (tableIndex (evalInput6 r)) = G.testBit r.val := by decide +kernel
  have hev (r : Row) : swRead r.val out = G.testBit r.val := by
    have h := (swRead_get r.val final C.output).symm
    rw [show final = swExec C.gates seeds from rfl, swExec_read r.val C.gates seeds legal, seedval] at h
    exact h.trans ((he (evalInput6 r)).trans (tab r))
  have rootOK := rootF_ok
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at rootOK
  have hb : ∀ u ∈ seeds, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact checkRoots_sound rootOK.1.2 v hv
  have ho : out.2 < 2^128 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[C.output]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt C.gates seeds hb a (List.mem_of_getElem? eq)
  have ⟨hG, hlt, hbit⟩ := checkProper_sound rootOK.1.1
  have hout : out.1 = false := by simpa only [swRead, Fin.val_zero, ho.2, hbit, Bool.bne_false] using hev 0
  have eq : out.2 = G := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 128
    · simpa [swRead, hout] using hev ⟨i, hi⟩
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 128 ≤ i by omega)
      rw [Nat.testBit_eq_false_of_lt (ho.1.trans_le hpow), Nat.testBit_eq_false_of_lt (hlt.trans_le hpow)]
  have found : G ∈ reps final := eq ▸ (get_simple final C.output).resolve_left (eq.symm ▸ hG)
  have init : ∀ u ∈ seeds, MonoWire u := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    exact Or.inl rfl
  obtain ⟨k, S, hk, run, sub⟩ := extract_monoLive hG C.gates seeds (fun g hg => (shape g hg).1) init found
  have subR : ∀ a ∈ S, a ∈ R := by simpa [reps, seeds, List.map_map, Function.comp_def] using sub
  have full : S = R.toFinset := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨subR a, fun ha => raw_required (monoLive_live run) R a subR ?_⟩
    obtain ⟨⟨_, r, s⟩, _, rfl, hess⟩ := rootOK.2 a ha
    exact checkEss1_sound hess
  exact ⟨k, hk, full ▸ run⟩

end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15

def MonoImpossible (T cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬MonoLive T k S

lemma monoLive_renameW {T k S} (h : MonoLive T k S) (hS : ∀ a ∈ S, a < 2^128) (f : Row → Row)
    (onto : Function.Surjective f) : MonoLive (renameW f T) k (S.image (renameW f)) := by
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

lemma monoRotate {T n : Nat} {ws : List Nat} (hi : MonoImpossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^128) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^128) :
    MonoImpossible T n (ws.map (permWord swaps)).toFinset := by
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
  have run' := monoLive_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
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

def monoDsep (x : Decor) : Nat := x.2.1 ^^^ (x.2.1 &&& x.2.2)
def monoCoverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (monoDsep a) c) (0, 0, 0)
lemma monoCov_perm {l r : List Decor} (h : l.Perm r) : monoCoverage l = monoCoverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (monoDsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
lemma monoCov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (monoCoverage (delOne ws a k)).1 = if k then (monoCoverage ws).1 else takeOne (monoCoverage ws) (monoDsep a) := by
  cases k
  · change (monoCoverage (ws.erase a)).1 = _
    rw [monoCov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
lemma monoCov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (monoCoverage (delTwo ws a b ka kb)).1 = restCov (monoCoverage ws) (monoDsep a) (monoDsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (monoCoverage ((ws.erase a).erase b)).1 = takeTwo (monoCoverage ws) _ _
    rw [monoCov_perm hp]
    exact (cov_two _ _ _).symm
  · exact monoCov_delOne a ha false
  · exact monoCov_delOne b hb false
  · rfl
lemma monoCov_testBit (ws : List Decor) (i : Nat) :
    (monoCoverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (monoDsep x).testBit i = true := by
  induction ws with
  | nil => simp [monoCoverage]
  | cons a ws ih =>
    change (monoDsep a ||| (monoCoverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
lemma monoCov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : MonoLive T k (ws.map Prod.fst).toFinset) :
    ((monoCoverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    obtain ⟨v, hv, hpos, hneg⟩ := monoLive_sep h hp hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (monoDsep x).testBit i = true := by
      simp only [monoDsep, Nat.testBit_xor, Nat.testBit_and, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      rw [hpos, hneg]
      rfl
    have hc := (monoCov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]

lemma monoEnum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 2, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      MonoImpossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    MonoImpossible T cap ws.toFinset := by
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
    have hnz : bin d a b ≠ 0 := live_nonzero (monoLive_live tail) _ (Finset.mem_insert_self _ _)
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
    have sc := live_size (monoLive_live tail)
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)

def monoEvalMove (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (close : List Nat → Bool)
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (monoDsep a) (monoDsep b) ka kb
    if ((rs ||| monoDsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      close (bin d a.1 b.1 :: rest)
def monoTestPair (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (close : List Nat → Bool) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := monoEvalMove cap n fmask ws cov fpools close d a b z
  go false false && go true false && go false true && go true true
def monoTestAll (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (close : List Nat → Bool) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1].all (monoTestPair cap n fmask ws cov fpools close a b)) &&
      monoTestAll cap n fmask ws cov fpools close bs
lemma monoEvalMove_sound {raw T pos neg ws fpools close cap a b d ka kb}
    (_hT : T < 2^128) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^128)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 2)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hClose : ∀ xs : List Nat, (∀ x ∈ xs, x < 2^128) → close xs = true → MonoImpossible T (cap - 1) xs.toFinset)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : monoEvalMove cap ws.length (fullMask pos.length) ws (monoCoverage ws) fpools close d a b (dbin d a b) ka kb = true) :
    MonoImpossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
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
  have hsz := live_size (monoLive_live h)
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := monoCov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (monoCoverage (z :: rest)).1 = restCov (monoCoverage ws) (monoDsep a) (monoDsep b) ka kb ||| monoDsep z := by
    change monoDsep z ||| (monoCoverage rest).1 = _
    rw [monoCov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (monoCoverage ws) (monoDsep a) (monoDsep b) ka kb ||| monoDsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold monoEvalMove at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk (monoLive_live h)
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact hClose child hltc test k hk h
lemma monoTestAll_pair {cap n fmask ws cov fpools close l}
    (h : monoTestAll cap n fmask ws cov fpools close l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 2, monoTestPair cap n fmask ws cov fpools close a b d = true) ∨
    (∀ d < 2, monoTestPair cap n fmask ws cov fpools close b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [monoTestAll, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
lemma monoNode_sound {raw T pos neg ws fpools close cap}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^128) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hClose : ∀ xs : List Nat, (∀ x ∈ xs, x < 2^128) → close xs = true → MonoImpossible T (cap - 1) xs.toFinset)
    (checks : cap = 0 ∨ monoTestAll cap ws.length (fullMask pos.length) ws (monoCoverage ws) fpools close ws = true) :
    MonoImpossible T cap (ws.map Prod.fst).toFinset := by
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
  apply monoEnum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 2) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : monoTestPair cap ws.length (fullMask pos.length) ws (monoCoverage ws) fpools close x y d' = true) :
      MonoImpossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : monoEvalMove cap ws.length (fullMask pos.length) ws (monoCoverage ws) fpools close d' x y (dbin d' x y) k1 k2 = true := by
      simp only [monoTestPair, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact monoEvalMove_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hClose hnz' hfr' hem
  rcases monoTestAll_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d (by omega)]
    have hfl : flipOp d < 2 := by interval_cases d <;> decide
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d (by omega) a.1 b.1 ▸ hnz) (bin_comm_flip d (by omega) a.1 b.1 ▸ hfr) (hh _ hfl)

end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofPos : List Nat := [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofNeg : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofWords : BT Decor := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xfffff00000ffffffffff00000fffffffffffffff00000ffffffffffffffffffff,0x12cb712cb712cb712cb712cb712cb712cb712cb712cb712cb712cb712cb712cb712cb712cb7)) (.leaf (0xe888e888e8880000e888e888e8880000,0xfffffffffffffffffffffffffffffffffffffffffffff00000,0x4100041000410004100041000410004100041000410004100041000410004100041000410))) (.node (.leaf (0xfffffffff000f000fffffffff000f000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffff,0xffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0cffe0c)) (.leaf (0xffff000088880000ffff000088880000,0xffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffff00000,0xf0010f0010f0010f0010f0010f0010f0010f0010f0010f0010f0010f0010f0010f0010f0010)))) (.node (.node (.leaf (0xeeeeeeeeeeee0000eeeeeeeeeeee0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x37df037df037df037df037df037df037df037df037df037df037df037df037df037df037df0)) (.leaf (0xfffffff000000000fffffff000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0xff800ff800ff800ff800ff800ff800ff800ff800ff800ff800ff800ff800ff800ff800ff800))) (.leaf (0xfee8f888fee8f888fee8f888fee8f888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x87ff087ff087ff087ff087ff087ff087ff087ff087ff087ff087ff087ff087ff087ff087ff)))) (.node (.node (.node (.leaf (0xf888f888f8880000f888f888f8880000,0xfffff00000000000000000000fffffffffffffffffffffffffffffffffffffffffffff00000,0x86100861008610086100861008610086100861008610086100861008610086100861008610)) (.leaf (0xf8888888f8888888f8888888f8888888,0xfffff00000000000000000000fffff0000000000fffffffffffffffffffffffffffffffffff,0x6130061300613006130061300613006130061300613006130061300613006130061300613))) (.node (.leaf (0xffffeee8ffff8888ffffeee8ffff8888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3f7ff3)) (.leaf (0xfff0eee0fff0eee0fff0eee0fff0eee0,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xc7befc7befc7befc7befc7befc7befc7befc7befc7befc7befc7befc7befc7befc7befc7bef)))) (.node (.node (.leaf (0xffffffffeee00000ffffffffeee00000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0ffde0)) (.leaf (0xfafafa0088888800fafafa0088888800,0xfffff00000fffffffffffffffffffffffffffffffffff000000000000000fffffffffffffff,0x5a0125a0125a0125a0125a0125a0125a0125a0125a0125a0125a0125a0125a0125a0125a012))) (.leaf (0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8,0xfffff0000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f49e7f))))) (.node (.node (.node (.node (.leaf (0xf000f000f000f000f000f000f000f000,0xfffff0000000000000000000000000ffffffffff0000000000ffffffffff0000000000fffff,0x820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c)) (.leaf (0xeeeeeeeeeeeee000eeeeeeeeeeeee000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc37dfc))) (.node (.leaf (0xffffeee0ffff0000ffffeee0ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0f7bf0)) (.leaf (0xccc0ccc0ccc00000ccc0ccc0ccc00000,0xfffff00000fffff0000000000fffff00000fffffffffffffff00000ffffffffff00000,0x51400514005140051400514005140051400514005140051400514005140051400514005140)))) (.node (.node (.leaf (0xffffffffeeee0000ffffffffeeee0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0ffdf0)) (.leaf (0xfafa0000fafa0000fafa0000fafa0000,0xfffff00000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000,0x502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0502f0))) (.leaf (0xffffffffeee0e000ffffffffeee0e000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffdecffdecffdecffdecffdecffdecffdecffdecffdecffdecffdecffdecffdecffdecffdec)))) (.node (.node (.node (.leaf (0xeee0e880e880e880eee0e880e880e880,0xffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f)) (.leaf (0xeee8eee8eee8eee8eee8eee8eee8eee8,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7dff07dff07dff07dff07dff07dff07dff07dff07dff07dff07dff07dff07dff07dff07dff))) (.leaf (0xeee0e880e000e000eee0e880e000e000,0xffffffffffffffffffff00000ffffffffffffffffffffffffffffff0000000000fffff,0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c))) (.node (.node (.leaf (0xfff0888000000000fff0888000000000,0xfffffffffffffffffffffffff000000000000000ffffffffff0000000000000000000000000,0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000)) (.leaf (0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xfffff00000ffffffffff00000fffffffffffffff00000fffffffffffffff00000,0x12cb012cb012cb012cb012cb012cb012cb012cb012cb012cb012cb012cb012cb012cb012cb0))) (.leaf (0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0,0xffffffffffffffffffffffffffffffffffffffff00000fffffffffffffff00000ffffffffff,0xf9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6df9a6d)))))) (.node (.node (.node (.node (.node (.leaf (0xffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000,0xf03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0f03f0)) (.leaf (0xe888e888e8888888e888e888e8888888,0xffffffffffffffffffffffffffffffffffffffffffffffffff,0x4130041300413004130041300413004130041300413004130041300413004130041300413))) (.node (.leaf (0xeeeeeeeee000e000eeeeeeeee000e000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffff,0x37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c37c0c)) (.leaf (0xeeeceeeceeeceeeceeeceeeceeeceeec,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff27dff)))) (.node (.node (.leaf (0xeee0eee000000000eee0eee000000000,0xffffffffffffffffffff00000ffffffffffffffffffff0000000000000000000000000,0x78000780007800078000780007800078000780007800078000780007800078000780007800)) (.leaf (0xf800f800f800f800f800f800f800f800,0xfffff0000000000000000000000000fffffffffffffff00000fffffffffffffff00000fffff,0x820e0820e0820e0820e0820e0820e0820e0820e0820e0820e0820e0820e0820e0820e0820e))) (.leaf (0xfee8f888f000f000fee8f888f000f000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffff,0x860c0860c0860c0860c0860c0860c0860c0860c0860c0860c0860c0860c0860c0860c0860c)))) (.node (.node (.node (.leaf (0xfff0fff0fff00000fff0fff0fff00000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0xcfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0cfbe0)) (.leaf (0xe888e000e888e000e888e000e888e000,0xfffffffffffffff0000000000fffffffffffffffffffffffff,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c))) (.leaf (0xfee0f880fee0f880fee0f880fee0f880,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x83ef083ef083ef083ef083ef083ef083ef083ef083ef083ef083ef083ef083ef083ef083ef))) (.node (.node (.leaf (0xffffffffffff8888ffffffffffff8888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3)) (.leaf (0xfaaafaaafaaafaaafaaafaaafaaafaaa,0xfffff00000fffff00000fffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf1aebf))) (.leaf (0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0,0xffffffffff00000ffffffffff00000fffffffffffffff00000ffffffffff,0x186d0186d0186d0186d0186d0186d0186d0186d0186d0186d0186d0186d0186d0186d0186d))))) (.node (.node (.node (.node (.leaf (0xf888f888f888f888f888f888f888f888,0xfffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff,0x861f0861f0861f0861f0861f0861f0861f0861f0861f0861f0861f0861f0861f0861f0861f)) (.leaf (0xfffff888f000f000fffff888f000f000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffff,0xf860cf860cf860cf860cf860cf860cf860cf860cf860cf860cf860cf860cf860cf860cf860c))) (.node (.leaf (0xfffff888fffff888fffff888fffff888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87ff)) (.leaf (0x80808080808080808080808080808080,0xfffff000000000000000ffffffffff,0x10000100001000010000100001000010000100001000010000100001000010000100001)))) (.node (.node (.leaf (0xeee00000eee00000eee00000eee00000,0xffffffffffffffffffff0000000000000000000000000ffffffffffffffffffff00000,0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0)) (.leaf (0xfafafafa88888888fafafafa88888888,0xfffff00000ffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffff,0x5bc135bc135bc135bc135bc135bc135bc135bc135bc135bc135bc135bc135bc135bc135bc13))) (.leaf (0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0,0xfffffffffffffffffffffffffffffffffff00000ffffffffffffffffffffffffffffff,0x319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd319fd)))) (.node (.node (.node (.leaf (0xfee0fee0fee0f000fee0fee0fee0f000,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xfbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec0fbec)) (.leaf (0xeeeeeee0eeee0000eeeeeee0eeee0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0379f0))) (.leaf (0xeee88888eee88888eee88888eee88888,0xfffffffffffffffffffffffff0000000000fffffffffffffffffffffffffffffffffff,0x5f3005f3005f3005f3005f3005f3005f3005f3005f3005f3005f3005f3005f3005f3005f3))) (.node (.node (.leaf (0xffffffffeee08880ffffffffeee08880,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3ffde3)) (.leaf (0xf888f888f888f000f888f888f888f000,0xfffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff,0x861c0861c0861c0861c0861c0861c0861c0861c0861c0861c0861c0861c0861c0861c0861c))) (.leaf (0xf0f0f0f0f0f00000f0f0f0f0f0f00000,0xfffff0000000000ffffffffff00000ffffffffff00000fffffffffffffff00000fffff00000,0x49a6049a6049a6049a6049a6049a6049a6049a6049a6049a6049a6049a6049a6049a6049a60))))))) (.node (.node (.node (.node (.node (.node (.leaf (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xfffff0000000000ffffffffff00000ffffffffff00000fffffffffffffff00000ffffffffff,0x49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d49a6d)) (.leaf (0xffe0ffe0ffe0ff00ffe0ffe0ffe0ff00,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee8fbee))) (.node (.leaf (0xeee08880e0008000eee08880e0008000,0xffffffffffffffffffff000000000000000ffffffffffffffffffff0000000000fffff,0x0)) (.leaf (0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0,0xfffff00000fffff0000000000fffffffffffffff00000ffffffffffffffffffff,0x28a7028a7028a7028a7028a7028a7028a7028a7028a7028a7028a7028a7028a7028a7028a7)))) (.node (.node (.leaf (0xffffeee0eee00000ffffeee0eee00000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0f79e0)) (.leaf (0xfff80000fff80000fff80000fff80000,0xffffffffffffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000,0xc03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0c03f0))) (.leaf (0xffffffffe8800000ffffffffe8800000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00)))) (.node (.node (.node (.leaf (0xeeeee000e000e000eeeee000e000e000,0xfffffffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffff,0x3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c)) (.leaf (0xfffff00000000000fffff00000000000,0xffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000,0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000))) (.node (.leaf (0xeee0e88000000000eee0e88000000000,0xffffffffffffffffffff00000ffffffffffffffffffff0000000000000000000000000,0x0)) (.leaf (0xfe00fe00fe00fe00fe00fe00fe00fe00,0xfffffffffffffff000000000000000fffffffffffffff00000fffffffffffffff00000fffff,0xe38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e0e38e)))) (.node (.node (.leaf (0xeeee000000000000eeee000000000000,0xfffffffffffffffffffffffff000000000000000000000000000000000000000000000,0x300003000030000300003000030000300003000030000300003000030000300003000030000)) (.leaf (0xfa00fa00fa00fa00fa00fa00fa00fa00,0xfffff00000fffff000000000000000fffffffffffffff00000fffffffffffffff00000fffff,0xa28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e0a28e))) (.leaf (0xf8f8f8f8f8f80000f8f8f8f8f8f80000,0xfffff0000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x49e7049e7049e7049e7049e7049e7049e7049e7049e7049e7049e7049e7049e7049e7049e70))))) (.node (.node (.node (.node (.leaf (0xffff000000000000ffff000000000000,0xffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000)) (.leaf (0xff008800ff008800ff008800ff008800,0xfffffffffffffff0000000000000000000000000fffff00000fffffffffffffff00000fffff,0x803828038280382803828038280382803828038280382803828038280382803828038280382))) (.node (.leaf (0xeee8000088880000eee8000088880000,0xfffffffffffffffffffffffff000000000000000000000000000000ffffffffff00000,0x100001000010000100001000010000100001000010000100001000010000100001000010)) (.leaf (0x88808880888000008880888088800000,0xffffffffff0000000000ffffffffff00000,0x0)))) (.node (.node (.leaf (0xf8880000f8880000f8880000f8880000,0xfffff00000000000000000000fffff00000000000000000000ffffffffffffffffffff00000,0x2100021000210002100021000210002100021000210002100021000210002100021000210)) (.leaf (0xffffffff88888888ffffffff88888888,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffff,0xffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13ffc13))) (.leaf (0xfff0f000fff0f000fff0f000fff0f000,0xfffffffffffffffffffffffff00000ffffffffff0000000000fffffffffffffffffffffffff,0xc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ecc83ec)))) (.node (.node (.node (.leaf (0xffffe880e8800000ffffe880e8800000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000)) (.leaf (0xfff0fff000000000fff0fff000000000,0xfffffffffffffffffffffffff00000ffffffffffffffffffff0000000000000000000000000,0xcf800cf800cf800cf800cf800cf800cf800cf800cf800cf800cf800cf800cf800cf800cf800))) (.leaf (0xfff0eee0fff00000fff0eee0fff00000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0xc7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0c7be0))) (.node (.node (.leaf (0xeeeee000eeeee000eeeee000eeeee000,0xfffffffffffffffffffffffffffffffffff0000000000fffffffffffffffffffffffff,0x301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc301fc)) (.leaf (0xeeeeeeeeeeeecccceeeeeeeeeeeecccc,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb37dfb))) (.leaf (0xe000e000e000e000e000e000e000e000,0xffffffffff0000000000ffffffffff0000000000fffff,0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c)))))) (.node (.node (.node (.node (.node (.leaf (0x88888888888888888888888888888888,0xfffff0000000000ffffffffff0000000000fffffffffffffff,0x4130041300413004130041300413004130041300413004130041300413004130041300413)) (.leaf (0xf888f888f8888888f888f888f8888888,0xfffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff,0x86130861308613086130861308613086130861308613086130861308613086130861308613))) (.node (.leaf (0xffff888800000000ffff888800000000,0xffffffffffffffffffffffffffffff0000000000ffffffffff0000000000000000000000000,0xf0400f0400f0400f0400f0400f0400f0400f0400f0400f0400f0400f0400f0400f0400f0400)) (.leaf (0x88808880888088808880888088808880,0xffffffffff0000000000fffffffffffffff,0x30000300003000030000300003000030000300003000030000300003000030000300003)))) (.node (.node (.leaf (0xeeee0000eeee0000eeee0000eeee0000,0xfffffffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000,0x301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0301f0)) (.leaf (0xfafafafafafafafafafafafafafafafa,0xfffff00000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff5beff))) (.leaf (0xeee0e000eee0e000eee0e000eee0e000,0xffffffffffffffffffff00000ffffffffff0000000000fffffffffffffffffffffffff,0x1ec001ec001ec001ec001ec001ec001ec001ec001ec001ec001ec001ec001ec001ec001ec)))) (.node (.node (.node (.leaf (0xeee0e880e8800000eee0e880e8800000,0xffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0x0)) (.leaf (0xfff8fff8fff8fff8fff8fff8fff8fff8,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffff))) (.leaf (0xfff8888888888888fff8888888888888,0xffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffffffffffffff,0xc0413c0413c0413c0413c0413c0413c0413c0413c0413c0413c0413c0413c0413c0413c0413))) (.node (.node (.leaf (0xeeeeeeeeeeee8888eeeeeeeeeeee8888,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x37df337df337df337df337df337df337df337df337df337df337df337df337df337df337df3)) (.leaf (0xfaaa0000faaa0000faaa0000faaa0000,0xfffff00000fffff00000ffffffffff00000000000000000000ffffffffffffffffffff00000,0x102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0102b0))) (.leaf (0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef8fbef))))) (.node (.node (.node (.node (.leaf (0xeee0eee0eee0eee0eee0eee0eee0eee0,0xffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x79ef079ef079ef079ef079ef079ef079ef079ef079ef079ef079ef079ef079ef079ef079ef)) (.leaf (0xf0008000f0008000f0008000f0008000,0xfffff000000000000000000000000000000000000000000000ffffffffff0000000000fffff,0x2000020000200002000020000200002000020000200002000020000200002000020000200))) (.node (.leaf (0xfee0fee0f000f000fee0fee0f000f000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffff0000000000fffff,0xfa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c0fa0c)) (.leaf (0xffffeeeeffffeeeeffffeeeeffffeeee,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7fff)))) (.node (.node (.leaf (0xeee0000000000000eee0000000000000,0xffffffffffffffffffff00000000000000000000000000000000000000000000000000,0x0)) (.leaf (0xffffff0088888800ffffff0088888800,0xfffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffff,0xfe012fe012fe012fe012fe012fe012fe012fe012fe012fe012fe012fe012fe012fe012fe012))) (.leaf (0xeeeee0e0e000e000eeeee0e0e000e000,0xfffffffffffffffffffffffffffffffffff00000fffffffffffffff0000000000fffff,0x3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c3180c)))) (.node (.node (.node (.leaf (0xe880e880e880e880e880e880e880e880,0xfffffffffffffffffffffffffffffffffffffffffffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f)) (.leaf (0xeeeeeeeeeee00000eeeeeeeeeee00000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x37de037de037de037de037de037de037de037de037de037de037de037de037de037de037de0))) (.leaf (0xffffe880ffffe880ffffe880ffffe880,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03ff))) (.node (.node (.leaf (0xeee0888000000000eee0888000000000,0xffffffffffffffffffff000000000000000ffffffffff0000000000000000000000000,0x0)) (.leaf (0xf888f00088880000f888f00088880000,0xfffff00000000000000000000fffffffffffffff00000000000000000000ffffffffff00000,0x80100801008010080100801008010080100801008010080100801008010080100801008010))) (.leaf (0xfff0fff0fff0ff00fff0fff0fff0ff00,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xcfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbeecfbee)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0xcccccccccccccccccccccccccccccccc,0xfffff00000fffff00000ffffffffff00000fffffffffffffff00000fffffffffffffff,0x2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b2555b)) (.leaf (0xe0e0e0e0e0e00000e0e0e0e0e0e00000,0xffffffffff00000ffffffffff00000fffffffffffffff00000fffff00000,0x18600186001860018600186001860018600186001860018600186001860018600186001860))) (.node (.leaf (0xffff8888f0008000ffff8888f0008000,0xffffffffffffffffffffffffffffff0000000000ffffffffffffffffffff0000000000fffff,0xf0600f0600f0600f0600f0600f0600f0600f0600f0600f0600f0600f0600f0600f0600f0600)) (.leaf (0xfffff888ffff0000fffff888ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0f87f0)))) (.node (.node (.leaf (0xeeeee888e888e888eeeee888e888e888,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f3041f)) (.leaf (0xeeeeeee0eeeeeee0eeeeeee0eeeeeee0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff379ff))) (.leaf (0xfee8f88800000000fee8f88800000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0x84000840008400084000840008400084000840008400084000840008400084000840008400)))) (.node (.node (.node (.leaf (0xeee0eee0eee00000eee0eee0eee00000,0xffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0x79e0079e0079e0079e0079e0079e0079e0079e0079e0079e0079e0079e0079e0079e0079e0)) (.leaf (0xffff0000f0000000ffff0000f0000000,0xffffffffffffffffffffffffffffff00000000000000000000ffffffffff000000000000000,0xf0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200))) (.node (.leaf (0xfffff88800000000fffff88800000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0xf8400f8400f8400f8400f8400f8400f8400f8400f8400f8400f8400f8400f8400f8400f8400)) (.leaf (0xfefefefefefefefefefefefefefefefe,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff7ffff)))) (.node (.node (.leaf (0xeee8888888888888eee8888888888888,0xfffffffffffffffffffffffff0000000000ffffffffff0000000000fffffffffffffff,0x4130041300413004130041300413004130041300413004130041300413004130041300413)) (.leaf (0xff88ff88ff88ff88ff88ff88ff88ff88,0xfffffffffffffff0000000000ffffffffffffffffffffffffffffffffffffffffffffffffff,0x8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f8e79f))) (.leaf (0xee00ee00ee000000ee00ee00ee000000,0xffffffffff000000000000000fffffffffffffff00000fffffffffffffff0000000000,0x61800618006180061800618006180061800618006180061800618006180061800618006180))))) (.node (.node (.node (.node (.leaf (0xfff0fff0fff0fff0fff0fff0fff0fff0,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbefcfbef)) (.leaf (0xf0f08080f0f08080f0f08080f0f08080,0xfffff0000000000ffffffffff00000000000000000000fffffffffffffff00000ffffffffff,0x402614026140261402614026140261402614026140261402614026140261402614026140261))) (.node (.leaf (0xeee8eee888888888eee8eee888888888,0xfffffffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffff,0x7c1307c1307c1307c1307c1307c1307c1307c1307c1307c1307c1307c1307c1307c1307c13)) (.leaf (0xeeeceeeceeeccccceeeceeeceeeccccc,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb27dfb)))) (.node (.node (.leaf (0xfff0fff0eee00000fff0fff0eee00000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0xcf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0cf9e0)) (.leaf (0xff000000ff000000ff000000ff000000,0xfffffffffffffff00000000000000000000000000000000000fffffffffffffff0000000000,0x803808038080380803808038080380803808038080380803808038080380803808038080380))) (.leaf (0xeee8e88888888888eee8e88888888888,0xfffffffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffff,0x4130041300413004130041300413004130041300413004130041300413004130041300413)))) (.node (.node (.node (.leaf (0xe880e880e8800000e880e880e8800000,0xffffffffffffffffffffffffffffffffffffffff00000,0x0)) (.leaf (0xfff8fff8fff80000fff8fff8fff80000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xcfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0cfff0))) (.leaf (0xffffeeeeffff0000ffffeeeeffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0f7ff0))) (.node (.node (.leaf (0xfffff000fffff000fffff000fffff000,0xffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffffffffffffff,0xf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fcf83fc)) (.leaf (0xcccccccccccc0000cccccccccccc0000,0xfffff00000fffff00000ffffffffff00000fffffffffffffff00000ffffffffff00000,0x255502555025550255502555025550255502555025550255502555025550255502555025550))) (.leaf (0xeeeee0e0e0e0e0e0eeeee0e0e0e0e0e0,0xfffffffffffffffffffffffffffffffffff00000fffffffffffffff00000ffffffffff,0x3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d3186d)))))) (.node (.node (.node (.node (.node (.leaf (0xffffffff00000000ffffffff00000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0xffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00)) (.leaf (0xf000f000f0000000f000f000f0000000,0xfffff0000000000000000000000000ffffffffff0000000000ffffffffff000000000000000,0x82000820008200082000820008200082000820008200082000820008200082000820008200))) (.node (.leaf (0xeeee8888e0008000eeee8888e0008000,0xfffffffffffffffffffffffff0000000000ffffffffffffffffffff0000000000fffff,0x304003040030400304003040030400304003040030400304003040030400304003040030400)) (.leaf (0xeeeceeeceeec0000eeeceeeceeec0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x27df027df027df027df027df027df027df027df027df027df027df027df027df027df027df0)))) (.node (.node (.leaf (0xfff08880fff08880fff08880fff08880,0xfffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffff,0xc03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3c03e3)) (.leaf (0xfef0fef0fef0fef0fef0fef0fef0fef0,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef4fbef))) (.leaf (0xfff00000fff00000fff00000fff00000,0xfffffffffffffffffffffffff0000000000000000000000000ffffffffffffffffffff00000,0xc03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0c03e0)))) (.node (.node (.node (.leaf (0xfffff888f888f888fffff888f888f888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf861ff861ff861ff861ff861ff861ff861ff861ff861ff861ff861ff861ff861ff861ff861f)) (.leaf (0xeeeee88888888888eeeee88888888888,0xfffffffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffff,0x304133041330413304133041330413304133041330413304133041330413304133041330413))) (.leaf (0xeeeee888eeeee888eeeee888eeeee888,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff305ff))) (.node (.node (.leaf (0xeee0eee0eee08880eee0eee0eee08880,0xffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x79e3079e3079e3079e3079e3079e3079e3079e3079e3079e3079e3079e3079e3079e3079e3)) (.leaf (0xfaaafaaafaaa0000faaafaaafaaa0000,0xfffff00000fffff00000ffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x1aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb01aeb0))) (.leaf (0xee00ee00ee00ee00ee00ee00ee00ee00,0xffffffffff000000000000000fffffffffffffff00000fffffffffffffff00000fffff,0x618e0618e0618e0618e0618e0618e0618e0618e0618e0618e0618e0618e0618e0618e0618e))))) (.node (.node (.node (.node (.leaf (0xffff888888888888ffff888888888888,0xffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffffffffffffff,0xf0413f0413f0413f0413f0413f0413f0413f0413f0413f0413f0413f0413f0413f0413f0413)) (.leaf (0xeeeee888e000e000eeeee888e000e000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000fffff,0x3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c3040c))) (.node (.leaf (0xeee0e880eee0e880eee0e880eee0e880,0xffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x1ef001ef001ef001ef001ef001ef001ef001ef001ef001ef001ef001ef001ef001ef001ef)) (.leaf (0xf080f080f080f080f080f080f080f080,0xfffff0000000000000000000000000ffffffffff00000fffffffffffffff00000ffffffffff,0x820d0820d0820d0820d0820d0820d0820d0820d0820d0820d0820d0820d0820d0820d0820d)))) (.node (.node (.leaf (0xf888000000000000f888000000000000,0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000,0x0)) (.leaf (0xffffff00ffffff00ffffff00ffffff00,0xfffffffffffffffffffffffffffffffffffffffffffff00000fffffffffffffffffffffffff,0xfe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fefe3fe))) (.leaf (0xfffff0f000000000fffff0f000000000,0xffffffffffffffffffffffffffffffffffffffff00000fffff0000000000000000000000000,0xf9800f9800f9800f9800f9800f9800f9800f9800f9800f9800f9800f9800f9800f9800f9800)))) (.node (.node (.node (.leaf (0xfee8fee8fee8f888fee8fee8fee8f888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff)) (.leaf (0xfffffffffff00000fffffffffff00000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xfffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0fffe0))) (.leaf (0xfee0f000fee0f000fee0f000fee0f000,0xfffffffffffffffffffffffff00000ffffffffff0000000000fffffffffffffffffffffffff,0x83ec083ec083ec083ec083ec083ec083ec083ec083ec083ec083ec083ec083ec083ec083ec))) (.node (.node (.leaf (0xeeee8888eeee8888eeee8888eeee8888,0xfffffffffffffffffffffffff0000000000fffffffffffffffffffffffffffffffffff,0x305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3305f3)) (.leaf (0x88880000888800008888000088880000,0xfffff000000000000000000000000000000ffffffffff00000,0x100001000010000100001000010000100001000010000100001000010000100001000010))) (.leaf (0xff00ff00ff000000ff00ff00ff000000,0xfffffffffffffff000000000000000fffffffffffffff00000fffffffffffffff0000000000,0x8e3808e3808e3808e3808e3808e3808e3808e3808e3808e3808e3808e3808e3808e3808e380))))))) (.node (.node (.node (.node (.node (.node (.leaf (0xff00ff00ff00ff00ff00ff00ff00ff00,0xfffffffffffffff000000000000000fffffffffffffff00000fffffffffffffff00000fffff,0x8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e8e38e)) (.leaf (0xe000e000e0000000e000e000e0000000,0xffffffffff0000000000ffffffffff000000000000000,0x0))) (.node (.leaf (0xeee0eee0e000e000eee0eee0e000e000,0xffffffffffffffffffff00000ffffffffffffffffffffffffffffff0000000000fffff,0x780c0780c0780c0780c0780c0780c0780c0780c0780c0780c0780c0780c0780c0780c0780c)) (.leaf (0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0,0xfffff00000fffff0000000000fffff00000fffffffffffffff00000fffffffffffffff,0x514b0514b0514b0514b0514b0514b0514b0514b0514b0514b0514b0514b0514b0514b0514b)))) (.node (.node (.leaf (0xffff8888ffff8888ffff8888ffff8888,0xffffffffffffffffffffffffffffff0000000000fffffffffffffffffffffffffffffffffff,0xf07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3f07f3)) (.leaf (0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x1c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f01c7f))) (.leaf (0xeee8888800000000eee8888800000000,0xfffffffffffffffffffffffff0000000000ffffffffff0000000000000000000000000,0x4000040000400004000040000400004000040000400004000040000400004000040000400)))) (.node (.node (.node (.leaf (0xfff0888088808880fff0888088808880,0xfffffffffffffffffffffffff000000000000000ffffffffff0000000000fffffffffffffff,0xc0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003)) (.leaf (0xeeeee00000000000eeeee00000000000,0xfffffffffffffffffffffffffffffffffff00000000000000000000000000000000000,0x300003000030000300003000030000300003000030000300003000030000300003000030000))) (.leaf (0xffffffffeee0e880ffffffffeee0e880,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffdefffdefffdefffdefffdefffdefffdefffdefffdefffdefffdefffdefffdefffdefffdef))) (.node (.node (.leaf (0xfeeef000f000f000feeef000f000f000,0xffffffffffffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffff,0x3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c3820c)) (.leaf (0xfa88fa88fa88fa88fa88fa88fa88fa88,0xfffff00000fffff0000000000ffffffffffffffffffffffffffffffffffffffffffffffffff,0xa69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f0a69f))) (.leaf (0xf8f80000f8f80000f8f80000f8f80000,0xfffff0000000000fffffffffffffff00000000000000000000ffffffffffffffffffff00000,0x402704027040270402704027040270402704027040270402704027040270402704027040270))))) (.node (.node (.node (.node (.leaf (0xffffffffffff0000ffffffffffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0ffff0)) (.leaf (0xf000f00000000000f000f00000000000,0xfffff0000000000000000000000000ffffffffff00000000000000000000000000000000000,0x80000800008000080000800008000080000800008000080000800008000080000800008000))) (.node (.leaf (0xfee8f000f888f000fee8f000f888f000,0xffffffffffffffffffffffffffffffffffffffff0000000000fffffffffffffffffffffffff,0x821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c)) (.leaf (0xfff88888fff88888fff88888fff88888,0xffffffffffffffffffffffffffffff0000000000fffffffffffffffffffffffffffffffffff,0xc07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3c07f3)))) (.node (.node (.leaf (0xf888f88800000000f888f88800000000,0xfffff00000000000000000000fffffffffffffffffffffffff0000000000000000000000000,0x84000840008400084000840008400084000840008400084000840008400084000840008400)) (.leaf (0xfafafafa00000000fafafafa00000000,0xfffff00000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0x5bc005bc005bc005bc005bc005bc005bc005bc005bc005bc005bc005bc005bc005bc005bc00))) (.leaf (0xfffff0f0fffff0f0fffff0f0fffff0f0,0xffffffffffffffffffffffffffffffffffffffff00000ffffffffffffffffffffffffffffff,0xf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfdf9bfd)))) (.node (.node (.node (.leaf (0xeee8eee8eee88888eee8eee8eee88888,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7df307df307df307df307df307df307df307df307df307df307df307df307df307df307df3)) (.leaf (0xfffffff0ffff0000fffffff0ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0ffbf0))) (.leaf (0xe8800000e8800000e8800000e8800000,0xffffffffffffffffffff00000,0x0))) (.node (.node (.leaf (0xeee08880eee08880eee08880eee08880,0xffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffff,0x1e3001e3001e3001e3001e3001e3001e3001e3001e3001e3001e3001e3001e3001e3001e3)) (.leaf (0x88888888888800008888888888880000,0xfffff0000000000ffffffffff0000000000ffffffffff00000,0x4100041000410004100041000410004100041000410004100041000410004100041000410))) (.leaf (0xffffe000e000e000ffffe000e000e000,0xffffffffffffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffff,0xf000cf000cf000cf000cf000cf000cf000cf000cf000cf000cf000cf000cf000cf000cf000c)))))) (.node (.node (.node (.node (.node (.leaf (0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff37dff)) (.leaf (0xfffffffffffff000fffffffffffff000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffcffffc))) (.node (.leaf (0xfee8eee0f8880000fee8eee0f8880000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x7a1007a1007a1007a1007a1007a1007a1007a1007a1007a1007a1007a1007a1007a1007a10)) (.leaf (0xaaa0aaa0aaa00000aaa0aaa0aaa00000,0xfffff00000fffff0000000000fffffffffffffff00000fffffffffffffff00000,0x28a0028a0028a0028a0028a0028a0028a0028a0028a0028a0028a0028a0028a0028a0028a0)))) (.node (.node (.leaf (0xeeeeeeee00000000eeeeeeee00000000,0xfffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0x37c0037c0037c0037c0037c0037c0037c0037c0037c0037c0037c0037c0037c0037c0037c00)) (.leaf (0xfafafafafafa0000fafafafafafa0000,0xfffff00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x5bef05bef05bef05bef05bef05bef05bef05bef05bef05bef05bef05bef05bef05bef05bef0))) (.leaf (0xeee0e00000000000eee0e00000000000,0xffffffffffffffffffff00000ffffffffff00000000000000000000000000000000000,0x0)))) (.node (.node (.node (.leaf (0xfffff888f8880000fffff888f8880000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xf8610f8610f8610f8610f8610f8610f8610f8610f8610f8610f8610f8610f8610f8610f8610)) (.leaf (0xeee8eee8eee80000eee8eee8eee80000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0x7df007df007df007df007df007df007df007df007df007df007df007df007df007df007df0))) (.leaf (0xfff0f880f000f000fff0f880f000f000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffff0000000000fffff,0xc820cc820cc820cc820cc820cc820cc820cc820cc820cc820cc820cc820cc820cc820cc820c))) (.node (.node (.leaf (0xfff0fff0fff08880fff0fff0fff08880,0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0xcfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3cfbe3)) (.leaf (0xfffffffff8880000fffffffff8880000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000,0xffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10ffe10))) (.leaf (0xffe0ffe0ffe00000ffe0ffe0ffe00000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffffffffffffff00000,0x8fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe08fbe0))))) (.node (.node (.node (.node (.leaf (0xfffff000f000f000fffff000f000f000,0xffffffffffffffffffffffffffffffffffffffff0000000000ffffffffff0000000000fffff,0xf820cf820cf820cf820cf820cf820cf820cf820cf820cf820cf820cf820cf820cf820cf820c)) (.leaf (0xf0000000f0000000f0000000f0000000,0xfffff000000000000000000000000000000000000000000000ffffffffff000000000000000,0x2000020000200002000020000200002000020000200002000020000200002000020000200))) (.node (.leaf (0xfee08880f0008000fee08880f0008000,0xfffffffffffffffffffffffff000000000000000ffffffffffffffffffff0000000000fffff,0x2000020000200002000020000200002000020000200002000020000200002000020000200)) (.leaf (0xffffeeee00000000ffffeeee00000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0xf7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00f7c00)))) (.node (.node (.leaf (0xeee0888088808880eee0888088808880,0xffffffffffffffffffff000000000000000ffffffffff0000000000fffffffffffffff,0x30000300003000030000300003000030000300003000030000300003000030000300003)) (.leaf (0xfafafa00fafafa00fafafa00fafafa00,0xfffff00000fffffffffffffffffffffffffffffffffff00000fffffffffffffffffffffffff,0x5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe5a2fe))) (.leaf (0xfffff0f0f000f000fffff0f0f000f000,0xffffffffffffffffffffffffffffffffffffffff00000fffffffffffffff0000000000fffff,0xf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0cf9a0c)))) (.node (.node (.node (.leaf (0xffffe880e880e880ffffe880e880e880,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000f)) (.leaf (0xfffffff0fffffff0fffffff0fffffff0,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffbffffbffffbffffbffffbffffbffffbffffbffffbffffbffffbffffbffffbffffbffffbff))) (.leaf (0xffffe88000000000ffffe88000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000))) (.node (.node (.leaf (0xfee0f880f000f000fee0f880f000f000,0xfffffffffffffffffffffffff00000ffffffffffffffffffffffffffffff0000000000fffff,0x820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c0820c)) (.leaf (0xf888f000f888f000f888f000f888f000,0xfffff00000000000000000000fffffffffffffff0000000000fffffffffffffffffffffffff,0x821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c0821c))) (.leaf (0xeee0eee0eee0ee00eee0eee0eee0ee00,0xffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff,0x79ee079ee079ee079ee079ee079ee079ee079ee079ee079ee079ee079ee079ee079ee079ee)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofPoolCodes : BT Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0xb08028240c08180)) (.leaf 0x604808040400183)) (.node (.leaf 0x301008b) (.leaf 0x402098))) (.node (.node (.node (.leaf 0x1a038141210c) (.leaf 0x269960a9)) (.leaf 0x118480c0a119)) (.node (.leaf 0x703038100c08181) (.leaf 0x201c0802100)))) (.node (.node (.node (.node (.leaf 0x1c140e080504018140c08281) (.leaf 0xa816094)) (.leaf 0x10090302008040400211)) (.node (.leaf 0x120e030280804040020e) (.leaf 0xc0a086))) (.node (.node (.leaf 0x20118181210b) (.leaf 0x2681208c)) (.node (.leaf 0xa08828200c08181) (.leaf 0x5a0200400104))))) (.node (.node (.node (.node (.node (.leaf 0x2c240a090504008040400284) (.leaf 0x2a81008c)) (.leaf 0x40230402c0c08181)) (.node (.leaf 0xb0221c080907018140c08281) (.leaf 0x18140400106))) (.node (.node (.node (.leaf 0x120e0604808040400204) (.leaf 0xb07028240402192)) (.leaf 0x388c08c)) (.node (.leaf 0x16ec0504ba01c0c08202) (.leaf 0x530280802100)))) (.node (.node (.node (.node (.leaf 0x605030200804040020e) (.leaf 0x58481412103)) (.leaf 0x23)) (.node (.leaf 0x6b07008040400187) (.leaf 0x28200400112))) (.node (.node (.leaf 0x1301446110907018140c08281) (.leaf 0x703008040400192)) (.node (.leaf 0x1f81cf807030200804040028e) (.leaf 0xc080ae)))))) (.node (.node (.node (.node (.node (.node (.leaf 0xa090504008040400204) (.leaf 0x21)) (.leaf 0x720e0604808040400203)) (.node (.leaf 0x16064201a105) (.leaf 0xc0809d))) (.node (.node (.node (.leaf 0x8c240e0a0704018140c08281) (.leaf 0x35)) (.leaf 0x4a4e2309038280c0a201)) (.node (.leaf 0xeae90703038100c08201) (.leaf 0x1555a06058201c0400212)))) (.node (.node (.node (.node (.leaf 0x241c18080504018140c08281) (.leaf 0x6100c0400109)) (.leaf 0x720e0c04008040400203)) (.node (.leaf 0x402808040400191) (.leaf 0x1c08080))) (.node (.node (.leaf 0x46120c04018140c08201) (.leaf 0x2404870280c0a194)) (.node (.leaf 0xf0705044141019f) (.leaf 0x1410081))))) (.node (.node (.node (.node (.node (.leaf 0xb07008040400190) (.leaf 0x18082305030240400203)) (.leaf 0x980a2308830240c08202)) (.node (.leaf 0x120e0302808040400211) (.leaf 0xc0a09d))) (.node (.node (.node (.leaf 0x941c46120705018140c08281) (.leaf 0x2809018140402187)) (.leaf 0x38281c10101)) (.node (.leaf 0xe0a0702008040400203) (.leaf 0x2980c081)))) (.node (.node (.node (.node (.leaf 0x504808040400184) (.leaf 0x96a808c)) (.leaf 0x1c160907028240c0a201)) (.node (.leaf 0xc08094) (.leaf 0x100c081))) (.node (.node (.leaf 0x941c4a0a2309018140c08281) (.leaf 0x58480c0a113)) (.node (.leaf 0xb07008040400186) (.leaf 0x1412098))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x18140c08101) (.leaf 0x30200400106)) (.leaf 0x2305118100c08181)) (.node (.leaf 0xe04018140c08199) (.leaf 0x28240c08100))) (.node (.node (.node (.leaf 0x8024160e0504808040400284) (.leaf 0x48200c0a111)) (.leaf 0x71181812120)) (.node (.leaf 0xa090702008040400203) (.leaf 0x60581004040018e)))) (.node (.node (.node (.node (.leaf 0x8040400115) (.leaf 0x2824040011c)) (.leaf 0x3905040240c08181)) (.node (.leaf 0x38e4120e0804818140c08281) (.leaf 0x38200402112))) (.node (.node (.leaf 0x388c120e2305018140c08281) (.leaf 0x1941608c)) (.node (.leaf 0x2a0e0c0a828200c08201) (.leaf 0x1410092))))) (.node (.node (.node (.node (.node (.leaf 0xc0b02824141018b) (.leaf 0x40009e)) (.leaf 0x2308118280c08181)) (.node (.leaf 0x5848141210b) (.leaf 0xb09028240c0a180))) (.node (.node (.node (.leaf 0xe23018140c0818f) (.leaf 0x5909138240c0a1a6)) (.leaf 0x941408c)) (.node (.leaf 0xc0809a) (.leaf 0x301c0400112)))) (.node (.node (.node (.node (.leaf 0x50341410105) (.leaf 0x48280c0a107)) (.leaf 0x104b00c0a116)) (.node (.leaf 0x101ac08b) (.leaf 0x1004040010e))) (.node (.node (.leaf 0x260288c2210c) (.leaf 0x702008040400186)) (.node (.leaf 0x18160504808040400203) (.leaf 0xb801818100400191)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x241c0a090504018140c08281) (.leaf 0x460a2302030240400203)) (.leaf 0x604808040400186)) (.node (.leaf 0xb0161c080907018140c08281) (.leaf 0x18100400111))) (.node (.node (.node (.leaf 0x201a0605030200804040028e) (.leaf 0x48380402103)) (.leaf 0x70200c0a114)) (.node (.leaf 0x3a01c0c08108) (.leaf 0x57d50181610f)))) (.node (.node (.node (.node (.leaf 0x7028241c06050302008040400307) (.leaf 0xc0a087)) (.leaf 0x740a3907008040400203)) (.node (.leaf 0x1ac1408b) (.leaf 0x17))) (.node (.node (.leaf 0x94114904120341812205) (.leaf 0x180a0a3)) (.node (.leaf 0xf07008040400197) (.leaf 0x400097))))) (.node (.node (.node (.node (.node (.leaf 0x2309018140c0818f) (.leaf 0xc04030240400184)) (.leaf 0x98160a0)) (.node (.leaf 0x30280804040018e) (.leaf 0x2309038200c0a181))) (.node (.node (.node (.leaf 0x1008c120e0805818140c08281) (.leaf 0x1d40a0a6)) (.leaf 0x4c0b070400804040021c)) (.node (.leaf 0x804040010e) (.leaf 0x800818100400191)))) (.node (.node (.node (.node (.leaf 0x382c120e0504808040400284) (.leaf 0x1e)) (.leaf 0xc0a082)) (.node (.leaf 0x380200c08101) (.leaf 0x100c084))) (.node (.node (.leaf 0x2c8489c1210b) (.leaf 0x400084)) (.node (.leaf 0x8040400124) (.leaf 0x60200400103)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0xc08082) (.leaf 0xbb08818100400191)) (.leaf 0x46060604808040400204)) (.node (.leaf 0x242a86020201a185) (.leaf 0x400086))) (.node (.node (.node (.leaf 0x7058141210b) (.leaf 0x3282c040011c)) (.leaf 0x1c1409f)) (.node (.leaf 0xc0808f) (.leaf 0x302c100e102)))) (.node (.node (.node (.node (.leaf 0x1302c1410105) (.leaf 0x48000c0a100)) (.leaf 0x74803907008040400203)) (.node (.leaf 0x71c8201210c) (.leaf 0x118480c0a101))) (.node (.node (.leaf 0x118281812105) (.leaf 0x1360e9a0480804040021c)) (.node (.leaf 0xc0a028200c08181) (.leaf 0xc08087))))) (.node (.node (.node (.node (.node (.leaf 0x804040010d) (.leaf 0xaa040302c0400184)) (.leaf 0x4608918280c08181)) (.node (.leaf 0xe0b00804040019b) (.leaf 0xe0b028240c0a1a6))) (.node (.node (.node (.leaf 0x720e0604808040400204) (.leaf 0x38280402107)) (.leaf 0x1c46060480804040021c)) (.node (.leaf 0x140e0504008040400204) (.leaf 0x530280400104)))) (.node (.node (.node (.node (.leaf 0x1a120504018140c08201) (.leaf 0xa008141211f)) (.leaf 0xc0a08a)) (.node (.leaf 0x1b100100b030200804040028e) (.leaf 0x10040400111))) (.node (.node (.leaf 0x1c460907018140c08201) (.leaf 0x38021c00c101)) (.node (.leaf 0x1f81cf8070b02028240c08281) (.leaf 0xb01028240c08181)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x2824141010b) (.leaf 0x2303118100c08180)) (.leaf 0x604808040400191)) (.node (.leaf 0x38141c080907008040400284) (.leaf 0x38200c08100))) (.node (.node (.node (.leaf 0x11848181210b) (.leaf 0x402084)) (.leaf 0x1c460907118280c0a201)) (.node (.leaf 0x3a01c0c08102) (.leaf 0x56d30100e101)))) (.node (.node (.node (.node (.leaf 0x907008040400197) (.leaf 0x400089)) (.leaf 0xe41c10090302008040400286)) (.node (.leaf 0x2820100a102) (.leaf 0x7))) (.node (.node (.leaf 0x120241812105) (.leaf 0x580b0e04048380c0a201)) (.node (.leaf 0x481a1e0e0302008040400287) (.leaf 0x180a0806818100400207))))) (.node (.node (.node (.node (.node (.leaf 0x141008c) (.leaf 0x4608918280c08180)) (.leaf 0x9c120a0)) (.node (.leaf 0x160e050480804040021c) (.leaf 0x704018140402186))) (.node (.node (.node (.leaf 0x805818140c08194) (.leaf 0x90120b5)) (.leaf 0x164240e080302808040400286)) (.node (.leaf 0x8) (.leaf 0x12)))) (.node (.node (.node (.node (.leaf 0x141208c) (.leaf 0x8c14080)) (.leaf 0xc0a093)) (.node (.leaf 0x200300804040018d) (.leaf 0x181608f))) (.node (.node (.leaf 0xb) (.leaf 0x26)) (.node (.leaf 0x4081c0c08108) (.leaf 0x80681810040018e))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x504018140c08181) (.leaf 0x402c0c08100)) (.leaf 0xe080604808040400203)) (.node (.leaf 0x38141c080907018140c08281) (.leaf 0x28240c08126))) (.node (.node (.node (.leaf 0x181208b) (.leaf 0x38021c00c100)) (.leaf 0x4a0a2309038280c0a201)) (.node (.leaf 0x1c0c0e04030200804040028e) (.leaf 0xa6050302c0400184)))) (.node (.node (.node (.node (.leaf 0x18080504018140c08201) (.leaf 0x30)) (.leaf 0x3010100d0302008040400286)) (.node (.leaf 0x804040011e) (.leaf 0x10))) (.node (.node (.leaf 0x18080604808040400204) (.leaf 0x13a0e0302808040400207)) (.node (.leaf 0x100e0302008040400207) (.leaf 0x1410098))))) (.node (.node (.node (.node (.node (.leaf 0x90700804040018d) (.leaf 0x118280c08100)) (.leaf 0x8c1c096)) (.node (.leaf 0x504808040400183) (.leaf 0xb09028240400183))) (.node (.node (.node (.leaf 0x46120705018140c08201) (.leaf 0x1302c0c0a126)) (.leaf 0x4a0a2309030240c0a202)) (.node (.leaf 0xe0a0604808040400204) (.leaf 0x802086)))) (.node (.node (.node (.node (.leaf 0x3810120e0504008040400284) (.leaf 0x3024040011c)) (.leaf 0x48380c0a10a)) (.node (.leaf 0xa) (.leaf 0x530200c08101))) (.node (.node (.leaf 0x2309018140c08181) (.leaf 0x70580c0a113)) (.node (.leaf 0x1a038141211f) (.leaf 0x16040b00028240400203)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x6058241c0a090504008040400304) (.leaf 0x1d)) (.leaf 0x80460604808040400203)) (.node (.leaf 0xb01a085) (.leaf 0x28240c0a100))) (.node (.node (.node (.leaf 0x1c0a0907018140c08201) (.leaf 0x1c160907018140402207)) (.leaf 0x7118381410c)) (.node (.leaf 0x8040400121) (.leaf 0x8020a5)))) (.node (.node (.node (.node (.leaf 0x3028120e0504018140c08281) (.leaf 0xc0a091)) (.leaf 0x60200c08101)) (.node (.leaf 0x1001cd60a0402808040400283) (.leaf 0x802080))) (.node (.node (.leaf 0x388c1c0a0907018140c08281) (.leaf 0x703008040400187)) (.node (.leaf 0xf807030200804040020e) (.leaf 0x1412083))))) (.node (.node (.node (.node (.node (.leaf 0x141008b) (.leaf 0x4c05118440c08180)) (.leaf 0x40200c08101)) (.node (.leaf 0x904008040400183) (.leaf 0x907018140402186))) (.node (.node (.leaf 0x1001c06050302008040400286) (.leaf 0x70400804040019c)) (.node (.leaf 0xf00e0302008040400207) (.leaf 0xbb4028240400184)))) (.node (.node (.node (.node (.leaf 0x6058141210b) (.leaf 0x905018140400187)) (.leaf 0xe080302808040400206)) (.node (.leaf 0x38100c08101) (.leaf 0x53028100c101))) (.node (.node (.leaf 0x9816085) (.leaf 0x28200400104)) (.node (.leaf 0x10a0d0302008040400211) (.leaf 0x60200400104))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x2) (.leaf 0x85bb818100400191)) (.leaf 0x8c0809f)) (.node (.leaf 0x120e0c04018140c08201) (.leaf 0xa08818100402191))) (.node (.node (.node (.leaf 0x1c080907008040400204) (.leaf 0x4d32c040011c)) (.leaf 0xe08060480804040021c)) (.node (.leaf 0xa080702008040400203) (.leaf 0x100e094)))) (.node (.node (.node (.node (.leaf 0x139341410105) (.leaf 0x16e180806818100400207)) (.leaf 0xe41c80080805840240c08281)) (.node (.leaf 0x2012085) (.leaf 0x118480c0a100))) (.node (.node (.leaf 0x460a0604808040400204) (.leaf 0x26812085)) (.node (.leaf 0x1e0e0302008040400207) (.leaf 0xb404040040c08180))))) (.node (.node (.node (.node (.node (.leaf 0x907018140c0818a) (.leaf 0x30240400118)) (.leaf 0x460a0604808040400203)) (.node (.leaf 0x804040011b) (.leaf 0x907018140402191))) (.node (.node (.node (.leaf 0x40241812105) (.leaf 0x18140402107)) (.leaf 0xe23048380c0a181)) (.node (.leaf 0xe040302008040400207) (.leaf 0x29814081)))) (.node (.node (.node (.node (.leaf 0x241c140d0504008040400284) (.leaf 0x28000b09028240c0a200)) (.leaf 0xc0a09a)) (.node (.leaf 0xd8806b07008040400204) (.leaf 0x14120a9))) (.node (.node (.leaf 0x1303846110907018140c08281) (.leaf 0x1c00c081)) (.node (.leaf 0xfc0e0504808040400204) (.leaf 0xb00028240400184)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x8040400109) (.leaf 0x2302030240400183)) (.leaf 0x38280c08101)) (.node (.leaf 0x1c180907008040400204) (.leaf 0x18100402106))) (.node (.node (.node (.leaf 0x2309018140c08199) (.leaf 0x14120b4)) (.leaf 0x1c0a0907118280c0a201)) (.node (.leaf 0xc090702008040400203) (.leaf 0x18160a3)))) (.node (.node (.node (.node (.leaf 0x1e0e0504008040400204) (.leaf 0xc0a0b2)) (.leaf 0x720e0c04040240c08201)) (.node (.leaf 0xd60e0504008040400204) (.leaf 0x38100402107))) (.node (.node (.leaf 0x40341812105) (.leaf 0xb01a1c080907008040400283)) (.node (.leaf 0xf07050440c08196) (.leaf 0x806818100400191))))) (.node (.node (.node (.node (.node (.leaf 0x1412085) (.leaf 0xc04118280c08181)) (.leaf 0x38200c08101)) (.node (.leaf 0x1c16050480804040021c) (.leaf 0x18140400107))) (.node (.node (.node (.leaf 0x1f044949c46120705018140c08301) (.leaf 0x3824040211c)) (.leaf 0x9c120e0a070400804040029c)) (.node (.leaf 0xe04030200804040020e) (.leaf 0x24)))) (.node (.node (.node (.node (.leaf 0x18140c0811a) (.leaf 0x118280c0a100)) (.leaf 0x48380c0a116)) (.node (.leaf 0x504808040400192) (.leaf 0x20180802100))) (.node (.node (.leaf 0x2b838e0224a0a2309018140c08301) (.leaf 0xa038141210c)) (.node (.leaf 0x8008160e0504808040400283) (.leaf 0x1412084))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x6050302008040400206) (.leaf 0x40280c08100)) (.leaf 0x1c10096)) (.node (.leaf 0x3830120e0c04018140c08281) (.leaf 0x18100402111))) (.node (.node (.node (.leaf 0x604808040400184) (.leaf 0x1c00c080)) (.leaf 0x460e0604808040400206)) (.node (.leaf 0xa090703038100c08201) (.leaf 0x201c0400106)))) (.node (.node (.node (.node (.leaf 0x8040400117) (.leaf 0x6100c0400112)) (.leaf 0x3905008040400184)) (.node (.leaf 0xe42408b) (.leaf 0x180a082))) (.node (.node (.leaf 0x1f0443918120e2305018140c08301) (.leaf 0x650580804040019c)) (.node (.leaf 0x100e0302008040400206) (.leaf 0xc0808e))))) (.node (.node (.node (.node (.node (.leaf 0x302c0a090504018140c08281) (.leaf 0x4023030240400184)) (.leaf 0x460e0604808040400203)) (.node (.leaf 0x302008040400186) (.leaf 0xb09018140400186))) (.node (.node (.node (.leaf 0x118381c1410c) (.leaf 0x139340c0a126)) (.leaf 0x2505118480c0a181)) (.node (.leaf 0x18120a0) (.leaf 0x2c)))) (.node (.node (.node (.node (.leaf 0x14110504018140c08201) (.leaf 0x48280c0a100)) (.leaf 0x4b0380c0a116)) (.node (.leaf 0x1f) (.leaf 0x28240400112))) (.node (.node (.leaf 0x260388c2210c) (.leaf 0x28240c0a102)) (.node (.leaf 0x18160806828240c08202) (.leaf 0xb02028240c08181)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x7058241c0a090504008040400304) (.leaf 0x40240c08100)) (.leaf 0x402c0c08114)) (.node (.leaf 0xc6115c0516034b016205) (.leaf 0xc0a080))) (.node (.node (.node (.leaf 0x806840241812185) (.leaf 0x907018140402187)) (.leaf 0x381409f)) (.node (.leaf 0x1d00e0e040302008040400291) (.leaf 0x2aa9809f)))) (.node (.node (.node (.node (.leaf 0x18140c08119) (.leaf 0x4000a1)) (.leaf 0x24c1a740a3907008040400284)) (.node (.leaf 0x800e0302008040400206) (.leaf 0x40008e))) (.node (.node (.leaf 0x90221c0a0907018140c08281) (.leaf 0xe060602808040400207)) (.node (.leaf 0x16040504808040400203) (.leaf 0xc0a828200400184))))) (.node (.node (.node (.node (.node (.leaf 0x46120504018140c08201) (.leaf 0x118440c08100)) (.leaf 0x704008040400183)) (.node (.leaf 0x302808040400186) (.leaf 0x48380c0a100))) (.node (.node (.node (.leaf 0x400700804040018d) (.leaf 0x40209c)) (.leaf 0x140489816120)) (.node (.leaf 0xf00e0504008040400204) (.leaf 0xbb4028240400183)))) (.node (.node (.node (.node (.leaf 0x7058241c06050302008040400306) (.leaf 0x2410084)) (.leaf 0x1812093)) (.node (.leaf 0xe0080602808040400203) (.leaf 0x302c0400112))) (.node (.node (.leaf 0x9c9a085) (.leaf 0x28200400103)) (.node (.leaf 0xb08028240c08181) (.leaf 0xc0b028240400183)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x8040400104) (.leaf 0x30200400103)) (.leaf 0x8c1409f)) (.node (.leaf 0x241c180a0c04018140c08281) (.leaf 0x1e0e0a0881810040220e))) (.node (.node (.node (.leaf 0x160e0504808040400204) (.leaf 0x3282c0c0a10e)) (.leaf 0x60480804040019c)) (.node (.leaf 0x3aba40c08113) (.leaf 0x100e084)))) (.node (.node (.node (.node (.leaf 0x6050302008040400211) (.leaf 0x48080c0a10a)) (.leaf 0xe41408b)) (.node (.leaf 0x1c720907008040400204) (.leaf 0xc0a09e))) (.node (.node (.leaf 0x3814120e2305018140c08281) (.leaf 0x9a6580804040019c)) (.node (.leaf 0xc0a828200c08181) (.leaf 0x1410082))))) (.node (.node (.node (.node (.node (.leaf 0x2c1c06050302008040400287) (.leaf 0x2a88c08c)) (.leaf 0x8c07230448c1418c)) (.node (.leaf 0xb0700804040019b) (.leaf 0xe0b028240c0a182))) (.node (.node (.node (.leaf 0x8c24720e0604808040400284) (.leaf 0x138240c0a126)) (.leaf 0x8c1c09f)) (.node (.leaf 0xc08088) (.leaf 0xada60201c0802180)))) (.node (.node (.node (.node (.leaf 0x3424140d0504008040400284) (.leaf 0xa0080c0a116)) (.leaf 0x906808040400183)) (.node (.leaf 0x800e0402808040400203) (.leaf 0xba6028240c08181))) (.node (.node (.leaf 0x8c1c08c) (.leaf 0x1c08081)) (.node (.leaf 0x100600c08116) (.leaf 0x5808141211f)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x241c06050302008040400287) (.leaf 0x2305118100c08180)) (.leaf 0xe0a0302008040400207)) (.node (.leaf 0xb016085) (.leaf 0xc08086))) (.node (.node (.node (.leaf 0x201208c) (.leaf 0xc0a0b6)) (.leaf 0x381008c)) (.node (.leaf 0x141009f) (.leaf 0x56d30100e12a)))) (.node (.node (.node (.node (.leaf 0x3810120e0504018140c08281) (.leaf 0x4000a5)) (.leaf 0x74183907040240c08201)) (.node (.leaf 0x8040400107) (.leaf 0x28))) (.node (.node (.leaf 0x120341812105) (.leaf 0xe0400804040019c)) (.node (.leaf 0x481a1e0e0504008040400284) (.leaf 0x1502c1410118))))) (.node (.node (.node (.node (.node (.leaf 0x1812085) (.leaf 0x30240400111)) (.leaf 0x9c9a0a0)) (.node (.leaf 0x160e0302008040400207) (.leaf 0x2309038200c0a180))) (.node (.node (.node (.leaf 0x20118201610c) (.leaf 0x601c0907018140402207)) (.leaf 0x9c9a0e0a070400804040029c)) (.node (.leaf 0x28200c08102) (.leaf 0x40040c08100)))) (.node (.node (.node (.node (.leaf 0x302c120e0504808040400284) (.leaf 0x1c0340400109)) (.leaf 0xb09028240c0a181)) (.node (.leaf 0x1c01008b) (.leaf 0x20180802111))) (.node (.node (.leaf 0x9c1208b) (.leaf 0x400083)) (.node (.leaf 0x418340c08108) (.leaf 0xc04028240400184))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x28241410105) (.leaf 0x18120a6)) (.leaf 0x40240c08114)) (.node (.leaf 0x2c0896034201a185) (.leaf 0x30240c08126))) (.node (.node (.node (.leaf 0x38281c1010c) (.leaf 0x7004030140400183)) (.leaf 0x118480c0a116)) (.node (.leaf 0x1c0c0e040302008040400291) (.leaf 0xaaad0201c0400186)))) (.node (.node (.node (.node (.leaf 0x4838301418080504018140c08301) (.leaf 0x504e100c0400192)) (.leaf 0x18083905008040400204)) (.node (.leaf 0x402808040400183) (.leaf 0x402087))) (.node (.node (.leaf 0xc04040341812185) (.leaf 0xe04048380c0a181)) (.node (.leaf 0x1e0e0504008040400203) (.leaf 0x806818100400187))))) (.node (.node (.node (.node (.node (.leaf 0x200e02824141018b) (.leaf 0x118280400107)) (.leaf 0x980a0604808040400203)) (.node (.leaf 0x50480804040019c) (.leaf 0x1814040210e))) (.node (.node (.node (.leaf 0x12838941446120705018140c08301) (.leaf 0x260583820040219c)) (.leaf 0x38200c0a101)) (.node (.leaf 0x181209a) (.leaf 0x530180802106)))) (.node (.node (.node (.node (.leaf 0x1602c1410105) (.leaf 0xc0a0a2)) (.leaf 0x3814120e0302808040400287)) (.node (.leaf 0x28200c08101) (.leaf 0x29810096))) (.node (.node (.leaf 0x4a0a2309018140c08201) (.leaf 0xb09028240c0a182)) (.node (.leaf 0x100e0302008040400211) (.leaf 0x850681810040018e)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x3c1c0a090504008040400284) (.leaf 0x604818100400191)) (.leaf 0x40070402c0c08181)) (.node (.leaf 0x2e028b01a105) (.leaf 0x2824040211c))) (.node (.node (.node (.leaf 0x3907008040400184) (.leaf 0x200e028240c0a182)) (.leaf 0x1c460e05048380c0a201)) (.node (.leaf 0x16ec0504808040400204) (.leaf 0x55568100e101)))) (.node (.node (.node (.node (.leaf 0x907018140c08181) (.leaf 0x58480c0a106)) (.leaf 0xc05060200c08181)) (.node (.leaf 0x6b07008040400184) (.leaf 0x18100802100))) (.node (.node (.leaf 0x46110907018140c08201) (.leaf 0xe080703008040400212)) (.node (.leaf 0xf8070b02028240c08201) (.leaf 0x1412092))))) (.node (.node (.node (.node (.node (.leaf 0x1c1006050302008040400286) (.leaf 0xac12094)) (.leaf 0x1001008b)) (.node (.leaf 0x720e0302008040400207) (.leaf 0x11))) (.node (.node (.leaf 0x8c24800e0805818140c08281) (.leaf 0x48200c0a101)) (.node (.leaf 0xc04028200c08181) (.leaf 0x5a0200c08101)))) (.node (.node (.node (.node (.leaf 0x18160504818140c08201) (.leaf 0x4d024040011c)) (.leaf 0x46120705038200c0a201)) (.node (.leaf 0x702008040400183) (.leaf 0xa605020180802180))) (.node (.node (.leaf 0x14048981610b) (.leaf 0xa08828200c08182)) (.node (.leaf 0x10e0e0504808040400203) (.leaf 0xb06028240400183)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x1) (.leaf 0x85bb81810040018e)) (.leaf 0x46040604808040400203)) (.node (.leaf 0x120e0c04008040400204) (.leaf 0xa0881810040218e))) (.node (.node (.node (.leaf 0x120e0504818140c08201) (.leaf 0x2699608c)) (.leaf 0x8c240e0a0302808040400287)) (.node (.leaf 0xc08093) (.leaf 0x201c0400112)))) (.node (.node (.node (.node (.leaf 0x1c140e080504008040400292) (.leaf 0xa816098)) (.leaf 0xe41c10090302008040400291)) (.node (.leaf 0x907008040400183) (.leaf 0x2309030240c0a182))) (.node (.node (.leaf 0x8c1408c) (.leaf 0x9a0480804040019c)) (.node (.leaf 0x1e0e0302008040400206) (.leaf 0x2d010097))))) (.node (.node (.node (.node (.node (.leaf 0x342406050302008040400287) (.leaf 0x2a81009f)) (.leaf 0x118280c08101)) (.node (.leaf 0x16044b01a105) (.leaf 0x907028240c0a180))) (.node (.node (.node (.leaf 0x120e0804818140c08201) (.leaf 0x1c10080)) (.leaf 0x388c09f)) (.node (.leaf 0x14100a0) (.leaf 0xa60501004040018e)))) (.node (.node (.node (.node (.leaf 0x140d0504008040400204) (.leaf 0x58481412104)) (.leaf 0x28240c0a101)) (.node (.leaf 0x36200201610c) (.leaf 0x2820080211c))) (.node (.node (.leaf 0x13038120e0604808040400284) (.leaf 0x703008040400186)) (.node (.leaf 0x14120a3) (.leaf 0xb00028240400183)))))) (.node (.node (.node (.node (.node (.node (.leaf 0xa090504018140c08201) (.leaf 0x118100c08100)) (.leaf 0x3907040240c08181)) (.node (.leaf 0x600516064201a185) (.leaf 0x1812082))) (.node (.node (.node (.leaf 0x118481c140e080604808040400304) (.leaf 0x402095)) (.leaf 0x3810120e0302808040400286)) (.node (.leaf 0x3aba41c0c0e040302008040400311) (.leaf 0x1555aa6050201c0802200)))) (.node (.node (.node (.node (.leaf 0x120e0504008040400204) (.leaf 0x17880504e100c0400212)) (.leaf 0x720e0c04008040400204)) (.node (.leaf 0xd60e0302008040400207) (.leaf 0x38100402106))) (.node (.node (.leaf 0x8c2418080604808040400284) (.leaf 0x70280c0a114)) (.node (.leaf 0xf07050440c0818a) (.leaf 0x1410084))))) (.node (.node (.node (.node (.node (.leaf 0x241c06050302008040400286) (.leaf 0xc04118280c08180)) (.leaf 0x980e0604808040400203)) (.node (.leaf 0xc0a088) (.leaf 0x18140402106))) (.node (.node (.node (.leaf 0x949c46120705018140c08281) (.leaf 0x3820040211c)) (.leaf 0xe0a070400804040021c)) (.node (.leaf 0x460e0604808040400204) (.leaf 0x530180802100)))) (.node (.node (.node (.node (.leaf 0x504818140c08181) (.leaf 0x96a809f)) (.leaf 0x7058141211f)) (.node (.leaf 0xc0808a) (.leaf 0x20180400112))) (.node (.node (.leaf 0xe0224a0a2309018140c08281) (.leaf 0x58480c0a10f)) (.node (.leaf 0xb07008040400187) (.leaf 0xe))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x1410085) (.leaf 0x40280c08107)) (.leaf 0x4604060480804040021c)) (.node (.leaf 0x70603810120e0c04018140c08301) (.leaf 0x28240400103))) (.node (.node (.node (.leaf 0xc) (.leaf 0x4b0200c0a100)) (.leaf 0x71180c0a10f)) (.node (.leaf 0xa090703008040400204) (.leaf 0x2981409f)))) (.node (.node (.node (.node (.leaf 0x18140c08116) (.leaf 0x48080c0a116)) (.leaf 0x100d0302008040400206)) (.node (.leaf 0x3907008040400183) (.leaf 0x18140400111))) (.node (.node (.leaf 0x3918120e2305018140c08281) (.leaf 0x19416085)) (.node (.leaf 0x541c18150504008040400284) (.leaf 0x141009c))))) (.node (.node (.node (.node (.node (.leaf 0xc0b02824141018c) (.leaf 0x4023030240400183)) (.leaf 0x18080604808040400203)) (.node (.leaf 0x804040011c) (.leaf 0xb09028240c0a1a6))) (.node (.node (.node (.leaf 0x7118241c0e0a0604808040400304) (.leaf 0xb2120704018140402206)) (.leaf 0x941409f)) (.node (.leaf 0xe040302008040400211) (.leaf 0x2b)))) (.node (.node (.node (.node (.leaf 0x2822120e0504018140c08281) (.leaf 0x3020040011c)) (.leaf 0x4b0380c0a10a)) (.node (.leaf 0x8040400112) (.leaf 0x1810080210e))) (.node (.node (.leaf 0x980a0604808040400204) (.leaf 0x702008040400187)) (.node (.leaf 0x18160504808040400204) (.leaf 0x2f)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x6058241c0a090504018140c08301) (.leaf 0x230203024040019c)) (.leaf 0x40280c08101)) (.node (.leaf 0x5c0516034b016185) (.leaf 0xc0a0a6))) (.node (.node (.node (.leaf 0x4838201a0605030200804040030e) (.leaf 0x48380402104)) (.leaf 0x381408c)) (.node (.leaf 0x7403838100c08181) (.leaf 0x57d501816120)))) (.node (.node (.node (.node (.leaf 0x70283810120e0504018140c08301) (.leaf 0x400095)) (.leaf 0x740a3907008040400204)) (.node (.leaf 0xd60a0402808040400203) (.leaf 0x40009c))) (.node (.node (.leaf 0x118441812105) (.leaf 0x1c0c081)) (.node (.leaf 0x28240c08101) (.leaf 0xa06828200400184))))) (.node (.node (.node (.node (.node (.leaf 0x604808040400192) (.leaf 0x118400c08100)) (.leaf 0x9816094)) (.node (.leaf 0x804040011d) (.leaf 0x90701814040218e))) (.node (.node (.node (.leaf 0x388c120e0604808040400284) (.leaf 0x1d5d20a6)) (.leaf 0x48380c0a101)) (.node (.leaf 0x8040400111) (.leaf 0xbb4028240c08181)))) (.node (.node (.node (.node (.leaf 0x382c120e0504818140c08281) (.leaf 0x2410083)) (.leaf 0x1c1009f)) (.node (.leaf 0x1c010096) (.leaf 0x302c0400103))) (.node (.node (.leaf 0x2c8481c1006050302008040400306) (.leaf 0x18100400106)) (.node (.leaf 0x1412082) (.leaf 0x60200c08100)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0xc08081) (.leaf 0x18)) (.leaf 0x2303118100c08181)) (.node (.leaf 0x180a0c04018140c08201) (.leaf 0x400087))) (.node (.node (.node (.leaf 0x160e0504818140c08201) (.leaf 0x33)) (.leaf 0xc0a08f)) (.node (.leaf 0x1410094) (.leaf 0x6058201c0400192)))) (.node (.node (.node (.node (.leaf 0x1302c141010b) (.leaf 0x48080c0a101)) (.leaf 0x100e408b)) (.node (.leaf 0x1c720907008040400203) (.leaf 0x2309030240400183))) (.node (.node (.leaf 0x241c460a0604808040400284) (.leaf 0x26c1c12080302808040400286)) (.node (.leaf 0x18150504008040400204) (.leaf 0x1410083))))) (.node (.node (.node (.node (.node (.leaf 0x806818140c08188) (.leaf 0x154080605830240400203)) (.leaf 0x1180e0302008040400206)) (.node (.leaf 0xe0b008040400190) (.leaf 0x402089))) (.node (.node (.node (.leaf 0x8c24720e0804818140c08281) (.leaf 0x70503820040219c)) (.leaf 0x460e060480804040021c)) (.node (.leaf 0xe040302008040400206) (.leaf 0x53028080211c)))) (.node (.node (.node (.node (.leaf 0xd09018140c0818a) (.leaf 0xa0080c0a10a)) (.leaf 0xc0a096)) (.node (.leaf 0x100a09a) (.leaf 0xba6028240400184))) (.node (.node (.leaf 0x7118181210b) (.leaf 0x1c00c096)) (.node (.leaf 0x100600c0810a) (.leaf 0x5808141210c)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x2824141010c) (.leaf 0x2305030240400184)) (.leaf 0x807038280c08181)) (.node (.leaf 0x9012085) (.leaf 0x704018100402186))) (.node (.node (.node (.leaf 0x8c2406050302008040400287) (.leaf 0x14120b5)) (.leaf 0x1c8c0907118280c0a201)) (.node (.leaf 0x3a01c0c08113) (.leaf 0x56d30100e104)))) (.node (.node (.node (.node (.leaf 0x201a085) (.leaf 0x900018140400187)) (.leaf 0x74183907008040400203)) (.node (.leaf 0xd60e0402808040400211) (.leaf 0x3))) (.node (.node (.leaf 0x2406920241812185) (.leaf 0xc038120e0302808040400287)) (.node (.leaf 0x481a1e0e0504008040400283) (.leaf 0x1502c1410114))))) (.node (.node (.node (.node (.node (.leaf 0x120e0504018140c08201) (.leaf 0x2308118280c08180)) (.leaf 0x4e090704008040400211)) (.node (.leaf 0x160e0302008040400206) (.leaf 0x2309018140400187))) (.node (.node (.node (.leaf 0x4838201a06050302008040400311) (.leaf 0xb0160b5)) (.leaf 0x2726838281c10181)) (.node (.leaf 0x704038100c08181) (.leaf 0x1c)))) (.node (.node (.node (.node (.leaf 0x120e0504808040400204) (.leaf 0x2505118480c0a180)) (.leaf 0x160e0907028240c0a201)) (.node (.leaf 0x5b80141210b) (.leaf 0x18160a0))) (.node (.node (.leaf 0x704018140c08181) (.leaf 0xc08080)) (.node (.leaf 0x4081c0c0811a) (.leaf 0xc04028240400183))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x6050302008040400207) (.leaf 0x402c0c08101)) (.leaf 0x40240c08101)) (.node (.leaf 0x16034201a105) (.leaf 0x1810040210e))) (.node (.node (.node (.leaf 0x1c1008c) (.leaf 0x7003030140400187)) (.leaf 0x941c4a0a2309038280c0a281)) (.node (.leaf 0x1412094) (.leaf 0x14c0a060581004040020e)))) (.node (.node (.node (.node (.leaf 0x301418080504018140c08281) (.leaf 0x31)) (.leaf 0x18083905008040400203)) (.node (.leaf 0x302008040400191) (.leaf 0x27))) (.node (.node (.leaf 0x241c18080604808040400284) (.leaf 0x13a0e650580804040021c)) (.node (.leaf 0x8040400122) (.leaf 0x806818100400186))))) (.node (.node (.node (.node (.node (.leaf 0x18140c0810f) (.leaf 0x2305030240400183)) (.leaf 0x118400c08101)) (.node (.leaf 0x302808040400191) (.leaf 0xb09028240400184))) (.node (.node (.node (.leaf 0x941446120705018140c08281) (.leaf 0x98160a3)) (.leaf 0x941c09f)) (.node (.leaf 0x1c140c090702008040400283) (.leaf 0x802087)))) (.node (.node (.node (.node (.leaf 0x70283810120e0504008040400304) (.leaf 0x1814040010e)) (.leaf 0x120e0302808040400207)) (.node (.leaf 0x16) (.leaf 0x29810097))) (.node (.node (.leaf 0x46120604808040400204) (.leaf 0x70580c0a10f)) (.node (.leaf 0x40380c08101) (.leaf 0x58001412126)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x7058241c06050302008040400307) (.leaf 0xaa040302c0400183)) (.leaf 0x80460604808040400204)) (.node (.leaf 0xb01a1c080907008040400284) (.leaf 0x28240c0a126))) (.node (.node (.node (.leaf 0x1c838201210c) (.leaf 0xb0702824040219c)) (.leaf 0x7118381411f)) (.node (.leaf 0xb763a01c0c08193) (.leaf 0x100e097)))) (.node (.node (.node (.node (.leaf 0x3828120e0504018140c08281) (.leaf 0x960b028240c0a180)) (.leaf 0xc04008040400183)) (.node (.leaf 0x2016085) (.leaf 0x400092))) (.node (.node (.leaf 0x1211c1812105) (.leaf 0x38201c0c101)) (.node (.leaf 0xf8070302008040400211) (.leaf 0x14120a6))))) (.node (.node (.node (.node (.node (.leaf 0x18140c08114) (.leaf 0x4c05030240400184)) (.leaf 0x805840240c08181)) (.node (.leaf 0x12080302808040400206) (.leaf 0x6))) (.node (.node (.leaf 0x8c24800e0604808040400284) (.leaf 0xf)) (.node (.leaf 0x50141410102) (.leaf 0x80081810040018e)))) (.node (.node (.node (.node (.leaf 0x6058141210c) (.leaf 0x268120a9)) (.leaf 0x118481812120)) (.node (.leaf 0x14) (.leaf 0x55530100c101))) (.node (.node (.leaf 0x981608b) (.leaf 0xa08828200c08180)) (.node (.leaf 0xb08828240c08181) (.leaf 0xc0b028240400184))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x8040400103) (.leaf 0xbb0881810040018e)) (.leaf 0x118100c08101)) (.node (.leaf 0x6020201a105) (.leaf 0x1e0e0a08828200c08200))) (.node (.node (.node (.leaf 0x10070141210b) (.leaf 0x194160a9)) (.leaf 0x46120302808040400207)) (.node (.leaf 0xa080703008040400204) (.leaf 0x201c0802111)))) (.node (.node (.node (.node (.leaf 0x13934141010b) (.leaf 0x29)) (.leaf 0x402c0c08108)) (.node (.leaf 0x120e0302808040400206) (.leaf 0x402086))) (.node (.node (.leaf 0x120e2305018140c08201) (.leaf 0x4d83a681210c)) (.node (.leaf 0x1e0e0a08828200c08201) (.leaf 0x28200c08100))))) (.node (.node (.node (.node (.node (.leaf 0xb0702824141018c) (.leaf 0xaa04030240400186)) (.leaf 0x2305008040400187)) (.node (.leaf 0x7058141210c) (.leaf 0x1c160907028240c0a200))) (.node (.node (.node (.leaf 0x604808040400198) (.leaf 0x705018140402187)) (.leaf 0x1c460604808040400212)) (.node (.leaf 0xe080504008040400204) (.leaf 0x100e0a6)))) (.node (.node (.node (.node (.leaf 0x3834120e0504018140c08281) (.leaf 0xa008141210c)) (.leaf 0x8040400125)) (.node (.leaf 0x1b100d60e0402808040400283) (.leaf 0x18100802111))) (.node (.node (.leaf 0x4d05118441812185) (.leaf 0xe0060602808040400207)) (.node (.leaf 0x1f81cf8070302008040400291) (.leaf 0xb00028240c08180)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x18140c0810a) (.leaf 0x2303030240400184)) (.leaf 0xe0a0604808040400203)) (.node (.leaf 0x1c180907018140c08201) (.leaf 0x30240400104))) (.node (.node (.node (.leaf 0x118481c1406050302008040400307) (.leaf 0x4020a1)) (.leaf 0x388c1c0a0907118280c0a281)) (.node (.leaf 0xc090703008040400204) (.leaf 0xada60201c0802191)))) (.node (.node (.node (.node (.leaf 0x342406050302008040400286) (.leaf 0x17880504e100c040021c)) (.leaf 0x40240c0811a)) (.node (.leaf 0x20140c08102) (.leaf 0x38100402103))) (.node (.node (.leaf 0x1c080907018140c08201) (.leaf 0xb0160a3)) (.node (.leaf 0x481a1e0e0302008040400286) (.leaf 0x18080806818100400206))))) (.node (.node (.node (.node (.node (.leaf 0x241c06050302008040400291) (.leaf 0x18082305030240400204)) (.leaf 0x1a)) (.node (.leaf 0x160e0504808040400203) (.leaf 0x38200c0a100))) (.node (.node (.node (.leaf 0x201608c) (.leaf 0x1c080907018140402206)) (.leaf 0x2c8489c12120)) (.node (.leaf 0x704008040400184) (.leaf 0x2d)))) (.node (.node (.node (.node (.leaf 0x141208b) (.leaf 0x8c14081)) (.leaf 0xc0a094)) (.node (.leaf 0x180a088) (.leaf 0x100c094))) (.node (.node (.leaf 0x4a0e2309018140c08201) (.leaf 0x280e050480804040021c)) (.node (.leaf 0x800c160e0504808040400284) (.leaf 0x1412081))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x504008040400184) (.leaf 0x402c0c08107)) (.leaf 0xe080302008040400206)) (.node (.leaf 0x38a8120e0c04018140c08281) (.leaf 0x28240400104))) (.node (.node (.node (.leaf 0x18140c08102) (.leaf 0x30140400103)) (.leaf 0xe0a0302808040400207)) (.node (.leaf 0x13) (.leaf 0xa6050201c0802180)))) (.node (.node (.node (.node (.leaf 0x8040400118) (.leaf 0x6100c040011c)) (.leaf 0x720a0302008040400207)) (.node (.leaf 0x8040400106) (.leaf 0x1b))) (.node (.node (.leaf 0x301008c) (.leaf 0x4e839941610c)) (.node (.leaf 0x140e0504008040400203) (.leaf 0xc08091))))) (.node (.node (.node (.node (.node (.leaf 0x241c0605030200804040028e) (.leaf 0x40230402c0c08180)) (.leaf 0x100e030200804040020e)) (.node (.leaf 0x302008040400187) (.leaf 0xb09018140400187))) (.node (.node (.node (.leaf 0x8c1c0e0a0604808040400284) (.leaf 0x4e4d070503820040221c)) (.leaf 0x4a0e2505118480c0a201)) (.node (.leaf 0xe080604808040400204) (.leaf 0x4)))) (.node (.node (.node (.node (.leaf 0x3424140d0504018140c08282) (.leaf 0x15)) (.leaf 0x907028240c0a181)) (.node (.leaf 0x602808040400183) (.leaf 0xba602824080219c))) (.node (.node (.leaf 0x980e0604808040400204) (.leaf 0x70581412120)) (.node (.leaf 0xc0b028240c08181) (.leaf 0x5800141212a)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x7058241c0a090504018140c08301) (.leaf 0xc080a2)) (.leaf 0x100d0302008040400207)) (.node (.leaf 0x18070241c06050302008040400307) (.leaf 0x402092))) (.node (.node (.node (.leaf 0x1c0a0907008040400204) (.leaf 0x1c0a0907018140402207)) (.leaf 0xe05048380c0a181)) (.node (.leaf 0x5838141211f) (.leaf 0x2a)))) (.node (.node (.node (.node (.leaf 0x907008040400184) (.leaf 0xc0a08e)) (.leaf 0x498440c08108)) (.node (.leaf 0x1001c100b030200804040028e) (.leaf 0x400091))) (.node (.node (.leaf 0x2711890221c0a0907018140c08301) (.leaf 0xe080602808040400203)) (.node (.leaf 0x16060504808040400204) (.leaf 0x1810040010e))))) (.node (.node (.node (.node (.node (.leaf 0x18140c08113) (.leaf 0x4c05030240400183)) (.leaf 0x807038200c08181)) (.node (.leaf 0x241008b) (.leaf 0x30240400106))) (.node (.node (.node (.leaf 0x20038201610c) (.leaf 0x1d00e0a6)) (.leaf 0x907038200c0a181)) (.node (.leaf 0xf00e0302008040400206) (.leaf 0x40040c0810e)))) (.node (.node (.node (.node (.leaf 0x5838141210c) (.leaf 0x904018140400186)) (.leaf 0xe080604808040400206)) (.node (.leaf 0x20) (.leaf 0x20180400106))) (.node (.node (.leaf 0x9c9a08b) (.leaf 0x18100400107)) (.node (.leaf 0x10a0d030200804040020e) (.leaf 0xc0b028240c08180)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x5) (.leaf 0x30200400104)) (.leaf 0x8c1446040604808040400283)) (.node (.leaf 0x3810120e0c04018140c08281) (.leaf 0x1e0e0a08818100402211))) (.node (.node (.node (.leaf 0x8024160e0504818140c08281) (.leaf 0x906018140400187)) (.leaf 0x1c460907038280c0a201)) (.node (.leaf 0x3aba40c0810f) (.leaf 0x302c0400104)))) (.node (.node (.node (.node (.leaf 0x28091302c141018b) (.leaf 0x504848000c0a180)) (.leaf 0x3905008040400183)) (.node (.leaf 0x1c720804808040400212) (.leaf 0x1c10081))) (.node (.node (.leaf 0x71183814120e2305018140c08301) (.leaf 0x26996085)) (.node (.leaf 0x504008040400192) (.leaf 0x14100a6))))) (.node (.node (.node (.node (.node (.leaf 0x200900804040018d) (.leaf 0x2a88c09f)) (.leaf 0x1180e4608918280c08201)) (.node (.leaf 0x10048141210b) (.leaf 0xe0b02824040219c))) (.node (.node (.node (.leaf 0x1c1408c) (.leaf 0x4e09070503820040221c)) (.leaf 0x302808040400187)) (.node (.leaf 0x14120a0) (.leaf 0x80209c)))) (.node (.node (.node (.node (.leaf 0xd09018140c08196) (.leaf 0x6380c0400109)) (.leaf 0x104b00c0a10a)) (.node (.leaf 0x4007008040400184) (.leaf 0x28240c08102))) (.node (.node (.leaf 0x8c2208c) (.leaf 0x38181c08101)) (.node (.leaf 0x40340c08108) (.leaf 0xb80181810040018e)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x241c0a090504008040400284) (.leaf 0x4000a2)) (.leaf 0x70500804040018e)) (.node (.leaf 0x16034b016105) (.leaf 0xc0809e))) (.node (.node (.node (.leaf 0x804818140c08194) (.leaf 0x4020a5)) (.leaf 0x381009f)) (.node (.leaf 0x3a01c0c0810f) (.leaf 0x15f5406058201c0400212)))) (.node (.node (.node (.node (.leaf 0x7020241c06050302008040400306) (.leaf 0x1412080)) (.leaf 0x74183907008040400204)) (.node (.leaf 0x100b030200804040020e) (.leaf 0xd))) (.node (.node (.leaf 0x4904120341812185) (.leaf 0xe040602808040400203)) (.node (.leaf 0xf0700804040018d) (.leaf 0x40008d))))) (.node (.node (.node (.node (.node (.leaf 0xe05008040400190) (.leaf 0xc04030240400183)) (.leaf 0x9c9a094)) (.node (.leaf 0x160e0504808040400212) (.leaf 0x38200402106))) (.node (.node (.node (.leaf 0x1008c120e0604808040400284) (.leaf 0x38180402104)) (.leaf 0x2605838200c0a181)) (.node (.leaf 0x504008040400183) (.leaf 0x40040c08111)))) (.node (.node (.node (.node (.leaf 0x302c120e0504818140c08281) (.leaf 0x48200c0a100)) (.leaf 0x280e0b09028240c0a201)) (.node (.leaf 0x1c01009f) (.leaf 0x302c0400107))) (.node (.node (.leaf 0x9c12085) (.leaf 0xc080a6)) (.node (.leaf 0x418340c0811a) (.leaf 0x18160806818100400207))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x18140c08108) (.leaf 0x9)) (.leaf 0x100d030200804040020e)) (.node (.leaf 0x38301c080907018140c08281) (.leaf 0x30240400103))) (.node (.node (.node (.leaf 0x1c140e080604808040400284) (.leaf 0x34)) (.leaf 0x4a0e2309038280c0a201)) (.node (.leaf 0x3aba40c08108) (.leaf 0x55568181610f)))) (.node (.node (.node (.node (.leaf 0x907018140c08196) (.leaf 0x504e100c040019c)) (.leaf 0xc04040240c08181)) (.node (.leaf 0x30200804040018e) (.leaf 0x402083))) (.node (.node (.leaf 0x48550c04040341812205) (.leaf 0x90120a3)) (.node (.leaf 0xf0705044141018c) (.leaf 0x22))))) (.node (.node (.node (.node (.node (.leaf 0x8040400110) (.leaf 0x2305018100400187)) (.leaf 0x4c05118440c08181)) (.node (.leaf 0x120e0504808040400203) (.leaf 0x30240c0a102))) (.node (.node (.node (.leaf 0x2309018140c08196) (.leaf 0x28091302c0c0a1a6)) (.leaf 0x705008040400187)) (.node (.leaf 0x705038100c08181) (.leaf 0x530180802107)))) (.node (.node (.node (.node (.leaf 0x3828120e0504008040400284) (.leaf 0x46120604818140400211)) (.leaf 0x382c120e0302808040400287)) (.node (.leaf 0xc08096) (.leaf 0xa604018100802180))) (.node (.node (.leaf 0x3806808040400189) (.leaf 0x58481412120)) (.node (.leaf 0xb07028240c08181) (.leaf 0x8506818100400191)))))) (.node (.node (.node (.node (.node (.node (.leaf 0x2c2406050302008040400287) (.leaf 0x154080605830240400204)) (.leaf 0x800e0604808040400203)) (.node (.leaf 0x6308ae028b01a185) (.leaf 0x18140402111))) (.node (.node (.node (.leaf 0x806808040400189) (.leaf 0x200e028240c0a1a6)) (.leaf 0x1c0a0907008040400203)) (.node (.leaf 0x141209f) (.leaf 0xaaad0302c0400187)))) (.node (.node (.node (.node (.leaf 0x18140504018140c08201) (.leaf 0x58480c0a107)) (.leaf 0xc0a081)) (.node (.leaf 0xd60e0402808040400203) (.leaf 0x400098))) (.node (.node (.leaf 0x13014120e0604808040400284) (.leaf 0xe00e0602808040400203)) (.node (.leaf 0x3e01c0c08108) (.leaf 0x141209c))))) (.node (.node (.node (.node (.node (.leaf 0x1c1406050302008040400287) (.leaf 0xac12098)) (.leaf 0x80080805840240c08201)) (.node (.leaf 0x720e0904008040400203) (.leaf 0xe23030240c0a182))) (.node (.node (.leaf 0x1108c800e0604808040400284) (.leaf 0x120a0302808040400207)) (.node (.leaf 0x180a0c04028200c08201) (.leaf 0x5a0200400103)))) (.node (.node (.node (.node (.leaf 0x160d0504808040400204) (.leaf 0x9a04848200c0a191)) (.leaf 0x704008040400186)) (.node (.leaf 0x703008040400184) (.leaf 0x100e082))) (.node (.node (.leaf 0x120e0704018140c08201) (.leaf 0xa08828200c081a6)) (.node (.leaf 0x10e0e0504808040400204) (.leaf 0xb06028240400184)))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofRows : BT (Nat × Nat × Nat) := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0x14100c0804006e,0x0,0x3c2c001c3c2b801bbc2b001b3c2940197c28c018fc2700173c26c016fc268016bc2640167c2600163c2440147c2400143c23c013fc238013bc2000101e)) (.leaf (0x988c201c18140c0889,0x5414604d308c2e06a87,0x202020101b915b900b5005))) (.node (.leaf (0xed209020181465,0x0,0x0)) (.leaf (0x8c241c14100c0804009a,0x50cc3d98b304f46a98d32f65c224a,0x3090308030303010184705)))) (.node (.node (.leaf (0x3828201c18141078,0xf40483c05a0ec5,0x8100520452003b004)) (.leaf (0xf8388c1814100c0887,0x5026d072a544,0xea001))) (.node (.leaf (0x44201814100c0877,0x130264494921310f048c7,0x45281)) (.leaf (0xa8201814100c0804009a,0xc618bc282fa971fe2fb7f2fe09,0x370737002447244004))))) (.node (.node (.node (.leaf (0x442820181056,0xf03a0883,0x0)) (.leaf (0xce4ce81814100c0887,0x4b69642,0x12a701))) (.node (.leaf (0x38aca82018141076,0x20c058278220960f46,0x56001)) (.leaf (0x2e82c201814100c0889,0xcf874736fa5f41d9618f9c8,0x22201aec1df703)))) (.node (.node (.leaf (0xe8308c241456,0x4f02513a25c4,0xc1001)) (.leaf (0x171209018140c0876,0xb401,0x0))) (.node (.leaf (0x30281c1814100c0889,0x5bcab1712966581a00b36e6149,0x6e281)) (.leaf (0x291c01814100c0804009b,0x16d2d8d7645b5f9145f47,0x37123c107711fc103a62b6d2b5d235d1ed7009)))))) (.node (.node (.node (.node (.leaf (0x443028201855,0x3a06c2,0x27002500180021700e7021000e007)) (.leaf (0x9c98201814100c0889,0x17d42c82cd41a61e85ec7,0x22202090609022106010621020101a72931009))) (.node (.leaf (0xf0f8201c181065,0x0,0x121001)) (.leaf (0x2c014100c08040078,0x732e61cbb96726e086,0x199b01)))) (.node (.node (.leaf (0x44b02018141066,0x1982201e0744,0x0)) (.leaf (0xec941c1814100c0888,0x28e55a0483,0x276029f0275012e004))) (.node (.leaf (0x2dc0201c1814100c0899,0x5acb79720e65c45,0x1a301a10048283)) (.leaf (0x9700140c08040078,0x237c214e70804,0x22c701))))) (.node (.node (.node (.leaf (0xb038302820181476,0x15c2b04f02c1545,0x620061002)) (.leaf (0x50381814100c0878,0x4881907425c0485,0x25c00b328a9703))) (.node (.leaf (0x12090b020181466,0x22a15c2,0x1617161002)) (.leaf (0xe48c2018140c0804009a,0x41b82e83589bdb834c3c7,0x36102037203003)))) (.node (.node (.leaf (0x11510242018141076,0x1782fc2,0x0)) (.leaf (0x201c1814100c08008b,0x45b4b60f400a5ec6,0x2e502e10171703))) (.node (.leaf (0x81f82018141067,0x431343ba77c4,0xaa0050c02)) (.leaf (0x90b014100c08040089,0x24db22672d5259c904c001c8,0x3e403c807c803cf03e307e207e107e303e203e103c70395c2bd72bd00e))))))) (.node (.node (.node (.node (.node (.leaf (0x4834302c2454,0x781,0x112811000b7c3)) (.leaf (0x104201c1814100c0888,0x10e1cd4403004,0x20d00e1002))) (.node (.leaf (0x149342018141065,0x2b0960f43,0x111001)) (.leaf (0x2981814100c0804008c,0x5f5aeb5c0040045,0x328132513280b250b1b0f160f280325031b0716071b0316031113110b1100f)))) (.node (.node (.leaf (0x4438302018141076,0x1e4258320f00f45,0x8800910028003)) (.leaf (0xec381814100c0878,0x13028050c17836542a807,0x2930291028c0114004))) (.node (.leaf (0x194201c1814100c0889,0x14d2785309492b1124ec7,0x18f0185002)) (.leaf (0x531814100c08040089,0x45c890daa2db284ca9907,0x1f7c1ee702))))) (.node (.node (.node (.leaf (0x38a028201856,0xb03308a1104,0x3d001)) (.leaf (0x382c1814100c0879,0x16ca0a630247842426b3380c89,0x259025702560254024e024b2a51065101812977357728ad297f01751575009d010))) (.node (.leaf (0x78b0302018141076,0x878220960f44,0x143001)) (.leaf (0x4030201814100c080400a9,0x5f07ac2,0x1dbc1ea71ea003)))) (.node (.node (.leaf (0xfc941c18141065,0x2c81,0x0)) (.leaf (0x1c01c1814100c087b,0x200201c3,0x2d902b812d712d612d312b80ad70ad60ad30a6529fc2ab802d702d602d3026521fc22651dfc1ed1019e119e099e017))) (.node (.leaf (0x3c1c1814100c0879,0x36e02ca597d0064ac951c039a12ca,0x1d601d501d301d1004)) (.leaf (0x982414100c0804008b,0x1171a3ca1768d51d548f4c0d309,0x3d102ab73236f23470a005)))))) (.node (.node (.node (.node (.leaf (0x402824201c1866,0x520a02,0x2fc0147c1c0014284)) (.leaf (0x248201c1814100c0889,0x4905c0a7a472549186,0x22f0231022b04e2704))) (.node (.leaf (0x9824201c18141079,0x347a80f00e3d05,0x138012401350082013100c604b5004c008)) (.leaf (0x302814100c0804008a,0x15aa3c37a2cf5e82fc5f4f3de73cd798614d,0x3340331073102f1c2e2cae2c1d0c07)))) (.node (.node (.leaf (0x4480242018141077,0x440720f603c4,0x3a281)) (.leaf (0x501c1814100c0878,0xb1c4492d58c0485,0x25c0134c134703))) (.node (.leaf (0x81d82018141067,0x431953366604,0xaa0050282)) (.leaf (0x26d9418140c08040089,0x47f8f8c1207c7e5811f47,0x22172ae002))))) (.node (.node (.node (.leaf (0xbc382018141066,0xc60f42,0x0)) (.leaf (0xf0ec9c18100c0876,0x6c9cc2,0xc9001))) (.node (.leaf (0x38201c18141069,0x5e00e3d03,0x138051c0538011c00a80080006)) (.leaf (0xa88c20140c08040089,0x5eb0a21c2fb86e5c06,0x36b02367217003)))) (.node (.node (.leaf (0x9038a88c201465,0x9c19c0dc3,0xf1001)) (.leaf (0x28201c1814100c080400aa,0x2fc5f65b97d2f930a5c01e184342604b,0x2f1017cc17c703))) (.node (.leaf (0x20480201814100c78,0x4d0f91a80e66985,0x7b29f201f101a2144)) (.leaf (0x34814100804006b,0x1da2f4004d544,0x3dc2bb5c02)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x34302c2824201c76,0x200342,0x1428140013000f00092809006)) (.leaf (0x1e89c8c1814100c0888,0x215358610e52144265c07,0x0))) (.node (.leaf (0x13c382018141065,0x1b628c2,0x0)) (.leaf (0xf42414100c08040089,0x2a56809e8d53324e63987,0x304018f702)))) (.node (.node (.leaf (0x64382018141065,0x158160bc16c4,0x1d001)) (.leaf (0xed209018140c0876,0x0,0x100001))) (.node (.leaf (0x1981814100c0867,0x14028a5103,0x18d0189002)) (.leaf (0x2f10241814100c0889,0x113d8ea6589c9905,0x38a038902a629dfc1af705))))) (.node (.node (.node (.leaf (0x8c2824201c18141088,0x340480b43,0x4b0049002)) (.leaf (0x241c1814100c087b,0x12604be01c4,0x2cf02ce02bb02b802b506ac06ab06a2066506b502ac02ab02a20265024901dc299221921d921192097b017115710004018))) (.node (.leaf (0x90b0302018141076,0x430278580ae0885,0x61001)) (.leaf (0x4014100c08040079,0x7a4cf5aa3f43d6fedfebfa7e0634a,0x347074702f2c2e3cae3c1d1c06)))) (.node (.node (.leaf (0xec9c2018141066,0x548a80240f44,0xc9001)) (.leaf (0x170c0381814100c0887,0x136a6c22eb504,0x2c902c106870567004))) (.node (.leaf (0x4830281814100c0887,0x1c33847043,0x1c60076285e703)) (.leaf (0x44b014100c08040088,0x24a9e19380c84,0x2537253002)))))) (.node (.node (.node (.node (.leaf (0x44383028201865,0x1b01c0683,0x1d0029002)) (.leaf (0xe81814100c0869,0x4f1493685b04,0x19a199a058e003))) (.node (.leaf (0x94201c18141068,0x90ed01e3b04,0x127712e011e00f8012900de74cb00c470ba004b00a)) (.leaf (0x2c81814100c0804008b,0x6b6d69d9bb2004ec4beb5d5ecec0a,0x32703230f1a0f2603151315086)))) (.node (.node (.leaf (0x382c201c18141078,0x178190730e403c5,0xab00a9003b003)) (.leaf (0x38a01814100c0878,0x570ae51c1312603f06,0x25c01b02936003))) (.node (.leaf (0x38282018141067,0x60c0383430e6185,0x4e281)) (.leaf (0x941814100c0804008a,0x35b60903e2a3422d42247,0x3a903a1032dc23d729c005))))) (.node (.node (.node (.leaf (0x78b82018141065,0x960f42,0x0)) (.leaf (0x949c9818140c0877,0x124fe8cd3f0944fa4c47,0x26900b7002))) (.node (.leaf (0x18cc03820181065,0x2c4642,0x169001)) (.leaf (0x104201814100c08040099,0x83705d1042a8570a46,0x36702107610003)))) (.node (.node (.leaf (0xec911820181065,0xc706c0f43,0x0)) (.leaf (0x2c241c1814100c08009a,0x25c69d3a2ea4c81d06,0x2eb02e92ae90174c174705))) (.node (.leaf (0x8030201814100c0888,0xf39332de0904,0x732893002)) (.leaf (0x381c14100c0804008b,0xd39a1b194c001c5,0x3da07da03cd0398c2cf72ce006))))))) (.node (.node (.node (.node (.node (.leaf (0x445428201854,0x0,0x19001)) (.leaf (0x1e88c1c1814100c0889,0x2143da604451704006987,0x21902080202003))) (.node (.leaf (0xfcec3818141065,0x0,0x117001)) (.leaf (0x2aeaaa4100c08040089,0x37a6f88cdbdb756e6dd07,0x196b01)))) (.node (.node (.leaf (0x38d02018141067,0x2d8330560f44,0x9a0099002)) (.leaf (0xf8ec1c1814100c0887,0x1522a35449cc4,0x299011f002))) (.node (.leaf (0x1b1001814100c0878,0x1572c057caf15d2aa2cc7,0x199001)) (.leaf (0x50241814100c0804009a,0x11222c8748a8d885,0x39001f6c1f5738c4b8c0264006))))) (.node (.node (.node (.leaf (0x34302824201c141087,0xd0160283,0x5e005b00590008004)) (.leaf (0x6c44381814100c0887,0x9c01,0xaf28a6002))) (.node (.leaf (0x188783820181065,0x0,0x156001)) (.leaf (0x2f814100c08040079,0x8660540780d0245,0x0)))) (.node (.node (.leaf (0x10430241c141066,0x16c2d02,0xd4001)) (.leaf (0x1ce901c1814100c0889,0xb49562f2b94b616a5c85e8092e30965f4c,0x2152a1521ff29ff21fe1c5))) (.node (.leaf (0x48201814100c0878,0x760e19d739c12c5,0x71701)) (.leaf (0x38a014100c08040089,0x95d2691c4ac6443f06,0x3cf0389c2b272a8004)))))) (.node (.node (.node (.node (.leaf (0x443828201856,0xe81b0340384,0x39702d7c39002d2828005)) (.leaf (0x24ce8a818140c0876,0x25341c79c3,0xf3701))) (.node (.leaf (0x38982018141068,0x587f80f00e3d05,0x11d0136008100c704b90052006)) (.leaf (0xaca82820180c08040098,0xdfbd42e05c44,0x1c371c3002)))) (.node (.node (.leaf (0xe0949c98201865,0x1262482,0x0)) (.leaf (0x2581c1814100c087a,0x558a59292d25f45,0x2ba02b906b9024a01eb285))) (.node (.leaf (0x8dd0201c1814100c89,0x17c3025a8d308a3545c07,0x1bb01ba01b901ab004)) (.leaf (0x28818140c0804007a,0x1225acb5d60a5f45,0x2b9001))))) (.node (.node (.node (.leaf (0x4c28201c18141077,0x358210c814c4,0x6d7076705e0030284)) (.leaf (0x118241c1814100c0889,0x88c98a061829d05,0x27900e2002))) (.node (.leaf (0x4480201814100877,0x3907b24e03c4,0x41281)) (.leaf (0x304aca8140c08040088,0x43f87cf4c3,0x0)))) (.node (.node (.leaf (0x9430201c141067,0x9f07a0903,0xf900f200c0703)) (.leaf (0xf42014100c08040089,0x458c597d88c2e06a86,0x18f701))) (.leaf (0x2142c1c1814100c0889,0x3f46349614d29e1cc6,0x1f701f90082c03)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0x24201c1814106a,0x800c01c3,0x1707170015c0139013074b4753004b4053070b4713000b40084000500e)) (.leaf (0x30e48c1c140c0878,0x144520f4008385,0x20500bd002))) (.node (.leaf (0xed249020141065,0x0,0x0)) (.leaf (0xec14100c08040078,0x1522a367ccf472a886729cc8,0x30703050188703)))) (.node (.node (.leaf (0x2c24201c18141079,0x120e40c83887009003c7,0xb270b170ad709770b200b100ad00a870a8009d009700850043003e043e0006010)) (.leaf (0x90b08c1814100c0887,0x9b948a984e45005,0xfc001))) (.node (.leaf (0xe4241c1814100c0889,0x2744e4019381e82586,0x18f018e01870185004)) (.leaf (0x308241814100c08048b,0x25f6b310c3,0x38d078d038b033e29a573870385007))))) (.node (.node (.node (.leaf (0x382c282018141077,0x66058190310440b06,0x460045002)) (.leaf (0xa8201c1814100c0889,0x29a5312ea5c2564006,0x2360217013a003))) (.node (.leaf (0x7838a82018141076,0x2c0882583d0b44286,0x143001)) (.leaf (0x302c14100c0804008a,0x19f35467afcdf93f13b2c2185b097e0634c,0x34b034a034903480345074502f1c2e2cae2c1d0c0a)))) (.node (.node (.leaf (0xe88c2420181467,0xa413a03c3,0xc500c0002)) (.leaf (0x17090b01814100c0887,0x2984dc9b03,0x2c10563002))) (.node (.leaf (0x343028201c14100c0898,0xdb92b2541844,0x1c500582858003)) (.leaf (0x2c241c14100c0804009b,0x92ec964b495262785f9a5f8aec69f94947b8d3e2c34e680d0cda007927249314918a40c9a,0x3cdc7cd7fc57fcdc3cd2bc52bcd73cd03c502fbc2e8cae8c249c2fb72e89ee8724972fb02e84ae80249015)))))) (.node (.node (.node (.node (.leaf (0x686c2032,0x0,0x0)) (.leaf (0x1e8981814100c0879,0x23b2fa6d0e61a63668e87,0x21901cd0208060201b4285))) (.node (.leaf (0xf424201c18141078,0xc00340508c1cc0f46,0x11e011d00ca003)) (.leaf (0x2bc1814100c0804008a,0x1c130474cda1c0abd7289808,0x31f019db314103)))) (.node (.node (.leaf (0x442c2018141067,0x3c00f0660884,0x36001)) (.leaf (0x164982418140c0878,0x55eac93e2344c83dc6,0x2a50132002))) (.node (.leaf (0x1cc201c1814100c0889,0x5e8a69692f25b0bc1772565d89,0x0)) (.leaf (0x2688c1814100c0804009a,0x2fad6a3516a6762246,0x277001))))) (.node (.node (.node (.leaf (0xb438302018141076,0x5c0b61683,0x0)) (.leaf (0x50241c1814100c0889,0xc83a12e0900485,0x2562a6000b2c0b1704))) (.node (.leaf (0x4490b02018141076,0x2c03305615c4,0x0)) (.leaf (0x342014100c08040089,0x42784ceadaaafb5f25c07,0x22f701)))) (.node (.node (.leaf (0xb039182018141076,0x2b09e15c3,0x0)) (.leaf (0x483c1814100c080088,0x3c3866843,0x0))) (.node (.leaf (0x80301814100c0878,0x8626666c3d98d2de5c47,0x1e5006f282)) (.leaf (0x4490b014100c08040098,0x24db226732cc4,0x2c572c5002))))))) (.node (.node (.node (.node (.node (.leaf (0x4c302c28201c65,0x841,0x150010700d283)) (.leaf (0x1188c201c1814100c0899,0x442819111cd2e00906,0x21501ff15ff00e5004))) (.node (.leaf (0xec382018141067,0x198310960bc158b91c80d88,0x11a00f701190115010900dc006)) (.leaf (0x29c201814100c08040099,0x1b5b636c8d657baf55ec610c0b6a31ada5b43676ccd950,0x194c01)))) (.node (.node (.leaf (0x4480302018141076,0x4a09c2,0x2d001)) (.leaf (0xec388c1814100c0888,0x501392a15409cc5,0x280028e027f011b004))) (.node (.leaf (0x1b028201814100c0888,0xaa9542a6548a784b0685448,0x0)) (.leaf (0x31c501814100c080489,0x118994a6533f1505,0x1f0c1f073960395004))))) (.node (.node (.node (.leaf (0xa8302824201c181487,0x2604b0920f44,0x570055002)) (.leaf (0x441814100c0868,0x338120bea704c60486,0x2550253065301802976357628a12a532e5329800176157600a100d))) (.node (.leaf (0x16c78382018141076,0x2264482,0x1580155002)) (.leaf (0x2f02c14100c08040089,0x1d184404806fc05,0x35301cfc3439f4371f9705)))) (.node (.node (.leaf (0x1043830141055,0xbc2d02,0xd5001)) (.leaf (0x99d5c01814100c0889,0xb796e96c3168e96e16a5b65cc7a2da5b05f4d,0x2082a0821ba29ba21ab1c5))) (.node (.leaf (0x84481c1814100c0887,0x70c1,0x0)) (.leaf (0x1649824140c08040089,0x32e94929d9a23494c3dc7,0x3d502ae72a4003)))))) (.node (.node (.node (.node (.leaf (0x6c4428201855,0x1a03a06c3,0x2728352827003500212821006)) (.leaf (0xea48201814100c0888,0xd317148c12c4,0xec701))) (.node (.leaf (0x80242018141067,0x7d8fa08c03c4,0xaa004e002)) (.leaf (0xb43014100c08040089,0x1aa3cd7986144,0x0)))) (.node (.node (.leaf (0x8c24201c18141079,0x4588a01e2244,0x12f012801250124011c00fa00ed009700e500e200d100c600bc00b5004800f)) (.leaf (0x39941814100c0879,0x9b4090072522245,0x2b201f729e22938704))) (.node (.leaf (0xc9d0201814100c78,0x30a5c0d11a134a6906,0x1b5001)) (.leaf (0x27c1814100c0804008b,0x18246b002001ad35911310c8,0x3b502b5002))))) (.node (.node (.node (.leaf (0x3c38342018141076,0xa21a42,0x5a0013c02)) (.leaf (0xece09c18100c0876,0x28d024a043,0xcd001))) (.node (.leaf (0x2c24201c1814100889,0x910730e80904,0x17901770175003e284)) (.leaf (0x3014100c0804007b,0x19f3f16a8cf57ab5500a0017c2f680a5f4c,0x375077503440330004)))) (.node (.node (.leaf (0x38308c20141067,0x6905b07a0b04,0xf700f500d300ef00be005)) (.leaf (0x2c201c1814100c080400aa,0x6e58630b5f2014c0b0a612c20c68732e269cd,0x2f5017cc17e703))) (.leaf (0x2108014100c0867,0x9998d3ee7d84,0x7f281))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x443c343043,0x360682,0x0)) (.leaf (0x31008c1c14100c0888,0x4360180194c43428c6,0x20d00d2002))) (.node (.leaf (0x14090382018141076,0x331363743,0x0)) (.leaf (0x1c01c14100c0804008b,0x69ed39a1b4d698d2c00800636d28a,0x30e03002af62b0022f623001ef61f0d008)))) (.node (.node (.leaf (0x706c30141054,0xf21e02,0x22001)) (.leaf (0xec901814100c0877,0x6e9cc9829d280a706,0x28b028d02880109004))) (.node (.leaf (0x1a59814100c0865,0x0,0x18b001)) (.leaf (0x53081814100c080489,0x99607c484c8d885,0x1e2c1b77389003))))) (.node (.node (.node (.leaf (0x982824201c181478,0xf40683c0120ec5,0x52004f004d003)) (.leaf (0x25c1814100c0867,0x9a1374d099c4,0x99281))) (.node (.leaf (0x7970b020141065,0x0,0x14b001)) (.leaf (0x302c1814100c0804009a,0x3a2f55f0bd84496f31a5c48,0x34d01d7c1e3003)))) (.node (.node (.leaf (0xe0949c201c181076,0xad0240f43,0xcd00b8002)) (.leaf (0x170b0381814100c0888,0x13691c52ea584,0x28f06cd02c802c40289056c006))) (.node (.leaf (0x1e8281c1814100c0889,0x30a5c00598436e6046,0x1cf01cd01b435b42882285)) (.leaf (0x44382c14100c08040099,0xc899cc953c20c85,0x263c2597259003)))))) (.node (.node (.node (.node (.leaf (0x80302824201866,0x1302504808c4,0x17282d002000137009285)) (.leaf (0xea4418140c0867,0x4848391f24127c12c6,0x0))) (.node (.leaf (0x15c94201c18141076,0x1e228c2,0x12d001)) (.leaf (0x2ed0201814100c080400aa,0x3b85f2014c0bb731aed985b676125c4b,0x32d01bec1a0703)))) (.node (.node (.leaf (0x6c44201c18141076,0x1e41,0x377c1)) (.leaf (0x194241c1814100c088a,0xa9c0912900e2245,0x2b402b101f82aad01dd2930706))) (.node (.leaf (0x382018141058,0x17f00e2243,0x1aa01a8002)) (.leaf (0x1941814100c0804008b,0x1adc7a8f31e226abe2faaf63bb596bac14c,0x3ad03a4079a071abf1a9af972ab007))))) (.node (.node (.node (.leaf (0x542824201c18141087,0xc00342,0x6d706d0065002e004)) (.leaf (0xe094981c18140c0887,0x2835000483,0x26900bb002))) (.node (.leaf (0x170b0382018141077,0x822380583,0x151016f0149010c056d016701630101048)) (.leaf (0x2301814100c08040089,0x60af3d7ca24868d7c6,0x212001)))) (.node (.node (.leaf (0x9518201c18141077,0x90c10480f44,0x0)) (.leaf (0x44501814100c080088,0x5e6bc5782ef5dcbc86,0x178c178702))) (.node (.leaf (0xd8201814100c0878,0x7b04014d29e5c05,0x9b001)) (.leaf (0x295d014100c04007a,0xd49a88079709805,0x3d42bb0c2dc003))))))) (.node (.node (.node (.node (.node (.leaf (0x403828201855,0x320702,0x1d001a000d700d004)) (.leaf (0x130201c1814100c0889,0x254018a7a002e012c6,0x21e021d0125003))) (.node (.leaf (0x388c201c18141078,0xec1b05e11803c5,0x11e011d00c700b9004)) (.leaf (0x2aab69814100c0804009a,0x710e1dbbb8670add1c03847065a8a,0x3220321031f031d0195b05)))) (.node (.node (.leaf (0xdc201c18141067,0x460240f43,0x99001)) (.leaf (0x941c1814100c0879,0x372048a59312d42246,0x2a00297029d0272026b01a32928007))) (.node (.leaf (0x1b4201c1814100c0889,0x2b24a4a78892545606,0x19b0196002)) (.leaf (0x9414100c0804007a,0x67b1b1a234276503c6,0x22873225b223309004))))) (.node (.node (.node (.leaf (0x48343024141065,0x1481,0x5d0010002)) (.leaf (0x441814100c0867,0x981402681ec4,0xaa28aa002))) (.node (.leaf (0x382018141059,0x5e0b601c3,0x146015d04fa74fa055d00fa70fa009d007a009)) (.leaf (0x8c201814100c0804009b,0x35a5f0c160840f2dabd8be96a62622587bdb00abd4f,0x3720371036f0355036d03690365035977620360032bc35d175d022971fc00f)))) (.node (.node (.leaf (0xec39002018141076,0x3317212c3,0xdb00dd00d6003)) (.leaf (0x295d01814100c69,0x5d2ba0010071129806,0x2a42a21282))) (.node (.leaf (0x2c201c1814100c088a,0x4a4b48062ac52c021b40061c0ec9a8258698d,0x1fa01f801f601f501ef01ed01eb01e701e3017c29723572280529dd15b615a015dd01b601a0017e017415740084017)) (.leaf (0x33c24100c0804007a,0x1e85ee2db194f0d006,0x2b6701)))))) (.node (.node (.node (.node (.leaf (0x803828201856,0x1680f0280384,0x3d001)) (.leaf (0x250e81814100c0877,0x9052a2574ac9545,0x23b001))) (.node (.leaf (0x9038a82018141076,0x4e09b2061604,0x13d00f070f0003)) (.leaf (0x5428201814100c080400a9,0x7b6d80db1c67b4f386,0x1cac1ca71ca003)))) (.node (.node (.leaf (0xe48c24201c181478,0x6012c2303,0xc470c400c200bd004)) (.leaf (0xb0381814100c0879,0x136ace4c001c4,0x2cc02cb02c702c601f32abd02850683025101f0295d00b))) (.node (.leaf (0x99d0201814100c79,0x1b53685f4d11a62f66cc7,0x1bb01b401ba05b901b3005)) (.leaf (0x2c5c014100c0804008b,0x3b4754d31d4b4b80a5f47,0x3be039e2b622bbd17bd005))))) (.node (.node (.node (.leaf (0x90b028201856,0x368070b015c4,0x3d0061002)) (.leaf (0x39188c1814100c0888,0x1b14040c3044,0x280027f027d00e6004))) (.node (.leaf (0x2824201c1814100c0899,0x12b25412c178340784887,0x17d0043282)) (.leaf (0x2dca83014100c08040099,0x3ce8831003,0x37d034703790778044)))) (.node (.node (.leaf (0x90b08c2018141076,0x2c05705613c4,0x0)) (.leaf (0x382c1814100c08040099,0xc795cb2263a9d0d3b210649b09,0x2fd0183c17f703))) (.leaf (0x8c201c1814100c088a,0x18ab0043685b40197d2d42244520000a698d,0x21c021b021a0218021601eb02140211020b020a020702030200019f29fd15b815fd01b800b4013))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0x1c1814100c086c,0x40042,0x2da32d032da26d0264828032ada16d01648200322481c031eda02d002481003124808030a480003014)) (.leaf (0x1e8988c18140c0878,0x604d59a64185c05,0x0))) (.node (.leaf (0x12890388c201465,0x13835c2,0x103001)) (.leaf (0x9498140c08040078,0x282670cdd9b3354fac947,0x186701)))) (.node (.node (.leaf (0xc824201c18141078,0xf40683c0140245,0x830081002)) (.leaf (0x388c1814100c0879,0xa00362d42244,0x29402900285024b2a7c0279028301a128fa009))) (.node (.leaf (0x4480201814100c0887,0x9a13126e2204,0x46281)) (.leaf (0xaca8201814100c080400a9,0x5f65bdaf9712e09786,0x33802467246003))))) (.node (.node (.node (.leaf (0x80282420181067,0x1301e0c03,0x40001)) (.leaf (0x301c1814100c087a,0xab14b00c00cb508900a5f48,0x1e301c0002))) (.node (.leaf (0xb038a83020181476,0x8384b0aa0f44,0x143001)) (.leaf (0x216e01814100c080489,0x3ed7c4e6d8c3db7c27e87,0x34301b4c02)))) (.node (.node (.leaf (0x38e48c20181467,0x510a10562804,0xbe00c3002)) (.leaf (0x12090b01814100c0887,0x4dc4542,0x162001))) (.node (.leaf (0xa83028201c18140c0898,0xdf04b2de5c04,0x1c30054002)) (.leaf (0x1c14100c0804007d,0x5e80082,0x3ef33ea33e933ef27ea27e927c32b83c3ef17ea17e917c32383bbc31f83b3ef03ea03e903c3138397c30b838fc3038373106f106b1067106310471043103f103aee02df4adf0002024)))))) (.node (.node (.node (.node (.leaf (0x706c302843,0x360682,0x0)) (.leaf (0x80201814100c0878,0x46e6d0a694f1f68d86,0x1a82934002))) (.node (.leaf (0xfcec1c18141065,0x0,0x121001)) (.leaf (0x2ba9814100c08040089,0x38873ee79c7b9d738e087,0x320031e019ab03)))) (.node (.node (.leaf (0x6c442018141066,0x7809e0883,0x8f00a3008b0034004)) (.leaf (0x98241c1814100c088a,0x18b2acab898aa74c001c7,0x2aa029b02a701ed2aa3026d066601b62930009))) (.node (.leaf (0x1c481c0201814100887,0x1372e65d03,0x4a281)) (.leaf (0x4c9414100c08040088,0x237c718e09cc4,0x22e701))))) (.node (.node (.node (.leaf (0x78b02820181465,0x15c1,0x63001)) (.leaf (0x44501814100c0878,0x13b99c0900484,0xaec0ae702))) (.node (.leaf (0x12090b02018141076,0xb04542,0x0)) (.leaf (0x2a88c2014100c0804009a,0xf28b5387626225bcb0f8365c09,0x36403630763022a704)))) (.node (.node (.leaf (0x11824201c18141078,0x3082580f1820ec5,0xe3001)) (.leaf (0x3c1c1814100c080089,0x1e1a13806104,0x2e402e3002))) (.node (.leaf (0x81f0201814100c78,0x4d0b894d10c6985,0x52c1e0002)) (.leaf (0x12090b0140c08040088,0x25a2cf9664544,0x2bf72bf002))))))) (.node (.node (.node (.node (.node (.leaf (0x404c4832,0x0,0x0)) (.leaf (0x2301c1814100c0878,0xab22430212c4,0x213001))) (.node (.leaf (0x14d342018141065,0x3641,0x111001)) (.leaf (0x2822981814100c080400aa,0x3615f6d80b72f96be614b81845f8604b,0x193c01)))) (.node (.node (.leaf (0x78382c2018141076,0x660ac2,0x880091002a003)) (.leaf (0xf0f83818100c0876,0x0,0x116001))) (.node (.leaf (0x1ac201c1814100c088a,0x12ca794e1123d05,0x19d019c01950193004)) (.leaf (0x2641814100c08040089,0xdaa2ea654c86345,0x1fbc24f002))))) (.node (.node (.node (.leaf (0x38982820181467,0xf41e00902c0ec5,0x50001)) (.leaf (0x90b02c1814100c0887,0x26e2605003,0x9f001))) (.node (.leaf (0x184b03820181065,0x4441,0x0)) (.leaf (0x216ec14100c08040089,0x3f4ffd8c3db800ff86,0x35301cdc02)))) (.node (.node (.leaf (0x31008c241c141077,0x1462d02,0xd800d3002)) (.leaf (0x1d5d1c01814100c79,0x17e57a62d6c2d700e5f47,0x20222021e672a0129b921b91c6))) (.node (.leaf (0x84481814100c0877,0x758ea9d43a670ce91d13a073c9,0x0)) (.leaf (0x98241c14100c0804009b,0x18b9444c5a726063201c7,0x3da03d7038fc3d3038bc2ac72a2007)))))) (.node (.node (.node (.node (.leaf (0x382c28201857,0x581581802e0385,0x3a003800360033002c7c2c2816007)) (.leaf (0xaa481c18140c0877,0x9392697d4969305,0x0))) (.node (.leaf (0x164982420181467,0x1f0f71ec04c4,0x133001)) (.leaf (0xaca8280c08040078,0x1ea3d37986144,0x1cec01)))) (.node (.node (.leaf (0x802c242018141078,0x2180781308c0485,0xa400b3003bc03)) (.leaf (0x3a741814100c0878,0x9b564aca260b205,0x25c01e02936703))) (.node (.leaf (0x29d0201c1814100c89,0x30a5c0059843426046,0x1b401b305b3004c29ae01a7006)) (.leaf (0x274241814100c0804009a,0x24316d665216422c869320c8,0x3b103b00740c22372b1005))))) (.node (.node (.node (.leaf (0x342824201c18141088,0x500b05a0d04,0x790078006c0075007300580007287)) (.leaf (0x949c1c1814100c0888,0x248cca5a8426229c6,0x2760275026f0273026800cb006))) (.node (.leaf (0x2824201c1814100889,0x178340784884,0x173003e282)) (.leaf (0x130201814100c0804009a,0x17c8055f0f6e1d30f6be5c08,0x373021c721c003)))) (.node (.node (.leaf (0x94a8201c1456,0x27c688951a00f45,0xf3001)) (.leaf (0x481814100c08040088,0x30760cbe182af660870d7f3005fec0cb,0x0))) (.leaf (0x208802018141067,0x1f53367d03,0xaa007d282))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x3c3834302c54,0x3005c2,0xc000b002)) (.leaf (0x22c8c1c1814100c0889,0x2fa6e10ca004302306,0x0))) (.node (.leaf (0xf0ec9020181065,0xd81,0x0)) (.leaf (0x98241814100c0804009a,0x1a4b48632d1da318b4f05ed5e333664234c,0x30803010190703)))) (.node (.node (.leaf (0x44302018141066,0x9e0882,0x8f008e008b708b0020005)) (.leaf (0x12890388c140c0876,0x1aea6c2,0x102001))) (.node (.leaf (0x1a19c18100c0865,0x0,0x18b001)) (.leaf (0x314241814100c0878,0x114e292658a29905,0x25c01e1c1b1703))))) (.node (.node (.node (.leaf (0x90388c2820181076,0x2b06c0dc3,0x0)) (.leaf (0x2582c1c1814100c0889,0x2662ac52cb92654c86347,0x24f024e024b0097284))) (.node (.leaf (0x175703830141065,0xd321c2083,0x14b001)) (.leaf (0x403014100c08040089,0x7e06342,0x347074702f3c2e4cae4c1d5c06)))) (.node (.node (.leaf (0xf49c242018141077,0xfc300ab1540f45,0xc8001)) (.leaf (0x44c0b01814100c0887,0x22cb542,0x16a001))) (.node (.leaf (0x5428201c1814100c0898,0x53ce39c62567145,0x1cb006c286c003)) (.leaf (0x442c14100c08040089,0x124d92b228a44c45,0x25dc2567256003)))))) (.node (.node (.node (.node (.leaf (0x78382c28201865,0x0,0x1d0029002b003)) (.leaf (0x100e41c1814100c0889,0x6e11e8f439a12c5,0x22f022d062d022b062b005))) (.node (.leaf (0x158e094201c141076,0x1dc3bc2,0x0)) (.leaf (0x2d0201814100c0804009b,0x2333685f5ac35776c5c17c0045ec014b,0x32e072e032c032b019e705)))) (.node (.node (.leaf (0x442018141056,0x1982b0f620c4,0x3d001)) (.leaf (0x38981814100c0879,0x27f4daaf15d9312f601c7,0x29602a801ee2a6e066a01b72938007))) (.node (.leaf (0x382c2018141067,0x322640c318906463c6,0xaa004e282)) (.leaf (0x158e09414100c08040098,0x8ecaa82,0x240729e002))))) (.node (.node (.node (.leaf (0x7c382018141065,0x158160bc0f44,0x630463002b003)) (.leaf (0x38988c18140c0878,0x2824f69d01b1aa2622347,0xb9001))) (.node (.leaf (0x44c0b02018141076,0x22c46c2,0x0)) (.leaf (0x31182014100c08040099,0x42f80afd20ac2d2e0f347,0x36b0231702)))) (.node (.node (.leaf (0xf8388c2018141076,0x2c3242,0xeb001)) (.leaf (0x441814100c080078,0x5dabb0992eb4e00c86,0x176c176702))) (.node (.leaf (0x4030201c1814100c0898,0xc7ac2,0x792896002)) (.leaf (0x1d01c14100c0804008c,0x24a0075e80084,0x3ee13b697eb13ee0bb68feb0bd22baec3ee03b673eb03d223aebbd21faeb38497848f8472da013))))))) (.node (.node (.node (.node (.node (.leaf (0x5c3828201854,0x0,0x19001)) (.leaf (0xf4201c1814100c0889,0x12a45853c9588c2e06a87,0x219020901bb15bb0124005))) (.node (.leaf (0x150ec382018141076,0x2e41,0x0)) (.leaf (0x2aea41814100c0804009a,0xdf9b9a332fadc4bdb7c6f6af49,0x3190318019cb03)))) (.node (.node (.leaf (0xd4382018141066,0x330560f43,0x0)) (.leaf (0xf0ec1c1814100c0887,0x1206c9cc3,0x29902700123003))) (.node (.leaf (0x111ac1814100c0878,0x56cb39662ca2ec5,0x1990197002)) (.leaf (0x26af414100c0804008a,0x8d71aa34c688102246,0x0))))) (.node (.node (.node (.leaf (0x3c383430141065,0x160a20c43,0xa001)) (.leaf (0x382c1c1814100c0889,0x9ad311e10644c45,0x25d025b00b128a8004))) (.node (.leaf (0x17c783820181065,0x0,0x157014f002)) (.leaf (0x2fc14100c0804007a,0xcf402af57890145,0x226701)))) (.node (.node (.leaf (0x104382018141066,0x71702dc3,0xdb00d4002)) (.leaf (0x1d01c1814100c087b,0x17300200c01c4,0x2d902de124712db12d332de0a470adb0ad326a22a1f2ade024702db02d316a2221f22a21e1f1ed101a511a509a5017))) (.node (.leaf (0x4828201814100c0888,0x148e104b39c7045,0x1cb01c829c80078c078705)) (.leaf (0x389814100c0804008a,0x19bb549632689897b63201c8,0x3d80390c38cc2b472aa005)))))) (.node (.node (.node (.node (.leaf (0x44382c28201866,0x680e80f01c0885,0x0)) (.leaf (0x24ce8301814100c0887,0x25441c79c3,0x23b023800f9703))) (.node (.leaf (0xa824201c18141078,0x2300d1964004,0x13b00ee70ee003)) (.leaf (0x3c343014100c08040098,0x786bf17d2fb5f27006,0x1c5c1c571c5003)))) (.node (.node (.leaf (0x9498201c181467,0x900f11a2504,0xbb00b7002)) (.leaf (0x2601814100c0869,0x1292d25f43,0x24e01ec282))) (.node (.leaf (0x9c8dd0201814100c88,0xd81af35c6b4c21a52e06b08,0x0)) (.leaf (0x1c014100c0804007c,0x6aad519e801000ed06,0x39b2b5b2b9b235b239b1f5b1f255b2553254f2533252725170c00d))))) (.node (.node (.node (.leaf (0x38282018141068,0x58188350a20245,0x7e0073706f7073006f005f007b04497449047b004970490044003f043f0032010)) (.leaf (0xb039181814100c0887,0xa00074e4a444,0xe4001))) (.node (.leaf (0x38201814100869,0x70b62243,0x1750173002)) (.leaf (0x40aca814100c08040098,0x1ea3d27e8f4c4,0x0)))) (.node (.node (.leaf (0x388c2018141068,0x1b0a00561784,0x11b0114010d00f400fd009800e600e300d900fb00c2004900c)) (.leaf (0x241c1814100c0804009b,0x31b5ec0055e98b2525ed3c31a632224b,0x30b030a0700070a030002fb02f4297b708))) (.leaf (0x21c201c1814100c0889,0x14d006014a79fd0e612c7,0x1fb0097702)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0x2c2824201c1868,0x240440800f01a0386,0x3bc43b7c327c077c3bc03b2832283b703b00320007280700c)) (.leaf (0xe88c2018140c0878,0x735088a434c8405,0x20500c4002))) (.node (.leaf (0x134902018141065,0x1982b0960f44,0x0)) (.leaf (0xf0f8100c08040076,0x0,0x18a701)))) (.node (.node (.leaf (0x38302c2018141077,0xf41907509e0885,0x920090008a008900870016006)) (.leaf (0x12090388c18140c0887,0x29b1a850c3,0x288028700fe003))) (.node (.leaf (0xe99418140c0867,0x9f93e2622744,0x0)) (.leaf (0x2f0f081814100c0889,0x88b1262436a88f1186,0x2a629dec1a9703))))) (.node (.node (.node (.leaf (0x4438282018141076,0x198320560744,0x0)) (.leaf (0xaca8201c1814100c0898,0x2565bc259712e09786,0x1c3013f002))) (.node (.leaf (0x38302018141068,0x1e8550bc16c4,0x15b01530147050d0541053b04f474f40547010d0141013b00f470f40086005f010)) (.leaf (0xaca82c14100c08040098,0x3d27a8fd03,0x0)))) (.node (.node (.leaf (0x9c8c24201c18141088,0x508c14e03c4,0xcb00ca00c700b6004)) (.leaf (0xc0381814100c0878,0x136ad322c9c84,0x25c02be05f22965004))) (.node (.leaf (0x48343014100c0876,0x1481,0x5c285c002)) (.leaf (0xb0382c14100c08040099,0xce64d4953c20c85,0x3c803c702517251004)))))) (.node (.node (.node (.node (.leaf (0x6844201843,0x0,0x247024002)) (.leaf (0x2401c14100c0869,0x30032ac5f44,0x0))) (.node (.leaf (0x14424201c181067,0x7480a1d00f44,0x10e001)) (.leaf (0x2cac414100804007a,0x75eeb9d43565ec5f46,0x31d0f180c2)))) (.node (.node (.leaf (0x6c44382018141076,0x1e41,0x39001)) (.leaf (0x80241814100c0878,0x56cad51b12d2623e86,0x25c01aa2934003))) (.node (.leaf (0x1d5d02018141069,0x5f4c00022fe5f85,0x1ac01ab05ab01a901a7005)) (.leaf (0x1188c241814100c080400aa,0x4738db1d19da064e63047,0x3a70233727b003))))) (.node (.node (.node (.leaf (0x60282018141065,0x0,0x1b001)) (.leaf (0x988c241c18140c0889,0x4f49d0bda792622346,0x26b026a026700b5004))) (.node (.leaf (0xc0b0382018141077,0x6988222c0584,0x16a00a0010c7567710c05670162056004fe74fe04a)) (.leaf (0x31008c14100c08040099,0x79cf3402af55f0bda14310844868a,0x367020c760c003)))) (.node (.node (.leaf (0x39188c2018141077,0x361860b03,0xea00e900e7003)) (.leaf (0x80201814100c080089,0x1b9308604da0733de69c7,0x173c179702))) (.node (.leaf (0x401c1814100c0878,0x3e96f2e26344,0x71281)) (.leaf (0xc0b03814100c08040099,0x25aad39344584,0x3e703c803e307e206c772c7006))))))) (.node (.node (.node (.node (.node (.leaf (0x38302c28201866,0xb81601c0884,0x2a00280020001f001c001700097009008)) (.leaf (0x308c201c14100c0889,0x32002e00904,0x20c0217020400ed004))) (.node (.leaf (0xf0f83820181065,0x0,0x117001)) (.leaf (0x2a6981814100c0804009b,0x6e6bd8b6b056e45f5b8b702f6af4a,0x31a03170192b312104)))) (.node (.node (.leaf (0x403024201c18141087,0xc1f82,0x890031002)) (.leaf (0xf4381814100c0878,0x50136a8a286a941b1aa4e63989,0x11d001))) (.node (.leaf (0x1b5001c18100c0878,0x55cac9502b02cc5,0x197001)) (.leaf (0x324501814100c0878,0x194a6533f19c4,0x25c01f2c1f2703))))) (.node (.node (.node (.leaf (0x38aca828201865,0x4e0440f43,0x0)) (.leaf (0x442c1814100c0878,0x1361303380484,0xabc0a4002))) (.node (.leaf (0x1897838201854,0x0,0x1e001)) (.leaf (0x2f42014100c0804008b,0x80ef2cb6c062d5014448055eaf10a,0x35a035903570225704)))) (.node (.node (.leaf (0xec383100141065,0x2d41,0xd500d7002)) (.leaf (0x2901c1814100c087a,0x6e4dc0075c45ec5,0x2782a1129a411a4084))) (.node (.leaf (0x483c1c1814100c0888,0x70ce11c10966845,0x0)) (.leaf (0x802414100c08040089,0x956cd11b4aa2623e86,0x3cf02a6c6b072a6004)))))) (.node (.node (.node (.node (.leaf (0x442c28201856,0x1d0440b03,0x37001)) (.leaf (0xa8e41c18140c0878,0x12792b20012c4,0x237023200ee703))) (.node (.leaf (0x38a02018141067,0x1787e0fd06603c5,0xaa0050002)) (.leaf (0x3028201814100c080400aa,0x1af9717b05b97dafc5f25c0b7bd7786be8c,0x33c033b033973390337073701d9c1c171c1009)))) (.node (.node (.leaf (0x9c988c2420181477,0xf80788f11c0f45,0xb7001)) (.leaf (0x2801c18100c0869,0xdc1292d252c4,0x0))) (.node (.leaf (0x2dd0201c1814100c89,0x2f8634d407034e6986,0x1b7004c29af01a9004)) (.leaf (0x3182414100c0804008b,0x8b916d2fb59634d746,0x3b307b3038f03512a47705))))) (.node (.node (.node (.leaf (0x4834242018141076,0x1481,0x77005c0014c03)) (.leaf (0xf8941c1814100c0887,0x76a83072a404,0xcf001))) (.node (.leaf (0x44201814100867,0x494920320f048c5,0x40281)) (.leaf (0xaca814100c08040089,0x3d47a4fd1aa3d380a5f47,0x37a0347074703530379077807770779037803770346033200c)))) (.node (.node (.leaf (0xec903020141065,0x6e2642,0x0)) (.leaf (0x8c201c14100c0804009a,0x189b126220158816d61ebd44630e61a6a8c,0x2f802f70184703))) (.leaf (0x802c201814100c0889,0x6d0b894d0487e05,0x1f70080c1e215e200b2005))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x443430282054,0x340742,0xc001)) (.leaf (0x1108c201814100c0888,0x15a2ce6b8e6a1f43c2e87,0x20f00de002))) (.node (.leaf (0x1443820181056,0x158e006237c4,0x0)) (.leaf (0x28c14100c0804007a,0xd55aa33d5f05f45,0x3082af82b0822f823081ef81c6)))) (.node (.node (.leaf (0x64442018141065,0xe82b0f21e04,0x8d708d0025003)) (.leaf (0xec908c1814100c0887,0xa029e4e49cc4,0x27e010b002))) (.node (.leaf (0xe8241814100c0878,0x2789c9492622745,0x1880186002)) (.leaf (0x2c241814100c0804009b,0x35b6b316a2cbdd6327e53c3f34befc97c3dc5ed16182b40608d6a2bb1a81ed7530c56639151b,0x3982b98039303912b8f2b91038f02f4c2e5cae5c1dcc2f472e59ee571dc738b578b4b8b2b8b02fb02e84ae80249017))))) (.node (.node (.node (.leaf (0x802824201856,0x1f80f0861084,0x3d001)) (.leaf (0x2602c1814100c0878,0x4b8b926a31a9a45,0x24c009b282))) (.node (.leaf (0x17878b020181465,0x0,0x14f001)) (.leaf (0x302c201814100c080400aa,0x17000ac2d8416f6125c47,0x350034f01d9c1e771e7005)))) (.node (.node (.leaf (0xec949c2018141076,0xb015e0483,0xcd001)) (.leaf (0x381c1814100c087a,0x558a5ab94c001c5,0x2aa069506aa0295025a01f52970007))) (.node (.leaf (0x481814100c0867,0x1cc39412c3,0x0)) (.leaf (0x803814100c08040089,0x93a69d3a31d2620c86,0x3cf0260c260725b004)))))) (.node (.node (.node (.node (.leaf (0x542c2824201c1876,0x0,0x2fc02f70177c2f00172817006)) (.leaf (0x48e81814100c0877,0x24448612c3,0x0))) (.node (.leaf (0xec94201c18141077,0x3cc578940240f45,0xcf012b00ce003)) (.leaf (0x2d8201814100c0804009a,0xf098c3c14666d0be8046ae5c1e03bf5f6ef8d,0x1a4701)))) (.node (.node (.leaf (0x44802018141067,0x440870e403c4,0xaf00940038283)) (.leaf (0x26d941c18140c0878,0x4e09eac2582b005,0x2af0132702))) (.node (.leaf (0x29d8201c18141078,0x599732c6544,0x1a8004f282)) (.leaf (0x194241814100c0804009b,0x46b81ecca2a0896b310c7,0x3b303b20351c3af033ec21f738d4b8d02ac009))))) (.node (.node (.node (.leaf (0x3424201c18141078,0x124098610680f45,0x71006f002)) (.leaf (0x389c8c1814100c0888,0xa028650a50c1b1aa4e629c8,0x26f00c7002))) (.node (.leaf (0x190b03818141065,0x47c1,0x1690103042)) (.leaf (0x239181814100c08040099,0x7b70561b42d86a5c06,0x215001)))) (.node (.node (.leaf (0xa88c24201c1467,0x6600d1960f44,0xf200ef002)) (.leaf (0x1c1814100c0804008c,0x17a0010040004,0x30f330c330f270c26fa2aef2b0f170c16fa22ef22fa1eef1f0f030c02fa12ef12fa0aef0afa02ef014))) (.node (.leaf (0x81e81814100c0878,0x1ee31a6e4431812666987,0x81281)) (.leaf (0x1d81c14100c0804008b,0x34e686ea9d4cba97601c7,0x3ed03d72bb2c3ec178772de006))))))) (.node (.node (.node (.node (.node (.leaf (0x6838201843,0x0,0x0)) (.leaf (0x154201814100c0878,0x11894f2e012c4,0x127001))) (.node (.leaf (0xec201c18141067,0x158a81c83944,0x123011f00c8003)) (.leaf (0x2baac100c08040078,0x722e35c838f71ce246,0x197b01)))) (.node (.node (.leaf (0xb0382c2018141077,0x2080783202c0885,0xa0009f002)) (.leaf (0x158e0941c14100c0887,0x1deaa82,0x12a001))) (.node (.leaf (0x1c0201c1814100c088a,0x16d2d85acb50052d23d07,0x1a405a401a0019f004)) (.leaf (0x2a88c2414100c0804009a,0x116cb50898dc9cc5,0x3a303a107a1039f079f022a706))))) (.node (.node (.node (.leaf (0x4c3028201c141076,0x4214c2,0x5c7014002)) (.leaf (0x6c441c1814100c0887,0x9c01,0xac28ac002))) (.node (.leaf (0x90b02018141067,0xcc159140b015c5,0x16400a004a000aa0163756371630563014801620560055f04fc74fc05620160015f00fc70fc009f007c015)) (.leaf (0x22a2420181410040089,0x113051edc138245c06,0x1fe001)))) (.node (.node (.leaf (0x1108c242018141077,0xbc1762e83,0xe000df002)) (.leaf (0x1d81c1814100c087a,0x558a58022d401c5,0x2dd02a72a232adc15ad005))) (.node (.leaf (0x1f5f0201c18141078,0xa69db29e7684,0x134704dc02)) (.leaf (0x3814100c0804007b,0x19f3f192098000bab6a8cf5da00291e01cc,0x3df07df03c50393c324bf24b7249b24930b72ed9eed72bb73246f246b244724430b02ed4aed02bb014)))))) (.node (.node (.node (.node (.leaf (0x2c2824201c181078,0x2f0260b43,0x427042003f003)) (.leaf (0x24ce8201814100c0888,0x42273425a5934c9606,0x240023f023a0129704))) (.node (.leaf (0xa83024201c18141088,0x248cb0960f44,0x141006b013f0054004)) (.leaf (0x2e02c201814100c08049a,0x3e233ef843a1d9630f807,0x34201b2c341174101dd7340033f007)))) (.node (.node (.leaf (0x3830e48c1456,0x2682f05b13225c5,0xbf001)) (.leaf (0x120b018140c0867,0x148acf22a9b04,0x15f001))) (.node (.leaf (0x1e028201c1814100c0899,0x4ac2592a0680f05,0x1bf0048c02)) (.leaf (0x3014100c0804007a,0xd519eaf85ec5f45,0x3a32b64282))))) (.node (.node (.node (.leaf (0xb8382018141067,0xde12c1e8160120c46,0x7f707f0067003)) (.leaf (0xec911818100c0876,0x29306c9cc3,0xe8001))) (.node (.leaf (0x2c24201c1814100c0899,0x9712a2444b4960730e80908,0x1830181017f0043284)) (.leaf (0x301814100c0804008b,0x182b045f0bd8b50895ea5f48,0x34c03350242003)))) (.node (.node (.leaf (0x12090388c20181476,0x9c1a80c43,0x10000ff002)) (.leaf (0x501c1814100c08040099,0x32d658cad9531f63c4a177af15e01cd429b82d2c9594a765dcca13,0x2ff02fd0181c181704))) (.leaf (0x22a24201c18141078,0x40a2250214f4025c06,0x0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0x1814100c0804007d,0x20002,0x3bb33ba33b933bb27ba27b927832b292bbb17ba17b91783232923831f291fbb03ba03b90383132913830b290b83032903105b1053104f104b1033102710171002ee02df4adf0002024)) (.leaf (0x9c988c2018140c0888,0x4166b8d308c2e06a86,0xb6001))) (.node (.leaf (0x12490388c20141076,0x1ac0c42,0x104010200ff003)) (.leaf (0x988c24140c08040089,0x1413344f4cb9999aa6642348,0x3020185702)))) (.node (.node (.leaf (0xc8382018141067,0xf40b0090780c45,0x0)) (.leaf (0x95181c1814100c0888,0x92064e63044,0xec001))) (.node (.leaf (0x8024201814100c0888,0x26c4d49683024c4c49a0862661eca,0x18201800044283)) (.leaf (0xa830201814100c080400aa,0xfe4b79706befe05,0x33b0382033702457245005))))) (.node (.node (.node (.leaf (0x44382820181066,0x6c0d02b03a0385,0x0)) (.leaf (0xe8e4201814100c0889,0xa49a62e212c4,0x234012f702))) (.node (.leaf (0x38a8302018141077,0x404278550960f45,0x14501440064014001420057006)) (.leaf (0x1f2e0201814100c0489,0x1f63eb2d4e6d8c3db7d4f888,0x1b3c01)))) (.node (.node (.leaf (0x94e8301445,0x9f04a25c3,0x0)) (.leaf (0x12520b018140c0876,0x522b402,0x161001))) (.node (.leaf (0x3028201c1814100c0899,0x961281212b2de4a8b817136e0f0a,0x1ca01c901c701c401c205c200722853008)) (.leaf (0x1ce901814100c0804009a,0x1ae9795cac14b616a91d15246b5f9185f4c,0x36e2b6e235f2b5f235e1ed8006)))))) (.node (.node (.node (.node (.leaf (0x6c4430282054,0x681,0x230022002)) (.leaf (0x164982018140c0878,0x46a858da0f62e28d06,0x132001))) (.node (.leaf (0xfcf01c181054,0x0,0x0)) (.leaf (0x2b2b414100c08040089,0x70ae6dc5374704e686,0x320019bb02)))) (.node (.node (.leaf (0x442018141057,0x198790561e04,0xa270a2008a00a004a00045004004400033009)) (.leaf (0x948c1c1814100c0889,0x10c2732d40484,0x281012f002))) (.node (.leaf (0x81c0201814100c0888,0xb99372de0904,0x4929a2002)) (.leaf (0x96a814100c08040089,0xb50898dc9cc4,0x3a203532ba0022d704))))) (.node (.node (.node (.leaf (0x90b03028201865,0x1642c0220ae1545,0x0)) (.leaf (0x501c1814100c0879,0xce0482620c8bea623c26d003a764c6048c,0x2630262025d025401832979357928adc1830179157900ad70c))) (.node (.leaf (0x12520b020181465,0x15c1,0x0)) (.leaf (0x30e48c140c08040089,0x5838bd5fa31361e8387,0x2047204002)))) (.node (.node (.leaf (0x10424201c18141077,0x16c3002,0xda00d8002)) (.leaf (0x28201c1814100c08009a,0xf0c216e3426045,0x2e20172c172703))) (.node (.leaf (0x1fc2c2018141067,0x790f19e23c27805,0xaa0051c02)) (.leaf (0x120b0140c08040078,0x259cb459e4544,0x2be72be002))))))) (.node (.node (.node (.node (.node (.leaf (0x4c48302c43,0x0,0x12001)) (.leaf (0x118201c1814100c0889,0x3091184b444818609a64426049,0x21200e2002))) (.node (.leaf (0x14d4820181054,0x38c1,0x0)) (.leaf (0x22981814100c0804009b,0x35d2fa5b4b63586aed78b80055f05ecb,0x315071503130312004)))) (.node (.node (.leaf (0x78442018141065,0x1982b0960f44,0x29001)) (.leaf (0xf8ec381814100c0887,0x1522a35449cc4,0x2920115002))) (.node (.leaf (0x38201814100c0879,0x16c948072822245,0x1870587017f017d004)) (.leaf (0x2582c1814100c0804009a,0x97d82b042fb12132b1c6d49909,0x39201fac24a003))))) (.node (.node (.node (.leaf (0xa428201c1856,0x4909011c3,0x3d001)) (.leaf (0xb0382c1814100c0888,0x1369e14d80c84,0x2530252009e003))) (.node (.leaf (0x180b0382018141076,0x564402,0x152001)) (.leaf (0x2ec2c2014100c0804009a,0xffccfbfe0e8fc0ecb18610f6c9,0x354035201ccc3429f4271f8706)))) (.node (.node (.leaf (0x1008c24201c18141088,0x2488c1660904,0xe100de74de00d900d2005)) (.leaf (0x1d1c01c1814100c7a,0x20025ed5e98b00e5f47,0x2d212d20a662a002ad20266220022661e001c9))) (.node (.leaf (0x481814100c0868,0x291ce2fa708e09c339a12c8,0x1d2001)) (.leaf (0x2689814100c0804008a,0xda48f69862c4,0x0)))))) (.node (.node (.node (.node (.leaf (0x40302824201c1876,0xa81,0x1f001)) (.leaf (0x32481c1814100c0888,0x24b49483d2397d49212c7,0x232001))) (.node (.leaf (0x9c98242018141078,0x7e1c81f00f00e3d06,0x13400ca04ca013204b6053200b6004d008)) (.leaf (0xa83028140c08040089,0xf4de93ce7986145,0x3330332002)))) (.node (.node (.leaf (0x8024201c18141078,0x20190730e403c5,0xab00a9003b283)) (.leaf (0x274241c1814100c0889,0xa9d652c925ab205,0x2b002b302b202ae05df2935706))) (.node (.leaf (0x1dc201c18141067,0x680cf99e33a6705,0xaa0051282)) (.leaf (0x501814100c08040089,0x8dad2607c829032006,0x222c22272b0003))))) (.node (.node (.node (.leaf (0x4c201c18141067,0x19c330650c80f45,0x0)) (.leaf (0xf49c241814100c0888,0x270a2d451aa4e62a86,0x26f00ca002))) (.node (.leaf (0x24201c181410087a,0x1123d02,0x17a01740172003)) (.leaf (0x2388c1814100c0804009a,0x86d0e589bdb61e5c06,0x36e021b002)))) (.node (.node (.leaf (0x11c388c201454,0x33c1,0x0)) (.leaf (0x3c1c1814100c08040099,0x3026026e0b4afc5f4bed7c8062acc017f9c05fcbf4f,0x2f302f2002))) (.leaf (0x1c6042018141067,0xf99a834c7c84,0xaa007c282))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x3834302c282065,0x2e0582,0xe000d000a003)) (.leaf (0xf49c201814100c0888,0x21729e858d708c2e06a87,0xca001))) (.node (.leaf (0xec902018141066,0x2e41583306e0f45,0x10400f6010a0100004)) (.leaf (0x941c14100c08040089,0xa19a2b44686cc13eb42682c949,0x3040302018e703)))) (.node (.node (.leaf (0x4038302018141076,0xb61dc2,0x1f001)) (.leaf (0x12490388c14100c0887,0x1ac50c2,0x28b028a02870101004))) (.node (.leaf (0x19d981814100c0876,0x28e5182,0x18c018a002)) (.leaf (0x53101814100c0878,0x227b294cb1404,0x25c01e0c1b0703))))) (.node (.node (.node (.leaf (0x388c282018141077,0x1b03505e0b04,0x4a001)) (.leaf (0x2c241c1814100c088a,0x338120030032ac52c1913100e98d312613c2048e,0x2642a640261025f2a5a2a502a5f025a0250024a2a4a017e297435742884297e017415740084013))) (.node (.leaf (0x170b0383020141076,0x8221a0583,0x14c014a002)) (.leaf (0x402c14100c08040089,0xf5bfb7fafe9f818d7a4fd08,0x1d3c01)))) (.node (.node (.leaf (0xf0ec9c20181065,0x1520d82,0x0)) (.leaf (0x18cc03818100c0876,0x4da4642,0x168001))) (.node (.leaf (0xb430201c1814100c0898,0xc7102,0x6b001)) (.leaf (0x4414100c08040079,0x49792724592c968a5254f0a6281e01d199319240c8f,0x3c807c802fdc2eacaeac254c3c82fc82afd72ea9eea725473c883c87efd02ea4aea0254012)))))) (.node (.node (.node (.node (.leaf (0x784428201854,0x0,0x0)) (.leaf (0xe4201c1814100c088a,0xa7a0d0063d04,0x241023d021c023501fa02330230022a020b060301be28b470c))) (.node (.leaf (0xe094201c18141077,0x7683d1dc0484,0x12c00cf012b012a00f900cc00bb007)) (.leaf (0x201814100c0804008c,0xed5da2f4004d5402af85eabd89,0x37f037e737e0374035c775b7756775c075b0756075c735b7356735c035b0356033d032f032a9f16ab16a32a731687167aef72e09ee07003732a4b165b1653114f114b2a031633162711171102ef02e04ae0000302a)))) (.node (.node (.leaf (0x80382018141067,0x661781d8320e603c6,0xaa003c002)) (.leaf (0xa41c1814100c0878,0x15d2652621204,0x25c02a505b12937004))) (.node (.leaf (0x2dd5d02018141078,0x31c634b8184318604c598a312620a,0x1aa004d282)) (.leaf (0xe0941814100c08040099,0x8dc9ce3aaa98a8aa06,0x3aa023e729d003))))) (.node (.node (.node (.leaf (0x7838282018141076,0x2c0c42,0x6a006800620462002a005)) (.leaf (0xe0949c98180c0876,0x502a002,0xb8001))) (.node (.leaf (0x190c038181054,0x4681,0x0)) (.leaf (0x118201814100c0804009a,0x10561735f82103cbec2d40c305eda21858be4d,0x36c0364036a036306307211006)))) (.node (.node (.leaf (0xec39182018141076,0x6403109e0d84,0xe8001)) (.leaf (0x382c1814100c080089,0x12e5729d0c59a70649b07,0x2ea0179c175703))) (.node (.leaf (0x40201c1814100c0888,0x7a8f496f3d05c45,0x782895002)) (.leaf (0x1d014100c0804007c,0x67cfc5daaf4004eac6,0x3d02bacc3d023acbbd01facb3286f286b286728472843283f0f00d))))))) (.node (.node (.node (.node (.node (.leaf (0x5828201843,0x0,0x0)) (.leaf (0xf5e81814100c0878,0x22b3946e0d89cc4545c07,0x0))) (.node (.leaf (0xf0ec382018141076,0x2b1720d83,0x116010a002)) (.leaf (0x2b2a414100c08040089,0x6f4df5bdb756e6dd06,0x19bb01)))) (.node (.node (.leaf (0xd42018141056,0x330560f43,0x0)) (.leaf (0xf0f81c18100c0876,0x0,0x120001))) (.node (.leaf (0x1b81814100c0867,0x2c8574aa9632c45846,0x0)) (.leaf (0x2f42414100c0804008b,0x22e3b5002ed18d16a8b02248,0x39a0225702))))) (.node (.node (.node (.leaf (0x3834302820141076,0x160a20c43,0x5a0009002)) (.leaf (0x44382c1814100c0888,0x981e14d80c84,0xb028a7002))) (.node (.leaf (0x17878382018141076,0x2260f42,0x15a0155014e003)) (.leaf (0x102f42014100c0804009a,0x4057970360640780d02c7,0x20a741)))) (.node (.node (.leaf (0x39008c2018141077,0x9e0b02,0xdc74dc00da00d3004)) (.leaf (0x28c1c1814100c087a,0x6558a596900c5f46,0x2d512d50a9b2a1a2ad5029b221a229b1e1a1c9))) (.node (.leaf (0x3c28201c1814100c0899,0x5b8db92b2540f05,0x1db01da01ca01c729c70072c072707)) (.leaf (0xa41c14100c08040089,0x12c257cad9223f05,0x3cf03d5078ac2b372a9005)))))) (.node (.node (.node (.node (.leaf (0x6c443828201865,0x6c1,0x0)) (.leaf (0xe8301814100c0878,0xf39392e212c4,0x23c023a0237020500f8705))) (.node (.leaf (0x3024201c18141079,0x3d1123d03,0x1460125053e053a04ed74ed0525013e013a00ed70ed0085005300d)) (.leaf (0x3430282014100c080400a9,0x17d2f97b2f384,0x33a01c7c1c771c4004)))) (.node (.node (.leaf (0x38988c20181467,0x762241b08c01e0f46,0x0)) (.leaf (0x2881c18140c0869,0x949692ac5f44,0x0))) (.node (.leaf (0x988dd02018140c78,0x604d59a62e06a85,0x0)) (.leaf (0x33014100c0804007c,0x67cfc5da801000eac6,0x3992b562b99235623991f561c6))))) (.node (.node (.node (.leaf (0x4c3428201c18141087,0x1901,0x31281)) (.leaf (0x39181814100c0878,0x1ca02062863045,0x27a00e3002))) (.node (.leaf (0x50201c1814100878,0x910742500484,0x1760042c02)) (.leaf (0x304aca814100c08040098,0x87cf502,0x0)))) (.node (.node (.leaf (0xe09430201c141076,0x14627c2,0xf3001)) (.leaf (0x98201814100c0804009a,0x3185ee8298b9b42fa8c87a3145f65ecb,0x2f802f70190703))) (.leaf (0x2182c1c14100c0878,0x18961fc3f66345,0x83c01)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0x2824201c18141079,0x340600b0140245,0x827072706e708200807080007a0072006e0053004c7448744c0448044c7048704c00480043003e043e0006016)) (.leaf (0xe8308c140c0867,0xf38a44208384,0xc0001))) (.node (.leaf (0x13090382018141076,0xac258d90620f45,0x106001)) (.leaf (0xf8ec14100c08040087,0x1522a367ea884,0x3060189702)))) (.node (.node (.leaf (0x302c24201c18141088,0xf43a0490e604c5,0x9600950093709300860007006)) (.leaf (0x90388c1814100c0888,0x9826d4e6500a1836534a648,0x28f0280028e028c0289027d0286028401a228fd00a))) (.node (.leaf (0x194e41c18140c0878,0x27a4f0959382762586,0x186001)) (.leaf (0x30f081814100c087a,0x222b596bb1104,0x2dd0386033f29a6704))))) (.node (.node (.node (.leaf (0x44282018141066,0x1902203a0b04,0x0)) (.leaf (0xa830201c1814100c0899,0xb7a5d2e012c4,0x1c9024601c2013e004))) (.node (.leaf (0x16c38302018141076,0x10b0b613c3,0x0)) (.leaf (0xa8302c14100c08040099,0x7ecfd5843f479c6346,0x3470346002)))) (.node (.node (.leaf (0x94e820181456,0x90a614a03c4,0xc1001)) (.leaf (0x4490b01814100c0887,0x137130280a444,0x164001))) (.node (.leaf (0x3c34301c14100c0887,0x592b36e4a84,0x1c6005b285b003)) (.leaf (0x382c14100c0804008a,0x15cb3a9332624bc9192d255311e16a8cf59293192714a359b49240c94,0x3cc03cb03ca03c903c607c602fec2ebcaebc261c2fc72e99ee9725072fc02e94ae90250012)))))) (.node (.node (.node (.node (.leaf (0x644428201854,0x360682,0x2600237023003)) (.leaf (0x23c1c1814100c087a,0x3728f0be8032ac3d06,0x226020a042))) (.node (.leaf (0x13024201c18141078,0x283008a1ce0f45,0x1277127010d0126004)) (.leaf (0x2c69814100c0804008b,0x75aeb000bab754ea5d435674e5f4a,0x327031c0f170f26004)))) (.node (.node (.leaf (0x44382018141067,0x4b07a0cc158790f00c87,0xa670a6009000a004a00046004104410038009)) (.leaf (0x1689818140c0867,0xad1592b34c83dc5,0x133001))) (.node (.leaf (0x1d0201c1814100c7a,0x5f4be00200c5ec5,0x1bc05b805bc01b801b601b201ad01a6008)) (.leaf (0x118241814100c0804009a,0x2174732fb1b5034726403048,0x3a3039f06307278004))))) (.node (.node (.node (.leaf (0x5438282018141076,0x560582,0x660017002)) (.leaf (0x8c241c1814100c088a,0x5593c1312d42245,0x2a1029c029b02950282024a2a7b02780277026d026601a028b400d))) (.node (.leaf (0xc0382018141067,0xb04f22c1504,0xaa015f047d003)) (.leaf (0x1008c201814100c080400aa,0x2af883705e0630f2def5c8,0x3680366020b760b004)))) (.node (.node (.leaf (0x1188c24201c18141088,0x241820f43,0xec00e6002)) (.leaf (0x2c201c1814100c08009a,0x1b900a604c58732e269c7,0x2e60172c174703))) (.node (.leaf (0x200801814100c0877,0x1e63ca6343,0x70281)) (.leaf (0xc03814100c08040089,0x126a5aad36444585,0x3cf03e10796c2c672c6005))))))) (.node (.node (.node (.node (.node (.leaf (0x404c28201c54,0x0,0x117c1)) (.leaf (0x239181c1814100c0888,0x29e3090a2284445c06,0x0))) (.node (.leaf (0xf8ec382018141076,0x1c80f42,0x1180116002)) (.leaf (0x2a0201814100c0804009a,0x1b7b186dcdb4be96c6aedb0b835d5f65ecc,0x0)))) (.node (.node (.leaf (0x4024201c18141077,0x3e8490f804c4,0x870030002)) (.leaf (0x388c1c1814100c0889,0x4309d01b16a1124c46,0x2970296026e026a011c005))) (.node (.leaf (0x101ac1c1814100c0889,0x2ae558a70f42a02cc6,0x19b019a01980196004)) (.leaf (0x3231c1814100c0878,0x8cd19607c648c518c6,0x25c01f1c1f1703))))) (.node (.node (.node (.leaf (0xaca82824201c1876,0x4d07a04c3,0x56001)) (.leaf (0x6c441814100c0877,0x13926c4e248c4,0xa228a2002))) (.node (.leaf (0x1796c3820181465,0x0,0x1570156002)) (.leaf (0xd0201814100c0804009a,0x67c448745f0bd9843187b65c09,0x1fa71eb002)))) (.node (.node (.leaf (0x1083830141054,0xbc16c2,0x0)) (.leaf (0x28dd41814100c0879,0x2dc5c2b816fad82fe5f47,0x21922191e712a0929bb21bb1c6))) (.node (.leaf (0x483c1814100c0878,0x1c339a12c3,0x0)) (.leaf (0x16898140c08040078,0x12a653ab39503dc5,0x2af72a5002)))))) (.node (.node (.node (.node (.leaf (0x706c28201854,0x360682,0x22001)) (.leaf (0x30e41c1814100c0889,0x4e4028f42e212c5,0x2390231020c0636020400ed706))) (.node (.leaf (0xa024201c18141078,0x207e8fc08c03c5,0x137013401360132044f005)) (.leaf (0x30281814100c0804009a,0x16f608bf17d17160a6581a3cd786614b,0x1d7c1c0002)))) (.node (.node (.leaf (0x988c24201c181478,0xec0788d1180f45,0xba00b900b6003)) (.leaf (0x27c1c1814100c087a,0x296004dc12900e2246,0x2b702b6002))) (.node (.leaf (0xcdd01814100c67,0x1a234a12c3,0x0)) (.leaf (0x28018100c0804007a,0xfc5acb0411310c5,0x2b6001))))) (.node (.node (.node (.leaf (0x3c3424201c18141087,0x161a82,0x7670760074005b0008c05)) (.leaf (0xec949c1814100c0887,0x28f024a383,0x27400ce002))) (.node (.leaf (0x382c201814100878,0x16c910320e80b05,0x1760042282)) (.leaf (0xa83014100c0804008a,0x3ce80a5f43,0x37c037b0334037603450331006)))) (.node (.node (.leaf (0x9038308c20141076,0x264518d21360f45,0xf600f000bf003)) (.leaf (0x80201814100c08040099,0x30a372634c218161ac30da0733de69cb,0x17dc183702))) (.leaf (0x80201c1814100c0889,0x31a014d407334c69c6,0x1ee008029b715b700b1005))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x403834282054,0x701,0xb001)) (.leaf (0x104301c14100c0877,0x14a621d4388685,0xd8001))) (.node (.leaf (0x130382018141067,0xc46c8de1400ac5,0x113010f010e0105004)) (.leaf (0x1d1c014100c04007a,0x3536a4d458dae66a0be07,0x3012af72b0122f723011ef71c6)))) (.node (.node (.leaf (0x646c20141054,0x1e41,0x23001)) (.leaf (0xf0ec9018100c0876,0xd81,0x10a001))) (.node (.leaf (0x1a1981814100c0876,0x14828c5083,0x18a001)) (.leaf (0x197081814100c08048a,0x20796d89b1562a2be6b310c8,0x3422b4129bc703))))) (.node (.node (.node (.leaf (0x9c982824201867,0x821001e83c07e0f86,0x4e001)) (.leaf (0x25c801814100c0877,0x9a13393426e6345,0x9a281))) (.node (.leaf (0x78b02018141066,0x2b84b0560f44,0x14c714c0068014e0062005)) (.leaf (0x401814100c08040089,0x3e96f31a5c44,0x1d8c1e6002)))) (.node (.node (.leaf (0xece09c20181065,0xae02424c3,0x0)) (.leaf (0x18cb0381814100c0887,0x16b2ce4da4784,0x2c9028a056d003))) (.node (.leaf (0xc9e81814100c0878,0x30a5c0d21cc3967286,0x1ce001)) (.leaf (0x382c1c14100c0804009a,0xc75311e10644c45,0x3ca7fce0264c25f725a005)))))) (.node (.node (.node (.node (.leaf (0x44803028201865,0x4a09c2,0x0)) (.leaf (0xe9001814100c0878,0x21139a12c3,0x22e01ce022c003))) (.node (.leaf (0x160942018141065,0x1e40f42,0x0)) (.leaf (0x2d4201814100c08040099,0x1deaf75ea610c0bb8778635ddbba6ceee4c,0x1bfc1a3702)))) (.node (.node (.leaf (0x80242018141068,0x241c84308509003c6,0xb000ae00ab70a1009b0093004700420442003228a)) (.leaf (0x269941c1814100c0889,0x15f8482ac4f4090072522248,0x2b002ae06ae01de2931705))) (.node (.leaf (0x1d8201c18141069,0x63285a83,0x1ac01af01ae003)) (.leaf (0x32c14100c0804007a,0xd519ec1081e5f45,0x0))))) (.node (.node (.node (.leaf (0x8428242018141076,0x0,0x66002f002)) (.leaf (0x9c8c241c1814100c0899,0x8609d28426229c5,0x2720271026e026700c6005))) (.node (.leaf (0x18cb0382018141076,0xd323c0583,0x16e01680102043)) (.leaf (0x1188c201814100c080400aa,0x40d0b60bc2c7ae5c06,0x36e035f175f02337214005)))) (.node (.node (.leaf (0x308c24201c141078,0x30890480f44,0xf800f400d200ee00bd005)) (.leaf (0x381814100c08007a,0x89497b57201c5,0x2e902e6297a703))) (.node (.leaf (0x1e82c1c1814100c0889,0x3da634381a82586986,0x1ee0082282)) (.leaf (0x3814100c0804007a,0xd519ecba97201c5,0x3d62bb1c2dd72dd004))))))) (.node (.node (.node (.node (.node (.leaf (0x643828201854,0x0,0x1e001)) (.leaf (0x144201c18100c0878,0x4608bca792a1d28b86,0x126001))) (.node (.leaf (0xf4382018141067,0x560c40b0361180f46,0x0)) (.leaf (0x2aeaab4100c08040089,0x1c6b8c70ae2dc1b74714e248,0x31e0196b02)))) (.node (.node (.leaf (0x382c2018141068,0xcc158810ea0c85,0xa700a500a400a1009870980086009e049e0044003f043f003200d)) (.leaf (0xe0941c1814100c0888,0x139812552aa04,0x276029f029e0273026c0129006))) (.node (.leaf (0x1b0201814100c0879,0x9657ca78071125786,0x1980194002)) (.leaf (0x8c241814100c0804009b,0x3052fa0063696a6342247,0x3ab03a803912ba603a503a4039e032cc229726500a))))) (.node (.node (.node (.leaf (0x4c4830141054,0x0,0x11001)) (.leaf (0x441c1814100c0878,0x2fa9c1311313c20c86,0x25e00ab28ab003))) (.node (.leaf (0xb0382018141068,0x6988202c01c4,0x16c716b716c016b014701660165007e015e00fd74fd04fb70fb009e007b00f)) (.leaf (0x2248c201814100c04009a,0x2028245aa08bdb6265c07,0x35f035e01fd003)))) (.node (.node (.leaf (0x10cec2018141065,0x1982b0960f44,0xd7001)) (.leaf (0x381814100c0869,0x72522243,0x2a62a2229ac003))) (.node (.leaf (0x1f02c201c1814100c89,0x7689714d0e65c45,0x1e2004cc1df01de004)) (.leaf (0x34014100c0804007a,0x964cf4bdc5b63201c6,0x2b7701)))))) (.node (.node (.node (.node (.leaf (0x4428201845,0xe0460b83,0x0)) (.leaf (0xe8201814100c0879,0x1089a613c5244,0x21e0239023e022d020e060601bf2928708))) (.node (.leaf (0x11c382018141065,0x2081602,0xf170f1002)) (.leaf (0x2c201814100c0804009b,0xf29ad3df6b2f79aebdd5ee7e4020055f0f71e230562cc117aaf63b2c2d8c3087b6c259,0x355735173550351034e034c734c034402f0c2e1cae1c1bdc33e9f2c9f3e732c72f472e59ee571dc733e4b2c4b134f134b3e032c0313171302f402e54ae501dc020)))) (.node (.node (.leaf (0x30e48c241c1467,0x309812c25c4,0xc070c000be003)) (.leaf (0x90b01814100c0878,0x260501372914c001c6,0x2c502530653025c02c406c306c402c302c206bf06be068406c202bf02be0284025201f1295e013))) (.node (.leaf (0x28201c1814100c088a,0xb3726e09496900c4acb71b736c4a8b,0x1d901d729d701d001cc29cc01c129c029c101c001be35b2359f35be29b2299f297c29723572280529be15b2159f1593199315be01b2019f01930593017c017215720005022)) (.leaf (0x335c014100c04007a,0x1d53a980a5f44,0x39f2b63282))))) (.node (.node (.node (.leaf (0xc03828201856,0x160dc13c3,0x3d001)) (.leaf (0x9039188c18100c0887,0xa029206c9cc4,0x27e00e7002))) (.node (.leaf (0x3828201814100c0888,0x1212c178340a24886,0x47281)) (.leaf (0x42dca814100c08040098,0x8811082,0x0)))) (.node (.node (.leaf (0x90388c2018141077,0xcc0b0a01360f4158311380d89,0x10c00ea010b010901070105010100f500e700fe00fc00c3004a00d)) (.leaf (0x441814100c08040088,0x32264e21175aed5d81ccd3a854e89c193325648c8cf,0x180c180702))) (.leaf (0x2248c201c1814100c89,0x203404804b514f1145c07,0x1ff01fe002))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0x201c1814100c087b,0x300500800c4,0x24702430242022906270625061f05fc062902270225021f01fc01dc01bd01a5159e1592199215a5019e01920592017b01711571000401b)) (.leaf (0xe48c201c18140c0889,0x7350020d29e2305,0x206020400bc003))) (.node (.leaf (0x12c90388c1454,0x3601,0x0)) (.leaf (0x388c14100c08040089,0x14333c676ae4d533a6720d88,0x3040187702)))) (.node (.node (.leaf (0xcc241c18141067,0xd01412c3,0x0)) (.leaf (0xb0388c1814100c0888,0x9c936a97280a585,0x284027a00fb003))) (.node (.leaf (0x50201c1814100c0888,0x25a4b8910742500486,0x1800047c02)) (.leaf (0x241814100c0804008c,0x3b45e800800bab6aa001aca5f6bac68b,0x3b703b603b407ae07ac079d079b079907b403ae03ac039d039b0399038e033d2b16bf16b7169b1692ef72e09ee0700373844b1b5b1b5384031b331b26fa02e74ae70248022))))) (.node (.node (.node (.leaf (0x2c2824201c18141088,0x982f05a0904,0x4770470044003)) (.leaf (0x30201c1814100c088a,0xb80050063d04,0x21c0645064406350616061c024502440235021601e701c1013900d))) (.node (.leaf (0x78b0a820181465,0x1092100f43,0x0)) (.leaf (0x21ae014100c080478,0x7c45f5f0bef7dc7e86,0x1b5c01)))) (.node (.node (.leaf (0x9038e48c20181476,0x2705109b14625c5,0xbf001)) (.leaf (0x170901814100c0877,0x11d5a426d4fa6c4dcb447,0x2c0001))) (.node (.leaf (0xaca828201c180c0887,0x1bf2e05c43,0x55001)) (.leaf (0x241c14100c0804008c,0x1daaf492098000800756d55da00291e01cc,0x3e873e803de03db77d277d077db07d207d007db73d273d073db03d203d003c4038ec31bbf1bb71b9b1b92fa72e79ee77248731b6f1b6b1b471b42fa02e74ae70248021)))))) (.node (.node (.node (.node (.leaf (0x646c282043,0x6c1,0x24001)) (.leaf (0xa0201c1814100c0889,0x472014d30fd29a8e06,0x222022105ae2935004))) (.node (.leaf (0xf0ec201c18141076,0xb90240d83,0x12000c9002)) (.leaf (0x2aeb41814100c0804009a,0x1c5ba5748e8dd137f742e815eb81714e24c,0x321031d019cb03)))) (.node (.node (.leaf (0x706c2018141065,0xf21e02,0x8c0035002)) (.leaf (0x9c98241814100c0889,0x562ac157a7f516988bda7c26201ca,0x2a60271067102a4066706a4026701a92931009))) (.node (.leaf (0x1c8201c1814100c0888,0x4a4b916f2ea5c45,0x4b281)) (.leaf (0x342414100c08040089,0xc15904274e70985,0x3532a2f702))))) (.node (.node (.node (.leaf (0x7cb020181454,0xac1,0x0)) (.leaf (0x44501c1814100c0888,0x13ba623c20484,0xb0c0b0702))) (.node (.leaf (0x17090b02018141076,0xb00882,0x161041)) (.leaf (0x3008c20140c08040089,0x212c2484708a10bcf84107e0f41d5f65c0c,0x22b701)))) (.node (.node (.leaf (0x39182018141067,0x960ac628c41860c46,0xe4001)) (.leaf (0x481814100c080078,0x1e1a13866104,0x0))) (.node (.leaf (0x302c1c1814100c0889,0xc00c3a16f31a5c46,0x1e601e4006e283)) (.leaf (0x12090b014100c08040098,0x22b26c2,0x2c272c2002))))))) (.node (.node (.node (.node (.node (.leaf (0x50343028201c65,0x4007c2,0xa7c0e002)) (.leaf (0x2341814100c0867,0x113a2644a7344,0x0))) (.node (.leaf (0x134382018141066,0x660ac710e10623646,0x106001)) (.leaf (0x2c22981814100c080400aa,0x6c8be4c68055f0605b19a76c45c4a,0x3140193c02)))) (.node (.node (.leaf (0x8030242018141077,0x1287b0920904,0x94008a002c003)) (.leaf (0xf0ec381814100c0887,0x6c9cc2,0x292028d0119003))) (.node (.leaf (0x29ac201c1814100c0899,0x2a053c2592b0680f06,0x194001)) (.leaf (0x501814100c0804008a,0x11863045f8bd16a2caf860a0040035a6ba5f53b3288ad1511,0x39702f5c2e6cae6c1efc2f572e69ee671ef73944b9402fe02eb4aeb026100f))))) (.node (.node (.node (.leaf (0x302824201c18141088,0x961240980d07a1281200a0680f0a,0x6c006b0058705f0058005404540007008)) (.leaf (0x44b01814100c0877,0x1361e14de0c84,0xa0001))) (.node (.leaf (0x78382018141067,0x33056058189132241547,0x1590554054d05590154014d00920069008)) (.leaf (0x4014100c08040078,0x1002014017feff85,0x1cec01)))) (.node (.node (.leaf (0x3831008c141066,0x1462d02,0xd674d600d4003)) (.leaf (0x1d5c01c1814100c088a,0x5b4b62bd31600d6c16b5b201c9,0x2d5021822d406181ed4026d2a0729b821b81ed200a))) (.node (.leaf (0x481c1814100c0878,0x2fa70c1e1a13086046,0x1d4001)) (.leaf (0x9c982414100c0804009a,0x34094b2919bca34c45ec98b3463201cb,0x3d603d407d40386c2ad72a3006)))))) (.node (.node (.node (.node (.leaf (0x4428201846,0x1b0340743,0x34c03470207c3400202820006)) (.leaf (0x248e4201c1814100c0899,0x17148c12c3,0x23400e5702))) (.node (.leaf (0x1689820181456,0x7c8f81ee04c4,0x0)) (.leaf (0x2dc30280c08040078,0x1e93547acf544,0x1cec01)))) (.node (.node (.leaf (0x50802018141067,0x901308c03c4,0xaa003cc02)) (.leaf (0x278241814100c0878,0x166acc4c4b2c4,0x25c02af05e12937704))) (.node (.leaf (0x9829d02018140c78,0x30a5c0d09a33446046,0x0)) (.leaf (0x3199414100c0804008a,0x1220b6c8781ed755f3598a91dc9,0x3522b42c224703))))) (.node (.node (.node (.leaf (0x3834282018141077,0x288680620bc4,0x6500740059002c284)) (.leaf (0xe0949c1c18100c0887,0x28c0249cc3,0x274026900cc003))) (.node (.leaf (0x3828201814100878,0xd00382f0a24885,0x42281)) (.leaf (0x1442018100c08040089,0x2fa8be1eaf98790ec6,0x21d721d002)))) (.node (.node (.leaf (0xe094a8201c1465,0x9f1462bc3,0x0)) (.leaf (0x483c1814100c08040098,0x17fb005fc70c4,0x0))) (.leaf (0x20c801814100c0878,0x634999a834c1cc5,0x1f4007e282))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x403c383443,0x641,0x0)) (.leaf (0x1008c201c1814100c0899,0x7350008c2de0905,0x210020e020c00d1004))) (.node (.leaf (0xec908c2018141076,0x158dc09e0f44,0xe8001)) (.leaf (0x381814100c0804008a,0x182b04632ae49497b67401c8,0x303070302fc02f52991705)))) (.node (.node (.leaf (0x6c443020141065,0x1e01,0x8d008c0021003)) (.leaf (0xed249014100c0876,0x0,0x104001))) (.node (.leaf (0x1a5a0100c0854,0x0,0x0)) (.leaf (0x2f08241814100c08049a,0x97d32c484c8d885,0x38c01ddc1b673880386005))))) (.node (.node (.node (.leaf (0x9428201c18141077,0x1d0390480e04,0x0)) (.leaf (0x82581814100c0878,0x1f13e04d09ba654c86347,0x24d024c0098283))) (.node (.leaf (0x797570141054,0x0,0x0)) (.leaf (0x40302c14100c08040099,0x7a4c21febfa7e86346,0x1d6c01)))) (.node (.node (.leaf (0x949c201c18141077,0x900f1582504,0xcf00ce00c800cc00b7005)) (.leaf (0x170381814100c0878,0x26d2869b08e27352ea587,0x2c3016b002))) (.node (.leaf (0x8428201814100c0887,0x3927202,0x6d286d002)) (.leaf (0x443814100c08040089,0x4953c20c83,0x3c807c802ffc2eccaecc262c2577257008)))))) (.node (.node (.node (.node (.leaf (0x7c382c201854,0x0,0x1e001)) (.leaf (0x244e41c18140c0878,0x4804ad0723f47c12c6,0x22c001))) (.node (.leaf (0xece0201c18141076,0xaf1e02543,0xcd001)) (.leaf (0x2ad0201814100c080400aa,0xbedafaf930a5c0c22fc5f46049,0x1bec19f702)))) (.node (.node (.leaf (0x44201c18141067,0x3c8840e403c4,0xac00367c2)) (.leaf (0x1941c1814100c087a,0x3725f55f26000eaf46,0x277059c219c1190004))) (.node (.leaf (0x8dd5d02018141078,0xc6180302224c21933245c08,0x0)) (.leaf (0x948c1814100c0804009a,0x19d96a8a89cc4,0x3a7024172a1003))))) (.node (.node (.node (.leaf (0xb43024201c18141087,0xc17c2,0x64001)) (.leaf (0x94981c18140c0878,0x9fc092792622345,0x26c026800ba003))) (.node (.leaf (0x170382018141067,0x62474110162380f46,0x107741)) (.leaf (0xa91820140c08040088,0x4338650c602bd385f0c07,0x232701)))) (.node (.node (.leaf (0xfc388c18141065,0x3281,0x0)) (.leaf (0x501c1814100c080089,0x5e2bc0972ef5dc1d06,0x2ec02ea0177c177704))) (.node (.leaf (0xd0201c1814100c0889,0x19f00c1d00194d29e5c07,0x1ec0097002)) (.leaf (0x1d5d014100c0804008b,0x3586aed55d9bb20052dd303535e801cb,0x3ed03b3bbb397b3b3b38fd32bafc3ec178dbb8db3ec038d978d8f8572db00f))))))) (.node (.node (.node (.node (.node (.leaf (0x602c28201854,0x0,0x19001)) (.leaf (0x2388c1c1814100c0889,0x4288b44514f4005c06,0x215001))) (.node (.leaf (0xec388c2018141077,0x2e47204f0560f45,0xea010b00e9003)) (.leaf (0x2b6981814100c0804009b,0xe09ae2f860a5f4c58016d0af5c0b806fe5a8d,0x3240323031c0192b313105)))) (.node (.node (.leaf (0xd8242018141067,0x230601000f44,0x99001)) (.leaf (0xf4241c1814100c0889,0x1382749e953aa64e63987,0x297029602710124004))) (.node (.leaf (0x1bc1c1814100c0878,0x950b32d012c4,0x199001)) (.leaf (0x8c2414100c0804008b,0xd01da355838eca3625f63503c9,0x39c0227731c5b1c3300005))))) (.node (.node (.node (.leaf (0x3c3430241c141076,0xd0160283,0x5c705c005a000f004)) (.leaf (0x80381814100c0878,0x1302689d4d3a742620c87,0x25c00a928a9003))) (.node (.leaf (0x7838302018141077,0x448278220960f45,0x14505500544054501500144006)) (.leaf (0x8c2014100c0804008b,0x40e622c59e7bab7e2d5402af56aeec8b,0x22773175b1732f6004)))) (.node (.node (.leaf (0x108382018141065,0xb0310bc16c4,0xd5001)) (.leaf (0x1d5d01814100c087a,0xb9cbfa602fc01c5,0x2dd02d516d50224222412d432241e240ad426a32a202adc16d215bc21bc1edc02d201bc11bc09a6014))) (.node (.leaf (0x483c28201814100c0898,0x1481,0x79c079702)) (.leaf (0x3382414100c0804008b,0x12c9a03ab316d54bdc5b63201c9,0x3dd03dc02b5703)))))) (.node (.node (.node (.node (.leaf (0x382c28201c1867,0x701405a03c4,0x367c3c002)) (.leaf (0x2524c1814100c0876,0x4828382,0x0))) (.node (.leaf (0x38a82018141067,0xcc819022020585,0x13c00ef70ef003)) (.leaf (0xb430201814100c080400a9,0x5f07102,0x1c971c9002)))) (.node (.node (.leaf (0xe09498201c181476,0x951240483,0xb8001)) (.leaf (0x381814100c086a,0x26057201c3,0x2ba02bc068206bc0282025001ef299d219d1d9d119d0991017a157a015c00f))) (.node (.leaf (0xf5d0201814100c78,0x364694d11b13545c06,0x0)) (.leaf (0x1c01814100c0804008c,0x35d0020003,0x3b713c013bf13bc13b70bc00bbf0bbc0b9d2b5c2bb703c003bf03bc039d235c239d1f5c1f2a972a8f2a72d0016))))) (.node (.node (.node (.leaf (0xb0382820181467,0xcc3605702c0245,0x60007d007c004a744a045)) (.leaf (0x1188c241c1814100c0899,0x4e10c2064e63045,0x281027c00e5003))) (.node (.leaf (0x24201c1814100c088a,0x948031e82244,0x1910190058405900184017e017c007)) (.leaf (0x2dc3014100c08040089,0x1e73d28831004,0x35303770733003)))) (.node (.node (.leaf (0xb0388c2018141077,0x278161a60b04,0xfc00e4002)) (.leaf (0x2c241c1814100c080400aa,0x309640c7d8f31d34e9d18e2ea4c81d0b,0x2fe02fc2afc017ec17e705))) (.leaf (0x220201814100c0878,0x7fcff14d29e12c5,0x9c701)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0x302c2824201c1877,0x681502804c4,0x310030002e002c7008702c00160008008)) (.leaf (0x9c8c201c1814100c0899,0x21235c4a8b808c34c6a87,0x2090208020101ba15ba00c6006))) (.node (.leaf (0x138388c2018141076,0x1b428c2,0x108001)) (.leaf (0xf0ec14100c08040087,0x2a206c9cc3,0x306018d702)))) (.node (.node (.leaf (0x40382018141066,0x2d07609e0884,0x88001c002)) (.leaf (0x12520388c140c0876,0x1431aaa6c3,0xff001))) (.node (.leaf (0x38e41814100c0878,0x28616ca11412802586,0x188001)) (.leaf (0x310241814100c087a,0x89b1318ca5f8971286,0x2dd0388034029ad704))))) (.node (.node (.node (.leaf (0x8028242018141077,0x78130480c04,0x45001)) (.leaf (0x1e81c1814100c087a,0x1b93705f4f680400c00c7,0x22406180624021801ed01cc006))) (.node (.leaf (0xb038302018141077,0x2782c0960880b03d1041548,0x15101450150014d01497149006701480105053c04f574f50542006000e)) (.leaf (0x40a814100c08040088,0xf492e3fc7e8fedfd3f97f0fdc9,0x0)))) (.node (.node (.leaf (0x389c8c2018141077,0x2b05a0d8188a71180f47,0xc8001)) (.leaf (0xc0b0381814100c0888,0x1672d34da4584,0x2ca0253028f06c802c206bf06860566008))) (.node (.leaf (0x3c30281c1814100c0898,0x12b2547003,0x1c801c500752858704)) (.leaf (0x90b02c14100c08040098,0x322936ce43,0x2527252002)))))) (.node (.node (.node (.node (.leaf (0x744428201854,0x741,0x0)) (.leaf (0xe41c1814100c087a,0x52c030033685b05,0x228019519950584004))) (.node (.leaf (0x154242018141067,0x300eb1d40f44,0x10f001)) (.leaf (0x2cc14100c0804007a,0x6a8cf5d439b5ec5f46,0x3210f190c2)))) (.node (.node (.leaf (0x44382c2018141077,0x3c00f0660884,0x3a001)) (.leaf (0xa0241c1814100c0889,0x570add1c13125a3f06,0x2a902a602a802a405af2935006))) (.node (.leaf (0x29d5d02018141078,0x30a5c0c21833046046,0x1a8004d282)) (.leaf (0x95181814100c08040099,0x22a2064e63044,0x2347281002))))) (.node (.node (.node (.leaf (0xb838302018141076,0x1740b04b0620f45,0x68001)) (.leaf (0x9c988c2418140c0888,0x9f13d9aa2622385,0x26800b6002))) (.node (.leaf (0x170c0382018141076,0x8c01622e0884,0x168016104ff043)) (.leaf (0x1043014100c08040088,0x8570a18842a8528686,0x20d760d002)))) (.node (.node (.leaf (0x9039188c20181076,0x158c606c0f44,0xe8001)) (.leaf (0x241c1814100c08008b,0x157a62c9497b4f02247,0x2ed02e802e52971704))) (.node (.leaf (0x302c201c1814100c0899,0x5c09616f0e65c45,0x1ea01e901e800722885005)) (.leaf (0x44c0b014100c08040098,0x22d2d82,0x2ca72ca002))))))) (.node (.node (.node (.node (.node (.leaf (0x54382c28201865,0x0,0x1b001a0018003)) (.leaf (0xa88c201c140c0878,0x2980146612b4525c06,0xee001))) (.node (.leaf (0xfcf038181054,0x0,0x0)) (.leaf (0x2aaa69814100c0804009a,0xde9bcb786eedc1bb3756e6dd09,0x31903180195b03)))) (.node (.node (.leaf (0xd024201c18141078,0x8c0183007f0e80f46,0x9c009b0098003)) (.leaf (0xec1c1814100c0878,0x140372a24a5a73542a807,0x29a0298026f011e004))) (.node (.leaf (0x111b418100c0867,0x570ad9582b42ec5,0x0)) (.leaf (0x3285014100c08040089,0x11862fc5b7bc9953232833e1d09,0x1f3c1f3702))))) (.node (.node (.node (.leaf (0x38a8302820181476,0x2804f0960f44,0x56001)) (.leaf (0x44381814100c0878,0x26050139a703c20c86,0x2580253065301822978357828ae28a5008))) (.node (.leaf (0x17d6c38201854,0x0,0x1e001)) (.leaf (0x22ef414100c0804008a,0x43302a03c068130206,0x358001)))) (.node (.node (.leaf (0x10cec30141054,0x16a2642,0x0)) (.leaf (0x291c01c1814100c088a,0x2e22da5b0b584b2d25f47,0x21b22d8061b1ed8027b2a1429fd21fd1c8))) (.node (.leaf (0x3c201c1814100c0889,0x128121c007812c5,0x1d8006e702)) (.leaf (0xa0241c14100c0804009a,0x128a56cac63e3f05,0x3d903d603d803d40788c2b172a7007)))))) (.node (.node (.node (.node (.leaf (0x88442c28201865,0x741,0x0)) (.leaf (0xe8a818140c0867,0x79c9f2524a29405,0x23800f2702))) (.node (.leaf (0xa4201c18141067,0xfe01e1203,0xaa01330451003)) (.leaf (0xa830282018140c080400a9,0xdf35f2de5c04,0x33801c271c2003)))) (.node (.node (.leaf (0x949c9820181466,0x909112003c4,0xb8001)) (.leaf (0x2841814100c0869,0xdc12900e2244,0x0))) (.node (.leaf (0x81d0201814100c78,0x352634c088634e6986,0x5229b0002)) (.leaf (0x2581814100c0804008b,0x3056080058d3596ba5f47,0x3b807b8039103552ab8005))))) (.node (.node (.node (.leaf (0x4c482018141065,0x0,0x5d0015c02)) (.leaf (0x2688c1c1814100c0889,0x5f49896a1129e85,0x0))) (.node (.leaf (0x8024201814100878,0x181260e61ec4,0x1780176003f283)) (.leaf (0x304a8140c08040078,0x3d387f0f83,0x0)))) (.node (.node (.leaf (0xec383020141066,0x5a82f1320f44,0xf600d6002)) (.leaf (0x988c20140c08040089,0x18aa0a368c358a2fb1186a88,0x185701))) (.leaf (0x214801814100c0878,0x3f26344314d29e4cc6,0x81c01))))))) (.node (.node (.node (.node (.node (.node (.leaf (0x3c34302c241c65,0x220402,0x10c010700a7c10000a280a006)) (.leaf (0x11510201814100c0887,0x2b42fc2,0xe0001))) (.node (.leaf (0x1342018141056,0x2b1c43843,0x1120110002)) (.leaf (0x1d01814100c0804008b,0x35b6b4d657a3586aed58012e65f0d40b,0x30e030a2af92b0a22f9230a1ef91f0d008)))) (.node (.node (.leaf (0x74442018141065,0x3a1e82,0x27001)) (.leaf (0x14090381814100c0887,0x9809b53e3744,0x10c001))) (.node (.leaf (0x1a81c1814100c0878,0x52c4b14a25612c5,0x188001)) (.leaf (0x3182c2414100c0804009a,0x22e25f8b712132b1c6d49908,0x39001f8c1ed703))))) (.node (.node (.node (.leaf (0xa02824201c1867,0x684608a1104,0x51004e0050003)) (.leaf (0x2641c1814100c0878,0x26531a0483,0x24c009c282))) (.node (.leaf (0x17c78b0201854,0x0,0x0)) (.leaf (0x40201814100c08040099,0x7f6ff4c696f7f45c46,0x1dac1e971e9003)))) (.node (.node (.leaf (0xf894201c18141076,0x12a2c42,0xd0001)) (.leaf (0x38241814100c087a,0x72522243,0x2b406b4025f01f62970705))) (.node (.leaf (0x1ec1c1814100c0878,0x4059b73027345,0x1ce01b535b52883284)) (.leaf (0x4414100c08040078,0x644ce64eca093f2786,0x25cc25c725c003)))))) (.node (.node (.node (.node (.leaf (0x842c2824201865,0x0,0x1b281b001a7c3)) (.leaf (0x3c1c1814100c0878,0x49592a48a12c5,0x1ce001))) (.node (.leaf (0x948c201c18141078,0x760120480f44,0xec001)) (.leaf (0x28201814100c0804009b,0xf2dadbca6b4f25acbc86baf1d7bbc6008f15e230562cc10b72fc786be95,0x3367f35c7357f307f362b35c3352b302b36033573350330032bcf2bcb2bc72bc2f0c2e1cae1c1bdc32ba72b9f12af12a72b7f2b73128b127ef072e19ee171bd732b572b4b125f1257124f124b2b2b2b031237122b12171202f002e14ae101bd030)))) (.node (.node (.leaf (0x6c44802018141076,0x21c1,0x39281)) (.leaf (0x2719418140c0867,0x162ac2588b0c4,0x133701))) (.node (.leaf (0x2dd8201c18141078,0x334664ca87025c6606,0x1b101b001aa004f284)) (.leaf (0x269941814100c0804009a,0x8f91ae07b058b31ee2a0896b310ca,0x3b103b007b0033fc22072ad006))))) (.node (.node (.node (.leaf (0x38342018141067,0x1606213c3102206a0f47,0x70001)) (.leaf (0xec9c1814100c0877,0x512048dc8e5510a1c6,0x27000c8002))) (.node (.leaf (0x17570382018141076,0x822424803,0x14a001)) (.leaf (0x308c2014100c0804009a,0xbe18830f7ae5c05,0x36a03660370036102357216006)))) (.node (.node (.leaf (0x38a88c201456,0x3382f03d19a0bc5,0xf0001)) (.leaf (0x201c1814100c0804009b,0x5f05b4b62f75ec014be8f45ea5eca,0x2f906f606f902f602f402f0017b707))) (.node (.leaf (0x80201814100c0879,0x1f13e0218f79a82666987,0x1f301ec01e801e4017d29733573287a29f015a115f001a101810177157700ad010)) (.leaf (0x34414100c0804007c,0x6aad519ebb45e80086,0x3f013f00bdb2bb4c3f003db23b4bbdb1fb4b09))))))) (.node (.node (.node (.node (.node (.leaf (0x40383028201865,0x641,0x0)) (.leaf (0x98201c1814100c088a,0x1199b42fa4ad191a61e85ec8,0x224021a022301cc2a200207060001b229bc15bc013000b))) (.node (.leaf (0xf8ec201c18141076,0x1c80f42,0x1220120002)) (.leaf (0x2bea814100c08040089,0x38572ae51ba393724e087,0x3200198b02)))) (.node (.node (.leaf (0x90b02c2018141076,0x580660ac3,0x0)) (.leaf (0xece01c1814100c0887,0x15628e556a0c4,0x274012b002))) (.node (.leaf (0x29c0201c1814100c0899,0x959702de4a8b704b0780bc8,0x48281)) (.leaf (0x3008c24140c08040089,0x108d82c214e70805,0x3a0022b702))))) (.node (.node (.node (.leaf (0x3830282018141077,0x1a84f05812c2a80902c1501882207a144c,0x69006700650064005970590060045704600057001600b)) (.leaf (0x382c241814100c0889,0xc83a04825c0485,0x2562a6000b228a8704))) (.node (.leaf (0x120b020181456,0x2b9150440b04,0x0)) (.leaf (0x11a24201814100c040099,0x20cbdb83081a0bc1682a5c08,0x1ff001)))) (.node (.node (.leaf (0x95102018141066,0x17c2f42,0x0)) (.leaf (0x1c1814100c08007c,0x40042,0x2e72ae02ae722e022e71ee01ee712e012e70ae00ae702e000c))) (.node (.leaf (0x1f82c201c18141078,0x778ee92e0e67705,0x13471e101e0004fc04)) (.leaf (0xb03814100c0804008a,0x24d4904c001c4,0x3e603e50397c3e003c60394c2bc72bc008)))))) (.node (.node (.node (.node (.leaf (0x382c2820181067,0xb80e02c0884,0x410040002)) (.leaf (0x254e8201814100c0887,0x1494b48383,0x12c701))) (.node (.leaf (0xaca824201c18141087,0x20a034248130960f46,0x1400055002)) (.leaf (0x2e6e0201814100c0889,0x7ccf95f23187b6f8c6,0x22201a7c1de703)))) (.node (.node (.leaf (0x903830e48c1465,0x2644e09a13625c5,0x0)) (.leaf (0x12090b018140c0877,0x29159e4543,0x2c102c00160003))) (.node (.leaf (0x1e428201814100c0888,0x37a6f0259bb0686e86,0x4bc01)) (.leaf (0x2901814100c0804008b,0x1adb5a766ec9aeae25ed2288,0x3be03a52b692bbd172e972e8ed6007))))) (.node (.node (.node (.leaf (0xc43820141056,0x160620f43,0x0)) (.leaf (0xec39181814100c0887,0x14a1434e40d84,0x27e00e9002))) (.node (.leaf (0x382c201814100c0888,0x9705b2444c01912f0e80b08,0x1800047282)) (.leaf (0x30201814100c0804009b,0x5c002af85eabd85,0x37207810780076f776f077203810380036f736f034e03360243724300e)))) (.node (.node (.leaf (0x12520388c201465,0x311aa2703,0x0)) (.leaf (0x44501814100c08040098,0x194b255dc9dc4,0x182c182702))) (.leaf (0x11a24201c1814100c88,0x104a0840e7350314f1845c08,0x0)))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofDomains : BT (Nat × Nat) := (.node (.node (.node (.node (.node (.node (.leaf (0x33333333333333333333333333333333,10)) (.leaf (0xaa00aa00aa00aa00aa00aa00aa00aa,7))) (.node (.leaf (0xf0f00000f0f00000f0f00000f0f0,7)) (.leaf (0xcccccccc00000000cccccccc,7)))) (.node (.node (.leaf (0xaaaa0000aaaa0000aaaa0000aaaa0000,7)) (.leaf (0xf000f000f000f000f000f000f000f00,7))) (.leaf (0xf000f000f000f000f000f000f000f000,7)))) (.node (.node (.node (.leaf (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,10)) (.leaf (0xff000000ff000000ff000000ff0000,7))) (.node (.leaf (0x88888888888888888888888888888888,7)) (.leaf (0xcc00cc00cc00cc00cc00cc00cc00cc00,7)))) (.node (.node (.leaf (0x50505050505050505050505050505050,7)) (.leaf (0xff000000ff000000ff000000ff00,7))) (.leaf (0xff00ff00ff00ff00ff00ff00ff00ff00,10))))) (.node (.node (.node (.node (.leaf (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10)) (.leaf (0xffff000000000000ffff000000000000,7))) (.node (.leaf (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,10)) (.leaf (0xcccc0000cccc0000cccc0000cccc0000,7)))) (.node (.node (.leaf (0x55550000555500005555000055550000,7)) (.leaf (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7))) (.leaf (0xaaaaaaaa00000000aaaaaaaa00000000,7)))) (.node (.node (.node (.leaf (0xffffffff00000000ffffffff,10)) (.leaf (0xcccccccccccccccccccccccccccccccc,10))) (.node (.leaf (0x55555555000000005555555500000000,7)) (.leaf (0xcccccccc00000000cccccccc00000000,7)))) (.node (.node (.leaf (0xffff0000ffff0000ffff0000ffff0000,10)) (.leaf (0x33330000333300003333000033330000,7))) (.leaf (0xffff000000000000ffff00000000,7)))))) (.node (.node (.node (.node (.node (.leaf (0x55555555555555555555555555555555,10)) (.leaf (0xff000000ff000000ff000000ff000000,7))) (.node (.leaf (0xffffffff00000000ffffffff00000000,10)) (.leaf (0xcccc0000cccc0000cccc0000cccc,7)))) (.node (.node (.leaf (0xf0f00000f0f00000f0f00000f0f00000,7)) (.leaf (0x30303030303030303030303030303030,7))) (.leaf (0x22222222222222222222222222222222,7)))) (.node (.node (.node (.leaf (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7)) (.leaf (0xff00ff0000000000ff00ff0000000000,7))) (.node (.leaf (0xf0f0f0f000000000f0f0f0f000000000,7)) (.leaf (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7)))) (.node (.node (.leaf (0xf0f00000f0f00000f0f00000f0f0000,7)) (.leaf (0xff00ff0000000000ff00ff00000000,7))) (.leaf (0xffff000000000000ffff0000,7))))) (.node (.node (.node (.node (.leaf (0xff00ff00ff00ff00ff00ff00ff00ff,10)) (.leaf (0xaa00aa00aa00aa00aa00aa00aa00aa00,7))) (.node (.leaf (0xaaaaaaaa00000000aaaaaaaa,7)) (.leaf (0x33333333000000003333333300000000,7)))) (.node (.node (.leaf (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7)) (.leaf (0xff00ff0000000000ff00ff00,7))) (.leaf (0xf0f0f0f000000000f0f0f0f0,7)))) (.node (.node (.node (.leaf (0xffff0000ffff0000ffff0000ffff,10)) (.leaf (0xf000f000f000f000f000f000f000f0,7))) (.leaf (0xf0f0f0f000000000f0f0f0f00000000,7))) (.node (.node (.leaf (0xaaaa0000aaaa0000aaaa0000aaaa,7)) (.leaf (0xcc00cc00cc00cc00cc00cc00cc00cc,7))) (.leaf (0x55005500550055005500550055005500,7)))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofRots : BT (List (Nat × Nat)) := (.node (.node (.node (.node (.node (.node (.leaf []) (.leaf [(0,2),(1,3),(2,4),(3,5),(4,5)])) (.node (.leaf [(1,4),(2,4),(3,4)]) (.leaf [(0,4),(1,5),(2,4),(3,5)]))) (.node (.node (.leaf [(2,3),(3,5),(4,5)]) (.leaf [(0,3),(1,2),(2,4)])) (.leaf [(0,1),(1,2)]))) (.node (.node (.node (.leaf [(3,5),(4,5)]) (.leaf [(0,2),(1,4),(2,3)])) (.leaf [(0,1),(2,4),(3,4)])) (.node (.node (.leaf [(2,5),(3,5),(4,5)]) (.leaf [(0,3),(1,4),(2,3),(3,4)])) (.leaf [(0,2),(1,3)])))) (.node (.node (.node (.node (.leaf [(3,4)]) (.leaf [(0,2),(1,3),(2,5),(3,4),(4,5)])) (.node (.leaf [(0,1)]) (.leaf [(0,5),(1,4),(2,5),(3,4),(4,5)]))) (.node (.node (.leaf [(2,4),(3,5)]) (.leaf [(0,3),(1,2),(2,5),(4,5)])) (.leaf [(0,1),(1,4),(2,4),(3,4)]))) (.node (.node (.node (.leaf [(2,3),(4,5)]) (.leaf [(0,2),(1,5),(2,3),(4,5)])) (.leaf [(0,1),(2,5),(3,5),(4,5)])) (.node (.node (.leaf [(1,2)]) (.leaf [(0,3),(1,5),(2,3),(3,5),(4,5)])) (.leaf [(0,2),(1,3),(2,4),(3,4)]))))) (.node (.node (.node (.node (.node (.leaf [(4,5)]) (.leaf [(0,2),(1,3),(2,5),(3,5),(4,5)])) (.node (.leaf [(1,5),(2,5),(3,5),(4,5)]) (.leaf [(0,4),(1,5)]))) (.node (.node (.leaf [(2,4),(3,4)]) (.leaf [(0,3),(1,2),(2,4),(3,5),(4,5)])) (.leaf [(0,1),(1,3),(2,3)]))) (.node (.node (.node (.leaf [(2,3)]) (.leaf [(0,2),(1,5),(3,5),(4,5)])) (.leaf [(0,1),(2,4),(3,5)])) (.node (.node (.leaf [(2,5),(3,4),(4,5)]) (.leaf [(0,3),(1,4)])) (.leaf [(0,2),(1,3),(4,5)])))) (.node (.node (.node (.node (.leaf [(3,4),(4,5)]) (.leaf [(0,2),(1,4),(3,4)])) (.node (.leaf [(0,1),(2,3)]) (.leaf [(0,5),(1,4),(4,5)]))) (.node (.node (.leaf [(2,4),(3,5),(4,5)]) (.leaf [(0,3),(1,2),(2,5),(3,4)])) (.leaf [(0,1),(1,5),(2,5),(3,5),(4,5)]))) (.node (.node (.node (.leaf [(2,3),(3,4)]) (.leaf [(0,3),(1,2),(2,3)])) (.leaf [(0,1),(2,5),(3,4),(4,5)])) (.node (.node (.leaf [(1,3),(2,3)]) (.leaf [(0,3),(1,5),(4,5)])) (.leaf [(0,2),(1,3),(2,4),(3,5)]))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def unpackGateData (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data => data % (1 <<< bits) :: unpackGateData bits n (data >>> bits)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def gateFields (bits data : Nat) : List Nat := unpackGateData bits (data % 64) (data >>> 6)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofW (i : Nat) : Decor := btGet (0,0,0) proofWords i
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofRow (i : Nat) := btGet (0,0,0) proofRows i
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofDepth (i : Nat) := (proofRow i).1 % 16
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofWires (i : Nat) := (gateFields 8 ((proofRow i).1 >>> 4)).map proofW
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofVals (i : Nat) := (proofWires i).map Prod.fst
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofDomain (j : Nat) := btGet (0,0) proofDomains j
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofPool (j : Nat) : Option BoundPool :=
  let u := btGet 0 proofPoolCodes j
  let dom := proofDomain (u % 128)
  let cs := (gateFields 17 (u >>> 7)).map fun g =>
    (g % 2, (proofW ((g >>> 1) % 256)).1, (proofW (g >>> 9)).1)
  materialize R cs dom.1 dom.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def rowFastPools (i : Nat) (vs : List Nat) := (gateFields 11 (proofRow i).2.1).filterMap fun j =>
  (proofPool j).bind (prepPool vs)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def proofRot (r : Nat) := btGet [] proofRots r
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def aliasRow (k t : Nat) : Option (List Nat) :=
  let j := t >>> 6
  if j < 1009 ∧ proofDepth j + 1 = k then
    some (sortNats ((proofVals j).map (permWord (proofRot (t % 64)))))
  else none
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def rowLinks (i : Nat) := (gateFields 16 (proofRow i).2.2).filterMap (aliasRow (proofDepth i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def monoRowCheck (i : Nat) :=
  let ws := proofWires i
  let vs := ws.map Prod.fst
  let links := rowLinks i
  decide vs.Nodup && !vs.contains G &&
    monoTestAll (proofDepth i) ws.length (fullMask proofPos.length) ws (monoCoverage ws) (rowFastPools i vs)
      (fun child => links.contains (sortNats child)) ws
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def treeTest {α : Type} (test : α → Bool) : BT α → Bool
  | .empty => true
  | .leaf x => test x
  | .node a b => treeTest test a && treeTest test b
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma treeTest_sound {α : Type} {P : α → Prop} {test : α → Bool} (h : ∀ x, test x = true → P x)
    (t : BT α) (ok : treeTest test t = true) : btAll P t := by
  induction t with
  | empty => trivial
  | leaf x => exact h x ok
  | node a b ia ib =>
    have both : treeTest test a = true ∧ treeTest test b = true := by simpa [treeTest] using ok
    exact ⟨ia both.1, ib both.2⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def certWord (x : Decor) := x.2.1 == projBits proofPos x.1 && x.2.2 == projBits proofNeg x.1 && decide (x.1 < 2^128)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma wordsPassed : treeTest certWord proofWords = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma wordReady (i : Nat) : faithful proofPos proofNeg (proofW i) ∧ (proofW i).1 < 2^128 := by
  refine btAll_get (P := fun x => faithful proofPos proofNeg x ∧ x.1 < 2^128) (d := (0,0,0)) (t := proofWords) (treeTest_sound (test := certWord) (fun x hx => ?_) _ wordsPassed) ⟨faithful_zero .., by decide⟩ i
  simpa [certWord, faithful, Bool.and_eq_true, and_assoc] using hx
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma wireReady (i : Nat) (w : Decor) (hw : w ∈ proofWires i) : faithful proofPos proofNeg w ∧ w.1 < 2^128 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  exact wordReady j
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rotationsPassed : treeTest (fun sw => swapsValid sw && permWord sw G == G) proofRots = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rotationReady (r : Nat) : swapsValid (proofRot r) = true ∧ permWord (proofRot r) G = G := by
  refine btAll_get (P := fun sw => swapsValid sw = true ∧ permWord sw G = G) (d := []) (t := proofRots) (treeTest_sound (test := fun sw => swapsValid sw && permWord sw G == G) (fun x hx => ?_) _ rotationsPassed) ⟨rfl,rfl⟩ r
  simpa using hx
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pairsReady : goodPairs G proofPos proofNeg := goodPairs_of (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def AllProofDomains := ∀ j : Nat, Slice R G (proofDomain j).1 (proofDomain j).2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma poolReady (doms : AllProofDomains) (j : Nat) {c : BoundPool} (hc : proofPool j = some c) : ValidPool R G c := by
  exact materialize_sound (doms _) hc
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma fastPoolsReady (doms : AllProofDomains) (i : Nat) (vs : List Nat) (fp : FastPool) (h : fp ∈ rowFastPools i vs) :
    ValidPool R G fp.1 ∧ prepPool vs fp.1 = some fp := by
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h
  cases hc : proofPool j with
  | none => simp [hc] at hj
  | some c =>
    have hp : prepPool vs c = some fp := by simpa [hc] using hj
    have he : fp.1 = c := by
      unfold prepPool at hp
      dsimp only at hp
      split at hp
      · simp at hp
      · exact (Option.some.inj hp).symm ▸ rfl
    rw [he]
    exact ⟨poolReady doms j hc, hp⟩

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def checkedRows (start count : Nat) := (List.range count).all fun j => monoRowCheck (start+j)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def RowsHold (start count : Nat) := ∀ i, start ≤ i → i < start+count → monoRowCheck i = true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rowsHold_of_check {start count} (h : checkedRows start count = true) : RowsHold start count := by
  intro i hi lo
  have hj : i-start < count := by omega
  simpa [Nat.add_sub_of_le hi] using (List.all_eq_true.mp h (i-start) (List.mem_range.mpr hj))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma joinRows {start a b} (l : RowsHold start a) (r : RowsHold (start+a) b) : RowsHold start (a+b) := by
  intro i hi ht
  by_cases h : i < start+a
  · exact l i hi h
  · exact r i (by omega) (by omega)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rootImpossible (doms : AllProofDomains) (rows : RowsHold 0 1009) : MonoImpossible G 14 R.toFinset := by
  have gn : G < 2^128 := by decide
  have aux (k : Nat) : ∀ i < 1009, proofDepth i = k → MonoImpossible G k (proofVals i).toFinset := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi hk
      have conn := rows i (by omega) hi
      simp only [monoRowCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at conn
      rw [← hk]
      apply monoNode_sound (raw := R) gn pairsReady
        (fun w hw => (wireReady i w hw).1) conn.1.1 (fun w hw => (wireReady i w hw).2) conn.1.2 (fastPoolsReady doms i _)
      · intro xs _ hclose
        have hmem : sortNats xs ∈ rowLinks i := List.contains_iff_mem.mp hclose
        obtain ⟨tag, _, htag⟩ := List.mem_filterMap.mp hmem
        unfold aliasRow at htag
        dsimp only at htag
        split at htag
        · next h =>
            have hlt : proofDepth (tag >>> 6) < k := by omega
            have sub := ih _ hlt _ h.1 rfl
            have hr := rotationReady (tag % 64)
            have ht := monoRotate sub (proofRot (tag % 64)) hr.1 gn hr.2 (fun w hw => by
              obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
              exact (wireReady _ v hv).2)
            have e := congrArg List.toFinset (Option.some.inj htag)
            rw [sortNats_toFinset, sortNats_toFinset] at e
            rw [← e]
            convert ht using 1; omega
        · simp at htag
      · exact Or.inr conn.2
  have root := aux 14 0 (by decide) (by decide +kernel)
  have eqv : proofVals 0 = R := by decide +kernel
  rwa [eqv] at root
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def allLeaves {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => False
  | .leaf x => P x
  | .node a b => allLeaves P a ∧ allLeaves P b
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma allLeaves_get {α : Type} {P : α → Prop} (t : BT α) (ht : allLeaves P t) (d : α) (j : Nat) : P (btGet d t j) := by
  induction t generalizing j with
  | empty => exact ht.elim
  | leaf x => exact ht
  | node a b ia ib =>
    simp only [btGet]; split
    · exact ia ht.1 _
    · exact ib ht.2 _
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma domainsRealized : AllProofDomains := by
  intro j
  apply allLeaves_get (P := fun p => Slice R G p.1 p.2) proofDomains (d := (0,0)) (j := j)
  exact ⟨⟨⟨⟨⟨⟨cut_2_0,cut_8_1⟩,⟨cut_16_4,cut_32_2⟩⟩,⟨⟨cut_0_17,cut_4_8⟩,cut_0_12⟩⟩,⟨⟨⟨cut_4_0,cut_8_16⟩,⟨cut_0_3,cut_0_10⟩⟩,⟨⟨cut_1_4,cut_16_8⟩,cut_0_8⟩⟩⟩,⟨⟨⟨⟨cut_0_1,cut_0_48⟩,⟨cut_0_4,cut_0_18⟩⟩,⟨⟨cut_1_16,cut_4_2⟩,cut_0_33⟩⟩,⟨⟨⟨cut_32_0,cut_0_2⟩,⟨cut_1_32,cut_0_34⟩⟩,⟨⟨cut_0_16,cut_2_16⟩,cut_16_32⟩⟩⟩⟩,⟨⟨⟨⟨⟨cut_1_0,cut_0_24⟩,⟨cut_0_32,cut_16_2⟩⟩,⟨⟨cut_0_20,cut_2_4⟩,cut_2_1⟩⟩,⟨⟨⟨cut_0_5,cut_0_40⟩,⟨cut_0_36,cut_0_6⟩⟩,⟨⟨cut_4_16,cut_8_32⟩,cut_32_16⟩⟩⟩,⟨⟨⟨⟨cut_8_0,cut_0_9⟩,⟨cut_32_1,cut_2_32⟩⟩,⟨⟨cut_4_1,cut_32_8⟩,cut_32_4⟩⟩,⟨⟨⟨cut_16_0,cut_8_4⟩,cut_4_32⟩,⟨⟨cut_16_1,cut_8_2⟩,cut_1_8⟩⟩⟩⟩⟩
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock0 : checkedRows 0 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock24 : checkedRows 24 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock48 : checkedRows 48 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock72 : checkedRows 72 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock96 : checkedRows 96 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock120 : checkedRows 120 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock144 : checkedRows 144 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock168 : checkedRows 168 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock192 : checkedRows 192 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock216 : checkedRows 216 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock240 : checkedRows 240 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock264 : checkedRows 264 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock288 : checkedRows 288 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock312 : checkedRows 312 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock336 : checkedRows 336 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock360 : checkedRows 360 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock384 : checkedRows 384 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock408 : checkedRows 408 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock432 : checkedRows 432 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock456 : checkedRows 456 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock480 : checkedRows 480 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock504 : checkedRows 504 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock528 : checkedRows 528 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock552 : checkedRows 552 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock576 : checkedRows 576 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock600 : checkedRows 600 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock624 : checkedRows 624 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock648 : checkedRows 648 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock672 : checkedRows 672 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock696 : checkedRows 696 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock720 : checkedRows 720 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock744 : checkedRows 744 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock768 : checkedRows 768 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock792 : checkedRows 792 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock816 : checkedRows 816 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock840 : checkedRows 840 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock864 : checkedRows 864 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock888 : checkedRows 888 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock912 : checkedRows 912 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock936 : checkedRows 936 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock960 : checkedRows 960 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock984 : checkedRows 984 24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma forestBlock1008 : checkedRows 1008 1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma allRowsPassed : RowsHold 0 1009 := (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (rowsHold_of_check forestBlock0) (rowsHold_of_check forestBlock24)) (joinRows (rowsHold_of_check forestBlock48) (rowsHold_of_check forestBlock72))) (joinRows (joinRows (rowsHold_of_check forestBlock96) (rowsHold_of_check forestBlock120)) (joinRows (rowsHold_of_check forestBlock144) (rowsHold_of_check forestBlock168)))) (joinRows (joinRows (joinRows (rowsHold_of_check forestBlock192) (rowsHold_of_check forestBlock216)) (joinRows (rowsHold_of_check forestBlock240) (rowsHold_of_check forestBlock264))) (joinRows (joinRows (rowsHold_of_check forestBlock288) (rowsHold_of_check forestBlock312)) (joinRows (rowsHold_of_check forestBlock336) (rowsHold_of_check forestBlock360))))) (joinRows (joinRows (joinRows (joinRows (rowsHold_of_check forestBlock384) (rowsHold_of_check forestBlock408)) (joinRows (rowsHold_of_check forestBlock432) (rowsHold_of_check forestBlock456))) (joinRows (joinRows (rowsHold_of_check forestBlock480) (rowsHold_of_check forestBlock504)) (joinRows (rowsHold_of_check forestBlock528) (rowsHold_of_check forestBlock552)))) (joinRows (joinRows (joinRows (rowsHold_of_check forestBlock576) (rowsHold_of_check forestBlock600)) (joinRows (rowsHold_of_check forestBlock624) (rowsHold_of_check forestBlock648))) (joinRows (joinRows (rowsHold_of_check forestBlock672) (rowsHold_of_check forestBlock696)) (joinRows (rowsHold_of_check forestBlock720) (rowsHold_of_check forestBlock744)))))) (joinRows (joinRows (joinRows (joinRows (rowsHold_of_check forestBlock768) (rowsHold_of_check forestBlock792)) (joinRows (rowsHold_of_check forestBlock816) (rowsHold_of_check forestBlock840))) (joinRows (joinRows (rowsHold_of_check forestBlock864) (rowsHold_of_check forestBlock888)) (joinRows (rowsHold_of_check forestBlock912) (rowsHold_of_check forestBlock936)))) (joinRows (joinRows (rowsHold_of_check forestBlock960) (rowsHold_of_check forestBlock984)) (rowsHold_of_check forestBlock1008))))
end PEqualNP.Outside.V_meta_79877__k15

namespace PEqualNP.Outside.V_meta_79877__k15
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma monotoneMinimum {C : Circuit} (hm : Monotone2 C) (he : ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (18368186720584761344 : Nat).testBit (tableIndex x))
    (noSmall : MonoImpossible G 14 R.toFinset) : 15 ≤ C.size := by
  obtain ⟨k,hk,run⟩ := monotone_root hm he
  by_contra small
  exact noSmall k (by omega) run
lemma exactCost (noSmall : MonoImpossible G 14 R.toFinset) :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186720584761344 : Nat).testBit (tableIndex x)) 15 ∧
    ∀ t : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186720584761344 : Nat).testBit (tableIndex x)) t → 15 ≤ t := by
  constructor
  · refine ⟨⟨wit,wo⟩,?_,by decide,?_⟩
    · intro g hg
      obtain ⟨op,lim⟩ := wit_mono g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
      exact ⟨op.elim Or.inl (fun h => Or.inr (Or.inl h)),lim⟩
    · decide +kernel
  · intro t ht
    obtain ⟨C,hm,hs,he⟩ := table2_of_lower (4276676736 * 2 ^ 32 + 3900735488) (by decide) (by decide) (by decide) (by decide) 14 low_root wit wo (by decide) wit_mono wit_eval t ht
    exact (monotoneMinimum hm he noSmall).trans hs
end PEqualNP.Outside.V_meta_79877__k15
theorem PEqualNP.Outside.V_meta_79877__k15 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186720584761344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 15 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186720584761344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 15 ≤ t) := by
  exact PEqualNP.Outside.V_meta_79877__k15.exactCost (PEqualNP.Outside.V_meta_79877__k15.rootImpossible PEqualNP.Outside.V_meta_79877__k15.domainsRealized PEqualNP.Outside.V_meta_79877__k15.allRowsPassed)
