import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_121262
namespace Wide
open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 256
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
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
    (normPack f).testBit r = if h : r < 256 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 256 <;> simp [h]
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^256) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256 <;> simp [hr]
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
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
set_option maxRecDepth 16000 in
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
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (255 ^^^ z)) ||| o) % 256, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^256 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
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
def varsOf (m : Nat) : List Nat :=
  (List.range 8).filterMap fun i => if m.testBit i then some (VAR i) else none
def fixWord (z o w : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    let fr := ((r &&& (255 ^^^ z)) ||| o) % 256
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
  by_cases hr : r < 256
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 256) && decide (s < 256) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL256 || other.contains w
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL256]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 256 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^256) && !w.testBit 0
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^256 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^256) && !a.testBit 0
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^256 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL256))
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
def evalInput (r : Row) : Fin 8 → Bool := fun i => r.val.testBit i.val
def packInput (x : Fin 8 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    have h6 := Bool.toNat_le (x 6); have h7 := Bool.toNat_le (x 7); omega⟩
lemma evalInput_packInput (x : Fin 8 → Bool) : evalInput (packInput x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Fin 8),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5, b6, b7].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) i
  fin_cases i <;> simpa [evalInput, packInput] using hi
lemma var_testBit (i : Fin 8) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
lemma sw_extract_full (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (evalInput r)) = T.testBit r.val) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ varsOf 255 := by
  let seeds : List SWire := (varsOf 255).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hall : (varsOf 255).all (fun a => decide (a < 2^256) && !a.testBit 0) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^256 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (evalInput r) := by
    apply List.ext_getElem
    · simp only [seeds, List.length_map, List.length_ofFn]; decide
    · intro i hi1 hi2
      have hi7 : i < 8 := by simpa using hi2
      have hv : (varsOf 255)[i]? = some (VAR i) := by
        interval_cases i <;> decide
      simp only [List.getElem_map, List.getElem_ofFn, seeds, evalInput, swRead, Bool.false_bne]
      have hget : (varsOf 255)[i]'(by simpa [seeds] using hi1) = VAR i := by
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
    by_cases hr : r < 256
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
lemma replace_of_lower (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 255) T L)
    (wit : List Gate) (wo : Nat) (hwLen : wit.length ≤ L + 1)
    (hwMono : ∀ g ∈ wit, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (edgeFn : (Fin 8 → Bool) → Bool)
    (hEdgeT : ∀ r : Row, edgeFn (evalInput r) = T.testBit r.val)
    (hwEvalR : ∀ r : Row, Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput r)) = T.testBit r.val)
    (gates : List Gate) (o : Nat)
    (legal : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (spec : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = edgeFn x) :
    ∃ (gates' : List Gate) (o' : Nat),
      (∀ g ∈ gates', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = edgeFn x := by
  have hwEval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨wit, wo⟩ (List.ofFn x) = edgeFn x := by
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
    have hsup : Supply ((varsOf 255).map obs) (S.toList.map obs) := fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 255).map obs)
        (show Reach ((varsOf 255).map obs) 0 ((varsOf 255).map obs) from rfl) hsup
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

end Wide
namespace Small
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
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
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
lemma swapRow_invol_all : ∀ i : Fin 7, ∀ j : Fin 7, ∀ r : Row, swapRow i.val j.val (swapRow i.val j.val r) = r := by
  decide +kernel
lemma swapRow_invol (i j : Nat) (hi : i < 7) (hj : j < 7) (r : Row) :
    swapRow i j (swapRow i j r) = r := swapRow_invol_all ⟨i, hi⟩ ⟨j, hj⟩ r
lemma swapSpec_all : ∀ i : Fin 7, ∀ j : Fin 7, i.val < j.val → ∀ r : Row,
      let a := VAR i.val; let b := VAR j.val
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL128 ^^^ (m10 ||| m01)
      let d := (1 <<< j.val) - (1 <<< i.val)
      (msame.testBit r.val = true → (swapRow i.val j.val r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i.val j.val r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i.val j.val r).val = r.val + d)) := by
  decide +kernel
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
    exact fun r => swapSpec_all ⟨i, hi⟩ ⟨j, hj⟩ hij r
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
lemma swapWord_lt_aux : ∀ i : Fin 7, ∀ j : Fin 7, i.val < j.val →
    (ALL128 ^^^ (VAR i.val ^^^ (VAR i.val &&& VAR j.val) ||| (VAR j.val ^^^ (VAR i.val &&& VAR j.val)))) < 2^128 ∧
    ((VAR i.val ^^^ (VAR i.val &&& VAR j.val)) <<< ((1 <<< j.val) - (1 <<< i.val))) < 2^128 ∧
    ((VAR j.val ^^^ (VAR i.val &&& VAR j.val)) >>> ((1 <<< j.val) - (1 <<< i.val))) < 2^128 := by
  decide +kernel
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) : swapWord i j w < 2^128 := by
  have hi : i < 7 := by omega
  have hall := swapWord_lt_aux ⟨i, hi⟩ ⟨j, hj⟩ hij
  have h1 : (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^128 := hall.1
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := hall.2.1
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := hall.2.2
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
lemma keep_back (a b : Nat) (U : Finset Nat) (hab : a ≠ b) (ka kb : Bool) (hka : ka = decide (a ∈ U)) (hkb : kb = decide (b ∈ U)) :
    (if ka = true then insert a (if kb = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b)
      else (if kb = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b)) = U := by
  subst hka hkb
  ext j
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp [ha, hb, hja, hjb, hab, hab.symm, Finset.mem_erase, Finset.mem_insert]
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
      rw [kf, kf, er, he]
      exact keep_back a b U hab ka kb rfl rfl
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
lemma del_iff_aux (v x y z : Nat) (L : List Nat) (ka kb : Bool) (hva : v = x → v ∈ L) (hvb : v = y → v ∈ L) (hab : v = x → v = y → False) :
    (v = z ∨ v ∈ L ∧ (v ≠ x ∨ ka = true) ∧ (v ≠ y ∨ kb = true)) ↔
      (v = z ∨ v = x ∧ ka = true ∨ v = y ∧ kb = true ∨ v ≠ y ∧ v ≠ x ∧ v ∈ L) := by
  constructor
  · rintro (h | ⟨hq, h1, h2⟩)
    · exact Or.inl h
    · right
      by_cases hA : v = x
      · exact Or.inl ⟨hA, h1.resolve_left (not_not.mpr hA)⟩
      · by_cases hB : v = y
        · exact Or.inr (Or.inl ⟨hB, h2.resolve_left (not_not.mpr hB)⟩)
        · exact Or.inr (Or.inr ⟨hB, hA, hq⟩)
  · rintro (h | ⟨hA, hk⟩ | ⟨hB, hk⟩ | ⟨hB, hA, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hva hA, Or.inr hk, Or.inl (fun hB => hab hA hB)⟩
    · exact Or.inr ⟨hvb hB, Or.inl (fun hA => hab hA hB), Or.inr hk⟩
    · exact Or.inr ⟨hq, Or.inl hA, Or.inl hB⟩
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
  exact del_iff_aux v a.1 b.1 (bin d a.1 b.1) (ws.map Prod.fst) ka kb (fun h => by rw [h]; exact av) (fun h => by rw [h]; exact bv)
    (fun h1 h2 => ne (h1.symm.trans h2))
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
def hashWs (nb : Nat) (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) % nb
def bucketContains (buckets : Array (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (buckets.getD (hashWs buckets.size s) []).contains s
def closeChild (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContains prevBuckets (ws.map (permWord sw)))
lemma closeChild_sound {raw T pools autos prevBuckets k rest op}
    (hT : T < 2^128)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : ∀ i (hi : i < prevBuckets.size), ∀ xs ∈ prevBuckets[i], Impossible T k xs.toFinset)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^128)
    (h : closeChild pools autos prevBuckets k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContains at hhit
    simp only [Array.getD, List.contains_eq_mem, decide_eq_true_eq] at hhit
    split at hhit
    next hlt_b =>
      have himp := hPrev _ hlt_b _ hhit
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
        · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
              Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      have hfix_r : permWord sw.reverse T = T := by
        conv_lhs => rw [← hfix]
        exact hinv_w T hT
      have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^128 := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        rw [permWord_eq_renameW sw hsv x (hlt x hx)]
        exact renameW_lt _ x
      have hrot := rotate_impossible himp sw.reverse hvr hT hfix_r hmap_lt
      have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
        exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
      rwa [hback] at hrot
    next => simp at hhit
def evalMove (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild pools autos prevBuckets (cap - 1) rest (d, a.1, b.1)
def testPair (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMove cap n fmask ws cov pools autos prevBuckets d a b z
  go false false && go true false && go false true && go true true
def testAll (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPair cap n fmask ws cov pools autos prevBuckets a b)) &&
      testAll cap n fmask ws cov pools autos prevBuckets bs
lemma evalMove_sound {raw T pos neg ws pools autos prevBuckets cap a b d ka kb}
    (hT : T < 2^128)
    (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^128)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (hd : d < 4)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : ∀ i (hi : i < prevBuckets.size), ∀ xs ∈ prevBuckets[i], Impossible T (cap - 1) xs.toFinset)
    (hnz : (dbin d a b).1 ≠ 0) (hfr : (dbin d a b).1 ∉ ws.map Prod.fst)
    (test : evalMove cap ws.length (fullMask pos.length) ws (coverage ws) pools autos prevBuckets
      d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => hfr ((sub.map _).subset hm), nd.sublist (sub.map _)⟩
  have hltc : ∀ x ∈ child, x < 2^128 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact hlt w (sub.subset hw)
  have hfr_b : ws.any (fun v => v.1 == z.1) = false := by
    apply Bool.eq_false_iff.mpr; intro hh
    obtain ⟨x, hx, he⟩ := List.any_eq_true.mp hh
    exact hfr (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    change _ = (z.1 :: rest.map Prod.fst).length
    rw [List.length_cons, List.length_map, delTwo_len ws a b ka kb ha hb ne, Nat.add_comm 1]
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
  unfold evalMove at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  exact closeChild_sound (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT hPools hAutos hPrev ndc hltc test k hk h
lemma testAll_pair {cap n fmask ws cov pools autos prevBuckets l}
    (h : testAll cap n fmask ws cov pools autos prevBuckets l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPair cap n fmask ws cov pools autos prevBuckets a b d = true) ∨
    (∀ d < 4, testPair cap n fmask ws cov pools autos prevBuckets b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAll, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
lemma node_sound {raw T pos neg ws pools autos prevBuckets cap}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^128) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : ∀ i (hi : i < prevBuckets.size), ∀ xs ∈ prevBuckets[i], Impossible T (cap - 1) xs.toFinset)
    (checks : cap = 0 ∨ testAll cap ws.length (fullMask pos.length) ws (coverage ws) pools autos prevBuckets ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0; intro k hk h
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
      (ht : testPair cap ws.length (fullMask pos.length) ws (coverage ws) pools autos prevBuckets x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMove cap ws.length (fullMask pos.length) ws (coverage ws) pools autos prevBuckets d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPair, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMove_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAll_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
lemma lower_of_forest {roots T cap} {topBuckets : Array (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : ∀ i (hi : i < topBuckets.size), ∀ xs ∈ topBuckets[i], Impossible T cap xs.toFinset)
    (hRoot : bucketContains topBuckets roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContains Array.getD at hRoot
    dsimp only at hRoot
    split at hRoot
    next hi => exact hTop _ hi _ (List.contains_iff_mem.mp hRoot)
    next => simp at hRoot
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp
def buildWires (base : List Decor) (steps : List (Nat × Nat × Nat)) : Array Decor :=
  steps.foldl (fun arr s =>
    let a := arr.getD s.2.1 (0, 0, 0)
    let b := arr.getD s.2.2 (0, 0, 0)
    arr.push (dbin s.1 a b)) base.toArray
lemma buildWires_faithful {pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128) :
    ∀ x ∈ (buildWires base steps).toList, faithful pos neg x ∧ x.1 < 2^128 := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  have hstep : ∀ (arr : Array Decor) (s : Nat × Nat × Nat),
      (∀ x ∈ arr.toList, faithful pos neg x ∧ x.1 < 2^128) →
      ∀ x ∈ (arr.push (dbin s.1 (arr.getD s.2.1 (0, 0, 0)) (arr.getD s.2.2 (0, 0, 0)))).toList,
        faithful pos neg x ∧ x.1 < 2^128 := by
    intro arr s harr x hx
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact harr x hx
    · have hget (i : Nat) : faithful pos neg (arr.getD i (0, 0, 0)) ∧ (arr.getD i (0, 0, 0)).1 < 2^128 := by
        unfold Array.getD
        split
        next hi => exact harr arr[i] (Array.getElem_mem_toList hi)
        next => exact hdef
      exact ⟨faithful_bin s.1 (hget s.2.1).1 (hget s.2.2).1, bin_lt s.1 _ _ (hget s.2.1).2 (hget s.2.2).2⟩
  unfold buildWires
  have hinit : ∀ x ∈ base.toArray.toList, faithful pos neg x ∧ x.1 < 2^128 := by simpa using hbase
  clear hbase
  generalize base.toArray = acc at hinit ⊢
  induction steps generalizing acc with
  | nil => exact hinit
  | cons s ss ih => exact ih _ (hstep acc s hinit)
lemma array_forall_of_list {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) :
    ∀ i (hi : i < l.toArray.size), P l.toArray[i] :=
  fun i hi => h l.toArray[i] (Array.getElem_mem_toList hi)
def buildPools (W : Array Decor) (raw : List Nat) (slices : Array (Nat × Nat))
    (pspecs : List PoolSpec) : Array (Option BoundPool) :=
  (pspecs.map fun (slIdx, chIdxs) =>
    match slices[slIdx]? with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (W.getD ia (0, 0, 0)).1, (W.getD ib (0, 0, 0)).1)
      materialize raw cs dom lb).toArray
lemma buildPools_sound {W : Array Decor} {raw T} {slices : Array (Nat × Nat)} {pspecs : List PoolSpec}
    (hSlices : ∀ i (hi : i < slices.size), Slice raw T slices[i].1 slices[i].2) :
    ∀ i (hi : i < (buildPools W raw slices pspecs).size),
      ∀ c, (buildPools W raw slices pspecs)[i] = some c → ValidPool raw T c := by
  intro i hi c hc
  unfold buildPools at hi hc
  have hmem : some c ∈ pspecs.map (fun (slIdx, chIdxs) =>
      match slices[slIdx]? with
      | none => none
      | some (dom, lb) =>
        let cs := chIdxs.map fun (op, ia, ib) => (op, (W.getD ia (0, 0, 0)).1, (W.getD ib (0, 0, 0)).1)
        materialize raw cs dom lb) := by
    rw [← hc]
    exact Array.getElem_mem_toList hi
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp hmem
  cases hget_sl : slices[slIdx]? with
  | none => simp [hget_sl] at hmat
  | some sl =>
    simp only [hget_sl] at hmat
    have ⟨hsi, hval⟩ := Array.getElem?_eq_some_iff.mp hget_sl
    exact materialize_sound (hval ▸ hSlices slIdx hsi) hmat
def checkNode (W : Array Decor) (T fmask : Nat)
    (poolTable : Array (Option BoundPool)) (autosTable : Array (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => W.getD idx (0, 0, 0)
  let vals := ws.map Prod.fst
  let pools := ns.2.1.filterMap fun pIdx => poolTable.getD pIdx none
  let nodeAutos := ns.2.2.filterMap fun aIdx => autosTable[aIdx]?
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAll k ws.length fmask ws (coverage ws) pools nodeAutos prevBuckets ws)
def checkNodes (W : Array Decor) (T fmask : Nat)
    (poolTable : Array (Option BoundPool)) (autosTable : Array (List (Nat × Nat)))
    (prevBuckets : Array (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNode W T fmask poolTable autosTable prevBuckets k)
lemma checkNode_sound {W : Array Decor} {raw pos neg T poolTable autosTable prevBuckets k ns}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : ∀ x ∈ W.toList, faithful pos neg x ∧ x.1 < 2^128)
    (hPoolTable : ∀ i (hi : i < poolTable.size), ∀ c, poolTable[i] = some c → ValidPool raw T c)
    (hAutos : ∀ sw ∈ autosTable.toList, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : ∀ i (hi : i < prevBuckets.size), ∀ xs ∈ prevBuckets[i], Impossible T (k - 1) xs.toFinset)
    (ok : checkNode W T (fullMask pos.length) poolTable autosTable prevBuckets k ns = true) :
    Impossible T k ((ns.1.map fun idx => (W.getD idx (0, 0, 0)).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (W.getD idx (0, 0, 0)) ∧ (W.getD idx (0, 0, 0)).1 < 2^128 := by
    unfold Array.getD; split
    next hi => exact hW W[idx] (Array.getElem_mem_toList hi)
    next => exact hdef
  unfold checkNode at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => W.getD idx (0, 0, 0)
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (W.getD idx (0, 0, 0)).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply node_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun c hc => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hc
      unfold Array.getD at hmat
      split at hmat
      next hi => exact hPoolTable pIdx hi c hmat
      next => simp at hmat)
    (fun sw hsw => by
      obtain ⟨aIdx, _, ha⟩ := List.mem_filterMap.mp hsw
      have ⟨hi, hval⟩ := Array.getElem?_eq_some_iff.mp ha
      exact hAutos sw (hval ▸ Array.getElem_mem_toList hi))
    hPrev ok.2
def nodeVals (W : Array Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (W.getD idx (0, 0, 0)).1)
def insertBucket (buckets : Array (List (List Nat))) (xs : List Nat) : Array (List (List Nat)) :=
  let idx := hashWs buckets.size xs
  if h : idx < buckets.size then
    let b := buckets[idx]
    if b.contains xs then buckets else buckets.set idx (xs :: b) h
  else buckets
def buildBuckets (nb : Nat) (W : Array Decor) (nodes : List NodeSpec) : Array (List (List Nat)) :=
  nodes.foldl (fun acc ns => insertBucket acc (nodeVals W ns)) (Array.replicate nb [])
lemma insertBucket_mem {bks : Array (List (List Nat))} {P : List Nat → Prop} {xs : List Nat}
    (hb : ∀ i (hi : i < bks.size), ∀ ys ∈ bks[i], P ys) (hxs : P xs) :
    ∀ i (hi : i < (insertBucket bks xs).size), ∀ ys ∈ (insertBucket bks xs)[i], P ys := by
  unfold insertBucket
  dsimp only
  split
  next hidx =>
    split
    · exact hb
    · intro i hi ys hys
      rw [Array.size_set] at hi
      rw [Array.getElem_set] at hys
      split at hys
      next =>
        rcases List.mem_cons.mp hys with rfl | hys'
        · exact hxs
        · exact hb _ hidx ys hys'
      next => exact hb i hi ys hys
  next => exact hb
lemma buildBuckets_sound {W : Array Decor} {raw pos neg T poolTable autosTable prevBuckets k nb}
    {nodes : List NodeSpec}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : ∀ x ∈ W.toList, faithful pos neg x ∧ x.1 < 2^128)
    (hPoolTable : ∀ i (hi : i < poolTable.size), ∀ c, poolTable[i] = some c → ValidPool raw T c)
    (hAutos : ∀ sw ∈ autosTable.toList, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : ∀ i (hi : i < prevBuckets.size), ∀ xs ∈ prevBuckets[i], Impossible T (k - 1) xs.toFinset)
    (hNodes : checkNodes W T (fullMask pos.length) poolTable autosTable prevBuckets k nodes = true) :
    ∀ i (hi : i < (buildBuckets nb W nodes).size), ∀ xs ∈ (buildBuckets nb W nodes)[i], Impossible T k xs.toFinset := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeVals W ns).toFinset := fun ns hns => by
    unfold nodeVals
    rw [sortNats_toFinset]
    exact checkNode_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBuckets
  have hinit : ∀ i (hi : i < (Array.replicate nb ([] : List (List Nat))).size),
      ∀ xs ∈ (Array.replicate nb ([] : List (List Nat)))[i], Impossible T k xs.toFinset := by
    intro i hi xs hxs; simp at hxs
  generalize Array.replicate nb ([] : List (List Nat)) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      (insertBucket acc (nodeVals W ns)) (insertBucket_mem hinit (hmem ns (List.mem_cons_self ..)))
lemma checkNodesBT_mem {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k nodes}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := by
  intro ns hns
  unfold nodeValsBT; rw [sortNats_toFinset]
  exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
lemma forall_append {α : Type} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact h1 x h; exact h2 x h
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

def dualRow (r : Row) : Row := ⟨(r.val ^^^ 127) % 128, Nat.mod_lt _ (by decide)⟩

lemma map_available (f : Row → Row) {b c : List Wire}
    (cover : ∀ w ∈ b, Avail c (restrictW f w)) {w : Wire} (hw : Avail b w) :
    Avail c (restrictW f w) := by
  rcases hw with hb | ⟨bit,rfl⟩ | hi
  · exact cover _ hb
  · exact Or.inr (Or.inl ⟨bit,rfl⟩)
  · have h : Avail c (invW (restrictW f w)) := cover _ hi
    simpa only [invW_inv] using avail_inv h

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
  ⟨((fixRow z o r).val &&& (127 ^^^ (1 <<< j)) ||| mask) % 128, Nat.mod_lt _ (by decide)⟩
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


def wd4R : List Nat := varsOf 73
def wd4G : Nat := 0xffaaffaaffaaffaaaa00aa00aa00aa00
def wd4Pos : List Nat := [9,9,65,65,72,72]
def wd4Neg : List Nat := [8,1,64,1,64,8]
def wd4Mask : Nat := fullMask 6
def wd4Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf,0xa),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x33,0x21),(0xffffffffffffffff0000000000000000,0x3c,0x14)]
def wd4Steps : List (Nat × Nat × Nat) := []
def wd4W : BT Decor := buildWiresBT 2 wd4Base wd4Steps
def wd4AutoList : List (List (Nat × Nat)) := [[],[(0,3)],[(0,6)],[(3,6)],[(0,3),(3,6)],[(0,6),(3,6)]]
def wd4Autos : BT (List (Nat × Nat)) := btOfList 3 wd4AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4Pairs : goodPairs wd4G wd4Pos wd4Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4BaseOk : ∀ x ∈ wd4Base, faithful wd4Pos wd4Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4WOk : btAll (fun x => faithful wd4Pos wd4Neg x ∧ x.1 < 2^128) wd4W := buildWiresBT_faithful wd4BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd4G = wd4G) wd4Autos := btAll_ofList (autos_of (by decide +kernel))
def wd4SliceList : List (Option (Nat × Nat)) := []
def wd4Slices : BT (Option (Nat × Nat)) := btOfList 1 wd4SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd4R wd4G p.1 p.2) wd4Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd4R wd4G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def wd4Empty : BT (List (List Nat)) := BT.empty
lemma wd4EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd4G (3 - 1) xs.toFinset) wd4Empty := trivial
def wd4Block3_0Specs : List PoolSpec := []
def wd4Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd4W wd4R wd4Slices wd4Block3_0Specs
def wd4Block3_0 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4Block3_0Ok : checkNodesBT wd4W wd4G wd4Mask wd4Block3_0Pools wd4Autos wd4Empty 3 wd4Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4Block3_0Mem : ∀ ns ∈ wd4Block3_0, Impossible wd4G 3 (nodeValsBT wd4W ns).toFinset := checkNodesBT_mem (by decide) wd4Pairs wd4WOk (buildPoolsBT_sound wd4SlicesOk) wd4AutosOk wd4EmptyOk wd4Block3_0Ok
def wd4Nodes3 : List NodeSpec := wd4Block3_0
def wd4Bucket3 : BT (List (List Nat)) := buildBucketsBT wd4W wd4Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd4G 3 xs.toFinset) wd4Bucket3 := buildBucketsBT_of_mem wd4Block3_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd4Bound : Lower wd4R wd4G 4 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 3,1,9),(VAR 6,1,65)]) (by decide +kernel) wd4Bucket3Ok (by decide +kernel)
lemma wg5 : Lower (varsOf 73) 0xffaaffaaffaaffaaaa00aa00aa00aa00 4 := wd4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg6 : Lower (varsOf 105) 0xffaaffaaffaaffaaaaaaaaaaaa00aa00 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg7 : Lower (varsOf 90) 0xffffffccffffffcccc00cc00cc00cc00 5 := carry_of (swaps := [(4, 5), (1, 3), (3, 6), (0, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg8 : Lower (varsOf 74) 0xffccffccffccffcccc00cc00cc00cc00 4 := carry_of (swaps := [(0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg9 : Lower (varsOf 106) 0xffccffccffccffccffccffcccc00cc00 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,2,34)]) (by decide +kernel) wg8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg10 : Lower (varsOf 77) 0xfffafffafffafffafaf0faf0faf0faf0 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,0,4)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg11 : Lower (varsOf 106) 0xffffffffffffffffffccffcccc00cc00 5 := carry_of (swaps := [(4, 5), (5, 6), (2, 6), (0, 1)]) (by decide +kernel) wg10
def wd12R : List Nat := varsOf 108
def wd12G : Nat := 0xfff0fff0fff0fff0f0f0f0f000000000
def wd12Pos : List Nat := [36,36,44,44,68,68,72,72,76,100,104,104]
def wd12Neg : List Nat := [32,4,40,12,64,4,64,8,12,96,96,40]
def wd12Mask : Nat := fullMask 12
def wd12Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x33f,0x12a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xdcc,0x98c),(0xffffffff00000000ffffffff00000000,0xe0f,0xe05),(0xffffffffffffffff0000000000000000,0xff0,0x650)]
def wd12Steps : List (Nat × Nat × Nat) := []
def wd12W : BT Decor := buildWiresBT 2 wd12Base wd12Steps
def wd12AutoList : List (List (Nat × Nat)) := [[],[(2,6),(3,5)]]
def wd12Autos : BT (List (Nat × Nat)) := btOfList 1 wd12AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12Pairs : goodPairs wd12G wd12Pos wd12Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12BaseOk : ∀ x ∈ wd12Base, faithful wd12Pos wd12Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12WOk : btAll (fun x => faithful wd12Pos wd12Neg x ∧ x.1 < 2^128) wd12W := buildWiresBT_faithful wd12BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd12G = wd12G) wd12Autos := btAll_ofList (autos_of (by decide +kernel))
def wd12SliceList : List (Option (Nat × Nat)) := []
def wd12Slices : BT (Option (Nat × Nat)) := btOfList 1 wd12SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd12R wd12G p.1 p.2) wd12Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd12R wd12G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def wd12Empty : BT (List (List Nat)) := BT.empty
lemma wd12EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd12G (3 - 1) xs.toFinset) wd12Empty := trivial
def wd12Block3_0Specs : List PoolSpec := []
def wd12Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd12W wd12R wd12Slices wd12Block3_0Specs
def wd12Block3_0 : List NodeSpec := [([0,1,2,3],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12Block3_0Ok : checkNodesBT wd12W wd12G wd12Mask wd12Block3_0Pools wd12Autos wd12Empty 3 wd12Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12Block3_0Mem : ∀ ns ∈ wd12Block3_0, Impossible wd12G 3 (nodeValsBT wd12W ns).toFinset := checkNodesBT_mem (by decide) wd12Pairs wd12WOk (buildPoolsBT_sound wd12SlicesOk) wd12AutosOk wd12EmptyOk wd12Block3_0Ok
def wd12Nodes3 : List NodeSpec := wd12Block3_0
def wd12Bucket3 : BT (List (List Nat)) := buildBucketsBT wd12W wd12Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd12G 3 xs.toFinset) wd12Bucket3 := buildBucketsBT_of_mem wd12Block3_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd12Bound : Lower wd12R wd12G 4 := lower_of_forestBT (essPairs := [(VAR 2,32,36),(VAR 3,64,72),(VAR 5,4,36),(VAR 6,4,68)]) (by decide +kernel) wd12Bucket3Ok (by decide +kernel)
lemma wg13 : Lower (varsOf 108) 0xfff0fff0fff0fff0f0f0f0f000000000 4 := wd12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg14 : Lower (varsOf 114) 0xffffccccffffcccccccccccc00000000 4 := carry_of (swaps := [(1, 2), (3, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg15 : Lower (varsOf 120) 0xffffff00ffffff00ff00ff0000000000 4 := carry_of (swaps := [(3, 4), (2, 3)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg16 : Lower (varsOf 42) 0xffccffcccc00cc00ffccffcccc00cc00 4 := carry_of (swaps := [(0, 1), (5, 6)]) (by decide +kernel) wg5
def wd3R : List Nat := varsOf 122
def wd3G : Nat := 0xffffffccffffffccffccffcccc00cc00
def wd3Pos : List Nat := [10,10,26,26,34,34,40,40,50,50,56,56,66,66,72,72,80,80,82,88,98,104,112,112]
def wd3Neg : List Nat := [8,2,24,18,32,2,32,8,48,18,48,24,64,2,64,8,64,16,18,24,96,96,96,48]
def wd3Mask : Nat := fullMask 24
def wd3Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x14333f,0x4222a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x28cccf,0x88885),(0xffff0000ffff0000ffff0000ffff0000,0xcf0f0c,0x8e0f0c),(0xffffffff00000000ffffffff00000000,0xf00ff0,0xf00550),(0xffffffffffffffff0000000000000000,0xfff000,0x715000)]
def wd3Steps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3)]
def wd3W : BT Decor := buildWiresBT 3 wd3Base wd3Steps
def wd3AutoList : List (List (Nat × Nat)) := [[],[(1,3)]]
def wd3Autos : BT (List (Nat × Nat)) := btOfList 1 wd3AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Pairs : goodPairs wd3G wd3Pos wd3Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3BaseOk : ∀ x ∈ wd3Base, faithful wd3Pos wd3Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3WOk : btAll (fun x => faithful wd3Pos wd3Neg x ∧ x.1 < 2^128) wd3W := buildWiresBT_faithful wd3BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd3G = wd3G) wd3Autos := btAll_ofList (autos_of (by decide +kernel))
def wd3SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,5),some (subcubeFast 16 0,5),some (subcubeFast 0 16,5),some (subcubeFast 8 0,4),some (subcubeFast 2 0,4),some (subcubeFast 80 0,4)]
def wd3Slices : BT (Option (Nat × Nat)) := btOfList 3 wd3SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice0 : Slice wd3R wd3G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffcccc00cc00cc00cc00) (by decide +kernel) wg7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice1 : Slice wd3R wd3G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 106) (qGoal := 0xffccffccffccffccffccffcccc00cc00) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice2 : Slice wd3R wd3G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 106) (qGoal := 0xffffffffffffffffffccffcccc00cc00) (by decide +kernel) wg11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice3 : Slice wd3R wd3G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 114) (qGoal := 0xffffccccffffcccccccccccc00000000) (by decide +kernel) wg14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice4 : Slice wd3R wd3G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffff00ffffff00ff00ff0000000000) (by decide +kernel) wg15
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice5 : Slice wd3R wd3G (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 42) (qGoal := 0xffccffcccc00cc00ffccffcccc00cc00) (by decide +kernel) wg16
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd3R wd3G p.1 p.2) wd3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd3R wd3G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd3Slice0) (forall_cons (fun _ h => by cases h; exact wd3Slice1) (forall_cons (fun _ h => by cases h; exact wd3Slice2) (forall_cons (fun _ h => by cases h; exact wd3Slice3) (forall_cons (fun _ h => by cases h; exact wd3Slice4) (forall_cons (fun _ h => by cases h; exact wd3Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def wd3Empty : BT (List (List Nat)) := BT.empty
lemma wd3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G (4 - 1) xs.toFinset) wd3Empty := trivial
def wd3Block4_0Specs : List PoolSpec := []
def wd3Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd3W wd3R wd3Slices wd3Block4_0Specs
def wd3Block4_0 : List NodeSpec := [([6,0,1,2,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block4_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block4_0Pools wd3Autos wd3Empty 4 wd3Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block4_0Mem : ∀ ns ∈ wd3Block4_0, Impossible wd3G 4 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3EmptyOk wd3Block4_0Ok
def wd3Nodes4 : List NodeSpec := wd3Block4_0
def wd3Bucket4 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 4 xs.toFinset) wd3Bucket4 := buildBucketsBT_of_mem wd3Block4_0Mem
def wd3Block5_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(3,[])]
def wd3Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd3W wd3R wd3Slices wd3Block5_0Specs
def wd3Block5_0 : List NodeSpec := [([5,0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block5_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block5_0Pools wd3Autos wd3Bucket4 5 wd3Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block5_0Mem : ∀ ns ∈ wd3Block5_0, Impossible wd3G 5 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3Bucket4Ok wd3Block5_0Ok
def wd3Nodes5 : List NodeSpec := wd3Block5_0
def wd3Bucket5 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 5 xs.toFinset) wd3Bucket5 := buildBucketsBT_of_mem wd3Block5_0Mem
def wd3Block6_0Specs : List PoolSpec := [(5,[]),(0,[]),(3,[]),(2,[]),(4,[])]
def wd3Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd3W wd3R wd3Slices wd3Block6_0Specs
def wd3Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block6_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block6_0Pools wd3Autos wd3Bucket5 6 wd3Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block6_0Mem : ∀ ns ∈ wd3Block6_0, Impossible wd3G 6 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3Bucket5Ok wd3Block6_0Ok
def wd3Nodes6 : List NodeSpec := wd3Block6_0
def wd3Bucket6 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 6 xs.toFinset) wd3Bucket6 := buildBucketsBT_of_mem wd3Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bound : Lower wd3R wd3G 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,64,80),(VAR 5,2,34),(VAR 6,2,66)]) (by decide +kernel) wd3Bucket6Ok (by decide +kernel)
lemma wg17 : Lower (varsOf 122) 0xffffffccffffffccffccffcccc00cc00 7 := wd3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg18 : Lower (varsOf 61) 0xfffafffaffaaaa00fffafffaffaaaa00 7 := carry_of (swaps := [(4, 5), (5, 6), (2, 6), (0, 1)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg19 : Lower (varsOf 93) 0xfffffafafffffafaffaaaa00ffaaaa00 7 := carry_of (swaps := [(3, 4), (3, 5), (2, 5), (0, 1)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg21 : Lower (varsOf 92) 0xfffffff0fffffff0f0f00000f0f00000 5 := carry_of (swaps := [(1, 2), (2, 3), (3, 5), (4, 5), (4, 6), (0, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg22 : Lower (varsOf 108) 0xfffffffffff0fff0fff0fff000000000 5 := carry_of (swaps := [(3, 6), (2, 5), (1, 5)]) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg23 : Lower (varsOf 116) 0xfffffffffffff0f0f0f0f0f0f0f00000 5 := carry_of (swaps := [(4, 5), (5, 6), (3, 6), (1, 2)]) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg24 : Lower (varsOf 120) 0xffffffffffffff00ff00ff0000000000 5 := carry_of (swaps := [(1, 2), (2, 4), (4, 5), (5, 6), (0, 6)]) (by decide +kernel) wg6
def wd20R : List Nat := varsOf 124
def wd20G : Nat := 0xfffffffffffffff0fff0fff0f0f00000
def wd20Pos : List Nat := [20,20,28,28,36,36,40,40,44,52,56,56,68,68,72,72,76,80,80,88,96,96,112]
def wd20Neg : List Nat := [16,4,24,12,32,4,32,8,12,48,48,24,64,4,64,8,12,64,16,24,64,32,48]
def wd20Mask : Nat := fullMask 23
def wd20Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1333f,0x1212a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x9cdcc,0x9898c),(0xffff0000ffff0000ffff0000ffff0000,0x4e0e0f,0x4c0e05),(0xffffffff00000000ffffffff00000000,0x700ff0,0x600650),(0xffffffffffffffff0000000000000000,0x7ff000,0x125000)]
def wd20Steps : List (Nat × Nat × Nat) := []
def wd20W : BT Decor := buildWiresBT 3 wd20Base wd20Steps
def wd20AutoList : List (List (Nat × Nat)) := [[],[(2,5),(3,4)]]
def wd20Autos : BT (List (Nat × Nat)) := btOfList 1 wd20AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Pairs : goodPairs wd20G wd20Pos wd20Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20BaseOk : ∀ x ∈ wd20Base, faithful wd20Pos wd20Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20WOk : btAll (fun x => faithful wd20Pos wd20Neg x ∧ x.1 < 2^128) wd20W := buildWiresBT_faithful wd20BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd20G = wd20G) wd20Autos := btAll_ofList (autos_of (by decide +kernel))
def wd20SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,5),some (subcubeFast 16 0,5),some (subcubeFast 8 0,5),some (subcubeFast 4 0,5)]
def wd20Slices : BT (Option (Nat × Nat)) := btOfList 2 wd20SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Slice0 : Slice wd20R wd20G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfffffff0fffffff0f0f00000f0f00000) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Slice1 : Slice wd20R wd20G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 108) (qGoal := 0xfffffffffff0fff0fff0fff000000000) (by decide +kernel) wg22
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Slice2 : Slice wd20R wd20G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 116) (qGoal := 0xfffffffffffff0f0f0f0f0f0f0f00000) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Slice3 : Slice wd20R wd20G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffffffffffff00ff00ff0000000000) (by decide +kernel) wg24
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd20R wd20G p.1 p.2) wd20Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd20R wd20G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd20Slice0) (forall_cons (fun _ h => by cases h; exact wd20Slice1) (forall_cons (fun _ h => by cases h; exact wd20Slice2) (forall_cons (fun _ h => by cases h; exact wd20Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd20Empty : BT (List (List Nat)) := BT.empty
lemma wd20EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd20G (6 - 1) xs.toFinset) wd20Empty := trivial
def wd20Block6_0Specs : List PoolSpec := [(3,[]),(0,[]),(2,[]),(1,[])]
def wd20Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd20W wd20R wd20Slices wd20Block6_0Specs
def wd20Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Block6_0Ok : checkNodesBT wd20W wd20G wd20Mask wd20Block6_0Pools wd20Autos wd20Empty 6 wd20Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Block6_0Mem : ∀ ns ∈ wd20Block6_0, Impossible wd20G 6 (nodeValsBT wd20W ns).toFinset := checkNodesBT_mem (by decide) wd20Pairs wd20WOk (buildPoolsBT_sound wd20SlicesOk) wd20AutosOk wd20EmptyOk wd20Block6_0Ok
def wd20Nodes6 : List NodeSpec := wd20Block6_0
def wd20Bucket6 : BT (List (List Nat)) := buildBucketsBT wd20W wd20Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd20G 6 xs.toFinset) wd20Bucket6 := buildBucketsBT_of_mem wd20Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd20Bound : Lower wd20R wd20G 7 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 3,32,40),(VAR 4,4,20),(VAR 5,4,36),(VAR 6,4,68)]) (by decide +kernel) wd20Bucket6Ok (by decide +kernel)
lemma wg25 : Lower (varsOf 124) 0xfffffffffffffff0fff0fff0f0f00000 7 := wd20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg26 : Lower (varsOf 121) 0xffffffaaffffaaaaffaaffaaffaaaa00 7 := carry_of (swaps := [(4, 5), (3, 6), (2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg28 : Lower (varsOf 30) 0xfcfccc00fcfccc00fcfccc00fcfccc00 4 := carry_of (swaps := [(4, 6), (2, 3), (3, 5), (1, 5)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg29 : Lower (varsOf 78) 0xfff0fff0fff0fff0cc00cc00cc00cc00 4 := carry_of (swaps := [(2, 3), (4, 5), (1, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg30 : Lower (varsOf 86) 0xfcfcf0f0fcfcf0f0fcfc0000fcfc0000 4 := carry_of (swaps := [(5, 6), (4, 5), (1, 3)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg31 : Lower (varsOf 90) 0xffccff00ffccff00cccccc00cccccc00 4 := carry_of (swaps := [(1, 2), (3, 6), (4, 5)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg32 : Lower (varsOf 92) 0xfff0fff0fff0fff0f0f00000f0f00000 4 := carry_of (swaps := [(4, 5)]) (by decide +kernel) wg13
def wd27R : List Nat := varsOf 94
def wd27G : Nat := 0xfffcfff0fffcfff0fcfccc00fcfccc00
def wd27Pos : List Nat := [10,10,14,14,18,18,20,20,22,26,28,28,68,68,70,70,72,72,74,76,82,82,84,88,88]
def wd27Neg : List Nat := [8,2,12,6,16,2,16,4,6,24,24,12,64,4,66,6,64,8,66,12,80,66,80,80,24]
def wd27Mask : Nat := fullMask 25
def wd27Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x34c33f,0x24c12a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x48fdcc,0x8a98c),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x18f0e0f,0x10a0e05),(0xffff0000ffff0000ffff0000ffff0000,0x1f00ff0,0x1d00650),(0xffffffffffffffff0000000000000000,0x1fff000,0xf55000)]
def wd27Steps : List (Nat × Nat × Nat) := [(1,0,1),(2,5,3),(1,0,2)]
def wd27W : BT Decor := buildWiresBT 3 wd27Base wd27Steps
def wd27AutoList : List (List (Nat × Nat)) := [[],[(1,2),(3,6)],[(1,3),(4,6)],[(1,4),(2,3)],[(1,6),(2,4)],[(2,6),(3,4)],[(1,2),(2,3),(3,4),(4,6)],[(1,3),(3,6),(2,6),(2,4)],[(1,4),(2,4),(2,6),(3,6)],[(1,6),(4,6),(3,4),(2,3)]]
def wd27Autos : BT (List (Nat × Nat)) := btOfList 4 wd27AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Pairs : goodPairs wd27G wd27Pos wd27Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27BaseOk : ∀ x ∈ wd27Base, faithful wd27Pos wd27Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27WOk : btAll (fun x => faithful wd27Pos wd27Neg x ∧ x.1 < 2^128) wd27W := buildWiresBT_faithful wd27BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd27G = wd27G) wd27Autos := btAll_ofList (autos_of (by decide +kernel))
def wd27SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,4),some (subcubeFast 16 0,4),some (subcubeFast 8 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def wd27Slices : BT (Option (Nat × Nat)) := btOfList 3 wd27SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Slice0 : Slice wd27R wd27G (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 30) (qGoal := 0xfcfccc00fcfccc00fcfccc00fcfccc00) (by decide +kernel) wg28
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Slice1 : Slice wd27R wd27G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 78) (qGoal := 0xfff0fff0fff0fff0cc00cc00cc00cc00) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Slice2 : Slice wd27R wd27G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 86) (qGoal := 0xfcfcf0f0fcfcf0f0fcfc0000fcfc0000) (by decide +kernel) wg30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Slice3 : Slice wd27R wd27G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffccff00ffccff00cccccc00cccccc00) (by decide +kernel) wg31
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Slice4 : Slice wd27R wd27G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfff0fff0fff0fff0f0f00000f0f00000) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd27R wd27G p.1 p.2) wd27Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd27R wd27G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd27Slice0) (forall_cons (fun _ h => by cases h; exact wd27Slice1) (forall_cons (fun _ h => by cases h; exact wd27Slice2) (forall_cons (fun _ h => by cases h; exact wd27Slice3) (forall_cons (fun _ h => by cases h; exact wd27Slice4) (fun _ h => (List.not_mem_nil h).elim))))))
def wd27Empty : BT (List (List Nat)) := BT.empty
lemma wd27EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd27G (4 - 1) xs.toFinset) wd27Empty := trivial
def wd27Block4_0Specs : List PoolSpec := []
def wd27Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd27W wd27R wd27Slices wd27Block4_0Specs
def wd27Block4_0 : List NodeSpec := [([6,0,1,2,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block4_0Ok : checkNodesBT wd27W wd27G wd27Mask wd27Block4_0Pools wd27Autos wd27Empty 4 wd27Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block4_0Mem : ∀ ns ∈ wd27Block4_0, Impossible wd27G 4 (nodeValsBT wd27W ns).toFinset := checkNodesBT_mem (by decide) wd27Pairs wd27WOk (buildPoolsBT_sound wd27SlicesOk) wd27AutosOk wd27EmptyOk wd27Block4_0Ok
def wd27Nodes4 : List NodeSpec := wd27Block4_0
def wd27Bucket4 : BT (List (List Nat)) := buildBucketsBT wd27W wd27Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd27G 4 xs.toFinset) wd27Bucket4 := buildBucketsBT_of_mem wd27Block4_0Mem
def wd27Block5_0Specs : List PoolSpec := [(1,[]),(3,[]),(4,[])]
def wd27Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd27W wd27R wd27Slices wd27Block5_0Specs
def wd27Block5_0 : List NodeSpec := [([5,0,1,2,3,4],[0,1],[0]),([7,0,1,2,3,4],[2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block5_0Ok : checkNodesBT wd27W wd27G wd27Mask wd27Block5_0Pools wd27Autos wd27Bucket4 5 wd27Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block5_0Mem : ∀ ns ∈ wd27Block5_0, Impossible wd27G 5 (nodeValsBT wd27W ns).toFinset := checkNodesBT_mem (by decide) wd27Pairs wd27WOk (buildPoolsBT_sound wd27SlicesOk) wd27AutosOk wd27Bucket4Ok wd27Block5_0Ok
def wd27Nodes5 : List NodeSpec := wd27Block5_0
def wd27Bucket5 : BT (List (List Nat)) := buildBucketsBT wd27W wd27Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd27G 5 xs.toFinset) wd27Bucket5 := buildBucketsBT_of_mem wd27Block5_0Mem
def wd27Block6_0Specs : List PoolSpec := [(3,[]),(4,[]),(2,[]),(1,[]),(0,[])]
def wd27Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd27W wd27R wd27Slices wd27Block6_0Specs
def wd27Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,3,4,5,1,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block6_0Ok : checkNodesBT wd27W wd27G wd27Mask wd27Block6_0Pools wd27Autos wd27Bucket5 6 wd27Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Block6_0Mem : ∀ ns ∈ wd27Block6_0, Impossible wd27G 6 (nodeValsBT wd27W ns).toFinset := checkNodesBT_mem (by decide) wd27Pairs wd27WOk (buildPoolsBT_sound wd27SlicesOk) wd27AutosOk wd27Bucket5Ok wd27Block6_0Ok
def wd27Nodes6 : List NodeSpec := wd27Block6_0
def wd27Bucket6 : BT (List (List Nat)) := buildBucketsBT wd27W wd27Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd27G 6 xs.toFinset) wd27Bucket6 := buildBucketsBT_of_mem wd27Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd27Bound : Lower wd27R wd27G 7 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,2,18),(VAR 6,4,68)]) (by decide +kernel) wd27Bucket6Ok (by decide +kernel)
lemma wg33 : Lower (varsOf 94) 0xfffcfff0fffcfff0fcfccc00fcfccc00 7 := wd27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg34 : Lower (varsOf 124) 0xfffffff0fffff0f0fff0fff0ff000000 7 := carry_of (swaps := [(4, 5), (4, 6), (3, 6), (2, 3), (1, 2)]) (by decide +kernel) wg33
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg35 : Lower (varsOf 109) 0xfffafffafffafffafafafafaaa00aa00 6 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg36 : Lower (varsOf 117) 0xfffffafafffffafafafafafaaaaa0000 6 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg35
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg37 : Lower (varsOf 79) 0xfffefffefffefffefefcfefcfefcfefc 6 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg38 : Lower (varsOf 121) 0xffffffffffffffffffffffffffaaaa00 6 := carry_of (swaps := [(4, 6), (2, 6), (2, 5), (1, 5)]) (by decide +kernel) wg37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg39 : Lower (varsOf 45) 0xfffafffaaa00aa00fffafffaaa00aa00 5 := carry_of (swaps := [(3, 6), (4, 6), (2, 4), (2, 5), (0, 5)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg40 : Lower (varsOf 85) 0xfffffafafffffafaaaaa0000aaaa0000 5 := carry_of (swaps := [(2, 3), (2, 5), (4, 5), (4, 6), (0, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg41 : Lower (varsOf 105) 0xffaaffaaaaaaaaaaffaaffaaaa00aa00 5 := carry_of (swaps := [(5, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg42 : Lower (varsOf 113) 0xffffaaaaffffaaaaaaaaaaaaaaaa0000 5 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg43 : Lower (varsOf 57) 0xffffffffffaaaa00ffffffffffaaaa00 5 := carry_of (swaps := [(4, 6), (5, 6), (2, 5)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg44 : Lower (varsOf 89) 0xffffffffffffffffffaaaa00ffaaaa00 5 := carry_of (swaps := [(4, 6), (2, 6)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg45 : Lower (varsOf 77) 0xfafafafafafafafaaa00aa00aa00aa00 4 := carry_of (swaps := [(2, 3), (3, 5), (4, 5), (1, 4), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg46 : Lower (varsOf 53) 0xfafafafaaaaa0000fafafafaaaaa0000 4 := carry_of (swaps := [(5, 6), (4, 6), (2, 3), (1, 3), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg47 : Lower (varsOf 60) 0xfff0fff0ff000000fff0fff0ff000000 4 := carry_of (swaps := [(5, 6), (4, 6), (2, 3)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg48 : Lower (varsOf 92) 0xfffff0f0fffff0f0ff000000ff000000 4 := carry_of (swaps := [(3, 5), (4, 5), (2, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg49 : Lower (varsOf 108) 0xfff0fff0f0f0f0f0fff0fff000000000 4 := carry_of (swaps := [(5, 6)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg50 : Lower (varsOf 116) 0xfffff0f0fffff0f0f0f0f0f000000000 4 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg51 : Lower (varsOf 120) 0xffffff00ffff0000ff00ff00ff000000 4 := carry_of (swaps := [(4, 6), (3, 6), (2, 3)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg52 : Lower (varsOf 25) 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00 4 := carry_of (swaps := [(5, 6), (4, 5)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg53 : Lower (varsOf 41) 0xffaaffaaaa00aa00ffaaffaaaa00aa00 4 := carry_of (swaps := [(5, 6)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg54 : Lower (varsOf 81) 0xffffaaaaffffaaaaaaaa0000aaaa0000 4 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg5
def wd2R : List Nat := varsOf 125
def wd2G : Nat := 0xfffffffafffffafafffafffaffaaaa00
def wd2Pos : List Nat := [9,9,13,13,17,17,21,21,24,24,28,28,33,33,36,36,37,40,40,44,49,52,52,56,65,65,68,68,69,73,76,76,80,80,84,88,97,100,104,104,112,112]
def wd2Neg : List Nat := [8,1,12,5,16,1,20,5,16,8,20,12,32,1,32,4,5,32,8,12,48,48,20,48,64,1,64,4,5,72,72,12,64,16,20,72,96,96,96,72,96,48]
def wd2Mask : Nat := fullMask 42
def wd2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x10331130ff,0x120120aa),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x24dc69cccc,0x498498ccc),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc8e08e0f0f,0x88e00c0a05),(0xffff0000ffff0000ffff0000ffff0000,0x30f00f00ff0,0x20600f00550),(0xffffffff00000000ffffffff00000000,0x3f000fff000,0x37000b25000),(0xffffffffffffffff0000000000000000,0x3ffff000000,0x1f965000000)]
def wd2Steps : List (Nat × Nat × Nat) := [(1,0,1),(0,6,2),(1,7,3),(2,6,2),(1,9,3),(1,0,4),(1,11,2),(1,11,3),(2,13,2),(3,11,3),(1,15,4),(1,2,3),(2,17,11),(1,17,4),(1,3,4),(3,2,3),(1,21,4),(1,2,4),(2,20,2),(0,2,3),(3,25,6),(1,25,0),(2,17,27),(1,25,4),(2,17,25),(2,17,0),(1,31,4),(1,2,5),(2,2,5),(2,19,0),(2,17,4),(2,2,3),(1,37,5),(2,2,4),(1,39,3),(2,40,0),(2,33,3),(3,34,6),(1,34,3),(2,44,0),(3,0,1),(1,0,2),(1,47,1),(2,48,4),(1,47,3),(1,50,4),(2,50,4),(2,47,3),(1,53,4),(1,53,5),(1,1,3),(3,1,3),(3,47,3),(1,58,0),(2,12,3),(1,12,5),(2,61,3),(2,12,5),(2,47,4),(1,64,3),(1,64,5),(2,66,3),(1,4,5),(1,47,5),(0,69,3),(2,69,3),(2,69,4),(1,0,3),(1,3,5),(2,47,5),(1,75,3),(1,75,4),(2,11,3),(1,23,5),(1,57,47),(1,57,0),(1,57,2),(1,57,4),(1,1,5),(1,17,5),(2,17,5),(2,3,4),(1,87,0),(1,39,5),(2,33,4),(1,87,47),(1,87,1),(1,87,2),(2,3,5),(1,94,47),(1,94,0),(1,94,2),(2,68,1),(3,0,2),(1,99,3),(1,100,5),(2,100,5),(1,99,5),(1,94,99),(2,11,2),(1,105,3),(1,105,5),(1,78,2),(1,78,5),(1,11,5),(2,110,2),(2,11,5),(1,112,2),(1,112,3),(1,21,11),(1,20,5),(2,20,5),(1,94,11),(2,118,2),(1,94,4),(1,1,2),(3,1,2),(1,122,0),(1,122,3),(2,124,0),(1,122,5),(1,1,4),(1,27,1),(1,25,1),(1,30,0),(2,50,25),(1,17,1),(2,17,1),(1,19,5),(2,134,0),(2,19,5),(1,36,0),(1,36,5),(2,36,5),(2,33,0),(1,34,0),(1,37,0),(2,79,0),(2,79,3),(2,20,0),(1,94,23),(1,39,0),(2,40,5),(1,94,39),(1,140,3),(1,140,4),(1,42,0),(1,42,4),(1,90,0),(1,90,3),(1,34,1),(1,98,0)]
def wd2W : BT Decor := buildWiresBT 8 wd2Base wd2Steps
def wd2AutoList : List (List (Nat × Nat)) := [[],[(3,4),(5,6)]]
def wd2Autos : BT (List (Nat × Nat)) := btOfList 1 wd2AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Pairs : goodPairs wd2G wd2Pos wd2Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2BaseOk : ∀ x ∈ wd2Base, faithful wd2Pos wd2Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2WOk : btAll (fun x => faithful wd2Pos wd2Neg x ∧ x.1 < 2^128) wd2W := buildWiresBT_faithful wd2BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd2G = wd2G) wd2Autos := btAll_ofList (autos_of (by decide +kernel))
def wd2SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7),some (subcubeFast 8 0,6),some (subcubeFast 0 4,6),some (subcubeFast 80 0,5),some (subcubeFast 40 0,5),some (subcubeFast 20 0,5),some (subcubeFast 12 0,5),some (subcubeFast 64 4,5),some (subcubeFast 32 4,5),some (subcubeFast 48 0,4),some (subcubeFast 72 0,4),some (subcubeFast 65 0,4),some (subcubeFast 33 0,4),some (subcubeFast 17 0,4),some (subcubeFast 9 0,4),some (subcubeFast 5 0,4),some (subcubeFast 100 0,4),some (subcubeFast 84 0,4),some (subcubeFast 44 0,4),some (subcubeFast 96 4,4)]
def wd2Slices : BT (Option (Nat × Nat)) := btOfList 5 wd2SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice0 : Slice wd2R wd2G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 61) (qGoal := 0xfffafffaffaaaa00fffafffaffaaaa00) (by decide +kernel) wg18
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice1 : Slice wd2R wd2G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 93) (qGoal := 0xfffffafafffffafaffaaaa00ffaaaa00) (by decide +kernel) wg19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice2 : Slice wd2R wd2G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffaaffffaaaaffaaffaaffaaaa00) (by decide +kernel) wg26
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice3 : Slice wd2R wd2G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffff0fffff0f0fff0fff0ff000000) (by decide +kernel) wg34
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice4 : Slice wd2R wd2G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 117) (qGoal := 0xfffffafafffffafafafafafaaaaa0000) (by decide +kernel) wg36
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice5 : Slice wd2R wd2G (subcubeFast 0 4) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffffffffffffffaaaa00) (by decide +kernel) wg38
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice6 : Slice wd2R wd2G (subcubeFast 80 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 45) (qGoal := 0xfffafffaaa00aa00fffafffaaa00aa00) (by decide +kernel) wg39
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice7 : Slice wd2R wd2G (subcubeFast 40 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 85) (qGoal := 0xfffffafafffffafaaaaa0000aaaa0000) (by decide +kernel) wg40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice8 : Slice wd2R wd2G (subcubeFast 20 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 105) (qGoal := 0xffaaffaaaaaaaaaaffaaffaaaa00aa00) (by decide +kernel) wg41
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice9 : Slice wd2R wd2G (subcubeFast 12 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffaaaaffffaaaaaaaaaaaaaaaa0000) (by decide +kernel) wg42
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice10 : Slice wd2R wd2G (subcubeFast 64 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffffffffffaaaa00ffffffffffaaaa00) (by decide +kernel) wg43
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice11 : Slice wd2R wd2G (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 89) (qGoal := 0xffffffffffffffffffaaaa00ffaaaa00) (by decide +kernel) wg44
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice12 : Slice wd2R wd2G (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 77) (qGoal := 0xfafafafafafafafaaa00aa00aa00aa00) (by decide +kernel) wg45
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice13 : Slice wd2R wd2G (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfafafafaaaaa0000fafafafaaaaa0000) (by decide +kernel) wg46
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice14 : Slice wd2R wd2G (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfff0fff0ff000000fff0fff0ff000000) (by decide +kernel) wg47
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice15 : Slice wd2R wd2G (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfffff0f0fffff0f0ff000000ff000000) (by decide +kernel) wg48
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice16 : Slice wd2R wd2G (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 108) (qGoal := 0xfff0fff0f0f0f0f0fff0fff000000000) (by decide +kernel) wg49
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice17 : Slice wd2R wd2G (subcubeFast 9 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 116) (qGoal := 0xfffff0f0fffff0f0f0f0f0f000000000) (by decide +kernel) wg50
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice18 : Slice wd2R wd2G (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffff00ffff0000ff00ff00ff000000) (by decide +kernel) wg51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice19 : Slice wd2R wd2G (subcubeFast 100 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 25) (qGoal := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00) (by decide +kernel) wg52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice20 : Slice wd2R wd2G (subcubeFast 84 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 41) (qGoal := 0xffaaffaaaa00aa00ffaaffaaaa00aa00) (by decide +kernel) wg53
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice21 : Slice wd2R wd2G (subcubeFast 44 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 81) (qGoal := 0xffffaaaaffffaaaaaaaa0000aaaa0000) (by decide +kernel) wg54
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice22 : Slice wd2R wd2G (subcubeFast 96 4) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 25) (qGoal := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00) (by decide +kernel) wg52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd2R wd2G p.1 p.2) wd2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd2R wd2G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd2Slice0) (forall_cons (fun _ h => by cases h; exact wd2Slice1) (forall_cons (fun _ h => by cases h; exact wd2Slice2) (forall_cons (fun _ h => by cases h; exact wd2Slice3) (forall_cons (fun _ h => by cases h; exact wd2Slice4) (forall_cons (fun _ h => by cases h; exact wd2Slice5) (forall_cons (fun _ h => by cases h; exact wd2Slice6) (forall_cons (fun _ h => by cases h; exact wd2Slice7) (forall_cons (fun _ h => by cases h; exact wd2Slice8) (forall_cons (fun _ h => by cases h; exact wd2Slice9) (forall_cons (fun _ h => by cases h; exact wd2Slice10) (forall_cons (fun _ h => by cases h; exact wd2Slice11) (forall_cons (fun _ h => by cases h; exact wd2Slice12) (forall_cons (fun _ h => by cases h; exact wd2Slice13) (forall_cons (fun _ h => by cases h; exact wd2Slice14) (forall_cons (fun _ h => by cases h; exact wd2Slice15) (forall_cons (fun _ h => by cases h; exact wd2Slice16) (forall_cons (fun _ h => by cases h; exact wd2Slice17) (forall_cons (fun _ h => by cases h; exact wd2Slice18) (forall_cons (fun _ h => by cases h; exact wd2Slice19) (forall_cons (fun _ h => by cases h; exact wd2Slice20) (forall_cons (fun _ h => by cases h; exact wd2Slice21) (forall_cons (fun _ h => by cases h; exact wd2Slice22) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))
def wd2Empty : BT (List (List Nat)) := BT.empty
lemma wd2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G (4 - 1) xs.toFinset) wd2Empty := trivial
def wd2Block4_0Specs : List PoolSpec := []
def wd2Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd2W wd2R wd2Slices wd2Block4_0Specs
def wd2Block4_0 : List NodeSpec := [([28,17,6,4,5],[],[]),([28,30,6,4,5],[],[]),([31,30,6,4,5],[],[]),([28,17,128,4,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block4_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block4_0Pools wd2Autos wd2Empty 4 wd2Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block4_0Mem : ∀ ns ∈ wd2Block4_0, Impossible wd2G 4 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2EmptyOk wd2Block4_0Ok
def wd2Nodes4 : List NodeSpec := wd2Block4_0
def wd2Bucket4 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 4 xs.toFinset) wd2Bucket4 := buildBucketsBT_of_mem wd2Block4_0Mem
def wd2Block5_0Specs : List PoolSpec := [(3,[]),(15,[]),(16,[]),(8,[]),(7,[(1,0,1)]),(6,[(1,0,1)]),(17,[])]
def wd2Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd2W wd2R wd2Slices wd2Block5_0Specs
def wd2Block5_0 : List NodeSpec := [([14,11,6,3,4,5],[],[]),([16,11,6,2,3,5],[],[]),([18,6,2,3,4,5],[],[]),([19,11,6,2,3,5],[0],[]),([20,17,11,6,2,5],[1],[]),([22,11,6,2,3,5],[],[]),([20,21,11,6,2,5],[],[]),([24,11,6,2,3,5],[],[]),([17,27,6,4,5],[2],[0]),([30,6,0,4,5],[2,3,4,5],[0]),([30,17,6,0,4,5],[2],[0]),([31,17,25,6,4,5],[],[0]),([32,6,2,3,4,5],[],[]),([33,31,6,3,4,5],[],[]),([34,31,6,3,4,5],[],[]),([35,6,2,3,4,5],[],[]),([41,6,2,3,4,5],[],[]),([45,6,2,3,4,5],[],[]),([14,0,1,3,4,5],[],[]),([62,0,1,2,4,5],[],[]),([67,0,1,2,4,5],[],[]),([17,73,69,1,4,5],[3],[]),([74,73,69,1,2,4],[3],[]),([17,73,75,1,4,5],[],[]),([19,73,47,1,4,5],[0],[]),([36,73,47,1,4,5],[],[]),([20,23,73,47,1,5],[6,2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block5_0Pools wd2Autos wd2Bucket4 5 wd2Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_0Mem : ∀ ns ∈ wd2Block5_0, Impossible wd2G 5 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket4Ok wd2Block5_0Ok
def wd2Block5_1Specs : List PoolSpec := [(3,[]),(17,[]),(15,[]),(13,[]),(16,[]),(21,[]),(20,[]),(19,[]),(12,[])]
def wd2Block5_1Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block5_1Specs
def wd2Block5_1 : List NodeSpec := [([40,73,47,1,4,5],[0],[]),([44,73,47,1,4,5],[],[]),([23,78,47,1,3,5],[],[]),([19,11,47,1,3,5],[0],[]),([20,17,11,47,1,5],[1,2],[]),([79,11,47,1,3,5],[0,3],[]),([68,33,11,47,1,3],[3,1],[]),([88,17,47,1,4,5],[],[]),([21,106,0,1,4,5],[],[]),([22,105,0,1,3,5],[],[]),([20,21,105,0,1,5],[],[]),([119,0,1,3,4,5],[],[]),([17,128,27,4,5],[4,5,6],[0]),([50,17,27,1,4,5],[4],[]),([28,17,27,1,4,5],[4],[0]),([28,17,0,1,4,5],[4],[0]),([31,17,27,1,4,5],[],[]),([130,30,0,1,4,5],[4],[]),([28,30,0,1,4,5],[4],[0]),([130,17,0,1,4,5],[4],[]),([50,30,0,1,4,5],[],[]),([31,30,0,1,4,5],[],[0]),([131,17,0,1,4,5],[4],[]),([135,1,2,3,4,5],[],[]),([68,20,33,17,0,1],[7,6,8],[]),([68,149,0,1,2,3],[],[]),([24,42,0,1,4,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block5_1Pools wd2Autos wd2Bucket4 5 wd2Block5_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_1Mem : ∀ ns ∈ wd2Block5_1, Impossible wd2G 5 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket4Ok wd2Block5_1Ok
def wd2Nodes5 : List NodeSpec := wd2Block5_0 ++ wd2Block5_1
def wd2Bucket5 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 5 xs.toFinset) wd2Bucket5 := buildBucketsBT_of_mem (forall_append wd2Block5_0Mem wd2Block5_1Mem)
def wd2Block6_0Specs : List PoolSpec := [(3,[]),(8,[]),(17,[]),(7,[(1,0,1)]),(16,[]),(15,[]),(11,[]),(2,[(1,0,4)]),(22,[]),(6,[(1,0,1)]),(2,[]),(10,[]),(21,[]),(0,[(1,0,2),(2,47,3)])]
def wd2Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_0Specs
def wd2Block6_0 : List NodeSpec := [([8,6,0,2,3,4,5],[0,1],[]),([10,6,0,2,3,4,5],[],[]),([12,11,6,2,3,4,5],[2,3],[]),([13,11,6,2,3,4,5],[3,4,5],[0]),([15,11,6,2,3,4,5],[6,7,5],[0]),([17,11,6,2,3,4,5],[5,3],[0]),([21,11,6,2,3,4,5],[3],[0]),([23,11,6,2,3,5],[3,8,5],[0]),([20,11,6,2,3,5],[8,5],[0]),([26,0,2,3,4,5],[1,3,9],[]),([27,6,2,3,4,5],[1,3,9],[0]),([29,6,0,2,3,5],[3,1,9],[]),([17,25,6,0,4,5],[4,1,3,9],[0]),([31,6,2,3,4,5],[10],[0,1]),([31,17,6,2,3,4,5],[0],[0]),([19,6,0,2,3,4,5],[0],[0]),([36,6,0,2,3,4,5],[0],[0]),([33,17,6,0,3,4,5],[1,11],[0,1]),([34,17,6,0,3,4,5],[],[0]),([38,6,0,2,3,4,5],[],[1]),([21,37,6,0,4,5],[2,1,3,9],[0]),([33,37,6,0,3,4,5],[11],[1]),([20,23,6,0,2,3,5],[1,2],[]),([40,6,0,2,3,4,5],[0],[0]),([42,6,0,2,3,4,5],[],[1]),([43,0,2,3,4,5],[2,8],[]),([44,6,0,2,3,4,5],[0],[0]),([10,0,1,2,3,4,5],[],[]),([31,6,1,2,3,4,5],[10],[]),([49,47,0,1,2,3,5],[12],[]),([31,50,1,2,3,4,5],[4,2],[]),([51,0,1,2,3,4,5],[],[0]),([52,0,1,2,3,4,5],[],[]),([33,50,0,1,3,4,5],[11],[]),([34,50,0,1,3,4,5],[],[]),([31,47,1,2,3,4,5],[2],[]),([54,0,1,2,3,4,5],[],[]),([55,0,1,2,3,4,5],[13],[1]),([56,53,0,1,2,4,5],[10],[]),([57,53,0,1,2,4,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_0Pools wd2Autos wd2Bucket5 6 wd2Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_0Mem : ∀ ns ∈ wd2Block6_0, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_0Ok
def wd2Block6_1Specs : List PoolSpec := [(0,[(1,0,2),(2,47,3)]),(3,[]),(8,[]),(5,[]),(10,[]),(21,[]),(3,[(1,47,5),(2,69,3)]),(11,[]),(20,[]),(16,[]),(4,[]),(3,[(1,2,3)]),(13,[]),(15,[]),(19,[]),(17,[]),(2,[])]
def wd2Block6_1Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block6_1Specs
def wd2Block6_1 : List NodeSpec := [([33,53,0,1,3,4,5],[0],[]),([59,47,1,2,3,4,5],[1,2],[]),([60,0,1,2,3,4,5],[],[]),([61,0,1,2,3,4,5],[2,3],[0]),([63,0,1,2,3,4,5],[],[]),([20,12,0,1,2,3,5],[2],[]),([65,0,1,2,3,4,5],[],[]),([66,0,1,2,3,4,5],[2],[0]),([68,64,0,1,2,3,5],[4,5],[]),([70,69,0,1,2,4,5],[],[1]),([71,0,1,2,4,5],[6],[]),([71,69,0,1,2,4,5],[2],[]),([71,0,1,2,3,4,5],[],[]),([72,0,1,2,3,4,5],[],[]),([73,69,1,2,3,4,5],[2],[0]),([17,69,0,1,3,4,5],[2],[0]),([37,69,0,1,3,4,5],[2],[]),([74,69,0,1,2,3,4],[2],[0]),([68,69,0,1,2,3,4],[7,8],[]),([70,47,0,1,2,4,5],[9],[]),([71,47,0,1,2,4,5],[6],[]),([76,0,1,2,3,4,5],[],[]),([77,0,1,2,3,4,5],[10],[]),([73,75,1,2,3,4,5],[2],[0]),([17,75,0,1,3,4,5],[],[0]),([17,73,47,1,4,5],[1,10,2],[0,1]),([17,73,47,1,2,4,5],[10,1],[]),([37,73,47,1,3,4,5],[11,2],[]),([23,73,47,1,3,4,5],[9],[0,1]),([39,73,47,1,3,4,5],[10],[0]),([33,73,47,1,3,4,5],[12],[1]),([34,73,47,1,3,4,5],[],[0]),([78,47,1,2,3,4,5],[10],[0]),([17,11,47,1,3,4,5],[13],[0,1]),([23,11,47,1,3,5],[5,1],[0,1]),([33,11,47,1,3,4,5],[12,14],[0]),([20,11,47,1,2,3,5],[15],[0]),([68,11,47,1,2,3,5],[12,15],[0]),([80,0,1,2,3,4,5],[16],[]),([81,47,1,2,3,4,5],[10,2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_1Pools wd2Autos wd2Bucket5 6 wd2Block6_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_1Mem : ∀ ns ∈ wd2Block6_1, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_1Ok
def wd2Block6_2Specs : List PoolSpec := [(3,[]),(8,[]),(16,[]),(4,[]),(17,[]),(19,[]),(3,[(1,47,5),(2,69,3)]),(9,[]),(21,[]),(10,[]),(2,[]),(5,[])]
def wd2Block6_2Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_2Specs
def wd2Block6_2 : List NodeSpec := [([82,47,0,1,3,4,5],[0,1],[]),([83,47,0,1,2,3,5],[2],[]),([31,17,47,1,3,4,5],[0,3],[]),([19,47,0,1,3,4,5],[0],[0]),([36,47,0,1,3,4,5],[0],[0]),([85,47,0,1,3,4,5],[0],[1]),([86,47,0,1,3,4,5],[],[1]),([20,17,47,0,1,4,5],[4],[0,1]),([87,17,47,0,1,4,5],[],[0]),([38,47,0,1,3,4,5],[0],[]),([79,47,0,1,3,4,5],[0,5],[0]),([20,23,47,0,1,3,5],[4],[0,1]),([40,47,0,1,3,4,5],[0],[0]),([89,47,0,1,3,4,5],[0],[]),([68,39,47,0,1,3,5],[],[]),([42,47,0,1,3,4,5],[6],[]),([90,47,0,1,3,4,5],[0],[]),([74,33,47,0,1,3,4],[4],[1]),([68,33,47,0,1,3,4],[5,7],[0]),([44,47,0,1,3,4,5],[],[0]),([91,0,1,2,3,4,5],[],[]),([88,47,1,2,3,4,5],[3],[0]),([92,47,0,2,3,4,5],[2],[]),([93,47,0,1,3,4,5],[0],[1]),([95,0,1,2,3,4,5],[],[]),([96,47,1,2,3,4,5],[3],[]),([97,47,0,1,3,4,5],[0],[1]),([98,47,0,2,3,4,5],[8],[]),([101,0,1,2,3,4,5],[],[]),([102,0,1,2,3,4,5],[],[]),([33,100,0,1,3,4,5],[9],[]),([17,103,0,1,3,4,5],[1],[]),([74,103,0,1,2,3,4],[1],[]),([85,99,0,1,3,4,5],[],[]),([86,99,0,1,3,4,5],[],[]),([74,33,99,0,1,3,4],[3],[]),([104,0,1,2,3,4,5],[],[]),([97,99,0,1,3,4,5],[],[]),([106,0,1,2,3,4,5],[],[0]),([107,0,1,2,3,4,5],[10,11],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_2Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_2Pools wd2Autos wd2Bucket5 6 wd2Block6_2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_2Mem : ∀ ns ∈ wd2Block6_2, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_2Ok
def wd2Block6_3Specs : List PoolSpec := [(10,[]),(8,[]),(1,[(1,11,3),(2,13,2)]),(3,[]),(9,[]),(22,[]),(15,[]),(13,[]),(3,[(1,3,4),(2,20,2)]),(4,[]),(21,[]),(20,[]),(16,[]),(0,[])]
def wd2Block6_3Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_3Specs
def wd2Block6_3 : List NodeSpec := [([21,105,0,1,3,4,5],[],[0]),([33,105,0,1,3,4,5],[0],[]),([20,105,0,1,2,3,5],[1],[0]),([14,11,0,1,3,4,5],[2],[0]),([108,0,1,2,3,4,5],[],[]),([109,0,1,2,3,4,5],[],[]),([23,78,0,1,2,3,5],[],[0]),([68,78,0,1,2,3,5],[0],[]),([16,11,0,1,2,3,5],[3,1],[0]),([111,0,1,2,3,4,5],[],[]),([33,110,0,1,2,3,4],[4,5],[]),([113,0,1,2,3,4,5],[0],[]),([114,0,1,2,3,4,5],[],[]),([20,112,0,1,2,3,5],[1,5],[]),([18,0,1,2,3,4,5],[],[0]),([19,11,0,1,2,3,5],[3],[0]),([20,17,11,0,1,2,5],[6],[0]),([115,0,1,2,3,4,5],[],[0]),([22,11,0,1,2,3,5],[3],[0]),([20,21,11,0,1,2,5],[1],[0]),([79,11,0,1,2,3,5],[3,7,5],[0]),([68,33,11,0,1,2,3],[7,5],[0]),([24,11,0,1,2,3,5],[8],[0]),([116,11,0,1,2,3,5],[3,5],[]),([117,11,0,1,2,3,5],[5],[]),([118,0,1,2,3,4,5],[9],[0]),([120,11,0,1,2,3,5],[3,5],[]),([68,94,11,0,1,2,3],[5,6],[]),([125,0,1,2,3,4,5],[],[]),([128,27,2,3,4,5],[10,11],[0]),([17,27,1,4,5],[10,11,12],[0]),([17,27,0,1,4,5],[12,10,11],[0]),([30,0,1,4,5],[10,11,12],[0]),([30,17,0,1,4,5],[10,11,12],[0]),([50,17,25,0,1,4,5],[12],[0]),([31,17,25,0,1,4,5],[12],[0]),([32,0,1,2,3,4,5],[],[0]),([33,31,0,1,3,4,5],[13],[0]),([34,31,0,1,3,4,5],[],[0]),([35,0,1,2,3,4,5],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_3Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_3Pools wd2Autos wd2Bucket5 6 wd2Block6_3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_3Mem : ∀ ns ∈ wd2Block6_3, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_3Ok
def wd2Block6_4Specs : List PoolSpec := [(12,[]),(21,[]),(3,[]),(2,[]),(5,[]),(1,[]),(0,[]),(8,[]),(19,[]),(9,[]),(20,[]),(13,[]),(4,[]),(0,[(1,0,2),(2,47,3)]),(3,[(1,47,5),(2,69,3)])]
def wd2Block6_4Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_4Specs
def wd2Block6_4 : List NodeSpec := [([36,19,0,1,2,3,5],[0,1],[]),([134,0,1,2,3,4,5],[2,3,4],[0]),([136,0,1,2,3,4,5],[],[]),([137,0,1,2,3,4,5],[],[]),([138,0,1,2,3,4,5],[5],[]),([139,0,1,2,3,4,5],[4,3],[]),([20,36,0,1,2,3,5],[0],[]),([68,36,0,1,2,3,5],[6],[]),([20,36,17,0,1,2,5],[5],[]),([140,17,0,1,3,4,5],[7],[]),([20,33,17,0,1,4,5],[8,0],[0]),([68,33,17,0,1,3,4],[8,9,0],[0]),([141,17,0,1,3,4,5],[],[1]),([98,17,0,2,3,4,5],[10],[]),([33,142,0,1,3,4,5],[6],[]),([143,0,1,2,3,4,5],[3,4],[]),([144,0,1,2,3,4,5],[],[]),([20,79,0,1,2,3,5],[7,11],[]),([145,23,0,1,2,3,5],[12],[]),([146,0,1,2,3,4,5],[],[]),([120,23,0,1,2,3,5],[12],[]),([68,147,0,1,2,3,5],[6],[]),([41,0,1,2,3,4,5],[],[0]),([148,0,1,2,3,4,5],[],[]),([68,40,0,1,2,3,5],[6],[]),([149,0,1,2,3,4,5],[],[0]),([68,94,39,0,1,2,3],[],[0]),([71,33,0,1,2,4,5],[13],[]),([150,0,1,2,3,4,5],[],[]),([151,0,1,2,3,4,5],[3,4],[]),([68,140,0,1,2,3,4],[5],[]),([152,0,1,2,3,4,5],[14],[1]),([153,0,1,2,3,4,5],[3,4],[]),([20,42,0,1,2,4,5],[5],[0]),([154,0,1,2,3,4,5],[],[]),([155,0,1,2,3,4,5],[6],[]),([68,20,33,0,1,2,3],[10,11],[0]),([45,0,1,2,3,4,5],[],[0]),([157,0,2,3,4,5],[4],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_4Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_4Pools wd2Autos wd2Bucket5 6 wd2Block6_4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_4Mem : ∀ ns ∈ wd2Block6_4, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_4Ok
def wd2Nodes6 : List NodeSpec := wd2Block6_0 ++ wd2Block6_1 ++ wd2Block6_2 ++ wd2Block6_3 ++ wd2Block6_4
def wd2Bucket6 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 6 xs.toFinset) wd2Bucket6 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append wd2Block6_0Mem wd2Block6_1Mem) wd2Block6_2Mem) wd2Block6_3Mem) wd2Block6_4Mem)
def wd2Block7_0Specs : List PoolSpec := [(7,[(1,0,1)]),(10,[]),(3,[(0,6,2)]),(8,[]),(18,[]),(11,[]),(22,[]),(15,[]),(3,[]),(16,[]),(6,[(1,0,1)]),(3,[(1,2,3)]),(17,[]),(3,[(1,2,4)]),(3,[(1,2,5)]),(5,[]),(21,[]),(20,[]),(2,[]),(0,[(1,0,2),(2,47,3)]),(0,[(1,0,2)]),(14,[]),(13,[]),(4,[]),(9,[]),(19,[])]
def wd2Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block7_0Specs
def wd2Block7_0 : List NodeSpec := [([7,6,0,2,3,4,5],[0,1,2,3],[0]),([9,6,0,2,3,4,5],[4,5,1,3],[0]),([11,6,2,3,4,5],[6,0,7,8],[0]),([25,6,0,2,3,4,5],[9,0,1,10,3,4,8,5],[0,1]),([17,6,0,2,3,4,5],[11,3,12,5,4,1],[0,1]),([37,6,0,2,3,4,5],[12,0,1,3,4,11],[0,1]),([23,6,0,2,3,4,5],[6,13,0,3],[0]),([39,6,0,2,3,4,5],[6,12,3],[0]),([33,6,0,2,3,4,5],[6,14,3,12],[0,1]),([34,6,0,2,3,4,5],[12,6,3],[0]),([9,0,1,2,3,4,5],[4,5,1,3],[0]),([17,6,0,1,2,3,4,5],[4,15,3],[0]),([17,46,0,2,3,4,5],[16,11,17],[]),([33,46,0,2,3,4,5],[17,16,14],[]),([48,47,0,1,2,3,4,5],[16,4,15],[0]),([50,0,1,2,3,4,5],[5,11,18,9,12,1],[0,1]),([50,47,0,1,2,3,4,5],[9,12,11],[0]),([53,0,1,2,3,4,5],[12,19,5,18,11],[0]),([58,47,0,1,2,3,4,5],[11,12,9],[0]),([12,0,1,2,3,4,5],[16,3,1,7,12,13],[0]),([12,47,0,1,2,3,4,5],[16,7,12],[]),([64,0,1,2,3,4,5],[12,16,3,1],[0]),([69,0,1,2,3,4,5],[3,5,14,20,21,22,12],[0,1]),([69,47,0,1,2,3,4,5],[22,12,21,14],[0]),([75,0,1,2,3,4,5],[12,3,5,20],[0]),([73,47,1,2,3,4,5],[9,12,23,3],[0,1]),([11,47,1,2,3,4,5],[16,7,12],[0,1]),([56,47,0,1,2,3,4,5],[3,15,24],[0]),([57,47,0,1,2,3,4,5],[12,16,3],[0]),([84,47,0,1,2,3,4,5],[12,24,15,25],[]),([17,47,0,1,3,4,5],[11,3,12,23],[0,1]),([17,47,0,1,2,3,4,5],[12,11,3,23],[0]),([37,47,0,1,3,4,5],[12,16,9,11],[0]),([21,47,0,1,2,3,4,5],[12,11,3,23],[0,1]),([23,47,0,1,3,4,5],[16,13,12],[0]),([39,47,0,1,3,4,5],[16,12],[0]),([33,47,0,1,3,4,5],[14,20,24,1,25,22,12],[0]),([33,47,0,1,2,3,4,5],[22,12,20],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_0Pools wd2Autos wd2Bucket6 7 wd2Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_0Mem : ∀ ns ∈ wd2Block7_0, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_0Ok
def wd2Block7_1Specs : List PoolSpec := [(17,[]),(21,[]),(0,[(1,0,2)]),(12,[]),(16,[]),(20,[]),(3,[(1,3,5)]),(19,[]),(3,[(1,2,3)]),(10,[]),(3,[(1,2,5)]),(13,[]),(8,[]),(15,[]),(1,[(1,11,3)]),(2,[]),(4,[]),(11,[]),(22,[]),(14,[]),(3,[(1,2,4)]),(3,[(1,3,4)]),(3,[(1,4,5)]),(3,[]),(9,[]),(5,[]),(1,[]),(0,[])]
def wd2Block7_1Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block7_1Specs
def wd2Block7_1 : List NodeSpec := [([34,47,0,1,3,4,5],[0,1,2],[0]),([20,47,0,1,2,3,4,5],[0,3,1],[0,1]),([87,47,0,1,2,3,4,5],[0,4,1],[0,1]),([74,47,0,1,2,3,4,5],[0,5,6,2],[0,1]),([94,47,0,1,2,3,4,5],[0,4,2],[0,1]),([68,47,0,1,2,3,4,5],[1,7,0],[0]),([100,0,1,2,3,4,5],[1,8,9],[0]),([103,0,1,2,3,4,5],[1,10,11,12],[0]),([17,99,0,1,3,4,5],[1,8,4],[0]),([33,99,0,1,3,4,5],[1,11,10],[0]),([74,99,0,1,2,3,4,5],[11,5,6],[0]),([94,99,0,1,2,3,4,5],[11,4],[0]),([12,11,0,1,2,3,4,5],[1,0,13],[0]),([105,0,1,2,3,4,5],[13,1,12,9],[0]),([13,11,0,1,2,3,4,5],[3,13,1,4,14],[0]),([78,0,1,2,3,4,5],[13,9,15,16,14],[0]),([15,11,0,1,2,3,4,5],[14,13,17,7,3],[0]),([110,0,1,2,3,4,5],[18,7,16,12,19,13],[0,1]),([110,11,0,1,2,3,4,5],[18,7,19,13],[]),([112,0,1,2,3,4,5],[13,18,16,12],[0]),([17,11,0,1,2,3,4,5],[13,1,12],[0,1]),([21,11,0,1,2,3,4,5],[3,1,13],[0,1]),([23,11,0,1,2,3,5],[1,20,13],[0,1]),([33,11,0,1,2,3,4,5],[18,11,13],[0]),([20,11,0,1,2,3,5],[21,7,12,17,13,3],[0,1]),([74,11,0,1,2,3,4,5],[18,13,5],[0,1]),([94,11,0,1,2,3,4,5],[18,12,13],[0]),([68,11,0,1,2,3,5],[18,22,11,13],[0,1]),([123,0,1,2,3,4,5],[0,17,9,12],[1]),([124,0,1,2,3,4,5],[17,16,9,23,12],[1,0]),([126,0,1,2,3,4],[9,24,17,0,5],[1]),([27,1,2,3,4,5],[1,5],[0]),([27,0,1,2,3,4,5],[4,1,5,25],[0]),([129,0,2,3,4,5],[12,17,16,9],[]),([29,0,1,2,3,5],[1,5],[0]),([17,25,0,1,4,5],[1,5,4],[0]),([50,17,0,1,2,3,4,5],[4,0,8],[0]),([31,0,1,2,3,4,5],[8,12,25,26,27,16],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_1Pools wd2Autos wd2Bucket6 7 wd2Block7_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_1Mem : ∀ ns ∈ wd2Block7_1, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_1Ok
def wd2Block7_2Specs : List PoolSpec := [(3,[(1,2,3)]),(4,[]),(8,[]),(9,[]),(5,[]),(21,[]),(3,[]),(0,[]),(12,[]),(20,[]),(13,[]),(19,[]),(17,[]),(22,[]),(14,[]),(0,[(1,0,2)]),(3,[(1,2,5)]),(1,[]),(3,[(1,47,5),(2,69,3)]),(10,[]),(11,[]),(3,[(1,4,5),(2,68,1)])]
def wd2Block7_2Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block7_2Specs
def wd2Block7_2 : List NodeSpec := [([31,17,0,1,2,3,4,5],[0,1,2],[0,1]),([132,17,0,1,2,3,4,5],[2,3,4],[]),([133,17,0,1,2,3,4,5],[2,4],[]),([19,0,1,2,3,4,5],[5,6,7,8],[0,1]),([19,17,0,1,2,3,4,5],[5,8],[0]),([36,0,1,2,3,4,5],[5,6,7],[0,1]),([36,17,0,1,2,3,4,5],[5],[0]),([33,17,0,1,3,4,5],[9,10,11,1],[0,1]),([33,17,0,1,2,3,4,5],[9,10,1],[1]),([34,17,0,1,3,4,5],[5,9],[0,1]),([68,17,0,1,2,3,4,5],[11,9],[0,1]),([142,0,1,2,3,4,5],[12,5,0,7],[1,0]),([17,0,1,2,3,4,5],[5,0,9],[]),([38,0,1,2,3,4,5],[5,9,6,10],[0,1]),([21,37,0,1,4,5],[5,9],[0]),([33,37,0,1,3,4,5],[9,5,10],[0,1]),([79,0,1,2,3,4,5],[11,13,5,6,2,10],[0,1]),([20,23,0,1,2,3,5],[5,8,11],[0,1]),([74,23,0,1,2,3,4,5],[9,11,5],[0]),([94,23,0,1,2,3,4,5],[5,8,11],[0]),([147,0,1,2,3,4,5],[12,5,2,7],[1,0]),([40,0,1,2,3,4,5],[5,6,7],[0,1]),([89,0,1,2,3,4,5],[11,10,6,2,13],[1,0]),([94,39,0,1,2,3,4,5],[8,10],[0]),([68,39,0,1,2,3,5],[11,10,13],[0,1]),([69,33,0,1,2,3,4,5],[14,10,9,12,15],[0]),([140,0,1,2,3,4,5],[10,16,2,4,17],[0,1]),([85,33,0,1,2,3,4,5],[9,10],[1]),([42,0,1,2,3,4,5],[10,9,18,17],[0,1]),([79,33,0,1,2,3,4,5],[11,19,5,10],[]),([90,0,1,2,3,4,5],[11,10,6,2,13],[0,1]),([20,33,0,1,2,3,4,5],[11,8,10],[0,1]),([68,33,0,1,2,3,4],[11,5,8,10,13],[0,1]),([141,0,1,2,3,4,5],[12,5,15,4,2],[1,0]),([156,0,2,3,4,5],[3,20,9,12,19],[1]),([44,0,1,2,3,4,5],[5,9,6],[0,1]),([98,0,2,3,4,5],[20,9,5,21,19],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_2Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_2Pools wd2Autos wd2Bucket6 7 wd2Block7_2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_2Mem : ∀ ns ∈ wd2Block7_2, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_2Ok
def wd2Nodes7 : List NodeSpec := wd2Block7_0 ++ wd2Block7_1 ++ wd2Block7_2
def wd2Bucket7 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 7 xs.toFinset) wd2Bucket7 := buildBucketsBT_of_mem (forall_append (forall_append wd2Block7_0Mem wd2Block7_1Mem) wd2Block7_2Mem)
def wd2Block8_0Specs : List PoolSpec := [(22,[]),(3,[]),(2,[]),(11,[]),(10,[]),(8,[]),(9,[]),(21,[]),(20,[]),(19,[]),(0,[(1,0,2)]),(17,[]),(5,[]),(13,[]),(1,[]),(15,[]),(3,[(1,1,2)]),(4,[]),(0,[]),(3,[(1,1,4)]),(3,[(1,2,3)]),(3,[(1,2,4)]),(3,[(1,2,5)]),(3,[(1,4,5)])]
def wd2Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block8_0Specs
def wd2Block8_0 : List NodeSpec := [([6,0,2,3,4,5],[0,1,2],[0,1]),([6,0,1,2,3,4,5],[3,4,1,2,5,6],[0,1]),([46,0,2,3,4,5],[7,8,1,2,9],[0,1]),([47,0,1,2,3,4,5],[7,1,10,11,12,5],[0]),([99,0,1,2,3,4,5],[7,1,13,5,4],[0]),([11,0,1,2,3,4,5],[9,1,7,3,14,15,5],[0,1]),([121,0,1,2,3,4,5],[3,6,4,5,16,2],[1]),([122,0,1,2,3,4,5],[3,4,17,5,2,1,18,11],[0,1]),([127,0,1,2,3,4,5],[9,7,12,5,19,14],[1]),([25,0,1,2,3,4,5],[7,8,1,2,14,18],[0,1]),([17,0,1,2,3,4,5],[7,8,20,12],[0,1]),([37,0,1,2,3,4,5],[7,8,11,1],[0,1]),([23,0,1,2,3,4,5],[7,21,9,5,14],[0,1]),([39,0,1,2,3,4,5],[6,14,11,13,1,5,18],[0,1]),([33,0,1,2,3,4,5],[9,7,8,22,4,18,13],[0,1]),([34,0,1,2,3,4,5],[7,18,8,1,2,11],[0,1]),([68,0,1,2,3,4,5],[9,7,23,8,2,0,18],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block8_0Pools wd2Autos wd2Bucket7 8 wd2Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_0Mem : ∀ ns ∈ wd2Block8_0, Impossible wd2G 8 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket7Ok wd2Block8_0Ok
def wd2Nodes8 : List NodeSpec := wd2Block8_0
def wd2Bucket8 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 8 xs.toFinset) wd2Bucket8 := buildBucketsBT_of_mem wd2Block8_0Mem
def wd2Block9_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[])]
def wd2Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd2W wd2R wd2Slices wd2Block9_0Specs
def wd2Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block9_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block9_0Pools wd2Autos wd2Bucket8 9 wd2Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block9_0Mem : ∀ ns ∈ wd2Block9_0, Impossible wd2G 9 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket8Ok wd2Block9_0Ok
def wd2Nodes9 : List NodeSpec := wd2Block9_0
def wd2Bucket9 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 9 xs.toFinset) wd2Bucket9 := buildBucketsBT_of_mem wd2Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bound : Lower wd2R wd2G 10 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 2,32,36),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd2Bucket9Ok (by decide +kernel)
lemma wg55 : Lower (varsOf 125) 0xfffffffafffffafafffafffaffaaaa00 10 := wd2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg56 : Lower (varsOf 63) 0xfffeffeefefefaa0fffeffeefefefaa0 10 := carry_of (swaps := [(2, 3), (3, 4), (4, 5), (5, 6), (1, 6)]) (by decide +kernel) wg55
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg59 : Lower (varsOf 22) 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0 4 := carry_of (swaps := [(5, 6), (4, 5), (2, 3), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg60 : Lower (varsOf 70) 0xfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0 4 := carry_of (swaps := [(0, 1), (2, 3)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg61 : Lower (varsOf 82) 0xffffccccffffcccccccc0000cccc0000 4 := carry_of (swaps := [(0, 1), (3, 4)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg62 : Lower (varsOf 84) 0xfffff0f0fffff0f0f0f00000f0f00000 4 := carry_of (swaps := [(3, 4), (1, 2), (0, 2)]) (by decide +kernel) wg5
def wd58R : List Nat := varsOf 86
def wd58G : Nat := 0xfffffcfcfffffcfcfcfcc0c0fcfcc0c0
def wd58Pos : List Nat := [6,6,18,18,20,20,66,66,68,68,80,80]
def wd58Neg : List Nat := [4,2,16,2,16,4,64,2,64,4,64,16]
def wd58Mask : Nat := fullMask 12
def wd58Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0xcf,0x8a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x333,0x221),(0xffff0000ffff0000ffff0000ffff0000,0xc3c,0x814),(0xffffffffffffffff0000000000000000,0xfc0,0x540)]
def wd58Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,4,2),(2,5,3),(2,4,2),(1,0,2),(1,1,2)]
def wd58W : BT Decor := buildWiresBT 4 wd58Base wd58Steps
def wd58AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(1,4)],[(1,6)],[(2,4)],[(2,6)],[(4,6)],[(1,2),(2,4)],[(1,2),(2,6)],[(1,2),(4,6)],[(1,4),(2,4)],[(1,4),(2,6)],[(1,4),(4,6)],[(1,6),(2,4)],[(1,6),(2,6)],[(1,6),(4,6)],[(2,4),(4,6)],[(2,6),(4,6)],[(1,2),(2,4),(4,6)],[(1,2),(2,6),(4,6)],[(1,4),(2,4),(2,6)],[(1,4),(4,6),(2,6)],[(1,6),(2,6),(2,4)],[(1,6),(4,6),(2,4)]]
def wd58Autos : BT (List (Nat × Nat)) := btOfList 5 wd58AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Pairs : goodPairs wd58G wd58Pos wd58Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58BaseOk : ∀ x ∈ wd58Base, faithful wd58Pos wd58Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58WOk : btAll (fun x => faithful wd58Pos wd58Neg x ∧ x.1 < 2^128) wd58W := buildWiresBT_faithful wd58BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd58G = wd58G) wd58Autos := btAll_ofList (autos_of (by decide +kernel))
def wd58SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,4),some (subcubeFast 16 0,4),some (subcubeFast 4 0,4),some (subcubeFast 2 0,4)]
def wd58Slices : BT (Option (Nat × Nat)) := btOfList 2 wd58SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice0 : Slice wd58R wd58G (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 22) (qGoal := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0) (by decide +kernel) wg59
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice1 : Slice wd58R wd58G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 70) (qGoal := 0xfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0) (by decide +kernel) wg60
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice2 : Slice wd58R wd58G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 82) (qGoal := 0xffffccccffffcccccccc0000cccc0000) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice3 : Slice wd58R wd58G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 84) (qGoal := 0xfffff0f0fffff0f0f0f00000f0f00000) (by decide +kernel) wg62
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd58R wd58G p.1 p.2) wd58Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd58R wd58G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd58Slice0) (forall_cons (fun _ h => by cases h; exact wd58Slice1) (forall_cons (fun _ h => by cases h; exact wd58Slice2) (forall_cons (fun _ h => by cases h; exact wd58Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd58Empty : BT (List (List Nat)) := BT.empty
lemma wd58EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G (3 - 1) xs.toFinset) wd58Empty := trivial
def wd58Block3_0Specs : List PoolSpec := [(2,[]),(1,[])]
def wd58Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd58W wd58R wd58Slices wd58Block3_0Specs
def wd58Block3_0 : List NodeSpec := [([6,0,1,2],[],[]),([9,8,4,3],[0,1],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block3_0Ok : checkNodesBT wd58W wd58G wd58Mask wd58Block3_0Pools wd58Autos wd58Empty 3 wd58Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block3_0Mem : ∀ ns ∈ wd58Block3_0, Impossible wd58G 3 (nodeValsBT wd58W ns).toFinset := checkNodesBT_mem (by decide) wd58Pairs wd58WOk (buildPoolsBT_sound wd58SlicesOk) wd58AutosOk wd58EmptyOk wd58Block3_0Ok
def wd58Nodes3 : List NodeSpec := wd58Block3_0
def wd58Bucket3 : BT (List (List Nat)) := buildBucketsBT wd58W wd58Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G 3 xs.toFinset) wd58Bucket3 := buildBucketsBT_of_mem wd58Block3_0Mem
def wd58Block4_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def wd58Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd58W wd58R wd58Slices wd58Block4_0Specs
def wd58Block4_0 : List NodeSpec := [([5,0,1,2,3],[0],[0]),([7,0,1,2,3],[],[]),([8,4,1,2,3],[1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block4_0Ok : checkNodesBT wd58W wd58G wd58Mask wd58Block4_0Pools wd58Autos wd58Bucket3 4 wd58Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block4_0Mem : ∀ ns ∈ wd58Block4_0, Impossible wd58G 4 (nodeValsBT wd58W ns).toFinset := checkNodesBT_mem (by decide) wd58Pairs wd58WOk (buildPoolsBT_sound wd58SlicesOk) wd58AutosOk wd58Bucket3Ok wd58Block4_0Ok
def wd58Nodes4 : List NodeSpec := wd58Block4_0
def wd58Bucket4 : BT (List (List Nat)) := buildBucketsBT wd58W wd58Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G 4 xs.toFinset) wd58Bucket4 := buildBucketsBT_of_mem wd58Block4_0Mem
def wd58Block5_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[])]
def wd58Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd58W wd58R wd58Slices wd58Block5_0Specs
def wd58Block5_0 : List NodeSpec := [([4,0,1,2,3],[0,1,2,3],[0,6,1,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block5_0Ok : checkNodesBT wd58W wd58G wd58Mask wd58Block5_0Pools wd58Autos wd58Bucket4 5 wd58Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block5_0Mem : ∀ ns ∈ wd58Block5_0, Impossible wd58G 5 (nodeValsBT wd58W ns).toFinset := checkNodesBT_mem (by decide) wd58Pairs wd58WOk (buildPoolsBT_sound wd58SlicesOk) wd58AutosOk wd58Bucket4Ok wd58Block5_0Ok
def wd58Nodes5 : List NodeSpec := wd58Block5_0
def wd58Bucket5 : BT (List (List Nat)) := buildBucketsBT wd58W wd58Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G 5 xs.toFinset) wd58Bucket5 := buildBucketsBT_of_mem wd58Block5_0Mem
def wd58Block6_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[])]
def wd58Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd58W wd58R wd58Slices wd58Block6_0Specs
def wd58Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,4,5,11])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block6_0Ok : checkNodesBT wd58W wd58G wd58Mask wd58Block6_0Pools wd58Autos wd58Bucket5 6 wd58Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block6_0Mem : ∀ ns ∈ wd58Block6_0, Impossible wd58G 6 (nodeValsBT wd58W ns).toFinset := checkNodesBT_mem (by decide) wd58Pairs wd58WOk (buildPoolsBT_sound wd58SlicesOk) wd58AutosOk wd58Bucket5Ok wd58Block6_0Ok
def wd58Nodes6 : List NodeSpec := wd58Block6_0
def wd58Bucket6 : BT (List (List Nat)) := buildBucketsBT wd58W wd58Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G 6 xs.toFinset) wd58Bucket6 := buildBucketsBT_of_mem wd58Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bound : Lower wd58R wd58G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 4,2,18),(VAR 6,2,66)]) (by decide +kernel) wd58Bucket6Ok (by decide +kernel)
lemma wg63 : Lower (varsOf 86) 0xfffffcfcfffffcfcfcfcc0c0fcfcc0c0 7 := wd58Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg64 : Lower (varsOf 90) 0xffffffccffffffccffcccc00ffcccc00 7 := carry_of (swaps := [(2, 3)]) (by decide +kernel) wg63
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg65 : Lower (varsOf 94) 0xfffffffcfffffffcfffccc00fffccc00 8 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,16,20)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg66 : Lower (varsOf 117) 0xfffffffffffffafafffffafaaaaa0000 8 := carry_of (swaps := [(4, 5), (3, 4), (0, 1)]) (by decide +kernel) wg65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg67 : Lower (varsOf 121) 0xffffffffffffaaaaffffaaaaffaaaa00 8 := carry_of (swaps := [(4, 6), (3, 6), (2, 3), (2, 5), (1, 5), (0, 1)]) (by decide +kernel) wg65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg68 : Lower (varsOf 61) 0xfffffafaffaaaa00fffffafaffaaaa00 7 := carry_of (swaps := [(3, 4), (3, 5), (5, 6), (2, 6), (0, 1)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg69 : Lower (varsOf 109) 0xfffffffffafafafafafafafaaa00aa00 7 := carry_of (swaps := [(3, 6), (3, 4), (2, 4), (2, 5), (1, 5), (0, 1)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg70 : Lower (varsOf 124) 0xfffffffffffff0f0fffff0f0ff000000 7 := carry_of (swaps := [(4, 6), (3, 6), (2, 5), (1, 5)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg71 : Lower (varsOf 113) 0xffffffffffffaaaaffffaaaaaaaa0000 7 := carry_of (swaps := [(3, 5), (4, 5), (2, 4), (0, 1)]) (by decide +kernel) wg63
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg72 : Lower (varsOf 120) 0xffffffffffff0000ffff0000ff000000 5 := carry_of (swaps := [(3, 5), (1, 2), (2, 4), (0, 4)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg73 : Lower (varsOf 45) 0xfafafafaaa00aa00fafafafaaa00aa00 4 := carry_of (swaps := [(2, 3), (3, 5), (5, 6), (4, 6), (1, 4), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg74 : Lower (varsOf 60) 0xfffff0f0ff000000fffff0f0ff000000 4 := carry_of (swaps := [(3, 5), (5, 6), (4, 6), (2, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg75 : Lower (varsOf 100) 0xfffffffff0f0f0f0f0f0f0f000000000 4 := carry_of (swaps := [(4, 5), (3, 5), (1, 2), (0, 2)]) (by decide +kernel) wg5
def wd57R : List Nat := varsOf 125
def wd57G : Nat := 0xfffffffffffffafafffffafaffaaaa00
def wd57Pos : List Nat := [9,9,13,13,17,17,21,21,24,24,28,28,33,33,36,36,37,41,44,44,48,48,52,56,65,65,68,68,69,73,76,76,80,80,84,88,96,96,104,104]
def wd57Neg : List Nat := [8,1,12,5,16,1,20,5,16,8,20,12,32,1,32,4,5,40,40,12,32,16,20,40,64,1,64,4,5,72,72,12,64,16,20,72,64,32,72,40]
def wd57Mask : Nat := fullMask 40
def wd57Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x330330ff,0x120120aa),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x4dc4dcccc,0x498498ccc),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc8e08e0f0f,0xc8e08e0a05),(0xffff0000ffff0000ffff0000ffff0000,0xf00f00ff0,0x600600550),(0xffffffff00000000ffffffff00000000,0xf000fff000,0xa000965000),(0xffffffffffffffff0000000000000000,0xffff000000,0x5965000000)]
def wd57Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,6,3),(2,6,3),(1,0,4),(1,9,3),(1,2,4),(1,3,4),(1,0,3),(2,13,2),(1,14,4),(1,15,5),(2,15,5),(1,4,5),(2,18,1),(1,19,14),(1,10,5),(2,10,5),(1,0,5),(1,3,5),(2,9,5),(2,9,3),(1,26,5)]
def wd57W : BT Decor := buildWiresBT 5 wd57Base wd57Steps
def wd57AutoList : List (List (Nat × Nat)) := [[],[(0,4)],[(5,6)],[(0,4),(5,6)],[(0,5),(2,3),(4,6)],[(0,6),(2,3),(4,5)],[(0,5),(4,5),(4,6),(2,3)],[(0,6),(4,6),(4,5),(2,3)]]
def wd57Autos : BT (List (Nat × Nat)) := btOfList 3 wd57AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Pairs : goodPairs wd57G wd57Pos wd57Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57BaseOk : ∀ x ∈ wd57Base, faithful wd57Pos wd57Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57WOk : btAll (fun x => faithful wd57Pos wd57Neg x ∧ x.1 < 2^128) wd57W := buildWiresBT_faithful wd57BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd57G = wd57G) wd57Autos := btAll_ofList (autos_of (by decide +kernel))
def wd57SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 8 0,8),some (subcubeFast 4 0,8),some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 1 0,7),some (subcubeFast 12 0,7),some (subcubeFast 0 4,6),some (subcubeFast 64 4,5),some (subcubeFast 32 4,5),some (subcubeFast 5 0,5),some (subcubeFast 80 0,4),some (subcubeFast 48 0,4),some (subcubeFast 65 0,4),some (subcubeFast 33 0,4),some (subcubeFast 100 0,4),some (subcubeFast 96 4,4),some (subcubeFast 25 0,4),some (subcubeFast 17 8,4)]
def wd57Slices : BT (Option (Nat × Nat)) := btOfList 5 wd57SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice0 : Slice wd57R wd57G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 117) (qGoal := 0xfffffffffffffafafffffafaaaaa0000) (by decide +kernel) wg66
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice1 : Slice wd57R wd57G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffaaaaffffaaaaffaaaa00) (by decide +kernel) wg67
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice2 : Slice wd57R wd57G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 61) (qGoal := 0xfffffafaffaaaa00fffffafaffaaaa00) (by decide +kernel) wg68
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice3 : Slice wd57R wd57G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 93) (qGoal := 0xfffffafafffffafaffaaaa00ffaaaa00) (by decide +kernel) wg19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice4 : Slice wd57R wd57G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 109) (qGoal := 0xfffffffffafafafafafafafaaa00aa00) (by decide +kernel) wg69
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice5 : Slice wd57R wd57G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffffffffff0f0fffff0f0ff000000) (by decide +kernel) wg70
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice6 : Slice wd57R wd57G (subcubeFast 12 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffffffffffaaaaffffaaaaaaaa0000) (by decide +kernel) wg71
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice7 : Slice wd57R wd57G (subcubeFast 0 4) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffffffffffffffaaaa00) (by decide +kernel) wg38
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice8 : Slice wd57R wd57G (subcubeFast 64 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffffffffffaaaa00ffffffffffaaaa00) (by decide +kernel) wg43
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice9 : Slice wd57R wd57G (subcubeFast 32 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 89) (qGoal := 0xffffffffffffffffffaaaa00ffaaaa00) (by decide +kernel) wg44
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice10 : Slice wd57R wd57G (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffffffffff0000ffff0000ff000000) (by decide +kernel) wg72
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice11 : Slice wd57R wd57G (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 45) (qGoal := 0xfafafafaaa00aa00fafafafaaa00aa00) (by decide +kernel) wg73
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice12 : Slice wd57R wd57G (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 77) (qGoal := 0xfafafafafafafafaaa00aa00aa00aa00) (by decide +kernel) wg45
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice13 : Slice wd57R wd57G (subcubeFast 65 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfffff0f0ff000000fffff0f0ff000000) (by decide +kernel) wg74
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice14 : Slice wd57R wd57G (subcubeFast 33 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfffff0f0fffff0f0ff000000ff000000) (by decide +kernel) wg48
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice15 : Slice wd57R wd57G (subcubeFast 100 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 25) (qGoal := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00) (by decide +kernel) wg52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice16 : Slice wd57R wd57G (subcubeFast 96 4) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 25) (qGoal := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00) (by decide +kernel) wg52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice17 : Slice wd57R wd57G (subcubeFast 25 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 100) (qGoal := 0xfffffffff0f0f0f0f0f0f0f000000000) (by decide +kernel) wg75
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Slice18 : Slice wd57R wd57G (subcubeFast 17 8) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 100) (qGoal := 0xfffffffff0f0f0f0f0f0f0f000000000) (by decide +kernel) wg75
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd57R wd57G p.1 p.2) wd57Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd57R wd57G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd57Slice0) (forall_cons (fun _ h => by cases h; exact wd57Slice1) (forall_cons (fun _ h => by cases h; exact wd57Slice2) (forall_cons (fun _ h => by cases h; exact wd57Slice3) (forall_cons (fun _ h => by cases h; exact wd57Slice4) (forall_cons (fun _ h => by cases h; exact wd57Slice5) (forall_cons (fun _ h => by cases h; exact wd57Slice6) (forall_cons (fun _ h => by cases h; exact wd57Slice7) (forall_cons (fun _ h => by cases h; exact wd57Slice8) (forall_cons (fun _ h => by cases h; exact wd57Slice9) (forall_cons (fun _ h => by cases h; exact wd57Slice10) (forall_cons (fun _ h => by cases h; exact wd57Slice11) (forall_cons (fun _ h => by cases h; exact wd57Slice12) (forall_cons (fun _ h => by cases h; exact wd57Slice13) (forall_cons (fun _ h => by cases h; exact wd57Slice14) (forall_cons (fun _ h => by cases h; exact wd57Slice15) (forall_cons (fun _ h => by cases h; exact wd57Slice16) (forall_cons (fun _ h => by cases h; exact wd57Slice17) (forall_cons (fun _ h => by cases h; exact wd57Slice18) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))
def wd57Empty : BT (List (List Nat)) := BT.empty
lemma wd57EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G (4 - 1) xs.toFinset) wd57Empty := trivial
def wd57Block4_0Specs : List PoolSpec := []
def wd57Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd57W wd57R wd57Slices wd57Block4_0Specs
def wd57Block4_0 : List NodeSpec := [([20,0,3,4,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block4_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block4_0Pools wd57Autos wd57Empty 4 wd57Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block4_0Mem : ∀ ns ∈ wd57Block4_0, Impossible wd57G 4 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57EmptyOk wd57Block4_0Ok
def wd57Nodes4 : List NodeSpec := wd57Block4_0
def wd57Bucket4 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 4 xs.toFinset) wd57Bucket4 := buildBucketsBT_of_mem wd57Block4_0Mem
def wd57Block5_0Specs : List PoolSpec := [(8,[]),(18,[]),(16,[]),(14,[]),(12,[])]
def wd57Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd57W wd57R wd57Slices wd57Block5_0Specs
def wd57Block5_0 : List NodeSpec := [([16,0,1,3,4,5],[],[]),([17,0,1,3,4,5],[],[]),([18,15,0,1,3,5],[],[]),([19,14,0,3,4,5],[],[0]),([24,23,10,1,2,4],[0,1],[]),([18,23,10,1,2,3],[0,1],[]),([12,25,13,1,2,5],[2],[]),([18,24,9,13,1,2],[2,1,3],[]),([24,12,23,9,1,2],[3,4],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block5_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block5_0Pools wd57Autos wd57Bucket4 5 wd57Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block5_0Mem : ∀ ns ∈ wd57Block5_0, Impossible wd57G 5 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57Bucket4Ok wd57Block5_0Ok
def wd57Nodes5 : List NodeSpec := wd57Block5_0
def wd57Bucket5 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 5 xs.toFinset) wd57Bucket5 := buildBucketsBT_of_mem wd57Block5_0Mem
def wd57Block6_0Specs : List PoolSpec := [(16,[]),(18,[]),(10,[]),(6,[(1,0,4)]),(14,[]),(3,[(1,0,3),(2,13,2)]),(6,[(1,0,3)]),(1,[]),(7,[]),(0,[]),(8,[]),(12,[]),(17,[]),(9,[])]
def wd57Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd57W wd57R wd57Slices wd57Block6_0Specs
def wd57Block6_0 : List NodeSpec := [([9,8,2,3,4,5],[0,1,2],[]),([10,9,6,2,3,4,5],[1,3],[]),([11,9,6,3,5],[1,0],[]),([12,9,6,2,3,5],[0,1,4],[]),([15,0,1,3,4,5],[1,5],[0]),([18,14,0,1,3,4,5],[1,6,5],[0,2]),([21,0,1,2,3,4,5],[7,8,9,1],[]),([22,0,1,2,3,4,5],[9,1],[]),([23,10,1,2,3,4,5],[10,1],[0]),([18,10,0,1,2,3,5],[10,1],[0,1]),([25,13,1,2,3,4,5],[11,0],[0]),([12,9,13,1,2,5],[12,13,1],[0,1,2,4,7]),([24,9,13,1,2,4,5],[1,4,0],[0,6,7]),([18,9,13,1,2,3,5],[0,1],[0,2,7]),([27,0,1,2,3,4,5],[7,8],[]),([23,26,1,2,3,4,5],[1,10],[4]),([12,23,9,1,2,3,5],[11,0,1],[2,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block6_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block6_0Pools wd57Autos wd57Bucket5 6 wd57Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block6_0Mem : ∀ ns ∈ wd57Block6_0, Impossible wd57G 6 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57Bucket5Ok wd57Block6_0Ok
def wd57Nodes6 : List NodeSpec := wd57Block6_0
def wd57Bucket6 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 6 xs.toFinset) wd57Bucket6 := buildBucketsBT_of_mem wd57Block6_0Mem
def wd57Block7_0Specs : List PoolSpec := [(9,[]),(8,[]),(5,[(1,6,3)]),(4,[(1,0,1)]),(18,[]),(10,[]),(16,[]),(6,[(2,6,3)]),(6,[(1,0,4)]),(14,[]),(6,[(1,0,3)]),(3,[(1,0,3),(2,13,2)]),(2,[(1,0,3),(2,13,2)]),(17,[]),(1,[]),(12,[]),(3,[(1,9,3)]),(1,[(1,4,5)]),(0,[(1,4,5)]),(4,[(1,4,5)]),(13,[]),(15,[]),(11,[])]
def wd57Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd57W wd57R wd57Slices wd57Block7_0Specs
def wd57Block7_0 : List NodeSpec := [([7,0,2,3,4,5],[0,1,2,3],[]),([8,0,2,3,4,5],[4,5,6,7],[0,2]),([9,6,2,3,4,5],[6,4,8,9],[0]),([11,6,0,3,4,5],[4,6],[0]),([12,6,0,2,3,4,5],[6,4],[0]),([14,0,1,3,4,5],[4,10,11,12],[0,2]),([10,0,1,2,3,4,5],[4,13,1,14,15,9,16],[0,1]),([9,13,1,2,3,4,5],[4,16,0,13,9],[0,2,4]),([18,13,0,1,2,3,4,5],[6,13,5,4,17,18,19,16],[0,5,2,1,4]),([10,9,0,1,2,3,4,5],[4,15,13,9],[0]),([26,0,1,2,3,4,5],[9,4,1,14,13],[0,4]),([23,9,1,2,3,4,5],[6,4,20,9,21],[0,2,4,6]),([24,9,0,1,2,3,4,5],[6,4,9,22],[1,2,0,4,6,7])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block7_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block7_0Pools wd57Autos wd57Bucket6 7 wd57Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block7_0Mem : ∀ ns ∈ wd57Block7_0, Impossible wd57G 7 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57Bucket6Ok wd57Block7_0Ok
def wd57Nodes7 : List NodeSpec := wd57Block7_0
def wd57Bucket7 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 7 xs.toFinset) wd57Bucket7 := buildBucketsBT_of_mem wd57Block7_0Mem
def wd57Block8_0Specs : List PoolSpec := [(18,[]),(16,[]),(5,[]),(0,[(1,0,1)]),(1,[]),(10,[]),(6,[(1,0,3)]),(3,[(1,9,3)]),(2,[(1,0,3)]),(6,[(1,0,4)]),(3,[]),(14,[])]
def wd57Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd57W wd57R wd57Slices wd57Block8_0Specs
def wd57Block8_0 : List NodeSpec := [([6,0,2,3,4,5],[0,1,2,3,4,5],[0,2]),([13,0,1,2,3,4,5],[0,6,7,8,2],[0,2,1,3]),([9,0,1,2,3,4,5],[9,2,1,0,10,11],[0,4,1,6])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block8_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block8_0Pools wd57Autos wd57Bucket7 8 wd57Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block8_0Mem : ∀ ns ∈ wd57Block8_0, Impossible wd57G 8 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57Bucket7Ok wd57Block8_0Ok
def wd57Nodes8 : List NodeSpec := wd57Block8_0
def wd57Bucket8 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 8 xs.toFinset) wd57Bucket8 := buildBucketsBT_of_mem wd57Block8_0Mem
def wd57Block9_0Specs : List PoolSpec := [(1,[]),(0,[]),(5,[]),(4,[]),(3,[]),(2,[])]
def wd57Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd57W wd57R wd57Slices wd57Block9_0Specs
def wd57Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0,5,1,2,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block9_0Ok : checkNodesBT wd57W wd57G wd57Mask wd57Block9_0Pools wd57Autos wd57Bucket8 9 wd57Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Block9_0Mem : ∀ ns ∈ wd57Block9_0, Impossible wd57G 9 (nodeValsBT wd57W ns).toFinset := checkNodesBT_mem (by decide) wd57Pairs wd57WOk (buildPoolsBT_sound wd57SlicesOk) wd57AutosOk wd57Bucket8Ok wd57Block9_0Ok
def wd57Nodes9 : List NodeSpec := wd57Block9_0
def wd57Bucket9 : BT (List (List Nat)) := buildBucketsBT wd57W wd57Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd57G 9 xs.toFinset) wd57Bucket9 := buildBucketsBT_of_mem wd57Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd57Bound : Lower wd57R wd57G 10 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 2,32,36),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd57Bucket9Ok (by decide +kernel)
lemma wg76 : Lower (varsOf 125) 0xfffffffffffffafafffffafaffaaaa00 10 := wd57Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg77 : Lower (varsOf 95) 0xfffffefefffffefefefefaa0fefefaa0 10 := carry_of (swaps := [(2, 4), (4, 5), (1, 5)]) (by decide +kernel) wg76
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg78 : Lower (varsOf 111) 0xfffefffefefefefeffeeffeefaa0faa0 10 := carry_of (swaps := [(5, 6), (2, 3), (3, 4), (1, 4)]) (by decide +kernel) wg55
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg81 : Lower (varsOf 78) 0xfffcfffcfffcfffccc00cc00cc00cc00 5 := carry_of (swaps := [(4, 5), (2, 4), (1, 3), (3, 6), (0, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg82 : Lower (varsOf 86) 0xfffffcfcfffffcfcf0f00000f0f00000 5 := carry_of (swaps := [(2, 3), (1, 5), (4, 5), (4, 6), (0, 6)]) (by decide +kernel) wg6
def wd80R : List Nat := varsOf 94
def wd80G : Nat := 0xfffffffcfffffffcfcf0cc00fcf0cc00
def wd80Pos : List Nat := [10,10,14,14,20,20,22,22,26,26,28,28,66,66,68,68,70,72,72,76,80,80,82,88]
def wd80Neg : List Nat := [8,2,12,6,16,4,18,6,24,18,24,12,64,2,64,4,6,64,8,12,64,16,18,24]
def wd80Mask : Nat := fullMask 24
def wd80Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x4133cf,0x4122ca),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x9ccfc,0x988ac),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x8e0f0f,0x8c0d05),(0xffff0000ffff0000ffff0000ffff0000,0xf00ff0,0xe00750),(0xffffffffffffffff0000000000000000,0xfff000,0x125000)]
def wd80Steps : List (Nat × Nat × Nat) := [(1,0,1),(0,5,4),(1,6,2),(1,0,4),(1,5,4),(2,9,2),(2,5,4),(3,5,4),(2,8,0),(2,8,1),(2,8,2),(1,13,1),(2,16,3)]
def wd80W : BT Decor := buildWiresBT 5 wd80Base wd80Steps
def wd80AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(2,4)],[(1,2),(3,4)],[(1,3),(2,4)],[(1,4),(2,3)],[(1,2),(2,3),(3,4)],[(1,4),(3,4),(2,3)]]
def wd80Autos : BT (List (Nat × Nat)) := btOfList 3 wd80AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Pairs : goodPairs wd80G wd80Pos wd80Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80BaseOk : ∀ x ∈ wd80Base, faithful wd80Pos wd80Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80WOk : btAll (fun x => faithful wd80Pos wd80Neg x ∧ x.1 < 2^128) wd80W := buildWiresBT_faithful wd80BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd80G = wd80G) wd80Autos := btAll_ofList (autos_of (by decide +kernel))
def wd80SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 0,5),some (subcubeFast 8 0,5),some (subcubeFast 4 0,5),some (subcubeFast 2 0,5),some (subcubeFast 20 0,4),some (subcubeFast 10 0,4)]
def wd80Slices : BT (Option (Nat × Nat)) := btOfList 3 wd80SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice0 : Slice wd80R wd80G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 78) (qGoal := 0xfffcfffcfffcfffccc00cc00cc00cc00) (by decide +kernel) wg81
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice1 : Slice wd80R wd80G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 86) (qGoal := 0xfffffcfcfffffcfcf0f00000f0f00000) (by decide +kernel) wg82
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice2 : Slice wd80R wd80G (subcubeFast 4 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffcccc00cc00cc00cc00) (by decide +kernel) wg7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice3 : Slice wd80R wd80G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfffffff0fffffff0f0f00000f0f00000) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice4 : Slice wd80R wd80G (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 74) (qGoal := 0xffccffccffccffcccc00cc00cc00cc00) (by decide +kernel) wg8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Slice5 : Slice wd80R wd80G (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 84) (qGoal := 0xfffff0f0fffff0f0f0f00000f0f00000) (by decide +kernel) wg62
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd80R wd80G p.1 p.2) wd80Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd80R wd80G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd80Slice0) (forall_cons (fun _ h => by cases h; exact wd80Slice1) (forall_cons (fun _ h => by cases h; exact wd80Slice2) (forall_cons (fun _ h => by cases h; exact wd80Slice3) (forall_cons (fun _ h => by cases h; exact wd80Slice4) (forall_cons (fun _ h => by cases h; exact wd80Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def wd80Empty : BT (List (List Nat)) := BT.empty
lemma wd80EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G (3 - 1) xs.toFinset) wd80Empty := trivial
def wd80Block3_0Specs : List PoolSpec := []
def wd80Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd80W wd80R wd80Slices wd80Block3_0Specs
def wd80Block3_0 : List NodeSpec := [([8,7,1,3],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block3_0Ok : checkNodesBT wd80W wd80G wd80Mask wd80Block3_0Pools wd80Autos wd80Empty 3 wd80Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block3_0Mem : ∀ ns ∈ wd80Block3_0, Impossible wd80G 3 (nodeValsBT wd80W ns).toFinset := checkNodesBT_mem (by decide) wd80Pairs wd80WOk (buildPoolsBT_sound wd80SlicesOk) wd80AutosOk wd80EmptyOk wd80Block3_0Ok
def wd80Nodes3 : List NodeSpec := wd80Block3_0
def wd80Bucket3 : BT (List (List Nat)) := buildBucketsBT wd80W wd80Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G 3 xs.toFinset) wd80Bucket3 := buildBucketsBT_of_mem wd80Block3_0Mem
def wd80Block4_0Specs : List PoolSpec := []
def wd80Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd80W wd80R wd80Slices wd80Block4_0Specs
def wd80Block4_0 : List NodeSpec := [([7,0,1,3,4],[],[0]),([8,6,1,2,3],[],[0]),([10,0,1,3,4],[],[]),([17,0,1,2,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block4_0Ok : checkNodesBT wd80W wd80G wd80Mask wd80Block4_0Pools wd80Autos wd80Bucket3 4 wd80Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block4_0Mem : ∀ ns ∈ wd80Block4_0, Impossible wd80G 4 (nodeValsBT wd80W ns).toFinset := checkNodesBT_mem (by decide) wd80Pairs wd80WOk (buildPoolsBT_sound wd80SlicesOk) wd80AutosOk wd80Bucket3Ok wd80Block4_0Ok
def wd80Nodes4 : List NodeSpec := wd80Block4_0
def wd80Bucket4 : BT (List (List Nat)) := buildBucketsBT wd80W wd80Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G 4 xs.toFinset) wd80Bucket4 := buildBucketsBT_of_mem wd80Block4_0Mem
def wd80Block5_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[]),(5,[])]
def wd80Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd80W wd80R wd80Slices wd80Block5_0Specs
def wd80Block5_0 : List NodeSpec := [([6,0,1,2,3,4],[0,1,2,3],[0,3]),([9,0,1,2,3,4],[2,3],[0,3]),([11,0,1,2,3,4],[],[]),([12,0,1,2,3,4],[],[]),([8,5,1,2,3,4],[0,4],[0]),([13,8,1,2,3,4],[4],[]),([14,0,1,2,3,4],[],[]),([15,0,1,3,4],[],[]),([15,8,0,1,3,4],[4],[]),([16,0,1,2,3,4],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block5_0Ok : checkNodesBT wd80W wd80G wd80Mask wd80Block5_0Pools wd80Autos wd80Bucket4 5 wd80Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block5_0Mem : ∀ ns ∈ wd80Block5_0, Impossible wd80G 5 (nodeValsBT wd80W ns).toFinset := checkNodesBT_mem (by decide) wd80Pairs wd80WOk (buildPoolsBT_sound wd80SlicesOk) wd80AutosOk wd80Bucket4Ok wd80Block5_0Ok
def wd80Nodes5 : List NodeSpec := wd80Block5_0
def wd80Bucket5 : BT (List (List Nat)) := buildBucketsBT wd80W wd80Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G 5 xs.toFinset) wd80Bucket5 := buildBucketsBT_of_mem wd80Block5_0Mem
def wd80Block6_0Specs : List PoolSpec := [(5,[]),(4,[]),(2,[]),(0,[])]
def wd80Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd80W wd80R wd80Slices wd80Block6_0Specs
def wd80Block6_0 : List NodeSpec := [([5,0,1,2,3,4],[0,1],[0,3]),([8,0,1,2,3,4],[0,2,3],[0,2]),([13,0,1,2,3,4],[0,2,3],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block6_0Ok : checkNodesBT wd80W wd80G wd80Mask wd80Block6_0Pools wd80Autos wd80Bucket5 6 wd80Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block6_0Mem : ∀ ns ∈ wd80Block6_0, Impossible wd80G 6 (nodeValsBT wd80W ns).toFinset := checkNodesBT_mem (by decide) wd80Pairs wd80WOk (buildPoolsBT_sound wd80SlicesOk) wd80AutosOk wd80Bucket5Ok wd80Block6_0Ok
def wd80Nodes6 : List NodeSpec := wd80Block6_0
def wd80Bucket6 : BT (List (List Nat)) := buildBucketsBT wd80W wd80Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G 6 xs.toFinset) wd80Bucket6 := buildBucketsBT_of_mem wd80Block6_0Mem
def wd80Block7_0Specs : List PoolSpec := [(5,[]),(4,[])]
def wd80Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd80W wd80R wd80Slices wd80Block7_0Specs
def wd80Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1],[0,1,5,3,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block7_0Ok : checkNodesBT wd80W wd80G wd80Mask wd80Block7_0Pools wd80Autos wd80Bucket6 7 wd80Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Block7_0Mem : ∀ ns ∈ wd80Block7_0, Impossible wd80G 7 (nodeValsBT wd80W ns).toFinset := checkNodesBT_mem (by decide) wd80Pairs wd80WOk (buildPoolsBT_sound wd80SlicesOk) wd80AutosOk wd80Bucket6Ok wd80Block7_0Ok
def wd80Nodes7 : List NodeSpec := wd80Block7_0
def wd80Bucket7 : BT (List (List Nat)) := buildBucketsBT wd80W wd80Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd80G 7 xs.toFinset) wd80Bucket7 := buildBucketsBT_of_mem wd80Block7_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd80Bound : Lower wd80R wd80G 8 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 6,2,66)]) (by decide +kernel) wd80Bucket7Ok (by decide +kernel)
lemma wg83 : Lower (varsOf 94) 0xfffffffcfffffffcfcf0cc00fcf0cc00 8 := wd80Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg84 : Lower (varsOf 110) 0xfffffffffffcfffcfffcfffccc00cc00 8 := carry_of (swaps := [(4, 5)]) (by decide +kernel) wg65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg85 : Lower (varsOf 118) 0xfffffcfcfffffcfcfcfcccccfcfcc0c0 8 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,2,34)]) (by decide +kernel) wg63
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg86 : Lower (varsOf 122) 0xffffffffffffffccffccffcccc00cc00 8 := carry_of (swaps := [(2, 3), (3, 4), (4, 5), (5, 6), (1, 6)]) (by decide +kernel) wg85
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg88 : Lower (varsOf 85) 0xfafafafafafafafaf0f00000f0f00000 4 := carry_of (swaps := [(4, 5), (1, 3), (0, 1)]) (by decide +kernel) wg13
def wd87R : List Nat := varsOf 93
def wd87G : Nat := 0xfffafffafffafffafaf0aa00faf0aa00
def wd87Pos : List Nat := [9,9,13,13,20,20,21,21,25,25,28,28,65,65,68,68,69,72,72,76,81,81,84,88,88]
def wd87Neg : List Nat := [8,1,12,5,16,4,17,5,24,17,24,12,64,1,64,4,5,64,8,12,80,17,80,80,24]
def wd87Mask : Nat := fullMask 25
def wd87Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3133cf,0x2122ca),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x49ccfc,0x988ac),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x18e0f0f,0x10c0d05),(0xffff0000ffff0000ffff0000ffff0000,0x1f00ff0,0x1f00750),(0xffffffffffffffff0000000000000000,0x1fff000,0xd25000)]
def wd87Steps : List (Nat × Nat × Nat) := [(1,0,2),(1,0,4),(2,6,2),(3,0,4)]
def wd87W : BT Decor := buildWiresBT 4 wd87Base wd87Steps
def wd87AutoList : List (List (Nat × Nat)) := [[],[(0,3)]]
def wd87Autos : BT (List (Nat × Nat)) := btOfList 1 wd87AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Pairs : goodPairs wd87G wd87Pos wd87Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87BaseOk : ∀ x ∈ wd87Base, faithful wd87Pos wd87Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87WOk : btAll (fun x => faithful wd87Pos wd87Neg x ∧ x.1 < 2^128) wd87W := buildWiresBT_faithful wd87BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd87G = wd87G) wd87Autos := btAll_ofList (autos_of (by decide +kernel))
def wd87SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,5),some (subcubeFast 8 0,4),some (subcubeFast 1 0,4),some (subcubeFast 20 0,4)]
def wd87Slices : BT (Option (Nat × Nat)) := btOfList 2 wd87SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Slice0 : Slice wd87R wd87G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 77) (qGoal := 0xfffafffafffafffafaf0faf0faf0faf0) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Slice1 : Slice wd87R wd87G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 85) (qGoal := 0xfafafafafafafafaf0f00000f0f00000) (by decide +kernel) wg88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Slice2 : Slice wd87R wd87G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 92) (qGoal := 0xfff0fff0fff0fff0f0f00000f0f00000) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Slice3 : Slice wd87R wd87G (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 73) (qGoal := 0xffaaffaaffaaffaaaa00aa00aa00aa00) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd87R wd87G p.1 p.2) wd87Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd87R wd87G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd87Slice0) (forall_cons (fun _ h => by cases h; exact wd87Slice1) (forall_cons (fun _ h => by cases h; exact wd87Slice2) (forall_cons (fun _ h => by cases h; exact wd87Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd87Empty : BT (List (List Nat)) := BT.empty
lemma wd87EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd87G (4 - 1) xs.toFinset) wd87Empty := trivial
def wd87Block4_0Specs : List PoolSpec := []
def wd87Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd87W wd87R wd87Slices wd87Block4_0Specs
def wd87Block4_0 : List NodeSpec := [([7,0,1,3,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block4_0Ok : checkNodesBT wd87W wd87G wd87Mask wd87Block4_0Pools wd87Autos wd87Empty 4 wd87Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block4_0Mem : ∀ ns ∈ wd87Block4_0, Impossible wd87G 4 (nodeValsBT wd87W ns).toFinset := checkNodesBT_mem (by decide) wd87Pairs wd87WOk (buildPoolsBT_sound wd87SlicesOk) wd87AutosOk wd87EmptyOk wd87Block4_0Ok
def wd87Nodes4 : List NodeSpec := wd87Block4_0
def wd87Bucket4 : BT (List (List Nat)) := buildBucketsBT wd87W wd87Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd87G 4 xs.toFinset) wd87Bucket4 := buildBucketsBT_of_mem wd87Block4_0Mem
def wd87Block5_0Specs : List PoolSpec := [(1,[]),(2,[]),(0,[]),(3,[])]
def wd87Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd87W wd87R wd87Slices wd87Block5_0Specs
def wd87Block5_0 : List NodeSpec := [([5,0,1,2,3,4],[0],[]),([6,0,1,2,3,4],[0,1],[0]),([8,0,1,2,3,4],[2,3,1],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block5_0Ok : checkNodesBT wd87W wd87G wd87Mask wd87Block5_0Pools wd87Autos wd87Bucket4 5 wd87Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block5_0Mem : ∀ ns ∈ wd87Block5_0, Impossible wd87G 5 (nodeValsBT wd87W ns).toFinset := checkNodesBT_mem (by decide) wd87Pairs wd87WOk (buildPoolsBT_sound wd87SlicesOk) wd87AutosOk wd87Bucket4Ok wd87Block5_0Ok
def wd87Nodes5 : List NodeSpec := wd87Block5_0
def wd87Bucket5 : BT (List (List Nat)) := buildBucketsBT wd87W wd87Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd87G 5 xs.toFinset) wd87Bucket5 := buildBucketsBT_of_mem wd87Block5_0Mem
def wd87Block6_0Specs : List PoolSpec := [(3,[]),(1,[]),(2,[]),(0,[])]
def wd87Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd87W wd87R wd87Slices wd87Block6_0Specs
def wd87Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block6_0Ok : checkNodesBT wd87W wd87G wd87Mask wd87Block6_0Pools wd87Autos wd87Bucket5 6 wd87Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Block6_0Mem : ∀ ns ∈ wd87Block6_0, Impossible wd87G 6 (nodeValsBT wd87W ns).toFinset := checkNodesBT_mem (by decide) wd87Pairs wd87WOk (buildPoolsBT_sound wd87SlicesOk) wd87AutosOk wd87Bucket5Ok wd87Block6_0Ok
def wd87Nodes6 : List NodeSpec := wd87Block6_0
def wd87Bucket6 : BT (List (List Nat)) := buildBucketsBT wd87W wd87Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd87G 6 xs.toFinset) wd87Bucket6 := buildBucketsBT_of_mem wd87Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd87Bound : Lower wd87R wd87G 7 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 2,16,20),(VAR 3,1,9),(VAR 4,4,20),(VAR 6,1,65)]) (by decide +kernel) wd87Bucket6Ok (by decide +kernel)
lemma wg89 : Lower (varsOf 93) 0xfffafffafffafffafaf0aa00faf0aa00 7 := wd87Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg90 : Lower (varsOf 62) 0xfffcfffcfcf0cc00fffcfffcfcf0cc00 7 := carry_of (swaps := [(0, 1), (5, 6)]) (by decide +kernel) wg89
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg91 : Lower (varsOf 118) 0xfffffffffffffcfcfcfcfcfcf0f00000 7 := carry_of (swaps := [(1, 3)]) (by decide +kernel) wg25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg92 : Lower (varsOf 110) 0xfffffffffffffffffffcfffcfcf0fcf0 6 := carry_of (swaps := [(4, 5), (5, 6), (2, 6), (1, 2), (0, 1)]) (by decide +kernel) wg37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg93 : Lower (varsOf 46) 0xfffcfffcfcf0fcf0fffcfffcfcf0fcf0 5 := carry_of (swaps := [(0, 1), (5, 6)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg94 : Lower (varsOf 54) 0xfcfcfcfcf0f00000fcfcfcfcf0f00000 4 := carry_of (swaps := [(5, 6), (4, 6), (1, 3)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg95 : Lower (varsOf 60) 0xfff0fff0f0f00000fff0fff0f0f00000 4 := carry_of (swaps := [(5, 6), (4, 6)]) (by decide +kernel) wg13
def wd79R : List Nat := varsOf 126
def wd79G : Nat := 0xfffffffffffffffcfffcfffcfcf0cc00
def wd79Pos : List Nat := [10,10,14,14,20,20,22,22,26,26,28,28,34,34,36,36,38,40,40,44,50,50,52,56,56,66,66,68,68,70,72,72,76,80,80,82,88,96,96,112]
def wd79Neg : List Nat := [8,2,12,6,16,4,18,6,24,18,24,12,32,2,32,4,6,32,8,12,48,18,48,48,24,64,2,64,4,6,64,8,12,64,16,18,24,64,32,48]
def wd79Mask : Nat := fullMask 40
def wd79Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x8263133cf,0x8242122ca),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x13849ccfc,0x1300988ac),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x11c18e0f0f,0x11810c0d05),(0xffff0000ffff0000ffff0000ffff0000,0x9e01f00ff0,0x9c01f00750),(0xffffffff00000000ffffffff00000000,0xe001fff000,0xc000d25000),(0xffffffffffffffff0000000000000000,0xfffe000000,0x224a000000)]
def wd79Steps : List (Nat × Nat × Nat) := [(1,0,2),(1,6,5),(1,0,5),(1,2,5),(2,8,2)]
def wd79W : BT Decor := buildWiresBT 4 wd79Base wd79Steps
def wd79AutoList : List (List (Nat × Nat)) := [[],[(1,3)]]
def wd79Autos : BT (List (Nat × Nat)) := btOfList 1 wd79AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Pairs : goodPairs wd79G wd79Pos wd79Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79BaseOk : ∀ x ∈ wd79Base, faithful wd79Pos wd79Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79WOk : btAll (fun x => faithful wd79Pos wd79Neg x ∧ x.1 < 2^128) wd79W := buildWiresBT_faithful wd79BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd79G = wd79G) wd79Autos := btAll_ofList (autos_of (by decide +kernel))
def wd79SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,8),some (subcubeFast 16 0,8),some (subcubeFast 4 0,8),some (subcubeFast 64 0,7),some (subcubeFast 8 0,7),some (subcubeFast 2 0,7),some (subcubeFast 0 16,6),some (subcubeFast 64 16,5),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 42 0,4)]
def wd79Slices : BT (Option (Nat × Nat)) := btOfList 4 wd79SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice0 : Slice wd79R wd79G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 94) (qGoal := 0xfffffffcfffffffcfcf0cc00fcf0cc00) (by decide +kernel) wg83
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice1 : Slice wd79R wd79G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 110) (qGoal := 0xfffffffffffcfffcfffcfffccc00cc00) (by decide +kernel) wg84
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice2 : Slice wd79R wd79G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffffffffffccffccffcccc00cc00) (by decide +kernel) wg86
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice3 : Slice wd79R wd79G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 62) (qGoal := 0xfffcfffcfcf0cc00fffcfffcfcf0cc00) (by decide +kernel) wg90
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice4 : Slice wd79R wd79G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 118) (qGoal := 0xfffffffffffffcfcfcfcfcfcf0f00000) (by decide +kernel) wg91
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice5 : Slice wd79R wd79G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffffffffffff0fff0fff0f0f00000) (by decide +kernel) wg25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice6 : Slice wd79R wd79G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 110) (qGoal := 0xfffffffffffffffffffcfffcfcf0fcf0) (by decide +kernel) wg92
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice7 : Slice wd79R wd79G (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 46) (qGoal := 0xfffcfffcfcf0fcf0fffcfffcfcf0fcf0) (by decide +kernel) wg93
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice8 : Slice wd79R wd79G (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 54) (qGoal := 0xfcfcfcfcf0f00000fcfcfcfcf0f00000) (by decide +kernel) wg94
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice9 : Slice wd79R wd79G (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfff0fff0f0f00000fff0fff0f0f00000) (by decide +kernel) wg95
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice10 : Slice wd79R wd79G (subcubeFast 42 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 84) (qGoal := 0xfffff0f0fffff0f0f0f00000f0f00000) (by decide +kernel) wg62
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd79R wd79G p.1 p.2) wd79Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd79R wd79G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd79Slice0) (forall_cons (fun _ h => by cases h; exact wd79Slice1) (forall_cons (fun _ h => by cases h; exact wd79Slice2) (forall_cons (fun _ h => by cases h; exact wd79Slice3) (forall_cons (fun _ h => by cases h; exact wd79Slice4) (forall_cons (fun _ h => by cases h; exact wd79Slice5) (forall_cons (fun _ h => by cases h; exact wd79Slice6) (forall_cons (fun _ h => by cases h; exact wd79Slice7) (forall_cons (fun _ h => by cases h; exact wd79Slice8) (forall_cons (fun _ h => by cases h; exact wd79Slice9) (forall_cons (fun _ h => by cases h; exact wd79Slice10) (fun _ h => (List.not_mem_nil h).elim))))))))))))
def wd79Empty : BT (List (List Nat)) := BT.empty
lemma wd79EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G (6 - 1) xs.toFinset) wd79Empty := trivial
def wd79Block6_0Specs : List PoolSpec := [(10,[]),(7,[]),(2,[(1,2,5),(1,0,5),(1,0,2)])]
def wd79Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd79W wd79R wd79Slices wd79Block6_0Specs
def wd79Block6_0 : List NodeSpec := [([9,8,6,1,3,4],[0,1,2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block6_0Ok : checkNodesBT wd79W wd79G wd79Mask wd79Block6_0Pools wd79Autos wd79Empty 6 wd79Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block6_0Mem : ∀ ns ∈ wd79Block6_0, Impossible wd79G 6 (nodeValsBT wd79W ns).toFinset := checkNodesBT_mem (by decide) wd79Pairs wd79WOk (buildPoolsBT_sound wd79SlicesOk) wd79AutosOk wd79EmptyOk wd79Block6_0Ok
def wd79Nodes6 : List NodeSpec := wd79Block6_0
def wd79Bucket6 : BT (List (List Nat)) := buildBucketsBT wd79W wd79Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G 6 xs.toFinset) wd79Bucket6 := buildBucketsBT_of_mem wd79Block6_0Mem
def wd79Block7_0Specs : List PoolSpec := [(10,[]),(2,[(1,0,2),(1,6,5)]),(1,[]),(6,[]),(8,[]),(9,[]),(2,[(1,0,5),(1,0,2)]),(6,[(1,0,5)]),(3,[(1,0,2)]),(2,[(1,0,5),(2,8,2)]),(7,[]),(2,[(1,2,5),(1,0,5)])]
def wd79Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd79W wd79R wd79Slices wd79Block7_0Specs
def wd79Block7_0 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4,5],[]),([8,6,1,2,3,4,5],[0,5,6,7,8],[0]),([7,8,0,1,2,3,4,5],[0,4,5],[]),([10,0,1,2,3,4,5],[0,5,9,3,2],[]),([9,8,0,1,2,3,4],[0,10,11,4,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block7_0Ok : checkNodesBT wd79W wd79G wd79Mask wd79Block7_0Pools wd79Autos wd79Bucket6 7 wd79Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block7_0Mem : ∀ ns ∈ wd79Block7_0, Impossible wd79G 7 (nodeValsBT wd79W ns).toFinset := checkNodesBT_mem (by decide) wd79Pairs wd79WOk (buildPoolsBT_sound wd79SlicesOk) wd79AutosOk wd79Bucket6Ok wd79Block7_0Ok
def wd79Nodes7 : List NodeSpec := wd79Block7_0
def wd79Bucket7 : BT (List (List Nat)) := buildBucketsBT wd79W wd79Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G 7 xs.toFinset) wd79Bucket7 := buildBucketsBT_of_mem wd79Block7_0Mem
def wd79Block8_0Specs : List PoolSpec := [(10,[]),(2,[(1,0,2)]),(1,[(1,0,2)]),(4,[]),(3,[]),(7,[]),(2,[(1,0,5)]),(0,[(1,0,5)]),(1,[(1,0,5)]),(9,[]),(5,[])]
def wd79Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd79W wd79R wd79Slices wd79Block8_0Specs
def wd79Block8_0 : List NodeSpec := [([6,0,1,2,3,4,5],[0,1,2,3,4],[0,1]),([8,0,1,2,3,4,5],[0,5,6,7,8,4,9,10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block8_0Ok : checkNodesBT wd79W wd79G wd79Mask wd79Block8_0Pools wd79Autos wd79Bucket7 8 wd79Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block8_0Mem : ∀ ns ∈ wd79Block8_0, Impossible wd79G 8 (nodeValsBT wd79W ns).toFinset := checkNodesBT_mem (by decide) wd79Pairs wd79WOk (buildPoolsBT_sound wd79SlicesOk) wd79AutosOk wd79Bucket7Ok wd79Block8_0Ok
def wd79Nodes8 : List NodeSpec := wd79Block8_0
def wd79Bucket8 : BT (List (List Nat)) := buildBucketsBT wd79W wd79Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G 8 xs.toFinset) wd79Bucket8 := buildBucketsBT_of_mem wd79Block8_0Mem
def wd79Block9_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(4,[]),(5,[]),(3,[])]
def wd79Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd79W wd79R wd79Slices wd79Block9_0Specs
def wd79Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block9_0Ok : checkNodesBT wd79W wd79G wd79Mask wd79Block9_0Pools wd79Autos wd79Bucket8 9 wd79Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Block9_0Mem : ∀ ns ∈ wd79Block9_0, Impossible wd79G 9 (nodeValsBT wd79W ns).toFinset := checkNodesBT_mem (by decide) wd79Pairs wd79WOk (buildPoolsBT_sound wd79SlicesOk) wd79AutosOk wd79Bucket8Ok wd79Block9_0Ok
def wd79Nodes9 : List NodeSpec := wd79Block9_0
def wd79Bucket9 : BT (List (List Nat)) := buildBucketsBT wd79W wd79Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G 9 xs.toFinset) wd79Bucket9 := buildBucketsBT_of_mem wd79Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bound : Lower wd79R wd79G 10 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 5,2,34),(VAR 6,2,66)]) (by decide +kernel) wd79Bucket9Ok (by decide +kernel)
lemma wg96 : Lower (varsOf 126) 0xfffffffffffffffcfffcfffcfcf0cc00 10 := wd79Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg97 : Lower (varsOf 125) 0xfffffffafffffafafffaffaafafafaa0 10 := carry_of (swaps := [(3, 6), (2, 3), (2, 5), (4, 5), (1, 4), (0, 1)]) (by decide +kernel) wg96
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg99 : Lower (varsOf 59) 0xffffeeeeeeccaa00ffffeeeeeeccaa00 7 := carry_of (swaps := [(5, 6), (3, 4), (1, 2), (0, 1)]) (by decide +kernel) wg89
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg100 : Lower (varsOf 91) 0xffffffccffffffcceeccaa00eeccaa00 7 := carry_of (swaps := [(3, 4), (2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg89
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg101 : Lower (varsOf 107) 0xffeeffeeffccffcceeeeeeeeaa00aa00 7 := carry_of (swaps := [(4, 5), (1, 2), (0, 2)]) (by decide +kernel) wg33
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg102 : Lower (varsOf 115) 0xffffeeeeffffccccffffeeeecccc0000 7 := carry_of (swaps := [(5, 6), (3, 4), (2, 3), (0, 2)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg103 : Lower (varsOf 121) 0xffffffaaffffff00ffffaaaaaa00aa00 7 := carry_of (swaps := [(4, 5), (2, 4), (0, 1)]) (by decide +kernel) wg33
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg104 : Lower (varsOf 122) 0xffffffccffffffccffffcccccccc0000 7 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg105 : Lower (varsOf 115) 0xffffffffffffffffffffeeeeeeeeaaaa 6 := carry_of (swaps := [(3, 4), (3, 5), (5, 6), (2, 6), (0, 1)]) (by decide +kernel) wg37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg106 : Lower (varsOf 122) 0xffffffffffffffccffffffffffccff00 6 := carry_of (swaps := [(2, 5), (3, 4), (1, 3), (0, 1)]) (by decide +kernel) wg37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg107 : Lower (varsOf 51) 0xffffeeeeeeeeaaaaffffeeeeeeeeaaaa 5 := carry_of (swaps := [(5, 6), (3, 4), (1, 2), (0, 1)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg108 : Lower (varsOf 90) 0xffffffccffffffcccccc0000cccc0000 5 := carry_of (swaps := [(1, 3), (3, 5), (4, 5), (4, 6), (0, 6)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg109 : Lower (varsOf 114) 0xffffccccffffccccffffcccccccc0000 5 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg110 : Lower (varsOf 114) 0xffffffffffffffffffffcccccccc0000 5 := carry_of (swaps := [(3, 4), (3, 5), (5, 6), (2, 6), (0, 1)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg111 : Lower (varsOf 90) 0xffffffccffffffccffccff00ffccff00 5 := carry_of (swaps := [(3, 4), (2, 3), (0, 1)]) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg112 : Lower (varsOf 43) 0xeeeeeeeeaa00aa00eeeeeeeeaa00aa00 4 := carry_of (swaps := [(3, 5), (5, 6), (4, 6), (1, 4), (0, 2)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg113 : Lower (varsOf 75) 0xffccffccffccffccaa00aa00aa00aa00 4 := carry_of (swaps := [(4, 5), (1, 4), (1, 3), (2, 3), (0, 2)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg114 : Lower (varsOf 57) 0xffffaaaaaa00aa00ffffaaaaaa00aa00 4 := carry_of (swaps := [(5, 6), (4, 6), (3, 4), (1, 2), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg115 : Lower (varsOf 89) 0xffffff00ffffff00aa00aa00aa00aa00 4 := carry_of (swaps := [(4, 5), (3, 4), (2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg116 : Lower (varsOf 105) 0xffaaffaaff00ff00aaaaaaaaaa00aa00 4 := carry_of (swaps := [(3, 6), (1, 2), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg117 : Lower (varsOf 113) 0xffffaaaaffff0000ffffaaaa00000000 4 := carry_of (swaps := [(5, 6), (3, 4), (2, 4), (1, 2), (0, 1)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg118 : Lower (varsOf 106) 0xffccffccffccffcccccccccc00000000 4 := carry_of (swaps := [(1, 2)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg119 : Lower (varsOf 120) 0xffffff00ffffff00ffff000000000000 4 := carry_of (swaps := [(2, 4)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg120 : Lower (varsOf 50) 0xffffcccccccc0000ffffcccccccc0000 4 := carry_of (swaps := [(0, 1), (3, 4), (5, 6)]) (by decide +kernel) wg5
def wd98R : List Nat := varsOf 123
def wd98G : Nat := 0xffffffeeffffffccffffeeeeeeccaa00
def wd98Pos : List Nat := [9,9,11,11,18,18,19,19,25,25,26,26,33,33,34,34,35,41,42,42,48,48,49,56,56,66,66,67,67,72,72,73,74,80,80,81,81,88,97,97,98,104,104,112]
def wd98Neg : List Nat := [8,1,10,3,16,2,17,3,24,17,24,10,32,1,32,2,3,40,40,10,32,16,17,40,24,64,2,65,3,64,8,65,10,64,16,65,17,24,96,65,96,96,40,96]
def wd98Mask : Nat := fullMask 44
def wd98Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xd8984333cf,0x98984122ca),(0xcccccccccccccccccccccccccccccccc,0x1011e0dccfc,0x1140988ac),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x621e18e0f0f,0x421418e0d05),(0xffff0000ffff0000ffff0000ffff0000,0x83e01f00ff0,0x3401600750),(0xffffffff00000000ffffffff00000000,0xfc001fff000,0xf4000965000),(0xffffffffffffffff0000000000000000,0xffffe000000,0xbcaaa000000)]
def wd98Steps : List (Nat × Nat × Nat) := [(1,0,1),(2,6,3),(1,7,5),(2,6,5),(1,9,3),(1,3,5),(2,11,1),(1,0,2),(1,1,3),(1,0,4),(1,1,5),(1,0,5),(2,17,2),(2,14,5),(1,14,0),(2,20,4),(1,14,4),(1,22,5),(2,23,1),(2,22,5),(1,4,5),(2,14,4),(1,27,5),(1,1,4),(1,29,5),(1,3,4),(2,29,5),(2,26,14),(1,29,2),(2,29,3),(1,35,5),(2,30,1),(0,30,3),(2,30,3),(1,32,3),(2,26,3),(1,37,3)]
def wd98W : BT Decor := buildWiresBT 6 wd98Base wd98Steps
def wd98AutoList : List (List (Nat × Nat)) := [[],[(1,4)],[(0,3),(5,6)],[(0,3),(1,4),(5,6)]]
def wd98Autos : BT (List (Nat × Nat)) := btOfList 2 wd98AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Pairs : goodPairs wd98G wd98Pos wd98Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98BaseOk : ∀ x ∈ wd98Base, faithful wd98Pos wd98Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98WOk : btAll (fun x => faithful wd98Pos wd98Neg x ∧ x.1 < 2^128) wd98W := buildWiresBT_faithful wd98BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd98G = wd98G) wd98Autos := btAll_ofList (autos_of (by decide +kernel))
def wd98SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 8 0,7),some (subcubeFast 2 0,7),some (subcubeFast 1 0,7),some (subcubeFast 0 8,6),some (subcubeFast 0 1,6),some (subcubeFast 64 8,5),some (subcubeFast 33 0,5),some (subcubeFast 9 0,5),some (subcubeFast 1 8,5),some (subcubeFast 32 1,5),some (subcubeFast 80 0,4),some (subcubeFast 48 0,4),some (subcubeFast 40 0,4),some (subcubeFast 66 0,4),some (subcubeFast 34 0,4),some (subcubeFast 18 0,4),some (subcubeFast 10 0,4),some (subcubeFast 17 0,4),some (subcubeFast 3 0,4),some (subcubeFast 73 0,4),some (subcubeFast 41 0,4)]
def wd98Slices : BT (Option (Nat × Nat)) := btOfList 5 wd98SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice0 : Slice wd98R wd98G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 59) (qGoal := 0xffffeeeeeeccaa00ffffeeeeeeccaa00) (by decide +kernel) wg99
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice1 : Slice wd98R wd98G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 91) (qGoal := 0xffffffccffffffcceeccaa00eeccaa00) (by decide +kernel) wg100
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice2 : Slice wd98R wd98G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 107) (qGoal := 0xffeeffeeffccffcceeeeeeeeaa00aa00) (by decide +kernel) wg101
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice3 : Slice wd98R wd98G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 115) (qGoal := 0xffffeeeeffffccccffffeeeecccc0000) (by decide +kernel) wg102
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice4 : Slice wd98R wd98G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffaaffffff00ffffaaaaaa00aa00) (by decide +kernel) wg103
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice5 : Slice wd98R wd98G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffccffffffccffffcccccccc0000) (by decide +kernel) wg104
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice6 : Slice wd98R wd98G (subcubeFast 0 8) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 115) (qGoal := 0xffffffffffffffffffffeeeeeeeeaaaa) (by decide +kernel) wg105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice7 : Slice wd98R wd98G (subcubeFast 0 1) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffffffffffccffffffffffccff00) (by decide +kernel) wg106
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice8 : Slice wd98R wd98G (subcubeFast 64 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 51) (qGoal := 0xffffeeeeeeeeaaaaffffeeeeeeeeaaaa) (by decide +kernel) wg107
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice9 : Slice wd98R wd98G (subcubeFast 33 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffcccccc0000cccc0000) (by decide +kernel) wg108
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice10 : Slice wd98R wd98G (subcubeFast 9 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 114) (qGoal := 0xffffccccffffccccffffcccccccc0000) (by decide +kernel) wg109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice11 : Slice wd98R wd98G (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 114) (qGoal := 0xffffffffffffffffffffcccccccc0000) (by decide +kernel) wg110
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice12 : Slice wd98R wd98G (subcubeFast 32 1) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffccffccff00ffccff00) (by decide +kernel) wg111
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice13 : Slice wd98R wd98G (subcubeFast 80 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 43) (qGoal := 0xeeeeeeeeaa00aa00eeeeeeeeaa00aa00) (by decide +kernel) wg112
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice14 : Slice wd98R wd98G (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 75) (qGoal := 0xffccffccffccffccaa00aa00aa00aa00) (by decide +kernel) wg113
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice15 : Slice wd98R wd98G (subcubeFast 40 0) 4 := slice_fast_direct (zDead := 1) (qRoots := varsOf 82) (qGoal := 0xffffccccffffcccccccc0000cccc0000) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice16 : Slice wd98R wd98G (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffffaaaaaa00aa00ffffaaaaaa00aa00) (by decide +kernel) wg114
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice17 : Slice wd98R wd98G (subcubeFast 34 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 89) (qGoal := 0xffffff00ffffff00aa00aa00aa00aa00) (by decide +kernel) wg115
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice18 : Slice wd98R wd98G (subcubeFast 18 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 105) (qGoal := 0xffaaffaaff00ff00aaaaaaaaaa00aa00) (by decide +kernel) wg116
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice19 : Slice wd98R wd98G (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffaaaaffff0000ffffaaaa00000000) (by decide +kernel) wg117
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice20 : Slice wd98R wd98G (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 106) (qGoal := 0xffccffccffccffcccccccccc00000000) (by decide +kernel) wg118
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice21 : Slice wd98R wd98G (subcubeFast 3 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffff00ffffff00ffff000000000000) (by decide +kernel) wg119
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice22 : Slice wd98R wd98G (subcubeFast 73 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 50) (qGoal := 0xffffcccccccc0000ffffcccccccc0000) (by decide +kernel) wg120
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Slice23 : Slice wd98R wd98G (subcubeFast 41 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 82) (qGoal := 0xffffccccffffcccccccc0000cccc0000) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd98R wd98G p.1 p.2) wd98Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd98R wd98G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd98Slice0) (forall_cons (fun _ h => by cases h; exact wd98Slice1) (forall_cons (fun _ h => by cases h; exact wd98Slice2) (forall_cons (fun _ h => by cases h; exact wd98Slice3) (forall_cons (fun _ h => by cases h; exact wd98Slice4) (forall_cons (fun _ h => by cases h; exact wd98Slice5) (forall_cons (fun _ h => by cases h; exact wd98Slice6) (forall_cons (fun _ h => by cases h; exact wd98Slice7) (forall_cons (fun _ h => by cases h; exact wd98Slice8) (forall_cons (fun _ h => by cases h; exact wd98Slice9) (forall_cons (fun _ h => by cases h; exact wd98Slice10) (forall_cons (fun _ h => by cases h; exact wd98Slice11) (forall_cons (fun _ h => by cases h; exact wd98Slice12) (forall_cons (fun _ h => by cases h; exact wd98Slice13) (forall_cons (fun _ h => by cases h; exact wd98Slice14) (forall_cons (fun _ h => by cases h; exact wd98Slice15) (forall_cons (fun _ h => by cases h; exact wd98Slice16) (forall_cons (fun _ h => by cases h; exact wd98Slice17) (forall_cons (fun _ h => by cases h; exact wd98Slice18) (forall_cons (fun _ h => by cases h; exact wd98Slice19) (forall_cons (fun _ h => by cases h; exact wd98Slice20) (forall_cons (fun _ h => by cases h; exact wd98Slice21) (forall_cons (fun _ h => by cases h; exact wd98Slice22) (forall_cons (fun _ h => by cases h; exact wd98Slice23) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))
def wd98Empty : BT (List (List Nat)) := BT.empty
lemma wd98EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G (5 - 1) xs.toFinset) wd98Empty := trivial
def wd98Block5_0Specs : List PoolSpec := [(2,[]),(18,[]),(17,[])]
def wd98Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd98W wd98R wd98Slices wd98Block5_0Specs
def wd98Block5_0 : List NodeSpec := [([24,0,2,3,4,5],[],[]),([31,30,14,0,2,5],[0],[]),([31,32,14,0,2,5],[],[]),([26,11,29,14,0,2],[1,2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block5_0Ok : checkNodesBT wd98W wd98G wd98Mask wd98Block5_0Pools wd98Autos wd98Empty 5 wd98Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block5_0Mem : ∀ ns ∈ wd98Block5_0, Impossible wd98G 5 (nodeValsBT wd98W ns).toFinset := checkNodesBT_mem (by decide) wd98Pairs wd98WOk (buildPoolsBT_sound wd98SlicesOk) wd98AutosOk wd98EmptyOk wd98Block5_0Ok
def wd98Nodes5 : List NodeSpec := wd98Block5_0
def wd98Bucket5 : BT (List (List Nat)) := buildBucketsBT wd98W wd98Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G 5 xs.toFinset) wd98Bucket5 := buildBucketsBT_of_mem wd98Block5_0Mem
def wd98Block6_0Specs : List PoolSpec := [(5,[]),(2,[(1,0,5),(2,17,2)]),(3,[(1,1,3),(2,14,5)]),(2,[(1,14,0),(2,20,4)]),(0,[]),(2,[]),(12,[]),(4,[]),(17,[]),(18,[]),(2,[(1,4,5),(2,26,14)]),(0,[(1,1,4),(2,29,3)]),(16,[]),(1,[(1,29,5),(2,30,3)]),(13,[]),(4,[(1,4,5),(2,26,3)])]
def wd98Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd98W wd98R wd98Slices wd98Block6_0Specs
def wd98Block6_0 : List NodeSpec := [([8,0,1,2,3,4,5],[],[]),([10,0,1,2,3,4,5],[],[]),([12,6,0,2,3,4,5],[0],[]),([14,18,0,1,3,4,5],[1],[]),([19,17,0,1,2,3,4],[0,2],[]),([21,14,0,1,2,3,5],[3],[]),([23,0,1,2,3,4,5],[],[0,1]),([25,0,1,2,3,4,5],[],[]),([26,22,0,1,2,3,5],[4],[]),([28,0,1,2,3,4,5],[],[]),([30,14,0,2,3,4,5],[5],[0,2]),([32,14,0,2,3,4,5],[5],[0]),([31,29,14,0,2,5],[6,5,7],[0,1]),([11,29,14,0,2,4,5],[8],[0,1,2]),([26,29,14,0,2,3,5],[9],[0,1]),([33,0,1,2,3,4,5],[10],[]),([36,0,1,2,3,4,5],[11],[1]),([26,35,0,1,2,3,5],[11],[]),([37,30,0,2,3,4,5],[10,12,8],[]),([38,30,0,1,2,4,5],[10],[1]),([39,0,1,2,4,5],[],[]),([39,30,0,1,2,4,5],[5],[]),([39,0,1,2,3,4,5],[],[]),([31,30,0,1,2,3,5],[5],[0]),([37,29,0,2,3,4,5],[8],[]),([39,29,0,1,2,4,5],[13],[]),([40,0,1,2,3,4,5],[],[]),([31,32,0,1,2,3,5],[],[0]),([26,11,29,0,1,2,3],[14],[0]),([37,26,29,0,2,3,5],[7],[]),([41,29,0,1,2,3,5],[15],[]),([39,26,0,1,2,4,5],[11],[]),([42,0,1,2,3,4,5],[10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block6_0Ok : checkNodesBT wd98W wd98G wd98Mask wd98Block6_0Pools wd98Autos wd98Bucket5 6 wd98Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block6_0Mem : ∀ ns ∈ wd98Block6_0, Impossible wd98G 6 (nodeValsBT wd98W ns).toFinset := checkNodesBT_mem (by decide) wd98Pairs wd98WOk (buildPoolsBT_sound wd98SlicesOk) wd98AutosOk wd98Bucket5Ok wd98Block6_0Ok
def wd98Nodes6 : List NodeSpec := wd98Block6_0
def wd98Bucket6 : BT (List (List Nat)) := buildBucketsBT wd98W wd98Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G 6 xs.toFinset) wd98Bucket6 := buildBucketsBT_of_mem wd98Block6_0Mem
def wd98Block7_0Specs : List PoolSpec := [(21,[]),(12,[]),(3,[]),(6,[]),(0,[]),(8,[(1,0,1)]),(2,[]),(7,[]),(4,[(1,3,5)]),(0,[(1,0,1)]),(10,[]),(3,[(1,1,3)]),(2,[(1,0,2)]),(9,[]),(1,[(1,1,3)]),(2,[(1,0,4)]),(1,[(1,1,5)]),(4,[(1,0,4)]),(8,[]),(2,[(1,0,5),(2,17,2)]),(4,[(1,0,5),(2,17,2)]),(22,[]),(0,[(1,1,3)]),(2,[(1,0,5)]),(20,[]),(5,[(1,1,3)]),(2,[(1,0,1)]),(5,[]),(14,[]),(17,[]),(18,[]),(2,[(1,14,4)]),(5,[(1,1,3),(2,14,4)]),(1,[]),(2,[(1,4,5)]),(15,[]),(19,[]),(1,[(1,29,2)]),(0,[(1,1,4),(2,29,3)]),(4,[(1,29,5)]),(16,[]),(0,[(1,1,4)]),(4,[(1,3,4)]),(13,[]),(23,[]),(2,[(1,4,5),(2,26,14)]),(1,[(3,1,5)]),(0,[(3,1,4)])]
def wd98Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd98W wd98R wd98Slices wd98Block7_0Specs
def wd98Block7_0 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4],[0]),([9,0,1,2,3,4,5],[0,1,5,2,6],[0]),([11,6,0,1,2,3,4,5],[0,7,8,9],[0]),([14,13,0,1,2,3,4,5],[10,3,11,12],[]),([14,15,0,1,2,3,4,5],[13,7,14,15],[]),([16,15,0,1,2,3,4,5],[13,7,16,17],[]),([18,0,1,3,4,5],[1,18,19,20],[0]),([14,17,0,1,2,3,4,5],[21,7,11,22,23],[0]),([20,14,0,1,2,3,4,5],[24,0,14,25,7,26],[0]),([22,0,1,2,3,4,5],[27,7,28,2,3,29,30,4,14],[0]),([22,14,0,1,2,3,4,5],[28,30,29,31],[]),([27,0,1,2,3,4,5],[30,14,32,7,2,3,4],[0,2]),([29,14,0,2,3,4,5],[31,14,29,1,30],[0]),([26,14,0,1,2,3,4,5],[30,22,33,34],[0,3,1,2]),([34,29,0,1,2,3,4,5],[35,29,13,1,36,37],[]),([22,29,0,1,2,3,4,5],[28,29,30,14],[]),([35,0,1,2,3,4,5],[29,31,38,27,7,2,3],[0,3]),([30,0,1,2,3,4,5],[6,27,7,39,2,3,40,29,16,41],[0,2]),([30,29,0,1,2,3,4,5],[40,29,31,16],[0]),([32,0,1,2,3,4,5],[29,27,7,2,3,6,41],[0]),([31,29,0,1,2,3,5],[42,31,1,28,29],[0,1]),([11,29,0,1,2,3,4,5],[29,43,8,41],[0,1,2]),([26,29,0,1,2,3,5],[39,41,44,18,1,29],[0,1]),([30,26,0,1,2,3,4,5],[40,34,29,39,41],[0]),([37,0,1,2,3,4,5],[39,45,46,27,7,2,3,47],[0,1,2,3]),([37,26,0,1,2,3,4,5],[39,47,33],[0,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block7_0Ok : checkNodesBT wd98W wd98G wd98Mask wd98Block7_0Pools wd98Autos wd98Bucket6 7 wd98Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block7_0Mem : ∀ ns ∈ wd98Block7_0, Impossible wd98G 7 (nodeValsBT wd98W ns).toFinset := checkNodesBT_mem (by decide) wd98Pairs wd98WOk (buildPoolsBT_sound wd98SlicesOk) wd98AutosOk wd98Bucket6Ok wd98Block7_0Ok
def wd98Nodes7 : List NodeSpec := wd98Block7_0
def wd98Bucket7 : BT (List (List Nat)) := buildBucketsBT wd98W wd98Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G 7 xs.toFinset) wd98Bucket7 := buildBucketsBT_of_mem wd98Block7_0Mem
def wd98Block8_0Specs : List PoolSpec := [(12,[]),(4,[]),(3,[(1,0,1)]),(11,[]),(0,[(1,0,1)]),(5,[]),(2,[(1,0,1)]),(8,[]),(10,[]),(2,[(1,0,2)]),(3,[]),(4,[(1,0,2)]),(9,[]),(7,[]),(2,[(1,0,4)]),(4,[(1,0,4)]),(0,[(1,0,4)]),(1,[]),(22,[]),(2,[(1,0,5)]),(0,[]),(4,[(1,0,5)]),(2,[]),(5,[(1,1,3)]),(3,[(1,1,3)]),(1,[(1,1,3)]),(0,[(1,1,3)]),(18,[]),(6,[]),(3,[(1,1,4)]),(2,[(1,14,4)]),(0,[(1,1,4)]),(17,[]),(4,[(1,29,5)]),(2,[(1,4,5)]),(23,[])]
def wd98Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd98W wd98R wd98Slices wd98Block8_0Specs
def wd98Block8_0 : List NodeSpec := [([6,0,1,2,3,4,5],[0,1,2,3,4,5,6],[0]),([13,0,1,2,3,4,5],[0,7,8,9,10,11],[0]),([15,0,1,2,3,4,5],[12,13,3,8,14,15,16,17],[0,1]),([17,0,1,2,3,4,5],[18,0,19,20,10,21],[0]),([14,0,1,2,3,4,5],[22,1,23,24,25,26,27,13,28],[0,2,1,3]),([29,0,1,2,3,4,5],[0,1,12,29,30,31,17,32,28],[0,2,3]),([26,0,1,2,3,4,5],[18,0,7,33,34,20,17,35],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block8_0Ok : checkNodesBT wd98W wd98G wd98Mask wd98Block8_0Pools wd98Autos wd98Bucket7 8 wd98Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block8_0Mem : ∀ ns ∈ wd98Block8_0, Impossible wd98G 8 (nodeValsBT wd98W ns).toFinset := checkNodesBT_mem (by decide) wd98Pairs wd98WOk (buildPoolsBT_sound wd98SlicesOk) wd98AutosOk wd98Bucket7Ok wd98Block8_0Ok
def wd98Nodes8 : List NodeSpec := wd98Block8_0
def wd98Bucket8 : BT (List (List Nat)) := buildBucketsBT wd98W wd98Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G 8 xs.toFinset) wd98Bucket8 := buildBucketsBT_of_mem wd98Block8_0Mem
def wd98Block9_0Specs : List PoolSpec := [(4,[]),(5,[]),(3,[]),(2,[]),(1,[]),(0,[])]
def wd98Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd98W wd98R wd98Slices wd98Block9_0Specs
def wd98Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0,2,1,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block9_0Ok : checkNodesBT wd98W wd98G wd98Mask wd98Block9_0Pools wd98Autos wd98Bucket8 9 wd98Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Block9_0Mem : ∀ ns ∈ wd98Block9_0, Impossible wd98G 9 (nodeValsBT wd98W ns).toFinset := checkNodesBT_mem (by decide) wd98Pairs wd98WOk (buildPoolsBT_sound wd98SlicesOk) wd98AutosOk wd98Bucket8Ok wd98Block9_0Ok
def wd98Nodes9 : List NodeSpec := wd98Block9_0
def wd98Bucket9 : BT (List (List Nat)) := buildBucketsBT wd98W wd98Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd98G 9 xs.toFinset) wd98Bucket9 := buildBucketsBT_of_mem wd98Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd98Bound : Lower wd98R wd98G 10 := lower_of_forestBT (essPairs := [(VAR 0,8,9),(VAR 1,16,18),(VAR 3,1,9),(VAR 4,2,18),(VAR 5,1,33),(VAR 6,2,66)]) (by decide +kernel) wd98Bucket9Ok (by decide +kernel)
lemma wg121 : Lower (varsOf 123) 0xffffffeeffffffccffffeeeeeeccaa00 10 := wd98Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg122 : Lower (varsOf 126) 0xfffffffcfffffcfcfffcffccfcfcf000 10 := carry_of (swaps := [(4, 6), (1, 4), (2, 5), (3, 5), (0, 3)]) (by decide +kernel) wg121
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg123 : Lower (varsOf 121) 0xffffffaaffffffaaffaaffaaffaaaa00 8 := carry_of (swaps := [(3, 6), (2, 5), (1, 4), (0, 1)]) (by decide +kernel) wg65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg124 : Lower (varsOf 125) 0xfffffffafffffffafffafffaffaaaa00 9 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) wg123
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg125 : Lower (varsOf 119) 0xfffffefefffffefefefeeeeefefea0a0 9 := carry_of (swaps := [(3, 6), (1, 3), (1, 5), (2, 5), (2, 4), (0, 4)]) (by decide +kernel) wg124
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg126 : Lower (varsOf 93) 0xfffffffafffffffafaf0aa00faf0aa00 8 := carry_of (swaps := [(0, 1)]) (by decide +kernel) wg83
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg127 : Lower (varsOf 125) 0xfffffffafffffffafffafffafaf0aa00 9 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,1,33)]) (by decide +kernel) wg126
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg128 : Lower (varsOf 123) 0xffffffeeffffeeeeffeeffeeeeeeaa00 9 := carry_of (swaps := [(2, 5), (1, 2), (3, 6), (3, 4), (0, 4)]) (by decide +kernel) wg127
def wd1R : List Nat := varsOf 127
def wd1G : Nat := 0xfffffffefffffefefffeffeefefefaa0
def wd1Pos : List Nat := [5,5,7,7,9,9,11,11,12,12,14,14,17,17,18,18,19,20,20,22,25,26,26,28,33,33,34,34,35,37,38,38,40,40,42,44,49,50,52,52,56,56,65,65,66,66,67,68,68,70,73,74,74,76,80,80,88,88,97,98,100,100,104,104,112,112]
def wd1Neg : List Nat := [4,1,6,3,8,1,10,3,8,4,10,6,16,1,16,2,3,16,4,6,24,24,10,24,32,1,32,2,3,36,36,6,32,8,10,36,48,48,48,36,48,24,64,1,64,2,3,64,4,6,72,72,10,72,64,16,72,24,96,96,96,36,96,72,96,48]
def wd1Mask : Nat := fullMask 66
def wd1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4044c10331130ff,0x4800120120aa),(0xcccccccccccccccccccccccccccccccc,0x81a7024dc69cccc,0x12600498498ccc),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x302380c8e08e0f0f,0x20030088e00c0a05),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc33c030f00f00ff0,0x833c020600f00550),(0xffff0000ffff0000ffff0000ffff0000,0x303c003f000fff000,0x20280037000b25000),(0xffffffff00000000ffffffff00000000,0x3fc0003ffff000000,0x37c0001f965000000),(0xffffffffffffffff0000000000000000,0x3fffffc0000000000,0x1dd6c940000000000)]
def wd1Steps : List (Nat × Nat × Nat) := [(1,2,3)]
def wd1W : BT Decor := buildWiresBT 3 wd1Base wd1Steps
def wd1AutoList : List (List (Nat × Nat)) := [[],[(4,6)]]
def wd1Autos : BT (List (Nat × Nat)) := btOfList 1 wd1AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Pairs : goodPairs wd1G wd1Pos wd1Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1BaseOk : ∀ x ∈ wd1Base, faithful wd1Pos wd1Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1WOk : btAll (fun x => faithful wd1Pos wd1Neg x ∧ x.1 < 2^128) wd1W := buildWiresBT_faithful wd1BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd1G = wd1G) wd1Autos := btAll_ofList (autos_of (by decide +kernel))
def wd1SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,10),some (subcubeFast 32 0,10),some (subcubeFast 16 0,10),some (subcubeFast 2 0,10),some (subcubeFast 1 0,10),some (subcubeFast 8 0,9),some (subcubeFast 4 0,9)]
def wd1Slices : BT (Option (Nat × Nat)) := btOfList 3 wd1SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice0 : Slice wd1R wd1G (subcubeFast 64 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 63) (qGoal := 0xfffeffeefefefaa0fffeffeefefefaa0) (by decide +kernel) wg56
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice1 : Slice wd1R wd1G (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 95) (qGoal := 0xfffffefefffffefefefefaa0fefefaa0) (by decide +kernel) wg77
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice2 : Slice wd1R wd1G (subcubeFast 16 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 111) (qGoal := 0xfffefffefefefefeffeeffeefaa0faa0) (by decide +kernel) wg78
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice3 : Slice wd1R wd1G (subcubeFast 2 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 125) (qGoal := 0xfffffffafffffafafffaffaafafafaa0) (by decide +kernel) wg97
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice4 : Slice wd1R wd1G (subcubeFast 1 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 126) (qGoal := 0xfffffffcfffffcfcfffcffccfcfcf000) (by decide +kernel) wg122
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice5 : Slice wd1R wd1G (subcubeFast 8 0) 9 := slice_fast_direct (zDead := 0) (qRoots := varsOf 119) (qGoal := 0xfffffefefffffefefefeeeeefefea0a0) (by decide +kernel) wg125
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice6 : Slice wd1R wd1G (subcubeFast 4 0) 9 := slice_fast_direct (zDead := 0) (qRoots := varsOf 123) (qGoal := 0xffffffeeffffeeeeffeeffeeeeeeaa00) (by decide +kernel) wg128
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd1R wd1G p.1 p.2) wd1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd1R wd1G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd1Slice0) (forall_cons (fun _ h => by cases h; exact wd1Slice1) (forall_cons (fun _ h => by cases h; exact wd1Slice2) (forall_cons (fun _ h => by cases h; exact wd1Slice3) (forall_cons (fun _ h => by cases h; exact wd1Slice4) (forall_cons (fun _ h => by cases h; exact wd1Slice5) (forall_cons (fun _ h => by cases h; exact wd1Slice6) (fun _ h => (List.not_mem_nil h).elim))))))))
def wd1Empty : BT (List (List Nat)) := BT.empty
lemma wd1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G (10 - 1) xs.toFinset) wd1Empty := trivial
def wd1Block10_0Specs : List PoolSpec := [(4,[(1,2,3)]),(5,[]),(1,[(1,2,3)]),(2,[(1,2,3)]),(0,[(1,2,3)]),(3,[(1,2,3)]),(6,[])]
def wd1Block10_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd1W wd1R wd1Slices wd1Block10_0Specs
def wd1Block10_0 : List NodeSpec := [([7,0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block10_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block10_0Pools wd1Autos wd1Empty 10 wd1Block10_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block10_0Mem : ∀ ns ∈ wd1Block10_0, Impossible wd1G 10 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1EmptyOk wd1Block10_0Ok
def wd1Nodes10 : List NodeSpec := wd1Block10_0
def wd1Bucket10 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 10 xs.toFinset) wd1Bucket10 := buildBucketsBT_of_mem wd1Block10_0Mem
def wd1Block11_0Specs : List PoolSpec := [(4,[]),(3,[]),(2,[]),(1,[]),(0,[]),(5,[]),(6,[])]
def wd1Block11_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd1W wd1R wd1Slices wd1Block11_0Specs
def wd1Block11_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block11_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block11_0Pools wd1Autos wd1Bucket10 11 wd1Block11_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block11_0Mem : ∀ ns ∈ wd1Block11_0, Impossible wd1G 11 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket10Ok wd1Block11_0Ok
def wd1Nodes11 : List NodeSpec := wd1Block11_0
def wd1Bucket11 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket11Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 11 xs.toFinset) wd1Bucket11 := buildBucketsBT_of_mem wd1Block11_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bound : Lower wd1R wd1G 12 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,16,18),(VAR 2,1,5),(VAR 3,1,9),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd1Bucket11Ok (by decide +kernel)
lemma wg129 : Lower (varsOf 127) 0xfffffffefffffefefffeffeefefefaa0 12 := wd1Bound
lemma rootNBound : Lower (varsOf 127) 0xfffffffefffffefefffeffeefefefaa0 12 := wg129
end Small
namespace Relate
def insertRow (r : Small.Row) : Wide.Row :=
  ⟨(0 + ((r.val / 1) % 2) * 1 + ((r.val / 2) % 2) * 4 + ((r.val / 4) % 2) * 8 + ((r.val / 8) % 2) * 16 + ((r.val / 16) % 2) * 32 + ((r.val / 32) % 2) * 64 + ((r.val / 64) % 2) * 128) % 256, Nat.mod_lt _ (by decide)⟩
def project (w : Wide.Wire) : Small.Wire := fun r => w (insertRow r)
lemma avail {b : List Wide.Wire} {v : Wide.Wire} (h : Wide.Avail b v) :
    Small.Avail (b.map project) (project v) := by
  rcases h with h | ⟨k, rfl⟩ | h
  · exact Or.inl (List.mem_map_of_mem h)
  · exact Or.inr (Or.inl ⟨k,rfl⟩)
  · exact Or.inr (Or.inr (List.mem_map_of_mem (f := project) h))
lemma reach {roots b : List Wide.Wire} {n : Nat} (h : Wide.Reach roots n b) :
    Small.Reach (roots.map project) n (b.map project) := by
  induction n generalizing b with
  | zero => change b = roots at h; rw [h]; rfl
  | succ n ih =>
    obtain ⟨op,bank,a,b,hr,ha,hb,rfl⟩ := h
    refine ⟨op, bank.map project, project a, project b, ih hr, avail ha, avail hb, ?_⟩
    cases op <;> rfl
lemma liftPins : Wide.Lower (Wide.varsOf 255) 0xfffffffffffffffefffffffffffefffefffffffefffffefefffefffeffaaaa00 13 := by
  have bound : Wide.Lower (Wide.varsOf 253) 0xfffffffffffffffafffffffffffafffafffffffafffffafafffafffaffaaaa00 12 := by
    intro n bank hr ha
    have proots : (((Wide.varsOf 253).map Wide.obs).map project) = (Small.varsOf 127).map Small.obs := by
      change [_,_,_,_,_,_,_] = [_,_,_,_,_,_,_]
      repeat' apply congrArg₂ List.cons
      all_goals first | rfl | funext r; revert r; decide +kernel
    have target : project (Wide.obs 0xfffffffffffffffafffffffffffafffafffffffafffffafafffafffaffaaaa00) = Small.obs 0xfffffffefffffefefffeffeefefefaa0 := by funext r; revert r; decide +kernel
    have r := reach hr
    have a := avail ha
    rw [proots] at r
    rw [target] at a
    exact Small.rootNBound n _ r a
  exact Wide.lift_of (z := 2) (o := 0) (essPairs := [(Wide.VAR 1,32,34)]) (by decide +kernel) bound
end Relate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 3 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 5 && x 7)
def onWit : List Gate := [⟨.or, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩]

theorem onWitBasis : ∀ g ∈ onWit,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [onWit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onWitCorrect : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨onWit, 21⟩ (List.ofFn x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

theorem onFinal :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hfit _hone hev
  have hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (hev y).trans (onGraphCorrect y).symm
  have hrow : ∀ r : Wide.Row, f (Wide.evalInput r) = (0xfffffffffffffffefffffffffffefffefffffffefffffefefffefffeffaaaa00 : Nat).testBit r.val := by decide +kernel
  have hw : ∀ r : Wide.Row, Circuit.eval ⟨onWit, 21⟩ (List.ofFn (Wide.evalInput r)) = (0xfffffffffffffffefffffffffffefffefffffffefffffefefffefffeffaaaa00 : Nat).testBit r.val :=
    fun r => (onWitCorrect (Wide.evalInput r)).trans (hrow r)
  obtain ⟨gs, out, hg, hlen, hev⟩ := Wide.replace_of_lower (0xfffffffffffffffefffffffffffefffefffffffefffffefefffefffeffaaaa00 : Nat) (by decide) (by decide) (by decide)
    13 Relate.liftPins onWit 21 (by decide) onWitBasis f hrow hw gates o hfit hf
  exact ⟨gs, out, hg, hlen, fun x => (hev x).trans (onGraphCorrect x)⟩
end PEqualNP.Outside.L_meta_121262

theorem PEqualNP.Outside.L_meta_121262 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_121262.onFinal
