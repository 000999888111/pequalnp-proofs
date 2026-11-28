import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_56037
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


def wd4R : List Nat := varsOf 104
def wd4G : Nat := 0xffffffffff00ff00ff00ff0000000000
def wd4Pos : List Nat := [40,40,72,72,96,96]
def wd4Neg : List Nat := [32,8,64,8,64,32]
def wd4Mask : Nat := fullMask 6
def wd4Base : List Decor := [(0xff00ff00ff00ff00ff00ff00ff00ff00,0xf,0xa),(0xffffffff00000000ffffffff00000000,0x33,0x21),(0xffffffffffffffff0000000000000000,0x3c,0x14)]
def wd4Steps : List (Nat × Nat × Nat) := []
def wd4W : BT Decor := buildWiresBT 2 wd4Base wd4Steps
def wd4AutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(3,6)],[(5,6)],[(3,5),(5,6)],[(3,6),(5,6)]]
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
lemma wd4Bound : Lower wd4R wd4G 4 := lower_of_forestBT (essPairs := [(VAR 3,32,40),(VAR 5,8,40),(VAR 6,8,72)]) (by decide +kernel) wd4Bucket3Ok (by decide +kernel)
lemma wg5 : Lower (varsOf 104) 0xffffffffff00ff00ff00ff0000000000 4 := wd4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg6 : Lower (varsOf 120) 0xffffffffffffff00ff00ff0000000000 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,64,80)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg7 : Lower (varsOf 75) 0xffeeffeeffeeffeecc00cc00cc00cc00 5 := carry_of (swaps := [(1, 4), (1, 3), (3, 5), (2, 5), (0, 2)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg8 : Lower (varsOf 83) 0xffffeeeeffffeeeeaaaa0000aaaa0000 5 := carry_of (swaps := [(1, 3), (1, 4), (4, 5), (2, 5), (0, 2)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg9 : Lower (varsOf 89) 0xffffffaaffffffaaaaaa0000aaaa0000 5 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (1, 2), (0, 1)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg10 : Lower (varsOf 90) 0xffffffccffffffcccc00cc00cc00cc00 5 := carry_of (swaps := [(3, 5), (2, 5), (1, 2)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg11 : Lower (varsOf 81) 0xffffaaaaffffaaaaaaaa0000aaaa0000 4 := carry_of (swaps := [(4, 5), (2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg12 : Lower (varsOf 74) 0xffccffccffccffcccc00cc00cc00cc00 4 := carry_of (swaps := [(3, 5), (4, 5), (2, 4), (1, 2)]) (by decide +kernel) wg5
def wd3R : List Nat := varsOf 91
def wd3G : Nat := 0xffffffeeffffffeeeeaacc00eeaacc00
def wd3Pos : List Nat := [10,10,11,11,17,17,19,19,25,25,26,26,65,65,66,66,67,72,72,73,80,80,82,88]
def wd3Neg : List Nat := [8,2,9,3,16,1,18,3,24,9,24,18,64,1,64,2,3,64,8,9,64,16,18,24]
def wd3Mask : Nat := fullMask 24
def wd3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x933fc,0x922ac),(0xcccccccccccccccccccccccccccccccc,0x41cccf,0x4188ca),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x8e0f0f,0x8c0705),(0xffff0000ffff0000ffff0000ffff0000,0xf00ff0,0xe00d50),(0xffffffffffffffff0000000000000000,0xfff000,0x125000)]
def wd3Steps : List (Nat × Nat × Nat) := [(1,0,1),(0,5,4),(1,6,2),(1,1,4),(1,0,4),(1,5,4),(2,10,2),(2,5,4),(3,5,4),(2,9,0),(2,9,1),(2,9,3),(1,14,1),(2,17,2)]
def wd3W : BT Decor := buildWiresBT 5 wd3Base wd3Steps
def wd3AutoList : List (List (Nat × Nat)) := [[],[(0,4)],[(1,3)],[(0,1),(3,4)],[(0,3),(1,4)],[(0,4),(1,3)],[(0,1),(1,4),(3,4)],[(0,3),(3,4),(1,4)]]
def wd3Autos : BT (List (Nat × Nat)) := btOfList 3 wd3AutoList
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
def wd3SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 0,5),some (subcubeFast 8 0,5),some (subcubeFast 2 0,5),some (subcubeFast 1 0,5),some (subcubeFast 10 0,4),some (subcubeFast 17 0,4)]
def wd3Slices : BT (Option (Nat × Nat)) := btOfList 3 wd3SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice0 : Slice wd3R wd3G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 75) (qGoal := 0xffeeffeeffeeffeecc00cc00cc00cc00) (by decide +kernel) wg7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice1 : Slice wd3R wd3G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 83) (qGoal := 0xffffeeeeffffeeeeaaaa0000aaaa0000) (by decide +kernel) wg8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice2 : Slice wd3R wd3G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 89) (qGoal := 0xffffffaaffffffaaaaaa0000aaaa0000) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice3 : Slice wd3R wd3G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffcccc00cc00cc00cc00) (by decide +kernel) wg10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice4 : Slice wd3R wd3G (subcubeFast 10 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 81) (qGoal := 0xffffaaaaffffaaaaaaaa0000aaaa0000) (by decide +kernel) wg11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Slice5 : Slice wd3R wd3G (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 74) (qGoal := 0xffccffccffccffcccc00cc00cc00cc00) (by decide +kernel) wg12
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd3R wd3G p.1 p.2) wd3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd3R wd3G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd3Slice0) (forall_cons (fun _ h => by cases h; exact wd3Slice1) (forall_cons (fun _ h => by cases h; exact wd3Slice2) (forall_cons (fun _ h => by cases h; exact wd3Slice3) (forall_cons (fun _ h => by cases h; exact wd3Slice4) (forall_cons (fun _ h => by cases h; exact wd3Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
def wd3Empty : BT (List (List Nat)) := BT.empty
lemma wd3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G (3 - 1) xs.toFinset) wd3Empty := trivial
def wd3Block3_0Specs : List PoolSpec := []
def wd3Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd3W wd3R wd3Slices wd3Block3_0Specs
def wd3Block3_0 : List NodeSpec := [([8,7,0,3],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block3_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block3_0Pools wd3Autos wd3Empty 3 wd3Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block3_0Mem : ∀ ns ∈ wd3Block3_0, Impossible wd3G 3 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3EmptyOk wd3Block3_0Ok
def wd3Nodes3 : List NodeSpec := wd3Block3_0
def wd3Bucket3 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 3 xs.toFinset) wd3Bucket3 := buildBucketsBT_of_mem wd3Block3_0Mem
def wd3Block4_0Specs : List PoolSpec := []
def wd3Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd3W wd3R wd3Slices wd3Block4_0Specs
def wd3Block4_0 : List NodeSpec := [([7,0,1,3,4],[],[0]),([9,6,1,2,3],[],[3]),([11,0,1,3,4],[],[]),([18,0,1,3,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block4_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block4_0Pools wd3Autos wd3Bucket3 4 wd3Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block4_0Mem : ∀ ns ∈ wd3Block4_0, Impossible wd3G 4 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3Bucket3Ok wd3Block4_0Ok
def wd3Nodes4 : List NodeSpec := wd3Block4_0
def wd3Bucket4 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 4 xs.toFinset) wd3Bucket4 := buildBucketsBT_of_mem wd3Block4_0Mem
def wd3Block5_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[]),(5,[])]
def wd3Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd3W wd3R wd3Slices wd3Block5_0Specs
def wd3Block5_0 : List NodeSpec := [([6,0,1,2,3,4],[0,1,2,3],[0,3]),([10,0,1,2,3,4],[2,3],[0,3]),([12,0,1,2,3,4],[],[]),([13,0,1,2,3,4],[],[]),([9,5,1,2,3,4],[0,4],[0]),([14,9,1,2,3,4],[4],[]),([15,0,1,2,3,4],[],[]),([16,0,1,2,4],[],[]),([16,9,0,1,2,4],[4],[]),([17,0,1,2,3,4],[2],[0])]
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
def wd3Block6_0Specs : List PoolSpec := [(4,[]),(5,[]),(2,[]),(1,[])]
def wd3Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd3W wd3R wd3Slices wd3Block6_0Specs
def wd3Block6_0 : List NodeSpec := [([5,0,1,2,3,4],[0,1],[0,3]),([9,0,1,2,3,4],[1,2,3],[0,2]),([14,0,1,2,3,4],[1,2,3],[0,2])]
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
def wd3Block7_0Specs : List PoolSpec := [(5,[]),(4,[])]
def wd3Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd3W wd3R wd3Slices wd3Block7_0Specs
def wd3Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,1],[0,1,4,3,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block7_0Ok : checkNodesBT wd3W wd3G wd3Mask wd3Block7_0Pools wd3Autos wd3Bucket6 7 wd3Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Block7_0Mem : ∀ ns ∈ wd3Block7_0, Impossible wd3G 7 (nodeValsBT wd3W ns).toFinset := checkNodesBT_mem (by decide) wd3Pairs wd3WOk (buildPoolsBT_sound wd3SlicesOk) wd3AutosOk wd3Bucket6Ok wd3Block7_0Ok
def wd3Nodes7 : List NodeSpec := wd3Block7_0
def wd3Bucket7 : BT (List (List Nat)) := buildBucketsBT wd3W wd3Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd3G 7 xs.toFinset) wd3Bucket7 := buildBucketsBT_of_mem wd3Block7_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd3Bound : Lower wd3R wd3G 8 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,8,10),(VAR 3,2,10),(VAR 4,1,17),(VAR 6,1,65)]) (by decide +kernel) wd3Bucket7Ok (by decide +kernel)
lemma wg13 : Lower (varsOf 91) 0xffffffeeffffffeeeeaacc00eeaacc00 8 := wd3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg14 : Lower (varsOf 93) 0xfffffffafffffffafaaaf000faaaf000 8 := carry_of (swaps := [(1, 2)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg15 : Lower (varsOf 109) 0xfffffffffffafffafaaafaaaf000f000 8 := carry_of (swaps := [(1, 2), (4, 5)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg17 : Lower (varsOf 37) 0xfafafafaa0a0a0a0fafafafaa0a0a0a0 4 := carry_of (swaps := [(5, 6), (4, 6), (2, 4), (1, 3), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg18 : Lower (varsOf 69) 0xfafafafafafafafaa0a0a0a0a0a0a0a0 4 := carry_of (swaps := [(4, 5), (2, 4), (1, 3), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg19 : Lower (varsOf 97) 0xffffffffaaaaaaaaaaaaaaaa00000000 4 := carry_of (swaps := [(2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg20 : Lower (varsOf 100) 0xfffffffff0f0f0f0f0f0f0f000000000 4 := carry_of (swaps := [(2, 3)]) (by decide +kernel) wg5
def wd16R : List Nat := varsOf 101
def wd16G : Nat := 0xfffffffffafafafafafafafaa0a0a0a0
def wd16Pos : List Nat := [5,5,33,33,36,36,65,65,68,68,96,96]
def wd16Neg : List Nat := [4,1,32,1,32,4,64,1,64,4,64,32]
def wd16Mask : Nat := fullMask 12
def wd16Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcf,0x8a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x333,0x221),(0xffffffff00000000ffffffff00000000,0xc3c,0x814),(0xffffffffffffffff0000000000000000,0xfc0,0x540)]
def wd16Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,4,2),(2,5,3),(2,4,2),(1,0,2),(1,1,2)]
def wd16W : BT Decor := buildWiresBT 4 wd16Base wd16Steps
def wd16AutoList : List (List (Nat × Nat)) := [[],[(0,2)],[(0,5)],[(0,6)],[(2,5)],[(2,6)],[(5,6)],[(0,2),(2,5)],[(0,2),(2,6)],[(0,2),(5,6)],[(0,5),(2,5)],[(0,5),(2,6)],[(0,5),(5,6)],[(0,6),(2,5)],[(0,6),(2,6)],[(0,6),(5,6)],[(2,5),(5,6)],[(2,6),(5,6)],[(0,2),(2,5),(5,6)],[(0,2),(2,6),(5,6)],[(0,5),(2,5),(2,6)],[(0,5),(5,6),(2,6)],[(0,6),(2,6),(2,5)],[(0,6),(5,6),(2,5)]]
def wd16Autos : BT (List (Nat × Nat)) := btOfList 5 wd16AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Pairs : goodPairs wd16G wd16Pos wd16Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16BaseOk : ∀ x ∈ wd16Base, faithful wd16Pos wd16Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16WOk : btAll (fun x => faithful wd16Pos wd16Neg x ∧ x.1 < 2^128) wd16W := buildWiresBT_faithful wd16BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd16G = wd16G) wd16Autos := btAll_ofList (autos_of (by decide +kernel))
def wd16SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,4),some (subcubeFast 32 0,4),some (subcubeFast 4 0,4),some (subcubeFast 1 0,4)]
def wd16Slices : BT (Option (Nat × Nat)) := btOfList 2 wd16SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Slice0 : Slice wd16R wd16G (subcubeFast 64 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 37) (qGoal := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0) (by decide +kernel) wg17
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Slice1 : Slice wd16R wd16G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 69) (qGoal := 0xfafafafafafafafaa0a0a0a0a0a0a0a0) (by decide +kernel) wg18
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Slice2 : Slice wd16R wd16G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 97) (qGoal := 0xffffffffaaaaaaaaaaaaaaaa00000000) (by decide +kernel) wg19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Slice3 : Slice wd16R wd16G (subcubeFast 1 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 100) (qGoal := 0xfffffffff0f0f0f0f0f0f0f000000000) (by decide +kernel) wg20
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd16R wd16G p.1 p.2) wd16Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd16R wd16G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd16Slice0) (forall_cons (fun _ h => by cases h; exact wd16Slice1) (forall_cons (fun _ h => by cases h; exact wd16Slice2) (forall_cons (fun _ h => by cases h; exact wd16Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd16Empty : BT (List (List Nat)) := BT.empty
lemma wd16EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd16G (3 - 1) xs.toFinset) wd16Empty := trivial
def wd16Block3_0Specs : List PoolSpec := [(2,[]),(1,[])]
def wd16Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd16W wd16R wd16Slices wd16Block3_0Specs
def wd16Block3_0 : List NodeSpec := [([6,0,1,2],[],[]),([9,8,4,3],[0,1],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block3_0Ok : checkNodesBT wd16W wd16G wd16Mask wd16Block3_0Pools wd16Autos wd16Empty 3 wd16Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block3_0Mem : ∀ ns ∈ wd16Block3_0, Impossible wd16G 3 (nodeValsBT wd16W ns).toFinset := checkNodesBT_mem (by decide) wd16Pairs wd16WOk (buildPoolsBT_sound wd16SlicesOk) wd16AutosOk wd16EmptyOk wd16Block3_0Ok
def wd16Nodes3 : List NodeSpec := wd16Block3_0
def wd16Bucket3 : BT (List (List Nat)) := buildBucketsBT wd16W wd16Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd16G 3 xs.toFinset) wd16Bucket3 := buildBucketsBT_of_mem wd16Block3_0Mem
def wd16Block4_0Specs : List PoolSpec := [(0,[]),(1,[]),(2,[])]
def wd16Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd16W wd16R wd16Slices wd16Block4_0Specs
def wd16Block4_0 : List NodeSpec := [([5,0,1,2,3],[0],[0]),([7,0,1,2,3],[],[]),([8,4,1,2,3],[1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block4_0Ok : checkNodesBT wd16W wd16G wd16Mask wd16Block4_0Pools wd16Autos wd16Bucket3 4 wd16Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block4_0Mem : ∀ ns ∈ wd16Block4_0, Impossible wd16G 4 (nodeValsBT wd16W ns).toFinset := checkNodesBT_mem (by decide) wd16Pairs wd16WOk (buildPoolsBT_sound wd16SlicesOk) wd16AutosOk wd16Bucket3Ok wd16Block4_0Ok
def wd16Nodes4 : List NodeSpec := wd16Block4_0
def wd16Bucket4 : BT (List (List Nat)) := buildBucketsBT wd16W wd16Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd16G 4 xs.toFinset) wd16Bucket4 := buildBucketsBT_of_mem wd16Block4_0Mem
def wd16Block5_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[])]
def wd16Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd16W wd16R wd16Slices wd16Block5_0Specs
def wd16Block5_0 : List NodeSpec := [([4,0,1,2,3],[0,1,2,3],[0,6,1,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block5_0Ok : checkNodesBT wd16W wd16G wd16Mask wd16Block5_0Pools wd16Autos wd16Bucket4 5 wd16Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block5_0Mem : ∀ ns ∈ wd16Block5_0, Impossible wd16G 5 (nodeValsBT wd16W ns).toFinset := checkNodesBT_mem (by decide) wd16Pairs wd16WOk (buildPoolsBT_sound wd16SlicesOk) wd16AutosOk wd16Bucket4Ok wd16Block5_0Ok
def wd16Nodes5 : List NodeSpec := wd16Block5_0
def wd16Bucket5 : BT (List (List Nat)) := buildBucketsBT wd16W wd16Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd16G 5 xs.toFinset) wd16Bucket5 := buildBucketsBT_of_mem wd16Block5_0Mem
def wd16Block6_0Specs : List PoolSpec := [(2,[]),(3,[]),(1,[]),(0,[])]
def wd16Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd16W wd16R wd16Slices wd16Block6_0Specs
def wd16Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,4,5,11])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block6_0Ok : checkNodesBT wd16W wd16G wd16Mask wd16Block6_0Pools wd16Autos wd16Bucket5 6 wd16Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Block6_0Mem : ∀ ns ∈ wd16Block6_0, Impossible wd16G 6 (nodeValsBT wd16W ns).toFinset := checkNodesBT_mem (by decide) wd16Pairs wd16WOk (buildPoolsBT_sound wd16SlicesOk) wd16AutosOk wd16Bucket5Ok wd16Block6_0Ok
def wd16Nodes6 : List NodeSpec := wd16Block6_0
def wd16Bucket6 : BT (List (List Nat)) := buildBucketsBT wd16W wd16Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd16G 6 xs.toFinset) wd16Bucket6 := buildBucketsBT_of_mem wd16Block6_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd16Bound : Lower wd16R wd16G 7 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd16Bucket6Ok (by decide +kernel)
lemma wg21 : Lower (varsOf 101) 0xfffffffffafafafafafafafaa0a0a0a0 7 := wd16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg22 : Lower (varsOf 106) 0xffffffffffccffccffccffcccc00cc00 7 := carry_of (swaps := [(0, 1), (2, 3)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg23 : Lower (varsOf 122) 0xffffffffffffffccffccffcccc00cc00 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,64,80)]) (by decide +kernel) wg22
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg24 : Lower (varsOf 117) 0xfffffffffffffafaffffaaaaaaaa0000 8 := carry_of (swaps := [(3, 4), (2, 3), (0, 1)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg25 : Lower (varsOf 121) 0xffffffffffffffaaffffaaaaaaaa0000 8 := carry_of (swaps := [(0, 1), (3, 4)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg26 : Lower (varsOf 124) 0xfffffffffffffff0fffff000f000f000 8 := carry_of (swaps := [(3, 5), (3, 4), (1, 4), (0, 2)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg27 : Lower (varsOf 113) 0xffffffffffffaaaaffffaaaaaaaa0000 7 := carry_of (swaps := [(3, 4), (2, 4)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg28 : Lower (varsOf 42) 0xffccffcccc00cc00ffccffcccc00cc00 4 := carry_of (swaps := [(3, 5), (5, 6), (4, 6), (2, 4), (1, 2)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg29 : Lower (varsOf 106) 0xffffffffffffffffffccffcccc00cc00 5 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) wg28
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg30 : Lower (varsOf 57) 0xffffffaaffaaff00ffffffaaffaaff00 5 := carry_of (swaps := [(4, 6), (3, 4), (0, 1)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg31 : Lower (varsOf 61) 0xfffffaaafaaaf000fffffaaafaaaf000 6 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,8,12)]) (by decide +kernel) wg30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg32 : Lower (varsOf 107) 0xffffffffffffffffffeeffeeeeaaeeaa 6 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg33 : Lower (varsOf 117) 0xfffffffffffffffffffffafafafaf0f0 6 := carry_of (swaps := [(3, 4), (1, 2), (0, 2)]) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg34 : Lower (varsOf 121) 0xffffffffffffffffffffffaaffaaff00 6 := carry_of (swaps := [(1, 2), (2, 4), (3, 4), (0, 3)]) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg35 : Lower (varsOf 85) 0xfffffafafffffafaaaaa0000aaaa0000 5 := carry_of (swaps := [(4, 5), (2, 5), (1, 3), (0, 1)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg36 : Lower (varsOf 53) 0xfffffafafafaf0f0fffffafafafaf0f0 5 := carry_of (swaps := [(4, 6), (3, 4), (2, 3), (0, 1)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg37 : Lower (varsOf 105) 0xffffffffffaaffaaaaaaaaaa00000000 5 := carry_of (swaps := [(3, 4), (2, 4), (1, 2), (0, 1)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg38 : Lower (varsOf 113) 0xffffffffffffffffffffaaaaaaaa0000 5 := carry_of (swaps := [(0, 1), (3, 4)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg39 : Lower (varsOf 120) 0xffffffffffffff00ffff000000000000 5 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg40 : Lower (varsOf 49) 0xffffaaaaaaaa0000ffffaaaaaaaa0000 4 := carry_of (swaps := [(5, 6), (4, 6), (2, 3), (1, 2), (0, 1)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg41 : Lower (varsOf 76) 0xfff0fff0fff0fff0f000f000f000f000 4 := carry_of (swaps := [(3, 5), (4, 5), (2, 4)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg42 : Lower (varsOf 112) 0xffffffffffff0000ffff000000000000 4 := carry_of (swaps := [(3, 4)]) (by decide +kernel) wg5
def wd2R : List Nat := varsOf 125
def wd2G : Nat := 0xfffffffffffffffafffffaaafaaaf000
def wd2Pos : List Nat := [12,12,13,13,17,17,21,21,25,25,28,28,33,33,37,37,41,41,44,44,48,48,52,52,56,56,65,65,68,68,69,72,72,73,80,80,84,88,96,96,100,104]
def wd2Neg : List Nat := [8,4,9,5,16,1,20,5,24,9,24,20,32,1,36,5,40,9,40,36,32,16,36,20,40,24,64,1,64,4,5,64,8,9,64,16,20,24,64,32,36,40]
def wd2Mask : Nat := fullMask 42
def wd2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x24c03f3fc,0x24802a2ac),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x11070cccccf,0x11060c8c8ca),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x223830f0f0f,0x22303070705),(0xffff0000ffff0000ffff0000ffff0000,0x3c03f00ff0,0x3802a00d50),(0xffffffff00000000ffffffff00000000,0x3c003fff000,0x380015d5000),(0xffffffffffffffff0000000000000000,0x3fffc000000,0x4494000000)]
def wd2Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,6,3),(2,7,4),(2,6,3),(1,9,4),(1,10,5),(2,10,5),(1,0,5),(1,4,5),(2,14,3),(1,1,5),(1,9,5),(2,17,4),(2,13,9),(1,1,4),(2,16,4),(2,14,9),(0,6,5),(1,23,2),(1,3,4),(2,25,0),(1,23,3),(1,27,4),(2,28,0),(2,27,4),(0,13,27),(1,31,4),(1,13,27),(2,33,4),(2,13,27),(1,13,4),(2,36,27),(2,13,4),(2,13,3),(2,13,23),(2,33,23),(1,26,23),(1,6,5),(2,43,2),(2,43,3),(1,45,4),(2,45,4),(2,6,5),(3,6,5),(1,49,3),(1,50,4),(2,51,0),(2,50,4),(1,3,5),(1,25,5),(0,54,6),(2,54,4),(1,1,3),(2,16,3),(1,59,4),(1,26,5),(2,55,0),(3,54,6),(1,0,3),(0,7,5),(1,65,2),(1,65,4),(1,7,5),(2,68,0),(2,68,2),(2,68,4),(2,7,5),(3,7,5),(1,73,0),(2,64,1),(1,75,2),(1,64,4),(1,77,5),(2,78,3),(2,16,2),(3,1,5),(1,81,77),(1,81,0),(2,64,4),(1,84,5),(3,4,5),(2,13,84),(1,86,3),(1,81,84),(1,86,0),(1,86,1),(2,91,2),(0,64,5),(1,93,1),(1,93,4),(2,13,93),(2,33,0),(1,97,4),(2,97,4),(0,33,4),(2,33,1),(1,34,1),(2,102,2),(2,34,1),(2,34,3),(1,0,4),(3,81,33),(2,33,64),(1,34,64),(2,34,64),(2,64,5),(1,108,4),(1,108,0),(1,108,3),(1,108,1),(2,115,2),(0,0,3),(3,117,64),(1,117,4),(1,117,5),(1,81,106),(1,81,3),(2,13,1),(1,39,4),(2,36,64),(2,16,64),(1,126,3),(1,81,64),(2,128,4),(1,21,64),(2,128,0),(2,128,3),(0,128,4),(3,81,64),(2,83,4),(1,81,4),(2,136,64),(1,125,0),(1,125,3),(2,14,1),(1,140,64),(1,140,0),(2,109,0),(2,109,3),(2,13,0),(2,114,4),(1,123,3),(2,147,4),(1,39,1),(2,149,2),(2,39,1),(1,105,3),(2,124,0),(3,3,5),(1,154,4),(1,145,1),(2,156,2),(0,3,4),(1,158,0),(1,158,5),(2,25,158),(2,3,4),(3,3,4),(1,114,4),(2,164,3),(1,145,4),(2,16,0),(2,127,4),(1,132,4),(1,163,0)]
def wd2W : BT Decor := buildWiresBT 8 wd2Base wd2Steps
def wd2AutoList : List (List (Nat × Nat)) := [[],[(0,4)],[(0,5)],[(2,3)],[(4,5)],[(0,4),(2,3)],[(0,4),(4,5)],[(0,5),(2,3)],[(0,5),(4,5)],[(2,3),(4,5)],[(0,4),(4,5),(2,3)],[(0,5),(4,5),(2,3)]]
def wd2Autos : BT (List (Nat × Nat)) := btOfList 4 wd2AutoList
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
def wd2SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,8),some (subcubeFast 16 0,8),some (subcubeFast 8 0,8),some (subcubeFast 4 0,8),some (subcubeFast 1 0,8),some (subcubeFast 12 0,7),some (subcubeFast 64 0,6),some (subcubeFast 0 8,6),some (subcubeFast 0 4,6),some (subcubeFast 40 0,5),some (subcubeFast 64 8,5),some (subcubeFast 36 0,5),some (subcubeFast 20 0,5),some (subcubeFast 64 4,5),some (subcubeFast 8 4,5),some (subcubeFast 5 0,5),some (subcubeFast 76 0,4),some (subcubeFast 68 8,4),some (subcubeFast 49 0,4),some (subcubeFast 13 0,4)]
def wd2Slices : BT (Option (Nat × Nat)) := btOfList 5 wd2SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice0 : Slice wd2R wd2G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 93) (qGoal := 0xfffffffafffffffafaaaf000faaaf000) (by decide +kernel) wg14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice1 : Slice wd2R wd2G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 109) (qGoal := 0xfffffffffffafffafaaafaaaf000f000) (by decide +kernel) wg15
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice2 : Slice wd2R wd2G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 117) (qGoal := 0xfffffffffffffafaffffaaaaaaaa0000) (by decide +kernel) wg24
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice3 : Slice wd2R wd2G (subcubeFast 4 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffaaffffaaaaaaaa0000) (by decide +kernel) wg25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice4 : Slice wd2R wd2G (subcubeFast 1 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffffffffffff0fffff000f000f000) (by decide +kernel) wg26
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice5 : Slice wd2R wd2G (subcubeFast 12 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffffffffffaaaaffffaaaaaaaa0000) (by decide +kernel) wg27
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice6 : Slice wd2R wd2G (subcubeFast 64 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 61) (qGoal := 0xfffffaaafaaaf000fffffaaafaaaf000) (by decide +kernel) wg31
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice7 : Slice wd2R wd2G (subcubeFast 0 8) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 117) (qGoal := 0xfffffffffffffffffffffafafafaf0f0) (by decide +kernel) wg33
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice8 : Slice wd2R wd2G (subcubeFast 0 4) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffffffffffaaffaaff00) (by decide +kernel) wg34
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice9 : Slice wd2R wd2G (subcubeFast 40 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 85) (qGoal := 0xfffffafafffffafaaaaa0000aaaa0000) (by decide +kernel) wg35
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice10 : Slice wd2R wd2G (subcubeFast 64 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafaf0f0fffffafafafaf0f0) (by decide +kernel) wg36
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice11 : Slice wd2R wd2G (subcubeFast 36 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 89) (qGoal := 0xffffffaaffffffaaaaaa0000aaaa0000) (by decide +kernel) wg9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice12 : Slice wd2R wd2G (subcubeFast 20 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 105) (qGoal := 0xffffffffffaaffaaaaaaaaaa00000000) (by decide +kernel) wg37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice13 : Slice wd2R wd2G (subcubeFast 64 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffffffaaffaaff00ffffffaaffaaff00) (by decide +kernel) wg30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice14 : Slice wd2R wd2G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffffffffffffffffffaaaaaaaa0000) (by decide +kernel) wg38
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice15 : Slice wd2R wd2G (subcubeFast 5 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffffffffffff00ffff000000000000) (by decide +kernel) wg39
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice16 : Slice wd2R wd2G (subcubeFast 76 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 49) (qGoal := 0xffffaaaaaaaa0000ffffaaaaaaaa0000) (by decide +kernel) wg40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice17 : Slice wd2R wd2G (subcubeFast 68 8) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 49) (qGoal := 0xffffaaaaaaaa0000ffffaaaaaaaa0000) (by decide +kernel) wg40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice18 : Slice wd2R wd2G (subcubeFast 49 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 76) (qGoal := 0xfff0fff0fff0fff0f000f000f000f000) (by decide +kernel) wg41
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Slice19 : Slice wd2R wd2G (subcubeFast 13 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 112) (qGoal := 0xffffffffffff0000ffff000000000000) (by decide +kernel) wg42
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd2R wd2G p.1 p.2) wd2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd2R wd2G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd2Slice0) (forall_cons (fun _ h => by cases h; exact wd2Slice1) (forall_cons (fun _ h => by cases h; exact wd2Slice2) (forall_cons (fun _ h => by cases h; exact wd2Slice3) (forall_cons (fun _ h => by cases h; exact wd2Slice4) (forall_cons (fun _ h => by cases h; exact wd2Slice5) (forall_cons (fun _ h => by cases h; exact wd2Slice6) (forall_cons (fun _ h => by cases h; exact wd2Slice7) (forall_cons (fun _ h => by cases h; exact wd2Slice8) (forall_cons (fun _ h => by cases h; exact wd2Slice9) (forall_cons (fun _ h => by cases h; exact wd2Slice10) (forall_cons (fun _ h => by cases h; exact wd2Slice11) (forall_cons (fun _ h => by cases h; exact wd2Slice12) (forall_cons (fun _ h => by cases h; exact wd2Slice13) (forall_cons (fun _ h => by cases h; exact wd2Slice14) (forall_cons (fun _ h => by cases h; exact wd2Slice15) (forall_cons (fun _ h => by cases h; exact wd2Slice16) (forall_cons (fun _ h => by cases h; exact wd2Slice17) (forall_cons (fun _ h => by cases h; exact wd2Slice18) (forall_cons (fun _ h => by cases h; exact wd2Slice19) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))
def wd2Empty : BT (List (List Nat)) := BT.empty
lemma wd2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G (4 - 1) xs.toFinset) wd2Empty := trivial
def wd2Block4_0Specs : List PoolSpec := [(1,[(1,0,5),(1,0,1),(0,6,5),(1,31,4)])]
def wd2Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd2W wd2R wd2Slices wd2Block4_0Specs
def wd2Block4_0 : List NodeSpec := [([15,13,10,1,2],[],[]),([26,16,24,3,4],[],[]),([32,13,27,1,2],[0],[]),([34,13,27,1,2],[],[]),([37,13,1,2,4],[],[]),([118,116,1,4,5],[],[]),([119,116,64,1,5],[],[]),([120,116,64,1,4],[],[]),([15,146,13,1,2],[],[]),([25,159,157,1,5],[],[]),([25,160,157,0,1],[],[]),([161,157,0,1,5],[],[])]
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
def wd2Block5_0Specs : List PoolSpec := [(6,[]),(15,[]),(0,[(1,1,5),(1,0,1),(0,6,5),(1,23,2)]),(0,[(1,0,5),(1,0,1),(0,6,5),(1,23,3)]),(19,[]),(13,[]),(10,[]),(1,[(1,0,5),(1,0,1),(0,6,5)]),(1,[(1,1,5),(1,0,1),(0,6,5),(1,23,2)]),(1,[(1,0,5),(1,0,1),(0,6,5),(1,31,4)])]
def wd2Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block5_0Specs
def wd2Block5_0 : List NodeSpec := [([14,13,10,1,2,3],[0],[0]),([15,10,0,1,2,5],[],[0]),([15,13,9,1,2,4],[],[0]),([25,16,24,0,3,4],[1,2],[0]),([26,24,1,3,4,5],[],[0]),([29,27,1,2,4,5],[],[]),([13,28,27,1,2,4],[3],[]),([13,30,27,1,2,4],[3],[]),([31,13,27,1,2,4],[4,5,6,3,7],[0]),([33,13,27,1,2,4],[3,7],[0]),([35,13,27,1,2,4],[],[]),([36,13,27,1,2,4],[7,3],[0]),([38,13,27,1,2,4],[3],[]),([13,28,1,2,3,4],[3],[]),([13,30,1,2,3,4],[3],[]),([35,13,1,2,3,4],[],[]),([39,13,27,1,2,4],[],[]),([25,13,27,1,2,4],[],[]),([26,27,1,2,4,5],[],[]),([41,13,1,2,3,4],[],[4]),([34,13,23,1,2,3],[],[0,4]),([26,16,23,2,3,4],[],[0]),([42,1,2,3,4,5],[],[]),([52,1,2,3,4,5],[],[]),([26,50,1,2,4,5],[],[]),([14,54,26,6,1,2],[],[]),([16,66,64,0,3,4],[8],[]),([33,67,0,1,2,3],[9],[]),([13,67,64,1,2,3],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block5_0Pools wd2Autos wd2Bucket4 5 wd2Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_0Mem : ∀ ns ∈ wd2Block5_0, Impossible wd2G 5 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket4Ok wd2Block5_0Ok
def wd2Block5_1Specs : List PoolSpec := [(6,[]),(18,[]),(19,[]),(11,[(2,16,2)]),(1,[]),(10,[])]
def wd2Block5_1Pools : BT (Option BoundPool) := buildPoolsBT 3 wd2W wd2R wd2Slices wd2Block5_1Specs
def wd2Block5_1 : List NodeSpec := [([79,62,1,2,4,5],[],[]),([14,54,13,77,1,2],[0],[]),([54,87,13,1,2,4],[1],[]),([54,38,13,84,1,2],[],[]),([86,54,13,84,1,2],[],[]),([88,13,84,1,2],[],[]),([88,86,13,84,1,2],[],[]),([88,13,84,1,2,5],[],[]),([88,90,84,1,2,5],[1],[]),([92,84,0,1,3,5],[],[]),([25,99,33,1,2,5],[1],[]),([14,99,33,1,2,3],[1],[]),([14,39,97,1,2,4],[],[]),([86,39,97,1,2,4],[],[]),([100,39,97,1,2,5],[],[]),([34,39,97,1,2,5],[],[]),([14,25,97,33,1,2],[1],[]),([100,69,1,2,3,5],[],[]),([100,70,0,1,3,5],[],[]),([34,70,0,1,3,5],[],[]),([103,34,0,1,3,5],[],[]),([80,34,0,1,3,5],[],[]),([105,99,33,1,2,5],[1],[]),([105,99,64,1,2,5],[1],[]),([117,116,64,1,4,5],[],[0]),([25,80,106,64,1,5],[2,3],[]),([25,121,64,1,2,5],[4],[]),([14,99,54,64,1,2],[1],[]),([54,44,13,64,1,4],[2,5],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block5_1Pools wd2Autos wd2Bucket4 5 wd2Block5_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_1Mem : ∀ ns ∈ wd2Block5_1, Impossible wd2G 5 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket4Ok wd2Block5_1Ok
def wd2Block5_2Specs : List PoolSpec := [(18,[]),(19,[]),(10,[]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(4,[]),(1,[(3,1,5),(1,81,64),(2,128,4)])]
def wd2Block5_2Pools : BT (Option BoundPool) := buildPoolsBT 3 wd2W wd2R wd2Slices wd2Block5_2Specs
def wd2Block5_2 : List NodeSpec := [([38,124,64,1,2,5],[0],[]),([14,38,39,64,1,2],[0],[]),([54,125,13,1,2,4],[0],[]),([57,54,38,64,1,2],[],[]),([57,38,64,1,2,5],[0],[]),([14,54,38,64,1,2],[0],[]),([54,80,13,64,1,4],[1,2],[]),([88,14,13,64,1,2],[0],[]),([129,16,0,2,3,5],[3],[]),([132,131,1,2,4,5],[],[]),([133,131,1,2,3,5],[],[]),([139,138,1,2,4,5],[0],[]),([144,143,1,2,4,5],[],[]),([14,146,13,1,2,3],[4],[0]),([15,114,13,1,2,4],[],[0]),([34,44,0,1,3,5],[],[]),([39,131,1,2,4,5],[],[]),([143,39,1,2,4,5],[],[2]),([14,152,39,0,1,2],[],[2]),([143,86,39,1,2,4],[],[2]),([159,157,1,3,4,5],[],[0]),([160,157,0,1,3,4],[],[0]),([25,158,157,0,1,5],[],[0]),([163,162,157,0,1,5],[],[0]),([163,169,0,1,2,5],[5],[]),([170,132,1,2,4,5],[],[]),([106,163,132,1,2,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_2Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block5_2Pools wd2Autos wd2Bucket4 5 wd2Block5_2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block5_2Mem : ∀ ns ∈ wd2Block5_2, Impossible wd2G 5 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket4Ok wd2Block5_2Ok
def wd2Nodes5 : List NodeSpec := wd2Block5_0 ++ wd2Block5_1 ++ wd2Block5_2
def wd2Bucket5 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 5 xs.toFinset) wd2Bucket5 := buildBucketsBT_of_mem (forall_append (forall_append wd2Block5_0Mem wd2Block5_1Mem) wd2Block5_2Mem)
def wd2Block6_0Specs : List PoolSpec := [(8,[]),(6,[]),(19,[]),(15,[]),(13,[]),(1,[]),(0,[(1,1,5),(1,0,1),(0,6,5),(1,23,2)]),(1,[(1,1,5),(1,0,1),(0,6,5),(1,23,2)]),(0,[(1,0,1),(0,6,5),(1,23,2)]),(0,[(1,0,1),(0,6,5),(1,23,3)]),(10,[]),(0,[(1,0,5),(1,0,1),(0,6,5),(1,23,3)]),(1,[(1,0,5),(1,0,1),(0,6,5)]),(4,[]),(0,[]),(4,[(3,1,5)]),(0,[(1,0,5),(1,0,1),(0,6,5)]),(0,[(1,1,5),(1,0,1),(0,6,5)]),(18,[]),(0,[(1,0,1),(1,6,5),(2,43,2)]),(0,[(1,0,1),(1,6,5),(2,43,3)]),(3,[(1,0,5),(1,3,13),(3,4,33)])]
def wd2Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block6_0Specs
def wd2Block6_0 : List NodeSpec := [([11,0,1,2,3,4,5],[0],[]),([12,0,1,2,3,4,5],[],[]),([13,10,1,2,3,4,5],[1],[0]),([16,10,0,2,3,4,5],[2],[]),([14,10,0,1,2,3,5],[1],[0]),([18,0,1,2,3,4,5],[],[]),([19,13,1,2,3,4,5],[1],[]),([14,13,9,1,2,3,4],[3,4],[0]),([21,9,0,2,3,4,5],[],[]),([22,0,1,2,3,4,5],[5],[]),([15,9,0,1,2,4,5],[0],[0]),([16,24,0,3,4],[2,4,6,7],[0]),([25,24,0,1,3,4,5],[3,8],[0]),([28,27,0,1,2,4,5],[3,9],[0]),([30,27,0,1,2,4,5],[9],[0]),([13,27,1,2,4],[10,4,11,12],[0]),([28,0,1,2,3,4,5],[13,9],[0]),([30,0,1,2,3,4,5],[9],[0]),([13,27,1,2,3,4],[12,10,4,11],[0]),([25,27,0,1,2,4,5],[14,3],[0]),([40,13,1,2,3,4],[15],[]),([33,13,23,1,2,3,4],[16,12],[0,4]),([39,13,23,1,2,3,4],[12],[0,4]),([25,13,23,1,2,3,4],[1,16],[0,4]),([25,16,23,0,2,3,4],[3,17],[0]),([26,23,1,2,3,4,5],[18],[0,4]),([25,44,0,1,3,4,5],[19],[]),([46,0,1,2,3,4,5],[20],[]),([47,0,1,2,3,4,5],[20],[]),([51,0,1,2,3,4,5],[],[0]),([53,0,1,2,3,4,5],[],[]),([25,50,0,1,2,4,5],[14],[0]),([26,49,1,2,3,4,5],[],[0,4]),([34,13,6,1,2,3,5],[21],[0]),([54,39,13,6,1,2,4],[4],[]),([55,13,6,1,2,3,4],[3],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_0Pools wd2Autos wd2Bucket5 6 wd2Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_0Mem : ∀ ns ∈ wd2Block6_0, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_0Ok
def wd2Block6_1Specs : List PoolSpec := [(13,[]),(18,[]),(15,[]),(16,[]),(5,[(1,3,4),(2,25,0)]),(3,[]),(1,[(1,0,1),(0,6,5),(1,23,2)]),(6,[]),(1,[(1,0,1),(0,7,5),(1,65,4)]),(1,[(1,0,5),(1,0,1),(0,6,5)]),(1,[(1,1,5),(1,0,1),(0,6,5)]),(1,[]),(1,[(1,0,1),(1,6,5),(2,43,2)]),(1,[(1,0,1),(1,7,5),(2,68,4)]),(8,[]),(12,[]),(10,[])]
def wd2Block6_1Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block6_1Specs
def wd2Block6_1 : List NodeSpec := [([54,25,13,6,1,2,4],[0,1],[]),([56,54,13,1,2,3,4],[0,2],[]),([57,13,6,1,2,3,4],[2],[4]),([60,6,0,2,3,4,5],[],[]),([26,16,6,2,3,4,5],[3,1,4],[0]),([61,6,1,2,3,4,5],[5],[]),([54,26,6,1,2,4,5],[],[0]),([62,6,1,2,3,4,5],[5],[]),([14,54,25,6,0,1,2],[0,1],[0]),([66,64,0,1,3,4,5],[6],[0]),([67,64,0,1,2,3,5],[7,8],[0,1]),([33,65,0,1,2,3,4],[9],[0]),([13,65,64,1,2,3,4],[7,2],[0]),([16,65,64,0,2,3,4],[10],[0]),([69,64,1,2,3,4,5],[11],[]),([70,64,0,1,3,4,5],[12],[]),([71,64,0,1,2,3,5],[13],[]),([33,72,0,1,2,3,4],[14],[]),([13,72,64,1,2,3,4],[7,2],[]),([74,64,1,2,3,4,5],[11],[]),([34,7,0,1,2,3,5],[],[]),([54,13,7,64,1,2,4],[1,15,2],[]),([62,1,2,3,4,5],[],[]),([62,78,1,2,3,4,5],[1],[0,4]),([54,13,77,1,2,4],[1,0,16],[]),([54,13,77,1,2,4,5],[7,1],[0]),([80,77,0,1,3,4,5],[],[]),([82,0,1,2,3,4,5],[],[0,1,2]),([83,77,1,2,3,4,5],[7],[]),([34,85,0,1,2,3,5],[1],[]),([86,85,0,1,2,3],[1],[]),([86,85,0,1,2,3,5],[1],[]),([87,13,1,2,3,4,5],[7],[0]),([38,13,84,1,2,3,5],[1],[0]),([54,13,84,1,2,4],[1,0,16],[0,1,2,7]),([54,13,84,1,2,4,5],[7,1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_1Pools wd2Autos wd2Bucket5 6 wd2Block6_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_1Mem : ∀ ns ∈ wd2Block6_1, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_1Ok
def wd2Block6_2Specs : List PoolSpec := [(18,[]),(8,[]),(13,[]),(10,[]),(3,[(1,0,5),(1,3,13),(3,4,33)]),(9,[]),(11,[]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(0,[])]
def wd2Block6_2Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_2Specs
def wd2Block6_2 : List NodeSpec := [([86,13,84,1,2,3],[0],[0]),([86,13,84,1,2,3,5],[0],[0]),([80,84,0,1,3,4,5],[],[]),([21,84,0,1,2,3,5],[1],[]),([89,0,1,2,3,4,5],[],[2]),([83,84,1,2,3,4,5],[],[]),([34,86,0,1,2,3,5],[0],[]),([90,84,1,2,3,5],[0],[1]),([90,86,84,1,2,3,5],[0],[1]),([91,84,0,1,2,3,5],[],[0]),([13,95,1,2,3],[0,2,3],[]),([96,13,1,2,3,4],[0],[]),([98,33,1,2,3,4,5],[0],[]),([99,33,1,2,3,4,5],[0],[0]),([39,97,1,2,4,5],[],[0]),([39,97,33,1,2,4,5],[0],[0]),([100,97,33,1,2,3,5],[0],[0]),([34,97,33,1,2,3,5],[0],[0]),([25,97,33,1,2,4,5],[0],[0]),([14,97,33,1,2,3,4],[0],[0]),([86,97,33,1,2,3,4],[0],[0]),([69,33,1,2,3,4,5],[1],[0]),([70,33,0,1,3,4,5],[],[0]),([71,33,0,1,2,3,5],[0],[]),([100,68,0,1,2,3,5],[4,5],[0,1]),([34,68,0,1,2,3,5],[6,7],[0]),([100,101,0,1,2,3,5],[],[]),([34,101,0,1,2,3,5],[],[]),([34,33,0,1,2,3,5],[8],[]),([39,100,0,1,2,5],[0],[]),([62,33,1,2,3,4,5],[0],[4]),([102,34,0,1,2,3,5],[7],[0]),([104,34,0,1,2,3,5],[4],[]),([16,34,0,1,2,3,5],[7],[0]),([81,34,0,1,2,3,5],[4],[]),([99,34,33,1,2,3,5],[0],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_2Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_2Pools wd2Autos wd2Bucket5 6 wd2Block6_2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_2Mem : ∀ ns ∈ wd2Block6_2, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_2Ok
def wd2Block6_3Specs : List PoolSpec := [(18,[]),(0,[]),(11,[(2,16,2)]),(12,[(2,16,2)]),(12,[]),(11,[]),(2,[(1,3,4),(1,0,4),(1,0,3)]),(3,[(1,3,4),(1,0,4),(1,0,3)]),(1,[]),(10,[]),(1,[(1,0,1),(1,6,5),(2,43,2)]),(15,[]),(16,[]),(2,[(1,3,5),(1,0,5),(1,0,3)]),(3,[(1,3,5),(1,6,5),(1,0,3)]),(13,[])]
def wd2Block6_3Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_3Specs
def wd2Block6_3 : List NodeSpec := [([86,34,33,0,1,2,3],[0],[]),([14,34,0,1,2,3,5],[1],[]),([106,34,33,1,2,3,5],[0],[1]),([14,34,33,0,1,2,3],[0],[0,1]),([25,106,33,1,2,5],[0],[0,1]),([14,106,33,1,2,3],[0],[0,1]),([14,106,33,1,2,3,5],[1],[]),([80,33,0,1,3,4,5],[2],[0]),([107,0,1,2,3,4,5],[],[]),([86,14,33,0,1,2,3],[0],[]),([34,108,0,1,2,3,5],[],[]),([39,97,64,1,2,4,5],[0],[]),([34,97,64,1,2,3,5],[0],[]),([109,34,0,1,2,3,5],[],[]),([110,34,0,1,2,3,5],[0],[]),([99,34,64,1,2,3,5],[0],[0]),([80,111,0,1,3,4,5],[],[]),([114,113,64,1,2,4,5],[0],[]),([116,64,0,1,3,4,5],[],[0]),([54,13,108,64,1,2,4],[0],[]),([80,106,64,1,3,4,5],[2,3],[0]),([25,16,106,64,1,2,5],[4,5,6,7],[0]),([121,64,1,2,3,4,5],[8],[0]),([122,106,64,1,2,4,5],[0],[1]),([25,81,106,64,1,2,5],[0,4,5,7],[0,1,4]),([99,54,64,1,2,4,5],[0],[0,2]),([55,54,106,64,1,2,5],[0],[2]),([14,54,106,64,1,2],[0],[0,4]),([14,54,106,64,1,2,5],[0],[]),([44,13,64,1,3,4,5],[9,10],[0]),([45,13,64,1,2,4,5],[8,11],[]),([54,43,13,64,1,2,4],[11,12,13,14],[0]),([54,123,13,64,1,2,4],[15,11,14],[]),([124,13,64,1,2,4,5],[0],[0]),([36,39,64,1,2,4,5],[0],[6]),([38,39,64,1,2,4,5],[8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_3Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_3Pools wd2Autos wd2Bucket5 6 wd2Block6_3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_3Mem : ∀ ns ∈ wd2Block6_3, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_3Ok
def wd2Block6_4Specs : List PoolSpec := [(18,[]),(1,[]),(6,[]),(10,[]),(12,[(2,16,2)]),(16,[]),(12,[]),(2,[(1,3,5),(1,0,5),(1,0,3)]),(13,[]),(3,[(1,3,5),(1,6,5),(1,0,3)]),(5,[(1,0,3),(1,5,7)]),(5,[(1,0,5),(1,0,3)]),(8,[]),(0,[]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(3,[(1,0,5),(1,3,13),(3,4,33)]),(1,[(3,1,5),(1,81,64),(2,128,4)])]
def wd2Block6_4Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block6_4Specs
def wd2Block6_4 : List NodeSpec := [([14,39,13,64,1,2,4],[0],[0,1]),([86,39,13,64,1,2,4],[0],[]),([125,13,1,2,3,4,5],[0],[0]),([79,13,64,1,2,4,5],[0],[]),([54,36,13,64,1,2,4],[0],[0,6]),([105,38,64,1,2,4,5],[1],[0,6]),([54,38,64,1,2,4],[0],[0,6]),([54,38,64,1,2,4,5],[0],[0]),([14,38,64,1,2,3,5],[0],[0]),([54,38,13,64,1,2,4],[0,2],[0,1,6]),([14,38,13,64,1,2,3],[0,2],[0,1]),([80,13,64,1,3,4,5],[3,4],[0]),([54,16,13,64,1,2,4],[5,6,7,8],[0]),([122,13,64,1,2,4,5],[2,9,6],[]),([54,81,13,64,1,2,4],[2,6],[]),([14,54,13,64,1,2,4],[0],[0,1]),([86,54,13,64,1,2,4],[2,0],[0]),([125,14,13,1,2,3,4],[0,2],[8]),([55,14,13,64,1,2,4],[0],[1,8]),([86,14,13,64,1,2,3],[0,2],[0]),([88,13,64,1,2,4],[0,8,3],[0]),([88,86,13,64,1,2,4],[2],[0]),([88,13,64,1,2,4,5],[0,2],[0]),([127,64,0,1,2,4,5],[1],[]),([128,16,0,2,3,4,5],[10],[0]),([83,16,64,2,3,4,5],[11],[]),([130,0,1,2,3,4,5],[12],[]),([131,128,1,2,3,4,5],[13],[0]),([133,128,0,1,2,3,5],[],[0,1,2]),([129,0,1,2,3,5],[14],[0]),([129,128,0,1,2,3,5],[13],[]),([129,0,1,2,3,4,5],[],[]),([129,81,0,1,2,3,5],[15],[0]),([132,64,0,1,2,4,5],[1],[]),([129,64,0,1,2,3,5],[16],[]),([132,83,64,1,2,4,5],[1],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_4Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_4Pools wd2Autos wd2Bucket5 6 wd2Block6_4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_4Mem : ∀ ns ∈ wd2Block6_4, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_4Ok
def wd2Block6_5Specs : List PoolSpec := [(1,[(3,1,5),(1,81,64),(2,128,4)]),(12,[]),(6,[]),(3,[(1,3,5),(1,6,5),(1,0,3)]),(1,[(3,1,5),(1,81,4),(2,136,64)]),(18,[]),(0,[]),(1,[]),(11,[(2,16,2)]),(1,[(3,4,5),(1,86,1),(2,91,2)]),(0,[(1,0,1),(1,6,5),(2,43,2)]),(19,[]),(1,[(1,0,1),(1,6,5),(2,43,2)]),(16,[]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(8,[]),(4,[])]
def wd2Block6_5Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block6_5Specs
def wd2Block6_5 : List NodeSpec := [([135,64,1,2,3,4,5],[0],[]),([122,83,64,1,2,4,5],[1,2,3],[]),([137,0,1,2,3,4,5],[4],[]),([79,14,0,1,2,4,5],[5],[]),([138,125,1,2,3,4,5],[5],[0]),([55,36,64,1,2,4,5],[5],[]),([141,0,1,2,3,4,5],[6],[2]),([142,64,1,2,3,4,5],[7],[]),([109,14,0,1,2,3,5],[6],[]),([90,14,64,1,2,3,5],[5,2],[1]),([143,109,1,2,3,4,5],[5],[0]),([144,90,64,1,2,4,5],[7],[]),([88,90,64,1,2,4,5],[5,2],[0]),([92,64,0,1,3,4,5],[8,9],[0]),([146,13,1,2,3,4,5],[2],[0]),([39,114,13,1,2,4,5],[2],[]),([14,114,13,1,2,3,4],[5],[0,2]),([34,145,13,1,2,3,5],[5],[]),([54,39,145,13,1,2,4],[5,2],[]),([57,145,13,1,2,3,4],[5],[4]),([33,44,0,1,3,4,5],[10],[0]),([39,44,0,1,3,4,5],[],[]),([54,44,13,0,1,3,4],[11,12],[0]),([54,45,13,0,1,2,4],[7,13],[]),([34,43,0,1,2,3,5],[14],[0]),([148,0,1,2,3,4,5],[],[]),([131,13,1,2,3,4,5],[2],[0]),([39,147,0,1,2,4,5],[15],[0]),([34,123,0,1,2,3,5],[],[]),([98,13,1,2,3,4,5],[16],[]),([39,97,13,1,2,4,5],[],[]),([14,97,13,1,2,3,4],[5],[0,4,8]),([86,97,13,1,2,3,4],[16],[0]),([100,97,13,1,2,3,5],[5],[0]),([34,97,13,1,2,3,5],[5],[0]),([99,34,13,1,2,3,5],[5],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_5Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_5Pools wd2Autos wd2Bucket5 6 wd2Block6_5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_5Mem : ∀ ns ∈ wd2Block6_5, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_5Ok
def wd2Block6_6Specs : List PoolSpec := [(18,[]),(0,[]),(6,[]),(1,[]),(1,[(3,0,5),(1,0,5)]),(19,[]),(12,[(2,16,2)]),(4,[]),(14,[]),(10,[]),(5,[(1,0,5),(2,13,3)])]
def wd2Block6_6Pools : BT (Option BoundPool) := buildPoolsBT 4 wd2W wd2R wd2Slices wd2Block6_6Specs
def wd2Block6_6 : List NodeSpec := [([86,34,13,0,1,2,3],[0],[]),([14,34,13,0,1,2,3],[0],[4]),([14,38,33,0,1,2,3],[0],[1]),([150,39,0,1,3,4,5],[],[]),([152,39,0,1,2,4,5],[0],[0,2,4]),([14,105,39,0,1,2,3],[1],[0,1]),([80,39,0,1,3,4,5],[],[]),([122,39,0,1,2,4,5],[1],[0]),([15,14,39,0,1,2,4],[0],[4]),([15,39,0,1,2,4,5],[0],[4]),([88,86,39,0,1,2,4],[],[0,2]),([88,39,0,1,2,4,5],[1],[0,2]),([54,108,39,13,1,2,4],[0],[]),([153,13,1,2,3,4,5],[2],[4,8]),([54,124,13,0,1,2,4],[3],[4,8]),([54,38,39,0,1,2,4],[3],[4]),([97,54,39,13,1,2,4],[4],[]),([88,39,13,0,1,2,4],[2],[]),([54,80,13,0,1,3,4],[5,6],[0]),([153,155,13,1,2,3,4],[7,2],[]),([153,154,13,1,2,3,4],[7,3],[4,8]),([158,157,0,1,3,4,5],[8,5,9],[0]),([162,157,0,1,3,4,5],[],[0]),([62,114,1,2,3,4,5],[],[]),([165,114,0,1,2,4,5],[2],[2]),([168,0,1,2,3,4,5],[],[]),([132,16,0,2,3,4,5],[10],[]),([131,83,1,2,3,4,5],[1],[0]),([129,83,0,1,2,3,5],[],[]),([169,0,1,2,3,4,5],[],[0,1]),([163,132,0,1,2,4,5],[],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_6Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block6_6Pools wd2Autos wd2Bucket5 6 wd2Block6_6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block6_6Mem : ∀ ns ∈ wd2Block6_6, Impossible wd2G 6 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket5Ok wd2Block6_6Ok
def wd2Nodes6 : List NodeSpec := wd2Block6_0 ++ wd2Block6_1 ++ wd2Block6_2 ++ wd2Block6_3 ++ wd2Block6_4 ++ wd2Block6_5 ++ wd2Block6_6
def wd2Bucket6 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 6 xs.toFinset) wd2Bucket6 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append wd2Block6_0Mem wd2Block6_1Mem) wd2Block6_2Mem) wd2Block6_3Mem) wd2Block6_4Mem) wd2Block6_5Mem) wd2Block6_6Mem)
def wd2Block7_0Specs : List PoolSpec := [(18,[]),(13,[]),(14,[]),(19,[]),(6,[]),(15,[]),(2,[]),(7,[]),(0,[]),(1,[(1,0,1),(1,9,5)]),(1,[(1,0,5),(1,0,1)]),(12,[]),(0,[(1,0,1),(0,6,5),(1,23,2)]),(1,[(1,0,1),(0,6,5),(1,23,2)]),(0,[(1,0,1),(0,6,5),(1,23,3)]),(10,[]),(1,[(1,0,1),(0,6,5)]),(1,[(1,0,5),(1,0,1),(0,6,5)]),(0,[(1,0,5),(1,0,1),(0,6,5)]),(8,[]),(0,[(1,1,5),(1,0,1),(0,6,5)]),(1,[(1,1,5),(1,0,1),(0,6,5)]),(2,[(1,3,4)]),(4,[(1,6,5),(2,43,2)]),(0,[(1,0,1),(1,6,5),(2,43,2)]),(1,[(1,0,1),(1,6,5),(2,43,2)]),(4,[(1,6,5),(2,43,3)]),(0,[(1,0,1),(1,6,5),(2,43,3)]),(16,[]),(3,[(1,6,5),(2,43,3)]),(0,[(1,0,1),(2,6,5)]),(1,[(1,0,1),(3,6,5)]),(4,[(3,6,5),(1,49,3)]),(3,[(1,0,3),(1,5,7)]),(0,[(1,0,5),(1,0,1)]),(3,[(1,3,5),(1,0,5)]),(17,[]),(4,[]),(5,[(1,3,4)]),(0,[(1,1,5),(1,0,1)]),(5,[(1,3,4),(2,25,0)]),(1,[(1,0,1),(2,6,5)])]
def wd2Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd2W wd2R wd2Slices wd2Block7_0Specs
def wd2Block7_0 : List NodeSpec := [([8,0,1,2,3,4,5],[0,1,2],[]),([10,0,1,2,3,4,5],[3,0,4],[0]),([17,0,1,2,3,4,5],[5,1,6,7,8,9],[0]),([13,9,1,2,3,4,5],[3,1,10],[0]),([20,9,0,2,3,4,5],[1,5,2,8],[]),([16,9,0,2,3,4,5],[3,1],[0]),([14,9,0,1,2,3,4,5],[5,1,11,8],[0]),([24,0,1,3,4,5],[1,7,5,12,13],[0]),([27,0,1,2,4,5],[3,4,14],[0]),([27,0,1,2,3,4,5],[15,5,14,16],[0]),([13,23,1,2,3,4],[15,1,17,18],[0,4]),([16,23,0,2,3,4],[15,19,5,20,21],[0]),([25,23,0,1,2,3,4,5],[0,5,11,22,16],[0,4]),([44,0,1,3,4,5],[15,19,23,24,25],[0]),([45,0,1,2,3,4,5],[1,26,27,28,7,29],[0]),([25,43,0,1,2,3,4,5],[19,0,5,22,9],[0]),([25,48,0,1,2,3,4,5],[5,1,30],[]),([50,0,1,2,3,4,5],[15,31,32,19,8],[0]),([25,49,0,1,2,3,4,5],[0,4,5,31],[0,4]),([33,13,6,1,2,3,4,5],[5,1,33,34,0,10],[0]),([39,13,6,1,2,3,4,5],[5,1,29,10],[0]),([25,13,6,1,2,3,4,5],[1,0,5,11,34],[0,4]),([54,13,6,1,2,3,4],[1,35,10,5,36],[0,4]),([59,6,0,2,3,4,5],[28,19,37],[0,4]),([25,16,6,0,2,3,4,5],[19,5,0,28,38,39],[0]),([26,6,1,2,3,4,5],[0,40],[0,4]),([55,6,0,1,2,3,4,5],[5,19,0],[0]),([54,25,6,0,1,2,4,5],[1,0],[0]),([56,54,0,1,2,3,4,5],[1,5],[0]),([63,54,0,1,2,3,4,5],[1,9],[]),([57,6,0,1,2,3,4,5],[5,19,0],[0,4]),([14,54,6,0,1,2,3,4],[0,1],[0]),([65,64,0,1,2,3,4,5],[0,3,4,11,16],[0,1]),([68,64,0,1,2,3,4,5],[28,3,0,9],[0,1]),([72,64,0,1,2,3,4,5],[0,11,5,1,41],[0,1]),([73,64,0,1,2,3,4,5],[33,31],[0,1]),([33,7,0,1,2,3,4,5],[11,19,0,10],[0]),([13,7,64,1,2,3,4,5],[0,11,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_0Pools wd2Autos wd2Bucket6 7 wd2Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_0Mem : ∀ ns ∈ wd2Block7_0, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_0Ok
def wd2Block7_1Specs : List PoolSpec := [(18,[]),(5,[(1,6,3)]),(12,[]),(15,[]),(1,[(1,1,5),(1,0,1)]),(10,[]),(3,[]),(8,[]),(2,[]),(7,[]),(13,[]),(16,[]),(5,[(1,0,3),(1,64,4)]),(6,[]),(5,[(1,0,3),(2,64,4)]),(4,[]),(1,[(3,0,5),(1,0,5)]),(0,[(1,3,5),(3,0,54)]),(3,[(1,0,3),(1,5,7)]),(2,[(1,0,3),(1,5,64)]),(11,[]),(9,[]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(4,[(1,3,5),(3,4,33)]),(1,[(1,0,5),(3,4,13)]),(4,[(1,3,5)]),(1,[(1,0,5),(3,1,13)]),(5,[(1,0,3),(2,64,5)])]
def wd2Block7_1Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block7_1Specs
def wd2Block7_1 : List NodeSpec := [([16,7,64,0,2,3,4,5],[0,1,2,3,4],[0]),([76,0,1,3,4,5],[0,5],[]),([78,0,1,2,3,4,5],[0,6,7,8,9],[0,1,2]),([13,77,1,2,3,4,5],[0,10,5],[0,4]),([16,77,0,1,2,3,4,5],[11,7,12],[0]),([81,77,0,1,2,3,4,5],[0,13,12],[0,1,2]),([85,0,1,2,3,4,5],[0,6,7,8,9],[0,2,7]),([13,84,1,2,3,4,5],[0,10,5],[0,6,10]),([16,84,0,1,2,3,4,5],[11,7,14,0],[0,2]),([81,84,0,1,2,3,4,5],[0,13,14],[0,1,2]),([86,84,0,1,2,3,5],[0],[0,5,2,7]),([94,0,2,3,4,5],[0,5],[]),([95,0,1,2,3,5],[0,5],[0,1]),([13,93,1,2,3,4],[0,10,5,15],[0]),([97,33,1,2,3,4,5],[0,16,17],[0]),([68,33,0,1,2,3,4,5],[18,19,0,7],[0,1]),([101,33,0,1,2,3,4,5],[18,7],[0]),([100,33,0,1,2,3,5],[0,20,21,17],[0,5,2]),([78,33,0,1,2,3,4,5],[0],[0,1,2]),([34,0,1,2,3,5],[0,22,23,24],[0,3]),([34,33,0,1,2,3,5],[0,22,23,24],[0,5]),([34,0,1,2,3,4,5],[0,22,7,9],[0,2,7]),([34,33,0,1,2,3,4,5],[0,23,24],[0,1,2]),([106,33,1,2,3,4,5],[0],[0,1]),([16,33,0,1,2,3,4,5],[18,7,19,20],[0]),([81,33,0,1,2,3,4,5],[20,18],[0]),([14,33,0,1,2,3,4],[0],[0,1,2,7]),([14,33,0,1,2,3,4,5],[0],[0,1]),([86,33,0,1,2,3,4],[0],[0,1]),([86,33,0,1,2,3,4,5],[0],[0]),([108,33,0,1,2,3,4,5],[0,16],[0]),([97,64,1,2,3,4,5],[0,25],[]),([97,33,64,1,2,3,4,5],[0],[0]),([101,64,0,1,2,3,4,5],[18,7,26],[]),([34,64,0,1,2,3,5],[0,22,24,23],[0,5]),([34,33,64,0,1,2,3,5],[0,24],[0,1]),([16,111,0,1,2,3,4,5],[27,7],[0]),([81,111,0,1,2,3,4,5],[18,27],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_1Pools wd2Autos wd2Bucket6 7 wd2Block7_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_1Mem : ∀ ns ∈ wd2Block7_1, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_1Ok
def wd2Block7_2Specs : List PoolSpec := [(18,[]),(13,[]),(10,[]),(8,[]),(16,[]),(19,[]),(1,[(3,0,5),(1,1,97)]),(4,[(1,3,5)]),(11,[]),(5,[(1,0,4),(1,0,3)]),(12,[]),(5,[(1,3,4),(1,0,4),(1,0,3)]),(1,[]),(4,[]),(2,[(1,0,5),(1,0,3)]),(15,[]),(3,[(1,0,5),(1,0,3)]),(1,[(1,0,1),(1,9,5)]),(1,[(1,0,5),(3,1,13)]),(1,[(1,0,5)]),(1,[(1,0,5),(3,4,13)]),(6,[]),(5,[(1,3,5),(1,0,5),(1,0,3)]),(3,[(1,3,5),(1,6,5),(1,0,3)]),(2,[(1,3,5),(1,0,5),(1,0,3)]),(4,[(1,6,5),(2,43,3)]),(5,[(1,6,3)]),(1,[(3,1,5),(1,1,5)]),(4,[(1,6,5),(2,43,2)]),(14,[]),(12,[(2,16,2)]),(11,[(2,16,2)]),(1,[(1,1,5),(2,16,2)]),(1,[(1,1,5),(2,16,4)]),(5,[(1,0,3),(1,5,7)]),(4,[(3,6,5),(1,49,3)]),(1,[(3,1,5),(1,81,64)]),(3,[(1,0,3),(1,5,7)]),(1,[(1,0,1),(3,6,5)]),(5,[(1,0,3),(2,64,5)]),(5,[(1,0,5),(1,0,3)]),(1,[(3,1,5),(1,81,4)]),(0,[(1,3,5),(3,0,54)]),(3,[]),(2,[]),(7,[]),(1,[(1,4,5),(3,0,14)])]
def wd2Block7_2Pools : BT (Option BoundPool) := buildPoolsBT 6 wd2W wd2R wd2Slices wd2Block7_2Specs
def wd2Block7_2 : List NodeSpec := [([112,0,1,2,3,4,5],[0,1,2],[]),([14,108,0,1,2,3,4],[0,1,2],[]),([113,108,64,1,2,3,4,5],[0],[0]),([115,64,0,1,2,3,4,5],[3,4,5,6],[0]),([13,108,64,1,2,3,4,5],[0,7],[0]),([16,106,64,1,2,3,4,5],[8,9,10],[0]),([81,106,64,1,2,3,4,5],[0,8,10,9],[0,4]),([25,106,64,1,2,5],[0,11,12,13],[0,7,4]),([54,106,64,1,2,4,5],[0],[0,4,2]),([43,13,64,1,2,3,4,5],[4,14,0,15,16,17],[0]),([123,13,64,1,2,3,4,5],[1,16,18],[0]),([39,13,64,1,2,4,5],[0,19],[0,1]),([36,13,64,1,2,3,4,5],[0],[0,1,6]),([38,64,1,2,3,4,5],[0,20],[0,6]),([38,13,64,1,2,3,4,5],[0,21,20],[0,1,6]),([16,13,64,1,2,3,4,5],[4,14,10,1,16],[0]),([81,13,64,1,2,3,4,5],[21,15,0,10,16],[0]),([54,13,64,1,2,4],[0,22,19,1,7,2],[0,5,1,3,2,4,7,8]),([54,13,64,1,2,4,5],[0,1,19,2,23,24],[0,5,4,8]),([14,13,64,1,2,3,4],[0,1,2],[0,6,8,10]),([14,13,64,1,2,3,4,5],[0,21],[0,8,4]),([86,13,64,1,2,3,4],[0,1,2],[0]),([86,13,64,1,2,3,4,5],[0,21],[0]),([126,64,0,1,2,3,4,5],[17,25],[0]),([81,16,64,0,2,3,4,5],[26,21,27],[0,1]),([80,64,0,1,3,4,5],[28,29,30,2,31,32],[0,1]),([80,16,64,0,1,3,4,5],[4,3,26,32],[]),([21,64,0,1,2,3,4,5],[4,0,3,8,33],[0]),([128,0,1,2,3,4,5],[34,0,35,36],[0,1,4,8]),([128,81,0,1,2,3,4,5],[0,8,37],[0]),([128,64,0,1,2,3,4,5],[38,0,36],[0]),([134,81,0,1,2,3,4,5],[36,39],[]),([83,64,1,2,3,4,5],[36,40,21,15],[0,1]),([83,81,64,1,2,3,4,5],[21,36,13,16],[0]),([136,64,0,1,2,3,4,5],[0,8,41],[0,1,2,4,8]),([78,14,0,1,2,3,4,5],[0,42],[0]),([125,0,1,2,3,4,5],[0,43,3,44,45,46],[0,1]),([125,14,0,1,2,3,4,5],[0,21,46],[4,8,0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_2Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_2Pools wd2Autos wd2Bucket6 7 wd2Block7_2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_2Mem : ∀ ns ∈ wd2Block7_2, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_2Ok
def wd2Block7_3Specs : List PoolSpec := [(18,[]),(8,[]),(1,[(1,4,5),(2,14,1)]),(6,[]),(1,[(3,4,5),(1,4,5)]),(3,[]),(2,[]),(7,[]),(13,[]),(10,[]),(16,[]),(19,[]),(11,[]),(1,[(3,4,5),(1,86,1)]),(1,[(3,0,5),(1,0,5)]),(4,[(1,3,5)]),(0,[(1,0,5),(2,13,0)]),(4,[(1,6,5),(2,43,2)]),(1,[(1,0,1),(1,6,5),(2,43,2)]),(0,[(1,0,1),(1,6,5),(2,43,2)]),(15,[]),(1,[(1,0,1),(1,9,5)]),(0,[(1,0,1),(1,6,5)]),(2,[(1,0,3),(1,5,64)]),(12,[]),(2,[(1,0,5),(2,13,3)]),(2,[(1,3,5),(1,0,5)]),(3,[(1,3,5),(1,0,5)]),(3,[(1,0,3),(1,5,7)]),(0,[]),(1,[(1,0,1),(3,6,5)]),(1,[(1,0,5),(3,1,13)]),(0,[(1,0,5),(2,13,1)]),(0,[(1,0,5),(2,13,3)]),(4,[(3,3,5),(1,3,5)]),(4,[(1,3,5),(3,4,33)]),(1,[(1,0,5),(3,4,13)]),(5,[(1,0,3),(1,5,7),(3,4,33)]),(3,[(1,6,5),(2,43,3)])]
def wd2Block7_3Pools : BT (Option BoundPool) := buildPoolsBT 6 wd2W wd2R wd2Slices wd2Block7_3Specs
def wd2Block7_3 : List NodeSpec := [([36,14,64,1,2,3,4,5],[0],[0,1,4,8]),([140,64,0,1,2,3,4,5],[0,1,2],[0,1]),([86,14,64,0,1,2,3,5],[0,3,4],[0,1]),([109,0,1,2,3,4,5],[0,5,1,6,7],[0,1,2]),([109,86,0,1,2,3,4,5],[0],[0]),([90,64,1,2,3,4,5],[0,8,9],[0,1]),([90,86,64,1,2,3,4,5],[0,3],[0,1]),([91,64,0,1,2,3,4,5],[10,1,11,12,13],[0]),([114,13,1,2,3,4,5],[8,14,9,15],[0,8]),([33,145,13,1,2,3,4,5],[0,16,14],[0]),([39,145,13,1,2,3,4,5],[0,14],[0]),([54,145,13,1,2,3,4],[8,14,0,9],[0,8,4]),([44,13,0,1,3,4,5],[9,8,17,18,19],[0,4]),([45,13,0,1,2,3,4,5],[0,20,10,21,8],[0,1]),([33,43,0,1,2,3,4,5],[20,1,22,23,0],[0,1]),([39,43,0,1,2,3,4,5],[24,20,1,25],[0]),([54,43,13,0,1,2,3,4],[20,10,26,0,27,21,8],[0]),([147,0,1,2,3,4,5],[8,28,6,7,29,30,31],[8,0]),([147,13,0,1,2,3,4,5],[31,8,20,28],[0]),([33,123,0,1,2,3,4,5],[24,32],[0]),([39,123,0,1,2,3,4,5],[1,20,0],[0]),([54,123,13,0,1,2,3,4],[8,20,27,31],[0]),([97,13,1,2,3,4,5],[15,14,8,9,0],[0,4,8]),([97,33,13,1,2,3,4,5],[0,14],[0]),([39,33,13,0,1,2,4,5],[0,33,34],[0]),([100,33,13,0,1,2,3,5],[0,33],[0,1,8]),([34,13,0,1,2,3,5],[35,36,37,0],[0,3]),([34,33,13,0,1,2,3,5],[0,36,35],[0,1]),([34,13,0,1,2,3,4,5],[0,36,35],[0,4,6]),([36,33,0,1,2,3,4,5],[0],[1,2,6]),([38,33,0,1,2,3,4,5],[0,36],[0,1,4]),([14,33,13,0,1,2,3,4],[0],[0,1,2,4]),([86,33,13,0,1,2,3,4],[0],[0,1]),([149,39,0,1,2,3,4,5],[38,25,1],[0]),([151,39,0,1,2,3,4,5],[38,1],[0]),([124,0,1,2,3,4,5],[0,5,1,6,7,33],[1,2]),([124,39,0,1,2,3,4,5],[33],[1,2]),([105,39,0,1,2,3,4,5],[33],[0,1,2,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_3Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_3Pools wd2Autos wd2Bucket6 7 wd2Block7_3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_3Mem : ∀ ns ∈ wd2Block7_3, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_3Ok
def wd2Block7_4Specs : List PoolSpec := [(12,[]),(8,[]),(2,[(1,0,5),(2,13,3)]),(3,[(1,6,5),(2,43,3)]),(18,[]),(6,[]),(15,[]),(0,[(1,0,5),(2,13,3)]),(1,[(3,0,5),(1,0,5)]),(4,[(3,3,5),(1,3,5)]),(13,[]),(10,[]),(1,[(1,0,5)]),(4,[(1,6,5),(2,43,2)]),(12,[(2,16,2)]),(11,[(2,16,2)]),(16,[]),(2,[(1,3,5),(1,0,5)]),(3,[(1,3,5),(1,0,5)]),(3,[]),(2,[]),(7,[]),(1,[(1,1,5),(2,16,64)]),(0,[]),(4,[(3,1,5),(1,1,5)]),(5,[(1,0,5)]),(1,[(3,1,5),(1,81,64)]),(0,[(3,1,5),(1,81,0)]),(4,[(1,1,3),(2,5,7)]),(5,[(1,0,5),(2,13,3)])]
def wd2Block7_4Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block7_4Specs
def wd2Block7_4 : List NodeSpec := [([16,39,0,1,2,3,4,5],[0,1,2,3],[0]),([81,39,0,1,2,3,4,5],[4,5,6,3],[0]),([14,39,0,1,2,3,4],[4,7],[0,6,1,4,10]),([14,39,0,1,2,3,4,5],[4,7],[2,1,4,6]),([86,39,0,1,2,3,4],[4],[0,1,6]),([86,39,0,1,2,3,4,5],[4],[0,1,6]),([108,39,13,1,2,3,4,5],[4,8],[0]),([124,13,0,1,2,3,4,5],[4,7],[0,1,2,4]),([38,39,0,1,2,3,4,5],[4,7],[0,4]),([54,39,13,0,1,2,4],[9,4,10,11],[0,4,3,8]),([54,39,13,0,1,2,4,5],[12,5,9],[0]),([14,39,13,0,1,2,3,4],[4,5,7],[2,4,0,1]),([86,39,13,0,1,2,3,4],[4,5],[0,1]),([80,13,0,1,3,4,5],[11,10,13,14,15],[0,4]),([54,16,13,0,1,2,3,4],[16,6,10,0,17],[0]),([122,13,0,1,2,3,4,5],[4,0,5,6,18],[0]),([54,81,13,0,1,2,3,4],[5,0,6],[0]),([14,54,13,0,1,2,3,4],[4],[0,2,4,1,6,8]),([86,54,13,0,1,2,3,4],[4,5],[0,1]),([155,13,0,1,2,3,4],[4,10,11],[4,0]),([155,154,13,0,1,2,3,4],[4,5],[4,0,8]),([155,13,0,1,2,3,4,5],[4,5],[4,0,8]),([157,0,1,3,4,5],[11,1,13],[0,2,4]),([164,114,0,1,2,3,4,5],[4],[0,2]),([146,0,1,2,3,4,5],[4,19,1,20,21],[0,2,6]),([146,114,0,1,2,3,4,5],[4,5],[2,6,8]),([86,114,0,1,2,3,4],[4,10,11],[]),([146,145,0,1,2,3,4,5],[4],[0,4,6]),([166,114,0,1,2,3,4,5],[4,5],[0,2,4]),([127,0,1,2,3,4,5],[16,22,23,1],[0,2,6]),([83,16,0,2,3,4,5],[11,1,24,25],[0,4]),([128,83,0,1,2,3,4,5],[26,27],[0,1]),([132,0,1,2,3,4,5],[28,29,26,23,5],[0,1,2,4]),([132,83,0,1,2,3,4,5],[26,5],[0,1]),([132,81,0,1,2,3,4,5],[26,6,3],[0,1]),([122,83,0,1,2,3,4,5],[26,6,18],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_4Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block7_4Pools wd2Autos wd2Bucket6 7 wd2Block7_4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block7_4Mem : ∀ ns ∈ wd2Block7_4, Impossible wd2G 7 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket6Ok wd2Block7_4Ok
def wd2Nodes7 : List NodeSpec := wd2Block7_0 ++ wd2Block7_1 ++ wd2Block7_2 ++ wd2Block7_3 ++ wd2Block7_4
def wd2Bucket7 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 7 xs.toFinset) wd2Bucket7 := buildBucketsBT_of_mem (forall_append (forall_append (forall_append (forall_append wd2Block7_0Mem wd2Block7_1Mem) wd2Block7_2Mem) wd2Block7_3Mem) wd2Block7_4Mem)
def wd2Block8_0Specs : List PoolSpec := [(13,[]),(5,[(1,6,3)]),(4,[(1,6,3)]),(1,[(1,0,1)]),(0,[]),(19,[]),(18,[]),(15,[]),(10,[]),(1,[(1,0,1),(0,6,5)]),(4,[]),(3,[]),(2,[]),(1,[]),(0,[(1,0,1),(0,6,5)]),(14,[]),(4,[(1,6,5)]),(1,[(1,0,1),(1,9,5)]),(3,[(1,6,5)]),(0,[(1,0,1),(1,6,5)]),(0,[(1,0,1),(2,6,5)]),(1,[(1,0,1),(2,6,5)]),(8,[]),(4,[(3,1,5)]),(1,[(1,0,1),(3,6,5)]),(0,[(1,0,1),(3,6,5)]),(5,[(1,0,5)]),(1,[(1,0,5),(1,0,1)]),(0,[(1,0,5),(1,0,1)]),(5,[]),(0,[(1,1,5),(1,0,1)]),(1,[(1,1,5),(1,0,1)]),(5,[(1,3,4)]),(17,[]),(4,[(1,3,5)]),(3,[(1,3,5)]),(16,[]),(12,[]),(7,[]),(5,[(1,0,3),(1,64,4)]),(6,[]),(5,[(1,0,3),(2,64,4)]),(5,[(1,0,3),(1,5,7)]),(1,[(1,0,5)]),(3,[(1,0,3),(1,5,7)]),(2,[(1,0,3),(1,5,64)]),(5,[(1,0,3),(2,64,5)]),(1,[(3,0,5)]),(5,[(1,0,4),(1,0,3)]),(5,[(1,0,5),(1,0,3)]),(1,[(1,1,5)]),(11,[]),(1,[(3,1,5)])]
def wd2Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd2W wd2R wd2Slices wd2Block8_0Specs
def wd2Block8_0 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4],[0]),([9,0,1,2,3,4,5],[5,6,0,3],[0]),([23,0,1,2,3,4,5],[0,7,8,9,4,10,11,12,13,14],[0,4]),([43,0,1,2,3,4,5],[15,16,0,17,18,19,12],[0,4]),([48,0,1,2,3,4,5],[5,0,20,21],[0]),([49,0,1,2,3,4,5],[8,22,23,24,25],[0,4]),([13,6,1,2,3,4,5],[0,26,27,28,10],[0,4]),([58,6,0,2,3,4,5],[0,29,6,13,10],[4,8]),([16,6,0,2,3,4,5],[0,29,16,30,31],[0,4]),([25,6,0,1,2,3,4,5],[6,32,7,22,33,3],[0,4]),([54,6,0,1,2,3,4,5],[0,34,3,33,35,6,36,7],[0,4]),([7,64,0,1,2,3,4,5],[6,1,37,5,0,3],[0,1]),([75,0,1,2,3,4,5],[6,0,12,38],[0]),([77,0,1,2,3,4,5],[6,39,22,38,40],[0,5,2]),([84,0,1,2,3,4,5],[6,41,22,38,40],[0,5,2,7]),([93,0,1,2,3,4,5],[6,8,11,10,13,22,12,4],[0,5]),([33,0,1,2,3,4,5],[6,42,34,43,22,38,4],[0,5,2,7]),([33,64,0,1,2,3,4,5],[6,5,43,40,44,45,34],[0,5]),([111,0,1,2,3,4,5],[6,46,22,38,43],[0,3]),([108,0,1,2,3,4,5],[0,6,8,43,34],[0]),([108,64,0,1,2,3,4,5],[6,5,43,36,34,0,8,47],[0,5]),([106,64,1,2,3,4,5],[6,48,4,13],[0,9]),([13,64,1,2,3,4,5],[6,43,49,0,8,10],[0,3,1,4,6,10]),([16,64,0,1,2,3,4,5],[1,16,50,36,6,22,51],[0,1,2]),([81,64,0,1,2,3,4,5],[1,23,52,40,6,51],[0,1,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block8_0Pools wd2Autos wd2Bucket7 8 wd2Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_0Mem : ∀ ns ∈ wd2Block8_0, Impossible wd2G 8 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket7Ok wd2Block8_0Ok
def wd2Block8_1Specs : List PoolSpec := [(18,[]),(19,[]),(13,[]),(11,[]),(10,[]),(9,[]),(0,[]),(1,[(1,4,5)]),(1,[(3,4,5)]),(4,[]),(1,[(3,0,5),(1,0,5)]),(0,[(1,0,5),(2,13,0)]),(5,[(1,0,5)]),(4,[(1,6,5)]),(1,[(1,0,1),(1,9,5)]),(0,[(1,0,1),(1,6,5)]),(15,[]),(16,[]),(14,[]),(4,[(3,1,5)]),(1,[(1,0,5),(3,1,13)]),(0,[(1,0,5),(2,13,1)]),(3,[(1,6,5)]),(17,[]),(4,[(1,3,5)]),(1,[(1,0,5)]),(3,[(1,0,3),(1,5,7)]),(2,[(1,0,3),(1,5,64)]),(0,[(1,0,5)]),(5,[(1,0,5),(2,13,3)]),(4,[(2,13,3)]),(8,[]),(7,[]),(0,[(1,0,5),(2,13,3)]),(3,[(1,6,5),(2,43,3)]),(2,[(1,0,5),(2,13,3)]),(12,[]),(5,[(1,3,5),(1,0,5)]),(3,[(1,3,5),(1,0,5)]),(2,[(1,3,5),(1,0,5)]),(1,[(3,0,5),(1,1,97)]),(2,[]),(0,[(3,0,5),(1,1,145)]),(1,[(3,0,5)]),(1,[(1,1,5),(2,16,64)]),(0,[(1,1,5),(2,16,0)]),(5,[]),(6,[]),(1,[(3,1,5),(1,1,5)]),(4,[(3,1,5),(1,1,5)]),(0,[(3,1,5),(1,1,5)]),(1,[(1,1,5),(2,16,2)]),(4,[(1,6,5),(2,43,2)]),(0,[(1,1,5),(2,16,2)]),(1,[(3,1,5),(1,81,64)]),(0,[(3,1,5),(1,81,0)])]
def wd2Block8_1Pools : BT (Option BoundPool) := buildPoolsBT 6 wd2W wd2R wd2Slices wd2Block8_1Specs
def wd2Block8_1 : List NodeSpec := [([14,64,0,1,2,3,4,5],[0,1,2,3,4,5,6,7],[0,5,2,4,7,8]),([86,64,0,1,2,3,4,5],[0,2,1,3,4,5,6,8],[0,5,2,7]),([145,13,1,2,3,4,5],[2,4,9,10,11],[0,4,2]),([43,13,0,1,2,3,4,5],[2,12,13,0,14,15,16,17],[0,4]),([123,0,1,2,3,4,5],[18,19,2,20,21],[0,2,4]),([123,13,0,1,2,3,4,5],[2,22,23,19,17,20,21],[0,4]),([33,13,0,1,2,3,4,5],[0,24,25,17,2,4,26,27,28],[0,3,8,1,4]),([39,0,1,2,3,4,5],[0,29,25,30,31,32,33],[0,3,1,2,4,6,10]),([39,13,0,1,2,3,4,5],[30,25,17,33,2,4,34,35],[0,3,4,1,2]),([16,13,0,1,2,3,4,5],[17,2,13,12,36,3],[0,4]),([81,13,0,1,2,3,4,5],[4,22,16,0,36,3,19],[0,4]),([54,13,0,1,2,3,4],[25,24,37,0],[0,1,4,8,3,5,2,7]),([54,13,0,1,2,3,4,5],[25,24,17,0,2,4,38,39],[0,5,4,8]),([154,13,0,1,2,3,4],[0,17,25,2,4,30],[4,0,1,2]),([154,13,0,1,2,3,4,5],[2,0,4,25,30],[4,0,1]),([156,0,1,2,3,4,5],[17,13,31,40,41,42],[0,2]),([114,0,1,2,3,4,5],[17,0,24,2,4,43],[0,6,8]),([114,145,0,1,2,3,4,5],[2,24,4,0,43],[0,8,6]),([154,145,0,1,2,3,4],[2,0,4,43,9,25],[4,8]),([167,0,1,2,3,4,5],[17,13,44,45],[0,1,2,4,6]),([81,16,0,2,3,4,5],[31,46,47,48,49,50],[0,2,1,4]),([80,0,1,3,4,5],[46,4,18,51,52,53],[0,2,1,4]),([80,16,0,1,3,4,5],[17,18,51,52,46,53],[0,2,4]),([83,0,1,2,3,4,5],[12,19,54,55,47],[0,4,1,2,6]),([83,81,0,1,2,3,4,5],[4,19,22,54,55],[0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_1Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block8_1Pools wd2Autos wd2Bucket7 8 wd2Block8_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block8_1Mem : ∀ ns ∈ wd2Block8_1, Impossible wd2G 8 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket7Ok wd2Block8_1Ok
def wd2Nodes8 : List NodeSpec := wd2Block8_0 ++ wd2Block8_1
def wd2Bucket8 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 8 xs.toFinset) wd2Bucket8 := buildBucketsBT_of_mem (forall_append wd2Block8_0Mem wd2Block8_1Mem)
def wd2Block9_0Specs : List PoolSpec := [(5,[]),(4,[]),(13,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(15,[]),(18,[]),(5,[(1,6,3)]),(1,[]),(0,[]),(5,[(1,0,5)]),(1,[(1,0,5)]),(0,[(1,0,5)]),(16,[]),(1,[(3,0,5)]),(0,[(3,0,5)]),(3,[]),(2,[]),(10,[]),(1,[(1,1,5)]),(4,[(1,6,5)]),(0,[(1,1,5)]),(8,[]),(6,[]),(4,[(3,1,5)]),(1,[(3,1,5)]),(0,[(3,1,5)])]
def wd2Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd2W wd2R wd2Slices wd2Block9_0Specs
def wd2Block9_0 : List NodeSpec := [([6,0,1,2,3,4,5],[0,1,2,3,4,5],[0,4]),([64,0,1,2,3,4,5],[6,7,8,1,9],[0,5,2,7]),([13,0,1,2,3,4,5],[1,10,11,12],[0,9,1,2,5,6,10]),([145,0,1,2,3,4,5],[13,1,14,15,16,2,17,18],[0,9,1,6,2]),([16,0,1,2,3,4,5],[0,13,19,20,21,22],[0,2,1,4]),([81,0,1,2,3,4,5],[0,23,24,25,26],[0,2,1,4])]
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
def wd2Block10_0Specs : List PoolSpec := [(5,[]),(4,[]),(1,[]),(0,[])]
def wd2Block10_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd2W wd2R wd2Slices wd2Block10_0Specs
def wd2Block10_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0,7,1,6,3,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block10_0Ok : checkNodesBT wd2W wd2G wd2Mask wd2Block10_0Pools wd2Autos wd2Bucket9 10 wd2Block10_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Block10_0Mem : ∀ ns ∈ wd2Block10_0, Impossible wd2G 10 (nodeValsBT wd2W ns).toFinset := checkNodesBT_mem (by decide) wd2Pairs wd2WOk (buildPoolsBT_sound wd2SlicesOk) wd2AutosOk wd2Bucket9Ok wd2Block10_0Ok
def wd2Nodes10 : List NodeSpec := wd2Block10_0
def wd2Bucket10 : BT (List (List Nat)) := buildBucketsBT wd2W wd2Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd2G 10 xs.toFinset) wd2Bucket10 := buildBucketsBT_of_mem wd2Block10_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd2Bound : Lower wd2R wd2G 11 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 2,8,12),(VAR 3,4,12),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd2Bucket10Ok (by decide +kernel)
lemma wg43 : Lower (varsOf 125) 0xfffffffffffffffafffffaaafaaaf000 11 := wd2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg44 : Lower (varsOf 111) 0xfffffffffffefffefefafefaeca0eca0 11 := carry_of (swaps := [(2, 4), (1, 4)]) (by decide +kernel) wg43
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg46 : Lower (varsOf 53) 0xfffffafafafaa0a0fffffafafafaa0a0 7 := carry_of (swaps := [(5, 6), (4, 6)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg47 : Lower (varsOf 85) 0xfffffafafffffafafafaa0a0fafaa0a0 7 := carry_of (swaps := [(4, 5)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg48 : Lower (varsOf 116) 0xfffffffffffff0f0fffff0f0f0f00000 7 := carry_of (swaps := [(1, 3), (3, 4), (2, 4), (0, 2)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg49 : Lower (varsOf 21) 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0 4 := carry_of (swaps := [(4, 6), (2, 5), (1, 3), (0, 1)]) (by decide +kernel) wg5
def wd45R : List Nat := varsOf 117
def wd45G : Nat := 0xfffffffffffffafafffffafafafaa0a0
def wd45Pos : List Nat := [5,5,17,17,20,20,33,33,36,36,48,48,65,65,68,68,80,80,96,96]
def wd45Neg : List Nat := [4,1,16,1,16,4,32,1,32,4,32,16,64,1,64,4,64,16,64,32]
def wd45Mask : Nat := fullMask 20
def wd45Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x30cf,0x208a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xc333,0x8221),(0xffff0000ffff0000ffff0000ffff0000,0x30c3c,0x20814),(0xffffffff00000000ffffffff00000000,0xc0fc0,0x80540),(0xffffffffffffffff0000000000000000,0xff000,0x55000)]
def wd45Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,5,2),(1,6,3),(2,7,0),(2,7,1),(0,7,4),(3,10,7),(1,7,4),(1,0,4),(1,1,4),(2,6,3),(1,15,4),(2,15,4),(1,0,3),(1,18,4),(1,1,3),(1,2,4),(2,18,4),(1,3,4),(0,0,1),(3,24,11),(3,24,5),(1,24,2),(1,5,3),(1,2,3),(2,5,2),(1,30,3),(1,31,4),(2,31,4),(2,23,2),(1,0,2),(1,1,2),(2,29,5)]
def wd45W : BT Decor := buildWiresBT 6 wd45Base wd45Steps
def wd45AutoList : List (List (Nat × Nat)) := [[],[(0,2)],[(0,4)],[(0,5)],[(0,6)],[(2,4)],[(2,5)],[(2,6)],[(4,5)],[(4,6)],[(5,6)],[(0,2),(2,4)],[(0,2),(2,5)],[(0,2),(2,6)],[(0,2),(4,5)],[(0,2),(4,6)],[(0,2),(5,6)],[(0,4),(2,4)],[(0,4),(2,5)],[(0,4),(2,6)],[(0,4),(4,5)],[(0,4),(4,6)],[(0,4),(5,6)],[(0,5),(2,4)],[(0,5),(2,5)],[(0,5),(2,6)],[(0,5),(4,5)],[(0,5),(4,6)],[(0,5),(5,6)],[(0,6),(2,4)],[(0,6),(2,5)],[(0,6),(2,6)],[(0,6),(4,5)],[(0,6),(4,6)],[(0,6),(5,6)],[(2,4),(4,5)],[(2,4),(4,6)],[(2,4),(5,6)],[(2,5),(4,5)],[(2,5),(4,6)],[(2,5),(5,6)],[(2,6),(4,5)],[(2,6),(4,6)],[(2,6),(5,6)],[(4,5),(5,6)],[(4,6),(5,6)],[(0,2),(2,4),(4,5)],[(0,2),(2,4),(4,6)],[(0,2),(2,4),(5,6)],[(0,2),(2,5),(4,5)],[(0,2),(2,5),(4,6)],[(0,2),(2,5),(5,6)],[(0,2),(2,6),(4,5)],[(0,2),(2,6),(4,6)],[(0,2),(2,6),(5,6)],[(0,2),(4,5),(5,6)],[(0,2),(4,6),(5,6)],[(0,4),(2,4),(2,5)],[(0,4),(2,4),(2,6)],[(0,4),(2,4),(5,6)],[(0,4),(2,5),(5,6)],[(0,4),(2,6),(5,6)],[(0,4),(4,5),(2,5)],[(0,4),(4,5),(2,6)],[(0,4),(4,5),(5,6)],[(0,4),(4,6),(2,5)],[(0,4),(4,6),(2,6)],[(0,4),(4,6),(5,6)],[(0,5),(2,4),(4,6)],[(0,5),(2,5),(2,4)],[(0,5),(2,5),(2,6)],[(0,5),(2,5),(4,6)],[(0,5),(2,6),(4,6)],[(0,5),(4,5),(2,4)],[(0,5),(4,5),(2,6)],[(0,5),(4,5),(4,6)],[(0,5),(5,6),(2,4)],[(0,5),(5,6),(2,6)],[(0,5),(5,6),(4,6)],[(0,6),(2,4),(4,5)],[(0,6),(2,5),(4,5)],[(0,6),(2,6),(2,4)],[(0,6),(2,6),(2,5)],[(0,6),(2,6),(4,5)],[(0,6),(4,6),(2,4)],[(0,6),(4,6),(2,5)],[(0,6),(4,6),(4,5)],[(0,6),(5,6),(2,4)],[(0,6),(5,6),(2,5)],[(0,6),(5,6),(4,5)],[(2,4),(4,5),(5,6)],[(2,4),(4,6),(5,6)],[(2,5),(4,5),(4,6)],[(2,5),(5,6),(4,6)],[(2,6),(4,6),(4,5)],[(2,6),(5,6),(4,5)],[(0,2),(2,4),(4,5),(5,6)],[(0,2),(2,4),(4,6),(5,6)],[(0,2),(2,5),(4,5),(4,6)],[(0,2),(2,5),(5,6),(4,6)],[(0,2),(2,6),(4,6),(4,5)],[(0,2),(2,6),(5,6),(4,5)],[(0,4),(2,4),(2,5),(5,6)],[(0,4),(2,4),(2,6),(5,6)],[(0,4),(4,5),(2,5),(2,6)],[(0,4),(4,5),(5,6),(2,6)],[(0,4),(4,6),(2,6),(2,5)],[(0,4),(4,6),(5,6),(2,5)],[(0,5),(2,5),(2,4),(4,6)],[(0,5),(2,5),(2,6),(4,6)],[(0,5),(4,5),(2,4),(2,6)],[(0,5),(4,5),(4,6),(2,6)],[(0,5),(5,6),(2,6),(2,4)],[(0,5),(5,6),(4,6),(2,4)],[(0,6),(2,6),(2,4),(4,5)],[(0,6),(2,6),(2,5),(4,5)],[(0,6),(4,6),(2,4),(2,5)],[(0,6),(4,6),(4,5),(2,5)],[(0,6),(5,6),(2,5),(2,4)],[(0,6),(5,6),(4,5),(2,4)]]
def wd45Autos : BT (List (Nat × Nat)) := btOfList 7 wd45AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Pairs : goodPairs wd45G wd45Pos wd45Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45BaseOk : ∀ x ∈ wd45Base, faithful wd45Pos wd45Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45WOk : btAll (fun x => faithful wd45Pos wd45Neg x ∧ x.1 < 2^128) wd45W := buildWiresBT_faithful wd45BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd45G = wd45G) wd45Autos := btAll_ofList (autos_of (by decide +kernel))
def wd45SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 64 0,7),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 4 0,7),some (subcubeFast 1 0,7),some (subcubeFast 96 0,4),some (subcubeFast 48 0,4),some (subcubeFast 36 0,4),some (subcubeFast 20 0,4),some (subcubeFast 17 0,4),some (subcubeFast 5 0,4)]
def wd45Slices : BT (Option (Nat × Nat)) := btOfList 4 wd45SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice0 : Slice wd45R wd45G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafaa0a0fffffafafafaa0a0) (by decide +kernel) wg46
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice1 : Slice wd45R wd45G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 85) (qGoal := 0xfffffafafffffafafafaa0a0fafaa0a0) (by decide +kernel) wg47
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice2 : Slice wd45R wd45G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 101) (qGoal := 0xfffffffffafafafafafafafaa0a0a0a0) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice3 : Slice wd45R wd45G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 113) (qGoal := 0xffffffffffffaaaaffffaaaaaaaa0000) (by decide +kernel) wg27
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice4 : Slice wd45R wd45G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 116) (qGoal := 0xfffffffffffff0f0fffff0f0f0f00000) (by decide +kernel) wg48
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice5 : Slice wd45R wd45G (subcubeFast 96 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 21) (qGoal := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0) (by decide +kernel) wg49
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice6 : Slice wd45R wd45G (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 69) (qGoal := 0xfafafafafafafafaa0a0a0a0a0a0a0a0) (by decide +kernel) wg18
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice7 : Slice wd45R wd45G (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 81) (qGoal := 0xffffaaaaffffaaaaaaaa0000aaaa0000) (by decide +kernel) wg11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice8 : Slice wd45R wd45G (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 97) (qGoal := 0xffffffffaaaaaaaaaaaaaaaa00000000) (by decide +kernel) wg19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice9 : Slice wd45R wd45G (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 100) (qGoal := 0xfffffffff0f0f0f0f0f0f0f000000000) (by decide +kernel) wg20
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Slice10 : Slice wd45R wd45G (subcubeFast 5 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 112) (qGoal := 0xffffffffffff0000ffff000000000000) (by decide +kernel) wg42
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd45R wd45G p.1 p.2) wd45Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd45R wd45G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd45Slice0) (forall_cons (fun _ h => by cases h; exact wd45Slice1) (forall_cons (fun _ h => by cases h; exact wd45Slice2) (forall_cons (fun _ h => by cases h; exact wd45Slice3) (forall_cons (fun _ h => by cases h; exact wd45Slice4) (forall_cons (fun _ h => by cases h; exact wd45Slice5) (forall_cons (fun _ h => by cases h; exact wd45Slice6) (forall_cons (fun _ h => by cases h; exact wd45Slice7) (forall_cons (fun _ h => by cases h; exact wd45Slice8) (forall_cons (fun _ h => by cases h; exact wd45Slice9) (forall_cons (fun _ h => by cases h; exact wd45Slice10) (fun _ h => (List.not_mem_nil h).elim))))))))))))
def wd45Empty : BT (List (List Nat)) := BT.empty
lemma wd45EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G (3 - 1) xs.toFinset) wd45Empty := trivial
def wd45Block3_0Specs : List PoolSpec := [(8,[])]
def wd45Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd45W wd45R wd45Slices wd45Block3_0Specs
def wd45Block3_0 : List NodeSpec := [([21,20,19,6],[0],[]),([25,5,2,3],[],[]),([26,11,2,3],[],[]),([27,11,5,3],[],[]),([34,13,31,1],[],[]),([34,14,18,30],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block3_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block3_0Pools wd45Autos wd45Empty 3 wd45Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block3_0Mem : ∀ ns ∈ wd45Block3_0, Impossible wd45G 3 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45EmptyOk wd45Block3_0Ok
def wd45Nodes3 : List NodeSpec := wd45Block3_0
def wd45Bucket3 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 3 xs.toFinset) wd45Bucket3 := buildBucketsBT_of_mem wd45Block3_0Mem
def wd45Block4_0Specs : List PoolSpec := [(0,[]),(8,[]),(5,[])]
def wd45Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd45W wd45R wd45Slices wd45Block4_0Specs
def wd45Block4_0 : List NodeSpec := [([9,8,2,3,4],[],[]),([10,8,1,2,3],[],[]),([11,0,1,2,3],[],[]),([14,13,7,2,3],[0],[]),([14,13,15,2,3],[],[]),([20,19,6,2,4],[1],[0]),([20,22,6,2,4],[],[]),([21,20,18,6,4],[],[0,1]),([23,14,18,6,2],[2],[11]),([24,11,5,2,3],[],[0,8]),([14,13,31,2,3],[],[]),([23,13,31,1,2],[0],[0]),([34,31,0,1,4],[],[0,1]),([20,22,30,2,4],[],[]),([23,14,18,30,2],[2],[0]),([34,18,30,1,4],[],[0,10,82]),([23,21,20,35,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block4_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block4_0Pools wd45Autos wd45Bucket3 4 wd45Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block4_0Mem : ∀ ns ∈ wd45Block4_0, Impossible wd45G 4 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket3Ok wd45Block4_0Ok
def wd45Nodes4 : List NodeSpec := wd45Block4_0
def wd45Bucket4 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 4 xs.toFinset) wd45Bucket4 := buildBucketsBT_of_mem wd45Block4_0Mem
def wd45Block5_0Specs : List PoolSpec := [(1,[]),(0,[]),(0,[(1,0,1),(1,5,2),(2,6,3)]),(9,[]),(10,[]),(8,[]),(2,[(1,1,3),(1,0,3),(1,0,1)]),(5,[]),(3,[]),(3,[(1,2,3),(1,5,3),(1,5,2)]),(6,[]),(1,[(1,0,1),(1,5,2)]),(3,[(1,3,4)]),(0,[(1,1,2),(1,0,2),(1,0,1)]),(7,[])]
def wd45Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd45W wd45R wd45Slices wd45Block5_0Specs
def wd45Block5_0 : List NodeSpec := [([8,7,1,2,3,4],[0],[0,5,6]),([10,7,0,1,2,3],[],[0,1,2,3]),([12,0,1,2,3,4],[],[0,4,7,9,10]),([11,0,1,2,3],[],[]),([11,7,0,1,2,3],[1],[]),([11,0,1,2,3,4],[],[]),([13,7,1,2,3,4],[1],[0,5,6]),([8,6,1,2,3,4],[1],[6]),([11,6,0,1,2,3],[],[]),([16,0,1,2,3,4],[2],[10]),([17,0,1,2,3,4],[2],[]),([13,15,1,2,3,4],[2],[0,5]),([18,15,6,1,2,4],[0,3,4],[]),([19,6,1,2,3,4],[5],[0,5,10,37]),([22,6,1,2,3,4],[],[0,5]),([20,18,6,2,4],[0,3,5,4,6],[0,1,10]),([14,18,6,2,3,4],[],[0,1,5,10,22]),([23,18,6,1,2,4],[7],[0,1,5,11,40]),([8,5,1,2,3,4],[8],[]),([11,5,0,1,2,3],[],[0]),([18,15,5,1,2,4],[0,3],[]),([29,28,6,0,1,4],[5,4,9],[]),([20,18,6,5,2,4],[4,5,3],[]),([29,18,6,5,1,4],[4,5,3],[]),([32,0,1,2,3,4],[],[9]),([33,0,1,2,3,4],[],[]),([13,31,1,2,3,4],[1],[0]),([23,31,0,1,2,4],[1],[0,1]),([22,30,1,2,3,4],[],[0]),([20,18,30,2,4],[10,4,11],[39,71,10]),([14,18,30,2,3,4],[],[0,71,92]),([23,18,30,1,2,4],[7],[0,10,71]),([34,30,0,1,3,4],[],[0,10,30,1,9,25]),([23,36,35,5,3,4],[12,5,3,4,10,13],[8,9,26,33,38,42,44,78,93]),([29,20,35,5,4],[10,14,4,3],[15,53,71,109]),([21,20,35,5,3,4],[],[0,6,32,33,90,109])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block5_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block5_0Pools wd45Autos wd45Bucket4 5 wd45Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block5_0Mem : ∀ ns ∈ wd45Block5_0, Impossible wd45G 5 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket4Ok wd45Block5_0Ok
def wd45Nodes5 : List NodeSpec := wd45Block5_0
def wd45Bucket5 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 5 xs.toFinset) wd45Bucket5 := buildBucketsBT_of_mem wd45Block5_0Mem
def wd45Block6_0Specs : List PoolSpec := [(0,[]),(4,[(1,5,2),(1,6,3)]),(3,[(1,5,2),(1,6,3)]),(2,[(1,0,1),(1,6,3)]),(1,[(1,0,1),(1,5,2)]),(0,[(1,0,1),(1,5,2)]),(4,[(1,5,2),(2,6,3)]),(3,[(1,5,2),(2,6,3)]),(2,[(1,0,1),(2,6,3)]),(0,[(1,0,1),(1,5,2),(2,6,3)]),(9,[]),(8,[]),(10,[]),(2,[(1,0,3),(1,0,1)]),(3,[(1,0,3),(1,5,2)]),(5,[]),(6,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,2,3),(1,5,2)]),(1,[(1,0,1),(2,5,2)]),(2,[(1,0,1)]),(1,[(1,1,2),(1,0,2),(1,0,1)]),(0,[(1,1,2),(1,0,2),(1,0,1)]),(3,[]),(2,[(1,0,1),(1,1,3)]),(1,[(1,0,2),(1,0,1)]),(7,[]),(0,[(1,0,2),(1,0,1)]),(3,[(1,2,3),(2,29,5)])]
def wd45Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd45W wd45R wd45Slices wd45Block6_0Specs
def wd45Block6_0 : List NodeSpec := [([7,0,1,2,3,4],[0,1,2,3,4],[0,1,2,3]),([7,6,0,1,2,3,4],[4,5],[0,1,2,3]),([15,0,1,2,3,4],[4,6,7,8,9],[0,1,2,3]),([15,6,0,1,2,3,4],[4,10,11,12],[0,1,2,3]),([18,6,1,2,3,4],[4,10,13,14,11,12],[0,5,10]),([23,6,0,1,2,3,4],[15,10,11,5],[0,1,2,3,10,16,22,28]),([7,5,0,1,2,3,4],[16,17,2],[0,1]),([15,5,0,1,2,3,4],[4,11,10,7],[0,1,20]),([28,6,0,1,2,3,4],[4,11,14],[0,2,20]),([18,6,5,1,2,3,4],[12,11,10,18],[0]),([29,6,5,0,1,3,4],[12,11,4,10,19],[0,1]),([31,0,1,2,3,4],[12,3,0,20],[0,1]),([18,30,1,2,3,4],[12,20,13,16],[0,10,39]),([23,30,0,1,2,3,4],[15,12,11,20],[0,10,1,16,39,71]),([36,35,5,3,4],[11,10,21,22,23,12,24],[8,26,38,44,78,93,0]),([20,35,5,2,3,4],[12,25,26,10,27],[0,15,71,93,6,14,24,26,38]),([23,35,5,1,2,3,4],[10,12,16,27,28],[0,6,7,9,13,14,19,35,47,49,55,71,74]),([37,5,0,1,2,3,4],[2,1,29],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block6_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block6_0Pools wd45Autos wd45Bucket5 6 wd45Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block6_0Mem : ∀ ns ∈ wd45Block6_0, Impossible wd45G 6 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket5Ok wd45Block6_0Ok
def wd45Nodes6 : List NodeSpec := wd45Block6_0
def wd45Bucket6 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 6 xs.toFinset) wd45Bucket6 := buildBucketsBT_of_mem wd45Block6_0Mem
def wd45Block7_0Specs : List PoolSpec := [(4,[(1,5,2)]),(3,[(1,5,2)]),(2,[(1,0,1)]),(1,[(1,0,1),(1,5,2)]),(0,[(1,0,1),(1,5,2)]),(8,[]),(9,[]),(10,[]),(1,[(1,0,1),(2,5,2)]),(0,[(1,0,1),(2,5,2)]),(1,[(1,0,2),(1,0,1)]),(0,[(1,0,2),(1,0,1)]),(4,[(1,2,3)]),(3,[(1,2,3)]),(1,[(1,0,1)]),(6,[]),(0,[(1,0,1)]),(5,[])]
def wd45Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd45W wd45R wd45Slices wd45Block7_0Specs
def wd45Block7_0 : List NodeSpec := [([6,0,1,2,3,4],[0,1,2,3,4,5,6,7],[0,10,1,2,16,22]),([6,5,0,1,2,3,4],[7,2,3,4,5,6,1],[0,10,1,16]),([30,0,1,2,3,4],[7,2,8,9],[0,10,1,16]),([35,5,1,2,3,4],[2,1,6,7,10,11],[0,8,38,44,93,5,10,37]),([29,5,0,1,2,3,4],[12,2,13,14,15,7,16,17],[0,9,18,72,2,3,5,6,8,12,15,17,20,23,24,74])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block7_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block7_0Pools wd45Autos wd45Bucket6 7 wd45Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block7_0Mem : ∀ ns ∈ wd45Block7_0, Impossible wd45G 7 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket6Ok wd45Block7_0Ok
def wd45Nodes7 : List NodeSpec := wd45Block7_0
def wd45Bucket7 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 7 xs.toFinset) wd45Bucket7 := buildBucketsBT_of_mem wd45Block7_0Mem
def wd45Block8_0Specs : List PoolSpec := [(3,[]),(4,[]),(2,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(10,[])]
def wd45Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd45W wd45R wd45Slices wd45Block8_0Specs
def wd45Block8_0 : List NodeSpec := [([5,0,1,2,3,4],[0,1,2,3,4,5],[0,9,8,16,14,15])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block8_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block8_0Pools wd45Autos wd45Bucket7 8 wd45Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block8_0Mem : ∀ ns ∈ wd45Block8_0, Impossible wd45G 8 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket7Ok wd45Block8_0Ok
def wd45Nodes8 : List NodeSpec := wd45Block8_0
def wd45Bucket8 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 8 xs.toFinset) wd45Bucket8 := buildBucketsBT_of_mem wd45Block8_0Mem
def wd45Block9_0Specs : List PoolSpec := [(3,[]),(4,[]),(2,[]),(1,[]),(0,[])]
def wd45Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd45W wd45R wd45Slices wd45Block9_0Specs
def wd45Block9_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3,4],[0,2,3,4,5,6,7,18,19,25])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block9_0Ok : checkNodesBT wd45W wd45G wd45Mask wd45Block9_0Pools wd45Autos wd45Bucket8 9 wd45Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Block9_0Mem : ∀ ns ∈ wd45Block9_0, Impossible wd45G 9 (nodeValsBT wd45W ns).toFinset := checkNodesBT_mem (by decide) wd45Pairs wd45WOk (buildPoolsBT_sound wd45SlicesOk) wd45AutosOk wd45Bucket8Ok wd45Block9_0Ok
def wd45Nodes9 : List NodeSpec := wd45Block9_0
def wd45Bucket9 : BT (List (List Nat)) := buildBucketsBT wd45W wd45Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd45G 9 xs.toFinset) wd45Bucket9 := buildBucketsBT_of_mem wd45Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd45Bound : Lower wd45R wd45G 10 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd45Bucket9Ok (by decide +kernel)
lemma wg50 : Lower (varsOf 117) 0xfffffffffffffafafffffafafafaa0a0 10 := wd45Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg51 : Lower (varsOf 119) 0xfffffffffffffafafffffefefefea0a0 11 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,16,18)]) (by decide +kernel) wg50
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg52 : Lower (varsOf 119) 0xfffffffffffffefefffffafafefea0a0 11 := carry_of (swaps := [(5, 6)]) (by decide +kernel) wg51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg53 : Lower (varsOf 125) 0xfffffffffffffffafffffafafafaa0a0 11 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,64,72)]) (by decide +kernel) wg50
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg55 : Lower (varsOf 118) 0xfffffffffffffcfcfffff0f0f0f00000 8 := carry_of (swaps := [(3, 4), (2, 3), (1, 2)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg56 : Lower (varsOf 117) 0xfffffffffffffffffffffafafafaa0a0 8 := lift_of (z := 64) (o := 0) (essPairs := [(VAR 6,0,64)]) (by decide +kernel) wg46
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg57 : Lower (varsOf 118) 0xfffffffffffffcfcfffffcfcfcfccccc 8 := carry_of (swaps := [(1, 6), (5, 6), (4, 5), (2, 4), (0, 2)]) (by decide +kernel) wg56
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg59 : Lower (varsOf 43) 0xffeeffeeeeaaeeaaffeeffeeeeaaeeaa 5 := carry_of (swaps := [(4, 6), (2, 4), (0, 2)]) (by decide +kernel) wg29
def wd60R : List Nat := varsOf 58
def wd60G : Nat := 0xffccffcccccc0000ffccffcccccc0000
def wd60Pos : List Nat := [18,18,26,26,34,34,40,40,42,50,56,56]
def wd60Neg : List Nat := [16,2,24,10,32,2,32,8,10,48,48,24]
def wd60Mask : Nat := fullMask 12
def wd60Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x33f,0x12a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xdcc,0x98c),(0xffff0000ffff0000ffff0000ffff0000,0xe0f,0xe05),(0xffffffff00000000ffffffff00000000,0xff0,0x650)]
def wd60Steps : List (Nat × Nat × Nat) := []
def wd60W : BT Decor := buildWiresBT 2 wd60Base wd60Steps
def wd60AutoList : List (List (Nat × Nat)) := [[],[(1,5),(3,4)]]
def wd60Autos : BT (List (Nat × Nat)) := btOfList 1 wd60AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60Pairs : goodPairs wd60G wd60Pos wd60Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60BaseOk : ∀ x ∈ wd60Base, faithful wd60Pos wd60Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60WOk : btAll (fun x => faithful wd60Pos wd60Neg x ∧ x.1 < 2^128) wd60W := buildWiresBT_faithful wd60BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd60G = wd60G) wd60Autos := btAll_ofList (autos_of (by decide +kernel))
def wd60SliceList : List (Option (Nat × Nat)) := []
def wd60Slices : BT (Option (Nat × Nat)) := btOfList 1 wd60SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd60R wd60G p.1 p.2) wd60Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd60R wd60G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def wd60Empty : BT (List (List Nat)) := BT.empty
lemma wd60EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd60G (3 - 1) xs.toFinset) wd60Empty := trivial
def wd60Block3_0Specs : List PoolSpec := []
def wd60Block3_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd60W wd60R wd60Slices wd60Block3_0Specs
def wd60Block3_0 : List NodeSpec := [([0,1,2,3],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60Block3_0Ok : checkNodesBT wd60W wd60G wd60Mask wd60Block3_0Pools wd60Autos wd60Empty 3 wd60Block3_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60Block3_0Mem : ∀ ns ∈ wd60Block3_0, Impossible wd60G 3 (nodeValsBT wd60W ns).toFinset := checkNodesBT_mem (by decide) wd60Pairs wd60WOk (buildPoolsBT_sound wd60SlicesOk) wd60AutosOk wd60EmptyOk wd60Block3_0Ok
def wd60Nodes3 : List NodeSpec := wd60Block3_0
def wd60Bucket3 : BT (List (List Nat)) := buildBucketsBT wd60W wd60Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd60G 3 xs.toFinset) wd60Bucket3 := buildBucketsBT_of_mem wd60Block3_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd60Bound : Lower wd60R wd60G 4 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,32,40),(VAR 4,2,18),(VAR 5,2,34)]) (by decide +kernel) wd60Bucket3Ok (by decide +kernel)
lemma wg61 : Lower (varsOf 58) 0xffccffcccccc0000ffccffcccccc0000 4 := wd60Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg62 : Lower (varsOf 51) 0xeeeeeeeeaaaa0000eeeeeeeeaaaa0000 4 := carry_of (swaps := [(1, 3), (2, 3), (0, 2)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg63 : Lower (varsOf 57) 0xffaaffaaaaaa0000ffaaffaaaaaa0000 4 := carry_of (swaps := [(0, 1)]) (by decide +kernel) wg61
def wd58R : List Nat := varsOf 59
def wd58G : Nat := 0xffeeffeeeeaacc00ffeeffeeeeaacc00
def wd58Pos : List Nat := [10,10,11,11,17,17,19,19,25,25,26,26,33,33,34,34,35,40,40,41,49,50,50,56,56]
def wd58Neg : List Nat := [8,2,9,3,16,1,18,3,24,9,24,18,32,1,32,2,3,32,8,9,48,48,18,48,24]
def wd58Mask : Nat := fullMask 25
def wd58Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1933fc,0x922ac),(0xcccccccccccccccccccccccccccccccc,0x61cccf,0x4188ca),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x18e0f0f,0x10c0705),(0xffff0000ffff0000ffff0000ffff0000,0x1f00ff0,0x1f00d50),(0xffffffff00000000ffffffff00000000,0x1fff000,0xb25000)]
def wd58Steps : List (Nat × Nat × Nat) := [(1,1,2),(1,1,4),(2,6,2),(3,1,4)]
def wd58W : BT Decor := buildWiresBT 4 wd58Base wd58Steps
def wd58AutoList : List (List (Nat × Nat)) := [[],[(1,3)]]
def wd58Autos : BT (List (Nat × Nat)) := btOfList 1 wd58AutoList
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
def wd58SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,5),some (subcubeFast 8 0,4),some (subcubeFast 2 0,4),some (subcubeFast 17 0,4)]
def wd58Slices : BT (Option (Nat × Nat)) := btOfList 2 wd58SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice0 : Slice wd58R wd58G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 43) (qGoal := 0xffeeffeeeeaaeeaaffeeffeeeeaaeeaa) (by decide +kernel) wg59
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice1 : Slice wd58R wd58G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 51) (qGoal := 0xeeeeeeeeaaaa0000eeeeeeeeaaaa0000) (by decide +kernel) wg62
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice2 : Slice wd58R wd58G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffaaffaaaaaa0000ffaaffaaaaaa0000) (by decide +kernel) wg63
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Slice3 : Slice wd58R wd58G (subcubeFast 17 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 42) (qGoal := 0xffccffcccc00cc00ffccffcccc00cc00) (by decide +kernel) wg28
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd58R wd58G p.1 p.2) wd58Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd58R wd58G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd58Slice0) (forall_cons (fun _ h => by cases h; exact wd58Slice1) (forall_cons (fun _ h => by cases h; exact wd58Slice2) (forall_cons (fun _ h => by cases h; exact wd58Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd58Empty : BT (List (List Nat)) := BT.empty
lemma wd58EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G (4 - 1) xs.toFinset) wd58Empty := trivial
def wd58Block4_0Specs : List PoolSpec := []
def wd58Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd58W wd58R wd58Slices wd58Block4_0Specs
def wd58Block4_0 : List NodeSpec := [([7,0,1,3,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block4_0Ok : checkNodesBT wd58W wd58G wd58Mask wd58Block4_0Pools wd58Autos wd58Empty 4 wd58Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Block4_0Mem : ∀ ns ∈ wd58Block4_0, Impossible wd58G 4 (nodeValsBT wd58W ns).toFinset := checkNodesBT_mem (by decide) wd58Pairs wd58WOk (buildPoolsBT_sound wd58SlicesOk) wd58AutosOk wd58EmptyOk wd58Block4_0Ok
def wd58Nodes4 : List NodeSpec := wd58Block4_0
def wd58Bucket4 : BT (List (List Nat)) := buildBucketsBT wd58W wd58Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd58Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd58G 4 xs.toFinset) wd58Bucket4 := buildBucketsBT_of_mem wd58Block4_0Mem
def wd58Block5_0Specs : List PoolSpec := [(2,[]),(1,[]),(0,[]),(3,[])]
def wd58Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd58W wd58R wd58Slices wd58Block5_0Specs
def wd58Block5_0 : List NodeSpec := [([5,0,1,2,3,4],[0],[]),([6,0,1,2,3,4],[1,0],[0]),([8,0,1,2,3,4],[2,3,0],[])]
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
def wd58Block6_0Specs : List PoolSpec := [(3,[]),(2,[]),(1,[]),(0,[])]
def wd58Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd58W wd58R wd58Slices wd58Block6_0Specs
def wd58Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1])]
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
lemma wd58Bound : Lower wd58R wd58G 7 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,8,10),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) wd58Bucket6Ok (by decide +kernel)
lemma wg64 : Lower (varsOf 59) 0xffeeffeeeeaacc00ffeeffeeeeaacc00 7 := wd58Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg65 : Lower (varsOf 94) 0xfffffcfcfffffcfcfcf0cc00fcf0cc00 7 := carry_of (swaps := [(5, 6), (3, 4), (1, 2), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg66 : Lower (varsOf 110) 0xfffffffffcfcfcfcfcf0fcf0cc00cc00 7 := carry_of (swaps := [(4, 6), (5, 6), (3, 5), (1, 2), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg67 : Lower (varsOf 122) 0xffffffffffffccccffffcc00cc00cc00 7 := carry_of (swaps := [(2, 6), (5, 6), (3, 5), (3, 4), (1, 4), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg68 : Lower (varsOf 62) 0xfffffcf0fcf0cc00fffffcf0fcf0cc00 6 := carry_of (swaps := [(1, 2), (0, 2)]) (by decide +kernel) wg31
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg69 : Lower (varsOf 124) 0xfffffffffffffffffffffff0fff0ff00 6 := carry_of (swaps := [(1, 2), (1, 4), (3, 4), (0, 3)]) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg70 : Lower (varsOf 60) 0xfffffff0fff0ff00fffffff0fff0ff00 5 := carry_of (swaps := [(4, 6), (3, 4), (1, 2)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg71 : Lower (varsOf 78) 0xfcfcfcfcfcfcfcfccc00cc00cc00cc00 4 := carry_of (swaps := [(5, 6), (3, 4), (2, 4)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg72 : Lower (varsOf 90) 0xffffccccffffcccccc00cc00cc00cc00 4 := carry_of (swaps := [(3, 4), (5, 6)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg73 : Lower (varsOf 106) 0xffffffffcccccccccc00cc00cc00cc00 4 := carry_of (swaps := [(4, 6), (5, 6), (3, 5)]) (by decide +kernel) wg61
def wd54R : List Nat := varsOf 126
def wd54G : Nat := 0xfffffffffffffcfcfffffcf0fcf0cc00
def wd54Pos : List Nat := [10,10,14,14,20,20,22,22,26,26,28,28,36,36,38,38,42,42,44,44,48,48,50,50,56,56,66,66,68,68,70,74,76,76,80,80,82,88,88,96,96,98,104,104]
def wd54Neg : List Nat := [8,2,12,6,16,4,18,6,24,18,24,12,32,4,34,6,40,34,40,12,32,16,34,18,40,24,64,2,64,4,6,72,72,12,64,16,18,72,24,64,32,34,72,40]
def wd54Mask : Nat := fullMask 44
def wd54Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x210ccc3c3cf,0x21048c2c2ca),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3700cfcfc,0x26008a8ac),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc63830f0f0f,0xc63830d0d05),(0xffff0000ffff0000ffff0000ffff0000,0x7c03f00ff0,0x5802a00750),(0xffffffff00000000ffffffff00000000,0xf8003fff000,0xb0001575000),(0xffffffffffffffff0000000000000000,0xffffc000000,0x4a594000000)]
def wd54Steps : List (Nat × Nat × Nat) := [(1,1,3),(1,6,4),(1,7,5),(2,8,1),(2,7,5),(1,1,5),(1,3,5),(2,6,4),(1,13,5),(3,4,5),(1,15,3),(1,15,1),(1,6,5),(2,18,1),(2,18,3),(0,18,4),(2,18,4),(1,1,4),(1,3,4),(1,4,5),(2,6,5),(1,26,4),(3,6,5),(2,11,4),(2,25,6),(1,15,6),(1,20,4),(3,3,5),(1,33,4),(3,1,5),(1,35,3),(2,36,4)]
def wd54W : BT Decor := buildWiresBT 6 wd54Base wd54Steps
def wd54AutoList : List (List (Nat × Nat)) := [[],[(2,4)],[(2,5)],[(4,5)],[(2,4),(4,5)],[(2,5),(4,5)]]
def wd54Autos : BT (List (Nat × Nat)) := btOfList 3 wd54AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Pairs : goodPairs wd54G wd54Pos wd54Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54BaseOk : ∀ x ∈ wd54Base, faithful wd54Pos wd54Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54WOk : btAll (fun x => faithful wd54Pos wd54Neg x ∧ x.1 < 2^128) wd54W := buildWiresBT_faithful wd54BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd54G = wd54G) wd54Autos := btAll_ofList (autos_of (by decide +kernel))
def wd54SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 8 0,8),some (subcubeFast 0 8,8),some (subcubeFast 32 0,7),some (subcubeFast 16 0,7),some (subcubeFast 4 0,7),some (subcubeFast 2 0,7),some (subcubeFast 10 0,7),some (subcubeFast 64 0,6),some (subcubeFast 0 2,6),some (subcubeFast 64 2,5),some (subcubeFast 48 0,4),some (subcubeFast 36 0,4),some (subcubeFast 20 0,4)]
def wd54Slices : BT (Option (Nat × Nat)) := btOfList 4 wd54SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice0 : Slice wd54R wd54G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 118) (qGoal := 0xfffffffffffffcfcfffff0f0f0f00000) (by decide +kernel) wg55
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice1 : Slice wd54R wd54G (subcubeFast 0 8) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 118) (qGoal := 0xfffffffffffffcfcfffffcfcfcfccccc) (by decide +kernel) wg57
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice2 : Slice wd54R wd54G (subcubeFast 32 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 94) (qGoal := 0xfffffcfcfffffcfcfcf0cc00fcf0cc00) (by decide +kernel) wg65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice3 : Slice wd54R wd54G (subcubeFast 16 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 110) (qGoal := 0xfffffffffcfcfcfcfcf0fcf0cc00cc00) (by decide +kernel) wg66
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice4 : Slice wd54R wd54G (subcubeFast 4 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffffffffccccffffcc00cc00cc00) (by decide +kernel) wg67
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice5 : Slice wd54R wd54G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 8) (qRoots := varsOf 116) (qGoal := 0xfffffffffffff0f0fffff0f0f0f00000) (by decide +kernel) wg48
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice6 : Slice wd54R wd54G (subcubeFast 10 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 116) (qGoal := 0xfffffffffffff0f0fffff0f0f0f00000) (by decide +kernel) wg48
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice7 : Slice wd54R wd54G (subcubeFast 64 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 62) (qGoal := 0xfffffcf0fcf0cc00fffffcf0fcf0cc00) (by decide +kernel) wg68
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice8 : Slice wd54R wd54G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffffffffffffffffffff0fff0ff00) (by decide +kernel) wg69
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice9 : Slice wd54R wd54G (subcubeFast 64 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfffffff0fff0ff00fffffff0fff0ff00) (by decide +kernel) wg70
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice10 : Slice wd54R wd54G (subcubeFast 48 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 78) (qGoal := 0xfcfcfcfcfcfcfcfccc00cc00cc00cc00) (by decide +kernel) wg71
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice11 : Slice wd54R wd54G (subcubeFast 36 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffccccffffcccccc00cc00cc00cc00) (by decide +kernel) wg72
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Slice12 : Slice wd54R wd54G (subcubeFast 20 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 106) (qGoal := 0xffffffffcccccccccc00cc00cc00cc00) (by decide +kernel) wg73
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd54R wd54G p.1 p.2) wd54Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd54R wd54G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd54Slice0) (forall_cons (fun _ h => by cases h; exact wd54Slice1) (forall_cons (fun _ h => by cases h; exact wd54Slice2) (forall_cons (fun _ h => by cases h; exact wd54Slice3) (forall_cons (fun _ h => by cases h; exact wd54Slice4) (forall_cons (fun _ h => by cases h; exact wd54Slice5) (forall_cons (fun _ h => by cases h; exact wd54Slice6) (forall_cons (fun _ h => by cases h; exact wd54Slice7) (forall_cons (fun _ h => by cases h; exact wd54Slice8) (forall_cons (fun _ h => by cases h; exact wd54Slice9) (forall_cons (fun _ h => by cases h; exact wd54Slice10) (forall_cons (fun _ h => by cases h; exact wd54Slice11) (forall_cons (fun _ h => by cases h; exact wd54Slice12) (fun _ h => (List.not_mem_nil h).elim))))))))))))))
def wd54Empty : BT (List (List Nat)) := BT.empty
lemma wd54EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G (4 - 1) xs.toFinset) wd54Empty := trivial
def wd54Block4_0Specs : List PoolSpec := []
def wd54Block4_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd54W wd54R wd54Slices wd54Block4_0Specs
def wd54Block4_0 : List NodeSpec := [([16,11,13,0,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block4_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block4_0Pools wd54Autos wd54Empty 4 wd54Block4_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block4_0Mem : ∀ ns ∈ wd54Block4_0, Impossible wd54G 4 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54EmptyOk wd54Block4_0Ok
def wd54Nodes4 : List NodeSpec := wd54Block4_0
def wd54Bucket4 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 4 xs.toFinset) wd54Bucket4 := buildBucketsBT_of_mem wd54Block4_0Mem
def wd54Block5_0Specs : List PoolSpec := [(7,[]),(2,[]),(12,[]),(11,[]),(4,[])]
def wd54Block5_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd54W wd54R wd54Slices wd54Block5_0Specs
def wd54Block5_0 : List NodeSpec := [([9,0,2,3,4,5],[],[]),([12,11,7,0,2,4],[0],[]),([15,14,0,1,2,3],[],[]),([12,11,13,0,2,4],[],[]),([15,11,13,0,2,3],[],[0]),([17,13,0,2,3,5],[],[1]),([20,19,0,2,4,5],[],[]),([20,21,0,1,2,5],[],[]),([24,23,18,0,2,5],[1],[]),([25,23,18,0,2,3],[1],[]),([24,23,26,0,2,5],[],[]),([25,12,23,6,0,2],[2,3],[]),([12,29,6,0,2,4],[],[]),([16,11,6,0,2,4],[4],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block5_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block5_0Pools wd54Autos wd54Bucket4 5 wd54Block5_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block5_0Mem : ∀ ns ∈ wd54Block5_0, Impossible wd54G 5 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54Bucket4Ok wd54Block5_0Ok
def wd54Nodes5 : List NodeSpec := wd54Block5_0
def wd54Bucket5 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 5 xs.toFinset) wd54Bucket5 := buildBucketsBT_of_mem wd54Block5_0Mem
def wd54Block6_0Specs : List PoolSpec := [(1,[(1,1,3),(1,6,4),(2,7,5)]),(7,[]),(2,[(1,3,5),(3,1,12)]),(12,[]),(0,[(1,1,3),(1,6,5),(2,18,4)]),(1,[(1,1,3),(1,6,5),(2,18,4)]),(2,[]),(3,[(1,6,5),(2,18,4)]),(3,[]),(4,[]),(0,[(1,3,4),(1,1,4),(1,1,3)]),(1,[(1,3,4),(1,1,4),(1,1,3)]),(11,[]),(9,[]),(0,[(1,3,5),(1,1,5),(1,1,3)]),(1,[(1,3,5),(1,1,5),(1,1,3)]),(3,[(1,4,5),(2,25,6)]),(4,[(1,6,5),(2,18,4)]),(2,[(1,1,5),(3,3,11)])]
def wd54Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd54W wd54R wd54Slices wd54Block6_0Specs
def wd54Block6_0 : List NodeSpec := [([8,0,1,2,3,4,5],[],[0,1,2]),([10,0,1,2,3,4,5],[0],[]),([11,7,0,2,3,4,5],[1],[0,3]),([14,0,1,2,3,4,5],[],[0,2]),([11,13,0,2,3,4,5],[1],[0]),([15,13,0,1,2,3,5],[],[0,1,2]),([19,18,0,2,3,4,5],[2,3],[0]),([21,18,0,1,2,3,5],[2],[0,2]),([22,0,1,2,3,5],[4,5],[]),([22,18,0,1,2,3,5],[6],[]),([22,0,1,2,3,4,5],[],[]),([23,18,0,2,3,4,5],[6],[0]),([25,18,0,1,2,3,4],[6],[0,1]),([15,18,0,1,2,3,4],[6],[]),([19,6,0,2,3,4,5],[3],[]),([22,6,0,1,2,3,5],[7],[]),([27,0,1,2,3,4,5],[],[]),([23,26,0,2,3,4,5],[6],[0]),([24,23,6,0,2,5],[8,9,6,10,11],[0,2,3]),([12,23,6,0,2,4,5],[12],[3,2]),([20,11,6,0,2,4,5],[8,9],[]),([29,6,0,2,3,4,5],[7],[0]),([12,11,6,0,2,4],[13,8,9,14,15],[0,1,3,5]),([12,11,6,0,2,4,5],[1,8,15,14],[]),([25,11,6,0,2,3,4],[3],[5,3]),([15,11,6,0,2,3,4],[1],[0]),([30,0,1,2,3,4,5],[16],[]),([31,0,1,2,3,4,5],[],[2]),([17,6,0,2,3,4,5],[8],[0,1]),([19,11,0,2,3,4,5],[9],[0]),([22,11,0,1,2,3,5],[17],[]),([32,0,1,2,3,4,5],[18],[1]),([25,20,0,1,2,3,4],[18],[3]),([15,20,0,1,2,3,4],[],[]),([12,20,11,0,1,2,4],[8,1],[]),([34,11,0,1,2,3,4],[9],[3]),([37,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block6_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block6_0Pools wd54Autos wd54Bucket5 6 wd54Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block6_0Mem : ∀ ns ∈ wd54Block6_0, Impossible wd54G 6 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54Bucket5Ok wd54Block6_0Ok
def wd54Nodes6 : List NodeSpec := wd54Block6_0
def wd54Bucket6 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 6 xs.toFinset) wd54Bucket6 := buildBucketsBT_of_mem wd54Block6_0Mem
def wd54Block7_0Specs : List PoolSpec := [(0,[(1,1,3),(1,6,4)]),(6,[]),(8,[]),(10,[]),(11,[]),(12,[]),(7,[]),(1,[(1,1,3),(1,6,4)]),(4,[(1,6,4)]),(3,[(1,6,4)]),(2,[(1,1,3)]),(6,[(1,1,3),(2,6,4)]),(1,[(1,1,3),(2,6,4)]),(0,[(1,1,3),(1,6,5)]),(2,[]),(4,[(1,6,5)]),(3,[(1,6,5)]),(1,[(1,1,3),(1,6,5)]),(0,[(1,1,3),(2,6,5)]),(1,[(1,1,3),(2,6,5)]),(1,[(1,1,3)]),(6,[(1,1,3)]),(3,[(3,6,5)]),(0,[(1,1,4),(1,1,3)]),(1,[(1,1,4),(1,1,3)]),(8,[(1,1,5)]),(0,[(1,1,5),(1,1,3)]),(1,[(1,1,5),(1,1,3)]),(4,[]),(3,[(1,4,5)]),(3,[(3,4,5)]),(2,[(1,1,5)]),(0,[(1,1,5),(3,3,11)]),(4,[(3,3,5)]),(2,[(1,1,5),(3,3,11)]),(1,[(1,1,5),(3,3,11)]),(9,[]),(0,[(1,3,5),(1,1,5)]),(1,[(1,3,5),(1,1,5)]),(1,[])]
def wd54Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd54W wd54R wd54Slices wd54Block7_0Specs
def wd54Block7_0 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2]),([7,6,0,1,2,3,4,5],[3,5,4,9],[]),([13,0,1,2,3,4,5],[5,11,10,6,12],[0,1]),([18,0,1,2,3,4,5],[13,14,1,2,15,16,5,17],[0,1]),([18,6,0,1,2,3,4,5],[5,6,10,16],[0,1]),([26,0,1,2,3,4,5],[5,18,19,1,2,14,16],[0,1]),([28,6,0,1,2,3,4,5],[16,5,20,21,15,22],[]),([23,6,0,2,3,4,5],[9,10,4,5,23,24],[0,3]),([11,6,0,2,3,4,5],[16,6,5,25,26,27,28],[0,1,3]),([25,6,0,1,2,3,4,5],[5,10,6,29],[0,3,5,1,2]),([15,6,0,1,2,3,4,5],[5,6,10,20,21,30],[0,1]),([18,11,0,1,2,3,4,5],[5,31,16,15],[0,1]),([20,0,1,2,3,4,5],[16,32,33,34,1,2,35],[0,1,2,3]),([20,11,0,1,2,3,4,5],[16,33,6],[0,1]),([12,11,0,1,2,3,4],[15,16,36,37,38],[3,5,0,1]),([12,11,0,1,2,3,4,5],[16,6,28,38,37],[0,1]),([33,11,0,1,2,3,4],[36,16,5,33],[3,0]),([36,0,1,2,3,4,5],[36,15,1,39,14,22],[5,0,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block7_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block7_0Pools wd54Autos wd54Bucket6 7 wd54Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block7_0Mem : ∀ ns ∈ wd54Block7_0, Impossible wd54G 7 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54Bucket6Ok wd54Block7_0Ok
def wd54Nodes7 : List NodeSpec := wd54Block7_0
def wd54Bucket7 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 7 xs.toFinset) wd54Bucket7 := buildBucketsBT_of_mem wd54Block7_0Mem
def wd54Block8_0Specs : List PoolSpec := [(6,[(1,1,3)]),(3,[]),(4,[]),(2,[(1,1,3)]),(12,[]),(7,[]),(1,[(1,1,3)]),(9,[]),(0,[(1,1,5)]),(5,[(1,1,5)]),(3,[(1,6,5)]),(2,[(1,1,5)]),(1,[(1,1,5)]),(0,[(3,1,5)]),(3,[(3,6,5)]),(2,[(3,1,5)]),(1,[])]
def wd54Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 5 wd54W wd54R wd54Slices wd54Block8_0Specs
def wd54Block8_0 : List NodeSpec := [([6,0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1]),([11,0,1,2,3,4,5],[7,8,2,9,10,11,12],[0,3,2]),([35,0,1,2,3,4,5],[7,2,13,14,15,16],[0,1,2,3,4])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block8_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block8_0Pools wd54Autos wd54Bucket7 8 wd54Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block8_0Mem : ∀ ns ∈ wd54Block8_0, Impossible wd54G 8 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54Bucket7Ok wd54Block8_0Ok
def wd54Nodes8 : List NodeSpec := wd54Block8_0
def wd54Bucket8 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 8 xs.toFinset) wd54Bucket8 := buildBucketsBT_of_mem wd54Block8_0Mem
def wd54Block9_0Specs : List PoolSpec := [(6,[]),(4,[]),(3,[]),(2,[]),(1,[])]
def wd54Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd54W wd54R wd54Slices wd54Block9_0Specs
def wd54Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4],[0,2,1,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block9_0Ok : checkNodesBT wd54W wd54G wd54Mask wd54Block9_0Pools wd54Autos wd54Bucket8 9 wd54Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Block9_0Mem : ∀ ns ∈ wd54Block9_0, Impossible wd54G 9 (nodeValsBT wd54W ns).toFinset := checkNodesBT_mem (by decide) wd54Pairs wd54WOk (buildPoolsBT_sound wd54SlicesOk) wd54AutosOk wd54Bucket8Ok wd54Block9_0Ok
def wd54Nodes9 : List NodeSpec := wd54Block9_0
def wd54Bucket9 : BT (List (List Nat)) := buildBucketsBT wd54W wd54Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd54G 9 xs.toFinset) wd54Bucket9 := buildBucketsBT_of_mem wd54Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd54Bound : Lower wd54R wd54G 10 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 2,16,20),(VAR 3,2,10),(VAR 4,4,20),(VAR 5,4,36),(VAR 6,2,66)]) (by decide +kernel) wd54Bucket9Ok (by decide +kernel)
lemma wg74 : Lower (varsOf 126) 0xfffffffffffffcfcfffffcf0fcf0cc00 10 := wd54Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg75 : Lower (varsOf 63) 0xfffffefafefeeca0fffffefafefeeca0 10 := carry_of (swaps := [(2, 4), (4, 6), (0, 6)]) (by decide +kernel) wg74
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg77 : Lower (varsOf 117) 0xfffffffffffffafafafafafaaaaaa0a0 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) wg21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg78 : Lower (varsOf 107) 0xffffffffffeeffeeffeeffeecc00cc00 8 := carry_of (swaps := [(1, 2), (3, 4), (3, 5), (0, 5)]) (by decide +kernel) wg77
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg80 : Lower (varsOf 90) 0xffffffccffffffcccccc0000cccc0000 5 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (1, 2)]) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg81 : Lower (varsOf 108) 0xfffffffffff0fff0fff0fff000000000 5 := lift_of (z := 4) (o := 0) (essPairs := [(VAR 2,32,36)]) (by decide +kernel) wg5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg82 : Lower (varsOf 106) 0xffffffffffccffccffccffcc00000000 5 := carry_of (swaps := [(1, 2)]) (by decide +kernel) wg81
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg83 : Lower (varsOf 114) 0xffffffffffffcccccccccccccccc0000 5 := carry_of (swaps := [(3, 5), (3, 4), (2, 4), (1, 2)]) (by decide +kernel) wg81
def wd79R : List Nat := varsOf 122
def wd79G : Nat := 0xffffffffffffffccffccffcccccc0000
def wd79Pos : List Nat := [18,18,26,26,34,34,40,40,42,50,56,56,66,66,72,72,74,80,80,88,96,96,112]
def wd79Neg : List Nat := [16,2,24,10,32,2,32,8,10,48,48,24,64,2,64,8,10,64,16,24,64,32,48]
def wd79Mask : Nat := fullMask 23
def wd79Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x1333f,0x1212a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x9cdcc,0x9898c),(0xffff0000ffff0000ffff0000ffff0000,0x4e0e0f,0x4c0e05),(0xffffffff00000000ffffffff00000000,0x700ff0,0x600650),(0xffffffffffffffff0000000000000000,0x7ff000,0x125000)]
def wd79Steps : List (Nat × Nat × Nat) := []
def wd79W : BT Decor := buildWiresBT 3 wd79Base wd79Steps
def wd79AutoList : List (List (Nat × Nat)) := [[],[(1,5),(3,4)]]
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
def wd79SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,5),some (subcubeFast 16 0,5),some (subcubeFast 8 0,5),some (subcubeFast 2 0,5)]
def wd79Slices : BT (Option (Nat × Nat)) := btOfList 2 wd79SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice0 : Slice wd79R wd79G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 90) (qGoal := 0xffffffccffffffcccccc0000cccc0000) (by decide +kernel) wg80
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice1 : Slice wd79R wd79G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 106) (qGoal := 0xffffffffffccffccffccffcc00000000) (by decide +kernel) wg82
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice2 : Slice wd79R wd79G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 114) (qGoal := 0xffffffffffffcccccccccccccccc0000) (by decide +kernel) wg83
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Slice3 : Slice wd79R wd79G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 120) (qGoal := 0xffffffffffffff00ff00ff0000000000) (by decide +kernel) wg6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd79R wd79G p.1 p.2) wd79Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd79R wd79G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd79Slice0) (forall_cons (fun _ h => by cases h; exact wd79Slice1) (forall_cons (fun _ h => by cases h; exact wd79Slice2) (forall_cons (fun _ h => by cases h; exact wd79Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
def wd79Empty : BT (List (List Nat)) := BT.empty
lemma wd79EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd79G (6 - 1) xs.toFinset) wd79Empty := trivial
def wd79Block6_0Specs : List PoolSpec := [(3,[]),(0,[]),(2,[]),(1,[])]
def wd79Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd79W wd79R wd79Slices wd79Block6_0Specs
def wd79Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[])]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd79Bound : Lower wd79R wd79G 7 := lower_of_forestBT (essPairs := [(VAR 1,16,18),(VAR 3,32,40),(VAR 4,2,18),(VAR 5,2,34),(VAR 6,2,66)]) (by decide +kernel) wd79Bucket6Ok (by decide +kernel)
lemma wg84 : Lower (varsOf 122) 0xffffffffffffffccffccffcccccc0000 7 := wd79Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg85 : Lower (varsOf 115) 0xffffffffffffeeeeeeeeeeeeaaaa0000 7 := carry_of (swaps := [(1, 3), (2, 3), (0, 2)]) (by decide +kernel) wg84
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg86 : Lower (varsOf 121) 0xffffffffffffffaaffaaffaaaaaa0000 7 := carry_of (swaps := [(0, 1)]) (by decide +kernel) wg84
def wd76R : List Nat := varsOf 123
def wd76G : Nat := 0xffffffffffffffeeffeeffeeeeaacc00
def wd76Pos : List Nat := [10,10,11,11,17,17,19,19,25,25,26,26,33,33,34,34,35,40,40,41,49,50,50,56,56,65,65,66,66,67,72,72,73,80,80,82,88,96,96,112]
def wd76Neg : List Nat := [8,2,9,3,16,1,18,3,24,9,24,18,32,1,32,2,3,32,8,9,48,48,18,48,24,64,1,64,2,3,64,8,9,64,16,18,24,64,32,48]
def wd76Mask : Nat := fullMask 40
def wd76Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1261933fc,0x1240922ac),(0xcccccccccccccccccccccccccccccccc,0x83861cccf,0x8304188ca),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x11c18e0f0f,0x11810c0705),(0xffff0000ffff0000ffff0000ffff0000,0x9e01f00ff0,0x9c01f00d50),(0xffffffff00000000ffffffff00000000,0xe001fff000,0xc000b25000),(0xffffffffffffffff0000000000000000,0xfffe000000,0x224a000000)]
def wd76Steps : List (Nat × Nat × Nat) := [(1,1,2),(1,6,5),(1,1,5),(1,2,5),(2,8,2)]
def wd76W : BT Decor := buildWiresBT 4 wd76Base wd76Steps
def wd76AutoList : List (List (Nat × Nat)) := [[],[(1,3)]]
def wd76Autos : BT (List (Nat × Nat)) := btOfList 1 wd76AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Pairs : goodPairs wd76G wd76Pos wd76Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76BaseOk : ∀ x ∈ wd76Base, faithful wd76Pos wd76Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76WOk : btAll (fun x => faithful wd76Pos wd76Neg x ∧ x.1 < 2^128) wd76W := buildWiresBT_faithful wd76BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw wd76G = wd76G) wd76Autos := btAll_ofList (autos_of (by decide +kernel))
def wd76SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 32 0,8),some (subcubeFast 16 0,8),some (subcubeFast 1 0,8),some (subcubeFast 64 0,7),some (subcubeFast 8 0,7),some (subcubeFast 2 0,7),some (subcubeFast 0 16,6),some (subcubeFast 64 16,5),some (subcubeFast 72 0,4),some (subcubeFast 66 0,4),some (subcubeFast 42 0,4)]
def wd76Slices : BT (Option (Nat × Nat)) := btOfList 4 wd76SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice0 : Slice wd76R wd76G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 91) (qGoal := 0xffffffeeffffffeeeeaacc00eeaacc00) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice1 : Slice wd76R wd76G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 107) (qGoal := 0xffffffffffeeffeeffeeffeecc00cc00) (by decide +kernel) wg78
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice2 : Slice wd76R wd76G (subcubeFast 1 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffffffffffccffccffcccc00cc00) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice3 : Slice wd76R wd76G (subcubeFast 64 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 59) (qGoal := 0xffeeffeeeeaacc00ffeeffeeeeaacc00) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice4 : Slice wd76R wd76G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 115) (qGoal := 0xffffffffffffeeeeeeeeeeeeaaaa0000) (by decide +kernel) wg85
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice5 : Slice wd76R wd76G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffaaffaaffaaaaaa0000) (by decide +kernel) wg86
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice6 : Slice wd76R wd76G (subcubeFast 0 16) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 107) (qGoal := 0xffffffffffffffffffeeffeeeeaaeeaa) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice7 : Slice wd76R wd76G (subcubeFast 64 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 43) (qGoal := 0xffeeffeeeeaaeeaaffeeffeeeeaaeeaa) (by decide +kernel) wg59
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice8 : Slice wd76R wd76G (subcubeFast 72 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 51) (qGoal := 0xeeeeeeeeaaaa0000eeeeeeeeaaaa0000) (by decide +kernel) wg62
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice9 : Slice wd76R wd76G (subcubeFast 66 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xffaaffaaaaaa0000ffaaffaaaaaa0000) (by decide +kernel) wg63
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Slice10 : Slice wd76R wd76G (subcubeFast 42 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 81) (qGoal := 0xffffaaaaffffaaaaaaaa0000aaaa0000) (by decide +kernel) wg11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd76R wd76G p.1 p.2) wd76Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd76R wd76G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd76Slice0) (forall_cons (fun _ h => by cases h; exact wd76Slice1) (forall_cons (fun _ h => by cases h; exact wd76Slice2) (forall_cons (fun _ h => by cases h; exact wd76Slice3) (forall_cons (fun _ h => by cases h; exact wd76Slice4) (forall_cons (fun _ h => by cases h; exact wd76Slice5) (forall_cons (fun _ h => by cases h; exact wd76Slice6) (forall_cons (fun _ h => by cases h; exact wd76Slice7) (forall_cons (fun _ h => by cases h; exact wd76Slice8) (forall_cons (fun _ h => by cases h; exact wd76Slice9) (forall_cons (fun _ h => by cases h; exact wd76Slice10) (fun _ h => (List.not_mem_nil h).elim))))))))))))
def wd76Empty : BT (List (List Nat)) := BT.empty
lemma wd76EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd76G (6 - 1) xs.toFinset) wd76Empty := trivial
def wd76Block6_0Specs : List PoolSpec := [(10,[]),(7,[]),(2,[(1,2,5),(1,1,5),(1,1,2)])]
def wd76Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 2 wd76W wd76R wd76Slices wd76Block6_0Specs
def wd76Block6_0 : List NodeSpec := [([9,8,6,0,3,4],[0,1,2],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block6_0Ok : checkNodesBT wd76W wd76G wd76Mask wd76Block6_0Pools wd76Autos wd76Empty 6 wd76Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block6_0Mem : ∀ ns ∈ wd76Block6_0, Impossible wd76G 6 (nodeValsBT wd76W ns).toFinset := checkNodesBT_mem (by decide) wd76Pairs wd76WOk (buildPoolsBT_sound wd76SlicesOk) wd76AutosOk wd76EmptyOk wd76Block6_0Ok
def wd76Nodes6 : List NodeSpec := wd76Block6_0
def wd76Bucket6 : BT (List (List Nat)) := buildBucketsBT wd76W wd76Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd76G 6 xs.toFinset) wd76Bucket6 := buildBucketsBT_of_mem wd76Block6_0Mem
def wd76Block7_0Specs : List PoolSpec := [(10,[]),(2,[(1,1,2),(1,6,5)]),(1,[]),(6,[]),(8,[]),(9,[]),(2,[(1,1,5),(1,1,2)]),(6,[(1,1,5)]),(3,[(1,1,2)]),(2,[(1,1,5),(2,8,2)]),(7,[]),(2,[(1,2,5),(1,1,5)])]
def wd76Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd76W wd76R wd76Slices wd76Block7_0Specs
def wd76Block7_0 : List NodeSpec := [([7,0,1,2,3,4,5],[0,1,2,3,4,5],[]),([8,6,0,2,3,4,5],[0,5,6,7,8],[0]),([7,8,0,1,2,3,4,5],[0,4,5],[]),([10,0,1,2,3,4,5],[0,5,9,3,2],[]),([9,8,0,1,2,3,4],[0,10,11,4,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block7_0Ok : checkNodesBT wd76W wd76G wd76Mask wd76Block7_0Pools wd76Autos wd76Bucket6 7 wd76Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block7_0Mem : ∀ ns ∈ wd76Block7_0, Impossible wd76G 7 (nodeValsBT wd76W ns).toFinset := checkNodesBT_mem (by decide) wd76Pairs wd76WOk (buildPoolsBT_sound wd76SlicesOk) wd76AutosOk wd76Bucket6Ok wd76Block7_0Ok
def wd76Nodes7 : List NodeSpec := wd76Block7_0
def wd76Bucket7 : BT (List (List Nat)) := buildBucketsBT wd76W wd76Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd76G 7 xs.toFinset) wd76Bucket7 := buildBucketsBT_of_mem wd76Block7_0Mem
def wd76Block8_0Specs : List PoolSpec := [(10,[]),(2,[(1,1,2)]),(1,[(1,1,2)]),(4,[]),(3,[]),(7,[]),(2,[(1,1,5)]),(0,[(1,1,5)]),(1,[(1,1,5)]),(9,[]),(5,[])]
def wd76Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd76W wd76R wd76Slices wd76Block8_0Specs
def wd76Block8_0 : List NodeSpec := [([6,0,1,2,3,4,5],[0,1,2,3,4],[0,1]),([8,0,1,2,3,4,5],[0,5,6,7,8,4,9,10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block8_0Ok : checkNodesBT wd76W wd76G wd76Mask wd76Block8_0Pools wd76Autos wd76Bucket7 8 wd76Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block8_0Mem : ∀ ns ∈ wd76Block8_0, Impossible wd76G 8 (nodeValsBT wd76W ns).toFinset := checkNodesBT_mem (by decide) wd76Pairs wd76WOk (buildPoolsBT_sound wd76SlicesOk) wd76AutosOk wd76Bucket7Ok wd76Block8_0Ok
def wd76Nodes8 : List NodeSpec := wd76Block8_0
def wd76Bucket8 : BT (List (List Nat)) := buildBucketsBT wd76W wd76Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd76G 8 xs.toFinset) wd76Bucket8 := buildBucketsBT_of_mem wd76Block8_0Mem
def wd76Block9_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(4,[]),(5,[]),(3,[])]
def wd76Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd76W wd76R wd76Slices wd76Block9_0Specs
def wd76Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block9_0Ok : checkNodesBT wd76W wd76G wd76Mask wd76Block9_0Pools wd76Autos wd76Bucket8 9 wd76Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Block9_0Mem : ∀ ns ∈ wd76Block9_0, Impossible wd76G 9 (nodeValsBT wd76W ns).toFinset := checkNodesBT_mem (by decide) wd76Pairs wd76WOk (buildPoolsBT_sound wd76SlicesOk) wd76AutosOk wd76Bucket8Ok wd76Block9_0Ok
def wd76Nodes9 : List NodeSpec := wd76Block9_0
def wd76Bucket9 : BT (List (List Nat)) := buildBucketsBT wd76W wd76Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd76G 9 xs.toFinset) wd76Bucket9 := buildBucketsBT_of_mem wd76Block9_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd76Bound : Lower wd76R wd76G 10 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 1,8,10),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd76Bucket9Ok (by decide +kernel)
lemma wg87 : Lower (varsOf 123) 0xffffffffffffffeeffeeffeeeeaacc00 10 := wd76Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg88 : Lower (varsOf 95) 0xfffffffefffffffefefeeca0fefeeca0 10 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (0, 1)]) (by decide +kernel) wg87
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg89 : Lower (varsOf 123) 0xffffffffffffffeeffffeeaaeeeecc00 10 := carry_of (swaps := [(4, 5), (3, 5), (0, 1)]) (by decide +kernel) wg87
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg90 : Lower (varsOf 126) 0xfffffffffffffffcfffffcf0fcfccc00 10 := carry_of (swaps := [(4, 5), (3, 5), (1, 2), (0, 1)]) (by decide +kernel) wg87
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg91 : Lower (varsOf 119) 0xfffffffffffffffffffffefefefeecec 9 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) wg56
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg92 : Lower (varsOf 55) 0xfffffafafefea0a0fffffafafefea0a0 8 := carry_of (swaps := [(1, 4), (4, 6), (2, 6), (2, 3), (0, 3)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg93 : Lower (varsOf 55) 0xfffffefefefeececfffffefefefeecec 8 := carry_of (swaps := [(3, 6), (1, 3)]) (by decide +kernel) wg56
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg94 : Lower (varsOf 107) 0xffffffffffeeffeeeeaaeeaacc00cc00 8 := carry_of (swaps := [(4, 5)]) (by decide +kernel) wg13
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg95 : Lower (varsOf 93) 0xfffffffafffffffafafaa0a0fafaa0a0 8 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (0, 1)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg96 : Lower (varsOf 109) 0xfffffffffffafffafafafafaa0a0a0a0 8 := carry_of (swaps := [(3, 4), (2, 4), (0, 1)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg97 : Lower (varsOf 124) 0xfffffffffffffff0fffff0f0f0f00000 8 := carry_of (swaps := [(1, 2), (3, 4)]) (by decide +kernel) wg23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg98 : Lower (varsOf 117) 0xfffffffffffffffffffffafaffffa0a0 6 := carry_of (swaps := [(1, 2), (2, 3), (3, 4), (0, 4)]) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg99 : Lower (varsOf 125) 0xfffffffffffffffffffffffaffffffa0 7 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,0,8)]) (by decide +kernel) wg98
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg100 : Lower (varsOf 31) 0xfefeeca0fefeeca0fefeeca0fefeeca0 7 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg101 : Lower (varsOf 59) 0xffffeeaaeeeecc00ffffeeaaeeeecc00 7 := carry_of (swaps := [(4, 5), (3, 5), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg102 : Lower (varsOf 91) 0xffffffeeffffffeeeeeecc00eeeecc00 7 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (0, 2)]) (by decide +kernel) wg84
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg103 : Lower (varsOf 62) 0xfffffcf0fcfccc00fffffcf0fcfccc00 7 := carry_of (swaps := [(4, 5), (3, 5), (1, 2), (0, 1)]) (by decide +kernel) wg64
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg104 : Lower (varsOf 94) 0xfffffffcfffffffcfcfccc00fcfccc00 7 := carry_of (swaps := [(3, 4), (4, 5), (2, 5)]) (by decide +kernel) wg84
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg105 : Lower (varsOf 122) 0xffffffffffffffccffffcc00cccccc00 7 := carry_of (swaps := [(4, 5), (3, 5)]) (by decide +kernel) wg84
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg106 : Lower (varsOf 109) 0xfffffffffffffffffffafffaffa0ffa0 6 := carry_of (swaps := [(1, 2), (2, 3), (0, 3)]) (by decide +kernel) wg32
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg107 : Lower (varsOf 54) 0xfffffcfcfcfcccccfffffcfcfcfccccc 5 := carry_of (swaps := [(4, 6), (3, 4), (2, 3), (1, 2)]) (by decide +kernel) wg29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg108 : Lower (varsOf 27) 0xeeeecc00eeeecc00eeeecc00eeeecc00 4 := carry_of (swaps := [(3, 4), (4, 5), (2, 5), (0, 2)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg109 : Lower (varsOf 30) 0xfcfccc00fcfccc00fcfccc00fcfccc00 4 := carry_of (swaps := [(3, 4), (4, 5), (2, 5)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg110 : Lower (varsOf 58) 0xffffcc00cccccc00ffffcc00cccccc00 4 := carry_of (swaps := [(4, 5), (3, 5)]) (by decide +kernel) wg61
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wg111 : Lower (varsOf 82) 0xffffccccffffcccccccc0000cccc0000 4 := carry_of (swaps := [(4, 5), (2, 3), (1, 2)]) (by decide +kernel) wg5
def wd1R : List Nat := varsOf 127
def wd1G : Nat := 0xfffffffffffffffefffffefafefeeca0
def wd1Pos : List Nat := [5,5,7,7,10,10,11,11,13,13,14,14,17,17,18,18,19,20,20,22,25,25,26,28,28,33,33,35,35,36,36,38,38,41,41,42,42,44,44,48,48,50,56,56,65,65,66,66,67,68,68,70,72,72,73,76,80,80,88,96,96,98,104]
def wd1Neg : List Nat := [4,1,6,3,8,2,9,3,12,9,12,6,16,1,16,2,3,16,4,6,24,9,24,24,12,32,1,34,3,32,4,34,6,40,9,40,34,40,12,32,16,34,40,24,64,1,64,2,3,64,4,6,64,8,9,12,64,16,24,64,32,34,40]
def wd1Mask : Nat := fullMask 63
def wd1Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x4130061e3133cf,0x412004142122ca),(0xcccccccccccccccccccccccccccccccc,0x2009c2199849ccfc,0x20098211980988ac),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x8e0061e18e0f0f,0x8c0041410c0d05),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x44f00c7e01f00ff0,0x44e00c6e01f00750),(0xffff0000ffff0000ffff0000ffff0000,0x7000f8001fff000,0x600090000d25000),(0xffffffff00000000ffffffff00000000,0x78000ffffe000000,0x700006baaa000000),(0xffffffffffffffff0000000000000000,0x7ffff00000000000,0x912500000000000)]
def wd1Steps : List (Nat × Nat × Nat) := [(1,0,2),(1,7,5),(1,8,6),(2,9,0),(2,9,2),(2,9,5),(2,8,6),(1,0,6),(1,2,6),(1,5,6),(1,7,6),(1,16,0),(1,16,2),(2,7,5),(1,20,6),(1,12,1),(1,1,5),(1,12,4),(2,12,4),(1,0,4),(1,2,4),(1,4,6),(2,28,5),(1,1,4),(2,30,5),(1,3,4),(2,3,4),(1,0,5),(1,2,5),(2,7,6),(1,36,5),(2,14,5),(2,16,7),(3,16,7),(2,14,2),(1,41,5)]
def wd1W : BT Decor := buildWiresBT 6 wd1Base wd1Steps
def wd1AutoList : List (List (Nat × Nat)) := [[],[(0,2)],[(0,5)],[(2,5)],[(0,2),(2,5)],[(0,5),(2,5)]]
def wd1Autos : BT (List (Nat × Nat)) := btOfList 3 wd1AutoList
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
def wd1SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 16 0,11),some (subcubeFast 8 0,11),some (subcubeFast 2 0,11),some (subcubeFast 64 0,10),some (subcubeFast 32 0,10),some (subcubeFast 4 0,10),some (subcubeFast 1 0,10),some (subcubeFast 0 8,9),some (subcubeFast 72 0,8),some (subcubeFast 64 8,8),some (subcubeFast 20 0,8),some (subcubeFast 34 0,8),some (subcubeFast 18 0,8),some (subcubeFast 6 0,8),some (subcubeFast 3 0,8),some (subcubeFast 0 2,7),some (subcubeFast 96 0,7),some (subcubeFast 68 0,7),some (subcubeFast 36 0,7),some (subcubeFast 65 0,7),some (subcubeFast 33 0,7),some (subcubeFast 5 0,7),some (subcubeFast 74 0,7),some (subcubeFast 66 8,7),some (subcubeFast 16 2,6),some (subcubeFast 65 8,5),some (subcubeFast 100 0,4),some (subcubeFast 97 0,4),some (subcubeFast 69 0,4),some (subcubeFast 53 0,4),some (subcubeFast 45 0,4)]
def wd1Slices : BT (Option (Nat × Nat)) := btOfList 5 wd1SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice0 : Slice wd1R wd1G (subcubeFast 16 0) 11 := slice_fast_direct (zDead := 0) (qRoots := varsOf 111) (qGoal := 0xfffffffffffefffefefafefaeca0eca0) (by decide +kernel) wg44
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice1 : Slice wd1R wd1G (subcubeFast 8 0) 11 := slice_fast_direct (zDead := 0) (qRoots := varsOf 119) (qGoal := 0xfffffffffffffefefffffafafefea0a0) (by decide +kernel) wg52
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice2 : Slice wd1R wd1G (subcubeFast 2 0) 11 := slice_fast_direct (zDead := 0) (qRoots := varsOf 125) (qGoal := 0xfffffffffffffffafffffafafafaa0a0) (by decide +kernel) wg53
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice3 : Slice wd1R wd1G (subcubeFast 64 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 63) (qGoal := 0xfffffefafefeeca0fffffefafefeeca0) (by decide +kernel) wg75
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice4 : Slice wd1R wd1G (subcubeFast 32 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 95) (qGoal := 0xfffffffefffffffefefeeca0fefeeca0) (by decide +kernel) wg88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice5 : Slice wd1R wd1G (subcubeFast 4 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 123) (qGoal := 0xffffffffffffffeeffffeeaaeeeecc00) (by decide +kernel) wg89
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice6 : Slice wd1R wd1G (subcubeFast 1 0) 10 := slice_fast_direct (zDead := 0) (qRoots := varsOf 126) (qGoal := 0xfffffffffffffffcfffffcf0fcfccc00) (by decide +kernel) wg90
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice7 : Slice wd1R wd1G (subcubeFast 0 8) 9 := slice_fast_direct (zDead := 0) (qRoots := varsOf 119) (qGoal := 0xfffffffffffffffffffffefefefeecec) (by decide +kernel) wg91
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice8 : Slice wd1R wd1G (subcubeFast 72 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 55) (qGoal := 0xfffffafafefea0a0fffffafafefea0a0) (by decide +kernel) wg92
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice9 : Slice wd1R wd1G (subcubeFast 64 8) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 55) (qGoal := 0xfffffefefefeececfffffefefefeecec) (by decide +kernel) wg93
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice10 : Slice wd1R wd1G (subcubeFast 20 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 107) (qGoal := 0xffffffffffeeffeeeeaaeeaacc00cc00) (by decide +kernel) wg94
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice11 : Slice wd1R wd1G (subcubeFast 34 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 93) (qGoal := 0xfffffffafffffffafafaa0a0fafaa0a0) (by decide +kernel) wg95
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice12 : Slice wd1R wd1G (subcubeFast 18 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 109) (qGoal := 0xfffffffffffafffafafafafaa0a0a0a0) (by decide +kernel) wg96
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice13 : Slice wd1R wd1G (subcubeFast 6 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 121) (qGoal := 0xffffffffffffffaaffffaaaaaaaa0000) (by decide +kernel) wg25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice14 : Slice wd1R wd1G (subcubeFast 3 0) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 124) (qGoal := 0xfffffffffffffff0fffff0f0f0f00000) (by decide +kernel) wg97
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice15 : Slice wd1R wd1G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 125) (qGoal := 0xfffffffffffffffffffffffaffffffa0) (by decide +kernel) wg99
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice16 : Slice wd1R wd1G (subcubeFast 96 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 31) (qGoal := 0xfefeeca0fefeeca0fefeeca0fefeeca0) (by decide +kernel) wg100
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice17 : Slice wd1R wd1G (subcubeFast 68 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 59) (qGoal := 0xffffeeaaeeeecc00ffffeeaaeeeecc00) (by decide +kernel) wg101
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice18 : Slice wd1R wd1G (subcubeFast 36 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 91) (qGoal := 0xffffffeeffffffeeeeeecc00eeeecc00) (by decide +kernel) wg102
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice19 : Slice wd1R wd1G (subcubeFast 65 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 62) (qGoal := 0xfffffcf0fcfccc00fffffcf0fcfccc00) (by decide +kernel) wg103
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice20 : Slice wd1R wd1G (subcubeFast 33 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 94) (qGoal := 0xfffffffcfffffffcfcfccc00fcfccc00) (by decide +kernel) wg104
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice21 : Slice wd1R wd1G (subcubeFast 5 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 122) (qGoal := 0xffffffffffffffccffffcc00cccccc00) (by decide +kernel) wg105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice22 : Slice wd1R wd1G (subcubeFast 74 0) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafaa0a0fffffafafafaa0a0) (by decide +kernel) wg46
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice23 : Slice wd1R wd1G (subcubeFast 66 8) 7 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafaa0a0fffffafafafaa0a0) (by decide +kernel) wg46
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice24 : Slice wd1R wd1G (subcubeFast 16 2) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 109) (qGoal := 0xfffffffffffffffffffafffaffa0ffa0) (by decide +kernel) wg106
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice25 : Slice wd1R wd1G (subcubeFast 65 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 54) (qGoal := 0xfffffcfcfcfcccccfffffcfcfcfccccc) (by decide +kernel) wg107
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice26 : Slice wd1R wd1G (subcubeFast 100 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 27) (qGoal := 0xeeeecc00eeeecc00eeeecc00eeeecc00) (by decide +kernel) wg108
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice27 : Slice wd1R wd1G (subcubeFast 97 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 30) (qGoal := 0xfcfccc00fcfccc00fcfccc00fcfccc00) (by decide +kernel) wg109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice28 : Slice wd1R wd1G (subcubeFast 69 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 58) (qGoal := 0xffffcc00cccccc00ffffcc00cccccc00) (by decide +kernel) wg110
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice29 : Slice wd1R wd1G (subcubeFast 53 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 74) (qGoal := 0xffccffccffccffcccc00cc00cc00cc00) (by decide +kernel) wg12
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Slice30 : Slice wd1R wd1G (subcubeFast 45 0) 4 := slice_fast_direct (zDead := 0) (qRoots := varsOf 82) (qGoal := 0xffffccccffffcccccccc0000cccc0000) (by decide +kernel) wg111
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice wd1R wd1G p.1 p.2) wd1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice wd1R wd1G p.1 p.2) (forall_cons (fun _ h => by cases h; exact wd1Slice0) (forall_cons (fun _ h => by cases h; exact wd1Slice1) (forall_cons (fun _ h => by cases h; exact wd1Slice2) (forall_cons (fun _ h => by cases h; exact wd1Slice3) (forall_cons (fun _ h => by cases h; exact wd1Slice4) (forall_cons (fun _ h => by cases h; exact wd1Slice5) (forall_cons (fun _ h => by cases h; exact wd1Slice6) (forall_cons (fun _ h => by cases h; exact wd1Slice7) (forall_cons (fun _ h => by cases h; exact wd1Slice8) (forall_cons (fun _ h => by cases h; exact wd1Slice9) (forall_cons (fun _ h => by cases h; exact wd1Slice10) (forall_cons (fun _ h => by cases h; exact wd1Slice11) (forall_cons (fun _ h => by cases h; exact wd1Slice12) (forall_cons (fun _ h => by cases h; exact wd1Slice13) (forall_cons (fun _ h => by cases h; exact wd1Slice14) (forall_cons (fun _ h => by cases h; exact wd1Slice15) (forall_cons (fun _ h => by cases h; exact wd1Slice16) (forall_cons (fun _ h => by cases h; exact wd1Slice17) (forall_cons (fun _ h => by cases h; exact wd1Slice18) (forall_cons (fun _ h => by cases h; exact wd1Slice19) (forall_cons (fun _ h => by cases h; exact wd1Slice20) (forall_cons (fun _ h => by cases h; exact wd1Slice21) (forall_cons (fun _ h => by cases h; exact wd1Slice22) (forall_cons (fun _ h => by cases h; exact wd1Slice23) (forall_cons (fun _ h => by cases h; exact wd1Slice24) (forall_cons (fun _ h => by cases h; exact wd1Slice25) (forall_cons (fun _ h => by cases h; exact wd1Slice26) (forall_cons (fun _ h => by cases h; exact wd1Slice27) (forall_cons (fun _ h => by cases h; exact wd1Slice28) (forall_cons (fun _ h => by cases h; exact wd1Slice29) (forall_cons (fun _ h => by cases h; exact wd1Slice30) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))))))))))))))
def wd1Empty : BT (List (List Nat)) := BT.empty
lemma wd1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G (6 - 1) xs.toFinset) wd1Empty := trivial
def wd1Block6_0Specs : List PoolSpec := [(29,[]),(24,[])]
def wd1Block6_0Pools : BT (Option BoundPool) := buildPoolsBT 1 wd1W wd1R wd1Slices wd1Block6_0Specs
def wd1Block6_0 : List NodeSpec := [([12,11,10,1,3,4,6],[],[]),([19,18,17,8,1,3,4],[0],[]),([27,23,26,12,1,3,6],[],[]),([28,23,26,12,1,2,3],[],[]),([29,28,26,12,1,2,3],[],[]),([28,31,12,0,1,2,3],[1],[]),([28,23,30,12,0,2,3],[],[]),([29,28,32,12,0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block6_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block6_0Pools wd1Autos wd1Empty 6 wd1Block6_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block6_0Mem : ∀ ns ∈ wd1Block6_0, Impossible wd1G 6 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1EmptyOk wd1Block6_0Ok
def wd1Nodes6 : List NodeSpec := wd1Block6_0
def wd1Bucket6 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 6 xs.toFinset) wd1Bucket6 := buildBucketsBT_of_mem wd1Block6_0Mem
def wd1Block7_0Specs : List PoolSpec := [(0,[(1,0,2),(1,7,5),(1,8,6),(2,9,2),(2,9,0)]),(30,[]),(29,[]),(26,[]),(2,[]),(3,[]),(24,[]),(0,[(1,0,2),(1,7,5),(1,8,6),(2,9,5)]),(3,[(1,0,4),(1,2,4),(1,0,2),(3,5,7)]),(15,[]),(12,[]),(23,[(1,0,2),(3,5,7)])]
def wd1Block7_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd1W wd1R wd1Slices wd1Block7_0Specs
def wd1Block7_0 : List NodeSpec := [([11,10,1,3,4,5,6],[0],[]),([11,10,9,1,3,4,5,6],[1],[0]),([11,10,8,1,3,4,5,6],[2],[]),([11,10,7,1,3,4,5,6],[2],[]),([18,16,17,8,1,2,3,4],[2],[0]),([19,16,14,8,7,1,3,4],[2],[]),([19,18,8,7,1,3,4,6],[2],[0]),([11,10,17,1,3,4,5,6],[3],[0]),([23,22,12,0,2,3,4,6],[4,1],[]),([23,24,0,1,2,3,4,6],[4],[]),([16,24,0,1,2,3,4,6],[5],[]),([23,25,0,1,2,3,4,6],[4,2],[]),([23,26,12,1,2,3,4,6],[],[0]),([27,26,12,1,3,5,6],[2,6,7,8],[0]),([28,26,12,1,2,3,5],[2,6,7],[0]),([31,12,0,1,2,3,4,6],[9],[0]),([23,30,12,0,2,3,4,6],[2,10,11],[0]),([28,30,12,0,1,2,3,5],[10,6],[0]),([28,23,12,0,1,2,3,4],[2,11],[0,1]),([28,32,12,0,1,2,5],[2,11,7],[0]),([29,28,12,0,1,2,3,4],[2],[0,1]),([19,16,34,17,7,1,3,4],[2],[]),([19,18,17,7,1,3,4,5],[2],[0]),([16,9,15,34,7,1,3,4],[2,3],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block7_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block7_0Pools wd1Autos wd1Bucket6 7 wd1Block7_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block7_0Mem : ∀ ns ∈ wd1Block7_0, Impossible wd1G 7 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket6Ok wd1Block7_0Ok
def wd1Nodes7 : List NodeSpec := wd1Block7_0
def wd1Bucket7 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 7 xs.toFinset) wd1Bucket7 := buildBucketsBT_of_mem wd1Block7_0Mem
def wd1Block8_0Specs : List PoolSpec := [(0,[(1,0,2),(1,7,5),(1,8,6),(2,9,0)]),(30,[]),(2,[(1,0,2),(1,7,5),(1,8,6),(2,9,0)]),(26,[]),(29,[]),(2,[(1,2,6),(1,0,6),(1,0,2),(1,7,5)]),(0,[(1,0,6),(1,0,2),(1,7,5),(1,2,6)]),(9,[(1,0,2),(1,7,5)]),(3,[(1,0,2),(1,7,5)]),(4,[(1,2,6),(1,0,6),(1,0,2)]),(19,[(1,7,5)]),(21,[]),(5,[(1,5,6),(3,0,16)]),(28,[]),(17,[(1,7,5)]),(2,[(1,5,6),(1,0,2),(1,7,6),(1,7,5)]),(5,[(1,5,6),(1,7,6),(1,7,5)]),(2,[(1,5,6),(1,0,6),(1,0,2),(1,7,5)]),(16,[(1,0,2)]),(20,[]),(0,[(1,0,6),(1,0,2),(2,7,5),(1,2,6)]),(2,[(1,2,6),(1,0,6),(1,0,2),(2,7,5)]),(9,[(1,0,2),(2,7,5)]),(0,[(1,0,2),(1,6,7),(1,5,17),(3,0,9)]),(2,[(1,0,2),(1,6,7),(1,5,17),(3,0,9)]),(2,[(1,0,2),(1,7,5),(1,8,6),(2,9,5)]),(15,[]),(10,[(1,0,6),(3,5,14)]),(2,[]),(1,[]),(7,[]),(0,[(1,0,2),(1,7,5),(1,8,6),(2,9,5)]),(15,[(1,0,4)]),(3,[(1,0,4),(1,0,2),(3,5,7)]),(12,[]),(23,[(1,0,2),(3,5,7)]),(14,[(1,2,6),(3,5,15)]),(13,[(1,0,6),(3,5,14)]),(22,[(1,0,2),(3,5,7)]),(24,[])]
def wd1Block8_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd1W wd1R wd1Slices wd1Block8_0Specs
def wd1Block8_0 : List NodeSpec := [([10,9,1,2,3,4,5,6],[0,1,2,3],[0,3]),([10,8,1,2,3,4,5,6],[4,3,2],[]),([10,9,8,1,2,3,4,5,6],[4],[0,3]),([15,14,8,1,3,4,5],[4,5,6,7,8,1,9,10,11],[]),([10,7,1,2,3,4,5,6],[12],[]),([10,9,7,1,2,3,4,5,6],[4,13],[0]),([16,17,8,0,1,2,3,4],[4,14,10,15,1,16],[0,1]),([15,14,8,7,1,3,4,5],[4,8,5,1,11],[]),([16,14,8,7,1,2,3,4],[4,8,17,1,18,10,19],[0]),([18,16,8,7,1,2,3,4,6],[4,19],[0,1]),([15,14,20,1,3,4,5],[1,20,21,11,22,9,18],[]),([10,17,1,2,3,4,5,6],[3,23,24,10,13,4],[3]),([10,9,17,1,2,3,4,5,6],[4,13,3],[0,3]),([22,12,0,1,2,3,4,5,6],[25,1,22,26],[0]),([24,0,1,2,3,4,5,6],[4,27,28,26,29,30,13],[0]),([24,12,0,1,2,3,4,5,6],[31,13],[]),([25,0,1,2,3,4,5,6],[13,4,28,26,29,30],[0]),([26,12,1,2,3,4,5,6],[4,32,31,33,13],[0]),([30,12,0,1,2,3,4,5,6],[26,34,4,35],[0]),([23,12,0,1,2,3,4,6],[35,36,37,4,25,38],[0,1]),([32,12,0,1,2,4,5,6],[4,35,31],[0]),([33,12,0,1,2,4,5,6],[4,38,31],[]),([28,12,0,1,2,3,4,5],[4,13,39,31,22],[0,1])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block8_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block8_0Pools wd1Autos wd1Bucket7 8 wd1Block8_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block8_0Mem : ∀ ns ∈ wd1Block8_0, Impossible wd1G 8 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket7Ok wd1Block8_0Ok
def wd1Block8_1Specs : List PoolSpec := [(28,[]),(0,[(1,0,5),(1,0,2),(1,6,7),(3,5,17)]),(29,[]),(19,[]),(0,[(1,5,6),(1,0,2),(1,6,7),(3,5,17)]),(17,[]),(2,[(1,5,6),(1,0,2),(1,6,7),(3,5,17)]),(9,[(1,0,2)]),(2,[(1,2,5),(1,0,5),(1,0,2),(1,7,6)]),(0,[(1,0,5),(1,0,2),(1,7,6),(1,2,5)]),(9,[(1,2,5),(1,0,5),(1,0,2)]),(4,[(1,0,2),(1,8,6)]),(30,[]),(19,[(1,7,5)]),(3,[(1,2,5),(1,0,5),(1,0,2)]),(17,[(1,7,5)]),(2,[(1,5,6),(1,0,5),(1,0,2),(1,7,6)]),(0,[(1,0,5),(1,0,2),(1,7,6),(1,5,6)]),(9,[(1,0,5),(1,0,2)]),(5,[(1,5,6),(1,7,6),(1,7,5)]),(3,[(1,0,5),(1,0,2)]),(16,[(1,0,2)]),(6,[(1,2,6),(1,5,15)]),(5,[(1,0,6),(1,5,14)]),(26,[]),(6,[(1,7,5),(1,8,6)]),(5,[(1,7,5),(1,8,6)]),(0,[(1,0,5),(1,0,2),(1,2,6),(1,5,15)]),(2,[(1,0,5),(1,2,6),(1,0,2),(1,5,15)]),(2,[(1,5,6),(1,2,6),(1,0,5),(1,0,2)]),(0,[(1,2,6),(1,0,5),(1,0,2),(1,5,6)]),(4,[(1,0,2),(1,2,6)]),(21,[]),(27,[]),(0,[(1,0,6),(1,0,2),(1,5,14),(3,2,18)]),(2,[(1,0,6),(1,0,2),(1,5,14),(3,2,18)]),(0,[(1,0,6),(1,0,2),(1,5,14),(1,2,6)]),(2,[(1,0,2),(1,0,6),(1,5,14),(1,2,6)]),(4,[(1,2,6),(1,0,6),(1,0,2)]),(16,[]),(3,[(1,0,2),(1,7,5)]),(20,[]),(0,[(1,0,6),(2,14,5),(1,0,2),(1,2,6)]),(2,[(1,2,6),(1,0,6),(2,14,5),(1,0,2)]),(25,[]),(0,[(1,5,6),(1,0,6),(1,0,2),(1,16,2)]),(6,[(1,5,6),(1,16,2)]),(2,[(1,5,6),(1,16,2),(1,0,6),(1,0,2)]),(9,[(1,16,2),(1,0,2)]),(0,[(1,5,6),(1,16,0),(1,0,2),(1,16,2)]),(2,[(1,5,6),(1,16,2),(1,16,0),(1,0,2)]),(0,[(1,0,6),(1,5,6),(1,2,14),(3,5,17)]),(2,[(1,0,6),(1,5,6),(1,2,14),(3,5,17)]),(9,[(1,0,2),(2,7,5)])]
def wd1Block8_1Pools : BT (Option BoundPool) := buildPoolsBT 6 wd1W wd1R wd1Slices wd1Block8_1Specs
def wd1Block8_1 : List NodeSpec := [([34,12,17,1,2,3,4,6],[0,1,2,3],[]),([16,12,17,0,1,2,3,4],[0,4,2,5,6,3,7],[]),([35,34,17,1,3,4,6],[2,8,9,10,11,12,13,14,15],[]),([16,34,17,1,2,3,4],[2,16,17,11,12,18,19,15,20,3],[]),([10,17,7,1,2,3,4,5,6],[2,13,0],[]),([34,12,7,1,2,3,4,6],[2,0,3],[]),([35,34,17,7,1,3,4,6],[2,8,12,5,3,21,22,23],[]),([16,34,17,7,1,2,3,4],[2,3,16,12,11,21,5],[0]),([18,16,17,7,1,2,3,4,5],[2,3],[0,1]),([35,34,36,1,3,4,6],[2,14,12],[]),([9,15,34,7,1,3,4,5,6],[2,24,0,25,26],[0]),([19,15,34,7,1,3,4,6],[15,27,12,22,28,24,10],[3]),([16,15,34,7,1,3,4],[2,29,30,21,12,15,20,18,31,32,5],[0]),([11,14,7,1,3,4,5,6],[33,34,2,35],[]),([15,18,14,7,1,3,4,5],[3,36,12,37,18,38,39,5,40,20,41,21],[]),([15,38,7,1,3,4,5],[12,42,3,43,38,44],[]),([9,16,14,7,1,2,3,4,5],[2,33,0,25,40],[1]),([19,16,14,7,1,3,4,5],[21,45,46,12,47,5,48,13],[0]),([12,9,16,0,1,2,3,4,6],[2,24,33],[]),([19,18,7,1,3,4,5,6],[21,49,2,5,3,15,13,50,10,14],[0]),([10,17,14,1,2,3,4,5,6],[0,13,2],[]),([16,12,14,0,1,2,3,4],[0,51,21,52,53,5],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block8_1Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block8_1Pools wd1Autos wd1Bucket7 8 wd1Block8_1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block8_1Mem : ∀ ns ∈ wd1Block8_1, Impossible wd1G 8 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket7Ok wd1Block8_1Ok
def wd1Nodes8 : List NodeSpec := wd1Block8_0 ++ wd1Block8_1
def wd1Bucket8 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 8 xs.toFinset) wd1Bucket8 := buildBucketsBT_of_mem (forall_append wd1Block8_0Mem wd1Block8_1Mem)
def wd1Block9_0Specs : List PoolSpec := [(30,[]),(0,[(1,0,2),(1,7,5),(1,8,6)]),(2,[(1,0,2),(1,7,5),(1,8,6)]),(9,[(1,0,2),(1,7,5)]),(6,[(1,7,5),(1,8,6)]),(5,[(1,7,5),(1,8,6)]),(4,[(1,0,2),(1,8,6)]),(29,[]),(3,[(1,0,2),(1,7,5)]),(15,[]),(2,[]),(2,[(1,0,6),(1,0,2),(1,7,5)]),(0,[(1,0,2),(1,7,5),(1,0,6)]),(4,[(1,0,6),(1,0,2)]),(5,[(1,0,6),(1,7,5)]),(20,[]),(21,[]),(16,[(1,0,2)]),(28,[]),(2,[(1,0,2),(1,7,5),(1,7,6)]),(17,[(1,7,5)]),(19,[(1,7,5)]),(2,[(1,5,6),(1,0,2),(1,7,5)]),(18,[]),(5,[(1,5,6),(1,7,5)]),(0,[(1,0,2),(2,7,5),(1,20,6)]),(2,[(1,0,2),(2,7,5),(1,20,6)]),(9,[(1,0,2),(2,7,5)]),(0,[(1,0,2),(2,7,5),(1,0,6)]),(2,[(1,0,6),(1,0,2),(2,7,5)]),(3,[(1,0,2),(2,7,5)]),(0,[(1,0,2),(1,6,7),(1,5,17)]),(2,[(1,0,2),(1,6,7),(1,5,17)]),(6,[(1,2,6),(1,5,15)]),(5,[(1,0,6),(1,5,14)]),(11,[(1,0,2),(1,8,6)]),(6,[(1,2,6),(3,5,15)]),(5,[(1,0,6),(3,5,14)]),(10,[(1,0,6),(3,5,14)]),(0,[(1,0,2),(1,6,7),(3,5,17)]),(2,[(1,0,2),(1,6,7),(3,5,17)]),(19,[]),(17,[]),(0,[(1,0,2),(1,7,6),(1,0,5)]),(2,[(1,0,5),(1,0,2),(1,7,6)]),(9,[(1,0,5),(1,0,2)]),(3,[(1,0,5),(1,0,2)]),(2,[(1,5,6),(1,0,2),(1,7,6)]),(0,[(1,0,2),(1,7,6),(1,5,6)]),(9,[(1,0,2)]),(6,[(1,5,6),(1,7,6)]),(5,[(1,5,6),(1,7,6)]),(1,[(1,2,5),(1,0,5),(1,0,2)]),(2,[(1,2,5),(1,0,5),(1,0,2)]),(0,[(1,0,5),(1,0,2),(1,2,5)]),(5,[]),(6,[]),(4,[]),(3,[(1,2,5),(1,0,5),(1,0,2)]),(0,[(1,0,5),(1,0,2),(1,2,6)]),(2,[(1,2,6),(1,0,5),(1,0,2)]),(4,[(1,0,2),(1,2,6)]),(0,[(1,0,6),(1,0,2),(1,5,14)]),(2,[(1,0,2),(1,0,6),(1,5,14)]),(27,[]),(0,[(1,0,2),(1,0,6),(2,14,5)]),(2,[(1,0,6),(2,14,5),(1,0,2)]),(0,[(1,0,6),(1,0,2),(1,2,6)]),(2,[(1,2,6),(1,0,6),(1,0,2)]),(3,[(1,0,2)]),(8,[(1,0,2)]),(4,[(1,2,6),(1,0,6),(1,0,2)]),(2,[(1,5,6),(1,0,6),(1,0,2)]),(0,[(1,0,6),(1,0,2),(1,5,6)]),(16,[]),(0,[(1,5,6),(1,0,2),(1,16,7)]),(2,[(1,5,6),(1,0,2),(1,16,7)]),(6,[(1,5,6),(1,16,2)]),(5,[(1,5,6),(1,0,16)]),(26,[]),(2,[(1,0,2),(1,5,6),(2,16,7)]),(5,[(1,5,6),(3,0,16)]),(2,[(1,5,6),(1,0,2),(3,16,7)]),(0,[(1,5,6),(1,0,2),(1,16,0)]),(2,[(1,5,6),(1,16,0),(1,0,2)]),(4,[(1,0,6),(1,2,14)]),(0,[(1,0,6),(1,2,14),(3,5,17)]),(2,[(1,0,6),(1,2,14),(3,5,17)]),(0,[(1,0,6),(1,2,14),(1,5,14)]),(2,[(1,0,6),(1,2,14),(1,5,14)]),(0,[(1,0,6),(1,2,14),(1,5,6)]),(2,[(1,0,6),(1,2,14),(1,5,6)]),(0,[(1,0,6),(2,14,2),(1,41,5)]),(2,[(1,0,6),(2,14,2),(1,41,5)]),(25,[]),(0,[(1,0,6),(2,14,2),(1,5,6)]),(2,[(1,5,6),(1,0,6),(2,14,2)]),(4,[(1,0,6),(2,14,2)])]
def wd1Block9_0Pools : BT (Option BoundPool) := buildPoolsBT 7 wd1W wd1R wd1Slices wd1Block9_0Specs
def wd1Block9_0 : List NodeSpec := [([9,0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0,1,2]),([9,8,0,1,2,3,4,5,6],[7,2,0,8],[0,1,2]),([13,0,1,2,3,4,5,6],[7,0,8,9,10],[]),([14,8,1,2,3,4,5,6],[7,8,11,12,0,3,13,14,15,16],[0,3]),([9,7,0,1,2,3,4,5,6],[7,2,0,8,17,18,5],[0,1]),([17,8,0,1,2,3,4,5,6],[7,8,19,0,18,20,21,14],[0,2]),([14,8,7,1,2,3,4,5,6],[7,8,11,0,16,21,15],[0]),([16,8,7,0,1,2,3,4,6],[7,8,22,0,17,23,15,24],[0,1]),([21,0,1,2,3,4,5,6],[16,25,6,26,27,0],[]),([14,20,1,2,3,4,5,6],[16,28,13,29,27,0,17,30],[0]),([9,17,0,1,2,3,4,5,6],[31,6,0,32,3,33,34,18,20,21],[0,1,2]),([12,0,1,2,3,4,5,6],[0,30,6,7,35,27,36,37,18,9,38],[0,1,2]),([12,17,0,1,2,3,4,5,6],[18,6,39,40,0,27,41,42],[0,1,2]),([34,17,1,2,3,4,5,6],[7,6,43,44,45,14,0,20,41,46],[0]),([16,17,0,1,2,3,4,5],[7,6,47,48,49,50,51,0,42,41],[0,1]),([9,17,7,0,1,2,3,4,5,6],[7,17,20,21,18,34],[0,1]),([12,7,0,1,2,3,4,5,6],[7,18,40,0,42,41,6,37],[0,1,2]),([34,17,7,1,2,3,4,5,6],[7,44,0,46,42,41,16,18],[0]),([16,17,7,0,1,2,3,4,5],[7,42,47,0,6,41,17,18,51],[0,1]),([37,0,1,2,3,4,5,6],[7,8,0,10,9],[]),([34,36,1,2,3,4,5,6],[7,46,0,15],[0]),([35,34,7,1,3,4,6],[7,52,53,54,55,56,57,58],[0,2,3]),([15,34,7,1,3,4,5,6],[7,46,59,60,61,20,0,16,42,45],[0,3,2]),([18,14,7,1,2,3,4,5,6],[41,34,62,63,0,45,13,17,64],[0,1]),([38,7,1,2,3,4,5,6],[41,0,65,66,13,37],[0]),([15,14,7,1,3,4,5],[67,68,42,41,49,69,70,71,55,16],[0,1,3,5]),([16,14,7,1,2,3,4,5],[7,72,41,73,51,49,13,17,0,74],[0,5,3]),([9,16,0,1,2,3,4,5,6],[17,75,0,76,77,3,78,79,64,30,8],[0]),([9,16,7,0,1,2,3,4,5,6],[7,17,78,79,64,18,4,8,6],[0,1,3,5]),([39,7,0,1,2,3,4,5,6],[7,17,80,0,5,4,81],[]),([40,16,0,1,2,3,4,5,6],[7,17,0,82,8,6],[]),([18,16,7,1,2,3,4,5,6],[17,78,83,0,41,84,45,64,46],[0,1,5]),([9,17,14,0,1,2,3,4,5,6],[7,18,21,64,20,8],[0]),([12,14,0,1,2,3,4,5,6],[18,85,86,87,0,27,42,30],[0,3,4]),([18,17,0,1,2,3,4,5,6],[85,88,0,89,34,45,17,64,20,18,46],[1,2,4]),([16,17,14,0,1,2,3,4,5],[41,85,90,91,0,49,51,42,17,18],[0,2,3]),([42,0,1,2,3,4,5,6],[41,0,92,93,5,94],[]),([16,41,0,1,2,3,4,5],[41,0,95,96,51,94,97],[3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block9_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block9_0Pools wd1Autos wd1Bucket8 9 wd1Block9_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block9_0Mem : ∀ ns ∈ wd1Block9_0, Impossible wd1G 9 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket8Ok wd1Block9_0Ok
def wd1Nodes9 : List NodeSpec := wd1Block9_0
def wd1Bucket9 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 9 xs.toFinset) wd1Bucket9 := buildBucketsBT_of_mem wd1Block9_0Mem
def wd1Block10_0Specs : List PoolSpec := [(30,[]),(0,[(1,0,2),(1,7,5)]),(2,[(1,0,2),(1,7,5)]),(3,[(1,0,2),(1,7,5)]),(1,[(1,0,2),(1,7,5)]),(6,[(1,7,5)]),(5,[(1,7,5)]),(4,[(1,0,2)]),(18,[]),(20,[]),(21,[]),(29,[]),(0,[(1,0,2),(2,7,5)]),(2,[(1,0,2),(2,7,5)]),(1,[(1,0,2),(2,7,5)]),(3,[]),(0,[(1,0,2),(1,7,6)]),(2,[(1,0,2),(1,7,6)]),(8,[(1,0,2)]),(6,[(1,7,6)]),(5,[(1,7,6)]),(9,[(1,0,2)]),(4,[(1,0,2),(1,8,6)]),(3,[(1,0,2)]),(17,[]),(19,[]),(28,[]),(0,[(1,0,2),(2,7,6)]),(2,[(1,0,2),(2,7,6)]),(7,[]),(1,[]),(4,[]),(1,[(1,0,5),(1,0,2)]),(0,[(1,0,2),(1,0,5)]),(2,[(1,0,5),(1,0,2)]),(3,[(1,0,5),(1,0,2)]),(0,[(1,0,2),(1,0,6)]),(2,[(1,0,6),(1,0,2)]),(4,[(1,0,6),(1,0,2)]),(2,[(1,0,2),(1,5,6)]),(6,[(1,5,6)]),(0,[(1,0,2),(1,5,6)]),(5,[(1,5,6)]),(16,[]),(16,[(1,0,2)]),(0,[(1,0,6),(1,2,14)]),(2,[(1,0,6),(1,2,14)]),(4,[(1,0,6),(1,2,14)]),(0,[(1,0,6),(2,14,2)]),(2,[(1,0,6),(2,14,2)]),(8,[(2,14,2)]),(25,[]),(0,[(1,0,6),(1,2,6)]),(2,[(1,2,6),(1,0,6)]),(9,[]),(8,[]),(4,[(1,2,6),(1,0,6)])]
def wd1Block10_0Pools : BT (Option BoundPool) := buildPoolsBT 6 wd1W wd1R wd1Slices wd1Block10_0Specs
def wd1Block10_0 : List NodeSpec := [([8,0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2]),([8,7,0,1,2,3,4,5,6],[11,2,0,8,10,3,9,6],[0,1]),([20,0,1,2,3,4,5,6],[10,12,13,14,7,15],[0,1]),([17,0,1,2,3,4,5,6],[16,17,18,19,20,21,22,23,24,25,10],[0,1]),([17,7,0,1,2,3,4,5,6],[10,16,17,0,21,23,24,25,26,18,22,20],[0,1]),([36,0,1,2,3,4,5,6],[10,27,28,23,0,29,30,31],[0,1]),([34,7,1,2,3,4,5,6],[11,6,32,7,33,34,9,35,10],[0,3]),([14,7,1,2,3,4,5,6],[23,36,20,37,21,18,25,10,38],[0,1,3]),([16,7,0,1,2,3,4,5,6],[11,23,39,40,41,42,7,21,18,43,10,44],[0,1,3,5,2]),([17,14,0,1,2,3,4,5,6],[25,45,46,20,21,18,47,24,10,26,23],[0,5,3]),([41,0,1,2,3,4,5,6],[25,48,49,20,50,51,29,31],[0,3]),([15,14,0,1,2,3,4,5],[20,52,19,53,54,55,56,24,25],[3,5,0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block10_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block10_0Pools wd1Autos wd1Bucket9 10 wd1Block10_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block10_0Mem : ∀ ns ∈ wd1Block10_0, Impossible wd1G 10 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket9Ok wd1Block10_0Ok
def wd1Nodes10 : List NodeSpec := wd1Block10_0
def wd1Bucket10 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 10 xs.toFinset) wd1Bucket10 := buildBucketsBT_of_mem wd1Block10_0Mem
def wd1Block11_0Specs : List PoolSpec := [(0,[(1,0,2)]),(5,[]),(2,[(1,0,2)]),(1,[(1,0,2)]),(6,[]),(4,[(1,0,2)]),(3,[(1,0,2)]),(21,[]),(0,[(1,0,6)]),(2,[(1,0,6)]),(1,[(1,0,6)]),(3,[]),(5,[(1,7,6)]),(4,[(1,0,6)]),(19,[])]
def wd1Block11_0Pools : BT (Option BoundPool) := buildPoolsBT 4 wd1W wd1R wd1Slices wd1Block11_0Specs
def wd1Block11_0 : List NodeSpec := [([7,0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1]),([14,0,1,2,3,4,5,6],[8,4,9,10,11,12,13,14],[0,3,2])]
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
def wd1Block12_0Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(5,[]),(6,[]),(4,[]),(3,[])]
def wd1Block12_0Pools : BT (Option BoundPool) := buildPoolsBT 3 wd1W wd1R wd1Slices wd1Block12_0Specs
def wd1Block12_0 : List NodeSpec := [([0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0,2,1,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block12_0Ok : checkNodesBT wd1W wd1G wd1Mask wd1Block12_0Pools wd1Autos wd1Bucket11 12 wd1Block12_0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Block12_0Mem : ∀ ns ∈ wd1Block12_0, Impossible wd1G 12 (nodeValsBT wd1W ns).toFinset := checkNodesBT_mem (by decide) wd1Pairs wd1WOk (buildPoolsBT_sound wd1SlicesOk) wd1AutosOk wd1Bucket11Ok wd1Block12_0Ok
def wd1Nodes12 : List NodeSpec := wd1Block12_0
def wd1Bucket12 : BT (List (List Nat)) := buildBucketsBT wd1W wd1Nodes12
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bucket12Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible wd1G 12 xs.toFinset) wd1Bucket12 := buildBucketsBT_of_mem wd1Block12_0Mem
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma wd1Bound : Lower wd1R wd1G 13 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 1,8,10),(VAR 2,1,5),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,1,33),(VAR 6,1,65)]) (by decide +kernel) wd1Bucket12Ok (by decide +kernel)
lemma wg112 : Lower (varsOf 127) 0xfffffffffffffffefffffefafefeeca0 13 := wd1Bound
lemma rootNBound : Lower (varsOf 127) 0xfffffffffffffffefffffefafefeeca0 13 := wg112
end Small
namespace Relate
def insertRow (r : Small.Row) : Wide.Row :=
  ⟨(0 + ((r.val / 1) % 2) * 1 + ((r.val / 2) % 2) * 2 + ((r.val / 4) % 2) * 8 + ((r.val / 8) % 2) * 16 + ((r.val / 16) % 2) * 32 + ((r.val / 32) % 2) * 64 + ((r.val / 64) % 2) * 128) % 256, Nat.mod_lt _ (by decide)⟩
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
lemma liftPins : Wide.Lower (Wide.varsOf 255) 0xfffffffffffffffffffffffffffffffefffffffffffefffaffeeffeeeeccaa00 14 := by
  have bound : Wide.Lower (Wide.varsOf 251) 0xffffffffffffffffffffffffffffffeeffffffffffeeffaaffeeffeeeeccaa00 13 := by
    intro n bank hr ha
    have proots : (((Wide.varsOf 251).map Wide.obs).map project) = (Small.varsOf 127).map Small.obs := by
      change [_,_,_,_,_,_,_] = [_,_,_,_,_,_,_]
      repeat' apply congrArg₂ List.cons
      all_goals first | rfl | funext r; revert r; decide +kernel
    have target : project (Wide.obs 0xffffffffffffffffffffffffffffffeeffffffffffeeffaaffeeffeeeeccaa00) = Small.obs 0xfffffffffffffffefffffefafefeeca0 := by funext r; revert r; decide +kernel
    have r := reach hr
    have a := avail ha
    rw [proots] at r
    rw [target] at a
    exact Small.rootNBound n _ r a
  exact Wide.lift_of (z := 4) (o := 0) (essPairs := [(Wide.VAR 2,64,68)]) (by decide +kernel) bound
end Relate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
def onWit : List Gate := [⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩]

theorem onWitBasis : ∀ g ∈ onWit,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [onWit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onWitCorrect : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨onWit, 22⟩ (List.ofFn x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

theorem onFinal :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hfit _hone hev
  have hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (hev y).trans (onGraphCorrect y).symm
  have hrow : ∀ r : Wide.Row, f (Wide.evalInput r) = (0xfffffffffffffffffffffffffffffffefffffffffffefffaffeeffeeeeccaa00 : Nat).testBit r.val := by decide +kernel
  have hw : ∀ r : Wide.Row, Circuit.eval ⟨onWit, 22⟩ (List.ofFn (Wide.evalInput r)) = (0xfffffffffffffffffffffffffffffffefffffffffffefffaffeeffeeeeccaa00 : Nat).testBit r.val :=
    fun r => (onWitCorrect (Wide.evalInput r)).trans (hrow r)
  obtain ⟨gs, out, hg, hlen, hev⟩ := Wide.replace_of_lower (0xfffffffffffffffffffffffffffffffefffffffffffefffaffeeffeeeeccaa00 : Nat) (by decide) (by decide) (by decide)
    14 Relate.liftPins onWit 22 (by decide) onWitBasis f hrow hw gates o hfit hf
  exact ⟨gs, out, hg, hlen, fun x => (hev x).trans (onGraphCorrect x)⟩
end PEqualNP.Outside.L_meta_56037

theorem PEqualNP.Outside.L_meta_56037 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_56037.onFinal
