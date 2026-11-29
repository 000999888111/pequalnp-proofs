import Mathlib

namespace PEqualNP.Outside.L_meta_61511

-- The support and three-bit obstruction adapt L_meta_61335.lean at
-- 1cf12aa4590f263d0a32a8bf882329e376e26553.

abbrev Point := Fin 5 × Fin 5
abbrev Signal := Set Point
abbrev Gate := Signal × Signal × Bool

def Row (s : Signal) : Prop := ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}

def Col (s : Signal) : Prop := ∃ a : Set (Fin 5), s = {p | p.2 ∈ a}

def inputs : Set Signal := {s | Row s ∨ Col s}

def output (g : Gate) : Signal := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Signal) (g : Gate) : Set Signal :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = output g}

def Refines (F : Finset Signal) (p q : Point) : Prop :=
  ∀ s ∈ F, p ∈ s → q ∈ s

lemma gate_mono (g : Gate) (p q : Point) (ha : p ∈ g.1 → q ∈ g.1)
    (hb : p ∈ g.2.1 → q ∈ g.2.1) (h : p ∈ output g) : q ∈ output g := by
  cases ht : g.2.2 <;> simp [output, ht] at h ⊢ <;> tauto

-- Trace a set of demanded signals backwards. Replacing one output by its
-- two operands increases the demand count by at most one.
lemma support (gs : List Gate) (D : Finset Signal)
    (hD : ∀ d ∈ D, d ∈ gs.foldl step inputs) :
    ∃ F : Finset Signal, F.card ≤ gs.length + D.card ∧
      (∀ s ∈ F, s ∈ inputs) ∧
      ∀ d ∈ D, ∀ p q, Refines F p q → p ∈ d → q ∈ d := by
  classical
  induction gs using List.reverseRecOn generalizing D with
  | nil => exact ⟨D, by simp, hD, fun d hd p q h => h d hd⟩
  | append_singleton gs g ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hD
    let A := gs.foldl step inputs
    by_cases hold : ∀ d ∈ D, d ∈ A
    · obtain ⟨F, hc, hf, hm⟩ := ih D hold
      refine ⟨F, ?_, hf, hm⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · push Not at hold
      obtain ⟨d, hd, hda⟩ := hold
      have hnew : d ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ d = output g) := hD d hd
      obtain ⟨ha, hb, he⟩ := hnew.resolve_left hda
      let z := output g
      have hz : z ∈ D := by
        change output g ∈ D
        exact he ▸ hd
      let E := insert g.1 (insert g.2.1 (D.erase z))
      have hE : ∀ x ∈ E, x ∈ A := by
        intro x hx
        simp only [E, Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨hne, hx⟩
        · exact ha
        · exact hb
        · have hh : x ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ x = z) := hD x hx
          exact hh.resolve_right fun h => hne h.2.2
      obtain ⟨F, hc, hf, hm⟩ := ih E hE
      have hEc : E.card ≤ D.card + 1 := by
        have hi := Finset.card_insert_le g.1 (insert g.2.1 (D.erase z))
        have hj := Finset.card_insert_le g.2.1 (D.erase z)
        have hk := Finset.card_erase_add_one hz
        change (insert g.1 (insert g.2.1 (D.erase z))).card ≤ D.card + 1
        omega
      refine ⟨F, ?_, hf, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro x hx p q hpq hp
        by_cases h : x = z
        · subst x
          exact gate_mono g p q (hm _ (by simp [E]) p q hpq)
            (hm _ (by simp [E]) p q hpq) hp
        · exact hm x (by simp [E, Finset.mem_erase, h, hx]) p q hpq hp

def LeBits (a b : Bool × Bool × Bool) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧
    (a.2.2 = true → b.2.2 = true)

def leBitsB (a b : Bool × Bool × Bool) : Bool :=
  (!a.1 || b.1) && ((!a.2.1 || b.2.1) && (!a.2.2 || b.2.2))

lemma bool_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

lemma leBitsB_spec (a b : Bool × Bool × Bool) : leBitsB a b = true ↔ LeBits a b := by
  simp only [leBitsB, Bool.and_eq_true, bool_imp, LeBits]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma cube_b : ∀ a b c d : Bool × Bool × Bool,
    (leBitsB a b || leBitsB b a || leBitsB a c || leBitsB c a || leBitsB a d || leBitsB d a ||
      leBitsB b c || leBitsB c b || leBitsB b d || leBitsB d b || leBitsB c d || leBitsB d c) =
    true := by
  decide

lemma cube (a b c d : Bool × Bool × Bool) :
    LeBits a b ∨ LeBits b a ∨ LeBits a c ∨ LeBits c a ∨ LeBits a d ∨ LeBits d a ∨
    LeBits b c ∨ LeBits c b ∨ LeBits b d ∨ LeBits d b ∨ LeBits c d ∨ LeBits d c := by
  simpa only [Bool.or_eq_true, leBitsB_spec, or_assoc] using cube_b a b c d

lemma cube_indices (f : Fin 4 → Bool × Bool × Bool) :
    ∃ i j, i ≠ j ∧ LeBits (f i) (f j) := by
  rcases cube (f 0) (f 1) (f 2) (f 3) with h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨1, 0, by decide, h⟩
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨2, 0, by decide, h⟩
  · exact ⟨0, 3, by decide, h⟩
  · exact ⟨3, 0, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩
  · exact ⟨2, 1, by decide, h⟩
  · exact ⟨1, 3, by decide, h⟩
  · exact ⟨3, 1, by decide, h⟩
  · exact ⟨2, 3, by decide, h⟩
  · exact ⟨3, 2, by decide, h⟩

lemma cover_three (F : Finset Signal) (h : F.card ≤ 3) :
    ∃ a b c : Signal, ∀ s ∈ F, s = a ∨ s = b ∨ s = c := by
  classical
  by_cases h0 : F.card = 0
  · have he := Finset.card_eq_zero.mp h0
    exact ⟨∅, ∅, ∅, by simp [he]⟩
  by_cases h1 : F.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨a, a, a, by simp⟩
  by_cases h2 : F.card = 2
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact ⟨a, b, b, by simp⟩
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp (show F.card = 3 by omega)
    exact ⟨a, b, c, by simp⟩

lemma small_compare (F : Finset Signal) (h : F.card ≤ 3) (p : Fin 4 → Point) :
    ∃ i j, i ≠ j ∧ Refines F (p i) (p j) := by
  classical
  obtain ⟨a, b, c, hc⟩ := cover_three F h
  let code (i : Fin 4) := (decide (p i ∈ a), decide (p i ∈ b), decide (p i ∈ c))
  obtain ⟨i, j, hne, hbits⟩ := cube_indices code
  simp only [LeBits, code, decide_eq_true_eq] at hbits
  refine ⟨i, j, hne, ?_⟩
  intro s hs
  rcases hc s hs with rfl | rfl | rfl
  · exact hbits.1
  · exact hbits.2.1
  · exact hbits.2.2

-- Four pairwise incomparable slices require four signals of the type that
-- can vary between slices. Signals of the other type cannot distinguish them.
lemma need_four (F : Finset Signal) (T : Signal) (P : Signal → Prop) [DecidablePred P]
    (pt : Fin 4 → Fin 5 → Point)
    (mono : ∀ p q, Refines F p q → p ∈ T → q ∈ T)
    (same_slice : ∀ s ∈ F, P s → ∀ i k l, pt i k ∈ s ↔ pt i l ∈ s)
    (same_pos : ∀ s ∈ F, ¬P s → ∀ i j k, pt i k ∈ s → pt j k ∈ s)
    (anti : ∀ i j, i ≠ j → ∃ k, pt i k ∈ T ∧ pt j k ∉ T) : 4 ≤ (F.filter P).card := by
  by_contra! h
  obtain ⟨i, j, hne, href⟩ := small_compare (F.filter P) (by omega) (fun i => pt i 0)
  obtain ⟨k, hi, hj⟩ := anti i j hne
  refine hj (mono (pt i k) (pt j k) ?_ hi)
  intro s hs hmem
  by_cases hP : P s
  · exact (same_slice s hs hP j 0 k).mp
      (href s (Finset.mem_filter.mpr ⟨hs, hP⟩) ((same_slice s hs hP i k 0).mp hmem))
  · exact same_pos s hs hP i j k hmem


def Preserves (F D : Finset Signal) : Prop :=
  ∀ d ∈ D, ∀ p q, Refines F p q → p ∈ d → q ∈ d

lemma pushDemand (D : Finset Signal) (g : Gate) :
    Preserves (insert g.1 (insert g.2.1 (D.erase (output g)))) D := by
  classical
  intro d hd p q h hp
  by_cases he : d = output g
  · subst d
    exact gate_mono g p q (h _ (by simp)) (h _ (by simp)) hp
  · exact h _ (by simp [he, hd]) hp

lemma preserves_trans {F E D : Finset Signal}
    (h : Preserves F E) (j : Preserves E D) : Preserves F D :=
  fun d hd p q hpq => j d hd p q (fun e he => h e he p q hpq)

lemma separate (gs : List Gate) (D E : Finset Signal)
    (hnD : D.Nonempty) (hnE : E.Nonempty)
    (hD : ∀ d ∈ D, d ∈ gs.foldl step inputs)
    (hE : ∀ e ∈ E, e ∈ gs.foldl step inputs)
    (hc : gs.length + D.card + E.card ≤ 8)
    (hmin : ∀ F : Finset Signal, (∀ s ∈ F, s ∈ inputs) →
      Preserves F D → Preserves F E → 8 ≤ F.card) :
    ∃ U V : Finset Signal, U.Nonempty ∧ V.Nonempty ∧ U.card + V.card ≤ 8 ∧
      (∀ s ∈ U, s ∈ inputs) ∧ (∀ s ∈ V, s ∈ inputs) ∧ Preserves U D ∧ Preserves V E := by
  classical
  induction gs using List.reverseRecOn generalizing D E with
  | nil => exact ⟨D, E, hnD, hnE, by simpa using hc, hD, hE,
      fun d hd _ _ h => h d hd, fun e he _ _ h => h e he⟩
  | append_singleton gs g ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hD hE
    simp only [List.length_append, List.length_cons, List.length_nil] at hc
    let A := gs.foldl step inputs
    have hdis : Disjoint D E := by
      by_contra hn
      have hdu : ∀ s ∈ D ∪ E, s ∈ (gs ++ [g]).foldl step inputs := by
        intro s hs
        simp only [Finset.mem_union] at hs
        simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
          hs.elim (hD s) (hE s)
      obtain ⟨F, hFc, hf, hm⟩ := support _ _ hdu
      have h8 := hmin F hf (fun s hs => hm s (Finset.mem_union_left _ hs))
        (fun s hs => hm s (Finset.mem_union_right _ hs))
      have hh := Finset.card_union_add_card_inter D E
      have hn' : 0 < (D ∩ E).card := Finset.card_pos.mpr
        (Finset.not_disjoint_iff_nonempty_inter.mp hn)
      simp only [List.length_append, List.length_cons, List.length_nil] at hFc
      omega
    by_cases hold : ∀ s ∈ D ∪ E, s ∈ A
    · obtain ⟨F, hFc, hf, hm⟩ := support gs (D ∪ E) hold
      have h8 := hmin F hf (fun s hs => hm s (Finset.mem_union_left _ hs))
        (fun s hs => hm s (Finset.mem_union_right _ hs))
      rw [Finset.card_union_of_disjoint hdis] at hFc
      omega
    push Not at hold
    obtain ⟨z, hz, hza⟩ := hold
    have hh : z ∈ step A g := (Finset.mem_union.mp hz).elim (hD z) (hE z)
    change z ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = output g) at hh
    obtain ⟨ha, hb, rfl⟩ := hh.resolve_left hza
    have move (X Y : Finset Signal) (hX : ∀ x ∈ X, x ∈ step A g)
        (hY : ∀ y ∈ Y, y ∈ step A g) (hzX : output g ∈ X)
        (hzY : output g ∉ Y) (hnY : Y.Nonempty)
        (hXY : gs.length + 1 + X.card + Y.card ≤ 8)
        (hmXY : ∀ F : Finset Signal, (∀ s ∈ F, s ∈ inputs) →
          Preserves F X → Preserves F Y → 8 ≤ F.card) :
        ∃ U V : Finset Signal, U.Nonempty ∧ V.Nonempty ∧ U.card + V.card ≤ 8 ∧
          (∀ s ∈ U, s ∈ inputs) ∧ (∀ s ∈ V, s ∈ inputs) ∧
          Preserves U X ∧ Preserves V Y := by
      let Z := insert g.1 (insert g.2.1 (X.erase (output g)))
      have old (x : Signal) (h : x ∈ step A g) (hne : x ≠ output g) : x ∈ A := by
        change x ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ x = output g) at h
        exact h.resolve_right (fun h => hne h.2.2)
      have hZ : ∀ s ∈ Z, s ∈ A := by
        intro s hs
        simp only [Z, Finset.mem_insert, Finset.mem_erase] at hs
        rcases hs with rfl | rfl | ⟨hne, hs⟩
        · exact ha
        · exact hb
        · exact old s (hX s hs) hne
      have hY' : ∀ s ∈ Y, s ∈ A := fun s hs => old s (hY s hs) (fun he => hzY (he ▸ hs))
      have hZc : Z.card ≤ X.card + 1 := by
        calc
          Z.card ≤ (insert g.2.1 (X.erase (output g))).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((X.erase (output g)).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) _
          _ = X.card + 1 := by rw [Finset.card_erase_add_one hzX]
      obtain ⟨U, V, hu, hv, huv, huf, hvf, hum, hvm⟩ :=
        ih Z Y ⟨g.1, by simp [Z]⟩ hnY hZ hY' (by omega)
          (fun F hf hFZ hFY => hmXY F hf (preserves_trans hFZ (pushDemand X g)) hFY)
      exact ⟨U, V, hu, hv, huv, huf, hvf, preserves_trans hum (pushDemand X g), hvm⟩
    rcases Finset.mem_union.mp hz with hzD | hzE
    · exact move D E hD hE hzD (Finset.disjoint_left.mp hdis hzD) hnE hc hmin
    · obtain ⟨U, V, hu, hv, huv, huf, hvf, hum, hvm⟩ :=
        move E D hE hD hzE (Finset.disjoint_right.mp hdis hzE) hnD
          (by omega) (fun F hf hFE hFD => hmin F hf hFD hFE)
      exact ⟨V, U, hv, hu, by omega, hvf, huf, hvm, hum⟩

def target : Signal := {p | Nat.testBit 29993153 (5 * p.1.val + p.2.val) = true}
def rowPt (i : Fin 4) (k : Fin 5) : Point := (i.succ, k)
def colPt (i : Fin 4) (k : Fin 5) : Point := (k, i.castSucc)

lemma row_anti : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    rowPt i k ∈ target ∧ rowPt j k ∉ target := by
  simp only [target, Set.mem_ofPred_eq]
  decide

lemma col_anti : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    colPt i k ∈ target ∧ colPt j k ∉ target := by
  simp only [target, Set.mem_ofPred_eq]
  decide

lemma enough_inputs (F : Finset Signal) (hF : ∀ s ∈ F, s ∈ inputs)
    (mono : ∀ p q, Refines F p q → p ∈ target → q ∈ target) :
    (by classical exact 4 ≤ (F.filter Row).card ∧ 4 ≤ (F.filter fun s => ¬ Row s).card) := by
  classical
  have hrow : 4 ≤ (F.filter Row).card := by
    refine need_four F target Row rowPt mono ?_ ?_ row_anti
    · rintro s _ ⟨a, rfl⟩ i k l
      rfl
    · intro s hs hn i j k
      obtain ⟨a, rfl⟩ := (show Row s ∨ Col s from hF s hs).resolve_left hn
      exact id
  have hcol : 4 ≤ (F.filter (fun s => ¬Row s)).card := by
    refine need_four F target (fun s => ¬Row s) colPt mono ?_ ?_ col_anti
    · intro s hs hn i k l
      obtain ⟨a, rfl⟩ := (show Row s ∨ Col s from hF s hs).resolve_left hn
      rfl
    · intro s _ h i j k
      obtain ⟨a, rfl⟩ := not_not.mp h
      exact id
  exact ⟨hrow, hcol⟩

lemma enough_card (F : Finset Signal) (hF : ∀ s ∈ F, s ∈ inputs)
    (mono : ∀ p q, Refines F p q → p ∈ target → q ∈ target) : 8 ≤ F.card := by
  classical
  obtain ⟨ha, hb⟩ := enough_inputs F hF mono
  have hh := Finset.card_filter_add_card_filter_not (s := F) Row
  omega

abbrev Mask := Fin 32
abbrev Entry := Nat × Nat × Nat

def coord (col : Bool) (p : Point) : Fin 5 := if col then p.2 else p.1
def cell (p : Point) : Nat := 5 * p.1.val + p.2.val
def signedTarget (neg : Bool) (p : Point) : Bool :=
  Nat.testBit 29993153 (cell p) != neg
def cells : List Point := (List.finRange 5).flatMap fun i => (List.finRange 5).map (i, ·)
def demands (neg col : Bool) : List (Point × Point) :=
  cells.flatMap fun p => (List.finRange 5).filterMap fun i =>
    let q := if col then (p.1, i) else (i, p.2)
    if signedTarget neg p && !signedTarget neg q then some (p, q) else none

lemma mem_demands {neg col : Bool} {p q : Point} (hp : signedTarget neg p = true)
    (hq : signedTarget neg q = false) (he : coord (!col) p = coord (!col) q) :
    (p, q) ∈ demands neg col := by
  have hcells : p ∈ cells := by
    simp [cells, List.mem_flatMap, List.mem_map]
  apply List.mem_flatMap.mpr
  refine ⟨p, hcells, List.mem_filterMap.mpr ⟨coord col q, by simp, ?_⟩⟩
  cases col <;> simp [coord] at he ⊢ <;> cases p <;> cases q <;> simp_all

def cuts (m : Mask) (i j : Fin 5) : Bool := m.val.testBit i.val && !m.val.testBit j.val

def bad (col : Bool) (ds : List (Point × Point)) (ms : List Mask) : Nat :=
  ds.foldr (fun (p, q) acc =>
    if ms.any (fun m => cuts m (coord col p) (coord col q)) then acc
    else (2 ^ cell p) ||| acc) 0

lemma bad_cons (col : Bool) (ds : List (Point × Point)) (ms : List Mask) (a b : Point) :
    bad col ((a,b) :: ds) ms =
      if ms.any (fun m => cuts m (coord col a) (coord col b)) then bad col ds ms
      else (2 ^ cell a) ||| bad col ds ms := rfl

def masks : List Mask := List.finRange 32

def cutTable : List Nat :=
  [0, 30, 928, 924, 27648, 26650, 26400, 25368, 753664, 720918, 688800, 656020,
   642048, 608274, 575008, 541200, 15728640, 14680078, 13631904, 12583308,
   11545600, 10496010, 9446688, 8397064, 7569408, 6488070, 5406880, 4325508,
   3247104, 2164738, 1082400, 0]

def packed (m : Mask) : Mask × Nat := (m, cutTable.getD m.val 0)
def pairBit (i j : Fin 5) := 5 * i.val + j.val

set_option maxRecDepth 4096 in
lemma packed_spec : ∀ (m : Mask) (i j : Fin 5),
    (packed m).2.testBit (pairBit i j) = cuts m i j := by decide

lemma all_pairs_spec : ∀ i j : Fin 5, (16510910 : Nat).testBit (pairBit i j) = (i != j) := by
  decide

def coverage (ms : List (Mask × Nat)) : Nat := ms.foldr (fun m a => m.2 ||| a) 0

def knownFamilies : List (List Mask) :=
  [[11, 12, 18, 21], [11, 12, 17, 22], [10, 13, 19, 20], [10, 13, 17, 22],
   [9, 14, 19, 20], [9, 14, 18, 21], [7, 12, 18, 25], [7, 12, 17, 26],
   [7, 10, 20, 25], [7, 10, 17, 28], [7, 9, 20, 26], [7, 9, 18, 28],
   [6, 13, 19, 24], [6, 13, 17, 26], [6, 11, 21, 24], [6, 11, 17, 28],
   [6, 9, 21, 26], [6, 9, 19, 28], [5, 14, 19, 24], [5, 14, 18, 25],
   [5, 11, 22, 24], [5, 11, 18, 28], [5, 10, 22, 25], [5, 10, 19, 28],
   [3, 14, 21, 24], [3, 14, 20, 25], [3, 13, 22, 24], [3, 13, 20, 26],
   [3, 12, 22, 25], [3, 12, 21, 26]]

def genFamilies : List (List Mask) :=
  (((masks.map packed).sublistsLen 4).filter (fun ms => coverage ms == 16510910)).map
    (List.map Prod.fst)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma known_eq : genFamilies = knownFamilies := by decide +kernel

def options (neg : Bool) : List Entry :=
  let ds := demands neg true
  knownFamilies.flatMap fun ms =>
    ms.sublists.map fun ls =>
      let rs := ms.filter fun m => !ls.contains m
      (ls.length, bad true ds ls, bad true ds rs)

def clash (a : Entry) : Bool :=
  a.1 == 0 || a.1 == 4 || (a.2.1 &&& a.2.2) != 0

def certCheck (neg : Bool) : Bool := (options neg).all clash

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert_true : certCheck false = true ∧ certCheck true = true := by decide +kernel

lemma demands_sign {neg col : Bool} {p q : Point} (h : (p,q) ∈ demands neg col) :
    signedTarget neg p = true ∧ signedTarget neg q = false ∧
      coord (!col) p = coord (!col) q := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hx
  let y : Point := if col then (x.1,i) else (i,x.2)
  change (if signedTarget neg x && !signedTarget neg y then some (x,y) else none) = some (p,q) at hi
  by_cases hh : (signedTarget neg x && !signedTarget neg y) = true
  · simp only [hh, ite_true, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl,rfl⟩ := hi
    have hcoord : coord (!col) x = coord (!col) y := by cases col <;> rfl
    have hpq := Bool.and_eq_true_iff.mp hh
    exact ⟨hpq.1, by simpa only [Bool.not_eq_true'] using hpq.2, hcoord⟩
  · simp [hh] at hi

lemma bad_spec {col : Bool} {ds : List (Point × Point)} {ms : List Mask} {i : Nat} :
    (bad col ds ms).testBit i = true ↔
      ∃ p q, (p,q) ∈ ds ∧ cell p = i ∧
        ms.any (fun m => cuts m (coord col p) (coord col q)) = false := by
  induction ds with
  | nil => simp [bad]
  | cons d ds ih =>
    rcases d with ⟨a,b⟩
    rw [bad_cons]
    simp only [List.mem_cons, Prod.mk.injEq]
    by_cases h : ms.any (fun m => cuts m (coord col a) (coord col b)) = true
    · simp only [h, ite_true, ih]
      aesop
    · have h' : ms.any (fun m => cuts m (coord col a) (coord col b)) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, ih]
      aesop

lemma cell_injective : Function.Injective cell := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  have h' : 5 * x.val + y.val = 5 * a.val + b.val := h
  have hy := y.isLt
  have hb := b.isLt
  apply Prod.ext
  · apply Fin.ext
    change x.val = a.val
    omega
  · apply Fin.ext
    change y.val = b.val
    omega

def maskList (M : Finset Mask) : List Mask := masks.filter fun m => m ∈ M

lemma maskList_mem (M : Finset Mask) (m : Mask) : m ∈ maskList M ↔ m ∈ M := by
  simp [maskList, masks]

lemma maskList_length (M : Finset Mask) : (maskList M).length = M.card := by
  have he : (maskList M).toFinset = M := Finset.ext fun m => by simp [maskList_mem]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm.trans
    (congrArg Finset.card he)

lemma coverage_bit (ms : List Mask) (i j : Fin 5) :
    (coverage (ms.map packed)).testBit (pairBit i j) = true ↔
      ∃ m ∈ ms, cuts m i j = true := by
  induction ms with
  | nil => simp [coverage]
  | cons a ms ih =>
    change ((packed a).2 ||| coverage (ms.map packed)).testBit (pairBit i j) = true ↔ _
    rw [Nat.testBit_or, packed_spec, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    aesop

lemma all_columns : ∀ (neg : Bool) (i j : Fin 5), i ≠ j →
    ∃ r : Fin 5, signedTarget neg (r,i) = true ∧ signedTarget neg (r,j) = false := by decide

lemma options_mem (neg : Bool) (L R : Finset Mask)
    (hdis : Disjoint L R) (hc : (L ∪ R).card = 4)
    (hcover : ∀ p q, (p,q) ∈ demands neg true →
      ∃ m ∈ L ∪ R, cuts m (coord true p) (coord true q) = true) :
    (L.card, bad true (demands neg true) (maskList L), bad true (demands neg true) (maskList R))
      ∈ options neg := by
  let ws := maskList (L ∪ R)
  have hw : ws.map packed ∈ (masks.map packed).sublistsLen 4 :=
    List.mem_sublistsLen.mpr
      ⟨List.Sublist.map packed List.filter_sublist, by simpa using (maskList_length _).trans hc⟩
  have hcov : coverage (ws.map packed) = 16510910 := by
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 25
    · let i : Fin 5 := ⟨n / 5, by omega⟩
      let j : Fin 5 := ⟨n % 5, by omega⟩
      have he : pairBit i j = n := by dsimp [pairBit,i,j]; omega
      rw [← he, all_pairs_spec]
      by_cases h : i = j
      · rw [← h, show (i != i) = false by simp]
        by_contra hbit
        obtain ⟨m, -, hm⟩ := (coverage_bit ws i i).mp (Bool.ne_false_iff.mp hbit)
        simp [cuts] at hm
      · rw [show (i != j) = true by simpa using h, coverage_bit]
        obtain ⟨r, hp, hq⟩ := all_columns neg i j h
        obtain ⟨m, hm, hx⟩ := hcover (r,i) (r,j) (mem_demands hp hq (by rfl))
        exact ⟨m, (maskList_mem _ _).mpr hm, hx⟩
    · have hzero (zs : List Mask) :
          (coverage (zs.map packed)).testBit n = false := by
        induction zs with
        | nil => simp [coverage]
        | cons m zs ih =>
          change ((packed m).2 ||| coverage (zs.map packed)).testBit n = false
          rw [Nat.testBit_or, ih, Bool.or_false]
          exact Nat.testBit_lt_two_pow (by
            have hb : ∀ m : Mask, (packed m).2 < 2 ^ 25 := by decide
            exact (hb m).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hzero, Nat.testBit_lt_two_pow (show 16510910 < 2^n from
        (show 16510910 < 2^25 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hw' : ws ∈ knownFamilies := by
    rw [← known_eq]
    apply List.mem_map.mpr
    exact ⟨ws.map packed, List.mem_filter.mpr ⟨hw, by simp [hcov]⟩, by
      simp [List.map_map, Function.comp_def, packed]⟩
  have hl : ws.filter (fun m => m ∈ L) = maskList L := by
    simp only [ws, maskList, List.filter_filter]
    apply List.filter_congr
    intro m hm
    by_cases h : m ∈ L <;> simp [h]
  have hr : ws.filter (fun m => !(maskList L).contains m) = maskList R := by
    simp only [ws, maskList, List.filter_filter]
    apply List.filter_congr
    intro m hm
    have hd : m ∈ L → m ∉ R := fun h => Finset.disjoint_left.mp hdis h
    by_cases hL : m ∈ L <;> simp [hL, hd, masks]
  have hls : maskList L ∈ ws.sublists := by
    rw [← hl]
    exact List.mem_sublists.mpr List.filter_sublist
  simp only [options, List.mem_flatMap, List.mem_map]
  exact ⟨ws, hw', maskList L, hls, by rw [hr, maskList_length]⟩

def signed (neg : Bool) (s : Signal) (p : Point) : Prop :=
  if neg then p ∉ s else p ∈ s

lemma signed_target (neg : Bool) (p : Point) :
    signedTarget neg p = true ↔ signed neg target p := by
  have h : p ∈ target ↔ Nat.testBit 29993153 (cell p) = true := Iff.rfl
  cases neg <;> cases hb : Nat.testBit 29993153 (cell p) <;>
    simp [signedTarget, signed, h, hb]

lemma signed_cut (neg : Bool) {F : Finset Signal} {s : Signal}
    (hm : ∀ p q, Refines F p q → p ∈ s → q ∈ s) {p q : Point}
    (hp : signed neg s p) (hq : ¬ signed neg s q) :
    ∃ w ∈ F, signed neg w p ∧ ¬ signed neg w q := by
  classical
  by_contra! hnone
  cases neg
  · exact hq (hm p q (fun w hw hx => hnone w hw hx) hp)
  · apply hp
    apply hm q p _ (by simpa [signed] using hq)
    intro w hw hwq
    by_contra hwp
    exact hnone w hw hwp hwq

def axisOK (col : Bool) (s : Signal) : Prop := if col then ¬ Row s else Row s

lemma axis_same (col : Bool) {s : Signal} (hf : s ∈ inputs) {p q : Point} :
    (if col then Col s else Row s) → coord col p = coord col q → (p ∈ s ↔ q ∈ s) := by
  cases col
  · rintro ⟨a,rfl⟩ h
    exact Iff.of_eq (congrArg (· ∈ a) (show p.1 = q.1 from h))
  · rintro ⟨a,rfl⟩ h
    exact Iff.of_eq (congrArg (· ∈ a) (show p.2 = q.2 from h))

lemma axis_chosen (col : Bool) {s : Signal} (hf : s ∈ inputs) (ha : axisOK col s) :
    if col then Col s else Row s := by
  cases col
  · exact ha
  · exact (show Row s ∨ Col s from hf).resolve_left ha

lemma axis_other (col : Bool) {s : Signal} (hf : s ∈ inputs) (ha : ¬ axisOK col s) :
    if !col then Col s else Row s := by
  classical
  cases col
  · exact (show Row s ∨ Col s from hf).resolve_left ha
  · exact not_not.mp ha

noncomputable def encode (neg col : Bool) (s : Signal) : Mask := by
  classical
  exact (BitVec.ofFnLE fun i : Fin 5 =>
    decide (signed neg s (if col then (0, i) else (i, 0)))).toFin

lemma encode_bit (neg col : Bool) {s : Signal} (hf : s ∈ inputs) (hs : axisOK col s) (p : Point) :
    (encode neg col s).val.testBit (coord col p).val = true ↔ signed neg s p := by
  classical
  let i := coord col p
  let q : Point := if col then (0, i) else (i, 0)
  have he : coord col q = coord col p := by cases col <;> rfl
  have hh := axis_same col hf (axis_chosen col hf hs) he
  have hb : signed neg s q ↔ signed neg s p := by cases neg <;> simp [signed, hh]
  change (BitVec.ofFnLE fun i : Fin 5 =>
    decide (signed neg s (if col then (0, i) else (i, 0)))).getLsbD i.val = true ↔ _
  simpa only [BitVec.getLsbD_ofFnLE, i.isLt, dite_true, Fin.eta, decide_eq_true_eq] using hb

lemma encode_inj (neg col : Bool) {s t : Signal} (hs : s ∈ inputs) (ht : t ∈ inputs)
    (hsa : axisOK col s) (hta : axisOK col t) (he : encode neg col s = encode neg col t) :
    s = t := by
  ext p
  have h := (encode_bit neg col hs hsa p).symm.trans
    ((Iff.of_eq (congrArg (fun m : Mask => m.val.testBit (coord col p).val = true) he)).trans
      (encode_bit neg col ht hta p))
  cases neg
  · exact h
  · change p ∉ s ↔ p ∉ t at h
    exact ⟨fun hs => Classical.not_not.mp (fun ht => h.mpr ht hs),
      fun ht => Classical.not_not.mp (fun hs => h.mp hs ht)⟩

noncomputable def axisMasks (neg col : Bool) (F : Finset Signal) : Finset Mask := by
  classical
  exact (F.filter (axisOK col)).image (encode neg col)

lemma axisMasks_card (neg col : Bool) (F : Finset Signal) (hF : ∀ s ∈ F, s ∈ inputs) :
    (by classical exact (axisMasks neg col F).card = (F.filter (axisOK col)).card) := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb
  obtain ⟨ha, haa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hba⟩ := Finset.mem_filter.mp hb
  exact encode_inj neg col (hF a ha) (hF b hb) haa hba

lemma axisMasks_union (neg col : Bool) (U V : Finset Signal) :
    axisMasks neg col (U ∪ V) = axisMasks neg col U ∪ axisMasks neg col V := by
  classical
  simp [axisMasks, Finset.filter_union, Finset.image_union]

lemma axisMasks_dis (neg col : Bool) (U V : Finset Signal)
    (hU : ∀ s ∈ U, s ∈ inputs) (hV : ∀ s ∈ V, s ∈ inputs) (hd : Disjoint U V) :
    Disjoint (axisMasks neg col U) (axisMasks neg col V) := by
  classical
  apply Finset.disjoint_left.mpr
  intro m hm hn
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hn
  obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hbx⟩ := Finset.mem_filter.mp hb
  have e := encode_inj neg col (hV b hb) (hU a ha) hbx hax hab
  exact Finset.disjoint_left.mp hd ha (e ▸ hb)

lemma axisMasks_cut (neg col : Bool) (F : Finset Signal) (hF : ∀ s ∈ F, s ∈ inputs)
    {s : Signal} (hm : ∀ p q, Refines F p q → p ∈ s → q ∈ s) {p q : Point}
    (hp : signed neg s p) (hq : ¬ signed neg s q) (he : coord (!col) p = coord (!col) q) :
    ∃ m ∈ axisMasks neg col F, cuts m (coord col p) (coord col q) = true := by
  classical
  obtain ⟨w, hw, hy, hn⟩ := signed_cut neg hm hp hq
  have ha : axisOK col w := by
    by_contra h
    have hh := axis_same (!col) (hF w hw) (axis_other col (hF w hw) h) he
    exact hn (show signed neg w q from by cases neg <;> simpa [signed, hh] using hy)
  refine ⟨encode neg col w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, rfl⟩, ?_⟩
  simp only [cuts, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨(encode_bit neg col (hF w hw) ha p).mpr hy,
    Bool.eq_false_iff.mpr (fun h => hn ((encode_bit neg col (hF w hw) ha q).mp h))⟩

lemma split_impossible (neg : Bool) (U V : Finset Signal) (a b : Signal)
    (hu : U.Nonempty) (hv : V.Nonempty) (hc : U.card + V.card ≤ 8)
    (hU : ∀ s ∈ U, s ∈ inputs) (hV : ∀ s ∈ V, s ∈ inputs)
    (hmU : ∀ p q, Refines U p q → p ∈ a → q ∈ a)
    (hmV : ∀ p q, Refines V p q → p ∈ b → q ∈ b)
    (hmono : ∀ p q, Refines (U ∪ V) p q → p ∈ target → q ∈ target)
    (hsplit : ∀ p, signedTarget neg p = true ↔ signed neg a p ∨ signed neg b p) :
    False := by
  classical
  let F := U ∪ V
  have hF : ∀ s ∈ F, s ∈ inputs := fun s hs => (Finset.mem_union.mp hs).elim (hU s) (hV s)
  have h8 := enough_card F hF hmono
  have hdis : Disjoint U V := by
    by_contra hn
    have hi := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hn)
    have he : F.card + (U ∩ V).card = U.card + V.card := Finset.card_union_add_card_inter _ _
    omega
  have hFc : F.card = 8 := by
    have he : F.card = U.card + V.card := Finset.card_union_of_disjoint hdis
    omega
  have hdim : (axisMasks neg true F).card = 4 := by
    obtain ⟨hrow, hcol⟩ := enough_inputs F hF hmono
    rw [axisMasks_card neg true F hF]
    -- Decidability instances for equivalent filters need not be definitionally equal.
    have he : F.filter (axisOK true) = F.filter (fun s => ¬ Row s) :=
      Finset.ext (fun s => by simp [axisOK])
    rw [he]
    have ht := Finset.card_filter_add_card_filter_not (s := F) Row
    omega
  let L := axisMasks neg true U
  let R := axisMasks neg true V
  have hsize : (L ∪ R).card = 4 := by
    change (axisMasks neg true U ∪ axisMasks neg true V).card = 4
    rw [← axisMasks_union]
    exact hdim
  have hd : Disjoint L R := axisMasks_dis _ _ _ _ hU hV hdis
  have hcut (X : Finset Signal) (s : Signal) (hX : ∀ w ∈ X, w ∈ inputs)
      (hm : ∀ p q, Refines X p q → p ∈ s → q ∈ s)
      (hsub : ∀ p, signed neg s p → signedTarget neg p = true)
      {p q : Point} (he : (p,q) ∈ demands neg true) (hp : signed neg s p) :
      ∃ m ∈ axisMasks neg true X, cuts m (coord true p) (coord true q) = true := by
    obtain ⟨-, hq, hcoord⟩ := demands_sign he
    exact axisMasks_cut neg true X hX hm hp (fun h => by simp [hsub q h] at hq) hcoord
  have cutL {p q : Point} (he : (p,q) ∈ demands neg true) (hp : signed neg a p) :
      ∃ m ∈ L, cuts m (coord true p) (coord true q) = true :=
    hcut U a hU hmU (fun p h => (hsplit p).mpr (Or.inl h)) he hp
  have cutR {p q : Point} (he : (p,q) ∈ demands neg true) (hp : signed neg b p) :
      ∃ m ∈ R, cuts m (coord true p) (coord true q) = true :=
    hcut V b hV hmV (fun p h => (hsplit p).mpr (Or.inr h)) he hp
  let e : Entry := (L.card, bad true (demands neg true) (maskList L),
    bad true (demands neg true) (maskList R))
  have he : e ∈ options neg := by
    apply options_mem neg L R hd hsize
    intro p q hpq
    rcases (hsplit p).mp (demands_sign hpq).1 with hp | hp
    · obtain ⟨m, hm, h⟩ := cutL hpq hp
      exact ⟨m, Finset.mem_union_left _ hm, h⟩
    · obtain ⟨m, hm, h⟩ := cutR hpq hp
      exact ⟨m, Finset.mem_union_right _ hm, h⟩
  have hcheck : certCheck neg = true := by
    cases neg
    · exact cert_true.1
    · exact cert_true.2
  have hh : clash e = true := List.all_eq_true.mp hcheck _ he
  have hbit : e.2.1 &&& e.2.2 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra hn
    have hh' := Bool.and_eq_true_iff.mp (Bool.ne_false_iff.mp hn)
    obtain ⟨p, q, hpq, hp, hl⟩ := bad_spec.mp hh'.1
    obtain ⟨r, s, hrs, hr, hy⟩ := bad_spec.mp hh'.2
    have hpr := cell_injective (hp.trans hr.symm)
    subst r
    rcases (hsplit p).mp (demands_sign hpq).1 with ha | hb
    · obtain ⟨m, hm, hk⟩ := cutL hpq ha
      have h : (maskList L).any (fun w => cuts w (coord true p) (coord true q)) = true :=
        List.any_eq_true.mpr ⟨m, (maskList_mem _ _).mpr hm, hk⟩
      exact Bool.false_ne_true (hl.symm.trans h)
    · obtain ⟨m, hm, hk⟩ := cutR hrs hb
      have h : (maskList R).any (fun w => cuts w (coord true p) (coord true s)) = true :=
        List.any_eq_true.mpr ⟨m, (maskList_mem _ _).mpr hm, hk⟩
      exact Bool.false_ne_true (hy.symm.trans h)
  have hzero : L.card = 0 ∨ L.card = 4 := by
    change ((L.card == 0) || (L.card == 4) || ((e.2.1 &&& e.2.2) != 0)) = true at hh
    simpa [hbit] using hh
  have hrows : ∀ (sgn : Bool) (r : Fin 5), ∃ c : Fin 5,
      signedTarget sgn (r,c) = false := by decide
  have empty_side (X : Finset Signal) (s : Signal) (hX : ∀ w ∈ X, w ∈ inputs)
      (hm : ∀ p q, Refines X p q → p ∈ s → q ∈ s) (h0 : (axisMasks neg true X).card = 0)
      (hsub : ∀ p, signed neg s p → signedTarget neg p = true) (p : Point) :
      ¬ signed neg s p := by
    intro hp
    obtain ⟨c, hq⟩ := hrows neg p.1
    obtain ⟨m, hm, -⟩ := hcut X s hX hm hsub
      (mem_demands (hsub p hp) hq (show coord (!true) p = coord (!true) (p.1,c) from rfl)) hp
    have hpos := Finset.card_pos.mpr ⟨m, hm⟩
    omega
  have impossible_rest (X : Finset Signal) (s t : Signal) (hX : ∀ w ∈ X, w ∈ inputs)
      (hm : ∀ p q, Refines X p q → p ∈ s → q ∈ s) (hs : X.card < 8)
      (hempty : ∀ p, ¬ signed neg t p)
      (hsplit : ∀ p, signedTarget neg p = true ↔ signed neg s p ∨ signed neg t p) : False := by
    have heq : s = target := by
      ext p
      have hin := (signed_target neg p).symm.trans (hsplit p)
      have hsgn : signed neg s p ↔ signed neg target p := by
        simpa only [hempty p, or_false] using hin.symm
      cases neg
      · exact hsgn
      · change p ∉ s ↔ p ∉ target at hsgn
        exact ⟨fun hs => Classical.not_not.mp (fun ht => hsgn.mpr ht hs),
          fun ht => Classical.not_not.mp (fun hs => hsgn.mp hs ht)⟩
    have hx := enough_card X hX (heq ▸ hm)
    omega
  rcases hzero with hz | hz
  · exact impossible_rest V b a hV hmV (by have := Finset.card_pos.mpr hu; omega)
      (empty_side U a hU hmU hz (fun p h => (hsplit p).mpr (Or.inl h)))
      (fun p => (hsplit p).trans or_comm)
  · have hr0 : R.card = 0 := by
      rw [Finset.card_union_of_disjoint hd] at hsize
      omega
    exact impossible_rest U a b hU hmU (by have := Finset.card_pos.mpr hv; omega)
      (empty_side V b hV hmV hr0 (fun p h => (hsplit p).mpr (Or.inr h))) hsplit

lemma main (gs : List Gate) (hlen : gs.length ≤ 7)
    (ht : target ∈ gs.foldl step inputs) : False := by
  classical
  have small (xs : List Gate) (hn : xs.length ≤ 6) (hx : target ∈ xs.foldl step inputs) : False := by
    obtain ⟨F, hc, hf, hm⟩ := support xs {target} (by simpa using hx)
    have hh := enough_card F hf (hm target (Finset.mem_singleton_self _))
    rw [Finset.card_singleton] at hc
    omega
  cases gs using List.reverseRecOn with
  | nil => exact small [] (by decide) ht
  | append_singleton xs g =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at ht
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hn : xs.length ≤ 6 := by omega
    change target ∈ xs.foldl step inputs ∨
      (g.1 ∈ xs.foldl step inputs ∧ g.2.1 ∈ xs.foldl step inputs ∧ target = output g) at ht
    obtain ⟨ha, hb, he⟩ := ht.resolve_left (small xs hn)
    have hmin (F : Finset Signal) (hf : ∀ s ∈ F, s ∈ inputs)
        (hA : Preserves F {g.1}) (hB : Preserves F {g.2.1}) : 8 ≤ F.card := by
      apply enough_card F hf
      rw [he]
      intro p q h
      exact gate_mono g p q (hA _ (by simp) p q h) (hB _ (by simp) p q h)
    obtain ⟨U, V, hu, hv, hc, hU, hV, hmU, hmV⟩ :=
      separate xs {g.1} {g.2.1} (by simp) (by simp) (by simpa using ha) (by simpa using hb)
        (by simp; omega) hmin
    have hmono : ∀ p q, Refines (U ∪ V) p q → p ∈ target → q ∈ target := by
      intro p q h
      rw [he]
      exact gate_mono g p q
        (hmU _ (by simp) p q (fun s hs => h s (Finset.mem_union_left _ hs)))
        (hmV _ (by simp) p q (fun s hs => h s (Finset.mem_union_right _ hs)))
    refine split_impossible g.2.2 U V g.1 g.2.1 hu hv hc hU hV
      (hmU _ (by simp)) (hmV _ (by simp)) hmono (fun p => ?_)
    rw [signed_target, he]
    cases hh : g.2.2
    · simp [signed, output, hh]
    · change (p ∉ output g) ↔ p ∉ g.1 ∨ p ∉ g.2.1
      simp only [output, hh, ite_true, Set.mem_inter_iff]
      by_cases hp : p ∈ g.1 <;> simp [hp]

end PEqualNP.Outside.L_meta_61511

theorem PEqualNP.Outside.L_meta_61511 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 7 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 29993153 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, h⟩
  exact PEqualNP.Outside.L_meta_61511.main gs hlen h
