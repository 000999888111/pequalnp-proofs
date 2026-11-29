import Mathlib

namespace PEqualNP.Outside.L_meta_61335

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

def target : Signal := {p | Nat.testBit 30190785 (5 * p.1.val + p.2.val) = true}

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
    (mono : ∀ p q, Refines F p q → p ∈ target → q ∈ target) : 8 ≤ F.card := by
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
  have hsum := Finset.card_filter_add_card_filter_not (s := F) Row
  omega

end PEqualNP.Outside.L_meta_61335

theorem PEqualNP.Outside.L_meta_61335 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 30190785 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  classical
  open PEqualNP.Outside.L_meta_61335 in
  rintro ⟨gs, hlen, ht⟩
  open PEqualNP.Outside.L_meta_61335 in
  obtain ⟨F, hc, hf, hm⟩ := support gs {target} (by
    intro d hd
    rw [Finset.mem_singleton.mp hd]
    exact ht)
  open PEqualNP.Outside.L_meta_61335 in
  have h8 := enough_inputs F hf (hm target (Finset.mem_singleton_self _))
  simp only [Finset.card_singleton] at hc
  omega
