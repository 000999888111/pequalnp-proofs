import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_61277

abbrev Cell := Fin 5 × Fin 5
abbrev Gate := Set Cell × Set Cell × Bool

def gateValue (g : Gate) : Set Cell :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def advance (A : Set (Set Cell)) (g : Gate) : Set (Set Cell) :=
  A ∪ {s | g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = gateValue g}

def rowOnly (s : Set Cell) : Prop := ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}
def colOnly (s : Set Cell) : Prop := ∃ a : Set (Fin 5), s = {p | p.2 ∈ a}

def initial : Set (Set Cell) := {s | rowOnly s ∨ colOnly s}

def preserves (E : Finset (Set Cell)) (p q : Cell) : Prop :=
  ∀ e ∈ E, p ∈ e → q ∈ e

theorem gate_mono (g : Gate) (p q : Cell)
    (h₁ : p ∈ g.1 → q ∈ g.1) (h₂ : p ∈ g.2.1 → q ∈ g.2.1) :
    p ∈ gateValue g → q ∈ gateValue g := by
  cases h : g.2.2
  · simp only [gateValue, h, Bool.false_eq_true, ite_false, Set.mem_union]
    exact Or.imp h₁ h₂
  · simp only [gateValue, h, ite_true, Set.mem_inter_iff]
    exact And.imp h₁ h₂

theorem rewind (gs : List Gate) (A : Set (Set Cell)) (D : Finset (Set Cell))
    (hD : ∀ d ∈ D, d ∈ gs.foldl advance A) :
    ∃ E : Finset (Set Cell), (∀ e ∈ E, e ∈ A) ∧ E.card ≤ D.card + gs.length ∧
      ∀ p q, preserves E p q → preserves D p q := by
  classical
  induction gs generalizing A D with
  | nil => exact ⟨D, hD, by simp, fun _ _ h => h⟩
  | cons g gs ih =>
    change (∀ d ∈ D, d ∈ gs.foldl advance (advance A g)) at hD
    obtain ⟨E, hE, hcount, hcontrol⟩ := ih (advance A g) D hD
    by_cases fresh : ∃ z ∈ E, z ∉ A
    · obtain ⟨z, hz, hza⟩ := fresh
      have view (e : Set Cell) (he : e ∈ E) (hea : e ∉ A) :
          g.1 ∈ A ∧ g.2.1 ∈ A ∧ e = gateValue g := by
        have h := hE e he
        change e ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ e = gateValue g) at h
        exact h.resolve_left hea
      obtain ⟨hg₁, hg₂, hzv⟩ := view z hz hza
      let E' := insert g.1 (insert g.2.1 (E.erase z))
      have h₁ : g.1 ∈ E' := Finset.mem_insert_self _ _
      have h₂ : g.2.1 ∈ E' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hrest (e : Set Cell) (he : e ∈ E) (hne : e ≠ z) : e ∈ E' :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, he⟩))
      refine ⟨E', ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hg₁
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hg₂
        obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
        by_contra hea
        exact hne ((view e he' hea).2.2.trans hzv.symm)
      · have ha := Finset.card_insert_le g.1 (insert g.2.1 (E.erase z))
        have hb := Finset.card_insert_le g.2.1 (E.erase z)
        have hc := Finset.card_erase_of_mem hz
        have hd : 0 < E.card := Finset.card_pos.mpr ⟨z, hz⟩
        change E'.card ≤ D.card + (gs.length + 1)
        dsimp only [E'] at *
        omega
      · intro p q hpq
        apply hcontrol p q
        intro e he hp
        by_cases h : e = z
        · rw [h, hzv] at hp ⊢
          exact gate_mono g p q (hpq _ h₁) (hpq _ h₂) hp
        · exact hpq _ (hrest e he h) hp
    · refine ⟨E, ?_, ?_, hcontrol⟩
      · intro e he
        by_contra hea
        exact fresh ⟨e, he, hea⟩
      · simp only [List.length_cons]
        omega

def chain (a b c : Bool) : Fin 3 :=
  if b && !a then 1 else if c && !b then 2 else 0

theorem chain_facts :
    ∀ a b c d e f : Bool, chain a b c = chain d e f →
      ((a = true → d = true) ∧ (b = true → e = true) ∧ (c = true → f = true)) ∨
      ((d = true → a = true) ∧ (e = true → b = true) ∧ (f = true → c = true)) := by
  decide

theorem incomparable_needs_four (E : Finset (Set Cell)) (probe : Fin 4 → Cell)
    (h : ∀ i j, i ≠ j → ∃ e ∈ E, probe i ∈ e ∧ probe j ∉ e) : 4 ≤ E.card := by
  classical
  by_contra hsmall
  have hle : E.card ≤ 3 := by omega
  let enc : {e // e ∈ E} ≃ Fin E.card := Fintype.equivFinOfCardEq (by simp)
  let bit (i : Fin 4) (k : Fin 3) : Bool :=
    if hk : k.val < E.card then decide (probe i ∈ (enc.symm ⟨k.val, hk⟩).val) else false
  have read (i : Fin 4) (e : {e // e ∈ E}) :
      bit i (Fin.castLE hle (enc e)) = true ↔ probe i ∈ e.val := by
    simp [bit]
  have incomparable (i j : Fin 4) (hne : i ≠ j) :
      ¬ (∀ k, bit i k = true → bit j k = true) := by
    intro leBits
    obtain ⟨e, he, hi, hj⟩ := h i j hne
    exact hj ((read j ⟨e, he⟩).mp (leBits _ ((read i ⟨e, he⟩).mpr hi)))
  let label (i : Fin 4) : Fin 3 := chain (bit i 0) (bit i 1) (bit i 2)
  have hinj : Function.Injective label := by
    intro i j eq
    by_contra hne
    rcases chain_facts (bit i 0) (bit i 1) (bit i 2) (bit j 0) (bit j 1) (bit j 2) eq
      with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
    · apply incomparable i j hne
      intro k
      fin_cases k <;> assumption
    · apply incomparable j i (Ne.symm hne)
      intro k
      fin_cases k <;> assumption
  have impossible := Fintype.card_le_of_injective label hinj
  simp only [Fintype.card_fin] at impossible
  omega

theorem row_const {s : Set Cell} (h : rowOnly s) (i j k : Fin 5) :
    (i, j) ∈ s ↔ (i, k) ∈ s := by
  obtain ⟨a, rfl⟩ := h
  rfl

theorem col_const {s : Set Cell} (h : colOnly s) (i j k : Fin 5) :
    (i, k) ∈ s ↔ (j, k) ∈ s := by
  obtain ⟨a, rfl⟩ := h
  rfl

def target : Set Cell := {p | Nat.testBit 25565281 (5 * p.1.val + p.2.val) = true}

theorem row_separation :
    ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
      Nat.testBit 25565281 (5 * i.succ.val + k.val) = true ∧
      Nat.testBit 25565281 (5 * j.succ.val + k.val) ≠ true := by
  decide

theorem col_separation :
    ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
      Nat.testBit 25565281 (5 * k.val + i.castSucc.val) = true ∧
      Nat.testBit 25565281 (5 * k.val + j.castSucc.val) ≠ true := by
  decide

theorem input_bound (E : Finset (Set Cell)) (base : ∀ e ∈ E, e ∈ initial)
    (control : ∀ p q, preserves E p q → p ∈ target → q ∈ target) : 8 ≤ E.card := by
  classical
  let R := E.filter rowOnly
  let C := E.filter (fun s => ¬ rowOnly s)
  have rows : 4 ≤ R.card := by
    apply incomparable_needs_four R (fun i => (i.succ, 0))
    intro i j hne
    obtain ⟨k, hy, hn⟩ := row_separation i j hne
    by_contra hnone
    apply hn (control (i.succ, k) (j.succ, k) ?_ hy)
    intro e he hi
    by_cases hr : rowOnly e
    · by_contra hj
      exact hnone ⟨e, Finset.mem_filter.mpr ⟨he, hr⟩,
        (row_const hr i.succ k 0).mp hi, fun h => hj ((row_const hr j.succ 0 k).mp h)⟩
    · have hb : rowOnly e ∨ colOnly e := base e he
      have hc : colOnly e := hb.resolve_left hr
      exact (col_const hc i.succ j.succ k).mp hi
  have cols : 4 ≤ C.card := by
    apply incomparable_needs_four C (fun i => (0, i.castSucc))
    intro i j hne
    obtain ⟨k, hy, hn⟩ := col_separation i j hne
    by_contra hnone
    apply hn (control (k, i.castSucc) (k, j.castSucc) ?_ hy)
    intro e he hi
    by_cases hr : rowOnly e
    · exact (row_const hr k i.castSucc j.castSucc).mp hi
    · have hb : rowOnly e ∨ colOnly e := base e he
      have hc : colOnly e := hb.resolve_left hr
      by_contra hj
      exact hnone ⟨e, Finset.mem_filter.mpr ⟨he, hr⟩,
        (col_const hc k 0 i.castSucc).mp hi, fun h => hj ((col_const hc 0 k j.castSucc).mp h)⟩
  have sum : R.card + C.card = E.card := Finset.card_filter_add_card_filter_not (s := E) rowOnly
  omega

theorem impossible (gs : List Gate) (hsize : gs.length ≤ 6)
    (ht : target ∈ gs.foldl advance initial) : False := by
  classical
  obtain ⟨E, hbase, hcount, control⟩ :=
    rewind gs initial {target} (by simpa only [Finset.mem_singleton, forall_eq] using ht)
  have enough := input_bound E hbase
    (fun p q h => control p q h target (Finset.mem_singleton_self target))
  rw [Finset.card_singleton] at hcount
  omega

end PEqualNP.Outside.L_meta_61277

theorem PEqualNP.Outside.L_meta_61277 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 25565281 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hsize, ht⟩
  exact PEqualNP.Outside.L_meta_61277.impossible gs hsize ht
