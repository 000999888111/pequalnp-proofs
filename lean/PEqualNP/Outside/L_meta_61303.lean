import Mathlib

namespace PEqualNP.Outside.L_meta_61303

abbrev Point := Fin 5 × Fin 5
abbrev Region := Set Point
abbrev Gate := Region × Region × Bool

def base : Set Region :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def out (g : Gate) : Region := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Region) (g : Gate) : Set Region :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = out g}

def Dom (S : Finset Region) (p q : Point) : Prop :=
  ∀ t ∈ S, p ∈ t → q ∈ t

lemma dom_out (g : Gate) (p q : Point) (ha : p ∈ g.1 → q ∈ g.1)
    (hb : p ∈ g.2.1 → q ∈ g.2.1) : p ∈ out g → q ∈ out g := by
  by_cases h : g.2.2 = true
  · rw [out, if_pos h]
    exact fun hp => ⟨ha hp.1, hb hp.2⟩
  · rw [out, if_neg h]
    exact fun hp => hp.elim (fun hpa => Or.inl (ha hpa)) (fun hpb => Or.inr (hb hpb))

-- Sweep the gates backwards, replacing a needed output by its two inputs.
lemma support (gs : List Gate) (B : Finset Region)
    (hB : ∀ t ∈ B, t ∈ gs.foldl step base) :
    ∃ C : Finset Region, C.card ≤ B.card + gs.length ∧
      (∀ t ∈ C, t ∈ base) ∧ ∀ p q, Dom C p q → Dom B p q := by
  classical
  induction gs using List.reverseRecOn generalizing B with
  | nil => exact ⟨B, by simp, hB, fun _ _ h => h⟩
  | append_singleton gs g ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hB
    let A := gs.foldl step base
    by_cases h : ∀ t ∈ B, t ∈ A
    · obtain ⟨C, hc, hb, hd⟩ := ih B h
      exact ⟨C, by simp at hc ⊢; omega, hb, hd⟩
    · push Not at h
      obtain ⟨t, ht, hta⟩ := h
      have hg := (hB t ht).resolve_left hta
      change g.1 ∈ A ∧ g.2.1 ∈ A ∧ t = out g at hg
      have hm : out g ∈ B := hg.2.2 ▸ ht
      let D := insert g.1 (insert g.2.1 (B.erase (out g)))
      have hD : ∀ s ∈ D, s ∈ A := by
        intro s hs
        simp only [D, Finset.mem_insert, Finset.mem_erase] at hs
        rcases hs with rfl | rfl | ⟨hne, hs⟩
        · exact hg.1
        · exact hg.2.1
        · exact (hB s hs).elim id (fun hh => False.elim (hne hh.2.2))
      obtain ⟨C, hc, hb, hd⟩ := ih D hD
      have hcard : D.card ≤ B.card + 1 := by
        have h1 := Finset.card_insert_le g.1 (insert g.2.1 (B.erase (out g)))
        have h2 := Finset.card_insert_le g.2.1 (B.erase (out g))
        rw [Finset.card_erase_of_mem hm] at h2
        change D.card ≤ _ at h1
        have := Finset.card_pos.mpr ⟨out g, hm⟩
        omega
      refine ⟨C, by simp; omega, hb, ?_⟩
      intro p q hp s hs
      have hh := hd p q hp
      by_cases he : s = out g
      · subst s
        exact dom_out g p q (hh _ (by simp [D])) (hh _ (by simp [D]))
      · exact hh _ (by simp [D, he, hs])

def target : Region := {p | Nat.testBit 27930721 (5 * p.1.val + p.2.val) = true}

def row (i : Fin 4) (j : Fin 5) : Point := (i.succ, j)

def col (i : Fin 4) (j : Fin 5) : Point := (j, i.castSucc)

lemma row_sep : ∀ i k : Fin 4, i ≠ k → ∃ j, row i j ∈ target ∧ row k j ∉ target := by
  change ∀ i k : Fin 4, i ≠ k → ∃ j : Fin 5,
    Nat.testBit 27930721 (5 * (row i j).1.val + (row i j).2.val) = true ∧
    Nat.testBit 27930721 (5 * (row k j).1.val + (row k j).2.val) ≠ true
  decide +kernel

lemma col_sep : ∀ i k : Fin 4, i ≠ k → ∃ j, col i j ∈ target ∧ col k j ∉ target := by
  change ∀ i k : Fin 4, i ≠ k → ∃ j : Fin 5,
    Nat.testBit 27930721 (5 * (col i j).1.val + (col i j).2.val) = true ∧
    Nat.testBit 27930721 (5 * (col k j).1.val + (col k j).2.val) ≠ true
  decide +kernel

-- Four vectors in the three-dimensional Boolean cube cannot be pairwise incomparable.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cube : ∀ f : Fin 4 → Fin 3 → Bool, ∃ i k, i ≠ k ∧
    ∀ b, f i b = true → f k b = true := by
  decide +kernel

lemma axis (C L : Finset Region) (v : Fin 4 → Fin 5 → Point)
    (dom : ∀ p q, Dom C p q → p ∈ target → q ∈ target)
    (sep : ∀ i k, i ≠ k → ∃ j, v i j ∈ target ∧ v k j ∉ target)
    (stable : ∀ t ∈ L, ∀ i j, v i j ∈ t ↔ v i 0 ∈ t)
    (ignore : ∀ t ∈ C, t ∉ L → ∀ i k j, v i j ∈ t → v k j ∈ t) : 4 ≤ L.card := by
  classical
  by_contra! hsmall
  let e := Fintype.equivFin {t // t ∈ L}
  have hcard : Fintype.card {t // t ∈ L} ≤ 3 := by simpa using (show L.card ≤ 3 by omega)
  let b (t : {t // t ∈ L}) : Fin 3 := Fin.castLE hcard (e t)
  let f (i : Fin 4) (k : Fin 3) := decide (∃ t : {t // t ∈ L}, b t = k ∧ v i 0 ∈ t.val)
  obtain ⟨i, k, hik, hf⟩ := cube f
  obtain ⟨j, hyes, hno⟩ := sep i k hik
  apply hno (dom _ _ ?_ hyes)
  intro t ht hp
  by_cases hL : t ∈ L
  · let u : {t // t ∈ L} := ⟨t, hL⟩
    have hy : f i (b u) = true := decide_eq_true ⟨u, rfl, (stable t hL i j).mp hp⟩
    obtain ⟨w, hw, hwv⟩ := of_decide_eq_true (hf (b u) hy)
    have he : w = u := e.injective (Fin.ext (congrArg (fun z : Fin 3 => z.val) hw))
    subst w
    exact (stable t hL k j).mpr hwv
  · exact ignore t ht hL i k j hp

def IsRow (t : Region) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}

lemma main (gs : List Gate) (hlen : gs.length ≤ 6)
    (h : target ∈ gs.foldl step base) : False := by
  classical
  obtain ⟨C, hcard, hbase, hdom⟩ := support gs {target} (by simpa using h)
  have dom : ∀ p q, Dom C p q → p ∈ target → q ∈ target :=
    fun p q hc => hdom p q hc target (Finset.mem_singleton_self _)
  let R := C.filter IsRow
  let K := C.filter (fun t => ¬ IsRow t)
  have coltype (t : Region) (ht : t ∈ C) (hn : ¬ IsRow t) :
      ∃ a : Set (Fin 5), t = {p | p.2 ∈ a} := (hbase t ht).resolve_left hn
  have hr : 4 ≤ R.card := by
    apply axis C R row dom row_sep
    · intro t ht i j
      obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp ht).2
      rfl
    · intro t ht hn i k j
      obtain ⟨a, rfl⟩ := coltype t ht (fun ha => hn (Finset.mem_filter.mpr ⟨ht, ha⟩))
      exact id
  have hk : 4 ≤ K.card := by
    apply axis C K col dom col_sep
    · intro t ht i j
      obtain ⟨hc, hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨a, rfl⟩ := coltype t hc hn
      rfl
    · intro t ht hn i k j
      have hrow : IsRow t := by by_contra h'; exact hn (Finset.mem_filter.mpr ⟨ht, h'⟩)
      obtain ⟨a, rfl⟩ := hrow
      exact id
  have hs : R.card + K.card = C.card := Finset.card_filter_add_card_filter_not (s := C) IsRow
  simp only [Finset.card_singleton] at hcard
  omega

end PEqualNP.Outside.L_meta_61303

theorem PEqualNP.Outside.L_meta_61303 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 27930721 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hl, hd⟩
  exact PEqualNP.Outside.L_meta_61303.main gs hl hd
