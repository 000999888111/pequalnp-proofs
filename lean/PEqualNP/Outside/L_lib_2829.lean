import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2829_aux

abbrev Grid (r c : Nat) := Fin r × Fin c

def rowConst {r c : Nat} (Z : Finset (Grid r c)) : Prop :=
  ∀ i j k, ((i, j) ∈ Z ↔ (i, k) ∈ Z)

def colConst {r c : Nat} (Z : Finset (Grid r c)) : Prop :=
  ∀ i j k, ((j, i) ∈ Z ↔ (k, i) ∈ Z)

def ok {r c : Nat} (Z : Finset (Grid r c)) : Prop :=
  rowConst Z ∨ colConst Z

noncomputable def splitRows {r c : Nat} (S : Finset (Grid r c)) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S)

noncomputable def splitCols {r c : Nat} (S : Finset (Grid r c)) : Finset (Fin c) := by
  classical
  exact Finset.univ.filter (fun j => (∃ i, (i, j) ∈ S) ∧ ∃ i : Fin r, (i, j) ∉ S)

def rowOK_S {r c : Nat} (S X : Finset (Grid r c)) : Prop :=
  ∀ i j k, (i, j) ∈ S → (i, k) ∈ S → ((i, j) ∈ X ↔ (i, k) ∈ X)

def colOK_S {r c : Nat} (S X : Finset (Grid r c)) : Prop :=
  ∀ j i1 i2, (i1, j) ∈ S → (i2, j) ∈ S → ((i1, j) ∈ X ↔ (i2, j) ∈ X)

noncomputable def prof {r c : Nat} (S X : Finset (Grid r c)) : Finset (Finset (Grid r c)) := by
  classical
  exact (Finset.univ \ S : Finset (Grid r c)).powerset.filter (fun Y => ok (X ∪ Y))

lemma rowOK_of_rowConst {r c : Nat} {S X Y : Finset (Grid r c)}
    (hX : X ⊆ S) (hY : Y ⊆ Finset.univ \ S) (hrc : rowConst (X ∪ Y)) : rowOK_S S X := by
  intro i j k hj hk
  have h1 := hrc i j k
  have hjY : (i, j) ∉ Y := fun hm => (Finset.mem_sdiff.1 (hY hm)).2 hj
  have hkY : (i, k) ∉ Y := fun hm => (Finset.mem_sdiff.1 (hY hm)).2 hk
  simpa [Finset.mem_union, hjY, hkY] using h1

lemma colOK_of_colConst {r c : Nat} {S X Y : Finset (Grid r c)}
    (hX : X ⊆ S) (hY : Y ⊆ Finset.univ \ S) (hcc : colConst (X ∪ Y)) : colOK_S S X := by
  intro j i1 i2 h1 h2
  have hc := hcc j i1 i2
  have h1Y : (i1, j) ∉ Y := fun hm => (Finset.mem_sdiff.1 (hY hm)).2 h1
  have h2Y : (i2, j) ∉ Y := fun hm => (Finset.mem_sdiff.1 (hY hm)).2 h2
  simpa [Finset.mem_union, h1Y, h2Y] using hc

noncomputable def rowBit {r c : Nat} (S X : Finset (Grid r c)) (i : Fin r) : Bool := by
  classical
  exact decide (∃ j : Fin c, (i, j) ∈ S ∧ (i, j) ∈ X)

noncomputable def colBit {r c : Nat} (S X : Finset (Grid r c)) (j : Fin c) : Bool := by
  classical
  exact decide (∃ i : Fin r, (i, j) ∈ S ∧ (i, j) ∈ X)

lemma rowBit_spec {r c : Nat} {S X : Finset (Grid r c)} (hrok : rowOK_S S X)
    {i : Fin r} {j : Fin c} (hj : (i, j) ∈ S) :
    (i, j) ∈ X ↔ rowBit S X i = true := by
  classical
  simp only [rowBit, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨j, hj, h⟩
  · rintro ⟨k, hk, hkX⟩; exact (hrok i j k hj hk).2 hkX

lemma colBit_spec {r c : Nat} {S X : Finset (Grid r c)} (hcok : colOK_S S X)
    {i : Fin r} {j : Fin c} (hi : (i, j) ∈ S) :
    (i, j) ∈ X ↔ colBit S X j = true := by
  classical
  simp only [colBit, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨i, hi, h⟩
  · rintro ⟨k, hk, hkX⟩; exact (hcok j i k hi hk).2 hkX

lemma rowConst_eq_of_rowBit {r c : Nat} {S X1 X2 Y : Finset (Grid r c)}
    (hX1 : X1 ⊆ S) (hX2 : X2 ⊆ S) (hY : Y ⊆ Finset.univ \ S)
    (hrok1 : rowOK_S S X1) (hrok2 : rowOK_S S X2)
    (heq : ∀ i ∈ splitRows S, rowBit S X1 i = rowBit S X2 i) :
    rowConst (X1 ∪ Y) ↔ rowConst (X2 ∪ Y) := by
  have hdir : ∀ (A B : Finset (Grid r c)), A ⊆ S → B ⊆ S → rowOK_S S A → rowOK_S S B →
      (∀ i ∈ splitRows S, rowBit S A i = rowBit S B i) →
      rowConst (A ∪ Y) → rowConst (B ∪ Y) := by
    intro A B hA hB hrA hrB hab hrc i j k
    by_cases hfull : ∀ x : Fin c, (i, x) ∈ S
    · have hjY : (i, j) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 (hfull j)
      have hkY : (i, k) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 (hfull k)
      simpa [Finset.mem_union, hjY, hkY] using hrB i j k (hfull j) (hfull k)
    · by_cases hemp : ∀ x : Fin c, (i, x) ∉ S
      · have hjB : (i, j) ∉ B := fun h => hemp j (hB h)
        have hkB : (i, k) ∉ B := fun h => hemp k (hB h)
        have hjA : (i, j) ∉ A := fun h => hemp j (hA h)
        have hkA : (i, k) ∉ A := fun h => hemp k (hA h)
        have := hrc i j k
        simpa [Finset.mem_union, hjA, hkA, hjB, hkB] using this
      · have his : i ∈ splitRows S := by
          classical
          simp only [splitRows, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · by_contra hno; apply hemp; intro x hx; exact hno ⟨x, hx⟩
          · by_contra hno; apply hfull; intro x; by_contra hx; exact hno ⟨x, hx⟩
        have hbit := hab i his
        have hpt : ∀ x : Fin c, (i, x) ∈ B ∪ Y ↔ (i, x) ∈ A ∪ Y := by
          intro x
          by_cases hxS : (i, x) ∈ S
          · have hxY : (i, x) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 hxS
            simp only [Finset.mem_union, hxY, or_false]
            rw [rowBit_spec hrB hxS, rowBit_spec hrA hxS, hbit]
          · have hxA : (i, x) ∉ A := fun h => hxS (hA h)
            have hxB : (i, x) ∉ B := fun h => hxS (hB h)
            simp [Finset.mem_union, hxA, hxB]
        rw [hpt j, hpt k]
        exact hrc i j k
  exact ⟨hdir X1 X2 hX1 hX2 hrok1 hrok2 heq, hdir X2 X1 hX2 hX1 hrok2 hrok1 (fun i hi => (heq i hi).symm)⟩

lemma colConst_eq_of_colBit {r c : Nat} {S X1 X2 Y : Finset (Grid r c)}
    (hX1 : X1 ⊆ S) (hX2 : X2 ⊆ S) (hY : Y ⊆ Finset.univ \ S)
    (hcok1 : colOK_S S X1) (hcok2 : colOK_S S X2)
    (heq : ∀ j ∈ splitCols S, colBit S X1 j = colBit S X2 j) :
    colConst (X1 ∪ Y) ↔ colConst (X2 ∪ Y) := by
  have hdir : ∀ (A B : Finset (Grid r c)), A ⊆ S → B ⊆ S → colOK_S S A → colOK_S S B →
      (∀ j ∈ splitCols S, colBit S A j = colBit S B j) →
      colConst (A ∪ Y) → colConst (B ∪ Y) := by
    intro A B hA hB hcA hcB hab hcc j i1 i2
    by_cases hfull : ∀ x : Fin r, (x, j) ∈ S
    · have h1Y : (i1, j) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 (hfull i1)
      have h2Y : (i2, j) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 (hfull i2)
      simpa [Finset.mem_union, h1Y, h2Y] using hcB j i1 i2 (hfull i1) (hfull i2)
    · by_cases hemp : ∀ x : Fin r, (x, j) ∉ S
      · have h1B : (i1, j) ∉ B := fun h => hemp i1 (hB h)
        have h2B : (i2, j) ∉ B := fun h => hemp i2 (hB h)
        have h1A : (i1, j) ∉ A := fun h => hemp i1 (hA h)
        have h2A : (i2, j) ∉ A := fun h => hemp i2 (hA h)
        have := hcc j i1 i2
        simpa [Finset.mem_union, h1A, h2A, h1B, h2B] using this
      · have hjs : j ∈ splitCols S := by
          classical
          simp only [splitCols, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · by_contra hno; apply hemp; intro x hx; exact hno ⟨x, hx⟩
          · by_contra hno; apply hfull; intro x; by_contra hx; exact hno ⟨x, hx⟩
        have hbit := hab j hjs
        have hpt : ∀ x : Fin r, (x, j) ∈ B ∪ Y ↔ (x, j) ∈ A ∪ Y := by
          intro x
          by_cases hxS : (x, j) ∈ S
          · have hxY : (x, j) ∉ Y := fun h => (Finset.mem_sdiff.1 (hY h)).2 hxS
            simp only [Finset.mem_union, hxY, or_false]
            rw [colBit_spec hcB hxS, colBit_spec hcA hxS, hbit]
          · have hxA : (x, j) ∉ A := fun h => hxS (hA h)
            have hxB : (x, j) ∉ B := fun h => hxS (hB h)
            simp [Finset.mem_union, hxA, hxB]
        rw [hpt i1, hpt i2]
        exact hcc j i1 i2
  exact ⟨hdir X1 X2 hX1 hX2 hcok1 hcok2 heq, hdir X2 X1 hX2 hX1 hcok2 hcok1 (fun j hj => (heq j hj).symm)⟩

lemma card_image_le_two_pow' {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (f : α → β) (T : Finset γ) (key : α → (T → Bool))
    (hfac : ∀ x ∈ A, ∀ y ∈ A, key x = key y → f x = f y) :
    (A.image f).card ≤ 2 ^ T.card := by
  classical
  have hcard_fn : (Finset.univ : Finset (T → Bool)).card = 2 ^ T.card := by
    simp [Fintype.card_fun, Fintype.card_coe]
  rw [← hcard_fn]
  have hchoose : ∀ b ∈ A.image f, ∃ x ∈ A, f x = b := fun b hb => Finset.mem_image.1 hb
  let g : (A.image f) → (T → Bool) := fun b => key (Classical.choose (hchoose b.1 b.2))
  have hginj : Function.Injective g := by
    intro b1 b2 heq
    have h1 := Classical.choose_spec (hchoose b1.1 b1.2)
    have h2 := Classical.choose_spec (hchoose b2.1 b2.2)
    apply Subtype.ext
    rw [← h1.2, ← h2.2]
    exact hfac _ h1.1 _ h2.1 heq
  have hle := Fintype.card_le_of_injective g hginj
  simpa [Fintype.card_coe] using hle

theorem partA {r c : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (S : Finset (Grid r c)) :
    let u := (splitRows S).card
    let v := (splitCols S).card
    let d := max u v
    (S.powerset.image (prof S)).card ≤ 1 + 2 ^ u + 2 ^ v + 2 ^ d := by
  classical
  intro u v d
  by_cases hS0 : S = ∅
  · subst hS0
    have hcard : ((∅ : Finset (Grid r c)).powerset.image (prof ∅)).card ≤ 1 := by
      calc _ ≤ (∅ : Finset (Grid r c)).powerset.card := Finset.card_image_le
        _ = 1 := by simp
    have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  by_cases hS1 : S = Finset.univ
  · subst hS1
    have hsub : ((Finset.univ : Finset (Grid r c)).powerset.image (prof Finset.univ)) ⊆
        (∅ : Finset (Grid r c)).powerset.powerset := by
      intro p hp
      obtain ⟨X, _, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_powerset]
      intro Y hY
      rw [prof, Finset.mem_filter, Finset.sdiff_self] at hY
      exact hY.1
    have hle : ((Finset.univ : Finset (Grid r c)).powerset.image (prof Finset.univ)).card ≤ 2 := by
      calc ((Finset.univ : Finset (Grid r c)).powerset.image (prof Finset.univ)).card
          ≤ ((∅ : Finset (Grid r c)).powerset.powerset).card := Finset.card_le_card hsub
        _ = 2 := by simp
    have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    have hsr : splitRows S = ∅ := Finset.card_eq_zero.1 hu0
    have hsc : splitCols S = ∅ := Finset.card_eq_zero.1 hv0
    obtain ⟨⟨i0, j0⟩, h0S⟩ := Finset.nonempty_iff_ne_empty.2 hS0
    have hrow0 : ∀ j : Fin c, (i0, j) ∈ S := by
      intro j
      by_contra hj
      have : i0 ∈ splitRows S := by
        simp only [splitRows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨j0, h0S⟩, ⟨j, hj⟩⟩
      rw [hsr] at this; exact Finset.notMem_empty _ this
    apply hS1
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, iff_true]
    by_contra hij
    have : j ∈ splitCols S := by
      simp only [splitCols, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨i0, hrow0 j⟩, ⟨i, hij⟩⟩
    rw [hsc] at this; exact Finset.notMem_empty _ this

  let P0 := S.powerset.filter (fun X => ¬ rowOK_S S X ∧ ¬ colOK_S S X)
  let P1 := S.powerset.filter (fun X => rowOK_S S X ∧ ¬ colOK_S S X)
  let P2 := S.powerset.filter (fun X => ¬ rowOK_S S X ∧ colOK_S S X)
  let P3 := S.powerset.filter (fun X => rowOK_S S X ∧ colOK_S S X)
  have hcov : S.powerset ⊆ P0 ∪ P1 ∪ P2 ∪ P3 := by
    intro X hX
    simp only [P0, P1, P2, P3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : rowOK_S S X <;> by_cases h2 : colOK_S S X <;> tauto
  have himg_le : (S.powerset.image (prof S)).card ≤
      (P0.image (prof S)).card + (P1.image (prof S)).card +
      (P2.image (prof S)).card + (P3.image (prof S)).card := by
    have hsub : S.powerset.image (prof S) ⊆
        P0.image (prof S) ∪ P1.image (prof S) ∪ P2.image (prof S) ∪ P3.image (prof S) := by
      intro p hp
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hp
      have := hcov hX
      simp only [Finset.mem_union, Finset.mem_image] at this ⊢
      rcases this with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨X, h, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨X, h, rfl⟩))
      · exact Or.inl (Or.inr ⟨X, h, rfl⟩)
      · exact Or.inr ⟨X, h, rfl⟩
    calc (S.powerset.image (prof S)).card
        ≤ (P0.image (prof S) ∪ P1.image (prof S) ∪ P2.image (prof S) ∪ P3.image (prof S)).card := Finset.card_le_card hsub
      _ ≤ (P0.image (prof S) ∪ P1.image (prof S) ∪ P2.image (prof S)).card + (P3.image (prof S)).card := Finset.card_union_le _ _
      _ ≤ (P0.image (prof S) ∪ P1.image (prof S)).card + (P2.image (prof S)).card + (P3.image (prof S)).card := by
          have := Finset.card_union_le (P0.image (prof S) ∪ P1.image (prof S)) (P2.image (prof S)); omega
      _ ≤ (P0.image (prof S)).card + (P1.image (prof S)).card + (P2.image (prof S)).card + (P3.image (prof S)).card := by
          have := Finset.card_union_le (P0.image (prof S)) (P1.image (prof S)); omega

  have hB0 : (P0.image (prof S)).card ≤ 1 := by
    have hsub : P0.image (prof S) ⊆ {∅} := by
      intro p hp
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_singleton]
      obtain ⟨hXS, hnr, hnc⟩ := Finset.mem_filter.1 hX
      rw [Finset.mem_powerset] at hXS
      ext Y
      simp only [prof, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro hYS hok
      rcases hok with hrc | hcc
      · exact hnr (rowOK_of_rowConst hXS hYS hrc)
      · exact hnc (colOK_of_colConst hXS hYS hcc)
    calc (P0.image (prof S)).card ≤ ({∅} : Finset (Finset (Finset (Grid r c)))).card := Finset.card_le_card hsub
      _ = 1 := by simp

  have hB1 : (P1.image (prof S)).card ≤ 2 ^ u := by
    refine card_image_le_two_pow' P1 (prof S) (splitRows S) (fun X i => rowBit S X i.1) ?_
    intro X1 hX1 X2 hX2 heq
    obtain ⟨h1S, hr1, hnc1⟩ := Finset.mem_filter.1 hX1
    obtain ⟨h2S, hr2, hnc2⟩ := Finset.mem_filter.1 hX2
    rw [Finset.mem_powerset] at h1S h2S
    ext Y
    simp only [prof, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hYS, hrc | hcc⟩
      · refine ⟨hYS, Or.inl ((rowConst_eq_of_rowBit h1S h2S hYS hr1 hr2 (fun i hi => congrFun heq ⟨i, hi⟩)).1 hrc)⟩
      · exact (hnc1 (colOK_of_colConst h1S hYS hcc)).elim
    · rintro ⟨hYS, hrc | hcc⟩
      · refine ⟨hYS, Or.inl ((rowConst_eq_of_rowBit h1S h2S hYS hr1 hr2 (fun i hi => congrFun heq ⟨i, hi⟩)).2 hrc)⟩
      · exact (hnc2 (colOK_of_colConst h2S hYS hcc)).elim

  have hB2 : (P2.image (prof S)).card ≤ 2 ^ v := by
    refine card_image_le_two_pow' P2 (prof S) (splitCols S) (fun X j => colBit S X j.1) ?_
    intro X1 hX1 X2 hX2 heq
    obtain ⟨h1S, hnr1, hc1⟩ := Finset.mem_filter.1 hX1
    obtain ⟨h2S, hnr2, hc2⟩ := Finset.mem_filter.1 hX2
    rw [Finset.mem_powerset] at h1S h2S
    ext Y
    simp only [prof, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hYS, hrc | hcc⟩
      · exact (hnr1 (rowOK_of_rowConst h1S hYS hrc)).elim
      · refine ⟨hYS, Or.inr ((colConst_eq_of_colBit h1S h2S hYS hc1 hc2 (fun j hj => congrFun heq ⟨j, hj⟩)).1 hcc)⟩
    · rintro ⟨hYS, hrc | hcc⟩
      · exact (hnr2 (rowOK_of_rowConst h2S hYS hrc)).elim
      · refine ⟨hYS, Or.inr ((colConst_eq_of_colBit h1S h2S hYS hc1 hc2 (fun j hj => congrFun heq ⟨j, hj⟩)).2 hcc)⟩

  have hB3 : (P3.image (prof S)).card ≤ 2 ^ d := by
    by_cases hfullRow : ∃ i0 : Fin r, ∀ j : Fin c, (i0, j) ∈ S
    · rcases hfullRow with ⟨i0, hi0⟩
      have hsub : P3 ⊆ {∅, S} := by
        intro X hX
        obtain ⟨hXS, hrX, hcX⟩ := Finset.mem_filter.1 hX
        rw [Finset.mem_powerset] at hXS
        rw [Finset.mem_insert, Finset.mem_singleton]
        have j0 : Fin c := ⟨0, by omega⟩
        by_cases hmem : (i0, j0) ∈ X
        · right
          ext ⟨i, j⟩
          constructor
          · exact fun h => hXS h
          · intro hijS
            have h1 : (i0, j) ∈ X := (hrX i0 j0 j (hi0 j0) (hi0 j)).1 hmem
            exact (hcX j i0 i (hi0 j) hijS).1 h1
        · left
          ext ⟨i, j⟩
          simp only [Finset.notMem_empty, iff_false]
          intro hijX
          have hijS := hXS hijX
          have h1 : (i0, j) ∈ X := (hcX j i0 i (hi0 j) hijS).2 hijX
          exact hmem ((hrX i0 j0 j (hi0 j0) (hi0 j)).2 h1)
      have hcard : P3.card ≤ 2 := by
        calc P3.card ≤ ({∅, S} : Finset (Finset (Grid r c))).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hpow : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
      calc (P3.image (prof S)).card ≤ P3.card := Finset.card_image_le
        _ ≤ 2 ^ d := by omega
    ·
      have hleU : (P3.image (prof S)).card ≤ 2 ^ u := by
        refine card_image_le_two_pow' P3 (prof S) (splitRows S) (fun X i => rowBit S X i.1) ?_
        intro X1 hX1 X2 hX2 heq
        obtain ⟨h1S, hr1, _⟩ := Finset.mem_filter.1 hX1
        obtain ⟨h2S, hr2, _⟩ := Finset.mem_filter.1 hX2
        rw [Finset.mem_powerset] at h1S h2S
        have hXeq : X1 = X2 := by
          ext ⟨i, j⟩
          by_cases hijS : (i, j) ∈ S
          · have his : i ∈ splitRows S := by
              simp only [splitRows, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨j, hijS⟩, ?_⟩
              by_contra hno
              exact hfullRow ⟨i, fun k => by by_contra hk; exact hno ⟨k, hk⟩⟩
            rw [rowBit_spec hr1 hijS, rowBit_spec hr2 hijS]
            have hb : rowBit S X1 i = rowBit S X2 i := congrFun heq ⟨i, his⟩
            rw [hb]
          · constructor
            · intro h; exact (hijS (h1S h)).elim
            · intro h; exact (hijS (h2S h)).elim
        rw [hXeq]
      have hpow : 2 ^ u ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (le_max_left u v)
      omega
  omega

lemma build_rows {r c : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (S : Finset (Grid r c)) :
    let u := (splitRows S).card
    ∃ (k : Nat) (left right : Fin k → Finset (Grid r c)),
      2 ^ u ≤ k + 1 ∧ (u < r → 2 ^ u ≤ k) ∧
      (∀ i, left i ⊆ S ∧ Disjoint (right i) S) ∧
      ∀ i j, ok (left i ∪ right j) ↔ i = j := by
  classical
  intro u
  let R := splitRows S
  let mkL : (R → Bool) → Finset (Grid r c) := fun a =>
    S.filter (fun p => ∃ h : p.1 ∈ R, a ⟨p.1, h⟩ = true)
  let mkR : (R → Bool) → Finset (Grid r c) := fun a =>
    (Finset.univ \ S).filter (fun p => ∃ h : p.1 ∈ R, a ⟨p.1, h⟩ = true)
  have hmemZ : ∀ (a b : R → Bool) (i : Fin r) (j : Fin c),
      (i, j) ∈ mkL a ∪ mkR b ↔
        ∃ h : i ∈ R, ((i, j) ∈ S ∧ a ⟨i, h⟩ = true) ∨ ((i, j) ∉ S ∧ b ⟨i, h⟩ = true) := by
    intro a b i j
    simp only [mkL, mkR, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hS, hR, ha⟩ | ⟨hS, hR, hb⟩)
      · exact ⟨hR, Or.inl ⟨hS, ha⟩⟩
      · exact ⟨hR, Or.inr ⟨hS, hb⟩⟩
    · rintro ⟨hR, ⟨hS, ha⟩ | ⟨hS, hb⟩⟩
      · exact Or.inl ⟨hS, hR, ha⟩
      · exact Or.inr ⟨hS, hR, hb⟩
  have hrow_iff : ∀ (a b : R → Bool), rowConst (mkL a ∪ mkR b) ↔ a = b := by
    intro a b
    constructor
    · intro hrc
      funext ⟨i, hi⟩
      have his := (Finset.mem_filter.1 hi).2
      rcases his with ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
      have h12 := hrc i j1 j2
      rw [hmemZ, hmemZ] at h12
      simp only [hi, hj1, hj2, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or, exists_true_left] at h12
      cases ha : a ⟨i, hi⟩ <;> cases hb : b ⟨i, hi⟩ <;> simp [ha, hb] at h12 ⊢
    · rintro rfl i j k
      rw [hmemZ, hmemZ]
      by_cases hi : i ∈ R
      · simp only [hi, exists_true_left]
        by_cases hj : (i, j) ∈ S <;> by_cases hk : (i, k) ∈ S <;> simp [hj, hk]
      · simp [hi]
  have hsubLR : ∀ a : R → Bool, mkL a ⊆ S ∧ Disjoint (mkR a) S := by
    intro a
    refine ⟨Finset.filter_subset _ _, Finset.disjoint_left.2 ?_⟩
    intro p hp
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hp).1).2
  by_cases hur : u < r
  ·
    have hcard : Fintype.card (R → Bool) = 2 ^ u := by simp [Fintype.card_fun, Fintype.card_coe, u, R]
    let e : Fin (2 ^ u) ≃ (R → Bool) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨2 ^ u, fun i => mkL (e i), fun i => mkR (e i), by omega, fun _ => le_rfl,
      fun i => hsubLR (e i), fun i j => ?_⟩
    constructor
    · rintro (hrc | hcc)
      · exact e.injective ((hrow_iff _ _).1 hrc)
      ·
        have hex0 : ∃ i0 : Fin r, i0 ∉ R := by
          by_contra hno
          have hRall : R = Finset.univ := by ext x; simp; by_contra hx; exact hno ⟨x, hx⟩
          have : u = r := by change R.card = r; rw [hRall]; simp
          omega
        rcases hex0 with ⟨i0, hi0⟩
        have hfalse : ∀ p : Grid r c, p ∉ mkL (e i) ∪ mkR (e j) := by
          rintro ⟨x, y⟩ hxy
          have h0 := (hcc y i0 x).2 hxy
          rw [hmemZ] at h0
          exact hi0 h0.1
        have haeq : e i = e j := by
          funext ⟨x, hx⟩
          have his := (Finset.mem_filter.1 hx).2
          rcases his with ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
          have h1 := hfalse (x, j1)
          have h2 := hfalse (x, j2)
          rw [hmemZ] at h1 h2
          have ha : e i ⟨x, hx⟩ = false := by
            cases hval : e i ⟨x, hx⟩
            · rfl
            · exact (h1 ⟨hx, Or.inl ⟨hj1, hval⟩⟩).elim
          have hb : e j ⟨x, hx⟩ = false := by
            cases hval : e j ⟨x, hx⟩
            · rfl
            · exact (h2 ⟨hx, Or.inr ⟨hj2, hval⟩⟩).elim
          rw [ha, hb]
        exact e.injective haeq
    · rintro rfl
      exact Or.inl ((hrow_iff _ _).2 rfl)
  ·
    have hallR : ∀ i : Fin r, i ∈ R := by
      have huR : R.card = u := rfl
      have hReq := Finset.eq_of_subset_of_card_le (Finset.subset_univ R) (by simp; omega)
      intro i; rw [hReq]; exact Finset.mem_univ i
    let r0 : R := ⟨⟨0, by omega⟩, hallR ⟨0, by omega⟩⟩

    have hcol_flip : ∀ (a b : R → Bool), a ≠ b → colConst (mkL a ∪ mkR b) →
        ∀ x : R, b x = !(a x) := by
      intro a b hne hcc x
      have hex : ∃ y : R, a y ≠ b y := by
        by_contra hno; apply hne; funext y; by_contra hy; exact hno ⟨y, hy⟩
      rcases hex with ⟨⟨y, hy⟩, hyne⟩
      rcases (Finset.mem_filter.1 hy).2 with ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
      have h1 := hcc j1 x.1 y
      have h2 := hcc j2 x.1 y
      rw [hmemZ, hmemZ] at h1 h2
      simp only [x.2, hy, hj1, hj2, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or, exists_true_left] at h1 h2
      by_cases hx1 : (x.1, j1) ∈ S <;> by_cases hx2 : (x.1, j2) ∈ S
      · simp [hx1] at h1; simp [hx2] at h2
        cases ha : a x <;> cases hb : a ⟨y, hy⟩ <;> cases hc : b ⟨y, hy⟩ <;> simp_all
      · simp [hx1] at h1; simp [hx2] at h2
        cases ha : a x <;> cases hb : b x <;> cases hc : a ⟨y, hy⟩ <;> cases hd : b ⟨y, hy⟩ <;> simp_all
      · simp [hx1] at h1; simp [hx2] at h2
        cases ha : a x <;> cases hb : b x <;> cases hc : a ⟨y, hy⟩ <;> cases hd : b ⟨y, hy⟩ <;> simp_all
      · simp [hx1] at h1; simp [hx2] at h2
        cases ha : b x <;> cases hb : a ⟨y, hy⟩ <;> cases hc : b ⟨y, hy⟩ <;> simp_all
    have hcol_uniq : ∀ (a1 a2 : R → Bool),
        colConst (mkL a1 ∪ mkR (fun x => !(a1 x))) →
        colConst (mkL a2 ∪ mkR (fun x => !(a2 x))) →
        a1 r0 = a2 r0 → a1 = a2 := by
      intro a1 a2 hc1 hc2 hr0
      funext x
      rcases (Finset.mem_filter.1 x.2).2 with ⟨⟨j, hj⟩, _⟩
      have h1 := hc1 j x.1 r0.1
      have h2 := hc2 j x.1 r0.1
      rw [hmemZ a1 (fun y => !(a1 y)), hmemZ a1 (fun y => !(a1 y))] at h1
      rw [hmemZ a2 (fun y => !(a2 y)), hmemZ a2 (fun y => !(a2 y))] at h2
      simp only [x.2, r0.2, hj, not_true_eq_false, true_and, false_and, or_false, exists_true_left] at h1 h2
      by_cases h0S : (r0.1, j) ∈ S
      · simp [h0S] at h1 h2
        cases ha1 : a1 x <;> cases ha2 : a2 x <;> cases hb : a1 r0 <;> simp_all
      · simp [h0S] at h1 h2
        cases ha1 : a1 x <;> cases ha2 : a2 x <;> cases hb : a1 r0 <;> simp_all

    let bad : Finset (R → Bool) := Finset.univ.filter (fun a => a r0 = true ∧ colConst (mkL a ∪ mkR (fun x => !(a x))))
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.2 ?_
      intro a1 ha1 a2 ha2
      obtain ⟨_, h1t, h1c⟩ := Finset.mem_filter.1 ha1
      obtain ⟨_, h2t, h2c⟩ := Finset.mem_filter.1 ha2
      exact hcol_uniq a1 a2 h1c h2c (h1t.trans h2t.symm)
    let good : Finset (R → Bool) := Finset.univ \ bad
    have hgood_card : 2 ^ u ≤ good.card + 1 := by
      have hcardU : (Finset.univ : Finset (R → Bool)).card = 2 ^ u := by
        simp [Fintype.card_fun, Fintype.card_coe, u, R]
      have hsub : bad ⊆ Finset.univ := Finset.subset_univ _
      have hsdiff : (Finset.univ \ bad).card = (Finset.univ : Finset (R → Bool)).card - bad.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
      dsimp [good]
      omega
    let e : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (Fintype.card_coe good)).symm
    refine ⟨good.card, fun i => mkL (e i).1, fun i => mkR (e i).1, hgood_card, fun h => (hur h).elim,
      fun i => hsubLR (e i).1, fun i j => ?_⟩
    constructor
    · rintro (hrc | hcc)
      · exact e.injective (Subtype.ext ((hrow_iff _ _).1 hrc))
      · by_contra hij
        have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
        have hflip := hcol_flip _ _ hne hcc
        have hbeq : (e j).1 = fun x => !((e i).1 x) := funext hflip
        have hcc' : colConst (mkL (e i).1 ∪ mkR (fun x => !((e i).1 x))) := by rwa [← hbeq]

        have hflip2 : ∀ x, (e i).1 x = !((e j).1 x) := by intro x; rw [hflip x, Bool.not_not]
        have hcc2 : colConst (mkL (e j).1 ∪ mkR (fun x => !((e j).1 x))) := by
          intro col row1 row2
          have hc := hcc col row1 row2
          dsimp only at hc
          rw [hmemZ (e i).1 (e j).1, hmemZ (e i).1 (e j).1] at hc
          rw [hmemZ (e j).1 (fun x => !((e j).1 x)), hmemZ (e j).1 (fun x => !((e j).1 x))]
          simp only [hallR row1, hallR row2, exists_true_left] at hc ⊢
          by_cases h1S : (row1, col) ∈ S <;> by_cases h2S : (row2, col) ∈ S <;>
            simp only [h1S, h2S, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or, hflip] at hc ⊢ <;>
            cases ha1 : (e i).1 ⟨row1, hallR row1⟩ <;> cases ha2 : (e i).1 ⟨row2, hallR row2⟩ <;>
            simp only [ha1, ha2, Bool.not_true, Bool.not_false, Bool.false_eq_true, true_iff, false_iff, iff_true, iff_false] at hc ⊢ <;>
            tauto
        cases h0v : (e i).1 r0
        ·
          have hjbad : (e j).1 ∈ bad := by
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hflip r0, h0v]; rfl, hcc2⟩
          exact (Finset.mem_sdiff.1 (e j).2).2 hjbad
        ·
          have hibad : (e i).1 ∈ bad := by
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h0v, hcc'⟩
          exact (Finset.mem_sdiff.1 (e i).2).2 hibad
    · rintro rfl
      exact Or.inl ((hrow_iff _ _).2 rfl)

def swapGrid {r c : Nat} : Grid r c ≃ Grid c r := Equiv.prodComm (Fin r) (Fin c)

lemma build_cols {r c : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (S : Finset (Grid r c)) :
    let v := (splitCols S).card
    ∃ (k : Nat) (left right : Fin k → Finset (Grid r c)),
      2 ^ v ≤ k + 1 ∧ (v < c → 2 ^ v ≤ k) ∧
      (∀ i, left i ⊆ S ∧ Disjoint (right i) S) ∧
      ∀ i j, ok (left i ∪ right j) ↔ i = j := by
  classical
  intro v
  let S' : Finset (Grid c r) := S.map swapGrid.toEmbedding
  have hv_eq : (splitRows S').card = v := by
    congr 1
    ext j
    simp only [splitRows, splitCols, S', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding, swapGrid, Equiv.prodComm_apply, Prod.exists, Prod.swap]
    constructor
    · rintro ⟨⟨i, a, b, hab, heq⟩, ⟨i', hi'⟩⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨a, hab⟩, ⟨i', fun h => hi' ⟨i', b, h, rfl⟩⟩⟩
    · rintro ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
      exact ⟨⟨i, i, j, hi, rfl⟩, ⟨i', fun ⟨a, b, hab, heq⟩ => by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hi' hab⟩⟩
  obtain ⟨k, L', R', hk1, hk2, hsub', hok'⟩ := build_rows hc hr S'
  rw [hv_eq] at hk1 hk2
  let unmap : Finset (Grid c r) → Finset (Grid r c) := fun A => A.map swapGrid.symm.toEmbedding
  refine ⟨k, fun i => unmap (L' i), fun i => unmap (R' i), hk1, hk2, ?_, ?_⟩
  · intro i
    obtain ⟨hL, hR⟩ := hsub' i
    constructor
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨p0, hp0, hqp0⟩ := Finset.mem_map.1 (hL hq)
      have : swapGrid.symm q = p0 := by rw [← hqp0]; simp
      simpa [this] using hp0
    · refine Finset.disjoint_left.2 fun p hp hpS => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      have hqS' : q ∈ S' := by
        refine Finset.mem_map.2 ⟨swapGrid.symm q, hpS, by simp⟩
      exact Finset.disjoint_left.1 hR hq hqS'
  · intro i j
    have hiff : ok (unmap (L' i) ∪ unmap (R' j)) ↔ ok (L' i ∪ R' j) := by
      have hmem : ∀ (a : Fin r) (b : Fin c), (a, b) ∈ unmap (L' i) ∪ unmap (R' j) ↔ (b, a) ∈ L' i ∪ R' j := by
        intro a b
        simp only [unmap, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, swapGrid,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.exists, Prod.swap]
        constructor
        · rintro (⟨x, y, h, h1⟩ | ⟨x, y, h, h1⟩) <;> rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ⟨b, a, h, rfl⟩
          · exact Or.inr ⟨b, a, h, rfl⟩
      constructor
      · rintro (hrc | hcc)
        · exact Or.inr (fun i0 j0 k0 => by rw [← hmem, ← hmem]; exact hrc i0 j0 k0)
        · exact Or.inl (fun i0 j0 k0 => by rw [← hmem, ← hmem]; exact hcc i0 j0 k0)
      · rintro (hrc | hcc)
        · exact Or.inr (fun i0 j0 k0 => by rw [hmem, hmem]; exact hrc i0 j0 k0)
        · exact Or.inl (fun i0 j0 k0 => by rw [hmem, hmem]; exact hcc i0 j0 k0)
    rw [hiff]
    exact hok' i j

theorem main :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r c : Nat, 2 ≤ r → 2 ≤ c →
    let V := Fin r × Fin c
    let ok := fun Z : Finset V =>
      (∀ i j k, ((i,j) ∈ Z ↔ (i,k) ∈ Z)) ∨
      (∀ i j k, ((j,i) ∈ Z ↔ (k,i) ∈ Z))
    let rows := fun S : Finset V =>
      ((Finset.univ : Finset (Fin r)).filter (fun i =>
        (∃ j, (i,j) ∈ S) ∧ ∃ j : Fin c, (i,j) ∉ S)).card
    let cols := fun S : Finset V =>
      ((Finset.univ : Finset (Fin c)).filter (fun j =>
        (∃ i, (i,j) ∈ S) ∧ ∃ i : Fin r, (i,j) ∉ S)).card
    ∀ S : Finset V,
      let u := rows S
      let v := cols S
      let d := max u v
      let profiles := S.powerset.image (fun X =>
        (Finset.univ \ S : Finset V).powerset.filter (fun Y => ok (X ∪ Y)))
      profiles.card ≤ 1+2^u+2^v+2^d ∧
      ∃ (k : Nat) (left right : Fin k → Finset V),
        2^d ≤ k+1 ∧ (u = d → u < r → 2^d ≤ k) ∧
        (v = d → v < c → 2^d ≤ k) ∧
        (∀ i, left i ⊆ S ∧ Disjoint (right i) S) ∧
        ∀ i j, ok (left i ∪ right j) ↔ i = j := by
  intro r c hr hc V ok rows cols S u' v' d' profiles
  have hrows : rows S = (splitRows S).card := by
    dsimp only [rows]; congr 1; ext i; simp [splitRows]
  have hcols : cols S = (splitCols S).card := by
    dsimp only [cols]; congr 1; ext j; simp [splitCols]
  have hprof : profiles = S.powerset.image (prof S) := by
    have hmf : ∀ {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α},
        a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := fun {_ _ d _ _} => @Finset.mem_filter _ _ d _ _
    have hms : ∀ {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α},
        a ∈ @SDiff.sdiff (Finset α) (@Finset.instSDiff α d) s t ↔ a ∈ s ∧ a ∉ t :=
      fun {_ d _ _ _} => @Finset.mem_sdiff _ d _ _ _
    have hmu : ∀ {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α},
        letI := d; a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
      fun {_ d _ _ _} => @Finset.mem_union _ d _ _ _
    ext P
    simp only [profiles, Finset.mem_image]
    refine exists_congr fun X => and_congr_right fun _ => ?_
    constructor <;> rintro rfl <;> ext Y
    · unfold prof; rw [hmf, hmf]
      simp only [Finset.mem_powerset, Finset.subset_iff, hms, Finset.mem_univ, true_and,
        ok, L_lib_2829_aux.ok, rowConst, colConst, hmu]
    · unfold prof; rw [hmf, hmf]
      simp only [Finset.mem_powerset, Finset.subset_iff, hms, Finset.mem_univ, true_and,
        ok, L_lib_2829_aux.ok, rowConst, colConst, hmu]
  have hu' : u' = (splitRows S).card := hrows
  have hv' : v' = (splitCols S).card := hcols
  have hd' : d' = max (splitRows S).card (splitCols S).card := by
    dsimp only [d']; rw [hu', hv']
  rw [hprof, hu', hv', hd']
  refine ⟨partA hr hc S, ?_⟩
  let u := (splitRows S).card
  let v := (splitCols S).card
  let d := max u v
  by_cases hvc : v = d ∧ v < c
  · obtain ⟨k, L, R, hk1, hk2, hsub, hok⟩ := build_cols hr hc S
    refine ⟨k, L, R, ?_, ?_, ?_, hsub, fun i j => by simpa [ok, L_lib_2829_aux.ok, rowConst, colConst] using hok i j⟩
    · show 2 ^ d ≤ k + 1; rw [← hvc.1]; exact hk1
    · intro _ _; show 2 ^ d ≤ k; rw [← hvc.1]; exact hk2 hvc.2
    · intro _ _; show 2 ^ d ≤ k; rw [← hvc.1]; exact hk2 hvc.2
  · by_cases hud : u = d
    · obtain ⟨k, L, R, hk1, hk2, hsub, hok⟩ := build_rows hr hc S
      refine ⟨k, L, R, ?_, ?_, ?_, hsub, fun i j => by simpa [ok, L_lib_2829_aux.ok, rowConst, colConst] using hok i j⟩
      · show 2 ^ d ≤ k + 1; rw [← hud]; exact hk1
      · intro _ hur; show 2 ^ d ≤ k; rw [← hud]; exact hk2 hur
      · intro hvd hlt; exact (hvc ⟨hvd, hlt⟩).elim
    · have hvd : v = d := by dsimp [d]; omega
      obtain ⟨k, L, R, hk1, hk2, hsub, hok⟩ := build_cols hr hc S
      refine ⟨k, L, R, ?_, ?_, ?_, hsub, fun i j => by simpa [ok, L_lib_2829_aux.ok, rowConst, colConst] using hok i j⟩
      · show 2 ^ d ≤ k + 1; rw [← hvd]; exact hk1
      · intro h _; exact (hud h).elim
      · intro _ hlt; show 2 ^ d ≤ k; rw [← hvd]; exact hk2 hlt

end PEqualNP.Outside.L_lib_2829_aux

theorem PEqualNP.Outside.L_lib_2829 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r c : Nat, 2 ≤ r → 2 ≤ c →
    let V := Fin r × Fin c
    let ok := fun Z : Finset V =>
      (∀ i j k, ((i,j) ∈ Z ↔ (i,k) ∈ Z)) ∨
      (∀ i j k, ((j,i) ∈ Z ↔ (k,i) ∈ Z))
    let rows := fun S : Finset V =>
      ((Finset.univ : Finset (Fin r)).filter (fun i =>
        (∃ j, (i,j) ∈ S) ∧ ∃ j : Fin c, (i,j) ∉ S)).card
    let cols := fun S : Finset V =>
      ((Finset.univ : Finset (Fin c)).filter (fun j =>
        (∃ i, (i,j) ∈ S) ∧ ∃ i : Fin r, (i,j) ∉ S)).card
    ∀ S : Finset V,
      let u := rows S
      let v := cols S
      let d := max u v
      let profiles := S.powerset.image (fun X =>
        (Finset.univ \ S : Finset V).powerset.filter (fun Y => ok (X ∪ Y)))
      profiles.card ≤ 1+2^u+2^v+2^d ∧
      ∃ (k : Nat) (left right : Fin k → Finset V),
        2^d ≤ k+1 ∧ (u = d → u < r → 2^d ≤ k) ∧
        (v = d → v < c → 2^d ≤ k) ∧
        (∀ i, left i ⊆ S ∧ Disjoint (right i) S) ∧
        ∀ i j, ok (left i ∪ right j) ↔ i = j :=
  PEqualNP.Outside.L_lib_2829_aux.main
