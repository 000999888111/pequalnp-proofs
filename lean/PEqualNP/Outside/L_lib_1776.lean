import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1776

abbrev wHole {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (tri : Bool → Finset α → Finset α) (x : Finset α) : Prop :=
  x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E, x = tri false e ∨ x = tri true e ∨ x = tri false e ∪ tri true e

abbrev wOK {α : Type*} (A B x y : Finset α) : Prop := ∃ j ∈ A, j ∈ B ∧ (j ∈ x ↔ j ∉ y)

abbrev wH3 {α : Type*} (E : Finset (Finset α)) (tri : Bool → Finset α → Finset α) : Prop :=
  ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
    ∀ f : Finset α, f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e

def wMk {α : Type*} [Fintype α] [DecidableEq α] (tri : Bool → Finset α → Finset α)
    (U P : Finset (Finset α)) (x : Finset α) : Finset α :=
  if x ∈ U then Finset.univ \ ((tri false x ∪ tri true x) \ x)
  else if x ∈ P then Finset.univ \ x else Finset.univ

theorem wMk_U {α : Type*} [Fintype α] {dα : DecidableEq α} {tri : Bool → Finset α → Finset α}
    {U P : Finset (Finset α)} {x : Finset α} (h : x ∈ U) :
    wMk tri U P x = Finset.univ \ ((tri false x ∪ tri true x) \ x) := by
  unfold wMk
  exact ite_eq_left h

theorem wMk_P {α : Type*} [Fintype α] {dα : DecidableEq α} {tri : Bool → Finset α → Finset α}
    {U P : Finset (Finset α)} {x : Finset α} (h : x ∉ U) (h' : x ∈ P) :
    wMk tri U P x = Finset.univ \ x := by
  unfold wMk
  rw [ite_eq_right h, ite_eq_left h']

theorem wMk_o {α : Type*} [Fintype α] {dα : DecidableEq α} {tri : Bool → Finset α → Finset α}
    {U P : Finset (Finset α)} {x : Finset α} (h : x ∉ U) (h' : x ∉ P) :
    wMk tri U P x = Finset.univ := by
  unfold wMk
  rw [ite_eq_right h, ite_eq_right h']

theorem wSymm {α : Type*} {A B x y : Finset α} (h : wOK A B x y) : wOK B A y x := by
  obtain ⟨j, hA, hB, hj⟩ := h
  exact ⟨j, hB, hA, by tauto⟩

theorem wUniv {α : Type*} [Fintype α] {x y : Finset α} (h : x ≠ y) :
    wOK Finset.univ Finset.univ x y := by
  by_contra hc
  apply h
  ext j
  by_contra hj
  exact hc ⟨j, Finset.mem_univ _, Finset.mem_univ _, by tauto⟩

theorem wMemUp {α : Type*} [Fintype α] {dα : DecidableEq α} {T x : Finset α} {j : α} :
    j ∈ Finset.univ \ (T \ x) ↔ (j ∈ T → j ∈ x) := by
  simp

theorem wMemS {α : Type*} {dα : DecidableEq α} {tri : Bool → Finset α → Finset α}
    {e : Finset α} {j : α} (b : Bool) (h : j ∈ tri b e) : j ∈ tri false e ∪ tri true e := by
  cases b
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

theorem wBetween {α : Type*} {s z t : Finset α} (h1 : s ⊆ z) (h2 : z ⊆ t)
    (h3 : t.card = s.card + 1) : z = s ∨ z = t := by
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rcases (by omega : z.card ≤ s.card ∨ t.card ≤ z.card) with h | h
  · exact Or.inl (Finset.eq_of_subset_of_card_le h1 h).symm
  · exact Or.inr (Finset.eq_of_subset_of_card_le h2 h)

theorem wNhEdge {α : Type*} {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    {e : Finset α} (he : e ∈ E) : ¬ wHole E tri e := by
  have hc := h2 e he
  rintro (h | h | ⟨e', he', h | h | h⟩)
  · rw [h, Finset.card_empty] at hc
    omega
  · omega
  · have c := (h3 false e' he').1
    rw [← h] at c
    omega
  · have c := (h3 true e' he').1
    rw [← h] at c
    omega
  · have c : (tri false e').card ≤ (tri false e' ∪ tri true e').card :=
      Finset.card_le_card Finset.subset_union_left
    rw [← h, (h3 false e' he').1] at c
    omega

theorem wNhIns {α : Type*} {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    {e : Finset α} (he : e ∈ E) {j : α} (hj : j ∉ tri false e ∪ tri true e) :
    ¬ wHole E tri (insert j e) := by
  have hje : j ∉ e := fun h => hj (Finset.mem_union_left _ ((h3 false e he).2.1 h))
  have hc : (insert j e).card = 3 := by
    rw [Finset.card_insert_of_notMem hje]
    have := h2 e he
    omega
  have key : ∀ e' ∈ E, ∀ b, insert j e ≠ tri b e' := by
    intro e' he' b h
    have h5 : e ⊆ tri b e' := by
      rw [← h]
      exact Finset.subset_insert j e
    have h6 : tri b e = tri b e' := ((h3 b e' he').2.2 e (h2 e he) h5).2
    apply hj
    apply wMemS b
    rw [h6, ← h]
    exact Finset.mem_insert_self j e
  rintro (h | h | ⟨e', he', h | h | h⟩)
  · exact Finset.insert_ne_empty j e h
  · omega
  · exact key e' he' false h
  · exact key e' he' true h
  · apply key e' he' false
    have hsub : tri false e' ⊆ insert j e := by
      rw [h]
      exact Finset.subset_union_left
    have c3 := (h3 false e' he').1
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem wCardUp {α : Type*} {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    (h4 : ∀ e ∈ E, tri false e ≠ tri true e) {e : Finset α} (he : e ∈ E) :
    ((tri false e ∪ tri true e) \ e).card = 2 := by
  obtain ⟨c0, s0, -⟩ := h3 false e he
  obtain ⟨c1, s1, -⟩ := h3 true e he
  have he2 := h2 e he
  have d0 : (tri false e \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset s0]
    omega
  have d1 : (tri true e \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset s1]
    omega
  have hd : Disjoint (tri false e \ e) (tri true e \ e) := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    apply h4 e he
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 d0
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 d1
    have hsd : tri false e \ e = tri true e \ e := by
      rw [ha] at ht0 ⊢
      rw [hc] at ht1 ⊢
      rw [Finset.mem_singleton] at ht0 ht1
      rw [← ht0, ← ht1]
    rw [← Finset.union_sdiff_of_subset s0, ← Finset.union_sdiff_of_subset s1, hsd]
  rw [Finset.union_sdiff_distrib, Finset.card_union_of_disjoint hd, d0, d1]

theorem wOkDown {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) {x y B : Finset α}
    (hx : x ∈ E) (hy : ¬ wHole E tri y) (hxy : y ≠ x) (hB : ∀ j ∈ y, j ∈ B) :
    wOK (Finset.univ \ x) B x y := by
  have hx2 := h2 x hx
  have hns : ¬ y ⊆ x := by
    intro hs
    have hc := Finset.card_le_card hs
    apply hy
    rcases (by omega : y.card = 0 ∨ y.card = 1 ∨ y.card = 2) with h | h | h
    · exact Or.inl (Finset.card_eq_zero.1 h)
    · exact Or.inr (Or.inl h)
    · exact absurd (Finset.eq_of_subset_of_card_le hs (by omega)) hxy
  obtain ⟨j, hjy, hjx⟩ := Finset.not_subset.1 hns
  exact ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjx⟩, hB j hjy, iff_of_false hjx (not_not.2 hjy)⟩

theorem wOkUp {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    {x y : Finset α} (hx : x ∈ E) (hy : ¬ wHole E tri y) (hxy : y ≠ x) :
    wOK (Finset.univ \ ((tri false x ∪ tri true x) \ x)) Finset.univ x y := by
  obtain ⟨c0, s0, -⟩ := h3 false x hx
  obtain ⟨c1, s1, -⟩ := h3 true x hx
  have hx2 := h2 x hx
  by_cases hs1 : x ⊆ y
  · by_cases hs2 : y ⊆ tri false x ∪ tri true x
    · exfalso
      have b0 : y ∩ tri false x = x ∨ y ∩ tri false x = tri false x :=
        wBetween (Finset.subset_inter hs1 s0) Finset.inter_subset_right (by omega)
      have b1 : y ∩ tri true x = x ∨ y ∩ tri true x = tri true x :=
        wBetween (Finset.subset_inter hs1 s1) Finset.inter_subset_right (by omega)
      have hyu : y = y ∩ tri false x ∪ y ∩ tri true x := by
        rw [← Finset.inter_union_distrib_left]
        exact (Finset.inter_eq_left.2 hs2).symm
      apply hy
      refine Or.inr (Or.inr ⟨x, hx, ?_⟩)
      rcases b0 with b0 | b0 <;> rcases b1 with b1 | b1 <;> rw [b0, b1] at hyu
      · exact absurd (hyu.trans (Finset.union_self _)) hxy
      · exact Or.inr (Or.inl (hyu.trans (Finset.union_eq_right.2 s1)))
      · exact Or.inl (hyu.trans (Finset.union_eq_left.2 s0))
      · exact Or.inr (Or.inr hyu)
    · obtain ⟨j, hjy, hjS⟩ := Finset.not_subset.1 hs2
      have hjx : j ∉ x := fun h => hjS (Finset.mem_union_left _ (s0 h))
      exact ⟨j, wMemUp.2 (fun h => absurd h hjS), Finset.mem_univ j,
        iff_of_false hjx (not_not.2 hjy)⟩
  · obtain ⟨j, hjx, hjy⟩ := Finset.not_subset.1 hs1
    exact ⟨j, wMemUp.2 (fun _ => hjx), Finset.mem_univ j, iff_of_true hjx hjy⟩

theorem wOkUpUp {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    {x y : Finset α} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y)
    (hU : ∀ b, tri b x = tri b y → x = y) :
    wOK (Finset.univ \ ((tri false x ∪ tri true x) \ x))
      (Finset.univ \ ((tri false y ∪ tri true y) \ y)) x y := by
  by_contra hno
  have hxS : x ⊆ tri false y ∪ tri true y := by
    intro r hr
    by_contra hrS
    have hry : r ∉ y := fun h => hrS (Finset.mem_union_left _ ((h3 false y hy).2.1 h))
    exact hno ⟨r, wMemUp.2 (fun _ => hr), wMemUp.2 (fun h => absurd h hrS), iff_of_true hr hry⟩
  have hyS : y ⊆ tri false x ∪ tri true x := by
    intro p hp
    by_contra hpS
    have hpx : p ∉ x := fun h => hpS (Finset.mem_union_left _ ((h3 false x hx).2.1 h))
    exact hno ⟨p, wMemUp.2 (fun h => absurd h hpS), wMemUp.2 (fun _ => hp),
      iff_of_false hpx (not_not.2 hp)⟩
  have hsub : x ∪ y ⊆ (tri false x ∩ tri false y) ∪ (tri true x ∩ tri true y) := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · rcases Finset.mem_union.1 (hxS ht) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨(h3 false x hx).2.1 ht, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨(h3 true x hx).2.1 ht, h⟩)
    · rcases Finset.mem_union.1 (hyS ht) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h, (h3 false y hy).2.1 ht⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, (h3 true y hy).2.1 ht⟩)
  have hx2 := h2 x hx
  have hy2 := h2 y hy
  have hc3 : 3 ≤ (x ∪ y).card := by
    by_contra hlt
    have hxu : x = x ∪ y :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hyx : y ⊆ x := Finset.union_eq_left.1 hxu.symm
    exact hxy (Finset.eq_of_subset_of_card_le hyx (by omega)).symm
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hb : ∃ b, 2 ≤ (tri b x ∩ tri b y).card := by
    by_cases h : 2 ≤ (tri false x ∩ tri false y).card
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      show 2 ≤ (tri true x ∩ tri true y).card
      omega
  obtain ⟨b, hb⟩ := hb
  obtain ⟨f, hf, hfc⟩ := Finset.exists_subset_card_eq hb
  have q1 := ((h3 b x hx).2.2 f hfc (hf.trans Finset.inter_subset_left)).2
  have q2 := ((h3 b y hy).2.2 f hfc (hf.trans Finset.inter_subset_right)).2
  exact hxy (hU b (q1.symm.trans q2))

theorem wDich {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    (h4 : ∀ e ∈ E, tri false e ≠ tri true e) (k : ℕ) (hk : Fintype.card α = k)
    (m : Finset α → Finset α)
    (hfit : ∀ x y : Finset α, ¬ wHole E tri x → ¬ wHole E tri y → x ≠ y →
      ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y))
    {e : Finset α} (he : e ∈ E) (hme : (m e).card + 2 ≤ k) :
    (∀ i ∈ e, i ∉ m e) ∨ (∀ j ∈ tri false e ∪ tri true e, j ∉ e → j ∉ m e) := by
  have st1 : ∀ j, j ∉ tri false e ∪ tri true e → j ∈ m e := by
    intro j hj
    have hje : j ∉ e := fun h => hj (Finset.mem_union_left _ ((h3 false e he).2.1 h))
    have hne : e ≠ insert j e := by
      intro h
      apply hje
      rw [h]
      exact Finset.mem_insert_self j e
    obtain ⟨j', hj'1, -, hj'3⟩ :=
      hfit e (insert j e) (wNhEdge h2 h3 he) (wNhIns h2 h3 he hj) hne
    have hjj : j' = j := by
      by_contra hne'
      rw [Finset.mem_insert] at hj'3
      tauto
    rw [← hjj]
    exact hj'1
  have st3 : ∀ i ∈ e, ∀ j ∈ tri false e ∪ tri true e, j ∉ e → i ∈ m e ∨ j ∈ m e := by
    intro i hi j hj hje
    obtain ⟨b, hjb⟩ : ∃ b, j ∈ tri b e := by
      rcases Finset.mem_union.1 hj with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hy1 : insert j (e.erase i) ⊆ tri b e :=
      Finset.insert_subset hjb ((Finset.erase_subset i e).trans (h3 b e he).2.1)
    have hy2 : (insert j (e.erase i)).card = 2 := by
      rw [Finset.card_insert_of_notMem (fun h => hje (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hi]
      have := h2 e he
      omega
    have hyE := ((h3 b e he).2.2 _ hy2 hy1).1
    have hne : e ≠ insert j (e.erase i) := by
      intro h
      apply hje
      rw [h]
      exact Finset.mem_insert_self j _
    obtain ⟨j', hj'1, -, hj'3⟩ := hfit e _ (wNhEdge h2 h3 he) (wNhEdge h2 h3 hyE) hne
    by_cases q1 : j' = i
    · left
      rw [← q1]
      exact hj'1
    · by_cases q2 : j' = j
      · right
        rw [← q2]
        exact hj'1
      · exfalso
        rw [Finset.mem_insert, Finset.mem_erase] at hj'3
        tauto
  have hO : 2 ≤ ((tri false e ∪ tri true e) \ m e).card := by
    have hu : (Finset.univ : Finset α) ⊆ m e ∪ ((tri false e ∪ tri true e) \ m e) := by
      intro t _
      by_cases ht : t ∈ m e
      · exact Finset.mem_union_left _ ht
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, ht⟩)
        by_contra h
        exact ht (st1 t h)
    have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, hk] at hc
    omega
  have hSe : ((tri false e ∪ tri true e) \ e).card = 2 := wCardUp h2 h3 h4 he
  have he2 := h2 e he
  by_cases hex : ∃ i ∈ e, i ∉ m e
  · left
    obtain ⟨i, hi, him⟩ := hex
    have hsub : (tri false e ∪ tri true e) \ m e ⊆ e := by
      intro t ht
      rw [Finset.mem_sdiff] at ht
      by_contra hte
      rcases st3 i hi t ht.1 hte with h | h
      · exact him h
      · exact ht.2 h
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i' hi'
    rw [← heq] at hi'
    exact (Finset.mem_sdiff.1 hi').2
  · right
    have hall : ∀ i ∈ e, i ∈ m e := by
      intro i hi
      by_contra h
      exact hex ⟨i, hi, h⟩
    have hsub : (tri false e ∪ tri true e) \ m e ⊆ (tri false e ∪ tri true e) \ e := by
      intro t ht
      rw [Finset.mem_sdiff] at ht ⊢
      exact ⟨ht.1, fun h => ht.2 (hall t h)⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro j hj hje
    have hj2 : j ∈ (tri false e ∪ tri true e) \ m e := by
      rw [heq]
      exact Finset.mem_sdiff.2 ⟨hj, hje⟩
    exact (Finset.mem_sdiff.1 hj2).2

theorem wFwd {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    (h4 : ∀ e ∈ E, tri false e ≠ tri true e) (k : ℕ) (hk : Fintype.card α = k)
    (P : Finset (Finset α)) (hP : P ⊆ E) (m : Finset α → Finset α)
    (hfit : ∀ x y : Finset α, ¬ wHole E tri x → ¬ wHole E tri y → x ≠ y →
      ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y))
    (hm : ∀ e ∈ P, (m e).card + 2 ≤ k) :
    ∃ U : Finset (Finset α), U ⊆ P ∧ (∀ a ∈ P, a ∉ U → ∀ b ∈ P, b ∉ U → a = b) ∧
      ∀ b e, e ∈ U → ∀ f ∈ U, tri b e = tri b f → e = f := by
  classical
  refine ⟨P.filter (fun e => ∀ j ∈ tri false e ∪ tri true e, j ∉ e → j ∉ m e),
    Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha haU b hb hbU
    have da : ∀ i ∈ a, i ∉ m a := by
      rcases wDich h2 h3 h4 k hk m hfit (hP ha) (hm a ha) with h | h
      · exact h
      · exact absurd (Finset.mem_filter.2 ⟨ha, h⟩) haU
    have db : ∀ i ∈ b, i ∉ m b := by
      rcases wDich h2 h3 h4 k hk m hfit (hP hb) (hm b hb) with h | h
      · exact h
      · exact absurd (Finset.mem_filter.2 ⟨hb, h⟩) hbU
    by_contra hab
    obtain ⟨j, hj1, hj2, hj3⟩ := hfit a b (wNhEdge h2 h3 (hP ha)) (wNhEdge h2 h3 (hP hb)) hab
    by_cases hja : j ∈ a
    · exact da j hja hj1
    · exact db j (by tauto) hj2
  · intro b e he f hf hef
    rw [Finset.mem_filter] at he hf
    by_contra hne
    obtain ⟨j, hj1, hj2, hj3⟩ :=
      hfit e f (wNhEdge h2 h3 (hP he.1)) (wNhEdge h2 h3 (hP hf.1)) hne
    by_cases hje : j ∈ e
    · have hjf : j ∉ f := hj3.1 hje
      have hjt : j ∈ tri b f := by
        rw [← hef]
        exact (h3 b e (hP he.1)).2.1 hje
      exact hf.2 j (wMemS b hjt) hjf hj2
    · have hjf : j ∈ f := by tauto
      have hjt : j ∈ tri b e := by
        rw [hef]
        exact (h3 b f (hP hf.1)).2.1 hjf
      exact he.2 j (wMemS b hjt) hje hj1

theorem wBwd {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    (h4 : ∀ e ∈ E, tri false e ≠ tri true e) (k : ℕ) (hk : Fintype.card α = k)
    (P : Finset (Finset α)) (hP : P ⊆ E) (U : Finset (Finset α)) (hUP : U ⊆ P)
    (hU1 : ∀ a ∈ P, a ∉ U → ∀ b ∈ P, b ∉ U → a = b)
    (hU2 : ∀ b e, e ∈ U → ∀ f ∈ U, tri b e = tri b f → e = f) :
    ∃ m : Finset α → Finset α, (∀ x y : Finset α, ¬ wHole E tri x → ¬ wHole E tri y →
      x ≠ y → ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y)) ∧ ∀ e ∈ P, (m e).card + 2 ≤ k := by
  refine ⟨wMk tri U P, ?_, ?_⟩
  · intro x y hx hy hxy
    show wOK (wMk tri U P x) (wMk tri U P y) x y
    by_cases hxU : x ∈ U
    · have hxE : x ∈ E := hP (hUP hxU)
      rw [wMk_U hxU]
      by_cases hyU : y ∈ U
      · rw [wMk_U hyU]
        exact wOkUpUp h2 h3 hxE (hP (hUP hyU)) hxy (fun b h => hU2 b x hxU y hyU h)
      · by_cases hyP : y ∈ P
        · rw [wMk_P hyU hyP]
          exact wSymm (wOkDown h2 (hP hyP) hx hxy (fun j hj => wMemUp.2 (fun _ => hj)))
        · rw [wMk_o hyU hyP]
          exact wOkUp h2 h3 hxE hy (Ne.symm hxy)
    · by_cases hxP : x ∈ P
      · have hxE : x ∈ E := hP hxP
        rw [wMk_P hxU hxP]
        by_cases hyU : y ∈ U
        · rw [wMk_U hyU]
          exact wOkDown h2 hxE hy (Ne.symm hxy) (fun j hj => wMemUp.2 (fun _ => hj))
        · by_cases hyP : y ∈ P
          · exact absurd (hU1 x hxP hxU y hyP hyU) hxy
          · rw [wMk_o hyU hyP]
            exact wOkDown h2 hxE hy (Ne.symm hxy) (fun j _ => Finset.mem_univ j)
      · rw [wMk_o hxU hxP]
        by_cases hyU : y ∈ U
        · rw [wMk_U hyU]
          exact wSymm (wOkUp h2 h3 (hP (hUP hyU)) hx hxy)
        · by_cases hyP : y ∈ P
          · rw [wMk_P hyU hyP]
            exact wSymm (wOkDown h2 (hP hyP) hx hxy (fun j _ => Finset.mem_univ j))
          · rw [wMk_o hyU hyP]
            exact wUniv hxy
  · intro e he
    have hu := Finset.card_le_univ e
    have he2 := h2 e (hP he)
    rw [he2, hk] at hu
    by_cases heU : e ∈ U
    · rw [wMk_U heU, Finset.card_univ_sdiff, hk, wCardUp h2 h3 h4 (hP he)]
      omega
    · rw [wMk_P heU he, Finset.card_univ_sdiff, hk, he2]
      omega

theorem wOne {α : Type*} [Fintype α] {dα : DecidableEq α} {E : Finset (Finset α)}
    {tri : Bool → Finset α → Finset α} (h2 : ∀ e ∈ E, e.card = 2) (h3 : wH3 E tri)
    (h4 : ∀ e ∈ E, tri false e ≠ tri true e) (k : ℕ) (hk : Fintype.card α = k) :
    ∃ keep : Bool → Finset α → Finset α, (∀ x y : Finset α, ¬ wHole E tri x →
      ¬ wHole E tri y → x ≠ y → ∃ j ∈ keep false x, j ∈ keep true y ∧ (j ∈ x ↔ j ∉ y)) ∧
      ∀ e ∈ E, ∀ b, (keep b e).card + 2 = k := by
  refine ⟨fun b => cond b (wMk tri E E) (wMk tri ∅ E), ?_, ?_⟩
  · intro x y hx hy hxy
    show wOK (wMk tri ∅ E x) (wMk tri E E y) x y
    by_cases hxE : x ∈ E
    · rw [wMk_P (Finset.notMem_empty x) hxE]
      by_cases hyE : y ∈ E
      · rw [wMk_U hyE]
        exact wOkDown h2 hxE hy (Ne.symm hxy) (fun j hj => wMemUp.2 (fun _ => hj))
      · rw [wMk_o hyE hyE]
        exact wOkDown h2 hxE hy (Ne.symm hxy) (fun j _ => Finset.mem_univ j)
    · rw [wMk_o (Finset.notMem_empty x) hxE]
      by_cases hyE : y ∈ E
      · rw [wMk_U hyE]
        exact wSymm (wOkUp h2 h3 hyE hx hxy)
      · rw [wMk_o hyE hyE]
        exact wUniv hxy
  · intro e he b
    have hu := Finset.card_le_univ e
    have he2 := h2 e he
    rw [he2, hk] at hu
    cases b
    · show (wMk tri ∅ E e).card + 2 = k
      rw [wMk_P (Finset.notMem_empty e) he, Finset.card_univ_sdiff, hk, he2]
      omega
    · show (wMk tri E E e).card + 2 = k
      rw [wMk_U he, Finset.card_univ_sdiff, hk, wCardUp h2 h3 h4 he]
      omega

theorem wSd {β : Type*} {d : DecidableEq β} (P U : Finset β) :
    (P \ U).card ≤ 1 ↔ ∀ a ∈ P, a ∉ U → ∀ b ∈ P, b ∉ U → a = b := by
  rw [Finset.card_le_one]
  constructor
  · intro h a ha haU b hb hbU
    exact h a (Finset.mem_sdiff.2 ⟨ha, haU⟩) b (Finset.mem_sdiff.2 ⟨hb, hbU⟩)
  · intro h a ha b hb
    rw [Finset.mem_sdiff] at ha hb
    exact h a ha.1 ha.2 b hb.1 hb.2

end PEqualNP.Outside.L_lib_1776

theorem PEqualNP.Outside.L_lib_1776 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, let V := Fin k
  let W := Finset V
  ∀ (E : Finset W) (tri : Bool → W → W),
    E.Nonempty → (∀ e ∈ E, e.card = 2) →
    (∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : W, f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e) →
    (∀ e ∈ E, tri false e ≠ tri true e) →
    let hole := fun (x : W) => x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E,
      x = tri false e ∨ x = tri true e ∨ x = tri false e ∪ tri true e
    let fits := fun (keep : Bool → W → W) => ∀ x y : W, ¬ hole x → ¬ hole y → x ≠ y →
      ∃ j ∈ keep false x, j ∈ keep true y ∧ (j ∈ x ↔ j ∉ y)
    (∃ keep, fits keep ∧ ∀ e ∈ E, ∀ b, (keep b e).card + 2 = k) ∧
    ∀ P : Finset W, P ⊆ E →
      ((∃ m : W → W, fits (fun _ => m) ∧ ∀ e ∈ P, (m e).card + 2 ≤ k) ↔
        ∃ U : Finset W, U ⊆ P ∧ (P \ U).card ≤ 1 ∧
          ∀ b e, e ∈ U → ∀ f ∈ U, tri b e = tri b f → e = f) := by
  intro k V W E tri h1 h2 h3 h4 hole fits
  refine ⟨PEqualNP.Outside.L_lib_1776.wOne (α := Fin k) h2 h3 h4 k (Fintype.card_fin k), ?_⟩
  intro P hP
  constructor
  · rintro ⟨m, hm1, hm2⟩
    obtain ⟨U, hU1, hU2, hU3⟩ :=
      PEqualNP.Outside.L_lib_1776.wFwd (α := Fin k) h2 h3 h4 k (Fintype.card_fin k) P hP m
        hm1 hm2
    exact ⟨U, hU1, (PEqualNP.Outside.L_lib_1776.wSd P U).2 hU2, hU3⟩
  · rintro ⟨U, hU1, hU2, hU3⟩
    exact PEqualNP.Outside.L_lib_1776.wBwd (α := Fin k) h2 h3 h4 k (Fintype.card_fin k) P hP U
      hU1 ((PEqualNP.Outside.L_lib_1776.wSd P U).1 hU2) hU3
