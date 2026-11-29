import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2673

section Ring
variable {V : Type} [Fintype V] [DecidableEq V]

def le (P : Finset V → Prop) (x y : V) : Prop := ∀ S, P S → y ∈ S → x ∈ S

noncomputable def Dn (P : Finset V → Prop) (y : V) : Finset V :=
  @Finset.filter V (fun x => le P x y) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_Dn (P : Finset V → Prop) (x y : V) : x ∈ Dn P y ↔ le P x y := by
  unfold Dn
  exact (@Finset.mem_filter V (fun x => le P x y) (fun _ => Classical.propDecidable _)
    Finset.univ x).trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem self_mem_Dn (P : Finset V → Prop) (y : V) : y ∈ Dn P y :=
  (mem_Dn P y y).2 (fun _ _ h => h)

theorem Dn_sub (P : Finset V → Prop) {S : Finset V} (hS : P S) {y : V} (hy : y ∈ S) :
    Dn P y ⊆ S := fun x hx => (mem_Dn P x y).1 hx S hS hy

theorem Dn_mono (P : Finset V → Prop) {x y : V} (h : x ∈ Dn P y) : Dn P x ⊆ Dn P y := by
  intro z hz
  rw [mem_Dn] at hz h ⊢
  intro S hS hy
  exact hz S hS (h S hS hy)

structure IsRing (P : Finset V → Prop) : Prop where
  un : ∀ A B, P A → P B → P (A ∪ B)
  it : ∀ A B, P A → P B → P (A ∩ B)
  ne : ∃ A, P A

theorem Dn_mem (P : Finset V → Prop) (hP : IsRing P) {S : Finset V} (hS : P S) {y : V}
    (hy : y ∈ S) : P (Dn P y) := by
  classical
  obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun S => P S ∧ y ∈ S)) Finset.card
    ⟨S, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hS, hy⟩⟩
  rw [Finset.mem_filter] at hS0
  have h3 : Dn P y = S0 := by
    apply Finset.Subset.antisymm (Dn_sub P hS0.2.1 hS0.2.2)
    intro x hx
    rw [mem_Dn]
    intro S' hS' hy'
    have h1 := hmin (S0 ∩ S') (by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hP.it _ _ hS0.2.1 hS', Finset.mem_inter.2 ⟨hS0.2.2, hy'⟩⟩)
    have h2 : S0 ∩ S' = S0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1
    rw [← h2] at hx
    exact (Finset.mem_inter.1 hx).2
  rw [h3]
  exact hS0.2.1

theorem exists_bot (P : Finset V → Prop) (hP : IsRing P) : ∃ B, P B ∧ ∀ S, P S → B ⊆ S := by
  classical
  obtain ⟨A, hA⟩ := hP.ne
  obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun S => P S)) Finset.card
    ⟨A, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hA⟩⟩
  rw [Finset.mem_filter] at hS0
  refine ⟨S0, hS0.2, fun S hS => ?_⟩
  have h1 := hmin (S0 ∩ S) (by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hP.it _ _ hS0.2 hS⟩)
  have h2 : S0 ∩ S = S0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1
  rw [← h2]
  exact Finset.inter_subset_right

theorem exists_top (P : Finset V → Prop) (hP : IsRing P) : ∃ B, P B ∧ ∀ S, P S → S ⊆ B := by
  classical
  obtain ⟨A, hA⟩ := hP.ne
  obtain ⟨S0, hS0, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun S => P S)) Finset.card
    ⟨A, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hA⟩⟩
  rw [Finset.mem_filter] at hS0
  refine ⟨S0, hS0.2, fun S hS => ?_⟩
  have h1 := hmax (S0 ∪ S) (by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hP.un _ _ hS0.2 hS⟩)
  have h2 : S0 = S0 ∪ S := Finset.eq_of_subset_of_card_le Finset.subset_union_left h1
  rw [h2]
  exact Finset.subset_union_right

theorem biUnion_mem (P : Finset V → Prop) (hP : IsRing P) {B : Finset V} (hB : P B)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Finset V) (h : ∀ x ∈ s, P (f x)) :
    P (B ∪ s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.biUnion_insert]
    have h1 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have h2 := hP.un _ _ (h a (Finset.mem_insert_self a s)) h1
    have h3 : f a ∪ (B ∪ s.biUnion f) = B ∪ (f a ∪ s.biUnion f) := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [← h3]
    exact h2

theorem dc (P : Finset V → Prop) (hP : IsRing P) {B0 B : Finset V} (hB0 : P B0) (h0 : B0 ⊆ B)
    (h : ∀ x ∈ B, x ∉ B0 → (∃ S, P S ∧ x ∈ S) ∧ Dn P x ⊆ B) : P B := by
  classical
  have h1 := biUnion_mem P hP hB0 (B \ B0) (Dn P) (fun x hx => by
    rw [Finset.mem_sdiff] at hx
    obtain ⟨⟨S, hS, hxS⟩, _⟩ := h x hx.1 hx.2
    exact Dn_mem P hP hS hxS)
  have h2 : B0 ∪ (B \ B0).biUnion (Dn P) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨y, ⟨hy, hy0⟩, hxy⟩)
      · exact h0 hx
      · exact (h y hy hy0).2 hxy
    · intro hx
      by_cases hx0 : x ∈ B0
      · exact Or.inl hx0
      · exact Or.inr ⟨x, ⟨hx, hx0⟩, self_mem_Dn P x⟩
  rw [← h2]
  exact h1

end Ring

section Cover
variable {V : Type} [Fintype V] [DecidableEq V]

def Cl (E : Finset (V × V)) (S : Finset V) : Prop := ∀ z ∈ E, z.1 ∈ S → z.2 ∈ S

def Opt (E : Finset (V × V)) (σ : V → ℤ) (S : Finset V) : Prop :=
  Cl E S ∧ ∀ S', Cl E S' → S.sum σ ≤ S'.sum σ

theorem cl_union {E : Finset (V × V)} {A B : Finset V} (hA : Cl E A) (hB : Cl E B) :
    Cl E (A ∪ B) := by
  intro z hz h
  rcases Finset.mem_union.1 h with h | h
  · exact Finset.mem_union.2 (Or.inl (hA z hz h))
  · exact Finset.mem_union.2 (Or.inr (hB z hz h))

theorem cl_inter {E : Finset (V × V)} {A B : Finset V} (hA : Cl E A) (hB : Cl E B) :
    Cl E (A ∩ B) := by
  intro z hz h
  rw [Finset.mem_inter] at h ⊢
  exact ⟨hA z hz h.1, hB z hz h.2⟩

theorem isRing_opt (E : Finset (V × V)) (σ : V → ℤ) : IsRing (Opt E σ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hB
    refine ⟨cl_union hA.1 hB.1, fun S' hS' => ?_⟩
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := σ)
    have h2 := hA.2 (A ∩ B) (cl_inter hA.1 hB.1)
    have h3 := hB.2 S' hS'
    linarith
  · intro A B hA hB
    refine ⟨cl_inter hA.1 hB.1, fun S' hS' => ?_⟩
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := σ)
    have h2 := hA.2 (A ∪ B) (cl_union hA.1 hB.1)
    have h3 := hB.2 S' hS'
    linarith
  · obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun S => Cl E S)) (fun S => S.sum σ)
      ⟨∅, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun z _ h => absurd h (Finset.notMem_empty _)⟩⟩
    rw [Finset.mem_filter] at hS0
    exact ⟨S0, hS0.2, fun S' hS' => hmin S' (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hS'⟩)⟩

theorem opt_of_sum {E : Finset (V × V)} {σ : V → ℤ} {A B : Finset V} (hA : Opt E σ A)
    (hB : Cl E B) (h : B.sum σ ≤ A.sum σ) : Opt E σ B :=
  ⟨hB, fun S' hS' => le_trans h (hA.2 S' hS')⟩

theorem edge_le {E : Finset (V × V)} {σ : V → ℤ} {z : V × V} (hz : z ∈ E) :
    z.2 ∈ Dn (Opt E σ) z.1 := by
  rw [mem_Dn]
  intro S hS h
  exact hS.1 z hz h

theorem lower_opt (E : Finset (V × V)) (σ : V → ℤ) {Bot : Finset V} (hBot : Opt E σ Bot)
    (hmin : ∀ S, Opt E σ S → Bot ⊆ S) {y : V} {S : Finset V} (hS : Opt E σ S) (hyS : y ∈ S)
    (hy : y ∉ Bot) :
    Opt E σ ((Dn (Opt E σ) y).filter (fun x => Dn (Opt E σ) x ≠ Dn (Opt E σ) y)) := by
  classical
  have hR := isRing_opt E σ
  have hA := Dn_mem _ hR hS hyS
  refine dc _ hR hBot ?_ ?_
  · intro x hx
    rw [Finset.mem_filter]
    refine ⟨hmin _ hA hx, fun h => hy ?_⟩
    have := self_mem_Dn (Opt E σ) y
    rw [← h] at this
    exact Dn_sub _ hBot hx this
  · intro x hx _
    rw [Finset.mem_filter] at hx
    refine ⟨⟨_, hA, hx.1⟩, fun z hz => ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Dn_mono _ hx.1 hz, fun h => hx.2 ?_⟩
    apply Finset.Subset.antisymm (Dn_mono _ hx.1)
    rw [← h]
    exact Dn_mono _ hz

theorem balance (E : Finset (V × V)) (σ : V → ℤ) {Bot : Finset V} (hBot : Opt E σ Bot)
    (hmin : ∀ S, Opt E σ S → Bot ⊆ S) {y : V} {S : Finset V} (hS : Opt E σ S) (hyS : y ∈ S)
    (hy : y ∉ Bot) :
    ((Finset.univ : Finset V).filter (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y)).sum σ = 0 := by
  classical
  have hR := isRing_opt E σ
  have hA := Dn_mem _ hR hS hyS
  have hL := lower_opt E σ hBot hmin hS hyS hy
  have h1 := Finset.sum_filter_add_sum_filter_not (Dn (Opt E σ) y)
    (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y) σ
  have h2 := hA.2 _ hL.1
  have h3 := hL.2 _ hA.1
  have h4 : (Dn (Opt E σ) y).filter (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y)
      = (Finset.univ : Finset V).filter (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [← h]
    exact self_mem_Dn _ x
  rw [← h4]
  linarith

end Cover

end PEqualNP.Outside.L_lib_2673

namespace PEqualNP.Outside.L_lib_2673

section Cover2
variable {V : Type} [Fintype V] [DecidableEq V]

theorem shores (E : Finset (V × V)) (σ : V → ℤ) (hσ : ∀ x, σ x ≠ 0) {Bot : Finset V}
    (hBot : Opt E σ Bot)
    (hmin : ∀ S, Opt E σ S → Bot ⊆ S) {y : V} {S : Finset V} (hS : Opt E σ S) (hyS : y ∈ S)
    (hy : y ∉ Bot) :
    (∃ x, Dn (Opt E σ) x = Dn (Opt E σ) y ∧ σ x < 0) ∧
    (∃ x, Dn (Opt E σ) x = Dn (Opt E σ) y ∧ 0 < σ x) := by
  classical
  have hb := balance E σ hBot hmin hS hyS hy
  have hyC : y ∈ (Finset.univ : Finset V).filter
      (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
  constructor
  · by_contra hcon
    have hnn : ∀ x ∈ (Finset.univ : Finset V).filter
        (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y), 0 ≤ σ x := fun x hx => by
      rw [Finset.mem_filter] at hx
      by_contra h
      exact hcon ⟨x, hx.2, lt_of_not_ge h⟩
    exact hσ y ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hb y hyC)
  · by_contra hcon
    have hnn : ∀ x ∈ (Finset.univ : Finset V).filter
        (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y), σ x ≤ 0 := fun x hx => by
      rw [Finset.mem_filter] at hx
      by_contra h
      exact hcon ⟨x, hx.2, lt_of_not_ge h⟩
    exact hσ y ((Finset.sum_eq_zero_iff_of_nonpos hnn).1 hb y hyC)

theorem inner_edge (E : Finset (V × V)) (σ : V → ℤ) (hσ : ∀ x, σ x ≠ 0) {Bot : Finset V}
    (hBot : Opt E σ Bot)
    (hmin : ∀ S, Opt E σ S → Bot ⊆ S) {y : V} {S : Finset V} (hS : Opt E σ S) (hyS : y ∈ S)
    (hy : y ∉ Bot) :
    ∃ z ∈ E, Dn (Opt E σ) z.1 = Dn (Opt E σ) y ∧ Dn (Opt E σ) z.2 = Dn (Opt E σ) y := by
  classical
  by_contra hcon
  have hR := isRing_opt E σ
  have hA := Dn_mem _ hR hS hyS
  have hL := lower_opt E σ hBot hmin hS hyS hy
  obtain ⟨x', hx', hpos⟩ := (shores E σ hσ hBot hmin hS hyS hy).2
  have h1 := Finset.sum_filter_add_sum_filter_not (Dn (Opt E σ) y)
    (fun x => ¬ Dn (Opt E σ) x = Dn (Opt E σ) y ∨ σ x < 0) σ
  have h2 : 0 < ((Dn (Opt E σ) y).filter
      (fun x => ¬ (¬ Dn (Opt E σ) x = Dn (Opt E σ) y ∨ σ x < 0))).sum σ := by
    apply Finset.sum_pos'
    · intro x hx
      rw [Finset.mem_filter] at hx
      have h3 := hx.2
      rw [not_or, not_lt] at h3
      exact h3.2
    · refine ⟨x', ?_, hpos⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [← hx']; exact self_mem_Dn _ x'
      · rw [not_or, not_lt, not_not]
        exact ⟨hx', le_of_lt hpos⟩
  have hcl : Cl E ((Dn (Opt E σ) y).filter
      (fun x => ¬ Dn (Opt E σ) x = Dn (Opt E σ) y ∨ σ x < 0)) := by
    intro z hz h
    rw [Finset.mem_filter] at h ⊢
    refine ⟨hA.1 z hz h.1, ?_⟩
    by_contra hn
    rw [not_or, not_not] at hn
    by_cases h5 : Dn (Opt E σ) z.1 = Dn (Opt E σ) y
    · exact hcon ⟨z, hz, h5, hn.1⟩
    · have h6 := hL.1 z hz (by rw [Finset.mem_filter]; exact ⟨h.1, h5⟩)
      rw [Finset.mem_filter] at h6
      exact h6.2 hn.1
  have h7 := hA.2 _ hcl
  linarith

theorem hasse_edge (E : Finset (V × V)) (σ : V → ℤ) {Bot Top : Finset V}
    (hBot : Opt E σ Bot) (hmin : ∀ S, Opt E σ S → Bot ⊆ S)
    (hTop : Opt E σ Top) (hmax : ∀ S, Opt E σ S → S ⊆ Top) {y1 y2 : V}
    (h1 : y1 ∈ Top) (h1' : y1 ∉ Bot) (h2 : y2 ∈ Top)
    (hle : Dn (Opt E σ) y1 ⊆ Dn (Opt E σ) y2) (hne : Dn (Opt E σ) y1 ≠ Dn (Opt E σ) y2)
    (hH : ∀ y, y ∈ Top → y ∉ Bot → Dn (Opt E σ) y1 ⊆ Dn (Opt E σ) y →
      Dn (Opt E σ) y ⊆ Dn (Opt E σ) y2 →
      Dn (Opt E σ) y = Dn (Opt E σ) y1 ∨ Dn (Opt E σ) y = Dn (Opt E σ) y2) :
    ∃ z ∈ E, Dn (Opt E σ) z.1 = Dn (Opt E σ) y2 ∧ Dn (Opt E σ) z.2 = Dn (Opt E σ) y1 := by
  classical
  by_contra hcon
  have hR := isRing_opt E σ
  have hA := Dn_mem _ hR hTop h2
  have hb := balance E σ hBot hmin hTop h1 h1'
  have hcl : Cl E ((Dn (Opt E σ) y2).filter
      (fun x => ¬ Dn (Opt E σ) x = Dn (Opt E σ) y1)) := by
    intro z hz h
    rw [Finset.mem_filter] at h ⊢
    refine ⟨hA.1 z hz h.1, fun h3 => ?_⟩
    have hz1 : z.1 ∈ Top := hmax _ hA h.1
    have hz1' : z.1 ∉ Bot := fun hb1 => h1' (by
      have h8 := hBot.1 z hz hb1
      have h4 := Dn_sub _ hBot h8
      rw [h3] at h4
      exact h4 (self_mem_Dn _ y1))
    have h5 : Dn (Opt E σ) y1 ⊆ Dn (Opt E σ) z.1 := by
      rw [← h3]; exact Dn_mono _ (edge_le hz)
    rcases hH z.1 hz1 hz1' h5 (Dn_mono _ h.1) with h6 | h6
    · exact h.2 h6
    · exact hcon ⟨z, hz, h6, h3⟩
  have hsum := Finset.sum_filter_add_sum_filter_not (Dn (Opt E σ) y2)
    (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y1) σ
  have h4 : (Dn (Opt E σ) y2).filter (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y1)
      = (Finset.univ : Finset V).filter (fun x => Dn (Opt E σ) x = Dn (Opt E σ) y1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    apply hle
    rw [← h]
    exact self_mem_Dn _ x
  rw [h4, hb] at hsum
  have hopt : Opt E σ ((Dn (Opt E σ) y2).filter
      (fun x => ¬ Dn (Opt E σ) x = Dn (Opt E σ) y1)) := opt_of_sum hA hcl (by linarith)
  have hy2 : y2 ∈ (Dn (Opt E σ) y2).filter
      (fun x => ¬ Dn (Opt E σ) x = Dn (Opt E σ) y1) := by
    rw [Finset.mem_filter]; exact ⟨self_mem_Dn _ y2, fun h => hne h.symm⟩
  have h9 := Dn_sub _ hopt hy2 (hle (self_mem_Dn _ y1))
  rw [Finset.mem_filter] at h9
  exact h9.2 rfl

end Cover2

section Ideals
variable {V : Type} [Fintype V] [DecidableEq V]

theorem psi_mem (P : Finset V → Prop) (hP : IsRing P) {Bot Top : Finset V} (hBot : P Bot)
    (hTop : P Top) {t : ℕ} (c : Fin t → Finset V)
    (hc1 : ∀ i, ∃ y, y ∈ Top ∧ y ∉ Bot ∧ c i = Dn P y) (I : Finset (Fin t)) :
    P (Bot ∪ I.biUnion c) := by
  refine biUnion_mem P hP hBot I c (fun i _ => ?_)
  obtain ⟨y, hyT, _, hy⟩ := hc1 i
  rw [hy]
  exact Dn_mem P hP hTop hyT

theorem psi_phi (P : Finset V → Prop) {Bot Top : Finset V}
    (hmin : ∀ S, P S → Bot ⊆ S) (hmax : ∀ S, P S → S ⊆ Top) {t : ℕ} (c : Fin t → Finset V)
    (hc2 : ∀ y, y ∈ Top → y ∉ Bot → ∃ i, c i = Dn P y) {S : Finset V} (hS : P S) :
    Bot ∪ (Finset.univ.filter (fun i => c i ⊆ S)).biUnion c = S := by
  classical
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hx | ⟨i, hi, hxi⟩)
    · exact hmin S hS hx
    · exact hi hxi
  · intro hx
    by_cases hxb : x ∈ Bot
    · exact Or.inl hxb
    · obtain ⟨i, hi⟩ := hc2 x (hmax S hS hx) hxb
      exact Or.inr ⟨i, by rw [hi]; exact Dn_sub P hS hx, by rw [hi]; exact self_mem_Dn P x⟩

theorem phi_psi (P : Finset V → Prop) {Bot Top : Finset V} {t : ℕ} (c : Fin t → Finset V)
    (hc1 : ∀ i, ∃ y, y ∈ Top ∧ y ∉ Bot ∧ c i = Dn P y) {I : Finset (Fin t)}
    (hI : ∀ i j, c i ⊆ c j → j ∈ I → i ∈ I) :
    Finset.univ.filter (fun i => c i ⊆ Bot ∪ I.biUnion c) = I := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨y, hyT, hyB, hy⟩ := hc1 i
    have hyi : y ∈ c i := by rw [hy]; exact self_mem_Dn P y
    have h3 := h hyi
    rw [Finset.mem_union, Finset.mem_biUnion] at h3
    rcases h3 with h1 | ⟨j, hj, hyj⟩
    · exact absurd h1 hyB
    · refine hI i j ?_ hj
      rw [hy]
      obtain ⟨y', _, _, hy'⟩ := hc1 j
      rw [hy'] at hyj ⊢
      exact Dn_mono P hyj
  · intro hi x hx
    exact Finset.mem_union.2 (Or.inr (Finset.mem_biUnion.2 ⟨i, hi, hx⟩))

end Ideals

theorem card_le_of_rel {α β : Type} (A : Finset α) (B : Finset β) (r : α → β → Prop)
    (h1 : ∀ a ∈ A, ∃ b ∈ B, r a b)
    (h2 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b, r a b → r a' b → a = a') : A.card ≤ B.card := by
  classical
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun a => (h1 a.1 a.2).choose) ?_ ?_
  · intro a _
    exact (h1 a.1 a.2).choose_spec.1
  · intro a _ a' _ h
    apply Subtype.ext
    have e1 := (h1 a.1 a.2).choose_spec.2
    have e2 := (h1 a'.1 a'.2).choose_spec.2
    have h' : (h1 a.1 a.2).choose = (h1 a'.1 a'.2).choose := h
    rw [← h'] at e2
    exact h2 a.1 a.2 a'.1 a'.2 _ e1 e2

section Bridge
variable {V : Type} [Fintype V] [DecidableEq V]

def sg (L : Finset V) (w : V → ℕ) (x : V) : ℤ := if x ∈ L then -(w x : ℤ) else (w x : ℤ)

theorem hit_iff (E : Finset (V × V)) (L : Finset V) (hE : ∀ z ∈ E, z.1 ∈ L ∧ z.2 ∉ L)
    (T : Finset V) : (∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T) ↔ Cl E (symmDiff T L) := by
  unfold Cl
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  obtain ⟨h1, h2⟩ := hE z hz
  rw [Finset.mem_symmDiff, Finset.mem_symmDiff]
  tauto

theorem sum_sg (L : Finset V) (w : V → ℕ) (T : Finset V) :
    ((T.sum w : ℕ) : ℤ) = ((L.sum w : ℕ) : ℤ) + (symmDiff T L).sum (sg L w) := by
  have e1 : ∀ (A : Finset V) (f : V → ℤ), A.sum f = ∑ x, if x ∈ A then f x else 0 := by
    intro A f
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Nat.cast_sum, Nat.cast_sum, e1 T, e1 L, e1 (symmDiff T L), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold sg
  by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ L <;> simp [Finset.mem_symmDiff, h1, h2]

theorem opt_iff (E : Finset (V × V)) (L : Finset V) (w : V → ℕ)
    (hE : ∀ z ∈ E, z.1 ∈ L ∧ z.2 ∉ L) (T : Finset V) :
    ((∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T) ∧
      ∀ U : Finset V, (∀ z ∈ E, z.1 ∈ U ∨ z.2 ∈ U) → T.sum w ≤ U.sum w) ↔
    Opt E (sg L w) (symmDiff T L) := by
  unfold Opt
  rw [hit_iff E L hE T]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h S' hS'
    have h1 := h (symmDiff S' L) (by
      rw [hit_iff E L hE, symmDiff_symmDiff_cancel_right]; exact hS')
    have h2 := sum_sg L w T
    have h3 := sum_sg L w (symmDiff S' L)
    rw [symmDiff_symmDiff_cancel_right] at h3
    have h4 : ((T.sum w : ℕ) : ℤ) ≤ (((symmDiff S' L).sum w : ℕ) : ℤ) := by exact_mod_cast h1
    linarith
  · intro h U hU
    have h1 := h (symmDiff U L) ((hit_iff E L hE U).1 hU)
    have h2 := sum_sg L w T
    have h3 := sum_sg L w U
    have h4 : ((T.sum w : ℕ) : ℤ) ≤ ((U.sum w : ℕ) : ℤ) := by linarith
    exact_mod_cast h4

end Bridge

end PEqualNP.Outside.L_lib_2673

namespace PEqualNP.Outside.L_lib_2673

theorem forward {n d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (v : Fin n → Fin d) (w : Fin d → ℕ)
    (hE : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) (hw : ∀ j, 0 < w j)
    (m : Finset (Fin n) → ℕ) (hm : ∀ X, 0 < m X)
    (hcnt : ∀ X : Finset (Fin n), ∃ C : Finset (Finset (Fin d)),
      (∀ T, T ∈ C ↔ (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧ (∀ i, i ∈ X ↔ v i ∉ T) ∧
        ∀ U : Finset (Fin d), (∀ z ∈ edges, z.1 ∈ U ∨ z.2 ∈ U) → T.sum w ≤ U.sum w) ∧
      C.card = m X) :
    ∃ (t : ℕ) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t) (flip : Finset (Fin n)),
      (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧ (∀ i j, R i j → R j i → i = j) ∧
      Function.Injective p ∧ (∀ i j, R (p i) (p j) → i = j) ∧ 2 * t ≤ d ∧
      (∀ H : Finset (Fin t × Fin t),
        (∀ z, z ∈ H ↔ z.1 ≠ z.2 ∧ R z.1 z.2 ∧ ∀ j, R z.1 j → R j z.2 → j = z.1 ∨ j = z.2) →
        t + H.card ≤ edges.card) ∧
      ∀ (X : Finset (Fin n)) (I : Finset (Finset (Fin t))),
        (∀ T, T ∈ I ↔ (∀ i j, R i j → j ∈ T → i ∈ T) ∧
          ∀ i, i ∈ X ↔ (p i ∈ T ↔ i ∉ flip)) → I.card = m X := by
  classical
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin d → ℤ, σ = sg left w := ⟨_, rfl⟩
  have hσ : ∀ x, σ x ≠ 0 := by
    intro x
    have h1 := hw x
    rw [hσdef]
    unfold sg
    split_ifs <;> omega
  have hR := isRing_opt edges σ
  obtain ⟨Bot, hBot, hmin⟩ := exists_bot _ hR
  obtain ⟨Top, hTop, hmax⟩ := exists_top _ hR
  obtain ⟨t, c, hcinj, hc1, hc2⟩ : ∃ (t : ℕ) (c : Fin t → Finset (Fin d)),
      Function.Injective c ∧ (∀ i, ∃ y, y ∈ Top ∧ y ∉ Bot ∧ c i = Dn (Opt edges σ) y) ∧
      (∀ y, y ∈ Top → y ∉ Bot → ∃ i, c i = Dn (Opt edges σ) y) := by
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Finset (Fin d)),
        ∀ q, q ∈ Q ↔ ∃ y, y ∈ Top ∧ y ∉ Bot ∧ Dn (Opt edges σ) y = q :=
      ⟨(Top \ Bot).image (Dn (Opt edges σ)), fun q => by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, h⟩
          rw [Finset.mem_sdiff] at hy
          exact ⟨y, hy.1, hy.2, h⟩
        · rintro ⟨y, hy1, hy2, h⟩
          exact ⟨y, Finset.mem_sdiff.2 ⟨hy1, hy2⟩, h⟩⟩
    refine ⟨Q.card, fun i => (Q.equivFin.symm i).1, ?_, ?_, ?_⟩
    · intro i j h
      exact Q.equivFin.symm.injective (Subtype.ext h)
    · intro i
      obtain ⟨y, hy1, hy2, hyi⟩ := (hQ _).1 (Q.equivFin.symm i).2
      exact ⟨y, hy1, hy2, hyi.symm⟩
    · intro y hy1 hy2
      have hq : Dn (Opt edges σ) y ∈ Q := (hQ _).2 ⟨y, hy1, hy2, rfl⟩
      refine ⟨Q.equivFin ⟨_, hq⟩, ?_⟩
      show (Q.equivFin.symm (Q.equivFin ⟨_, hq⟩)).1 = _
      rw [Equiv.symm_apply_apply]
  have hopt : ∀ T : Finset (Fin d), ((∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧
      ∀ U : Finset (Fin d), (∀ z ∈ edges, z.1 ∈ U ∨ z.2 ∈ U) → T.sum w ≤ U.sum w) ↔
      Opt edges σ (symmDiff T left) := by
    intro T
    rw [hσdef]
    exact opt_iff edges left w hE T
  have hex : ∀ X : Finset (Fin n), ∃ S, Opt edges σ S ∧
      ∀ i, i ∈ X ↔ (v i ∈ S ↔ v i ∈ left) := by
    intro X
    obtain ⟨C, hC, hcard⟩ := hcnt X
    have h0 : 0 < C.card := by rw [hcard]; exact hm X
    obtain ⟨T, hT⟩ := Finset.card_pos.1 h0
    rw [hC] at hT
    refine ⟨symmDiff T left, (hopt T).1 ⟨hT.1, hT.2.2⟩, fun i => ?_⟩
    rw [hT.2.1 i, Finset.mem_symmDiff]
    tauto
  have hport : ∀ i, v i ∈ Top ∧ v i ∉ Bot := by
    intro i
    obtain ⟨S1, hS1, h1⟩ := hex Finset.univ
    obtain ⟨S2, hS2, h2⟩ := hex ∅
    have a1 := (h1 i).1 (Finset.mem_univ i)
    have a2 : ¬ (v i ∈ S2 ↔ v i ∈ left) := fun h =>
      absurd ((h2 i).2 h) (Finset.notMem_empty i)
    by_cases hl : v i ∈ left
    · exact ⟨hmax S1 hS1 (a1.2 hl), fun hb => a2 ⟨fun _ => hl, fun _ => hmin S2 hS2 hb⟩⟩
    · have h3 : v i ∈ S2 := by
        by_contra h
        exact a2 ⟨fun h' => absurd h' h, fun h' => absurd h' hl⟩
      exact ⟨hmax S2 hS2 h3, fun hb => hl (a1.1 (hmin S1 hS1 hb))⟩
  choose p hp using fun i => hc2 (v i) (hport i).1 (hport i).2
  have hmemS : ∀ i S, Opt edges σ S → (c (p i) ⊆ S ↔ v i ∈ S) := by
    intro i S hS
    rw [hp i]
    exact ⟨fun h => h (self_mem_Dn _ _), fun h => Dn_sub _ hS h⟩
  have hanti : ∀ i j, c (p i) ⊆ c (p j) → i = j := by
    intro i j hij
    by_contra hne
    obtain ⟨S, hS, hpat⟩ := hex (Finset.univ.filter
      (fun u => (u = j ∧ v j ∈ left) ∨ (u = i ∧ v i ∉ left)))
    have hj : v j ∈ S := by
      have h3 := hpat j
      rw [Finset.mem_filter] at h3
      by_cases hl : v j ∈ left
      · exact (h3.1 ⟨Finset.mem_univ _, Or.inl ⟨rfl, hl⟩⟩).2 hl
      · by_contra hjs
        rcases (h3.2 ⟨fun h => absurd h hjs, fun h => absurd h hl⟩).2 with h | h
        · exact hl h.2
        · exact hne h.1.symm
    have hi : v i ∉ S := by
      intro his
      have h3 := hpat i
      rw [Finset.mem_filter] at h3
      by_cases hl : v i ∈ left
      · rcases (h3.2 ⟨fun _ => hl, fun _ => his⟩).2 with h | h
        · exact hne h.1
        · exact h.2 hl
      · exact hl ((h3.1 ⟨Finset.mem_univ _, Or.inr ⟨rfl, hl⟩⟩).1 his)
    exact hi ((hmemS i S hS).1 (hij.trans ((hmemS j S hS).2 hj)))
  refine ⟨t, fun i j => c i ⊆ c j, p, Finset.univ.filter (fun i => v i ∉ left),
    fun i => Finset.Subset.refl _, fun i j u h1 h2 => h1.trans h2,
    fun i j h1 h2 => hcinj (Finset.Subset.antisymm h1 h2), ?_, hanti, ?_, ?_, ?_⟩
  · intro i j h
    exact hanti i j (by rw [h])
  · have k1 : ∀ a ∈ (Finset.univ : Finset (Fin t × Bool)), ∃ x ∈ (Finset.univ : Finset (Fin d)),
        Dn (Opt edges σ) x = c a.1 ∧ (a.2 = true ↔ σ x < 0) := by
      rintro ⟨i, b⟩ _
      obtain ⟨y, hyT, hyB, hy⟩ := hc1 i
      obtain ⟨⟨x1, hx1, hn1⟩, ⟨x2, hx2, hn2⟩⟩ := shores edges σ hσ hBot hmin hTop hyT hyB
      cases b
      · exact ⟨x2, Finset.mem_univ _, by rw [hy]; exact hx2,
          ⟨fun h => Bool.noConfusion h, fun h => absurd h (not_lt.2 (le_of_lt hn2))⟩⟩
      · exact ⟨x1, Finset.mem_univ _, by rw [hy]; exact hx1, ⟨fun _ => hn1, fun _ => rfl⟩⟩
    have k2 : ∀ a ∈ (Finset.univ : Finset (Fin t × Bool)),
        ∀ a' ∈ (Finset.univ : Finset (Fin t × Bool)), ∀ x : Fin d,
        (Dn (Opt edges σ) x = c a.1 ∧ (a.2 = true ↔ σ x < 0)) →
        (Dn (Opt edges σ) x = c a'.1 ∧ (a'.2 = true ↔ σ x < 0)) → a = a' := by
      rintro ⟨i, b⟩ _ ⟨i', b'⟩ _ x ⟨h1, h2⟩ ⟨h1', h2'⟩
      have e1 : i = i' := hcinj (h1.symm.trans h1')
      have e2 : b = b' := Bool.eq_iff_iff.2 (h2.trans h2'.symm)
      rw [e1, e2]
    have key := card_le_of_rel _ _ _ k1 k2
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin] at key
    omega
  · intro H hH
    have k1 : ∀ a ∈ (Finset.univ : Finset (Fin t ⊕ {z : Fin t × Fin t // z ∈ H})),
        ∃ ed ∈ edges,
        Dn (Opt edges σ) ed.1 = Sum.elim (fun i => c i) (fun z => c z.1.2) a ∧
        Dn (Opt edges σ) ed.2 = Sum.elim (fun i => c i) (fun z => c z.1.1) a := by
      intro a _
      rcases a with i | ⟨z, hz⟩
      · obtain ⟨y, hyT, hyB, hy⟩ := hc1 i
        obtain ⟨ed, hed, e1, e2⟩ := inner_edge edges σ hσ hBot hmin hTop hyT hyB
        exact ⟨ed, hed, by rw [Sum.elim_inl, hy]; exact e1, by rw [Sum.elim_inl, hy]; exact e2⟩
      · obtain ⟨hz1, hz2, hz3⟩ := (hH z).1 hz
        obtain ⟨y1, hy1T, hy1B, hy1⟩ := hc1 z.1
        obtain ⟨y2, hy2T, hy2B, hy2⟩ := hc1 z.2
        have hz2' : c z.1 ⊆ c z.2 := hz2
        obtain ⟨ed, hed, e1, e2⟩ := hasse_edge edges σ hBot hmin hTop hmax hy1T hy1B hy2T
          (by rw [← hy1, ← hy2]; exact hz2')
          (by rw [← hy1, ← hy2]; exact fun h => hz1 (hcinj h))
          (by
            intro y hyT hyB hle1 hle2
            obtain ⟨j, hj⟩ := hc2 y hyT hyB
            rw [← hy1, ← hj] at hle1
            rw [← hy2, ← hj] at hle2
            rcases hz3 j hle1 hle2 with h | h
            · left; rw [← hj, h, hy1]
            · right; rw [← hj, h, hy2])
        exact ⟨ed, hed, by rw [Sum.elim_inr, hy2]; exact e1, by rw [Sum.elim_inr, hy1]; exact e2⟩
    have k2 : ∀ a ∈ (Finset.univ : Finset (Fin t ⊕ {z : Fin t × Fin t // z ∈ H})),
        ∀ a' ∈ (Finset.univ : Finset (Fin t ⊕ {z : Fin t × Fin t // z ∈ H})),
        ∀ ed : Fin d × Fin d,
        (Dn (Opt edges σ) ed.1 = Sum.elim (fun i => c i) (fun z => c z.1.2) a ∧
          Dn (Opt edges σ) ed.2 = Sum.elim (fun i => c i) (fun z => c z.1.1) a) →
        (Dn (Opt edges σ) ed.1 = Sum.elim (fun i => c i) (fun z => c z.1.2) a' ∧
          Dn (Opt edges σ) ed.2 = Sum.elim (fun i => c i) (fun z => c z.1.1) a') → a = a' := by
      intro a _ a' _ ed h h'
      rcases a with i | ⟨z, hz⟩ <;> rcases a' with i' | ⟨z', hz'⟩
      · rw [Sum.elim_inl] at h h'
        rw [hcinj (h.1.symm.trans h'.1)]
      · rw [Sum.elim_inl, Sum.elim_inl] at h
        rw [Sum.elim_inr, Sum.elim_inr] at h'
        exact absurd (hcinj (h'.2.symm.trans (h.2.trans (h.1.symm.trans h'.1))))
          ((hH z').1 hz').1
      · rw [Sum.elim_inl, Sum.elim_inl] at h'
        rw [Sum.elim_inr, Sum.elim_inr] at h
        exact absurd (hcinj (h.2.symm.trans (h'.2.trans (h'.1.symm.trans h.1))))
          ((hH z).1 hz).1
      · rw [Sum.elim_inr, Sum.elim_inr] at h h'
        have e1 : z.1 = z'.1 := hcinj (h.2.symm.trans h'.2)
        have e2 : z.2 = z'.2 := hcinj (h.1.symm.trans h'.1)
        have e3 : z = z' := Prod.ext e1 e2
        subst e3
        rfl
    have key := card_le_of_rel _ _ _ k1 k2
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at key
    exact key
  · intro X I hI
    obtain ⟨C, hC, hcard⟩ := hcnt X
    rw [← hcard]
    symm
    refine Finset.card_nbij' (fun T => Finset.univ.filter (fun i => c i ⊆ symmDiff T left))
      (fun J => symmDiff (Bot ∪ J.biUnion c) left) ?_ ?_ ?_ ?_
    · intro T hT
      have hT' := (hC T).1 (Finset.mem_coe.1 hT)
      have hS := (hopt T).1 ⟨hT'.1, hT'.2.2⟩
      rw [Finset.mem_coe, hI]
      refine ⟨fun i j hij hj => ?_, fun i => ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hij.trans hj.2⟩
      · rw [hT'.2.1 i, Finset.mem_filter, Finset.mem_filter, hmemS i _ hS, Finset.mem_symmDiff]
        simp only [Finset.mem_univ, true_and, not_not]
        tauto
    · intro J hJ
      have hJ' := (hI J).1 (Finset.mem_coe.1 hJ)
      have hS : Opt edges σ (Bot ∪ J.biUnion c) := psi_mem _ hR hBot hTop c hc1 J
      rw [Finset.mem_coe, hC]
      have hopt' := hopt (symmDiff (Bot ∪ J.biUnion c) left)
      rw [symmDiff_symmDiff_cancel_right] at hopt'
      have h3 := hopt'.2 hS
      refine ⟨h3.1, fun i => ?_, h3.2⟩
      rw [hJ'.2 i]
      have hpJ : p i ∈ J ↔ v i ∈ Bot ∪ J.biUnion c := by
        rw [← hmemS i _ hS]
        have h4 := phi_psi (Opt edges σ) (Bot := Bot) c hc1 hJ'.1
        conv_lhs => rw [← h4]
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      rw [hpJ, Finset.mem_filter, Finset.mem_symmDiff]
      simp only [Finset.mem_univ, true_and, not_not]
      tauto
    · intro T hT
      have hT' := (hC T).1 (Finset.mem_coe.1 hT)
      have hS := (hopt T).1 ⟨hT'.1, hT'.2.2⟩
      show symmDiff (Bot ∪ (Finset.univ.filter
        (fun i => c i ⊆ symmDiff T left)).biUnion c) left = T
      rw [psi_phi (Opt edges σ) hmin hmax c hc2 hS, symmDiff_symmDiff_cancel_right]
    · intro J hJ
      have hJ' := (hI J).1 (Finset.mem_coe.1 hJ)
      show Finset.univ.filter
        (fun i => c i ⊆ symmDiff (symmDiff (Bot ∪ J.biUnion c) left) left) = J
      rw [symmDiff_symmDiff_cancel_right]
      exact phi_psi (Opt edges σ) (Bot := Bot) c hc1 hJ'.1

end PEqualNP.Outside.L_lib_2673

namespace PEqualNP.Outside.L_lib_2673

theorem hasse_gen {t : ℕ} (R : Fin t → Fin t → Prop) (hrefl : ∀ i, R i i)
    (htr : ∀ i j u, R i j → R j u → R i u) (has : ∀ i j, R i j → R j i → i = j)
    (I : Finset (Fin t))
    (hI : ∀ i j, i ≠ j → R i j → (∀ u, R i u → R u j → u = i ∨ u = j) → j ∈ I → i ∈ I) :
    ∀ i j, R i j → j ∈ I → i ∈ I := by
  classical
  have key : ∀ N : ℕ, ∀ i j, (Finset.univ.filter (fun u => R i u ∧ R u j)).card ≤ N →
      R i j → j ∈ I → i ∈ I := by
    intro N
    induction N with
    | zero =>
      intro i j hN hij _
      have h1 : i ∈ Finset.univ.filter (fun u => R i u ∧ R u j) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hrefl i, hij⟩
      have h2 := Finset.card_pos.2 ⟨i, h1⟩
      omega
    | succ N ih =>
      intro i j hN hij hj
      by_cases hne : i = j
      · rw [hne]; exact hj
      by_cases hcov : ∀ u, R i u → R u j → u = i ∨ u = j
      · exact hI i j hne hij hcov hj
      · have hex : ∃ u, R i u ∧ R u j ∧ u ≠ i ∧ u ≠ j := by
          by_contra hno
          apply hcov
          intro u h1 h2
          by_contra h3
          rw [not_or] at h3
          exact hno ⟨u, h1, h2, h3.1, h3.2⟩
        obtain ⟨u, hiu, huj, hui, huj'⟩ := hex
        have c1 : (Finset.univ.filter (fun x => R u x ∧ R x j)).card ≤ N := by
          have hsub : Finset.univ.filter (fun x => R u x ∧ R x j) ⊂
              Finset.univ.filter (fun x => R i x ∧ R x j) := by
            refine (Finset.ssubset_iff_of_subset ?_).2 ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ _, htr i u x hiu hx.2.1, hx.2.2⟩
            · refine ⟨i, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hrefl i, hij⟩,
                fun h => ?_⟩
              rw [Finset.mem_filter] at h
              exact hui (has u i h.2.1 hiu)
          have h4 := Finset.card_lt_card hsub
          omega
        have c2 : (Finset.univ.filter (fun x => R i x ∧ R x u)).card ≤ N := by
          have hsub : Finset.univ.filter (fun x => R i x ∧ R x u) ⊂
              Finset.univ.filter (fun x => R i x ∧ R x j) := by
            refine (Finset.ssubset_iff_of_subset ?_).2 ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ _, hx.2.1, htr x u j hx.2.2 huj⟩
            · refine ⟨j, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hij, hrefl j⟩,
                fun h => ?_⟩
              rw [Finset.mem_filter] at h
              exact huj' (has u j huj h.2.2)
          have h4 := Finset.card_lt_card hsub
          omega
        exact ih i u c2 hiu (ih u j c1 huj hj)
  intro i j hij hj
  exact key _ i j le_rfl hij hj

theorem backward {n t e : ℕ} (a : Fin n → ℕ) (m : Finset (Fin n) → ℕ) (ha : ∀ i, 0 < a i)
    (R : Fin t → Fin t → Prop) (p : Fin n → Fin t) (flip : Finset (Fin n))
    (hrefl : ∀ i, R i i) (htr : ∀ i j u, R i j → R j u → R i u)
    (has : ∀ i j, R i j → R j i → i = j) (hp : Function.Injective p)
    (H : Finset (Fin t × Fin t))
    (hH : ∀ z, z ∈ H ↔ z.1 ≠ z.2 ∧ R z.1 z.2 ∧ ∀ j, R z.1 j → R j z.2 → j = z.1 ∨ j = z.2)
    (hbud : t + H.card ≤ e)
    (hcnt : ∀ X : Finset (Fin n), ∃ I : Finset (Finset (Fin t)),
      (∀ T, T ∈ I ↔ (∀ i j, R i j → j ∈ T → i ∈ T) ∧
        ∀ i, i ∈ X ↔ (p i ∈ T ↔ i ∉ flip)) ∧ I.card = m X) :
    ∃ (edges : Finset (Fin (t + t) × Fin (t + t))) (left : Finset (Fin (t + t)))
        (v : Fin n → Fin (t + t)) (w : Fin (t + t) → ℕ),
      edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧ Function.Injective v ∧
      (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
      ∀ (X : Finset (Fin n)) (C : Finset (Finset (Fin (t + t)))),
        (∀ T, T ∈ C ↔ (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧ (∀ i, i ∈ X ↔ v i ∉ T) ∧
          ∀ U : Finset (Fin (t + t)), (∀ z ∈ edges, z.1 ∈ U ∨ z.2 ∈ U) →
            T.sum w ≤ U.sum w) → C.card = m X := by
  classical
  obtain ⟨W, hW1, hW2⟩ : ∃ W : Fin t → ℕ, (∀ i, W (p i) = a i) ∧ ∀ x, 0 < W x := by
    refine ⟨fun x => if h : ∃ i, p i = x then a h.choose else 1, ?_, ?_⟩
    · intro i
      have h : ∃ i', p i' = p i := ⟨i, rfl⟩
      show (if h : ∃ i', p i' = p i then a h.choose else 1) = a i
      rw [dif_pos h, hp h.choose_spec]
    · intro x
      show 0 < (if h : ∃ i, p i = x then a h.choose else 1)
      split_ifs with h
      · exact ha _
      · exact Nat.one_pos
  obtain ⟨lft, rgt, w, hl_inj, hr_inj, hlr, hcases, hsum, hwl, hwr⟩ :
      ∃ (lft rgt : Fin t → Fin (t + t)) (w : Fin (t + t) → ℕ),
      Function.Injective lft ∧ Function.Injective rgt ∧ (∀ i j, lft i ≠ rgt j) ∧
      (∀ x, (∃ i, x = lft i) ∨ ∃ i, x = rgt i) ∧
      (∀ f : Fin (t + t) → ℤ, ∑ x, f x = ∑ i, f (lft i) + ∑ i, f (rgt i)) ∧
      (∀ i, w (lft i) = W i) ∧ ∀ i, w (rgt i) = W i := by
    refine ⟨Fin.castAdd t, Fin.natAdd t, Fin.addCases W W, Fin.castAdd_injective t t,
      Fin.natAdd_injective t t, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      have h' : (i : ℕ) = (j : ℕ) + t := by simpa using congrArg Fin.val h
      have h2 := i.isLt
      omega
    · intro x
      exact Fin.addCases (motive := fun x => (∃ i, x = Fin.castAdd t i) ∨ ∃ i, x = Fin.natAdd t i)
        (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) x
    · intro f
      exact Fin.sum_univ_add f
    · intro i
      exact Fin.addCases_left i
    · intro i
      exact Fin.addCases_right i
  obtain ⟨left, hll, hrl⟩ : ∃ left : Finset (Fin (t + t)),
      (∀ i, lft i ∈ left) ∧ ∀ i, rgt i ∉ left := by
    refine ⟨Finset.univ.image lft, fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
      fun i h => ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
    exact hlr j i hj
  obtain ⟨edges, hedge, hecard⟩ : ∃ edges : Finset (Fin (t + t) × Fin (t + t)),
      (∀ z, z ∈ edges ↔ (∃ i, z = (lft i, rgt i)) ∨ ∃ h ∈ H, z = (lft h.2, rgt h.1)) ∧
      edges.card ≤ t + H.card := by
    refine ⟨(Finset.univ.image (fun i => (lft i, rgt i))) ∪
      (H.image (fun h => (lft h.2, rgt h.1))), ?_, ?_⟩
    · intro z
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨i, _, h⟩ | ⟨h, hh, e1⟩)
        · exact Or.inl ⟨i, h.symm⟩
        · exact Or.inr ⟨h, hh, e1.symm⟩
      · rintro (⟨i, h⟩ | ⟨h, hh, e1⟩)
        · exact Or.inl ⟨i, Finset.mem_univ _, h.symm⟩
        · exact Or.inr ⟨h, hh, e1.symm⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin t)))
        (f := fun i => (lft i, rgt i))
      have h2 := Finset.card_image_le (s := H) (f := fun h => (lft h.2, rgt h.1))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin (t + t) → ℤ, σ = sg left w := ⟨_, rfl⟩
  have hσl : ∀ i, σ (lft i) = -(W i : ℤ) := by
    intro i; rw [hσdef]; unfold sg; rw [if_pos (hll i), hwl]
  have hσr : ∀ i, σ (rgt i) = (W i : ℤ) := by
    intro i; rw [hσdef]; unfold sg; rw [if_neg (hrl i), hwr]
  have hS : ∀ S : Finset (Fin (t + t)), S.sum σ = ∑ i,
      ((if rgt i ∈ S then (W i : ℤ) else 0) - (if lft i ∈ S then (W i : ℤ) else 0)) := by
    intro S
    have e1 : S.sum σ = ∑ x, if x ∈ S then σ x else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have e0 := hsum (fun x => if x ∈ S then σ x else 0)
    beta_reduce at e0
    have e2 : ∀ i, (if lft i ∈ S then σ (lft i) else 0)
        = -(if lft i ∈ S then (W i : ℤ) else 0) := by
      intro i; rw [hσl]; split_ifs <;> simp
    have e3 : ∀ i, (if rgt i ∈ S then σ (rgt i) else 0)
        = (if rgt i ∈ S then (W i : ℤ) else 0) := by
      intro i; rw [hσr]
    rw [e1, e0, Finset.sum_sub_distrib]
    simp only [e2, e3, Finset.sum_neg_distrib]
    ring
  have hedge1 : ∀ i, (lft i, rgt i) ∈ edges := fun i => (hedge _).2 (Or.inl ⟨i, rfl⟩)
  have hclS : ∀ S, Cl edges S → ∀ i, lft i ∈ S → rgt i ∈ S := fun S h i => h _ (hedge1 i)
  have hnn : ∀ S, Cl edges S → ∀ i, 0 ≤ (if rgt i ∈ S then (W i : ℤ) else 0)
      - (if lft i ∈ S then (W i : ℤ) else 0) := by
    intro S hSc i
    have h0 := hclS S hSc i
    have hWi : (0 : ℤ) ≤ W i := Int.natCast_nonneg _
    by_cases h1 : rgt i ∈ S <;> by_cases h2 : lft i ∈ S
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]; omega
    · exact absurd (h0 h2) h1
    · rw [if_neg h1, if_neg h2]; omega
  have hoptS : ∀ S, Opt edges σ S ↔ Cl edges S ∧ ∀ i, (lft i ∈ S ↔ rgt i ∈ S) := by
    intro S
    constructor
    · intro h
      refine ⟨h.1, fun i => ⟨hclS S h.1 i, fun hr => ?_⟩⟩
      have h0 := h.2 ∅ (fun z _ hz => absurd hz (Finset.notMem_empty _))
      rw [Finset.sum_empty, hS S] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn S h.1 i)).1
        (le_antisymm h0 (Finset.sum_nonneg (fun i _ => hnn S h.1 i))) i (Finset.mem_univ i)
      by_contra hl
      rw [if_pos hr, if_neg hl] at h1
      have h2 := hW2 i
      omega
    · rintro ⟨hcl, hbal⟩
      refine ⟨hcl, fun S' hS' => ?_⟩
      rw [hS S, hS S']
      have h1 : ∑ i, ((if rgt i ∈ S then (W i : ℤ) else 0)
          - (if lft i ∈ S then (W i : ℤ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases h : lft i ∈ S
        · rw [if_pos h, if_pos ((hbal i).1 h)]; ring
        · rw [if_neg h, if_neg (fun h' => h ((hbal i).2 h'))]; ring
      rw [h1]
      exact Finset.sum_nonneg (fun i _ => hnn S' hS' i)
  obtain ⟨v, hvdef⟩ : ∃ v : Fin n → Fin (t + t),
      ∀ i, v i = if i ∈ flip then rgt (p i) else lft (p i) := ⟨_, fun i => rfl⟩
  obtain ⟨SJ, hSJL, hSJR⟩ : ∃ SJ : Finset (Fin t) → Finset (Fin (t + t)),
      (∀ J i, lft i ∈ SJ J ↔ i ∈ J) ∧ (∀ J i, rgt i ∈ SJ J ↔ i ∈ J) := by
    refine ⟨fun J => Finset.univ.filter (fun x => ∃ i ∈ J, x = lft i ∨ x = rgt i), ?_, ?_⟩
    · intro J i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, j, hj, h | h⟩
        · rw [hl_inj h]; exact hj
        · exact absurd h (hlr i j)
      · intro h; exact ⟨Finset.mem_univ _, i, h, Or.inl rfl⟩
    · intro J i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, j, hj, h | h⟩
        · exact absurd h.symm (hlr j i)
        · rw [hr_inj h]; exact hj
      · intro h; exact ⟨Finset.mem_univ _, i, h, Or.inr rfl⟩
  have hSJopt : ∀ J : Finset (Fin t), (∀ i j, R i j → j ∈ J → i ∈ J) →
      Opt edges σ (SJ J) := by
    intro J hJ
    rw [hoptS]
    refine ⟨fun z hz h => ?_, fun i => by rw [hSJL, hSJR]⟩
    rcases (hedge z).1 hz with ⟨i, rfl⟩ | ⟨hh, hhH, rfl⟩
    · change lft i ∈ SJ J at h
      change rgt i ∈ SJ J
      rw [hSJL] at h; rw [hSJR]; exact h
    · change lft hh.2 ∈ SJ J at h
      change rgt hh.1 ∈ SJ J
      rw [hSJL] at h; rw [hSJR]
      exact hJ _ _ ((hH hh).1 hhH).2.1 h
  have hIS : ∀ S, Opt edges σ S → ∀ i j, R i j → lft j ∈ S → lft i ∈ S := by
    intro S hSo
    have hb := ((hoptS S).1 hSo).2
    have h9 := hasse_gen R hrefl htr has (Finset.univ.filter (fun i => lft i ∈ S)) (by
      intro i j hne hij hcov hj
      rw [Finset.mem_filter] at hj ⊢
      have hmem : (i, j) ∈ H := (hH (i, j)).2 ⟨hne, hij, hcov⟩
      have hed : (lft j, rgt i) ∈ edges := (hedge _).2 (Or.inr ⟨(i, j), hmem, rfl⟩)
      exact ⟨Finset.mem_univ _, (hb i).2 (hSo.1 _ hed hj.2)⟩)
    intro i j hij hj
    have h3 := h9 i j hij (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩)
    rw [Finset.mem_filter] at h3
    exact h3.2
  have hF4 : ∀ S, Opt edges σ S → SJ (Finset.univ.filter (fun i => lft i ∈ S)) = S := by
    intro S hSo
    have hb := ((hoptS S).1 hSo).2
    ext x
    rcases hcases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hSJL, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    · rw [hSJR, Finset.mem_filter, ← hb i]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hpat : ∀ i (S : Finset (Fin (t + t))), (∀ j, lft j ∈ S ↔ rgt j ∈ S) →
      (v i ∉ symmDiff S left ↔ (lft (p i) ∈ S ↔ i ∉ flip)) := by
    intro i S hb
    rw [hvdef, Finset.mem_symmDiff]
    have h1 := hll (p i)
    have h2 := hrl (p i)
    have h3 := hb (p i)
    by_cases hf : i ∈ flip
    · rw [if_pos hf]; tauto
    · rw [if_neg hf]; tauto
  have hbip : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left := by
    intro z hz
    rcases (hedge z).1 hz with ⟨i, rfl⟩ | ⟨hh, _, rfl⟩
    · exact ⟨hll i, hrl i⟩
    · exact ⟨hll _, hrl _⟩
  have hopt : ∀ T : Finset (Fin (t + t)), ((∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧
      ∀ U : Finset (Fin (t + t)), (∀ z ∈ edges, z.1 ∈ U ∨ z.2 ∈ U) → T.sum w ≤ U.sum w) ↔
      Opt edges σ (symmDiff T left) := by
    intro T
    rw [hσdef]
    exact opt_iff edges left w hbip T
  refine ⟨edges, left, v, w, hecard.trans hbud, hbip, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hvdef, hvdef] at hij
    by_cases hi : i ∈ flip <;> by_cases hj : j ∈ flip
    · rw [if_pos hi, if_pos hj] at hij; exact hp (hr_inj hij)
    · rw [if_pos hi, if_neg hj] at hij; exact absurd hij.symm (hlr _ _)
    · rw [if_neg hi, if_pos hj] at hij; exact absurd hij (hlr _ _)
    · rw [if_neg hi, if_neg hj] at hij; exact hp (hl_inj hij)
  · intro i
    rw [hvdef]
    by_cases hi : i ∈ flip
    · rw [if_pos hi, hwr, hW1]
    · rw [if_neg hi, hwl, hW1]
  · intro j
    rcases hcases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hwl]; exact hW2 i
    · rw [hwr]; exact hW2 i
  · intro X C hC
    obtain ⟨I, hI, hcard⟩ := hcnt X
    rw [← hcard]
    refine Finset.card_nbij' (fun T => Finset.univ.filter (fun i => lft i ∈ symmDiff T left))
      (fun J => symmDiff (SJ J) left) ?_ ?_ ?_ ?_
    · intro T hT
      have hT' := (hC T).1 (Finset.mem_coe.1 hT)
      have hSo := (hopt T).1 ⟨hT'.1, hT'.2.2⟩
      have hb := ((hoptS _).1 hSo).2
      rw [Finset.mem_coe, hI]
      refine ⟨fun i j hij hj => ?_, fun i => ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hIS _ hSo i j hij hj.2⟩
      · have h5 := hpat i _ hb
        rw [symmDiff_symmDiff_cancel_right] at h5
        rw [hT'.2.1 i, h5, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
    · intro J hJ
      have hJ' := (hI J).1 (Finset.mem_coe.1 hJ)
      have hSo := hSJopt J hJ'.1
      have hb := ((hoptS _).1 hSo).2
      rw [Finset.mem_coe, hC]
      have hopt' := hopt (symmDiff (SJ J) left)
      rw [symmDiff_symmDiff_cancel_right] at hopt'
      have h3 := hopt'.2 hSo
      refine ⟨h3.1, fun i => ?_, h3.2⟩
      rw [hpat i _ hb, hSJL]
      exact hJ'.2 i
    · intro T hT
      have hT' := (hC T).1 (Finset.mem_coe.1 hT)
      have hSo := (hopt T).1 ⟨hT'.1, hT'.2.2⟩
      show symmDiff (SJ (Finset.univ.filter (fun i => lft i ∈ symmDiff T left))) left = T
      rw [hF4 _ hSo, symmDiff_symmDiff_cancel_right]
    · intro J hJ
      show Finset.univ.filter
        (fun i => lft i ∈ symmDiff (symmDiff (SJ J) left) left) = J
      rw [symmDiff_symmDiff_cancel_right]
      ext i
      rw [Finset.mem_filter, hSJL]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

end PEqualNP.Outside.L_lib_2673

namespace PEqualNP.Outside.L_lib_2673

theorem mem_filt {α : Type} [Fintype α] (P : α → Prop) {dp : DecidablePred P} (x : α) :
    x ∈ @Finset.filter α P dp Finset.univ ↔ P x := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem filt_eq {α : Type} [Fintype α] (P : α → Prop) {dp : DecidablePred P} (X : Finset α) :
    (@Finset.filter α P dp Finset.univ) = X ↔ ∀ i, i ∈ X ↔ P i := by
  constructor
  · intro h i
    rw [← h]
    exact mem_filt P i
  · intro h
    ext i
    rw [h]
    exact mem_filt P i

end PEqualNP.Outside.L_lib_2673

theorem PEqualNP.Outside.L_lib_2673 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let host := fun (n k e : Nat) (a : Fin n → Nat) (m : Finset (Fin n) → Nat) =>
    ∃ (d : Nat) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (v : Fin n → Fin d) (w : Fin d → Nat),
      d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
      Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
      ∀ X : Finset (Fin n),
        let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
          hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
          ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X
  ∀ (n k e : Nat) (a : Fin n → Nat) (m : Finset (Fin n) → Nat),
    (∀ i, 0 < a i) → (∀ X, 0 < m X) →
    (host n k e a m ↔
      ∃ (t : Nat) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
          (flip : Finset (Fin n)),
        (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
        (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
        (∀ i j, R (p i) (p j) → i = j) ∧ 2 * t ≤ k ∧
        t + ((Finset.univ : Finset (Fin t × Fin t)).filter (fun z =>
          z.1 ≠ z.2 ∧ R z.1 z.2 ∧
          ∀ j, R z.1 j → R j z.2 → j = z.1 ∨ j = z.2)).card ≤ e ∧
        ∀ X : Finset (Fin n),
          ((Finset.univ : Finset (Finset (Fin t))).filter (fun T =>
            (∀ i j, R i j → j ∈ T → i ∈ T) ∧
            (Finset.univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))) = X)).card = m X)) := by
  dsimp only
  intro n k e a m ha hm
  constructor
  · rintro ⟨d, edges, left, v, w, hd, he, hbip, hv, hwa, hw, hX⟩
    have hc : ∀ X : Finset (Fin n), ∃ C : Finset (Finset (Fin d)),
        (∀ T, T ∈ C ↔ (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧ (∀ i, i ∈ X ↔ v i ∉ T) ∧
          ∀ U : Finset (Fin d), (∀ z ∈ edges, z.1 ∈ U ∨ z.2 ∈ U) → T.sum w ≤ U.sum w) ∧
        C.card = m X := fun X => ⟨_, fun T => by
          exact (PEqualNP.Outside.L_lib_2673.mem_filt _ T).trans
            ⟨fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).1 h.2.1, h.2.2⟩,
            fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).2 h.2.1, h.2.2⟩⟩, hX X⟩
    obtain ⟨t, R, p, flip, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      PEqualNP.Outside.L_lib_2673.forward edges left v w hbip hw m hm hc
    refine ⟨t, R, p, flip, h1, h2, h3, h4, h5, by omega, ?_, ?_⟩
    · exact (h7 _ (fun z => by
        exact PEqualNP.Outside.L_lib_2673.mem_filt _ z)).trans he
    · intro X
      exact h8 X _ (fun T => by
        exact (PEqualNP.Outside.L_lib_2673.mem_filt _ T).trans
          ⟨fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).1 h.2⟩,
          fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).2 h.2⟩⟩)
  · rintro ⟨t, R, p, flip, h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨edges, left, v, w, g1, g2, g3, g4, g5, g6⟩ :=
      PEqualNP.Outside.L_lib_2673.backward a m ha R p flip h1 h2 h3 h4 _ (fun z => by
        exact PEqualNP.Outside.L_lib_2673.mem_filt _ z) h7
        (fun X => ⟨_, fun T => by
          exact (PEqualNP.Outside.L_lib_2673.mem_filt _ T).trans
            ⟨fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).1 h.2⟩,
            fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).2 h.2⟩⟩, h8 X⟩)
    refine ⟨t + t, edges, left, v, w, by omega, g1, g2, g3, g4, g5, fun X => ?_⟩
    exact g6 X _ (fun T => by
      exact (PEqualNP.Outside.L_lib_2673.mem_filt _ T).trans
        ⟨fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).1 h.2.1, h.2.2⟩,
        fun h => ⟨h.1, (PEqualNP.Outside.L_lib_2673.filt_eq _ _).2 h.2.1, h.2.2⟩⟩)
