import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2912_aux

abbrev E (m : Nat) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m} (e : E m) : Finset (Fin m) := {e.val.1,e.val.2}

theorem cardEnds {m} (e : E m) : (ends e).card = 2 :=
  Finset.card_pair (ne_of_lt e.property)

theorem leEnds {m} {e f : E m} (h : ends e ⊆ ends f) : e = f := by
  have h₁ := h (show e.val.1 ∈ ends e by simp [ends])
  have h₂ := h (show e.val.2 ∈ ends e by simp [ends])
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  have := e.property
  have := f.property
  apply Subtype.ext
  apply Prod.ext <;> grind

theorem extend {m k} (I O : Finset (Fin m)) (dis : Disjoint I O)
    (hi : I.card ≤ k) (ho : k + O.card ≤ m) :
    ∃ S : Finset (Fin m), I ⊆ S ∧ S ⊆ Oᶜ ∧ S.card = k :=
  Finset.exists_subsuperset_card_eq (n := k)
    (fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis hx)) hi
    (by rw [Finset.card_compl,Fintype.card_fin]; omega)

def left : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]
def right : Fin 8 → Fin 5 := ![1,2,3,4,2,3,4,1]

def allMasks {m} (k : Nat) (label : Fin 8 ↪ E m) :=
  ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin 5 → Fin 3, ∀ i,
    col (left i) = col (right i) ↔ ends (label i) ⊆ S

theorem closure {m k} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (label : Fin 8 ↪ E m) (hall : allMasks k label) (a b c : Fin 8)
    (ht : ∀ f : Fin 5 → Fin 3, f (left a) = f (right a) → f (left b) = f (right b) →
      f (left c) = f (right c)) :
    ends (label c) ⊆ ends (label a) ∪ ends (label b) := by
  classical
  intro x hx
  by_contra hnot
  let I := ends (label a) ∪ ends (label b)
  have hdis : Disjoint I {x} := Finset.disjoint_singleton_right.mpr hnot
  obtain ⟨S,hi,ho,hs⟩ := extend (k := k) I {x} hdis
    ((Finset.card_union_le _ _).trans (by rw [cardEnds,cardEnds]; exact hk)) (by simp; omega)
  obtain ⟨f,hf⟩ := hall _ hs
  have ha := (hf a).2 (Finset.subset_union_left.trans hi)
  have hb := (hf b).2 (Finset.subset_union_right.trans hi)
  exact Finset.mem_compl.mp (ho ((hf c).1 (ht f ha hb) hx)) (Finset.mem_singleton_self x)

theorem overlap {m} {a b c : E m} (ne : a ≠ c) (h : ends a ⊆ ends b ∪ ends c) :
    ¬ Disjoint (ends a) (ends b) := by
  intro dis
  apply ne
  apply leEnds
  intro x hx
  exact (Finset.mem_union.mp (h hx)).resolve_left (Finset.disjoint_left.mp dis hx)

theorem grow {m} (U : Finset (Fin m)) {a b : E m} (ha : ends a ⊆ U)
    (hd : ¬ Disjoint (ends a) (ends b)) : (U ∪ ends b).card ≤ U.card+1 := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  have pos := Finset.card_pos.mpr (show (U ∩ ends b).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨ha hx,hy⟩⟩)
  have := Finset.card_union_add_card_inter U (ends b)
  rw [cardEnds] at this
  omega

theorem impossible (c : Fin 5 → Fin 3) :
    ¬ (∀ i : Fin 8, c (left i) = c (right i) ↔ i = 4) := by
  intro h
  have ne (i : Fin 8) (hi : i ≠ 4) := (h i).not.mpr hi
  have he : c 1 = c 2 := (h 4).mpr rfl
  have h₀ : c 0 ≠ c 1 := ne 0 (by decide)
  have h₁ : c 0 ≠ c 3 := ne 2 (by decide)
  have h₂ : c 0 ≠ c 4 := ne 3 (by decide)
  have h₃ : c 2 ≠ c 3 := ne 5 (by decide)
  have h₄ : c 3 ≠ c 4 := ne 6 (by decide)
  have h₅ : c 4 ≠ c 1 := ne 7 (by decide)
  have small : ∀ a b d e : Fin 3, a ≠ b → a ≠ d → a ≠ e → b ≠ d → d ≠ e → e ≠ b → False := by
    intro a b d e
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> decide
  exact small _ _ _ _ h₀ h₁ h₂ (he ▸ h₃) h₄ h₅

theorem obstruction {m k} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (label : Fin 8 ↪ E m) (hall : allMasks k label) : False := by
  classical
  let e (i : Fin 8) := ends (label i)
  have cl := closure hk hm label hall
  have h01 : ¬ Disjoint (e 0) (e 1) := overlap
    (show label 0 ≠ label 4 from label.injective.ne (by decide))
    (cl 1 4 0 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  have h12 : ¬ Disjoint (e 1) (e 2) := overlap
    (show label 1 ≠ label 5 from label.injective.ne (by decide))
    (cl 2 5 1 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  have h23 : ¬ Disjoint (e 2) (e 3) := overlap
    (show label 2 ≠ label 6 from label.injective.ne (by decide))
    (cl 3 6 2 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  let U := ((e 0 ∪ e 1) ∪ e 2) ∪ e 3
  have hU : U.card ≤ 5 := by
    have g₁ := grow (e 0) Finset.Subset.rfl h01
    have g₂ := grow (e 0 ∪ e 1) Finset.subset_union_right h12
    have g₃ := grow ((e 0 ∪ e 1) ∪ e 2) Finset.subset_union_right h23
    have hh : (e 0).card = 2 := cardEnds _
    change (((e 0 ∪ e 1) ∪ e 2) ∪ e 3).card ≤ 5
    change (e 0 ∪ e 1).card ≤ (e 0).card+1 at g₁
    change ((e 0 ∪ e 1) ∪ e 2).card ≤ (e 0 ∪ e 1).card+1 at g₂
    change (((e 0 ∪ e 1) ∪ e 2) ∪ e 3).card ≤ ((e 0 ∪ e 1) ∪ e 2).card+1 at g₃
    omega
  have s₀ : e 0 ⊆ U := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have s₁ : e 1 ⊆ U := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have s₂ : e 2 ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have s₃ : e 3 ⊆ U := Finset.subset_union_right
  have sub (i : Fin 8) : e i ⊆ U := by
    fin_cases i
    · exact s₀
    · exact s₁
    · exact s₂
    · exact s₃
    · exact (cl 0 1 4 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₀ s₁)
    · exact (cl 1 2 5 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₁ s₂)
    · exact (cl 2 3 6 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₂ s₃)
    · exact (cl 3 0 7 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₃ s₀)
  let O := U \ e 4
  have ho : O.card ≤ 3 := by
    have hh := Finset.card_sdiff_add_card_eq_card (sub 4)
    have h₄ : (e 4).card = 2 := cardEnds _
    dsimp only [O]
    omega
  obtain ⟨S,hin,hout,hs⟩ := extend (k := k) (e 4) O
    (Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx))
    (by change (ends _).card ≤ k; rw [cardEnds]; omega) (by omega)
  obtain ⟨c,hc⟩ := hall _ hs
  apply impossible c
  intro i
  rw [hc i]
  constructor
  · intro hi
    apply label.injective
    apply leEnds
    intro x hx
    by_contra hnot
    exact Finset.mem_compl.mp (hout (hi hx)) (Finset.mem_sdiff.mpr ⟨sub i hx,hnot⟩)
  · rintro rfl
    exact hin

end PEqualNP.Outside.L_lib_2912_aux

theorem PEqualNP.Outside.L_lib_2912 :
∀ m k : ℕ, 4 ≤ k → k+3 ≤ m →
  let K := {ij : Fin m × Fin m // ij.1 < ij.2}
  let left : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]
  let right : Fin 8 → Fin 5 := ![1,2,3,4,2,3,4,1]
  ∀ label : Fin 8 ↪ K, ∃ S : Finset (Fin m), S.card = k ∧
    ¬ ∃ col : Fin 5 → Fin 3, ∀ i : Fin 8,
      col (left i) = col (right i) ↔
        (label i).val.1 ∈ S ∧ (label i).val.2 ∈ S := by
  classical
  intro m k hk hm
  dsimp only
  intro label
  by_contra! bad
  apply L_lib_2912_aux.obstruction hk hm label
  intro S hs
  obtain ⟨c,hc⟩ := bad S hs
  refine ⟨c,fun i => (hc i).trans ?_⟩
  constructor
  · rintro ⟨ha,hb⟩ x hx
    simp [L_lib_2912_aux.ends] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro h
    exact ⟨h (by simp [L_lib_2912_aux.ends]),h (by simp [L_lib_2912_aux.ends])⟩
