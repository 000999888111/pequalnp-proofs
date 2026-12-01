import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_711_aux

open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

inductive KStep (V : Type) where
  | ax : Clause V → KStep V
  | wk : ℕ → KStep V
  | ai : ℕ → ℕ → KTerm V → KTerm V → KStep V
  | ae : ℕ → KTerm V → KTerm V → KStep V
  | cut : ℕ → ℕ → KTerm V → KStep V

def chkK {V : Type} [DecidableEq V] (k : ℕ) (ax : Clause V → Bool) :
    List (KLine V × KStep V) → Bool
  | [] => true
  | (R, .ax C) :: t => ax C && decide (kLineOfClause C = R) && decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .wk i) :: t => decide (i < t.length) && decide ((t.map Prod.fst).getD i ∅ ⊆ R) &&
      decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .ai i j T₁ T₂) :: t => decide (i < t.length) && decide (j < t.length) &&
      decide (T₁ ∈ (t.map Prod.fst).getD i ∅ ∧ T₂ ∈ (t.map Prod.fst).getD j ∅ ∧
        R = (((t.map Prod.fst).getD i ∅).erase T₁ ∪ ((t.map Prod.fst).getD j ∅).erase T₂) ∪ {T₁ ∪ T₂}) &&
      decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .ae i T T') :: t => decide (i < t.length) &&
      decide (T ∈ (t.map Prod.fst).getD i ∅ ∧ T' ⊆ T ∧ T'.Nonempty ∧
        R = ((t.map Prod.fst).getD i ∅).erase T ∪ {T'}) && chkK k ax t
  | (R, .cut i j T) :: t => decide (i < t.length) && decide (j < t.length) &&
      decide (T ∈ (t.map Prod.fst).getD i ∅ ∧ T.Nonempty ∧
        (∀ l ∈ T, ({(l.1, !l.2)} : KTerm V) ∈ (t.map Prod.fst).getD j ∅) ∧
        R = ((t.map Prod.fst).getD i ∅).erase T ∪
          ((t.map Prod.fst).getD j ∅ \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))) && chkK k ax t

theorem chkK_sound {V : Type} [DecidableEq V] (k : ℕ) (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkK k ax l = true → IsResKDerivation k ((fun C => kLineOfClause C) '' F) (l.map Prod.fst)
  | [], _ => IsResKDerivation.nil
  | (R, .ax C) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ht⟩ := h
    exact IsResKDerivation.ax (chkK_sound k F ax hax t ht) ⟨C, hax C h1, h2⟩ h3
  | (R, .wk i) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, h1⟩, h2⟩, ht⟩ := h
    exact IsResKDerivation.weak (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi)) h1 h2
  | (R, .ai i j T₁ T₂) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, h4⟩, ht⟩ := h
    exact IsResKDerivation.andIntro (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨T₁, T₂, h1, h2, h3⟩ h4
  | (R, .ae i T T') :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, h1, h2, h3, h4⟩, ht⟩ := h
    exact IsResKDerivation.andElim (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      ⟨T, T', h1, h2, h3, h4⟩
  | (R, .cut i j T) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3, h4⟩, ht⟩ := h
    exact IsResKDerivation.cut (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨T, h1, h2, h3, h4⟩

def axPHP (m n : ℕ) (C : Clause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, C = Finset.univ.image (fun j : Fin n => ((i, j), true))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧ C = {((i, j), false), ((i', j), false)})

theorem axPHP_sound (m n : ℕ) : ∀ C, axPHP m n C = true → C ∈ PHP m n := by
  intro C h
  simp only [axPHP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hC⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, i', j, hne, hC⟩

def cert : List (KLine (Fin 4 × Fin 3) × KStep (Fin 4 × Fin 3)) := [
  (∅, .cut 2 0 {((1, 1), false), ((2, 1), false)}),
  ({{((1, 1), true)}, {((2, 1), true)}}, .cut 0 12 {((1, 0), false), ((2, 0), false)}),
  ({{((1, 0), false), ((2, 0), false)}, {((1, 1), true)}, {((2, 1), true)}}, .cut 2 7 {((1, 2), false), ((2, 2), false)}),
  ({{((1, 1), false), ((2, 1), false)}}, .cut 21 0 {((0, 1), false), ((3, 1), false)}),
  ({{((0, 1), true)}, {((3, 1), true)}}, .cut 1 2 {((1, 0), false), ((2, 0), false)}),
  ({{((1, 0), false), ((2, 0), false)}, {((1, 2), false), ((2, 2), false)}}, .cut 22 2 {((0, 0), false), ((3, 0), false)}),
  ({{((0, 1), true)}, {((1, 0), false), ((2, 0), false)}, {((3, 1), true)}}, .cut 21 13 {((0, 0), false), ((3, 0), false)}),
  ({{((0, 1), true)}, {((1, 0), true)}, {((2, 0), true)}, {((3, 1), true)}}, .cut 1 4 {((1, 2), false), ((2, 2), false)}),
  ({{((0, 0), true)}, {((1, 2), false), ((2, 2), false)}, {((3, 0), true)}}, .cut 13 9 {((0, 2), false), ((3, 2), false)}),
  ({{((0, 1), true)}, {((1, 2), false), ((2, 2), false)}, {((3, 1), true)}}, .cut 12 6 {((0, 2), false), ((3, 2), false)}),
  ({{((1, 1), true)}, {((1, 2), true)}, {((2, 1), true)}, {((2, 2), true)}}, .cut 39 0 {((2, 0), true)}),
  ({{((1, 1), true)}, {((1, 2), true)}, {((2, 0), false)}}, .cut 39 33 {((1, 0), true)}),
  ({{((1, 0), true)}, {((1, 2), true)}, {((2, 0), true)}, {((2, 2), true)}}, .cut 37 0 {((2, 1), true)}),
  ({{((1, 0), true)}, {((1, 2), true)}, {((2, 1), false)}}, .cut 37 25 {((1, 1), true)}),
  ({{((1, 0), true)}, {((1, 1), true)}, {((2, 0), true)}, {((2, 1), true)}}, .cut 35 0 {((2, 2), true)}),
  ({{((1, 0), true)}, {((1, 1), true)}, {((2, 2), false)}}, .cut 35 17 {((1, 2), true)}),
  ({{((0, 1), true)}, {((0, 2), true)}, {((3, 1), true)}, {((3, 2), true)}}, .cut 32 0 {((3, 0), true)}),
  ({{((0, 1), true)}, {((0, 2), true)}, {((3, 0), false)}}, .cut 34 28 {((0, 0), true)}),
  ({{((0, 0), true)}, {((0, 2), true)}, {((3, 0), true)}, {((3, 2), true)}}, .cut 30 0 {((3, 1), true)}),
  ({{((0, 0), true)}, {((0, 2), true)}, {((3, 1), false)}}, .cut 32 20 {((0, 1), true)}),
  ({{((0, 0), true)}, {((0, 1), true)}, {((3, 0), true)}, {((3, 1), true)}}, .cut 28 0 {((3, 2), true)}),
  ({{((0, 0), true)}, {((0, 1), true)}, {((3, 2), false)}}, .cut 30 12 {((0, 2), true)}),
  ({{((0, 2), false), ((3, 2), false)}, {((1, 2), false), ((2, 2), false)}}, .ai 1 0 {((0, 2), false)} {((3, 2), false)}),
  ({{((1, 2), false), ((2, 2), false)}, {((3, 2), false)}}, .ai 8 7 {((1, 2), false)} {((2, 2), false)}),
  ({{((0, 2), false)}, {((1, 2), false), ((2, 2), false)}}, .ai 11 10 {((1, 2), false)} {((2, 2), false)}),
  ({{((0, 1), false), ((3, 1), false)}, {((1, 1), false), ((2, 1), false)}}, .ai 1 0 {((0, 1), false)} {((3, 1), false)}),
  ({{((1, 1), false), ((2, 1), false)}, {((3, 1), false)}}, .ai 11 10 {((1, 1), false)} {((2, 1), false)}),
  ({{((0, 1), false)}, {((1, 1), false), ((2, 1), false)}}, .ai 14 13 {((1, 1), false)} {((2, 1), false)}),
  ({{((0, 0), false), ((3, 0), false)}, {((1, 0), false), ((2, 0), false)}}, .ai 1 0 {((0, 0), false)} {((3, 0), false)}),
  ({{((1, 0), false), ((2, 0), false)}, {((3, 0), false)}}, .ai 14 13 {((1, 0), false)} {((2, 0), false)}),
  ({{((0, 0), false)}, {((1, 0), false), ((2, 0), false)}}, .ai 17 16 {((1, 0), false)} {((2, 0), false)}),
  ({{((2, 2), false)}, {((3, 2), false)}}, .ax {((2, 2), false), ((3, 2), false)}),
  ({{((1, 2), false)}, {((3, 2), false)}}, .ax {((1, 2), false), ((3, 2), false)}),
  ({{((1, 2), false)}, {((2, 2), false)}}, .ax {((1, 2), false), ((2, 2), false)}),
  ({{((0, 2), false)}, {((3, 2), false)}}, .ax {((0, 2), false), ((3, 2), false)}),
  ({{((0, 2), false)}, {((2, 2), false)}}, .ax {((0, 2), false), ((2, 2), false)}),
  ({{((0, 2), false)}, {((1, 2), false)}}, .ax {((0, 2), false), ((1, 2), false)}),
  ({{((2, 1), false)}, {((3, 1), false)}}, .ax {((2, 1), false), ((3, 1), false)}),
  ({{((1, 1), false)}, {((3, 1), false)}}, .ax {((1, 1), false), ((3, 1), false)}),
  ({{((1, 1), false)}, {((2, 1), false)}}, .ax {((1, 1), false), ((2, 1), false)}),
  ({{((0, 1), false)}, {((3, 1), false)}}, .ax {((0, 1), false), ((3, 1), false)}),
  ({{((0, 1), false)}, {((2, 1), false)}}, .ax {((0, 1), false), ((2, 1), false)}),
  ({{((0, 1), false)}, {((1, 1), false)}}, .ax {((0, 1), false), ((1, 1), false)}),
  ({{((2, 0), false)}, {((3, 0), false)}}, .ax {((2, 0), false), ((3, 0), false)}),
  ({{((1, 0), false)}, {((3, 0), false)}}, .ax {((1, 0), false), ((3, 0), false)}),
  ({{((1, 0), false)}, {((2, 0), false)}}, .ax {((1, 0), false), ((2, 0), false)}),
  ({{((0, 0), false)}, {((3, 0), false)}}, .ax {((0, 0), false), ((3, 0), false)}),
  ({{((0, 0), false)}, {((2, 0), false)}}, .ax {((0, 0), false), ((2, 0), false)}),
  ({{((0, 0), false)}, {((1, 0), false)}}, .ax {((0, 0), false), ((1, 0), false)}),
  ({{((3, 0), true)}, {((3, 1), true)}, {((3, 2), true)}}, .ax {((3, 0), true), ((3, 1), true), ((3, 2), true)}),
  ({{((2, 0), true)}, {((2, 1), true)}, {((2, 2), true)}}, .ax {((2, 0), true), ((2, 1), true), ((2, 2), true)}),
  ({{((1, 0), true)}, {((1, 1), true)}, {((1, 2), true)}}, .ax {((1, 0), true), ((1, 1), true), ((1, 2), true)}),
  ({{((0, 0), true)}, {((0, 1), true)}, {((0, 2), true)}}, .ax {((0, 0), true), ((0, 1), true), ((0, 2), true)})
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : chkK 2 (axPHP 4 3) cert = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hm : (∅ : KLine (Fin 4 × Fin 3)) ∈ cert.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hl : (cert.map Prod.fst).length ≤ 53 := by decide +kernel

end PEqualNP.Outside.L_pcx_711_aux

theorem PEqualNP.Outside.L_pcx_711 : ∃ π : List (PEqualNP.ProofComplexity.KLine (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsResKRefutation 2 (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 53 := by
  exact ⟨PEqualNP.Outside.L_pcx_711_aux.cert.map Prod.fst, ⟨PEqualNP.Outside.L_pcx_711_aux.chkK_sound 2 _ (PEqualNP.Outside.L_pcx_711_aux.axPHP 4 3) (PEqualNP.Outside.L_pcx_711_aux.axPHP_sound 4 3) _ PEqualNP.Outside.L_pcx_711_aux.hc, PEqualNP.Outside.L_pcx_711_aux.hm⟩, PEqualNP.Outside.L_pcx_711_aux.hl⟩
