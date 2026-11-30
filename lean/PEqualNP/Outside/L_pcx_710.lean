import PEqualNP.Defs
import PEqualNP.Defs.ProofComplexityLin

namespace PEqualNP.Outside.L_pcx_710
open PEqualNP.ProofComplexity

theorem sat_mono {n : Nat} (A B : LinClause (Fin n)) (h : A ⊆ B) (a : Fin n → Bool)
    (hA : LinClauseSat a A) : LinClauseSat a B := by
  obtain ⟨q, hq, hs⟩ := hA
  exact ⟨q, h hq, hs⟩

theorem res_eq {n : Nat} (D : LinClause (Fin n)) (f : Finset (Fin n)) :
    IsLinResolvent (insert (f, false) D) (insert (f, true) D) D := by
  refine ⟨f, by simp, by simp, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  constructor
  · intro hx
    by_cases h1 : x = (f, false)
    · subst h1; exact Or.inr ⟨by simp, Or.inr hx⟩
    · exact Or.inl ⟨h1, Or.inr hx⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact absurd h2 h1
    · exact h2
    · exact absurd h2 h1
    · exact h2

theorem main (r : Nat) : ∀ {n : Nat} (p : Fin r → Finset (Fin n))
    (F : Set (LinClause (Fin n))) (pi : List (LinClause (Fin n))) (D : LinClause (Fin n)),
    IsLinDerivation F pi →
    (∀ s : Fin r → Bool, ∃ C ∈ pi, ∀ a : Fin n → Bool, LinClauseSat a C →
      LinClauseSat a (D ∪ Finset.image (fun i : Fin r => (p i, s i)) Finset.univ)) →
    ∃ delta : List (LinClause (Fin n)),
      IsLinDerivation F (delta ++ pi) ∧ D ∈ delta ∧ delta.length ≤ 2 ^ (r + 1) - 1 := by
  induction r with
  | zero =>
    intro n p F pi D hd hs
    obtain ⟨C, hC, hI⟩ := hs (fun i => i.elim0)
    refine ⟨[D], ?_, by simp, by simp⟩
    refine IsLinDerivation.weak hd hC ?_
    intro a ha
    have := hI a ha
    simpa using this
  | succ r ih =>
    intro n p F pi D hd hs
    have key : ∀ (b : Bool) (pi' : List (LinClause (Fin n))), IsLinDerivation F pi' →
        pi ⊆ pi' → ∃ delta : List (LinClause (Fin n)),
          IsLinDerivation F (delta ++ pi') ∧ insert (p (Fin.last r), b) D ∈ delta ∧
          delta.length ≤ 2 ^ (r + 1) - 1 := by
      intro b pi' hd' hsub
      refine ih (fun j => p j.castSucc) F pi' _ hd' ?_
      intro s'
      obtain ⟨C, hC, hI⟩ := hs (Fin.snoc (α := fun _ => Bool) s' b)
      refine ⟨C, hsub hC, fun a ha => sat_mono _ _ ?_ a (hI a ha)⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert] at hx ⊢
      rcases hx with hx | ⟨i, rfl⟩
      · exact Or.inl (Or.inr hx)
      · induction i using Fin.lastCases with
        | last => exact Or.inl (Or.inl (by simp))
        | cast j => exact Or.inr ⟨j, by simp⟩
    obtain ⟨d1, h1, m1, l1⟩ := key false pi hd (fun _ h => h)
    obtain ⟨d2, h2, m2, l2⟩ := key true (d1 ++ pi) h1 (fun _ h => List.mem_append_right _ h)
    refine ⟨D :: (d2 ++ d1), ?_, by simp, ?_⟩
    · have := IsLinDerivation.res (R := D) h2
        (List.mem_append_right _ (List.mem_append_left _ m1))
        (List.mem_append_left _ m2) (res_eq D (p (Fin.last r)))
      simpa [List.append_assoc] using this
    · have : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
      have hp : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      simp only [List.length_cons, List.length_append]
      omega

end PEqualNP.Outside.L_pcx_710

theorem PEqualNP.Outside.L_pcx_710 : ∀ (n r : Nat) (p : Fin r → Finset (Fin n))
  (F : Set (PEqualNP.ProofComplexity.LinClause (Fin n)))
  (pi : List (PEqualNP.ProofComplexity.LinClause (Fin n)))
  (D : PEqualNP.ProofComplexity.LinClause (Fin n)),
  PEqualNP.ProofComplexity.IsLinDerivation F pi →
  (∀ s : Fin r → Bool,
    ∃ C ∈ pi, ∀ a : Fin n → Bool,
      PEqualNP.ProofComplexity.LinClauseSat a C →
      PEqualNP.ProofComplexity.LinClauseSat a
        (D ∪ Finset.image (fun i : Fin r => (p i, s i)) Finset.univ)) →
  ∃ delta : List (PEqualNP.ProofComplexity.LinClause (Fin n)),
    PEqualNP.ProofComplexity.IsLinDerivation F (delta ++ pi) ∧
      D ∈ delta ∧ delta.length ≤ 2 ^ (r + 1) - 1 := by
  intro n r p F pi D hd hs
  exact PEqualNP.Outside.L_pcx_710.main r p F pi D hd hs
