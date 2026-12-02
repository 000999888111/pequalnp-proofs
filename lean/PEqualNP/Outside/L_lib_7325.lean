import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7325 : ∀ (n d : ℕ) (A : Fin n → Fin n → ZMod 2),
  (∀ i1 j1 : Fin n, A i1 j1 = A j1 i1) →
  (∀ c : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun k : Fin n => A k c ≠ (0 : ZMod 2))).card ≤ d) →
  let colSpace : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun col : Fin n => fun row : Fin n => A row col))
  let r : ℕ := Module.finrank (ZMod 2) colSpace
  let activeVerts : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun u : Fin n => ∃ v : Fin n, A u v ≠ (0 : ZMod 2))
  let nonzeroPairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p : Fin n × Fin n => A p.1 p.2 ≠ (0 : ZMod 2))
  let upperPairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ A q.1 q.2 ≠ (0 : ZMod 2))
  (∃ S : Finset (Fin n),
    S.card ≤ r * d ∧
    (∀ w : Fin n → ZMod 2, w ∈ colSpace → ∀ x : Fin n, w x ≠ (0 : ZMod 2) → x ∈ S) ∧
    (∀ a b : Fin n, A a b ≠ (0 : ZMod 2) → a ∈ S ∧ b ∈ S)) ∧
  activeVerts.card ≤ r * d ∧
  nonzeroPairs.card ≤ r * d * d ∧
  ((∀ t : Fin n, A t t = (0 : ZMod 2)) → 2 * upperPairs.card ≤ r * d * d) := by
  classical
  intro n d A hsym hcol colSpace r activeVerts nonzeroPairs upperPairs
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2)
    (Set.range (fun col : Fin n => fun row : Fin n => A row col))
  let B : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v ∈ b)
  have hB : (B : Set (Fin n → ZMod 2)) = b := by
    ext v; simp [B]
  have hBr : B.card = r := by
    have h := finrank_span_finset_eq_card (R := ZMod 2) (s := B) (by rw [hB]; exact hbli)
    rw [hB, hbspan] at h
    exact h.symm
  let S : Finset (Fin n) := B.biUnion (fun v => Finset.univ.filter (fun x => v x ≠ 0))
  have hScard : S.card ≤ r * d := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [← hBr]
    refine (Finset.sum_le_card_nsmul _ _ d ?_).trans (by simp)
    intro v hv
    have hvb : v ∈ b := by simpa [B] using hv
    obtain ⟨c, rfl⟩ := hbsub hvb
    exact hcol c
  have hSupp : ∀ w : Fin n → ZMod 2, w ∈ colSpace → ∀ x : Fin n, w x ≠ (0 : ZMod 2) → x ∈ S := by
    intro w hw
    have hw' : w ∈ Submodule.span (ZMod 2) b := by rw [hbspan]; exact hw
    clear hw
    induction hw' using Submodule.span_induction with
    | mem v hv =>
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨v, by simpa [B] using hv, by simpa using hx⟩
    | zero => intro x hx; exact absurd rfl hx
    | add u v _ _ hu hv =>
      intro x hx
      by_cases h : u x = 0
      · apply hv x; simpa [h] using hx
      · exact hu x h
    | smul c u _ hu =>
      intro x hx
      apply hu x
      intro h; apply hx; simp [h]
  have hcolmem : ∀ c : Fin n, (fun row : Fin n => A row c) ∈ colSpace := fun c =>
    Submodule.subset_span ⟨c, rfl⟩
  have hPairs : ∀ a b : Fin n, A a b ≠ (0 : ZMod 2) → a ∈ S ∧ b ∈ S := by
    intro a b' h
    refine ⟨hSupp _ (hcolmem b') a h, hSupp _ (hcolmem a) b' ?_⟩
    rw [hsym]; exact h
  have hNZ : nonzeroPairs.card ≤ r * d * d := by
    have hsub : nonzeroPairs ⊆ S.biUnion
        (fun c => (Finset.univ.filter (fun a => A a c ≠ 0)).image (fun a => (a, c))) := by
      intro p hp
      have hp' : A p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_biUnion.mpr ⟨p.2, (hPairs _ _ hp').2, ?_⟩
      exact Finset.mem_image.mpr ⟨p.1, by simpa using hp', rfl⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ d ?_).trans ?_
    · intro c _
      exact Finset.card_image_le.trans (hcol c)
    · simp only [smul_eq_mul]
      exact Nat.mul_le_mul_right d hScard
  refine ⟨⟨S, hScard, hSupp, hPairs⟩, ?_, hNZ, ?_⟩
  · refine (Finset.card_le_card ?_).trans hScard
    intro u hu
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
    exact (hPairs u v hv).1
  · intro _
    have hinj : Function.Injective (Prod.swap : Fin n × Fin n → Fin n × Fin n) :=
      Prod.swap_injective
    have hdisj : Disjoint upperPairs (upperPairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro q hq hq2
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq2
      have h1 := (Finset.mem_filter.mp hq).2.1
      have h2 := (Finset.mem_filter.mp hp).2.1
      subst hpq
      simp only [Prod.fst_swap, Prod.snd_swap] at h1
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hsub : upperPairs ∪ upperPairs.image Prod.swap ⊆ nonzeroPairs := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [hsym]; exact (Finset.mem_filter.mp hp).2.2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at this
    omega
