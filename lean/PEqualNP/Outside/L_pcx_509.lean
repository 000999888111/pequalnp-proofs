import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace PEqualNP.Outside.L_pcx_509

private def permutationCells {n : Nat} [DecidableEq (Fin n × Fin n)] (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i => (i, π i))

private lemma mem_permutationCells {n : Nat} [DecidableEq (Fin n × Fin n)] (π : Equiv.Perm (Fin n))
    (e : Fin n × Fin n) : e ∈ permutationCells π ↔ π e.1 = e.2 := by
  constructor
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    rw [← hi]
  · intro he
    exact Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, Prod.ext rfl he⟩

private lemma matching_projections {n : Nat} [DecidableEq (Fin n × Fin n)] (π : Equiv.Perm (Fin n)) :
    Function.Surjective (fun e : {e // e ∈ permutationCells π} => e.val.1) ∧
    Function.Surjective (fun e : {e // e ∈ permutationCells π} => e.val.2) ∧
    Set.InjOn Prod.fst (permutationCells π : Set (Fin n × Fin n)) ∧
    Set.InjOn Prod.snd (permutationCells π : Set (Fin n × Fin n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨⟨(i, π i), (mem_permutationCells π _).mpr rfl⟩, rfl⟩
  · intro j
    exact ⟨⟨(π.symm j, j), (mem_permutationCells π _).mpr (π.apply_symm_apply j)⟩, rfl⟩
  · intro e he f hf h
    have he' := (mem_permutationCells π e).mp he
    have hf' := (mem_permutationCells π f).mp hf
    exact Prod.ext h (he'.symm.trans ((congrArg π h).trans hf'))
  · intro e he f hf h
    have he' := (mem_permutationCells π e).mp he
    have hf' := (mem_permutationCells π f).mp hf
    exact Prod.ext (π.injective (he'.trans (h.trans hf'.symm))) h

private lemma image_inter_subset_of_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (S T A H : Finset α)
    (hS : Set.InjOn f (S : Set α)) (hH : H ⊆ (T ∩ A) ∪ (S \ A))
    (cover : Function.Surjective (fun e : {e // e ∈ H} => f e.val)) :
    (S ∩ A).image f ⊆ (T ∩ A).image f := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨g, hg⟩, hfg⟩ := cover (f e)
  rcases Finset.mem_union.mp (hH hg) with hgA | hgS
  · exact Finset.mem_image.mpr ⟨g, hgA, hfg⟩
  · obtain ⟨hgS, hgA⟩ := Finset.mem_sdiff.mp hgS
    obtain ⟨heS, heA⟩ := Finset.mem_inter.mp he
    exact (hgA (hS hgS heS hfg ▸ heA)).elim

private lemma swap_coloring {E V : Type*} [DecidableEq E] [DecidableEq V]
    (G : SimpleGraph V) (port : E ↪ V) (fixed : V → Option (Fin 3))
    (A S T : Finset E) (left sep : Finset V) (c d : V → Fin 3)
    (hedge : ∀ v w, v ∈ left → w ∉ left → G.Adj v w → w ∈ sep)
    (hport : ∀ e, port e ∈ left ↔ e ∈ A)
    (heq : ∀ v ∈ sep, c v = d v)
    (hc : (∀ v w, G.Adj v w → c v ≠ c w) ∧
      (∀ v a, fixed v = some a → c v = a) ∧ (∀ e, e ∉ S → c (port e) = 1))
    (hd : (∀ v w, G.Adj v w → d v ≠ d w) ∧
      (∀ v a, fixed v = some a → d v = a) ∧ (∀ e, e ∉ T → d (port e) = 1)) :
    ∃ b : V → Fin 3, (∀ v w, G.Adj v w → b v ≠ b w) ∧
      (∀ v a, fixed v = some a → b v = a) ∧
      (∀ e, e ∉ (S ∩ A) ∪ (T \ A) → b (port e) = 1) := by
  refine ⟨fun v => if v ∈ left then c v else d v, ?_, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ left <;> by_cases hw : w ∈ left <;>
      simp only [if_pos, if_neg, hv, hw]
    · exact hc.1 v w hvw
    · rw [← heq w (hedge v w hv hw hvw)]
      exact hc.1 v w hvw
    · rw [← heq v (hedge w v hw hv hvw.symm)]
      exact hc.1 v w hvw
    · exact hd.1 v w hvw
  · intro v a ha
    by_cases hv : v ∈ left
    · simpa only [if_pos hv] using hc.2.1 v a ha
    · simpa only [if_neg hv] using hd.2.1 v a ha
  · intro e he
    change (if port e ∈ left then c (port e) else d (port e)) = 1
    by_cases h : port e ∈ left
    · rw [if_pos h]
      apply hc.2.2
      intro hS
      exact he (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS, (hport e).mp h⟩))
    · rw [if_neg h]
      apply hd.2.2
      intro hT
      exact he (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hT, fun hA => h ((hport e).mpr hA)⟩))

private lemma matching_hits_agree {n : Nat} [DecidableEq (Fin n × Fin n)] [DecidableEq (Fin n)]
    (A : Finset (Fin n × Fin n))
    (π σ τ υ : Equiv.Perm (Fin n))
    (hτ : permutationCells τ ⊆ (permutationCells π ∩ A) ∪ (permutationCells σ \ A))
    (hυ : permutationCells υ ⊆ (permutationCells σ ∩ A) ∪ (permutationCells π \ A)) :
    ((permutationCells π ∩ A).image Prod.fst, (permutationCells π ∩ A).image Prod.snd) =
    ((permutationCells σ ∩ A).image Prod.fst, (permutationCells σ ∩ A).image Prod.snd) := by
  obtain ⟨_, _, hπrow, hπcol⟩ := matching_projections π
  obtain ⟨_, _, hσrow, hσcol⟩ := matching_projections σ
  obtain ⟨hτrow, hτcol, _, _⟩ := matching_projections τ
  obtain ⟨hυrow, hυcol, _, _⟩ := matching_projections υ
  apply Prod.ext <;> apply Finset.Subset.antisymm
  · exact image_inter_subset_of_cover Prod.fst _ _ _ _ hπrow hυ hυrow
  · exact image_inter_subset_of_cover Prod.fst _ _ _ _ hσrow hτ hτrow
  · exact image_inter_subset_of_cover Prod.snd _ _ _ _ hπcol hυ hυcol
  · exact image_inter_subset_of_cover Prod.snd _ _ _ _ hσcol hτ hτcol

end PEqualNP.Outside.L_pcx_509

theorem PEqualNP.Outside.L_pcx_509 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n N h : Nat),
  let E := Fin n × Fin n
  ∀ (B : Finset E) (G : SimpleGraph (Fin N)) (port : E ↪ Fin N)
    (fixed : Fin N → Option (Fin 3)) (A : Fin h → Finset E)
    (left sep : Fin h → Finset (Fin N)),
    let supp := fun π : Equiv.Perm (Fin n) => Finset.univ.image (fun i => (i, π i))
    let ok := fun (x : Finset E) (c : Fin N → Fin 3) =>
      (∀ v w, G.Adj v w → c v ≠ c w) ∧
      (∀ v a, fixed v = some a → c v = a) ∧ (∀ e, e ∉ x → c (port e) = 1)
    (∀ u, Disjoint (left u) (sep u)) →
    (∀ u v w, v ∈ left u → w ∉ left u → G.Adj v w → w ∈ sep u) →
    (∀ u e, port e ∉ sep u ∧ (port e ∈ left u ↔ e ∈ A u)) →
    (∀ x, (∃ c, ok x c) ↔ ∃ π, supp π ⊆ B ∩ x) →
    ∀ (x : Finset E) (D : Finset (Fin h)),
      let active := Finset.univ.filter (fun π => supp π ⊆ B ∩ x)
      let tag := fun (π : Equiv.Perm (Fin n)) (u : {u // u ∈ D}) =>
        let cells := supp π ∩ A u.val
        (cells.image Prod.fst, cells.image Prod.snd)
      let obs := D.biUnion sep
      let colors := (Finset.univ : Finset (Fin N → Fin 3)).filter (ok x)
      (active.image tag).card ≤
        (colors.image (fun c (v : {v // v ∈ obs}) => c v.val)).card
) := by
  intro n N h E B G port fixed A left sep supp ok _hdisj hedge hport hdec x D active tag obs colors
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let Tags := {t // t ∈ active.image tag}
  have representative (t : Tags) : ∃ π, π ∈ active ∧ tag π = t.val :=
    Finset.mem_image.mp t.property
  choose π hπ htag using representative
  have hallowed (t : Tags) : supp (π t) ⊆ B ∩ x :=
    (Finset.mem_filter.mp (hπ t)).2
  have existsColor (t : Tags) : ∃ c, ok (supp (π t)) c := by
    apply (hdec _).mpr
    refine ⟨π t, fun e he => Finset.mem_inter.mpr ⟨?_, he⟩⟩
    exact (Finset.mem_inter.mp (hallowed t he)).1
  choose c hc using existsColor

  have switched (u : Fin h) (s t : Tags) (heq : ∀ v ∈ sep u, c s v = c t v) :
      ∃ ρ, supp ρ ⊆ (supp (π s) ∩ A u) ∪ (supp (π t) \ A u) := by
    let y := (supp (π s) ∩ A u) ∪ (supp (π t) \ A u)
    have hcol : ∃ b, ok y b :=
      PEqualNP.Outside.L_pcx_509.swap_coloring G port fixed (A u) _ _ (left u) (sep u)
        (c s) (c t) (hedge u) (fun e => (hport u e).2) heq (hc s) (hc t)
    obtain ⟨ρ, hρ⟩ := (hdec y).mp hcol
    exact ⟨ρ, fun _ he => (Finset.mem_inter.mp (hρ he)).2⟩

  let observe := fun (b : Fin N → Fin 3) (v : {v // v ∈ obs}) => b v.val
  rw [← Finset.card_attach (s := active.image tag)]
  apply Finset.card_le_card_of_injOn (fun t => observe (c t))
  · intro t _
    refine Finset.mem_image.mpr ⟨c t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine ⟨(hc t).1, (hc t).2.1, fun e he => (hc t).2.2 e ?_⟩
    exact fun hm => he (Finset.mem_inter.mp (hallowed t hm)).2
  · intro s _ t _ hst
    apply Subtype.ext
    calc
      s.val = tag (π s) := (htag s).symm
      _ = tag (π t) := by
        funext u
        have heq : ∀ v ∈ sep u.val, c s v = c t v := by
          intro v hv
          have hv' : v ∈ obs := Finset.mem_biUnion.mpr ⟨u.val, u.property, hv⟩
          exact congrFun hst ⟨v, hv'⟩
        obtain ⟨τ, hτ⟩ := switched u.val s t heq
        obtain ⟨υ, hυ⟩ := switched u.val t s (fun v hv => (heq v hv).symm)
        exact PEqualNP.Outside.L_pcx_509.matching_hits_agree (A u.val) (π s) (π t) τ υ hτ hυ
      _ = t.val := htag t
