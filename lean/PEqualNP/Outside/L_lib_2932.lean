import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SetFamily.LYM

namespace PEqualNP.Outside.L_lib_2932_aux

abbrev Palette (q : Nat) := Finset (Fin q)

private theorem matching {q w : Nat} (bound : q.choose (q/2) ≤ w) :
    ∃ f : Palette q → Palette q ⊕ Fin w, Function.Injective f ∧
      ∀ a b, f a = Sum.inl b → b ⊂ a := by
  classical
  let r (a : Palette q) (y : Palette q ⊕ Fin w) : Prop := y.elim (· ⊂ a) (fun _ => True)
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
    intro D
    by_cases hd : D.Nonempty
    · let M := D.filter fun b => ¬∃ a ∈ D, b ⊂ a
      have ha : IsAntichain (fun (a b : Palette q) => a ⊆ b) (↑M : Set (Palette q)) := by
        intro a ha b hb hab hle
        exact (Finset.mem_filter.mp ha).2 ⟨b, (Finset.mem_filter.mp hb).1, lt_of_le_of_ne hle hab⟩
      have hm : M.card ≤ w := (by simpa using ha.sperner : M.card ≤ q.choose (q/2)) |>.trans bound
      have hs : ((D \ M).disjSum (Finset.univ : Finset (Fin w))) ⊆
          Finset.univ.filter (fun y => ∃ a ∈ D, r a y) := by
        intro y hy
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        cases y with
        | inl b =>
          have hb := Finset.mem_sdiff.mp (Finset.inl_mem_disjSum.mp hy)
          by_contra hn
          exact hb.2 (Finset.mem_filter.mpr ⟨hb.1, hn⟩)
        | inr j => exact ⟨hd.choose, hd.choose_spec, True.intro⟩
      have hi := Finset.card_le_card hs
      have he := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun b => ¬∃ a ∈ D, b ⊂ a) D)
      change (D \ M).card + M.card = D.card at he
      simp only [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at hi
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hd])
  refine ⟨f, hf, fun a b h => ?_⟩
  have H := hr a
  rwa [h] at H

private theorem chains {q w : Nat} (bound : q.choose (q/2) ≤ w) :
    ∃ slot : Palette q → Fin w, ∀ a b, slot a = slot b → a ⊆ b ∨ b ⊆ a := by
  classical
  obtain ⟨f, hf, hs⟩ := matching bound
  let inv (y : Palette q ⊕ Fin w) (d : Palette q) : Palette q :=
    if h : ∃ a, f a = y then h.choose else d
  have recover (a : Palette q) (d : Palette q) : inv (f a) d = a := by
    have h : ∃ b, f b = f a := ⟨a, rfl⟩
    simpa [inv, h] using hf h.choose_spec
  let next (a : Palette q) := inv (Sum.inl a) a
  let start (j : Fin w) := inv (Sum.inr j) ∅
  have step (a : Palette q) : a ⊆ next a := by
    dsimp [next, inv]
    split
    · rename_i h
      exact (hs _ _ h.choose_spec).le
    · rfl
  have reach (a : Palette q) : ∃ j k, next^[k] (start j) = a := by
    refine Finset.strongInductionOn a ?_
    intro a ih
    cases h : f a with
    | inr j =>
      refine ⟨j, 0, ?_⟩
      change inv (.inr j) ∅ = a
      rw [← h, recover]
    | inl b =>
      obtain ⟨j, k, hk⟩ := ih b (hs a b h)
      refine ⟨j, k+1, ?_⟩
      rw [Function.iterate_succ_apply', hk]
      change inv (.inl b) b = a
      rw [← h, recover]
  let slot (a : Palette q) := (reach a).choose
  refine ⟨slot, fun a b eq => ?_⟩
  obtain ⟨ka, ha⟩ := (reach a).choose_spec
  obtain ⟨kb, hb⟩ := (reach b).choose_spec
  change next^[ka] (start (slot a)) = a at ha
  change next^[kb] (start (slot b)) = b at hb
  rw [eq] at ha
  let seq (k : Nat) := next^[k] (start (slot b))
  have mono : Monotone seq := monotone_nat_of_le_succ fun k => by
    simpa [seq, Function.iterate_succ_apply'] using step (seq k)
  change seq ka = a at ha
  change seq kb = b at hb
  rcases le_total ka kb with h | h
  · exact Or.inl (by simpa only [← ha, ← hb] using mono h)
  · exact Or.inr (by simpa only [← ha, ← hb] using mono h)

private def hits {q m : Nat} (A : Fin m → Palette q) (S : Palette q) :=
  ∀ i, ¬ Disjoint S (A i)

private theorem hits_mono {q m : Nat} {A : Fin m → Palette q} {S T : Palette q}
    (h : hits A S) (hst : S ⊆ T) : hits A T :=
  fun i hd => h i (hd.mono_left hst)

private noncomputable def output {q m w : Nat} (slot : Palette q → Fin w)
    (A : Fin m → Palette q) (j : Fin w) : Palette q := by
  classical
  exact Finset.univ.filter fun c => (∀ i, (A i).Nonempty) ∧
    ∀ T : Palette q, slot T = j → c ∈ T → hits A T

private theorem output_mem {q m w : Nat} (slot : Palette q → Fin w)
    (A : Fin m → Palette q) (j : Fin w) (c : Fin q) :
    c ∈ output slot A j ↔ (∀ i, (A i).Nonempty) ∧
      ∀ T : Palette q, slot T = j → c ∈ T → hits A T := by
  classical
  simp [output]

private theorem output_mono {q m w : Nat} (slot : Palette q → Fin w)
    (A B : Fin m → Palette q) (h : ∀ i, A i ⊆ B i) (j : Fin w) :
    output slot A j ⊆ output slot B j := by
  intro c hc
  obtain ⟨hn, ht⟩ := (output_mem ..).mp hc
  exact (output_mem ..).mpr ⟨fun i => (hn i).mono (h i),
    fun T hj hc i hd => ht T hj hc i (hd.mono_right (h i))⟩

private theorem same_tests {q m w : Nat} (hm : 0 < m) (slot : Palette q → Fin w)
    (chain : ∀ a b, slot a = slot b → a ⊆ b ∨ b ⊆ a)
    (A : Fin m → Palette q) (S : Palette q) :
    hits A S ↔ ∀ j, ¬Disjoint S (output slot A j) := by
  classical
  constructor
  · intro good j
    have hn (i : Fin m) : (A i).Nonempty := by
      obtain ⟨c, _, hc⟩ := Finset.not_disjoint_iff.mp (good i)
      exact ⟨c, hc⟩
    let bad := Finset.univ.filter fun T : Palette q => slot T = j ∧ ¬hits A T
    by_cases hb : bad.Nonempty
    · obtain ⟨T, ht, biggest⟩ := Finset.exists_max_image bad Finset.card hb
      obtain ⟨hj, fail⟩ := (Finset.mem_filter.mp ht).2
      have missing : ¬ S ⊆ T := fun h => fail (hits_mono good h)
      obtain ⟨c, cs, ct⟩ := Finset.not_subset.mp missing
      refine Finset.not_disjoint_iff.mpr ⟨c, cs, (output_mem ..).mpr ⟨hn, ?_⟩⟩
      intro U hu cu
      by_contra hfail
      have ub : U ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hfail⟩
      rcases chain U T (hu.trans hj.symm) with h | h
      · exact ct (h cu)
      · have e := Finset.eq_of_subset_of_card_le h (biggest U ub)
        exact ct (e.symm ▸ cu)
    · obtain ⟨c, cs, _⟩ := Finset.not_disjoint_iff.mp (good ⟨0, hm⟩)
      refine Finset.not_disjoint_iff.mpr ⟨c, cs, (output_mem ..).mpr ⟨hn, ?_⟩⟩
      intro T hj _
      by_contra ht
      exact hb ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ht⟩⟩
  · intro H
    obtain ⟨c, cs, hc⟩ := Finset.not_disjoint_iff.mp (H (slot S))
    exact ((output_mem ..).mp hc).2 S rfl cs

private def coatom {q : Nat} (c : Fin q) : Palette q := ({c} : Palette q)ᶜ

private theorem coatom_mem {q : Nat} {c d : Fin q} : d ∈ coatom c ↔ d ≠ c := by
  simp [coatom]

private theorem port_inj {q w : Nat} (slot : Palette q → Fin w)
    (chain : ∀ a b, slot a = slot b → a ⊆ b ∨ b ⊆ a) :
    Function.Injective (fun c => slot (coatom c)) := by
  intro c d eq
  by_contra ne
  rcases chain _ _ eq with h | h
  · exact (coatom_mem.mp (h (coatom_mem.mpr (Ne.symm ne)))) rfl
  · exact (coatom_mem.mp (h (coatom_mem.mpr ne))) rfl

private theorem pinned {q m w : Nat} (slot : Palette q → Fin w)
    (chain : ∀ a b, slot a = slot b → a ⊆ b ∨ b ⊆ a)
    (A : Fin m → Palette q) (hn : ∀ i, (A i).Nonempty) (c : Fin q) :
    c ∈ output slot A (slot (coatom c)) := by
  refine (output_mem ..).mpr ⟨hn, ?_⟩
  intro T eq ct i
  rcases chain _ _ eq with h | h
  · exact False.elim (coatom_mem.mp (h ct) rfl)
  · obtain ⟨d, hd⟩ := hn i
    refine Finset.not_disjoint_iff.mpr ⟨d, ?_, hd⟩
    by_cases e : d = c
    · simpa [e] using ct
    · exact h (coatom_mem.mpr e)

private theorem compl_disj {q : Nat} (S T : Palette q) : Disjoint Sᶜ T ↔ T ⊆ S := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro h c ct
    by_contra cs
    exact h (Finset.mem_compl.mpr cs) ct
  · intro h c cs ct
    exact (Finset.mem_compl.mp cs) (h ct)

private theorem contained {q m w : Nat} (A : Fin m → Palette q) (B : Fin w → Palette q)
    (eq : ∀ S, hits A S ↔ hits B S) (i : Fin m) : ∃ j, B j ⊆ A i := by
  classical
  by_contra h
  have hb : hits B (A i)ᶜ := fun j hd => h ⟨j, (compl_disj ..).mp hd⟩
  exact ((eq _).mpr hb i) ((compl_disj ..).mpr (Finset.Subset.refl _))

private theorem lower {q w : Nat}
    (rep : ∀ m : Nat, 0 < m → ∀ A : Fin m → Palette q,
      ∃ B : Fin w → Palette q, ∀ S, hits A S ↔ hits B S) :
    q.choose (q/2) ≤ w := by
  classical
  let layer := (Finset.univ : Palette q).powersetCard (q/2)
  let m := Fintype.card ↥layer
  have count : m = q.choose (q/2) := by simp [m, layer, Finset.card_powersetCard]
  have hm : 0 < m := count ▸ Nat.choose_pos (Nat.div_le_self _ _)
  let e := Fintype.equivFin ↥layer
  let A (i : Fin m) : Palette q := (e.symm i).val
  have ac (i : Fin m) : (A i).card = q/2 := (Finset.mem_powersetCard.mp (e.symm i).property).2
  obtain ⟨B, eq⟩ := rep m hm A
  have same (i : Fin m) : ∃ j, B j = A i := by
    obtain ⟨j, hj⟩ := contained A B eq i
    obtain ⟨t, ht⟩ := contained B A (fun S => (eq S).symm) j
    have e' := Finset.eq_of_subset_of_card_le (ht.trans hj) (by rw [ac, ac])
    exact ⟨j, Finset.Subset.antisymm hj (e' ▸ ht)⟩
  let pick (i : Fin m) := (same i).choose
  have inj : Function.Injective pick := by
    intro i j h
    have hi : B (pick i) = A i := (same i).choose_spec
    have hj : B (pick j) = A j := (same j).choose_spec
    apply e.symm.injective
    apply Subtype.ext
    exact hi.symm.trans ((congrArg B h).trans hj)
  have h := Fintype.card_le_of_injective pick inj
  simpa only [Fintype.card_fin, count] using h

end PEqualNP.Outside.L_lib_2932_aux

open PEqualNP.Outside.L_lib_2932_aux

theorem PEqualNP.Outside.L_lib_2932 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q w : Nat), 0 < q →
  let Q := Fin q
  (∃ port : Q → Fin w, Function.Injective port ∧
    ∀ m : Nat, 0 < m →
    ∃ F : (Fin m → Finset Q) → Fin w → Finset Q,
      (∀ A A', (∀ i, A i ⊆ A' i) → ∀ j, F A j ⊆ F A' j) ∧
      ∀ A, (∀ S : Finset Q,
        (∀ i, ¬ Disjoint S (A i)) ↔ ∀ j, ¬ Disjoint S (F A j)) ∧
        ((∀ i, (A i).Nonempty) → ∀ c, c ∈ F A (port c))) ↔
    Nat.choose q (q/2) ≤ w := by
  classical
  intro q w hq
  dsimp only
  constructor
  · rintro ⟨_, _, H⟩
    apply lower
    intro m hm A
    obtain ⟨F, _, ht⟩ := H m hm
    exact ⟨F A, (ht A).1⟩
  · intro bound
    obtain ⟨slot, chain⟩ := chains bound
    refine ⟨fun c => slot (coatom c), port_inj slot chain, ?_⟩
    intro m hm
    refine ⟨output slot, output_mono slot, ?_⟩
    intro A
    exact ⟨same_tests hm slot chain A, pinned slot chain A⟩
