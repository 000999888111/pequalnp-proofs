import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7601 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
    (S : Finset (Fin n)) (c : Fin n → ZMod 3) (v : Fin n),
  let N : Finset (Fin n) := S.filter (fun u => adj u v = true);
  let ok : ZMod 3 → Prop := fun x => ∀ u ∈ S, adj u v = true → x ≠ c u + w u v;
  ((∃ x0 : ZMod 3, ∀ x : ZMod 3, ok x ↔ x = x0) → 2 ≤ N.card) ∧
  ((∀ x : ZMod 3, ¬ ok x) → 3 ≤ N.card) ∧
  (N.card ≤ 1 → ∃ x1 x2 : ZMod 3, x1 ≠ x2 ∧ ok x1 ∧ ok x2) := by
  intro n adj w S c v
  dsimp only
  let N := S.filter (fun u => adj u v = true)
  let F := N.image (fun u => c u + w u v)
  let A := Finset.univ \ F
  have memA (x : ZMod 3) :
      x ∈ A ↔ ∀ u ∈ S, adj u v = true → x ≠ c u + w u v := by
    rw [show A = Finset.univ \ F from rfl, Finset.mem_sdiff]
    constructor
    · intro hx u hu hadj heq
      exact hx.2 (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩, heq.symm⟩)
    · intro hx
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
      obtain ⟨hs, hadj⟩ := Finset.mem_filter.mp hu
      exact hx u hs hadj heq.symm
  have bound : F.card ≤ N.card := Finset.card_image_le
  have total : A.card + F.card = 3 := by
    calc
      A.card + F.card = (Finset.univ : Finset (ZMod 3)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
      _ = 3 := by decide
  change (_ → 2 ≤ N.card) ∧ (_ → 3 ≤ N.card) ∧ (N.card ≤ 1 → _)
  constructor
  · rintro ⟨x0, hx⟩
    have hA : A = {x0} := by
      ext x
      rw [memA, hx, Finset.mem_singleton]
    rw [hA, Finset.card_singleton] at total
    omega
  constructor
  · intro h
    have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => h x ((memA x).mp hx))
    rw [hA, Finset.card_empty] at total
    omega
  · intro h
    have hA : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hA
    exact ⟨x, y, hxy, (memA x).mp hx, (memA y).mp hy⟩
