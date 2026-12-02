import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_901

open PEqualNP.AndCount

private def coverCircuit {n k : ℕ} (X Y : Fin k → Finset (Fin n)) :
    AndCountCircuit n where
  size := k
  leftVars := X
  leftGates := fun _ => ∅
  rightVars := Y
  rightGates := fun _ => ∅
  outVars := ∅
  outGates := Finset.univ

private theorem gate_true {n k : ℕ} (X Y : Fin k → Finset (Fin n))
    (I : Finset (Fin n)) (i : Fin k) :
    (coverCircuit X Y).gateVal I i = true ↔
      (∃ x ∈ X i, x ∈ I) ∧ (∃ y ∈ Y i, y ∈ I) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ d =>
      simp [AndCountCircuit.gateVal, coverCircuit, AndCountCircuit.gateValFuel,
        AndCountCircuit.sideTrue]

private theorem computes {n k : ℕ} {G : SimpleGraph (Fin n)}
    {X Y : Fin k → Finset (Fin n)}
    (hcomplete : ∀ i, ∀ x ∈ X i, ∀ y ∈ Y i, G.Adj x y)
    (hcover : ∀ a b, G.Adj a b → ∃ i, (a ∈ X i ∧ b ∈ Y i) ∨ (a ∈ Y i ∧ b ∈ X i))
    (I : Finset (Fin n)) :
    (coverCircuit X Y).eval I = true ↔ ∃ a ∈ I, ∃ b ∈ I, G.Adj a b := by
  unfold AndCountCircuit.eval
  rw [decide_eq_true_eq]
  change ((∃ v ∈ (∅ : Finset (Fin n)), v ∈ I) ∨
    ∃ i ∈ (Finset.univ : Finset (Fin k)), (coverCircuit X Y).gateVal I i = true) ↔ _
  simp only [Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_univ,
    true_and, gate_true]
  constructor
  · rintro ⟨i, ⟨x, hx, hxI⟩, ⟨y, hy, hyI⟩⟩
    exact ⟨x, hxI, y, hyI, hcomplete i x hx y hy⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨i, h | h⟩ := hcover a b hab
    · exact ⟨i, ⟨a, h.1, ha⟩, ⟨b, h.2, hb⟩⟩
    · exact ⟨i, ⟨b, h.2, hb⟩, ⟨a, h.1, ha⟩⟩

end PEqualNP.Outside.L_meta_901

theorem PEqualNP.Outside.L_meta_901 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (X Y : Fin k → Finset (Fin n)),
  (∀ i : Fin k, ∀ x ∈ X i, ∀ y ∈ Y i, G.Adj x y) →
  (∀ a b : Fin n, G.Adj a b → ∃ i : Fin k, (a ∈ X i ∧ b ∈ Y i) ∨ (a ∈ Y i ∧ b ∈ X i)) →
  ∃ C : PEqualNP.AndCount.AndCountCircuit n, C.WellFormed ∧ C.size ≤ k ∧
    ∀ I : Finset (Fin n),
      ((∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, G.Adj u a)) →
      C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true := by
  intro n G k X Y hcomplete hcover
  refine ⟨L_meta_901.coverCircuit X Y, ?_, le_rfl, ?_⟩
  · intro i
    constructor <;> intro j hj <;> exact (Finset.notMem_empty j hj).elim
  · intro I hI
    constructor
    · by_contra he
      have ht : (L_meta_901.coverCircuit X Y).eval I = true := by
        cases h : (L_meta_901.coverCircuit X Y).eval I <;> simp_all
      obtain ⟨a, ha, b, hb, hab⟩ := (L_meta_901.computes hcomplete hcover I).mp ht
      exact hI.1 a ha b hb hab
    · intro u hu
      obtain ⟨a, ha, hua⟩ := hI.2 u hu
      exact (L_meta_901.computes hcomplete hcover _).mpr ⟨u, by simp, a, by simp [ha], hua⟩
