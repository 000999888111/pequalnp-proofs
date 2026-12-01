import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset

namespace MonotonePivotalEdge

private theorem risesOn {α : Type*} [DecidableEq α] (h : Finset α → Bool)
    (a d : Finset α) (h0 : h a = false) (h1 : h (a ∪ d) = true) :
    ∃ u i, a ⊆ u ∧ insert i u ⊆ a ∪ d ∧ h u = false ∧ h (insert i u) = true := by
  induction d using Finset.induction_on with
  | empty => simp_all
  | @insert j d _ ih =>
    have heq : insert j (a ∪ d) = a ∪ insert j d := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    by_cases ht : h (a ∪ d) = true
    · obtain ⟨u, i, hau, hui, hlo, hhi⟩ := ih ht
      refine ⟨u, i, hau, hui.trans ?_, hlo, hhi⟩
      rw [← heq]
      exact Finset.subset_insert _ _
    · exact ⟨a ∪ d, j, Finset.subset_union_left, heq.subset,
        by simpa using ht, heq ▸ h1⟩

/-- If a monotone wire differs from a normalized scalar target, it is constant
    on some directed edge on which the target rises. The target itself only
    needs its two endpoint values for this combinatorial implication. -/
theorem exists_edge {α : Type*} [Fintype α] [DecidableEq α] (h g : Finset α → Bool)
    (h0 : h ∅ = false) (h1 : h Finset.univ = true) (hg : Monotone g) (hd : g ≠ h) :
    ∃ u i, h u = false ∧ h (insert i u) = true ∧ g u = g (insert i u) := by
  obtain ⟨s, hs⟩ : ∃ s, g s ≠ h s := Function.ne_iff.mp hd
  cases hh : h s with
  | false =>
    have gs : g s = true := by cases e : g s <;> simp_all
    obtain ⟨u, i, hsu, _, hlo, hhi⟩ := risesOn h s Finset.univ hh (by simpa using h1)
    have gsu := hg hsu
    have gui := hg (Finset.subset_insert i u)
    exact ⟨u, i, hlo, hhi, by cases e : g u <;> cases e' : g (insert i u) <;> simp_all <;>
      exact (by decide : ¬ (true ≤ false)) (by assumption)⟩
  | true =>
    have gs : g s = false := by cases e : g s <;> simp_all
    obtain ⟨u, i, _, hus, hlo, hhi⟩ := risesOn h ∅ s h0 (by simpa using hh)
    have gus := hg (show insert i u ⊆ s by simpa using hus)
    have gui := hg (Finset.subset_insert i u)
    exact ⟨u, i, hlo, hhi, by cases e : g u <;> cases e' : g (insert i u) <;> simp_all <;>
      exact (by decide : ¬ (true ≤ false)) (by assumption)⟩


/-- A monotone wire with equal values on the all-zero and all-one settings of
    one block is constant throughout that block, even on internal wires. -/
theorem freezeBlock {α β : Type*} [DecidableEq α] (g : (α → β → Bool) → Bool)
    (hg : Monotone g) (x : α → Bool) (i : α)
    (edge : g (Function.update (fun j _ => x j) i (fun _ => false)) =
            g (Function.update (fun j _ => x j) i (fun _ => true))) (y : β → Bool) :
    g (Function.update (fun j _ => x j) i y) =
    g (Function.update (fun j _ => x j) i (fun _ => false)) := by
  have lower : Function.update (fun j (_ : β) => x j) i (fun _ => false) ≤
               Function.update (fun j (_ : β) => x j) i y := by
    intro j l
    by_cases hj : j = i
    · subst j; simp [Function.update, Bool.le_iff_imp]
    · simp [Function.update, hj]
  have upper : Function.update (fun j (_ : β) => x j) i y ≤
               Function.update (fun j (_ : β) => x j) i (fun _ => true) := by
    intro j l
    by_cases hj : j = i
    · subst j; simp [Function.update, Bool.le_iff_imp]
    · simp [Function.update, hj]
  exact le_antisymm (edge.symm ▸ hg upper) (hg lower)

end MonotonePivotalEdge
