import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_121

theorem aux (l : List Bool) :
    List.Forall₂ (fun a s => a ∈ s) l (List.replicate l.length [false, true]) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (by cases a <;> simp) ih

theorem main (f : List Bool → Bool) (b : ℕ) (x : List Bool) (hb : b ≤ x.length)
    (hx : f x = true) : ∃ s : List Bool, (List.replicate b [false, true]).sections.find? (fun s => f (x.take (x.length - b) ++ s)) = some s ∧ s.length = b ∧ f (x.take (x.length - b) ++ s) = true := by
  have hlen : (x.drop (x.length - b)).length = b := by
    rw [List.length_drop]
    omega
  have hmem : x.drop (x.length - b) ∈ (List.replicate b [false, true]).sections := by
    rw [List.mem_sections]
    have h := aux (x.drop (x.length - b))
    rw [hlen] at h
    exact h
  have hp : f (x.take (x.length - b) ++ x.drop (x.length - b)) = true := by
    rw [List.take_append_drop]
    exact hx
  have hsome : ((List.replicate b [false, true]).sections.find?
      (fun s => f (x.take (x.length - b) ++ s))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨_, hmem, hp⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨s, hs, ?_, ?_⟩
  · have h1 := List.mem_of_find?_eq_some hs
    rw [List.mem_sections] at h1
    have h2 := h1.length_eq
    rw [List.length_replicate] at h2
    exact h2
  · have h1 := List.find?_some hs
    simpa using h1

end PEqualNP.Outside.L_lib_121

theorem PEqualNP.Outside.L_lib_121 : ∀ (f : List Bool → Bool) (b : ℕ) (x : List Bool), b ≤ x.length → f x = true → ∃ s : List Bool, (List.replicate b [false, true]).sections.find? (fun s => f (x.take (x.length - b) ++ s)) = some s ∧ s.length = b ∧ f (x.take (x.length - b) ++ s) = true :=
  PEqualNP.Outside.L_lib_121.main
