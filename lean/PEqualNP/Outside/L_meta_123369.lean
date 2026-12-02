import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123369 : (∀ f : Bool × Bool → Bool,
  let edge := fun (x i j : Nat) => x.testBit (j * (j - 1) / 2 + i)
  let triangle := fun x => (List.range 5).any fun k =>
    (List.range k).any fun j =>
      (List.range j).any fun i => edge x i j && edge x i k && edge x j k
  let weight := fun (x : Nat) => ((List.range 10).filter fun i => x.testBit i).length
  let slice := fun x r => decide (r < weight x) || (decide (r = weight x) && triangle x)
  ¬ (∀ x : Fin 1024, 4 ≤ weight x.val → weight x.val ≤ 5 →
    f (slice x.val 4, slice x.val 5) = triangle x.val)) := by
  intro f edge triangle weight slice h
  have h1 : f (slice 519 4, slice 519 5) = triangle 519 := h ⟨519, by decide⟩ (by decide) (by decide)
  have h2 : f (slice 613 4, slice 613 5) = triangle 613 := h ⟨613, by decide⟩ (by decide) (by decide)
  have a1 : slice 519 4 = true := by decide
  have b1 : slice 519 5 = false := by decide
  have a2 : slice 613 4 = true := by decide
  have b2 : slice 613 5 = false := by decide
  have t1 : triangle 519 = true := by decide
  have t2 : triangle 613 = false := by decide
  rw [a1, b1, t1] at h1
  rw [a2, b2, t2, h1] at h2
  exact Bool.noConfusion h2
