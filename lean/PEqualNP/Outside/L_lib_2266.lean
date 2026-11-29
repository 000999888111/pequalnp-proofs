import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2266 : (let F := Fin 4
  let B := F → Bool
  let diag := fun j : F => decide (j = 0 ∨ j = 2)
  let one := fun (j i : F) => decide (i = j)
  let except := fun (j i : F) => decide (i ≠ j)
  ∀ (corner : F → Bool → Bool → Bool → Int)
    (side : F → Bool → Bool → Bool → Bool → Int)
    (a b : Int), 0 < a → 0 < b →
    let wt := fun j : F => if j = 0 ∨ j = 2 then a else b
    let E := fun (h : B) (c : Bool) (m : B) => ∑ j : F,
      (corner j (h j) (m (j+3)) (m j) + side j (h j) (h (j+1)) c (m j))
    (∀ (m : B) (c : Bool), E diag c m - E diag false m =
      ∑ j : F, wt j * ((if c = m j then (0 : Int) else 1) -
                        (if false = m j then (0 : Int) else 1))) →
    ∀ A : B → Int,
      (∀ h, (∃ c m, E h c m = A h) ∧ ∀ c m, A h ≤ E h c m) →
      A (fun _ => false) = E (fun _ => false) false (fun _ => false) →
      A (fun _ => true) = E (fun _ => true) true (fun _ => true) →
      A (one 0) + A (one 2) ≤ A diag + A (fun _ => false) ∨
      A (except 1) + A (except 3) ≤ A diag + A (fun _ => true)) := by
  intro F B diag one except corner side a b ha hb wt E hH A hA hz ho
  obtain ⟨c, m, hcm⟩ := (hA diag).1
  have hF := (hA diag).2 false m
  have hT := (hA diag).2 true m
  have hHm := hH m true
  have e1 := (hA (one 0)).2 false (fun j => decide (j = 0 ∨ j = 3) && m j)
  have e2 := (hA (one 2)).2 false (fun j => decide (j = 1 ∨ j = 2) && m j)
  have e3 := (hA (except 1)).2 true (fun j => decide (j = 2 ∨ j = 3) || m j)
  have e4 := (hA (except 3)).2 true (fun j => decide (j = 0 ∨ j = 1) || m j)
  clear hA hH
  simp (config := { zetaDelta := true }) only [Fin.sum_univ_four] at hcm hF hT hHm e1 e2 e3 e4 hz ho ⊢
  cases c <;> cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;> cases h3 : m 3 <;>
    simp [h0, h1, h2, h3] at hcm hF hT hHm e1 e2 e3 e4 hz ho ⊢ <;>
    first | (left; linarith) | (right; linarith)
