import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15311 : (let e1f : (Fin 6 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 6)).sum c;
let e2f : (Fin 6 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 6)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 6 => i < j)).sum (fun j => c i * c j));
let e3f : (Fin 6 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 6)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 6 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 6 => j < k)).sum (fun k => c i * c j * c k)));
let e4f : (Fin 6 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 6)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 6 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 6 => j < k)).sum (fun k =>
      (Finset.univ.filter (fun l : Fin 6 => k < l)).sum (fun l => c i * c j * c k * c l))));
(∀ c : Fin 6 → ZMod 3,
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 6 => c i = k)).card ≤ 3) →
  e4f c + e1f c * e3f c - e2f c * e2f c - e1f c * e1f c = 0) ∧
(∀ c : Fin 6 → ZMod 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
  e4f c + e1f c * e3f c - e2f c * e2f c - e1f c * e1f c = 0) ∧
(let w : Fin 6 → ZMod 3 := fun i => if i.val < 4 then 0 else if i.val = 4 then 1 else 2;
 (Finset.univ.filter (fun i : Fin 6 => w i = 0)).card = 4 ∧
 e4f w + e1f w * e3f w - e2f w * e2f w - e1f w * e1f w = 2)) := by
  decide +kernel
