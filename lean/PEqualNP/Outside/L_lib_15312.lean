import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_15312 : (let e1f : (Fin 8 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 8)).sum c;
let p2f : (Fin 8 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 8)).sum (fun i => c i * c i);
let e2f : (Fin 8 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 8)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 8 => i < j)).sum (fun j => c i * c j));
let e3f : (Fin 8 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 8)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 8 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 8 => j < k)).sum (fun k => c i * c j * c k)));
(∀ c : Fin 8 → ZMod 3,
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 8 => c i = k)).card ≤ 3) →
  (∀ k : ZMod 3, 2 ≤ (Finset.univ.filter (fun i : Fin 8 => c i = k)).card) ∧
  (Finset.univ.filter (fun i : Fin 8 => c i = -e1f c)).card = 2 ∧
  e2f c = e1f c * e1f c ∧
  e1f c * e1f c + p2f c = 0 ∧
  e3f c = e1f c * e2f c ∧
  e3f c = e1f c) ∧
(let w : Fin 8 → ZMod 3 := fun i => if i.val < 4 then 0 else if i.val < 6 then 1 else 2;
 (Finset.univ.filter (fun i : Fin 8 => w i = 0)).card = 4 ∧
 e2f w = 1 ∧ e1f w * e1f w = 0)) := by
  decide +kernel
