import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14706 :
    let e1f : (Fin 7 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 7)).sum c;
    let p2f : (Fin 7 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 7)).sum (fun i => c i * c i);
    let e3f : (Fin 7 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 7)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 7 => i < j)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin 7 => j < k)).sum (fun k => c i * c j * c k)));
    (∀ c : Fin 7 → ZMod 3,
      (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 7 => c i = k)).card ≤ 3) →
      e3f c + e1f c * p2f c = 0) ∧
    (let w : Fin 7 → ZMod 3 := fun i => if i.val < 4 then 0 else if i.val < 6 then 1 else 2;
     (Finset.univ.filter (fun i : Fin 7 => w i = 0)).card = 4 ∧
     e3f w + e1f w * p2f w = 2) := by
  decide +kernel
