import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137209

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (v w : Fin k → Bool)
    (h : ∀ j : Fin k, j < i → v j = w j) : sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  congr 1
  apply propext
  constructor
  · rintro (h1 | ⟨j, hj, hl, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hl, (h j hl) ▸ hv⟩
  · rintro (h1 | ⟨j, hj, hl, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hl, (h j hl).symm ▸ hv⟩

theorem fuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d e : ℕ, ∀ i : Fin C.size, i.val < d → i.val < e → C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d with
  | zero => intro e i h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ d ih =>
    intro e i h1 h2
    cases e with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ e =>
      simp only [gateValFuel]
      have hc : ∀ j : Fin C.size, j < i → C.gateValFuel U d j = C.gateValFuel U e j :=
        fun j hj => ih e j (by have := Fin.lt_def.mp hj; omega) (by have := Fin.lt_def.mp hj; omega)
      rw [side_congr _ _ _ _ _ _ hc, side_congr _ _ _ _ _ _ hc]

theorem gate_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have key : ∀ d : ℕ, i.val < d → C.gateValFuel U d i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
    intro d hd
    cases d with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ d =>
      have hc : ∀ j : Fin C.size, j < i → C.gateValFuel U d j = C.gateVal U j := by
        intro j hj
        have := Fin.lt_def.mp hj
        exact fuel_eq C U _ _ j (by omega) j.isLt
      simp only [gateValFuel]
      rw [side_congr _ _ _ _ _ _ hc, side_congr _ _ _ _ _ _ hc]
  exact key C.size i.isLt

theorem side_up {n k : ℕ} {U W B : Finset (Fin n)} {F : Finset (Fin k)} {i : Fin k} {v w : Fin k → Bool}
    (hUW : U ⊆ W) (h : ∀ j : Fin k, j < i → v j = true → w j = true) :
    sideTrue U B F i v = true → sideTrue W B F i w = true := by
  unfold sideTrue
  simp only [decide_eq_true_eq]
  rintro (⟨x, hx, hu⟩ | ⟨j, hj, hl, hv⟩)
  · exact Or.inl ⟨x, hx, hUW hu⟩
  · exact Or.inr ⟨j, hj, hl, h j hl hv⟩

theorem gate_up {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} (hUW : U ⊆ W) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → C.gateVal U i = true → C.gateVal W i = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik h
    rw [gate_eq] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    have hj : ∀ j : Fin C.size, j < i → C.gateVal U j = true → C.gateVal W j = true :=
      fun j hl hv => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl hv
    exact ⟨side_up hUW hj h.1, side_up hUW hj h.2⟩

theorem eval_up {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} (hUW : U ⊆ W)
    (h : C.eval U = true) : C.eval W = true := by
  unfold eval at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  rcases h with ⟨x, hx, hu⟩ | ⟨j, hj, hv⟩
  · exact Or.inl ⟨x, hx, hUW hu⟩
  · exact Or.inr ⟨j, hj, gate_up C hUW _ j rfl hv⟩

def eleccion {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) : Fin C.size → Bool :=
  fun i => sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

theorem side_false_union {n k : ℕ} {U W B : Finset (Fin n)} {F : Finset (Fin k)} {i : Fin k}
    {u w z : Fin k → Bool}
    (h : ∀ j : Fin k, j < i → u j = false → w j = false → z j = false)
    (hu : sideTrue U B F i u = false) (hw : sideTrue W B F i w = false) :
    sideTrue (U ∪ W) B F i z = false := by
  unfold sideTrue at hu hw ⊢
  simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at hu hw ⊢
  refine ⟨fun x hx hm => ?_, fun j hj hl hz => ?_⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu.1 x hx hm
    · exact hw.1 x hx hm
  · have a1 : u j = false := by simpa using hu.2 j hj hl
    have a2 : w j = false := by simpa using hw.2 j hj hl
    rw [h j hl a1 a2] at hz
    exact Bool.false_ne_true hz

theorem gate_union {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (he : eleccion C U = eleccion C W) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → C.gateVal U i = false → C.gateVal W i = false →
      C.gateVal (U ∪ W) i = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik hu hw
    have hj : ∀ j : Fin C.size, j < i → C.gateVal U j = false → C.gateVal W j = false →
        C.gateVal (U ∪ W) j = false :=
      fun j hl a b => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl a b
    have hq : eleccion C U i = eleccion C W i := by rw [he]
    unfold eleccion at hq
    rw [gate_eq] at hu hw ⊢
    cases hl : sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
    · rw [hl] at hq
      have hl' := hq.symm
      rw [hl] at hu
      rw [side_false_union hj hl hl']
      rfl
    · rw [hl] at hq hu
      have hr : sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U) = false := by simpa using hu
      rw [← hq] at hw
      have hr' : sideTrue W (C.rightVars i) (C.rightGates i) i (C.gateVal W) = false := by simpa using hw
      rw [side_false_union hj hr hr']
      simp

theorem eval_union {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (he : eleccion C U = eleccion C W) (hu : C.eval U = false) (hw : C.eval W = false) :
    C.eval (U ∪ W) = false := by
  unfold eval at hu hw ⊢
  simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at hu hw ⊢
  refine ⟨fun x hx hm => ?_, fun j hj hz => ?_⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu.1 x hx hm
    · exact hw.1 x hx hm
  · have a1 : C.gateVal U j = false := by simpa using hu.2 j hj
    have a2 : C.gateVal W j = false := by simpa using hw.2 j hj
    rw [gate_union C he _ j rfl a1 a2] at hz
    exact Bool.false_ne_true hz

theorem cota {n m N : ℕ} (C : AndCountCircuit n) (filas : Fin m → Finset (Fin n))
    (hs : C.size ≤ N) (hm : 2 ^ N < m)
    (hd : ∀ a b : Fin m, a ≠ b → ∃ u ∈ filas b, u ∉ filas a)
    (hf : ∀ a, C.eval (filas a) = false)
    (ht : ∀ a, ∀ u, u ∉ filas a → C.eval (insert u (filas a)) = true) : False := by
  have hc : Fintype.card (Fin C.size → Bool) < Fintype.card (Fin m) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hs) hm
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => eleccion C (filas a)) hc
  obtain ⟨u, hub, hua⟩ := hd a b hab
  have h1 := eval_union C he (hf a) (hf b)
  have h2 := eval_up C (U := insert u (filas a)) (W := filas a ∪ filas b)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hub, Finset.subset_union_left⟩) (ht a u hua)
  rw [h1] at h2
  exact Bool.false_ne_true h2

def filas : Fin 9 → Finset (Fin 8) := ![{0, 1, 4}, {1, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 3, 5}, {0, 2, 6}, {3, 6}, {2, 7}, {1, 4, 7}]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem filas_mis : ∀ k : Fin 9, (∀ x ∈ filas k, ∀ y ∈ filas k, ¬ ((x.val = 0 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 1) ∨ (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 2) ∨ (x.val = 3 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 3) ∨ (x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 4) ∨ (x.val = 5 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 5) ∨ (x.val = 6 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 6))) ∧ (∀ u : Fin 8, u ∉ filas k → ∃ x ∈ filas k, ((u.val = 0 ∧ x.val = 3) ∨ (u.val = 3 ∧ x.val = 0) ∨ (u.val = 0 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 0) ∨ (u.val = 1 ∧ x.val = 2) ∨ (u.val = 2 ∧ x.val = 1) ∨ (u.val = 1 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 1) ∨ (u.val = 2 ∧ x.val = 3) ∨ (u.val = 3 ∧ x.val = 2) ∨ (u.val = 2 ∧ x.val = 4) ∨ (u.val = 4 ∧ x.val = 2) ∨ (u.val = 3 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 3) ∨ (u.val = 4 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 4) ∨ (u.val = 4 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 4) ∨ (u.val = 5 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 5) ∨ (u.val = 6 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 6))) := by
  decide +kernel

theorem filas_dist : ∀ a b : Fin 9, a ≠ b → ∃ u ∈ filas b, u ∉ filas a := by
  decide +kernel

end PEqualNP.Outside.L_meta_137209

theorem PEqualNP.Outside.L_meta_137209 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro h
  obtain ⟨C, -, hs, hC⟩ := h
  exact PEqualNP.Outside.L_meta_137209.cota C PEqualNP.Outside.L_meta_137209.filas hs (by norm_num) PEqualNP.Outside.L_meta_137209.filas_dist
    (fun k => (hC (PEqualNP.Outside.L_meta_137209.filas k) (PEqualNP.Outside.L_meta_137209.filas_mis k)).1)
    (fun k => (hC (PEqualNP.Outside.L_meta_137209.filas k) (PEqualNP.Outside.L_meta_137209.filas_mis k)).2)
